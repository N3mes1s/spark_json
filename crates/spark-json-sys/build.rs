use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

fn die(msg: &str) -> ! {
    eprintln!("spark-json-sys build error: {msg}");
    std::process::exit(1);
}

fn emit_spark_source_watches(spark_dir: &Path) {
    println!(
        "cargo:rerun-if-changed={}",
        spark_dir.join("alire.toml").display()
    );
    println!(
        "cargo:rerun-if-changed={}",
        spark_dir.join("spark_json.gpr").display()
    );
    let src_dir = spark_dir.join("src");
    println!("cargo:rerun-if-changed={}", src_dir.display());

    let Ok(entries) = fs::read_dir(&src_dir) else {
        die(&format!(
            "failed to read SPARK source directory {}",
            src_dir.display()
        ));
    };
    let mut files: Vec<PathBuf> = entries
        .filter_map(Result::ok)
        .map(|entry| entry.path())
        .filter(|path| path.is_file())
        .collect();
    files.sort();
    for path in files {
        println!("cargo:rerun-if-changed={}", path.display());
    }
}

fn build_with_alire(spark_dir: &Path, out_dir: &Path, mode: &str) -> PathBuf {
    let obj_dir = out_dir.join(format!("spark_obj_{mode}"));
    let lib_dir = out_dir.join(format!("spark_lib_{mode}"));

    let mode_arg = format!("-XSPARK_JSON_BUILD_MODE={mode}");
    let obj_arg = format!("-XSPARK_JSON_OBJ_DIR={}", obj_dir.display());
    let lib_arg = format!("-XSPARK_JSON_LIB_DIR={}", lib_dir.display());

    let status = Command::new("alr")
        .arg("-n")
        .arg("-C")
        .arg(spark_dir)
        .arg("build")
        .arg("--")
        .arg(&mode_arg)
        .arg(&obj_arg)
        .arg(&lib_arg)
        .status();

    match status {
        Ok(s) if s.success() => lib_dir,
        Ok(s) => die(&format!(
            "`alr -C {} build -- {mode_arg}` failed with exit status {s}",
            spark_dir.display()
        )),
        Err(err) => die(&format!(
            "failed to invoke `alr -C {} build`: {err}. \
             Install Alire or set SPARK_JSON_PREBUILT_LIB_DIR to a directory \
             containing a pre-built libspark_json.a",
            spark_dir.display()
        )),
    }
}

fn discover_gnat_rts_dir(spark_dir: &Path) -> PathBuf {
    if let Ok(explicit) = env::var("SPARK_JSON_GNAT_RTS_DIR")
        && !explicit.is_empty()
    {
        return PathBuf::from(explicit);
    }

    let output = Command::new("alr")
        .arg("-n")
        .arg("-C")
        .arg(spark_dir)
        .arg("exec")
        .arg("--")
        .arg("gnatls")
        .arg("-v")
        .output();

    let Ok(out) = output else {
        die(
            "checked mode requires GNAT runtime (libgnat.a): failed to run `alr exec -- gnatls -v`; \
             set SPARK_JSON_GNAT_RTS_DIR to GNAT's adalib directory",
        );
    };
    if !out.status.success() {
        die(&format!(
            "`alr exec -- gnatls -v` exited with {}",
            out.status
        ));
    }

    let stdout = String::from_utf8_lossy(&out.stdout);
    let mut in_object_paths = false;
    for raw_line in stdout.lines() {
        let line = raw_line.trim();
        if line.starts_with("Object Search Path:") {
            in_object_paths = true;
            continue;
        }
        if !in_object_paths {
            continue;
        }
        if line.is_empty() {
            in_object_paths = false;
            continue;
        }
        if line.starts_with('<') {
            continue;
        }
        let candidate = PathBuf::from(line);
        if candidate.join("libgnat.a").is_file() {
            return candidate;
        }
    }

    die("could not locate libgnat.a from `gnatls -v`; set SPARK_JSON_GNAT_RTS_DIR explicitly");
}

fn main() {
    let manifest_dir =
        PathBuf::from(env::var("CARGO_MANIFEST_DIR").unwrap_or_else(|_| String::from(".")));
    let out_dir = PathBuf::from(env::var("OUT_DIR").unwrap_or_else(|_| {
        die("CARGO OUT_DIR environment variable is not set");
    }));
    let spark_dir = manifest_dir.join("..").join("..").join("spark");

    emit_spark_source_watches(&spark_dir);
    println!("cargo:rerun-if-env-changed=SPARK_JSON_BUILD_MODE");
    println!("cargo:rerun-if-env-changed=SPARK_JSON_PREBUILT_LIB_DIR");
    println!("cargo:rerun-if-env-changed=SPARK_JSON_GNAT_RTS_DIR");

    let mode = env::var("SPARK_JSON_BUILD_MODE")
        .ok()
        .filter(|s| !s.is_empty())
        .unwrap_or_else(|| String::from("verified_release"));
    if mode != "verified_release" && mode != "checked" {
        die(&format!(
            "unsupported SPARK_JSON_BUILD_MODE={mode:?}; expected \"verified_release\" or \"checked\""
        ));
    }

    let lib_dir = if let Ok(prebuilt) = env::var("SPARK_JSON_PREBUILT_LIB_DIR")
        && !prebuilt.is_empty()
    {
        let dir = PathBuf::from(prebuilt);
        let archive = dir.join("libspark_json.a");
        println!("cargo:rerun-if-changed={}", archive.display());
        if !archive.is_file() {
            die(&format!(
                "SPARK_JSON_PREBUILT_LIB_DIR archive not found: {}",
                archive.display()
            ));
        }
        dir
    } else {
        build_with_alire(&spark_dir, &out_dir, &mode)
    };

    println!("cargo:rustc-link-search=native={}", lib_dir.display());
    println!("cargo:rustc-link-lib=static=spark_json");

    if mode == "checked" {
        let rts_dir = discover_gnat_rts_dir(&spark_dir);
        println!("cargo:rustc-link-search=native={}", rts_dir.display());
        println!("cargo:rustc-link-lib=static=gnat");
    }
}
