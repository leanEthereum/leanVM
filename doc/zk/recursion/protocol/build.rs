//! Use the full stable reduction on a common list of public coins.
//! Only the transcript transport changes. No internal table is exported.

use std::fs;
use std::path::PathBuf;

fn change(source: &mut String, old: &str, new: &str) {
    assert_eq!(source.matches(old).count(), 1, "source mismatch at {old}");
    *source = source.replace(old, new);
}

fn read(path: &str) -> String {
    let path = format!("../../../../crates/stable_prover/{path}.rs");
    println!("cargo:rerun-if-changed={path}");
    fs::read_to_string(path).unwrap()
}

fn main() {
    let out = PathBuf::from(std::env::var_os("OUT_DIR").unwrap());
    for module in ["lib", "kernels", "layer", "open", "product", "protocol", "skip", "table", "witness"] {
        let mut s = read(&format!("keccak_gkr/src/{module}"));
        if matches!(module, "lib" | "layer" | "open" | "skip" | "table") {
            change(&mut s, "use primitives::transcript::ProverState;", "use crate::wire::ProverState;");
        }
        if module == "open" {
            change(&mut s, "use primitives::multilinear::{eq_table, product_sumcheck};",
                "use primitives::multilinear::eq_table;\nuse crate::wire::product_sumcheck;");
        }
        fs::write(out.join(format!("{module}.rs")), s.replace("//!", "//")).unwrap();
    }
    let s = read("primitives/src/multilinear");
    let start = s.find("pub fn product_sumcheck(").unwrap();
    let stop = start + s[start..].find("\n}").unwrap() + 2;
    fs::write(out.join("product_sumcheck.rs"), &s[start..stop]).unwrap();
}
