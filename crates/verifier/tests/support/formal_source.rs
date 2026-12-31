//! Reading the Lean sources under `formal/` that the WHIR searches' tests pin, shared by leanVM's
//! (`crates/verifier`) and leanPCS's (`crates/lean_pcs`).

/// A file under `formal/`.
pub(crate) fn read_formal(path: &str) -> String {
    let path = format!("{}/../../formal/{path}", env!("CARGO_MANIFEST_DIR"));
    std::fs::read_to_string(&path).unwrap_or_else(|e| panic!("read {path}: {e}"))
}

/// The value of the Lean definition that `head` starts in `source`, up to the next blank line, without comments or
/// whitespace.
pub(crate) fn lean_value(source: &str, head: &str) -> String {
    let body = &source[source.find(head).unwrap_or_else(|| panic!("`{head}`")) + head.len()..];
    body[..body.find("\n\n").unwrap_or(body.len())]
        .lines()
        .map(|line| line.split("--").next().unwrap_or_default())
        .flat_map(str::chars)
        .filter(|c| !c.is_whitespace())
        .collect()
}
