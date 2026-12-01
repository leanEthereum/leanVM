//! The guest's configuration, `placeholder_map` at a log size of the bytecode, as text:
//! `LeanVM/Guest/Data/Placeholders.txt`, which the compiler (`scripts/guest-artifact`) and the Lean tools read when they
//! parse the guest.

use super::*;

/// `Placeholders.txt`: the log size `kbc` on a line, then the placeholders at it, a line `NAME_PLACEHOLDER = value`
/// each (`placeholder_lines`, whose Keccak-256 is the placeholders' digest).
pub fn text_file(kbc: usize) -> File {
    File {
        path: "LeanVM/Guest/Data/Placeholders.txt".into(),
        text: format!("{kbc}\n{}", placeholder_lines(&placeholder_map(kbc))),
    }
}
