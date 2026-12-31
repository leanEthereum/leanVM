//! A malicious prover, for the fuzzer: an edit to the committed witness.
//!
//! An edit is armed on the calling thread and taken by the next proof there, between building the witness and
//! committing it. The prover then proves the edited stack as if it were honest; the KECCAK table's virtual columns,
//! which nothing commits, stay as the run built them.

use primitives::field::F64;
use std::cell::RefCell;
use std::sync::atomic::{AtomicBool, Ordering};

/// Called with the committed stack, each column's window into it (its offset and log size, by global column index,
/// `None` for a column with no placement) and each table's rows; edits the stack.
pub type WitnessTamper = Box<dyn FnOnce(&mut [F64], &[Option<(usize, usize)>], &[usize])>;

thread_local! {
    static ARMED: RefCell<Option<WitnessTamper>> = const { RefCell::new(None) };
}

/// Whether the proof in progress commits an edited witness: its bus may not balance, and the prover then sends the
/// products as they are, for the verifier to refuse.
static TAMPERED: AtomicBool = AtomicBool::new(false);

pub(crate) fn tampered() -> bool {
    TAMPERED.load(Ordering::Relaxed)
}

/// The next proof on this thread commits what `tamper` makes of its witness.
pub fn arm(tamper: WitnessTamper) {
    ARMED.with(|armed| *armed.borrow_mut() = Some(tamper));
}

/// Drops an edit no proof took.
pub fn disarm() {
    ARMED.with(|armed| armed.borrow_mut().take());
    TAMPERED.store(false, Ordering::Relaxed);
}

pub(crate) fn apply(w: &mut super::layout::Witness) {
    let armed = ARMED.with(|armed| armed.borrow_mut().take());
    TAMPERED.store(armed.is_some(), Ordering::Relaxed);
    if let Some(tamper) = armed {
        let windows: Vec<_> = (w.layout.placements.iter())
            .map(|p| p.map(|p| (p.index as usize, p.variables)))
            .collect();
        tamper(&mut w.q, &windows, &w.layout.rows);
    }
}
