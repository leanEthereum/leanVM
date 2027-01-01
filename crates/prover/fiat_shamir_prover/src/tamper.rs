//! A malicious prover, for the fuzzer: an edit to the scalars it sends, or another statement's seed.
//!
//! An edit is armed on the calling thread and taken by the next [`ProverState`](crate::ProverState) created there.
//! Each scalar that prover sends, grinding nonces included, passes through it with its index among the sent scalars,
//! and what it returns is bound and sent. The prover then goes on honestly from the challenges the forged message
//! gives, so the proof is Fiat-Shamir consistent with the forgery: only the checks the forged message feeds can reject
//! it. A seed is taken by the next [`ProverState::new`](crate::ProverState::new) there, which proves its own statement
//! under the seed's transcript.

use primitives::field::F192;
use std::cell::{Cell, RefCell};

/// Called with each sent scalar's index and honest value; returns the value sent.
pub type ScalarTamper = Box<dyn FnMut(usize, F192) -> F192>;

/// Called at each grind with its index among this thread's grinds since it was armed, the grind's bits, the state
/// before it and the honest nonce; returns the nonce bound and sent, which must pass the grind.
pub type NonceChooser = Box<dyn FnMut(usize, u32, &crate::FiatShamirState, u64) -> u64>;

thread_local! {
    static NONCE: RefCell<Option<(NonceChooser, usize)>> = const { RefCell::new(None) };
    static ARMED: RefCell<Option<ScalarTamper>> = const { RefCell::new(None) };
    static SEED: Cell<Option<([u64; 4], [u64; 4])>> = const { Cell::new(None) };
}

/// The next prover created on this thread sends what `tamper` makes of its scalars.
pub fn arm(tamper: ScalarTamper) {
    ARMED.with(|armed| *armed.borrow_mut() = Some(tamper));
}

/// The next prover created on this thread by [`ProverState::new`](crate::ProverState::new) is seeded with `iv` and
/// `public_input` instead of its own.
pub fn arm_seed(iv: [u64; 4], public_input: [u64; 4]) {
    SEED.set(Some((iv, public_input)));
}

/// Every grind on this thread sends the nonce `chooser` picks, until [`disarm`].
pub fn arm_nonce(chooser: NonceChooser) {
    NONCE.with(|nonce| *nonce.borrow_mut() = Some((chooser, 0)));
}

pub(crate) fn choose(bits: u32, unground: &crate::FiatShamirState, honest: u64) -> u64 {
    NONCE.with(|nonce| match nonce.borrow_mut().as_mut() {
        Some((chooser, grinds)) => {
            *grinds += 1;
            chooser(*grinds - 1, bits, unground, honest)
        }
        None => honest,
    })
}

/// Drops an edit or a seed no prover took.
pub fn disarm() {
    NONCE.with(|nonce| nonce.borrow_mut().take());
    ARMED.with(|armed| armed.borrow_mut().take());
    SEED.take();
}

pub(crate) fn take() -> Option<ScalarTamper> {
    ARMED.with(|armed| armed.borrow_mut().take())
}

pub(crate) fn take_seed() -> Option<([u64; 4], [u64; 4])> {
    SEED.take()
}
