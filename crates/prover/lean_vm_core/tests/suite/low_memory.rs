//! The memory modes (`BaseProver::set_memory`, `set_low_memory`) change no proof.

use crate::fixture::chain;
use lean_vm_core::cpu::{prove, verify};
use lean_vm_core::{BaseProver, Memory};

/// The fixture's program at two lengths, proved in each memory mode: the same bytes, which verify. The mode is the
/// process's. No other test of this binary sets it, each other test checks only what every mode proves the same, and
/// this test sets [`Memory::Full`] again at its end.
#[test]
fn every_memory_mode_proves_the_same() {
    for loop_steps in [5000, 16_384] {
        let (program, public_input) = chain(loop_steps);
        let proofs = [Memory::Full, Memory::Medium, Memory::Low].map(|memory| {
            BaseProver::set_memory(memory);
            prove(&program, &[], public_input, 1)
                .expect("an honest execution proves")
                .0
        });
        BaseProver::set_low_memory(true);
        let low_again = prove(&program, &[], public_input, 1)
            .expect("an honest execution proves")
            .0;
        BaseProver::set_low_memory(false);
        let [full, medium, low] = proofs;
        assert!(full == medium, "{loop_steps} steps: the medium mode changed the proof");
        assert!(full == low, "{loop_steps} steps: the low mode changed the proof");
        assert!(
            low == low_again,
            "{loop_steps} steps: set_low_memory is not the low mode"
        );
        verify(&program, &public_input, &low).expect("the proof verifies");
    }
}
