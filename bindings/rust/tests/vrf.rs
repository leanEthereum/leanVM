//! VRF keys and proofs.

use std::fmt::Write;

use lean_pq::vrf::{verify, Key};
use lean_pq::Error;

#[test]
fn proofs_open_under_the_root_and_nowhere_else() {
    let key = Key::pruned([1; 32], 10..=19).unwrap();
    let root = key.root();
    for slot in 10..=19 {
        let proof = key.proof(slot).unwrap();
        verify(&root, slot.into(), &proof).unwrap();
        let next = u64::from(slot) + 1;
        assert_eq!(
            verify(&root, next, &proof),
            Err(Error::VrfVerify { slot: next })
        );
    }
}

/// The root every binding's tests pin.
#[test]
fn shared_vector() {
    let key = Key::pruned([9; 32], 100..=199).unwrap();
    let root = key.root().iter().fold(String::new(), |mut hex, byte| {
        write!(hex, "{byte:02x}").unwrap();
        hex
    });
    assert_eq!(
        root,
        "7ceb04e3aeec914e9a1b97242e35cd77040a0585a85e44e87aaf217fe81494d340caab218024afca"
    );
}

#[test]
fn rejects_bad_ranges_and_slots_outside_the_range() {
    #[allow(clippy::reversed_empty_ranges)]
    let empty = 5..=4;
    assert_eq!(
        Key::pruned([1; 32], empty).unwrap_err(),
        Error::InvalidVrfRange { first: 5, last: 4 }
    );
    let key = Key::pruned([1; 32], 10..=19).unwrap();
    assert_eq!(key.proof(20).unwrap_err(), Error::VrfSlot { slot: 20 });
    assert_eq!(key.proof(9).unwrap_err(), Error::VrfSlot { slot: 9 });
}

#[test]
fn loads_from_its_cache() {
    let key = Key::pruned([9; 32], 100..=199).unwrap();
    let cache = key.cache_to_bytes();
    let loaded = Key::from_cache_bytes([9; 32], &key.root(), &cache).unwrap();
    assert_eq!(loaded.proof(150).unwrap(), key.proof(150).unwrap());
    assert_eq!(
        Key::from_cache_bytes([9; 32], &key.root(), &cache[1..]).unwrap_err(),
        Error::InvalidVrfCache
    );
    assert!(Key::from_cache_bytes([9; 32], &[0; 40], &cache).is_err());
}
