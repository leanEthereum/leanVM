//! leanXMSS known answers, pinning the byte encodings and the leaf index beside the signature
//! against regressions.
//!
//! The known answers are `crates/lean_xmss`'s, which its tests generate and check: in
//! `crates/lean_xmss/.../known_answer.hex` a public key, then a signature of the message `7i + 3`
//! (reduced mod 256) at leaf index `0xA5C37E19`; in `known_answer_rejects.hex` one case per line, a
//! name, a leaf index in decimal, then a public key, a message and a signature in hex, each of
//! which the scheme rejects.

use lean_pq::xmss::{LeafIndex, PublicKey, Signature};
use lean_pq::{Error, Message};

const KNOWN_ANSWER: &str = "crates/lean_xmss/tests/lean_xmss/known_answer.hex";
const REJECTS: &str = "crates/lean_xmss/tests/lean_xmss/known_answer_rejects.hex";

/// The known answer's leaf index, which its file does not hold.
const KNOWN_LEAF_INDEX: LeafIndex = 0xA5C3_7E19;

/// The known answer's message: `7i + 3`.
fn message() -> Message {
    std::array::from_fn(|i| u8::try_from((7 * i + 3) % 256).unwrap())
}

/// Reads a fixture, by its path from the repository root.
fn read(path: &str) -> String {
    std::fs::read_to_string(format!("{}/../../{path}", env!("CARGO_MANIFEST_DIR"))).unwrap()
}

fn unhex(hex: &str) -> Vec<u8> {
    (0..hex.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&hex[i..i + 2], 16).unwrap())
        .collect()
}

#[test]
fn the_known_answer_verifies_at_its_leaf_index_only() {
    let text = read(KNOWN_ANSWER);
    let mut lines = text.split_whitespace().map(unhex);
    let public_key = PublicKey::from_bytes(&lines.next().unwrap()).unwrap();
    let bytes = lines.next().unwrap();

    let signature = Signature::from_bytes(KNOWN_LEAF_INDEX, &bytes).unwrap();
    assert_eq!(signature.leaf_index(), KNOWN_LEAF_INDEX);
    assert_eq!(&signature.to_bytes()[..], &bytes[..]);
    public_key.verify(&message(), &signature).unwrap();

    // The same bytes at the next leaf index do not verify: the digest binds the leaf index.
    let moved = Signature::from_bytes(KNOWN_LEAF_INDEX + 1, &bytes).unwrap();
    assert_eq!(
        public_key.verify(&message(), &moved),
        Err(Error::XmssVerify {
            leaf_index: KNOWN_LEAF_INDEX + 1
        })
    );
}

#[test]
fn every_rejected_case_is_rejected() {
    let text = read(REJECTS);
    for line in text.lines() {
        let (name, rest) = line.split_once(' ').unwrap();
        let (leaf_index, hex) = rest.split_once(' ').unwrap();
        let leaf_index: LeafIndex = leaf_index.parse().unwrap();
        let case = unhex(&hex.replace(' ', ""));
        let (public_key, rest) = case.split_at(lean_pq::PUBLIC_KEY_LEN);
        let (message, signature) = rest.split_at(lean_pq::MESSAGE_LEN);

        let public_key = PublicKey::from_bytes(public_key).unwrap();
        let signature = Signature::from_bytes(leaf_index, signature).unwrap();
        let verdict = public_key.verify(message.try_into().unwrap(), &signature);
        assert_eq!(verdict, Err(Error::XmssVerify { leaf_index }), "{name}");
    }
}
