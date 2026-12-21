//! Prints the known answers of the prover's transcript, which `check-transcript-kat` runs the Lean specification on
//! (`formal/Proofs/lean_prover_asm/cli/CheckTranscriptKat.lean`). A line is a step and the state it leaves:
//!
//! - `layout <size> <ground> <state> <n_pending>`: `size_of` a state and its fields' offsets, in decimal.
//! - `new <iv> <public_input> <state>`: `FiatShamirState::new`.
//! - `observe <x> <state>`: `FiatShamirState::observe`.
//! - `sample <challenge> <state>`: `FiatShamirState::sample`.
//! - `absorb_nonce <nonce> <state>`: `FiatShamirState::absorb_nonce`.
//! - `proof <bytes>`: `ProverState::into_proof` of the steps since the last `new`.
//!
//! Every other field is the hex of bytes in memory order, words little-endian. The 24 bytes after the tag of an
//! absent `ground` are not the state's, and print as zeros.
//!
//! The state whose bytes are printed is `state.rs` compiled here as a module, as `formal/Bridge/rustc/transcript.rs` compiles it,
//! since its fields are private to `fiat_shamir_prover`. The first run takes each step on the crate's
//! `FiatShamirState<[u64; 3]>` and `ProverState<E, Sequential>` too, and stops unless the three draw the same
//! challenges.

use std::fmt::Write;
use std::mem::{offset_of, size_of};

use fiat_shamir_prover::{FiatShamirState, ProverState, Scalar, Sequential};
use verifier::E;

#[path = "../../../../../../crates/fiat_shamir_prover/src/state.rs"]
mod state;

/// The state `formal/Bridge/rustc/transcript.rs` compiles.
type State = state::FiatShamirState<[u64; 3]>;

const SIZE: usize = size_of::<State>();
const GROUND: usize = offset_of!(State, ground);
const LANES: usize = offset_of!(State, state);
const N_PENDING: usize = offset_of!(State, n_pending);

// `ground` is a tag word and three limbs, which `tag` reads.
const _: () = assert!(size_of::<Option<[u64; 3]>>() == 32 && size_of::<FiatShamirState<[u64; 3]>>() == SIZE);

fn hex(bytes: impl IntoIterator<Item = u8>) -> String {
    bytes.into_iter().fold(String::new(), |mut s, b| {
        write!(s, "{b:02x}").unwrap();
        s
    })
}

fn words(words: &[u64]) -> String {
    hex(words.iter().flat_map(|w| w.to_le_bytes()))
}

/// The first word of `ground`, its tag.
fn tag(fs: &State) -> u64 {
    // SAFETY: an `Option<[u64; 3]>` is 32 bytes at a word's alignment, so its tag is its first word.
    unsafe { (&raw const fs.ground).cast::<u64>().read() }
}

/// The state's bytes, each field at its offset.
fn bytes(fs: &State) -> String {
    let mut bytes = [0u8; SIZE];
    let mut put = |at: usize, words: &[u64]| {
        for (i, w) in words.iter().enumerate() {
            bytes[at + 8 * i..at + 8 * i + 8].copy_from_slice(&w.to_le_bytes());
        }
    };
    put(GROUND, &[tag(fs)]);
    if let Some(limbs) = fs.ground {
        put(GROUND + 8, &limbs);
    }
    put(LANES, &fs.state);
    put(N_PENDING, &[fs.n_pending as u64]);
    hex(bytes)
}

/// The crate's state and its prover's.
type Others = (FiatShamirState<[u64; 3]>, ProverState<E, Sequential>);

/// The state under test, and the crate's two on the same steps.
struct Run {
    fs: State,
    others: Option<Others>,
}

impl Run {
    fn new(iv: [u64; 4], public_input: [u64; 4], with_crate: bool) -> Self {
        let fs = State::new(iv, public_input);
        println!("new {} {} {}", words(&iv), words(&public_input), bytes(&fs));
        let others = with_crate.then(|| {
            (
                FiatShamirState::new(iv, public_input),
                ProverState::new(iv, public_input),
            )
        });
        Self { fs, others }
    }

    fn observe(&mut self, x: [u64; 3]) {
        self.fs.observe(x);
        if let Some((fs, prover)) = &mut self.others {
            fs.observe(x);
            prover.add_scalar(E::from_limbs(x));
        }
        println!("observe {} {}", words(&x), bytes(&self.fs));
    }

    fn sample(&mut self) {
        let challenge = self.fs.sample();
        if let Some((fs, prover)) = &mut self.others {
            assert_eq!(fs.sample(), challenge);
            assert_eq!(prover.sample().to_limbs(), challenge);
        }
        println!("sample {} {}", words(&challenge), bytes(&self.fs));
    }

    fn absorb_nonce(&mut self, nonce: u64) {
        self.fs.absorb_nonce(nonce);
        println!("absorb_nonce {} {}", words(&[nonce]), bytes(&self.fs));
    }

    /// Binds the nonce the crate's grind of `bits` bits finds.
    fn grind(&mut self, bits: u32) {
        let (fs, prover) = self.others.as_mut().expect("a grind is the crate's");
        let nonce = fs.grind::<Sequential>(bits).expect("a grind of some bits");
        prover.grind(bits);
        self.absorb_nonce(nonce);
    }

    fn proof(self) {
        let (_, prover) = self.others.expect("a proof is the crate's");
        println!("proof {}", hex(prover.into_proof()));
    }
}

/// Scalar `k`, every byte of it nonzero.
fn scalar(k: u64) -> [u64; 3] {
    [1, 2, 3].map(|i| (0x0101_0101_0101_0101 * (16 * k + i)) ^ 0x8040_2010_0804_0201)
}

fn main() {
    println!("layout {SIZE} {GROUND} {LANES} {N_PENDING}");

    // The crate's states beside the one under test: every count of waiting scalars before a challenge and before a
    // grind, and a challenge after a challenge.
    let iv = verifier::Digest(keccak256::hash(b"transcript-kat")).words();
    let mut run = Run::new(
        iv,
        [
            0x0123_4567_89ab_cdef,
            0xfedc_ba98_7654_3210,
            0x0f1e_2d3c_4b5a_6978,
            1 << 63,
        ],
        true,
    );
    run.sample();
    run.sample();
    let mut k = 0;
    for n in 0..=5 {
        for _ in 0..n {
            k += 1;
            run.observe(scalar(k));
        }
        run.sample();
    }
    for n in 0..=5 {
        for _ in 0..n {
            k += 1;
            run.observe(scalar(k));
        }
        run.grind(n + 3);
        run.sample();
        run.sample();
    }
    run.proof();

    // The state under test alone, on nonces no grind finds, and a state left with scalars waiting.
    let mut run = Run::new([0; 4], [u64::MAX; 4], false);
    run.absorb_nonce(u64::MAX);
    run.sample();
    for n in 1..=4 {
        for _ in 0..n {
            k += 1;
            run.observe(scalar(k));
        }
        run.absorb_nonce(0x8877_6655_4433_2211 * n);
        run.sample();
    }
    run.observe([0; 3]);
    run.observe([u64::MAX; 3]);
}
