//! `circuit-fixtures <dir>`: the fixtures `scripts/vectors.sh` runs through the Lean verifier (`circuit-verify`).
//!
//! For each circuit of `circuits.rs`, an honest proof by the Rust prover (`lean_circuit::prove`) in its structured
//! form, four files under `<dir>/<fixture>/`:
//!
//! * `circuit.lcir`: the circuit's `LCIR1` bytes (the artifact's, or `encode_circuit`'s);
//! * `public.bin`: the 32-byte public input;
//! * `stream.bin`: the proof's scalars, 16 bytes each, two little-endian limbs;
//! * `merkle_phases.bin`: its Merkle openings, a `u32` phase count; per phase a `u32` path count; per path its `u64`
//!   position, its leaf's `u32` length and `u64` words, its siblings' `u32` count and 32 bytes each.
//!
//! Then mutations of it, each one file changed and written under `<dir>/<fixture>/mut-<n>/`: a bit of the public
//! input, of scalars spread over the stream and of random bytes of it, of the Merkle openings' first and last bytes
//! and random bytes of them, the stream one scalar shorter or longer, and a bit of the circuit's name and of random
//! bytes of the circuit (a column's name or a flush's label, which the Fiat-Shamir IV does not bind, leaves the proof
//! valid).
//!
//! Each fixture also has its circuit written whole (`circuit.vcir`, `encode.rs`) beside its honest proof, which both
//! verifiers must accept. Then malformed variants of `features` (`circuits::malformed`), each breaking one rule of
//! `Circuit::validate`, under `<dir>/malformed/<n>/`: written by `encode::lcir_unchecked` when `LCIR1` can express
//! them, and whole, each beside `features`' honest proof, which both verifiers must reject as a malformed circuit.
//!
//! Every case's verdict is the Rust verifier's on the files as written: the circuit decoded (`decode_circuit`, or
//! `encode::read_whole`), the proof read back, then `verify_circuit`; a panic is a verdict of its own.
//! `<dir>/cases.tsv` has a line per case: its label, its four paths, its verdict (`accept`, `reject <reason>` or
//! `panic <message>`), tab-separated.

mod circuits;
mod encode;

use std::panic::{AssertUnwindSafe, catch_unwind};
use std::path::{Path, PathBuf};
use std::time::Instant;

use lean_circuit::clean::{decode_circuit, encode_circuit};
use lean_circuit::{check, prove};
use verifier::circuit::verify_circuit;
use verifier::{E, K, MerklePath, Proof};

const FILES: [&str; 4] = ["circuit.lcir", "public.bin", "stream.bin", "merkle_phases.bin"];

fn stream_bytes(stream: &[E]) -> Vec<u8> {
    stream
        .iter()
        .flat_map(|e| [e.c0.to_le_bytes(), e.c1.to_le_bytes()])
        .flatten()
        .collect()
}

fn phases_bytes(phases: &[Vec<MerklePath>]) -> Vec<u8> {
    let mut out = Vec::new();
    let count = |out: &mut Vec<u8>, n: usize| out.extend(u32::try_from(n).expect("a u32 count").to_le_bytes());
    count(&mut out, phases.len());
    for phase in phases {
        count(&mut out, phase.len());
        for path in phase {
            out.extend(path.leaf_index.to_le_bytes());
            count(&mut out, path.leaf.len());
            for word in &path.leaf {
                out.extend(word.0.to_le_bytes());
            }
            count(&mut out, path.siblings.len());
            for sibling in &path.siblings {
                out.extend(sibling);
            }
        }
    }
    out
}

/// A reader of the files' bytes, `None` past their end.
struct Reader<'a>(&'a [u8]);

impl<'a> Reader<'a> {
    fn bytes(&mut self, length: usize) -> Option<&'a [u8]> {
        let (head, rest) = self.0.split_at_checked(length)?;
        self.0 = rest;
        Some(head)
    }

    fn u32(&mut self) -> Option<usize> {
        Some(u32::from_le_bytes(self.bytes(4)?.try_into().ok()?) as usize)
    }

    fn u64(&mut self) -> Option<u64> {
        Some(u64::from_le_bytes(self.bytes(8)?.try_into().ok()?))
    }
}

fn read_stream(bytes: &[u8]) -> Option<Vec<E>> {
    if !bytes.len().is_multiple_of(16) {
        return None;
    }
    let mut reader = Reader(bytes);
    (0..bytes.len() / 16)
        .map(|_| {
            Some(E {
                c0: reader.u64()?,
                c1: reader.u64()?,
            })
        })
        .collect()
}

fn read_phases(bytes: &[u8]) -> Option<Vec<Vec<MerklePath>>> {
    let mut r = Reader(bytes);
    let mut phases = Vec::new();
    for _ in 0..r.u32()? {
        let mut phase = Vec::new();
        for _ in 0..r.u32()? {
            let leaf_index = r.u64()?;
            let leaf = (0..r.u32()?).map(|_| r.u64().map(K)).collect::<Option<Vec<K>>>()?;
            let siblings = (0..r.u32()?)
                .map(|_| r.bytes(32).map(|s| s.try_into().expect("32 bytes")))
                .collect::<Option<Vec<[u8; 32]>>>()?;
            phase.push(MerklePath {
                leaf_index,
                leaf,
                siblings,
            });
        }
        phases.push(phase);
    }
    r.0.is_empty().then_some(phases)
}

fn verify_files(files: &[Vec<u8>; 4]) -> Result<(), String> {
    let circuit = if files[0].starts_with(encode::WHOLE_MAGIC) {
        encode::read_whole(&files[0]).ok_or("the circuit does not decode")?
    } else {
        decode_circuit(&files[0]).map_err(|e| format!("the circuit does not decode: {e}"))?
    };
    let public: [u8; 32] = files[1][..]
        .try_into()
        .map_err(|_| "the public input is not 32 bytes")?;
    let stream = read_stream(&files[2]).ok_or("the stream does not decode")?;
    let merkle_openings = read_phases(&files[3]).ok_or("the Merkle phases do not decode")?;
    verify_circuit(
        &circuit,
        &public,
        &Proof {
            stream,
            merkle_openings,
        },
    )
    .map_err(|e| e.to_string())
}

/// The Rust verifier's verdict on a case's four files.
fn verdict(paths: &[PathBuf; 4]) -> String {
    let files = paths.each_ref().map(|p| std::fs::read(p).expect("read a case file"));
    match catch_unwind(AssertUnwindSafe(|| verify_files(&files))) {
        Ok(Ok(())) => "accept".into(),
        Ok(Err(reason)) => format!("reject {}", reason.replace(['\n', '\t'], " ")),
        Err(payload) => {
            let message = (payload.downcast_ref::<String>().cloned())
                .or_else(|| payload.downcast_ref::<&str>().map(|s| s.to_string()))
                .unwrap_or_else(|| "a panic without a message".into());
            format!("panic {}", message.replace(['\n', '\t'], " "))
        }
    }
}

/// SplitMix64: the mutations' positions, the same on every run.
struct Positions(u64);

impl Positions {
    fn below(&mut self, n: usize) -> usize {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        ((z ^ (z >> 31)) % n as u64) as usize
    }
}

/// An edit of one of the four files: a bit flipped at a byte, or its new bytes.
enum Edit {
    Flip { file: usize, at: usize, bit: u8 },
    Replace { file: usize, bytes: Vec<u8> },
}

/// The mutations of an honest case, each with its label.
fn mutations(files: &[Vec<u8>; 4], seed: u64) -> Vec<(String, Edit)> {
    let flip = |file: usize, at: usize, bit: u8| {
        (
            format!("{} byte {at} bit {bit}", FILES[file]),
            Edit::Flip { file, at, bit },
        )
    };
    let mut out = vec![flip(1, 0, 0), flip(1, 31, 7)];
    let stream = files[2].len();
    let scalars = stream / 16;
    for i in 0..12 {
        out.push(flip(2, 16 * (scalars * i / 12), 0));
    }
    for i in [1, 5, 9] {
        out.push(flip(2, 16 * (scalars * i / 12) + 15, 7));
    }
    out.push(flip(2, stream - 1, 7));
    let mut positions = Positions(seed);
    for _ in 0..6 {
        let (at, bit) = (positions.below(stream), positions.below(8) as u8);
        out.push(flip(2, at, bit));
    }
    out.push((
        "stream one scalar shorter".into(),
        Edit::Replace {
            file: 2,
            bytes: files[2][..stream - 16].to_vec(),
        },
    ));
    let mut longer = files[2].clone();
    longer.extend([0u8; 16]);
    out.push((
        "stream one scalar longer".into(),
        Edit::Replace { file: 2, bytes: longer },
    ));
    let phases = files[3].len();
    out.push(flip(3, 0, 0));
    out.push(flip(3, phases - 1, 0));
    for _ in 0..8 {
        let (at, bit) = (positions.below(phases), positions.below(8) as u8);
        out.push(flip(3, at, bit));
    }
    // The circuit's name, after the magic and its length.
    out.push(flip(0, 12, 0));
    for _ in 0..8 {
        let (at, bit) = (positions.below(files[0].len()), positions.below(8) as u8);
        out.push(flip(0, at, bit));
    }
    out
}

fn write(path: &Path, bytes: &[u8]) {
    std::fs::write(path, bytes).unwrap_or_else(|e| panic!("write {}: {e}", path.display()));
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let [out] = args.as_slice() else {
        eprintln!("usage: circuit-fixtures <dir>");
        std::process::exit(2);
    };
    let out = PathBuf::from(out);
    std::fs::create_dir_all(&out).expect("create the fixtures' directory");
    let fixtures = [
        circuits::toy_chain(5, false, 1),
        circuits::toy_chain(37, true, 2),
        circuits::toy_chain(512, false, 1),
        circuits::clean_sample(1),
        circuits::features(1),
        circuits::features(3),
        circuits::many_columns(1),
        circuits::fixed_da(1),
    ];
    let mut cases = String::new();
    let mut line = |label: &str, paths: &[PathBuf; 4]| {
        let verdict = verdict(paths);
        let paths: Vec<String> = paths.iter().map(|p| p.display().to_string()).collect();
        cases.push_str(&format!("{label}\t{}\t{verdict}\n", paths.join("\t")));
        verdict
    };
    let mut features: Option<(verifier::circuit::Circuit, [PathBuf; 4])> = None;
    for (index, mut fixture) in fixtures.into_iter().enumerate() {
        if fixture.name == "features" && fixture.log_inv_rate != 1 {
            fixture.name = format!("features-rate-{}", fixture.log_inv_rate);
        }
        if let Err(errors) = check(&fixture.circuit, &fixture.witness, &fixture.public) {
            panic!("{}: the witness fails its circuit: {}", fixture.name, errors[0]);
        }
        let start = Instant::now();
        let (proof, _) = prove(
            &fixture.circuit,
            &fixture.witness,
            &fixture.public,
            fixture.log_inv_rate,
        )
        .unwrap_or_else(|e| panic!("{}: {e:?}", fixture.name));
        eprintln!("{}: proved in {:.1?}", fixture.name, start.elapsed());
        let lcir = match fixture.lcir {
            Some(bytes) => bytes.to_vec(),
            None => encode_circuit(&fixture.circuit).expect("the circuit encodes"),
        };
        let files = [
            lcir,
            fixture.public.to_vec(),
            stream_bytes(&proof.stream),
            phases_bytes(&proof.merkle_openings),
        ];
        let dir = out.join(&fixture.name);
        std::fs::create_dir_all(&dir).expect("create a fixture's directory");
        let honest: [PathBuf; 4] = std::array::from_fn(|f| dir.join(FILES[f]));
        for (path, bytes) in honest.iter().zip(&files) {
            write(path, bytes);
        }
        let name = fixture.name.clone();
        assert_eq!(
            line(&format!("{name}: honest"), &honest),
            "accept",
            "{name}: the honest proof verifies"
        );
        let whole = encode::whole(&fixture.circuit);
        assert!(
            encode::read_whole(&whole).as_ref() == Some(&fixture.circuit),
            "{name}: the whole circuit reads back"
        );
        let mut whole_paths = honest.clone();
        whole_paths[0] = dir.join("circuit.vcir");
        write(&whole_paths[0], &whole);
        assert_eq!(
            line(&format!("{name}: honest, the circuit whole"), &whole_paths),
            "accept",
            "{name}: the honest proof verifies against the whole circuit"
        );
        if name == "features" {
            features = Some((fixture.circuit.clone(), honest.clone()));
        }
        if name == "many-columns" {
            let layout = verifier::circuit::CircuitLayout::new(&fixture.circuit).expect("a layout");
            let claims = verifier::circuit::stacked_claims(&layout);
            assert!(claims > verifier::MAX_STACKED_CLAIMS, "{name}: {claims} stacked claims");
        }
        if name == "toy-chain-512" {
            let keccak = &fixture.circuit.tables[fixture.circuit.keccak.table];
            assert_eq!(
                keccak.rows,
                1 << keccak.log_height,
                "{name}: no padding row in the Keccak table"
            );
        }
        for (n, (label, edit)) in mutations(&files, index as u64 + 1).into_iter().enumerate() {
            let (file, bytes) = match edit {
                Edit::Flip { file, at, bit } => {
                    let mut bytes = files[file].clone();
                    bytes[at] ^= 1 << bit;
                    (file, bytes)
                }
                Edit::Replace { file, bytes } => (file, bytes),
            };
            let mutated = dir.join(format!("mut-{n}"));
            std::fs::create_dir_all(&mutated).expect("create a mutation's directory");
            let mut paths = honest.clone();
            paths[file] = mutated.join(FILES[file]);
            write(&paths[file], &bytes);
            line(&format!("{name}: {label}"), &paths);
        }
    }
    let (circuit, honest) = features.expect("the features fixture");
    for (n, case) in circuits::malformed(&circuit).into_iter().enumerate() {
        let dir = out.join("malformed").join(n.to_string());
        std::fs::create_dir_all(&dir).expect("create a malformed case's directory");
        let mut forms = vec![("circuit.vcir", encode::whole(&case.circuit))];
        if case.lcir {
            forms.push(("circuit.lcir", encode::lcir_unchecked(&case.circuit)));
        }
        for (file, bytes) in forms {
            let mut paths = honest.clone();
            paths[0] = dir.join(file);
            write(&paths[0], &bytes);
            let verdict = line(&format!("malformed ({file}): {}", case.label), &paths);
            assert!(
                verdict.starts_with("reject the circuit"),
                "malformed ({file}): {}: {verdict}",
                case.label
            );
        }
    }
    write(&out.join("cases.tsv"), cases.as_bytes());
}
