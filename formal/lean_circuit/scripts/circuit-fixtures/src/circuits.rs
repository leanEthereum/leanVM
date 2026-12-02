//! The fixtures' circuits and their witnesses: `crates/lean_circuit`'s test circuits (`tests/suite/toy.rs`,
//! `tests/suite/clean.rs`), one more that has every kind of column and flush the verifier treats apart, and the
//! production fixed-key LeanDA circuit (`clean_artifacts/fixed_da.lcir`).

use lean_circuit::CircuitWitness;
use lean_circuit::clean::{FIXED_DA_LCIR, decode_circuit};
use lean_circuit::programs::da::FixedDaCircuit;
use verifier::K;
use verifier::circuit::{
    CallOutput, Channels, Circuit, Column, Direction, Expr, KeccakChannels, KeccakSpec, Separable, Structure,
    TableBuilder, gpow, keccak_call, keccak_component,
};

/// A circuit to prove: its name, its `LCIR1` bytes when they are an artifact (otherwise `encode_circuit`'s), the
/// circuit, a witness, the public input and the commitment's rate.
pub struct Fixture {
    pub name: String,
    pub lcir: Option<&'static [u8]>,
    pub circuit: Circuit,
    pub witness: CircuitWitness,
    pub public: [u8; 32],
    pub log_inv_rate: usize,
}

const PAD_FIRST: u64 = 0x01;
const PAD_LAST: u64 = 0x80 << 56;

/// The Keccak-256 input of a 16-byte value: its two lanes, then the padding.
fn chain_input(value: [Expr; 2]) -> [Expr; 25] {
    let [v0, v1] = value;
    std::array::from_fn(|l| match l {
        0 => v0.clone(),
        1 => v1.clone(),
        2 => Expr::constant(K(PAD_FIRST)),
        16 => Expr::constant(K(PAD_LAST)),
        _ => Expr::zero(),
    })
}

fn public_bytes(words: [u64; 4]) -> [u8; 32] {
    let mut public = [0u8; 32];
    for (chunk, word) in public.as_chunks_mut::<8>().0.iter_mut().zip(words) {
        *chunk = word.to_le_bytes();
    }
    public
}

/// `toy.rs`: a chain of `n` Keccak-256 hashes of 16 bytes, its two ends public; `wide` calls read 16 output lanes.
pub fn toy_chain(n: u64, wide: bool, log_inv_rate: usize) -> Fixture {
    let mut channels = Channels::default();
    let public_channel = channels.fresh();
    let wire = channels.fresh();
    let keccak = KeccakChannels::new(&mut channels);

    let mut chain = TableBuilder::new("chain", n);
    let bits = chain.log_height();
    let value = chain.committed_array::<2>("value");
    let id = chain.structure("id", Structure::gpow_index(0, 1, bits));
    let next = chain.structure("next", Structure::gpow_index(1, 1, bits));
    let output = if wide {
        CallOutput::Wide(Box::new(chain.committed_array("digest")))
    } else {
        CallOutput::Digest16(chain.committed_array("digest"))
    };
    let digest: [Expr; 2] = match &output {
        CallOutput::Digest16(d) => d.clone(),
        CallOutput::Wide(d) => [d[0].clone(), d[1].clone()],
        CallOutput::Full(d) => [d[0].clone(), d[1].clone()],
    };
    keccak_call(
        &mut chain,
        &keccak,
        "step",
        &id,
        &chain_input(value.clone()),
        &output,
        None,
    );
    chain.pull(
        "wire in",
        vec![Expr::constant(wire), id, value[0].clone(), value[1].clone()],
    );
    chain.push(
        "wire out",
        vec![Expr::constant(wire), next, digest[0].clone(), digest[1].clone()],
    );

    let mut ends = TableBuilder::new("ends", 1);
    let lanes = ends.committed_array::<4>("public");
    let mut public = vec![Expr::constant(public_channel)];
    public.extend(lanes.iter().cloned());
    ends.pull("public", public);
    let at = |e: u64| Expr::constant(gpow(e));
    ends.push(
        "start",
        vec![Expr::constant(wire), at(0), lanes[0].clone(), lanes[1].clone()],
    );
    ends.pull(
        "end",
        vec![Expr::constant(wire), at(n), lanes[2].clone(), lanes[3].clone()],
    );

    let circuit = Circuit {
        name: format!("toy chain {n}{}", if wide { " wide" } else { "" }),
        tables: vec![chain.build(), ends.build(), keccak_component(&keccak, n)],
        keccak: KeccakSpec {
            table: 2,
            channels: keccak,
        },
        public_channel,
    };

    let mut w = CircuitWitness::zeros(&circuit);
    let start = [0x0123_4567_89ab_cdef, 42];
    let mut value = start;
    for row in 0..n as usize {
        w.tables[0].columns[0][row] = value[0];
        w.tables[0].columns[1][row] = value[1];
        let mut lanes = [0u64; 25];
        lanes[..2].copy_from_slice(&value);
        lanes[2] = PAD_FIRST;
        lanes[16] = PAD_LAST;
        let out = w.keccak(gpow(row as u64).0, lanes, wide, false);
        let width = if wide { 16 } else { 2 };
        for (l, &lane) in out[..width].iter().enumerate() {
            w.tables[0].columns[4 + l][row] = lane;
        }
        value = [out[0], out[1]];
    }
    let words = [start[0], start[1], value[0], value[1]];
    for (c, &word) in words.iter().enumerate() {
        w.tables[1].columns[c][0] = word;
    }
    w.finish_keccak(&circuit);
    Fixture {
        name: format!("toy-chain-{n}{}", if wide { "-wide" } else { "" }),
        lcir: None,
        circuit,
        witness: w,
        public: public_bytes(words),
        log_inv_rate,
    }
}

/// `clean.rs`'s sample: a table of products pushed on a wire, and a table hashing them with a wide call whose first
/// four output lanes are the public input.
pub fn clean_sample(log_inv_rate: usize) -> Fixture {
    let mut channels = Channels::default();
    let public_channel = channels.fresh();
    let wire_channel = channels.fresh();
    let keccak_channels = KeccakChannels::new(&mut channels);

    let rows = 4u64;
    let mut mul_tb = TableBuilder::new("clean_mul", rows);
    let bits = mul_tb.log_height();
    let idx = mul_tb.structure("idx", Structure::gpow_index(0, 1, bits));
    let a = mul_tb.committed("a");
    let b = mul_tb.committed("b");
    let c = mul_tb.committed("c");
    mul_tb.constrain(&(&a * &b + c.clone()));
    mul_tb.push("prod", vec![Expr::constant(wire_channel), idx, c.clone()]);
    let mul_table = mul_tb.build();

    let mut hash_tb = TableBuilder::new("clean_hash", 1);
    let req = hash_tb.structure("req", Structure::constant(gpow(1)));
    let vals: [Expr; 4] = hash_tb.committed_array("v");
    let out: [Expr; 16] = hash_tb.committed_array("out");
    for (i, v) in vals.iter().enumerate() {
        hash_tb.pull(
            "read_prod",
            vec![Expr::constant(wire_channel), Expr::constant(gpow(i as u64)), v.clone()],
        );
    }
    let input: [Expr; 25] = std::array::from_fn(|i| match i {
        0..=3 => vals[i].clone(),
        4 => Expr::constant(K(PAD_FIRST)),
        16 => Expr::constant(K(PAD_LAST)),
        _ => Expr::zero(),
    });
    keccak_call(
        &mut hash_tb,
        &keccak_channels,
        "hash_prods",
        &req,
        &input,
        &CallOutput::Wide(Box::new(out.clone())),
        None,
    );
    let mut public = vec![Expr::constant(public_channel)];
    public.extend(out[..4].iter().cloned());
    hash_tb.pull("public", public);
    let hash_table = hash_tb.build();

    let circuit = Circuit {
        name: "clean_roundtrip_toy".into(),
        tables: vec![mul_table, hash_table, keccak_component(&keccak_channels, 1)],
        keccak: KeccakSpec {
            table: 2,
            channels: keccak_channels,
        },
        public_channel,
    };

    let mut witness = CircuitWitness::zeros(&circuit);
    let pairs = [(3u64, 5u64), (7, 11), (13, 17), (19, 23)];
    let mut prods = [0u64; 4];
    for (row, &(x, y)) in pairs.iter().enumerate() {
        let z = (K(x) * K(y)).0;
        prods[row] = z;
        witness.tables[0].set(row, &a, x);
        witness.tables[0].set(row, &b, y);
        witness.tables[0].set(row, &c, z);
    }
    let mut k_in = [0u64; 25];
    k_in[..4].copy_from_slice(&prods);
    k_in[4] = PAD_FIRST;
    k_in[16] = PAD_LAST;
    let k_out = witness.keccak(gpow(1).0, k_in, true, false);
    for i in 0..4 {
        witness.tables[1].set(0, &vals[i], prods[i]);
    }
    for i in 0..16 {
        witness.tables[1].set(0, &out[i], k_out[i]);
    }
    witness.finish_keccak(&circuit);
    Fixture {
        name: "clean-sample".into(),
        lcir: None,
        circuit,
        witness,
        public: public_bytes([k_out[0], k_out[1], k_out[2], k_out[3]]),
        log_inv_rate,
    }
}

/// The registered column of `features`.
const REGISTERED: [u64; 5] = [3, 0, 9, 1 << 63, 7];

/// The registered gate of `features`.
const REGISTERED_GATE: [u64; 5] = [1, 1, 0, 1, 0];

/// The public words of `features` and `many_columns`.
const WORDS: [u64; 4] = [11, 22, 33, 44];

/// A table of one row pulling the public tuple, its four words committed, and hashing them in one call whose
/// 16-byte digest it commits: its builder, the words' columns and the digest's.
fn hashed_public(public_channel: K, keccak: &KeccakChannels) -> (TableBuilder, [Expr; 4], [Expr; 2]) {
    let mut ends = TableBuilder::new("ends", 1);
    let p: [Expr; 4] = ends.committed_array("public");
    let d: [Expr; 2] = ends.committed_array("digest");
    let req = ends.structure("req", Structure::constant(gpow(3)));
    let mut public = vec![Expr::constant(public_channel)];
    public.extend(p.iter().cloned());
    ends.pull("public", public);
    let input: [Expr; 25] = std::array::from_fn(|i| match i {
        0..=3 => p[i].clone(),
        4 => Expr::constant(K(PAD_FIRST)),
        16 => Expr::constant(K(PAD_LAST)),
        _ => Expr::zero(),
    });
    keccak_call(
        &mut ends,
        keccak,
        "hash",
        &req,
        &input,
        &CallOutput::Digest16(d.clone()),
        None,
    );
    (ends, p, d)
}

/// The witness of `hashed_public`'s table `t` on `WORDS`, its call recorded.
fn fill_hashed_public(w: &mut CircuitWitness, t: usize, p: &[Expr; 4], d: &[Expr; 2]) {
    let mut lanes = [0u64; 25];
    lanes[..4].copy_from_slice(&WORDS);
    lanes[4] = PAD_FIRST;
    lanes[16] = PAD_LAST;
    let out = w.keccak(gpow(3).0, lanes, false, false);
    for i in 0..4 {
        w.tables[t].set(0, &p[i], WORDS[i]);
    }
    for i in 0..2 {
        w.tables[t].set(0, &d[i], out[i]);
    }
}

/// Every kind of column and flush the verifier treats apart, on tables with padding rows: a producer of five rows
/// of eight, with a registered column, committed columns whose padding values are not zero under a constraint that
/// holds on the padding rows too, a flush gated by a committed column (pinned to zero on the padding rows by the
/// builder), a flush gated by a separable structure column (the odd rows, padding rows among them), a flush gated by
/// a registered column, and an ungated flush of the registered column; a consumer pulling each; and a table pulling
/// the public tuple and hashing it.
pub fn features(log_inv_rate: usize) -> Fixture {
    let mut channels = Channels::default();
    let public_channel = channels.fresh();
    let [gated_ch, registered_ch, odd_ch, registered_gate_ch] = std::array::from_fn(|_| channels.fresh());
    let keccak = KeccakChannels::new(&mut channels);

    let mut producer = TableBuilder::new("producer", 5);
    let bits = producer.log_height();
    let id = producer.structure("id", Structure::gpow_index(0, 1, bits));
    let registered = producer.structure("registered", Structure::registered(REGISTERED.to_vec()));
    let odd = producer.structure("odd", Structure::pattern(1, 1));
    let registered_gate = producer.structure("registered gate", Structure::registered(REGISTERED_GATE.to_vec()));
    let x = producer.committed("x");
    let y = producer.committed("y");
    let g = producer.boolean("g");
    producer.pad(&x, K(7));
    producer.pad(&y, K(7) * K(7));
    producer.constrain(&(&y + &(&x * &x)));
    let gated = vec![Expr::constant(gated_ch), id.clone(), x.clone(), y.clone()];
    producer.flush(Direction::Push, "gated".into(), gated, Some(&g));
    producer.push(
        "registered",
        vec![Expr::constant(registered_ch), id.clone(), registered],
    );
    producer.flush(
        Direction::Push,
        "odd".into(),
        vec![Expr::constant(odd_ch), id.clone(), x.clone()],
        Some(&odd),
    );
    producer.flush(
        Direction::Push,
        "registered gate".into(),
        vec![Expr::constant(registered_gate_ch), id, y.clone()],
        Some(&registered_gate),
    );

    let mut consumer = TableBuilder::new("consumer", 5);
    let id = consumer.structure("id", Structure::gpow_index(0, 1, bits));
    let odd = consumer.structure("odd", Structure::pattern(1, 1));
    let registered_gate = consumer.structure("registered gate", Structure::registered(REGISTERED_GATE.to_vec()));
    let cx = consumer.committed("x");
    let cy = consumer.committed("y");
    let r = consumer.committed("r");
    let h = consumer.boolean("h");
    let gated = vec![Expr::constant(gated_ch), id.clone(), cx.clone(), cy.clone()];
    consumer.flush(Direction::Pull, "gated".into(), gated, Some(&h));
    consumer.pull("registered", vec![Expr::constant(registered_ch), id.clone(), r.clone()]);
    consumer.flush(
        Direction::Pull,
        "odd".into(),
        vec![Expr::constant(odd_ch), id.clone(), cx.clone()],
        Some(&odd),
    );
    consumer.flush(
        Direction::Pull,
        "registered gate".into(),
        vec![Expr::constant(registered_gate_ch), id, cy.clone()],
        Some(&registered_gate),
    );

    let (ends, p, d) = hashed_public(public_channel, &keccak);
    let circuit = Circuit {
        name: "features".into(),
        tables: vec![
            producer.build(),
            consumer.build(),
            ends.build(),
            keccak_component(&keccak, 1),
        ],
        keccak: KeccakSpec {
            table: 3,
            channels: keccak,
        },
        public_channel,
    };

    let mut w = CircuitWitness::zeros(&circuit);
    let xs = [3u64, 5, 6, 9, 10];
    let gates = [1u64, 0, 1, 1, 0];
    for row in 0..5 {
        let square = (K(xs[row]) * K(xs[row])).0;
        w.tables[0].set(row, &x, xs[row]);
        w.tables[0].set(row, &y, square);
        w.tables[0].set(row, &g, gates[row]);
        w.tables[1].set(row, &cx, xs[row]);
        w.tables[1].set(row, &cy, square);
        w.tables[1].set(row, &r, REGISTERED[row]);
        w.tables[1].set(row, &h, gates[row]);
    }
    fill_hashed_public(&mut w, 2, &p, &d);
    w.finish_keccak(&circuit);
    Fixture {
        name: "features".into(),
        lcir: None,
        circuit,
        witness: w,
        public: public_bytes(WORDS),
        log_inv_rate,
    }
}

/// More than `MAX_STACKED_CLAIMS` (512) stacked claims, so that the ring switch grinds past `BATCH_GRINDING_BITS`:
/// a table of one row and 520 committed columns that pushes and pulls one tuple of them, and the public table.
pub fn many_columns(log_inv_rate: usize) -> Fixture {
    let mut channels = Channels::default();
    let public_channel = channels.fresh();
    let loop_ch = channels.fresh();
    let keccak = KeccakChannels::new(&mut channels);
    let mut wide = TableBuilder::new("wide", 1);
    let columns: Vec<Expr> = (0..520).map(|i| wide.committed(format!("c_{i}"))).collect();
    let mut tuple = vec![Expr::constant(loop_ch)];
    tuple.extend(columns[..15].iter().cloned());
    wide.push("loop", tuple.clone());
    wide.pull("loop", tuple);
    let (ends, p, d) = hashed_public(public_channel, &keccak);
    let circuit = Circuit {
        name: "many columns".into(),
        tables: vec![wide.build(), ends.build(), keccak_component(&keccak, 1)],
        keccak: KeccakSpec {
            table: 2,
            channels: keccak,
        },
        public_channel,
    };
    let mut w = CircuitWitness::zeros(&circuit);
    for (i, column) in columns.iter().enumerate() {
        w.tables[0].set(0, column, i as u64 * 0x1234_5678_9abc);
    }
    fill_hashed_public(&mut w, 1, &p, &d);
    w.finish_keccak(&circuit);
    Fixture {
        name: "many-columns".into(),
        lcir: None,
        circuit,
        witness: w,
        public: public_bytes(WORDS),
        log_inv_rate,
    }
}

/// A malformed variant of a circuit: its label, the circuit, and whether `LCIR1` can express it.
pub struct Malformed {
    pub label: &'static str,
    pub circuit: Circuit,
    pub lcir: bool,
}

/// Variants of `features` that each break one rule of `Circuit::validate`, built past every builder's checks.
pub fn malformed(features: &Circuit) -> Vec<Malformed> {
    let column = |t: usize, name: &str| {
        (features.tables[t].names.iter().position(|n| n == name)).unwrap_or_else(|| panic!("a column {name}"))
    };
    let flush = |t: usize, label: &str| {
        (features.tables[t].flushes.iter().position(|f| f.label == label)).unwrap_or_else(|| panic!("a flush {label}"))
    };
    let variant = |label: &'static str, lcir: bool, edit: &dyn Fn(&mut Circuit)| {
        let mut circuit = features.clone();
        edit(&mut circuit);
        Malformed { label, circuit, lcir }
    };
    let (g, x, padding) = (column(0, "g"), column(0, "x"), column(0, "padding row"));
    let registered = column(0, "registered");
    vec![
        variant("an unpinned committed gate", true, &|c| {
            let pin = &Expr::col(padding) * &Expr::col(g);
            c.tables[0].constraints.retain(|e| *e != pin);
        }),
        variant("a registered column longer than the rows", true, &|c| {
            c.tables[0].columns[registered] = Column::Structure(Structure::registered(vec![1, 2, 3, 4, 5, 6]));
        }),
        variant("a registered column with separable terms", false, &|c| {
            let term = Separable {
                coeff: K(1),
                factors: Vec::new(),
            };
            c.tables[0].columns[registered] =
                Column::Structure(crate::encode::registered_with_terms(REGISTERED.to_vec(), vec![term]));
        }),
        variant("a Keccak lane in a user table", false, &|c| {
            let t = &mut c.tables[0];
            t.columns.push(Column::KeccakIn(0));
            t.names.push("lane".into());
            t.padding.push(K(0));
        }),
        variant("a gated flush with a quadratic coordinate", true, &|c| {
            c.tables[0].flushes[flush(0, "gated")].coords[2] = &Expr::col(x) * &Expr::col(x);
        }),
        variant("a flush of 17 coordinates", true, &|c| {
            let coords = &mut c.tables[0].flushes[flush(0, "registered")].coords;
            coords.resize(17, Expr::col(x));
        }),
        variant("a Keccak table other than the component", false, &|c| {
            c.tables[3].constraints.pop();
        }),
        variant("no Keccak table", false, &|c| {
            c.keccak.table = 4;
        }),
    ]
}

/// The production fixed-key LeanDA circuit as the verifier loads it from its artifact, on one blob.
pub fn fixed_da(log_inv_rate: usize) -> Fixture {
    let circuit = decode_circuit(FIXED_DA_LCIR).expect("the artifact decodes");
    let da = FixedDaCircuit::new();
    let blob: lean_da::Blob = std::array::from_fn(|i| i as u128 * 0x9E37_79B9_7F4A_7C15);
    let matrix = lean_da::BlobMatrix::build(&[blob]).expect("a one-blob matrix");
    let (witness, public) = da.witness(&matrix);
    Fixture {
        name: "fixed-da-1".into(),
        lcir: Some(FIXED_DA_LCIR),
        circuit,
        witness,
        public,
        log_inv_rate,
    }
}
