//! `leanvm-fuzz-seed`: the deterministic child store, seed corpora, AFL++ dictionaries, and `campaign.toml` lookups.
//!
//! ```text
//! leanvm-fuzz-seed store [--profile full|smoke] [--out DIR]
//! leanvm-fuzz-seed corpus --target T --codec C --out DIR
//! leanvm-fuzz-seed dict --target T --codec C --out FILE
//! leanvm-fuzz-seed config <target> <key>
//! ```

use ::isa::Prover;
use aggregation::{AggregateClaims, AggregateProof};
use leanvm_fuzz::codec::{self, Codec};
use leanvm_fuzz::generate::signers::Signers;
use leanvm_fuzz::mutate::{Ctx, Mutate};
use leanvm_fuzz::recipe::*;
use leanvm_fuzz::seeds::{aggregate_seeds, child_seeds, every_witness_edit, exec, guest_seeds, isa_seeds, with_output};
use leanvm_fuzz::store::{self, Manifest, ManifestEntry};
use leanvm_fuzz::targets::aggregate::inputs;
use leanvm_fuzz::targets::guest::{agg, blobs, sphincs_n, xmss_n};
use leanvm_fuzz::{State, Target, fail_setup};
use rand::SeedableRng;
use rand::rngs::SmallRng;
use serde::Serialize;
use stable_lean_vm_core::StableProver;
use std::collections::BTreeSet;
use std::path::{Path, PathBuf};
use std::sync::Arc;

fn usage() -> ! {
    fail_setup(
        "usage: leanvm-fuzz-seed store [--profile full|smoke] [--out DIR] | corpus --target T --codec C --out DIR | \
         dict --target T --codec C --out FILE | config <target> <key>",
    )
}

/// The value of `--name` in `args`.
fn flag(args: &[String], name: &str) -> Option<String> {
    args.iter()
        .position(|a| a == name)
        .and_then(|i| args.get(i + 1))
        .cloned()
}

fn target_flag(args: &[String]) -> Target {
    flag(args, "--target")
        .and_then(|t| Target::parse(&t))
        .unwrap_or_else(|| usage())
}

fn codec_flag(args: &[String]) -> Codec {
    flag(args, "--codec")
        .and_then(|c| Codec::parse(&c))
        .unwrap_or_else(|| usage())
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    match args.first().map(String::as_str) {
        Some("store") => {
            let profile = flag(&args, "--profile").unwrap_or_else(|| "full".into());
            let out = flag(&args, "--out").map_or_else(store::dir, PathBuf::from);
            build_store(&profile, &out);
        }
        Some("corpus") => {
            let out = PathBuf::from(flag(&args, "--out").unwrap_or_else(|| usage()));
            corpus(target_flag(&args), codec_flag(&args), &out);
        }
        Some("dict") => {
            let out = PathBuf::from(flag(&args, "--out").unwrap_or_else(|| usage()));
            dict(target_flag(&args), codec_flag(&args), &out);
        }
        Some("config") => {
            let (Some(target), Some(key)) = (args.get(1), args.get(2)) else {
                usage()
            };
            match leanvm_fuzz::config::value(target, key) {
                Some(value) => println!("{value}"),
                None => std::process::exit(1),
            }
        }
        _ => usage(),
    }
}

/// How a store entry is built.
enum Kind {
    /// The recipe, its children indices into the entries before it.
    Agg(AggRecipe),
    /// A node over 16 fresh one-signature leaves.
    Fresh16,
}

struct Spec {
    description: &'static str,
    kind: Kind,
}

fn xmss_at(key: u8, leaf: u8) -> XmssSel {
    XmssSel {
        key,
        leaf,
        msg: MsgSel::Fixed(key),
    }
}

fn only(keep_xmss: u64, da: DaSel) -> OutputSel {
    OutputSel::Only {
        keep_xmss,
        keep_sphincs: 0,
        da,
        unsorted: false,
    }
}

/// The full profile, in index order.
fn full_profile() -> Vec<Spec> {
    use BlobPattern::*;
    let spec = |description, recipe| Spec {
        description,
        kind: Kind::Agg(recipe),
    };
    vec![
        spec("leaf xmss1", agg(1, xmss_n(1), vec![], None, vec![])),
        spec("leaf xmss2", agg(2, xmss_n(2), vec![], None, vec![])),
        spec("leaf sphincs1", agg(1, vec![], sphincs_n(1), None, vec![])),
        spec("leaf xmss1 sphincs1", agg(3, xmss_n(1), sphincs_n(1), None, vec![])),
        spec(
            "leaf blobs1 counter",
            agg(1, vec![], vec![], blobs(1, vec![Counter]), vec![]),
        ),
        spec(
            "leaf xmss1 blobs1 seeded",
            agg(4, xmss_n(1), vec![], blobs(1, vec![Seeded(5)]), vec![]),
        ),
        spec(
            "leaf xmss3 only 0b011",
            with_output(agg(1, xmss_n(3), vec![], None, vec![]), only(0b011, DaSel::None)),
        ),
        spec(
            "leaf xmss key 4 leaf 15",
            agg(2, vec![xmss_at(4, 15)], vec![], None, vec![]),
        ),
        spec("leaf sphincs2", agg(4, vec![], sphincs_n(2), None, vec![])),
        spec(
            "leaf xmss2 sphincs1 blobs1 zero",
            agg(2, xmss_n(2), sphincs_n(1), blobs(1, vec![Zero]), vec![]),
        ),
        spec(
            "leaf xmss1 blobs2 ones sparse",
            agg(
                1,
                xmss_n(1),
                vec![],
                blobs(2, vec![Ones, Sparse { seed: 7, nonzero: 9 }]),
                vec![],
            ),
        ),
        spec("leaf xmss4", agg(3, xmss_n(4), vec![], None, vec![])),
        spec("node [0, 2]", agg(1, vec![], vec![], None, vec![0, 2])),
        spec("node [1, 3]", agg(2, vec![], vec![], None, vec![1, 3])),
        spec("node [4, 5]", agg(3, vec![], vec![], None, vec![4, 5])),
        spec("node [6, 7, 8]", agg(4, vec![], vec![], None, vec![6, 7, 8])),
        spec(
            "node [9] xmss key 1",
            agg(1, vec![xmss_at(1, 0)], vec![], None, vec![9]),
        ),
        spec(
            "node [10, 11] only 0b0101 da child 0",
            with_output(
                agg(2, vec![], vec![], None, vec![10, 11]),
                only(0b0101, DaSel::Child(0)),
            ),
        ),
        Spec {
            description: "node over 16 fresh leaves",
            kind: Kind::Fresh16,
        },
        spec("node [12]", agg(1, vec![], vec![], None, vec![12])),
        spec("depth 2 [12, 13]", agg(1, vec![], vec![], None, vec![12, 13])),
        spec("depth 2 [14, 0]", agg(2, vec![], vec![], None, vec![14, 0])),
        spec("depth 2 [15, 16, 17]", agg(1, vec![], vec![], None, vec![15, 16, 17])),
        spec("depth 3 [20, 2]", agg(1, vec![], vec![], None, vec![20, 2])),
    ]
}

const SMOKE: [usize; 6] = [0, 2, 4, 12, 13, 20];

type Built = (AggregateClaims, AggregateProof, usize);

fn prove(signers: &Signers, recipe: &AggRecipe, children: Vec<((AggregateClaims, AggregateProof), usize)>) -> Built {
    let depth = children.iter().map(|(_, d)| d + 1).max().unwrap_or(0);
    let matrix = recipe
        .blobs
        .as_ref()
        .map(|b| Arc::new(leanvm_fuzz::generate::blobs::matrix(b)));
    let inputs = inputs(signers, children, matrix, recipe);
    let (claims, proof, _) = inputs
        .aggregate::<StableProver>(recipe.exec.log_inv_rate())
        .unwrap_or_else(|e| panic!("a store entry aggregates: {e}"));
    assert!(proof.verify(&claims), "a store entry verifies");
    (claims, proof, depth)
}

fn build_store(profile: &str, out: &Path) {
    let specs = full_profile();
    let selected: Vec<usize> = match profile {
        "full" => (0..specs.len()).collect(),
        "smoke" => SMOKE.to_vec(),
        _ => usage(),
    };
    // Every entry a selected one needs, in index order.
    let mut needed = BTreeSet::new();
    let mut stack = selected.clone();
    while let Some(i) = stack.pop() {
        if needed.insert(i)
            && let Kind::Agg(recipe) = &specs[i].kind
        {
            stack.extend(recipe.children.iter().map(|&c| usize::from(c)));
        }
    }
    StableProver::set_num_threads(0);
    StableProver::init();
    let signers = Signers::new();
    let mut built: Vec<Option<Built>> = vec![None; specs.len()];
    for &i in &needed {
        eprintln!("store: proving entry {i}: {}", specs[i].description);
        built[i] = Some(match &specs[i].kind {
            Kind::Agg(recipe) => {
                let children = recipe
                    .children
                    .iter()
                    .map(|&c| {
                        let (claims, proof, depth) = built[usize::from(c)].clone().expect("children come first");
                        ((claims, proof), depth)
                    })
                    .collect();
                prove(&signers, recipe, children)
            }
            Kind::Fresh16 => {
                let leaves = (0..16u8)
                    .map(|j| {
                        let leaf = agg(1, vec![xmss_at(j % 8, j / 8)], vec![], None, vec![]);
                        let (claims, proof, depth) = prove(&signers, &leaf, vec![]);
                        ((claims, proof), depth)
                    })
                    .collect();
                prove(&signers, &agg(1, vec![], vec![], None, vec![]), leaves)
            }
        });
    }
    std::fs::create_dir_all(out).expect("the store directory");
    let mut entries = Vec::new();
    for (index, &i) in selected.iter().enumerate() {
        let (claims, proof, depth) = built[i].as_ref().unwrap();
        std::fs::write(store::entry_path(out, index), store::encode_entry(claims, proof)).expect("a store entry");
        let rate = match &specs[i].kind {
            Kind::Agg(recipe) => recipe.exec.log_inv_rate(),
            Kind::Fresh16 => 1,
        };
        entries.push(ManifestEntry {
            index,
            depth: *depth,
            rate,
            description: specs[i].description.to_string(),
        });
    }
    let manifest = Manifest {
        protocol_version: aggregation::PROTOCOL_VERSION,
        guest_iv: store::guest_iv(),
        entries,
    };
    std::fs::write(out.join("manifest.json"), serde_json::to_vec_pretty(&manifest).unwrap()).expect("the manifest");
    eprintln!("store: {} entries in {}", selected.len(), out.display());
}

fn write_all<R: Serialize + Clamp>(mut seeds: Vec<R>, codec: Codec, out: &Path) {
    std::fs::create_dir_all(out).expect("the corpus directory");
    for (i, seed) in seeds.iter_mut().enumerate() {
        seed.clamp();
        std::fs::write(out.join(format!("seed-{i:04}")), codec::encode(codec, seed)).expect("a seed");
    }
    eprintln!("corpus: {} seeds in {}", seeds.len(), out.display());
}

/// The state the child and guest seeds need: the store, and for the guest the stable prover.
fn seed_state(target: Target) -> State {
    StableProver::set_num_threads(0);
    StableProver::init();
    State::build(target, &store::dir())
}

fn corpus(target: Target, codec: Codec, out: &Path) {
    match target {
        Target::Isa => write_all(isa_seeds(), codec, out),
        Target::Aggregate => write_all(aggregate_seeds(), codec, out),
        Target::Child => write_all(child_seeds(&seed_state(target)), codec, out),
        Target::Guest => write_all(guest_seeds(&seed_state(target)), codec, out),
    }
}

/// Every object key and string of `json`.
fn json_names(value: &serde_json::Value, names: &mut BTreeSet<String>) {
    match value {
        serde_json::Value::String(s) => {
            names.insert(s.clone());
        }
        serde_json::Value::Array(items) => items.iter().for_each(|v| json_names(v, names)),
        serde_json::Value::Object(map) => {
            for (k, v) in map {
                names.insert(k.clone());
                json_names(v, names);
            }
        }
        _ => {}
    }
}

/// The names in the seeds and in 2000 seeded mutations of them, which reach every variant.
fn recipe_names<R: Serialize + Mutate>(seeds: Vec<R>) -> BTreeSet<String> {
    let mut names = BTreeSet::new();
    let mut rng = SmallRng::seed_from_u64(0x5EED);
    let ctx = Ctx::default();
    for mut seed in seeds {
        for _ in 0..2000 / 8 {
            // Through the text: a `Value` holds no integer above `u64::MAX`, which a parsed one turns into a float.
            let value: serde_json::Value = serde_json::from_slice(&serde_json::to_vec(&seed).unwrap()).unwrap();
            json_names(&value, &mut names);
            seed.mutate(&ctx, &mut rng, &mut Vec::new());
        }
    }
    names
}

fn dict(target: Target, codec: Codec, out: &Path) {
    let mut lines = Vec::new();
    match codec {
        Codec::Json => {
            let names = match target {
                Target::Isa => recipe_names(isa_seeds()),
                Target::Aggregate => recipe_names(aggregate_seeds()),
                Target::Child => recipe_names(vec![ChildRecipe {
                    exec: exec(1),
                    base: 0,
                    claim_edits: vec![],
                    proof_edits: vec![],
                    siblings: vec![],
                    xmss: vec![],
                }]),
                Target::Guest => recipe_names(vec![GuestRecipe {
                    exec: exec(1),
                    base: 0,
                    edits: every_witness_edit(Value::Gen),
                }]),
            };
            for (i, name) in names.iter().enumerate() {
                lines.push(format!("name_{i}=\"\\\"{name}\\\"\""));
            }
            let numbers = ["0", "1", "15", "16", "255", "256", "65535", "4294967295"];
            let numbers = numbers.iter().chain(&["340282366920938463463374607431768211455"]);
            for (i, n) in numbers.enumerate() {
                lines.push(format!("number_{i}=\"{n}\""));
            }
        }
        Codec::Bin => {
            let escape = |bytes: &[u8]| bytes.iter().map(|b| format!("\\x{b:02x}")).collect::<String>();
            for k in [4u32, 8, 16, 24, 28, 30, 31] {
                for (d, v) in [("m1", (1u64 << k) - 1), ("0", 1u64 << k), ("p1", (1u64 << k) + 1)] {
                    if let Ok(v16) = u16::try_from(v) {
                        lines.push(format!("u16_{k}_{d}=\"{}\"", escape(&v16.to_le_bytes())));
                    }
                    if let Ok(v32) = u32::try_from(v) {
                        lines.push(format!("u32_{k}_{d}=\"{}\"", escape(&v32.to_le_bytes())));
                    }
                }
            }
        }
    }
    if let Some(dir) = out.parent() {
        std::fs::create_dir_all(dir).expect("the dictionary's directory");
    }
    std::fs::write(out, lines.join("\n") + "\n").expect("the dictionary");
}
