//! Signers and honest children, proven once per campaign and kept under `ctx.dir`, verified when read.

use super::{Inputs, Node, Sphincs, Xmss, openings};
use crate::{Ctx, Finding, Source};
use aggregation::signers_cache::{get_lean_sphincs_signers, get_signers};
use aggregation::{AggregateClaims, AggregateProof};

pub const N_XMSS: usize = 64;
pub const N_SPHINCS: usize = 16;

pub struct Fixtures {
    pub xmss: Vec<Xmss>,
    pub sphincs: Vec<Sphincs>,
    /// Leaves, then nodes over them, then a node over a node: depth 1 to 3.
    pub children: Vec<Node>,
}

/// Each child: its rate, the children it takes (earlier fixtures), its raw leanXMSS and leanSPHINCS signers, its
/// leanPCS openings, its blobs, and whether it publishes only its leanXMSS claims.
type Plan = (
    usize,
    &'static [usize],
    std::ops::Range<usize>,
    std::ops::Range<usize>,
    usize,
    &'static [u64],
    bool,
);

const PLANS: &[Plan] = &[
    (1, &[], 0..8, 0..0, 0, &[], false),
    (2, &[], 0..0, 0..4, 0, &[11, 12], false),
    (3, &[], 8..12, 0..0, 3, &[], false),
    (4, &[], 4..12, 2..6, 0, &[13], false),
    (1, &[0, 1], 12..14, 0..0, 0, &[], false),
    (2, &[2, 3], 14..16, 6..7, 1, &[], false),
    (1, &[4], 16..17, 0..0, 0, &[], true),
];

impl Fixtures {
    pub fn load_or_build(ctx: &Ctx) -> Result<Self, Finding> {
        let xmss = get_signers(N_XMSS);
        let sphincs = get_lean_sphincs_signers(N_SPHINCS);
        let path = ctx.path(&format!("aggregation/children-v{}.bin", aggregation::PROTOCOL_VERSION));
        let children = match std::fs::read(&path).ok().and_then(|bytes| decode(&bytes)) {
            Some(children) if children.len() == PLANS.len() && children.iter().all(|(c, p)| p.verify(c)) => children,
            _ => {
                let children = build(&xmss, &sphincs)?;
                // Several workers may build at once: each writes whole files, and a rename is atomic.
                let tmp = path.with_extension(format!("{}", std::process::id()));
                if std::fs::write(&tmp, encode(&children)).is_ok() {
                    let _ = std::fs::rename(&tmp, &path);
                }
                children
            }
        };
        Ok(Self {
            xmss,
            sphincs,
            children,
        })
    }
}

fn build(xmss: &[Xmss], sphincs: &[Sphincs]) -> Result<Vec<Node>, Finding> {
    let mut children: Vec<Node> = Vec::new();
    for (i, &(rate, kids, ref x, ref s, pcs, blobs, only_xmss)) in PLANS.iter().enumerate() {
        let mut inputs = Inputs {
            children: kids.iter().map(|&k| children[k].clone()).collect(),
            xmss: xmss[x.clone()].to_vec(),
            sphincs: sphincs[s.clone()].to_vec(),
            lean_pcs: openings(&mut Source::from_seed(i as u64), pcs),
            blobs: blobs.to_vec(),
            only: None,
            rate,
        };
        if only_xmss {
            let all = inputs.all_claims();
            inputs.only = Some(AggregateClaims {
                lean_xmss: all.lean_xmss,
                ..Default::default()
            });
        }
        let node = inputs.aggregate().map_err(|e| {
            Finding::high(
                "fixture: an honest child does not aggregate",
                format!("child {i}: {e} ({})", inputs.describe()),
            )
        })?;
        if !node.1.verify(&node.0) {
            return Err(Finding::high(
                "fixture: an honest child does not verify",
                format!("child {i}"),
            ));
        }
        children.push(node);
    }
    Ok(children)
}

fn encode(children: &[Node]) -> Vec<u8> {
    let mut out = Vec::new();
    for (claims, proof) in children {
        for part in [claims.to_bytes(), proof.to_bytes()] {
            out.extend((part.len() as u64).to_le_bytes());
            out.extend(part);
        }
    }
    out
}

fn decode(mut bytes: &[u8]) -> Option<Vec<Node>> {
    let mut part = || {
        let (len, rest) = bytes.split_first_chunk::<8>()?;
        let (part, rest) = rest.split_at_checked(usize::try_from(u64::from_le_bytes(*len)).ok()?)?;
        bytes = rest;
        Some(part)
    };
    let mut children = Vec::new();
    while let Some(claims) = part() {
        let proof = part()?;
        children.push((AggregateClaims::from_bytes(claims)?, AggregateProof::from_bytes(proof)?));
    }
    Some(children)
}
