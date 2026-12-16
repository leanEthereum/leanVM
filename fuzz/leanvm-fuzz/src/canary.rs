//! Canaries: reachable conditions armed one at a time (`LEANVM_FUZZ_CANARY`), which panic with `CANARY <name>` when
//! they hold, so that a campaign's time to reach a known depth can be measured.

use crate::Target;
use crate::recipe::Region;
use crate::targets::{Kind, Outcome};
use aggregation::AggregateError;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Canary {
    IsaRate3Keccak,
    IsaBoundary,
    IsaWitnessFault,
    AggMixed,
    AggDepth2,
    ChildOpenings,
    ChildResize,
    GuestWild,
}

impl Canary {
    pub const ALL: [Canary; 8] = [
        Canary::IsaRate3Keccak,
        Canary::IsaBoundary,
        Canary::IsaWitnessFault,
        Canary::AggMixed,
        Canary::AggDepth2,
        Canary::ChildOpenings,
        Canary::ChildResize,
        Canary::GuestWild,
    ];

    pub fn name(self) -> &'static str {
        match self {
            Canary::IsaRate3Keccak => "isa-rate3-keccak",
            Canary::IsaBoundary => "isa-boundary",
            Canary::IsaWitnessFault => "isa-witness-fault",
            Canary::AggMixed => "agg-mixed",
            Canary::AggDepth2 => "agg-depth2",
            Canary::ChildOpenings => "child-openings",
            Canary::ChildResize => "child-resize",
            Canary::GuestWild => "guest-wild",
        }
    }

    pub fn target(self) -> Target {
        match self {
            Canary::IsaRate3Keccak | Canary::IsaBoundary | Canary::IsaWitnessFault => Target::Isa,
            Canary::AggMixed | Canary::AggDepth2 => Target::Aggregate,
            Canary::ChildOpenings | Canary::ChildResize => Target::Child,
            Canary::GuestWild => Target::Guest,
        }
    }

    fn holds(self, outcome: &Outcome) -> bool {
        let at_least_6 = |h: usize, d: usize| h >= d && (h - d).is_power_of_two() && (h - d).trailing_zeros() >= 6;
        match (self, &outcome.kind) {
            (Canary::IsaRate3Keccak, Kind::Proved { stats, rate, .. }) => *rate == 3 && stats.table_heights[5] >= 1,
            (Canary::IsaBoundary, Kind::Proved { stats, .. }) => {
                let h = &stats.table_heights;
                (0..h.len()).any(|t| at_least_6(h[t], 1) && (0..h.len()).any(|u| u != t && at_least_6(h[u], 0)))
            }
            (Canary::IsaWitnessFault, Kind::ProveErr { message }) => outcome.generated && message.contains("witness"),
            (Canary::AggMixed, Kind::Proved { .. }) => outcome
                .agg
                .as_ref()
                .is_some_and(|f| f.xmss >= 1 && f.sphincs >= 1 && f.blobs && f.only),
            (Canary::AggDepth2, Kind::Proved { .. }) => outcome
                .agg
                .as_ref()
                .is_some_and(|f| f.max_child_depth >= 2 && f.xmss >= 1),
            (Canary::ChildOpenings, Kind::Child { result, regions, .. }) => {
                *result == Err(AggregateError::ProvingFailed) && regions.contains(&Region::Openings)
            }
            (
                Canary::ChildResize,
                Kind::Child {
                    result, resized_rows, ..
                },
            ) => *resized_rows && *result != Err(AggregateError::InvalidChild),
            (Canary::GuestWild, Kind::ProveErr { message }) => message.contains("wild pointer"),
            _ => false,
        }
    }
}

/// The canary `LEANVM_FUZZ_CANARY` names, if any. Exits with code 2 on an unknown name or one of another target.
pub fn from_env(target: Target) -> Option<Canary> {
    let name = std::env::var("LEANVM_FUZZ_CANARY").ok().filter(|n| !n.is_empty())?;
    let names: Vec<&str> = Canary::ALL.iter().map(|c| c.name()).collect();
    let canary = Canary::ALL
        .into_iter()
        .find(|c| c.name() == name)
        .unwrap_or_else(|| crate::fail_setup(&format!("unknown canary `{name}`; known: {}", names.join(","))));
    if canary.target() != target {
        crate::fail_setup(&format!("canary `{name}` is for the {} target", canary.target().name()));
    }
    Some(canary)
}

pub fn check(canary: Option<Canary>, outcome: &Outcome) {
    if let Some(canary) = canary
        && canary.holds(outcome)
    {
        panic!("CANARY {}", canary.name());
    }
}
