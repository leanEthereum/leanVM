//! Embedding a whole leaf circuit into another circuit's tables.
//!
//! A leaf circuit is its own bus world: its channels, its request identifiers `g^e` from `e = 1`, its Keccak table
//! and its public tuple.
//! To run it inside a host circuit, every table except its Keccak table is copied with three changes:
//! - each channel is renamed to a fresh host channel, its Keccak channels to the host's, and its public channel to a
//!   channel of the host's choosing, on which the host pushes the statement it expects;
//! - every request identifier on a Keccak channel is multiplied by `g^offset`, so the leaf's calls `g^(e + offset)`
//!   collide with no host call; identifiers on the leaf's own channels stay as they are, both sides alike;
//! - its calls join the host's Keccak table with the same scaling.
//!
//! Scaling a coordinate by a constant keeps its degree, so gated flushes stay linear, and the leaf's constraints are
//! copied untouched: the embedded tables check exactly what the leaf circuit checks.

use std::collections::HashMap;

use verifier::K;
use verifier::circuit::{Channels, Circuit, KeccakChannels, Table, gpow};

use crate::witness::{CircuitWitness, KeccakCall, TableWitness};

/// A leaf circuit relocated into a host: its tables, without its Keccak table, and how to move its witness.
#[derive(Clone, Debug)]
pub struct Embedded {
    /// The relocated tables, in the leaf's order, its Keccak table left out.
    pub tables: Vec<Table>,
    /// The leaf's Keccak table index, skipped when moving a witness.
    keccak_table: usize,
    /// `g^offset`, the factor of every relocated request identifier.
    scale: K,
}

impl Embedded {
    /// Relocate `leaf` into a host whose Keccak channels are `host_keccak`: fresh channels come from `channels`, the
    /// public tuple moves to `public`, request identifiers are scaled by `g^offset`.
    ///
    /// # Panics
    ///
    /// If a flush's first coordinate is not a constant channel.
    pub fn new(leaf: &Circuit, host_keccak: &KeccakChannels, public: K, channels: &mut Channels, offset: u64) -> Self {
        let scale = gpow(offset);
        let lk = &leaf.keccak.channels;
        let mut renamed: HashMap<K, K> = HashMap::new();
        for (from, to) in lk.inputs.iter().zip(&host_keccak.inputs) {
            renamed.insert(*from, *to);
        }
        for (from, to) in lk.outputs.iter().zip(&host_keccak.outputs) {
            renamed.insert(*from, *to);
        }
        renamed.insert(leaf.public_channel, public);
        let is_keccak = |c: K| lk.inputs.contains(&c) || lk.outputs.contains(&c);
        let tables = (leaf.tables.iter().enumerate())
            .filter(|&(t, _)| t != leaf.keccak.table)
            .map(|(_, table)| {
                let mut table = table.clone();
                for flush in &mut table.flushes {
                    let channel = flush.coords[0]
                        .terms()
                        .first()
                        .filter(|_| flush.coords[0].degree() == 0)
                        .map(|&(_, c)| c)
                        .expect("a flush names its channel with a constant");
                    let host = *renamed.entry(channel).or_insert_with(|| channels.fresh());
                    flush.coords[0] = host.into();
                    if is_keccak(channel) {
                        flush.coords[1] = &flush.coords[1] * scale;
                    }
                }
                table.name = format!("{}: {}", leaf.name, table.name);
                table
            })
            .collect();
        Self {
            tables,
            keccak_table: leaf.keccak.table,
            scale,
        }
    }

    /// The leaf's witness, moved: its tables' columns as they are, its calls with their identifiers scaled.
    pub fn witness(&self, leaf: CircuitWitness) -> (Vec<TableWitness>, Vec<KeccakCall>) {
        let tables = (leaf.tables.into_iter().enumerate())
            .filter(|&(t, _)| t != self.keccak_table)
            .map(|(_, w)| w)
            .collect();
        let calls = (leaf.keccak.into_iter())
            .map(|mut call| {
                call.req = (K(call.req) * self.scale).0;
                call
            })
            .collect();
        (tables, calls)
    }
}
