//! The recursion circuit's tables: what each kind of row holds, constrains and flushes.
//!
//! Every kind lays out its committed columns first, then its registered columns, then one affine identifier column per
//! producer slot; the column constants below name the registered columns, and the recorders that fill rows use them.
//!
//! Every table's polynomial constraints and bus flushes are compiled from Lean 4 Clean (`LeanCircuit.Circuits.RecursionTables`)
//! and loaded from `recursion_tables.lctb`.

use keccak256::STATE_LANES;
use verifier::K;
use verifier::circuit::{Expr, KeccakChannels, TableBuilder};

use crate::clean::{ChannelTag, recursion_blueprints};
use crate::programs::common::RATE_LANES;

/// `MUL`: registered identifiers of the operands `a`, `b`, `c`.
pub const MUL_ID: usize = 0;
/// `MUL`: the gate of the third operand.
pub const MUL_GATE: usize = 3;
/// `MULZ`: the constant added to `a b + c`.
pub const MULZ_CONST: usize = 4;
/// `LIN`: the identifiers of its four terms.
pub const LIN_ID: usize = 0;
/// `LIN`: their gates.
pub const LIN_GATE: usize = 4;
/// `LIN`: their coefficients, two limbs each.
pub const LIN_COEFF: usize = 8;
/// `LIN`: the constant term, two limbs.
pub const LIN_CONST: usize = 16;
/// `DUP`: the identifier it reads.
pub const DUP_IN: usize = 0;
/// `DUP`: the gates of its four copies.
pub const DUP_GATE: usize = 1;

/// The transcript rows' registered columns: the call, the call whose last nine output lanes the row starts from.
pub const SP_REQ: usize = 0;
/// The previous call.
pub const SP_PREV: usize = 1;
/// Whether each of the four absorbed slots holds a value.
pub const SP_USED: usize = 2;
/// The tag of each slot, lane `4 s + 3`.
pub const SP_TAG: usize = 6;
/// Whether each slot's value is pushed as a wire.
pub const SP_PUSH: usize = 10;
/// Whether the squeezed challenge, output lanes 0 and 1, is pushed as a wire.
pub const SP_PUSH_OUT: usize = 14;
/// `GRIND`: per bit of output lane 2, whether the grind forces it to zero.
pub const GR_MASK: usize = 15;
/// `GRIND_GATED`: wire identifier of the boolean `active` gate.
pub const GR_ACT_ID: usize = GR_MASK + 64;
/// `SPONGE` and `GRIND` committed columns: the slots' limbs, the nine carried lanes, the output lanes read.
pub const SP_SLOTS: usize = 0;
/// The carried lanes 16 to 24.
pub const SP_CAP: usize = 8;
/// The output lanes the row reads, from lane 0.
pub const SP_OUT: usize = 17;
/// `GRIND`: the bits of output lane 2.
pub const GR_BITS: usize = SP_OUT + 16;
/// `GRIND_GATED`: masked low-bits sum (`pow_low`) and boolean `active` gate.
pub const GR_LOW: usize = GR_BITS + 64;
/// `GRIND_GATED`: boolean `active` gate column.
pub const GR_ACT: usize = GR_LOW + 1;

/// `INIT`: its call, the statement call it reads the public input from, the child's Fiat-Shamir IV.
pub const IN_REQ: usize = 0;
/// The statement's call.
pub const IN_STMT: usize = 1;
/// The IV's four words.
pub const IN_IV: usize = 2;
/// Whether each public input lane is pushed as a wire.
pub const IN_PUSH: usize = 6;
/// `INIT` committed: the public input's four lanes, twelve more of the statement call's output, its own lanes 0 and 1.
pub const IN_PI: usize = 0;
/// Its own output lanes 0 and 1.
pub const IN_OUT: usize = 16;

/// `INIT_WIRE`: its call, then four wire identifiers `(iv0, iv1, pi0, pi1)`.
pub const IW_REQ: usize = 0;
/// First wire identifier of `INIT_WIRE`.
pub const IW_ID: usize = 1;
/// `INIT_WIRE` committed: IV's four lanes (two E wires), PI's four lanes (two E wires), then output lanes 0 and 1.
pub const IW_IV: usize = 0;
/// PI's four lanes.
pub const IW_PI: usize = 4;
/// Its own output lanes 0 and 1.
pub const IW_OUT: usize = 8;

/// `LEAF`: its call, the previous block's call and whether there is one.
pub const LF_REQ: usize = 0;
/// The previous block's call.
pub const LF_PREV: usize = 1;
/// Whether the block has a previous one.
pub const LF_HAS_PREV: usize = 2;
/// Whether each of the block's 17 lanes is pushed as a wire.
pub const LF_PUSH: usize = 3;
/// Whether each lane is padding.
pub const LF_IS_PAD: usize = LF_PUSH + RATE_LANES;
/// The padding value of each lane.
pub const LF_PAD: usize = LF_IS_PAD + RATE_LANES;
/// `LEAF` committed: the block's lanes, then the state it starts from.
pub const LF_STATE: usize = RATE_LANES;

/// `MERKLE`: its call, the call whose digest is its node, the identifier of its direction bit.
pub const MK_REQ: usize = 0;
/// The node's call.
pub const MK_CHILD: usize = 1;
/// The direction bit's identifier.
pub const MK_BIT: usize = 2;
/// `MERKLE` committed: the node, twelve more output lanes of its call, the sibling, the bit.
pub const MK_SIB: usize = 16;
/// The direction bit.
pub const MK_B: usize = 20;

/// `ROOT`: the top node's call, the identifiers of the root's two halves.
pub const MR_CHILD: usize = 0;
/// The halves' identifiers.
pub const MR_ID: usize = 1;
/// `ROOT_GATED`: push gates for the four digest lanes.
pub const MR_PUSH: usize = 1;

/// `CAP_DUP`: source call ID and four cloned output call IDs for the nine carried capacity lanes.
pub const CD_PREV: usize = 0;
/// First cloned call ID of `CAP_DUP`.
pub const CD_OUT: usize = 1;

/// `STREAM_BRIDGE`: channels, stream metadata, `can_emit` wire ID, and four digest push gates.
pub const SB_START_CH: usize = 0;
/// `claim_done` channel.
pub const SB_DONE_CH: usize = 1;
/// Stream identifier.
pub const SB_STREAM: usize = 2;
/// Scheme (`0 = XMSS`, `1 = SPHINCS`).
pub const SB_SCHEME: usize = 3;
/// Whether this stream is a parent output stream.
pub const SB_IS_PARENT: usize = 4;
/// Wire identifier for `can_emit`.
pub const SB_EMIT_ID: usize = 5;
/// First digest lane push gate.
pub const SB_PUSH: usize = 6;
/// `STREAM_BRIDGE` committed: `can_emit`, then the four digest lanes.
pub const SB_EMIT: usize = 0;
/// First digest lane.
pub const SB_DIGEST: usize = 1;

/// `BITS`: the identifier of the sample it decomposes, then the chunks' push gates, then the bits'.
pub const BT_ID: usize = 0;
/// The first chunk's push gate.
pub const BT_CHUNK: usize = 1;

/// `STMT`: its call, the claim list's last call, the statement's other parts.
pub const ST_REQ: usize = 0;
/// The claim list's last call.
pub const ST_LIST: usize = 1;
/// The leanSPHINCS list's digest and the DA digest, four words each.
pub const ST_PARTS: usize = 2;

/// `CLAIMS`: the child list's channel and identifier, the merged list's identifier and channel.
pub const CC_CHAN: usize = 0;
/// The claim's identifier in the child's list.
pub const CC_ID: usize = 1;
/// Its identifier in the merged list.
pub const CC_MID: usize = 2;
/// The merged list's channel.
pub const CC_MCHAN: usize = 3;

/// A kind of row.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    /// `a b + c`, pushed.
    Mul,
    /// `a^2`, pushed: squaring is one read.
    Sqr,
    /// `a b + c + k == 0`.
    MulZ,
    /// `sum k_i w_i + k`, pushed.
    Lin,
    /// `sum k_i w_i + k == 0`.
    LinZ,
    /// One wire read, up to four copies pushed.
    Dup,
    /// A free value, pushed.
    Hint,
    /// A transcript's first permutation: the child's IV and public input.
    Init,
    /// A transcript's first permutation whose IV and public input arrive as wires.
    InitWire,
    /// One duplex of a transcript: up to four absorbed values, a challenge squeezed.
    Sponge,
    /// A duplex that absorbs a proof-of-work nonce, and checks the low bits of output lane 2.
    Grind,
    /// A duplex proof-of-work check gated by a boolean `active` wire.
    GrindGated,
    /// One Keccak-256 block of a Merkle leaf.
    Leaf,
    /// One level of a Merkle path.
    Merkle,
    /// A Merkle path's top node against the root.
    Root,
    /// Reads a Keccak call's 32-byte digest and pushes its four lanes as wires (for gated roots and statement hashes).
    RootGated,
    /// Duplicates a Keccak call's nine capacity lanes onto four fresh request IDs for rate-branched WHIR.
    CapDup,
    /// Connects a `ClaimBlock` stream's start/done bus tuples to builder wires.
    StreamBridge,
    /// The bits of a sample, and the query positions of `depth` bits it holds.
    Bits(usize),
    /// A child's statement: the hash of its parts, its public input.
    Stmt,
    /// A claim of a child's list, the same claim of the merged list.
    Claims,
}

/// A table being defined: its builder, its committed and registered columns, its identifier columns, the channels.
pub struct Def<'a> {
    /// The table's builder.
    pub t: TableBuilder,
    /// The committed columns.
    pub c: Vec<Expr>,
    /// The registered columns.
    pub r: Vec<Expr>,
    /// The identifier column of each producer slot.
    pub ids: Vec<Expr>,
    /// The wire channel.
    pub wire: K,
    /// The Keccak component's channels.
    pub keccak: &'a KeccakChannels,
}

impl Kind {
    /// Its table's name, which the circuit's Fiat-Shamir IV binds.
    pub fn name(&self) -> String {
        let name = match self {
            Self::Mul => "mul",
            Self::Sqr => "sqr",
            Self::MulZ => "mulz",
            Self::Lin => "lin",
            Self::LinZ => "linz",
            Self::Dup => "dup",
            Self::Hint => "hint",
            Self::Init => "init",
            Self::InitWire => "init_wire",
            Self::Sponge => "sponge",
            Self::Grind => "grind",
            Self::GrindGated => "grind_gated",
            Self::Leaf => "leaf",
            Self::Merkle => "merkle",
            Self::Root => "root",
            Self::RootGated => "root_gated",
            Self::CapDup => "cap_dup",
            Self::StreamBridge => "stream_bridge",
            Self::Bits(d) => return format!("bits {d}"),
            Self::Stmt => "stmt",
            Self::Claims => "claims",
        };
        name.to_owned()
    }

    /// Its committed and registered column counts.
    pub fn widths(&self) -> (usize, usize) {
        match self {
            Self::Mul => (6, 4),
            Self::Sqr => (2, 2),
            Self::MulZ => (6, 6),
            Self::Lin | Self::LinZ => (8, 18),
            Self::Dup => (2, 5),
            Self::Hint => (2, 0),
            Self::Init => (18, 10),
            Self::InitWire => (10, 5),
            Self::Sponge => (SP_OUT + 2, 15),
            Self::Grind => (GR_BITS + 64, GR_MASK + 64),
            Self::GrindGated => (GR_ACT + 1, GR_ACT_ID + 1),
            Self::Leaf => (LF_STATE + STATE_LANES, LF_PAD + RATE_LANES),
            Self::Merkle => (21, 3),
            Self::Root => (16, 3),
            Self::RootGated => (16, 5),
            Self::CapDup => (9, 5),
            Self::StreamBridge => (5, 10),
            Self::Bits(d) => (128, 1 + 128 / d + 128),
            Self::Stmt => (16, ST_PARTS + 8),
            Self::Claims => (8, 4),
        }
    }

    /// Its producer slots per row.
    pub fn slots(&self) -> u64 {
        match self {
            Self::Mul | Self::Sqr | Self::Lin | Self::Hint => 1,
            Self::Init => 4,
            Self::Dup => 4,
            Self::RootGated | Self::StreamBridge => 4,
            Self::Sponge | Self::Grind | Self::GrindGated => 5,
            Self::Leaf => RATE_LANES as u64,
            Self::Bits(d) => (128 / d + 128) as u64,
            _ => 0,
        }
    }

    /// Instantiate this table's Clean-compiled constraints and bus flushes from `recursion_tables.lctb`.
    pub fn define(&self, def: &mut Def) {
        let name = self.name();
        let bp = recursion_blueprints()
            .get(&name)
            .unwrap_or_else(|| panic!("missing Clean blueprint for recursion table '{name}'"));
        let wire = def.wire;
        let keccak = def.keccak;
        bp.apply_to_builder(&mut def.t, |tag| match tag {
            ChannelTag::Wire => wire,
            ChannelTag::KeccakIn0 => keccak.inputs[0],
            ChannelTag::KeccakIn1 => keccak.inputs[1],
            ChannelTag::KeccakOut0 => keccak.outputs[0],
            ChannelTag::KeccakOut1 => keccak.outputs[1],
            ChannelTag::KeccakOut2 => keccak.outputs[2],
            other => panic!("unexpected channel tag {other:?} in recursion table '{name}'"),
        });
    }
}
