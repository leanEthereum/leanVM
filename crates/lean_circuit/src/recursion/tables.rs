//! The recursion circuit's tables: what each kind of row holds, constrains and flushes.
//!
//! Every kind lays out its committed columns first, then its registered columns, then one affine identifier column per
//! producer slot; the column constants below name the registered columns, and the recorders that fill rows use them.
//!
//! Arithmetic is in the extension field `E = K[y]/(y^2 + x y + 1)`, a value two committed columns, its limbs.

use keccak256::STATE_LANES;
use verifier::K;
use verifier::circuit::{Direction, Expr, KeccakChannels, TableBuilder, keccak_inputs, keccak_output_part};

use crate::programs::common::{PAD_FIRST, PAD_LAST, RATE_LANES};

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

/// `x` in K, the generator the reduction `y^2 = x y + 1` names.
const X: K = K(2);

/// `(a0 + a1 y)(b0 + b1 y)`, both limbs.
fn e_mul(a: [&Expr; 2], b: [&Expr; 2]) -> [Expr; 2] {
    let high = a[1] * b[1];
    [&(a[0] * b[0]) + &high, &(&(a[0] * b[1]) + &(a[1] * b[0])) + &(high * X)]
}

/// `1 + g`, the complement of a bit.
fn not(g: &Expr) -> Expr {
    g.clone() + K(1)
}

impl Def<'_> {
    fn wire_tuple(&self, id: &Expr, v: [Expr; 2]) -> Vec<Expr> {
        let [v0, v1] = v;
        vec![Expr::constant(self.wire), id.clone(), v0, v1]
    }

    fn pull_wire(&mut self, label: &str, id: &Expr, v: [Expr; 2], gate: Option<&Expr>) {
        let coords = self.wire_tuple(id, v);
        self.t.flush(Direction::Pull, label.into(), coords, gate);
    }

    fn push_wire(&mut self, label: &str, id: &Expr, v: [Expr; 2], gate: Option<&Expr>) {
        let coords = self.wire_tuple(id, v);
        self.t.flush(Direction::Push, label.into(), coords, gate);
    }

    fn e(&self, column: usize) -> [Expr; 2] {
        [self.c[column].clone(), self.c[column + 1].clone()]
    }

    fn reg_e(&self, column: usize) -> [Expr; 2] {
        [self.r[column].clone(), self.r[column + 1].clone()]
    }

    fn mul(&mut self, push: bool) {
        let (a, b, c) = (self.e(0), self.e(2), self.e(4));
        let gate = self.r[MUL_GATE].clone();
        for limb in &c {
            self.t.constrain(&(&not(&gate) * limb));
        }
        let [p0, p1] = e_mul([&a[0], &a[1]], [&b[0], &b[1]]);
        let d = [p0 + c[0].clone(), p1 + c[1].clone()];
        let ids = [
            self.r[MUL_ID].clone(),
            self.r[MUL_ID + 1].clone(),
            self.r[MUL_ID + 2].clone(),
        ];
        self.pull_wire("mul: a", &ids[0], a, None);
        self.pull_wire("mul: b", &ids[1], b, None);
        self.pull_wire("mul: c", &ids[2], c, Some(&gate));
        if push {
            let id = self.ids[0].clone();
            self.push_wire("mul: out", &id, d, None);
        } else {
            let k = self.reg_e(MULZ_CONST);
            self.t.constrain(&(d[0].clone() + k[0].clone()));
            self.t.constrain(&(d[1].clone() + k[1].clone()));
        }
    }

    fn sqr(&mut self) {
        let a = self.e(0);
        let id = self.r[0].clone();
        self.pull_wire("sqr: a", &id, a.clone(), None);
        // (a0 + a1 y)^2 = a0^2 + a1^2 y^2 = a0^2 + a1^2 + x a1^2 y, plus kappa a for a registered kappa in K.
        let high = &a[1] * &a[1];
        let kappa = self.r[1].clone();
        let d = [
            &(&(&a[0] * &a[0]) + &high) + &(&kappa * &a[0]),
            &(high * X) + &(&kappa * &a[1]),
        ];
        let id = self.ids[0].clone();
        self.push_wire("sqr: out", &id, d, None);
    }

    fn lin(&mut self, push: bool) {
        let mut out = self.reg_e(LIN_CONST);
        for i in 0..4 {
            let w = self.e(2 * i);
            let gate = self.r[LIN_GATE + i].clone();
            for limb in &w {
                self.t.constrain(&(&not(&gate) * limb));
            }
            let k = self.reg_e(LIN_COEFF + 2 * i);
            let [p0, p1] = e_mul([&k[0], &k[1]], [&w[0], &w[1]]);
            out = [out[0].clone() + p0, out[1].clone() + p1];
            let id = self.r[LIN_ID + i].clone();
            self.pull_wire("lin: term", &id, w, Some(&gate));
        }
        if push {
            let id = self.ids[0].clone();
            self.push_wire("lin: out", &id, out, None);
        } else {
            self.t.constrain(&out[0]);
            self.t.constrain(&out[1]);
        }
    }

    fn dup(&mut self) {
        let v = self.e(0);
        let id = self.r[DUP_IN].clone();
        self.pull_wire("dup: in", &id, v.clone(), None);
        for s in 0..4 {
            let (id, gate) = (self.ids[s].clone(), self.r[DUP_GATE + s].clone());
            self.push_wire("dup: copy", &id, v.clone(), Some(&gate));
        }
    }

    /// The four absorbed slots, `(c0, c1, 0, tag)` each, and the nine carried lanes: the input of a duplex.
    fn duplex_input(&mut self) -> [Expr; STATE_LANES] {
        for s in 0..4 {
            let used = self.r[SP_USED + s].clone();
            for limb in self.e(SP_SLOTS + 2 * s) {
                self.t.constrain(&(&not(&used) * &limb));
            }
        }
        std::array::from_fn(|l| match l {
            0..16 => match l % 4 {
                0 | 1 => self.c[SP_SLOTS + 2 * (l / 4) + l % 4].clone(),
                2 => Expr::zero(),
                _ => self.r[SP_TAG + l / 4].clone(),
            },
            _ => self.c[SP_CAP + l - 16].clone(),
        })
    }

    fn duplex(&mut self, grind: bool, gated: bool) {
        let input = self.duplex_input();
        let (req, prev) = (self.r[SP_REQ].clone(), self.r[SP_PREV].clone());
        keccak_inputs(&mut self.t, self.keccak, "duplex", &req, &input, None);
        let out: Vec<Expr> = self.c[SP_OUT..SP_OUT + 2].to_vec();
        keccak_output_part(&mut self.t, self.keccak, "duplex", &req, 0, &out, None);
        if grind {
            let wide: Vec<Expr> = self.c[SP_OUT + 2..SP_OUT + 16].to_vec();
            keccak_output_part(&mut self.t, self.keccak, "grind", &req, 1, &wide, None);
            // Output lane 2 is its bits, and the grind's low bits are zero (gated by `active` when `gated`).
            let mut lane = self.c[SP_OUT + 2].clone();
            let mut masked_low = if gated { self.c[GR_LOW].clone() } else { Expr::zero() };
            for i in 0..64 {
                let bit = self.c[GR_BITS + i].clone();
                self.t.constrain(&(&(&bit * &bit) + &bit));
                if gated {
                    masked_low += (&self.r[GR_MASK + i] * &bit) * K(1 << i);
                } else {
                    self.t.constrain(&(&self.r[GR_MASK + i] * &bit));
                }
                lane += bit * K(1 << i);
            }
            self.t.constrain(&lane);
            if gated {
                self.t.constrain(&masked_low);
                self.t.constrain(&(&self.c[GR_ACT] * &self.c[GR_LOW]));
                let act_id = self.r[GR_ACT_ID].clone();
                let act = self.c[GR_ACT].clone();
                self.pull_wire("grind: active", &act_id, [act, Expr::zero()], None);
            }
        }
        let cap: Vec<Expr> = self.c[SP_CAP..SP_CAP + 9].to_vec();
        keccak_output_part(&mut self.t, self.keccak, "duplex: carried", &prev, 2, &cap, None);
        for s in 0..4 {
            let (id, gate) = (self.ids[s].clone(), self.r[SP_PUSH + s].clone());
            let v = self.e(SP_SLOTS + 2 * s);
            self.push_wire("duplex: absorbed", &id, v, Some(&gate));
        }
        let (id, gate) = (self.ids[4].clone(), self.r[SP_PUSH_OUT].clone());
        let v = self.e(SP_OUT);
        self.push_wire("duplex: challenge", &id, v, Some(&gate));
    }

    fn init(&mut self) {
        let input: [Expr; STATE_LANES] = std::array::from_fn(|l| match l {
            0..4 => self.r[IN_IV + l].clone(),
            4..8 => self.c[IN_PI + l - 4].clone(),
            _ => Expr::zero(),
        });
        let (req, stmt) = (self.r[IN_REQ].clone(), self.r[IN_STMT].clone());
        keccak_inputs(&mut self.t, self.keccak, "init", &req, &input, None);
        let out: Vec<Expr> = self.c[IN_OUT..IN_OUT + 2].to_vec();
        keccak_output_part(&mut self.t, self.keccak, "init", &req, 0, &out, None);
        let digest: Vec<Expr> = self.c[IN_PI..IN_PI + 16].to_vec();
        keccak_output_part(
            &mut self.t,
            self.keccak,
            "init: statement",
            &stmt,
            0,
            &digest[..2],
            None,
        );
        keccak_output_part(
            &mut self.t,
            self.keccak,
            "init: statement",
            &stmt,
            1,
            &digest[2..],
            None,
        );
        for l in 0..4 {
            let (id, gate) = (self.ids[l].clone(), self.r[IN_PUSH + l].clone());
            let v = [self.c[IN_PI + l].clone(), Expr::zero()];
            self.push_wire("init: public input", &id, v, Some(&gate));
        }
    }

    fn init_wire(&mut self) {
        let input: [Expr; STATE_LANES] = std::array::from_fn(|l| match l {
            0..4 => self.c[IW_IV + l].clone(),
            4..8 => self.c[IW_PI + l - 4].clone(),
            _ => Expr::zero(),
        });
        let req = self.r[IW_REQ].clone();
        keccak_inputs(&mut self.t, self.keccak, "init_wire", &req, &input, None);
        let out: Vec<Expr> = self.c[IW_OUT..IW_OUT + 2].to_vec();
        keccak_output_part(&mut self.t, self.keccak, "init_wire", &req, 0, &out, None);
        for s in 0..4 {
            let id = self.r[IW_ID + s].clone();
            let v = self.e(2 * s);
            self.pull_wire("init_wire: input", &id, v, None);
        }
    }

    fn leaf(&mut self) {
        let has_prev = self.r[LF_HAS_PREV].clone();
        for l in 0..STATE_LANES {
            self.t.constrain(&(&not(&has_prev) * &self.c[LF_STATE + l]));
        }
        for l in 0..RATE_LANES {
            self.t
                .constrain(&(&(&self.r[LF_IS_PAD + l] * &self.c[l]) + &self.r[LF_PAD + l]));
        }
        let input: [Expr; STATE_LANES] = std::array::from_fn(|l| {
            let state = self.c[LF_STATE + l].clone();
            if l < RATE_LANES {
                state + self.c[l].clone()
            } else {
                state
            }
        });
        let (req, prev) = (self.r[LF_REQ].clone(), self.r[LF_PREV].clone());
        keccak_inputs(&mut self.t, self.keccak, "leaf", &req, &input, None);
        let state: Vec<Expr> = self.c[LF_STATE..LF_STATE + STATE_LANES].to_vec();
        keccak_output_part(
            &mut self.t,
            self.keccak,
            "leaf: state",
            &prev,
            0,
            &state[..2],
            Some(&has_prev),
        );
        keccak_output_part(
            &mut self.t,
            self.keccak,
            "leaf: state",
            &prev,
            1,
            &state[2..16],
            Some(&has_prev),
        );
        keccak_output_part(
            &mut self.t,
            self.keccak,
            "leaf: state",
            &prev,
            2,
            &state[16..],
            Some(&has_prev),
        );
        for l in 0..RATE_LANES {
            let (id, gate) = (self.ids[l].clone(), self.r[LF_PUSH + l].clone());
            let v = [self.c[l].clone(), Expr::zero()];
            self.push_wire("leaf: word", &id, v, Some(&gate));
        }
    }

    fn merkle(&mut self) {
        let b = self.c[MK_B].clone();
        self.t.constrain(&(&(&b * &b) + &b));
        let swap: Vec<Expr> = (0..4).map(|i| &b * &(&self.c[i] + &self.c[MK_SIB + i])).collect();
        let input: [Expr; STATE_LANES] = std::array::from_fn(|l| match l {
            0..4 => &self.c[l] + &swap[l],
            4..8 => &self.c[MK_SIB + l - 4] + &swap[l - 4],
            8 => Expr::constant(K(PAD_FIRST)),
            16 => Expr::constant(K(PAD_LAST)),
            _ => Expr::zero(),
        });
        let (req, child) = (self.r[MK_REQ].clone(), self.r[MK_CHILD].clone());
        keccak_inputs(&mut self.t, self.keccak, "merkle", &req, &input, None);
        let node: Vec<Expr> = self.c[..16].to_vec();
        keccak_output_part(&mut self.t, self.keccak, "merkle: node", &child, 0, &node[..2], None);
        keccak_output_part(&mut self.t, self.keccak, "merkle: node", &child, 1, &node[2..], None);
        let id = self.r[MK_BIT].clone();
        self.pull_wire("merkle: bit", &id, [b, Expr::zero()], None);
    }

    fn root(&mut self) {
        let child = self.r[MR_CHILD].clone();
        let node: Vec<Expr> = self.c[..16].to_vec();
        keccak_output_part(&mut self.t, self.keccak, "root: node", &child, 0, &node[..2], None);
        keccak_output_part(&mut self.t, self.keccak, "root: node", &child, 1, &node[2..], None);
        for h in 0..2 {
            let id = self.r[MR_ID + h].clone();
            let v = [self.c[2 * h].clone(), self.c[2 * h + 1].clone()];
            self.pull_wire("root: half", &id, v, None);
        }
    }

    fn root_gated(&mut self) {
        let child = self.r[MR_CHILD].clone();
        let node: Vec<Expr> = self.c[..16].to_vec();
        keccak_output_part(
            &mut self.t,
            self.keccak,
            "root_gated: node",
            &child,
            0,
            &node[..2],
            None,
        );
        keccak_output_part(
            &mut self.t,
            self.keccak,
            "root_gated: node",
            &child,
            1,
            &node[2..],
            None,
        );
        for l in 0..4 {
            let (id, gate) = (self.ids[l].clone(), self.r[MR_PUSH + l].clone());
            self.push_wire("root_gated: lane", &id, [self.c[l].clone(), Expr::zero()], Some(&gate));
        }
    }

    fn cap_dup(&mut self) {
        let cap: Vec<Expr> = self.c[..9].to_vec();
        let prev = self.r[CD_PREV].clone();
        keccak_output_part(&mut self.t, self.keccak, "cap_dup: in", &prev, 2, &cap, None);
        for r in 0..4 {
            let out_req = self.r[CD_OUT + r].clone();
            let coords = [vec![Expr::constant(self.keccak.outputs[2]), out_req], cap.clone()].concat();
            self.t.push(format!("cap_dup: out {r}"), coords);
        }
    }

    fn stream_bridge(&mut self) {
        let emit_id = self.r[SB_EMIT_ID].clone();
        let emit = self.c[SB_EMIT].clone();
        self.pull_wire("stream_bridge: emit", &emit_id, [emit.clone(), Expr::zero()], None);
        self.t.push(
            "stream_bridge: start",
            vec![
                self.r[SB_START_CH].clone(),
                self.r[SB_STREAM].clone(),
                self.r[SB_SCHEME].clone(),
                self.r[SB_IS_PARENT].clone(),
                emit,
            ],
        );
        self.t.pull(
            "stream_bridge: done",
            vec![
                self.r[SB_DONE_CH].clone(),
                self.r[SB_STREAM].clone(),
                self.c[SB_DIGEST].clone(),
                self.c[SB_DIGEST + 1].clone(),
                self.c[SB_DIGEST + 2].clone(),
                self.c[SB_DIGEST + 3].clone(),
            ],
        );
        for l in 0..4 {
            let (id, gate) = (self.ids[l].clone(), self.r[SB_PUSH + l].clone());
            self.push_wire(
                "stream_bridge: digest",
                &id,
                [self.c[SB_DIGEST + l].clone(), Expr::zero()],
                Some(&gate),
            );
        }
    }

    fn bits(&mut self, depth: usize) {
        let chunks = 128 / depth;
        for b in &self.c[..128] {
            self.t.constrain(&(&(b * b) + b));
        }
        let word = |c: &[Expr], from: usize, n: usize| {
            (0..n).fold(Expr::zero(), |acc, i| acc + c[from + i].clone() * K(1 << i))
        };
        let sample = [word(&self.c, 0, 64), word(&self.c, 64, 64)];
        let id = self.r[BT_ID].clone();
        self.pull_wire("bits: sample", &id, sample, None);
        for k in 0..chunks {
            let (id, gate) = (self.ids[k].clone(), self.r[BT_CHUNK + k].clone());
            let v = [word(&self.c, k * depth, depth), Expr::zero()];
            self.push_wire("bits: position", &id, v, Some(&gate));
        }
        for j in 0..128 {
            let (id, gate) = (self.ids[chunks + j].clone(), self.r[BT_CHUNK + chunks + j].clone());
            let v = [self.c[j].clone(), Expr::zero()];
            self.push_wire("bits: bit", &id, v, Some(&gate));
        }
    }

    fn stmt(&mut self) {
        let seed = crate::programs::common::statement_seed();
        let mut message: Vec<Expr> = seed.map(|l| Expr::constant(K(l))).to_vec();
        message.extend(self.c[..4].iter().cloned());
        message.extend(self.r[ST_PARTS..ST_PARTS + 8].iter().cloned());
        let input = crate::programs::common::one_block_expr(&message);
        let (req, list) = (self.r[ST_REQ].clone(), self.r[ST_LIST].clone());
        keccak_inputs(&mut self.t, self.keccak, "statement", &req, &input, None);
        let digest: Vec<Expr> = self.c[..16].to_vec();
        keccak_output_part(
            &mut self.t,
            self.keccak,
            "statement: list",
            &list,
            0,
            &digest[..2],
            None,
        );
        keccak_output_part(
            &mut self.t,
            self.keccak,
            "statement: list",
            &list,
            1,
            &digest[2..],
            None,
        );
    }

    fn claims(&mut self) {
        let lanes: Vec<Expr> = self.c[..8].to_vec();
        for (chan, id) in [(CC_CHAN, CC_ID), (CC_MCHAN, CC_MID)] {
            let coords = [vec![self.r[chan].clone(), self.r[id].clone()], lanes.clone()].concat();
            self.t.flush(Direction::Pull, "claims: claim".into(), coords, None);
        }
    }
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

    /// Its constraints and flushes.
    pub fn define(&self, def: &mut Def) {
        match self {
            Self::Mul => def.mul(true),
            Self::Sqr => def.sqr(),
            Self::MulZ => def.mul(false),
            Self::Lin => def.lin(true),
            Self::LinZ => def.lin(false),
            Self::Dup => def.dup(),
            Self::Hint => {
                let (id, v) = (def.ids[0].clone(), def.e(0));
                def.push_wire("hint", &id, v, None);
            }
            Self::Init => def.init(),
            Self::InitWire => def.init_wire(),
            Self::Sponge => def.duplex(false, false),
            Self::Grind => def.duplex(true, false),
            Self::GrindGated => def.duplex(true, true),
            Self::Leaf => def.leaf(),
            Self::Merkle => def.merkle(),
            Self::Root => def.root(),
            Self::RootGated => def.root_gated(),
            Self::CapDup => def.cap_dup(),
            Self::StreamBridge => def.stream_bridge(),
            Self::Bits(d) => def.bits(*d),
            Self::Stmt => def.stmt(),
            Self::Claims => def.claims(),
        }
    }
}
