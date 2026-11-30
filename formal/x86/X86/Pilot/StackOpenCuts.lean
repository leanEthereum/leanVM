module

public import X86.Pilot.StackOpenDefs

/-!
# `stack_open::open`: the cuts and the steps between them

The body's phases (directives of `X86.Code.F.Stack_open_open`):

1. **Head** (0 to 281): `derive_config`, the `Vec<&StackClaim>` (`__rust_alloc`), the assertions' loops, the grind
   of 13 bits, sixteen `sample`s, `coordinate_weights` (128 turns of `apply_map`, `field::mul` and
   `try_map(reduce)`), the map's 128 images copied to frame 3320 (`memcpy`).
2. **Basis** (281 to 798): `sample` for `lambda`, `powers`, `initial_basis` (the claims' pool task, the patterns,
   `from_elem` for `A`, the claims' and rings' rows, `eq_part`, `BitFold::new`, `Vec::clone`, the `grow_one`s),
   `LaneRounds::new` at frame 688.
3. **Level 0's rounds** (the loop at 798, `.LStack_open_open_74`, round `r` in R15): `Lanes::count`, the projections
   (`Terms::project`, `from_elem`, `axpy`), the table's dots (`whir_lanes::row`, `field::dot`), `add_scalars`, the
   grind of 7 bits, two `sample`s, the fold (`multilinear::fold`, `row`, `memcpy`, `axpy`, `Lanes::fold`); after the
   last round `finish` (`RingFold::new`: `eq_table_serial` twice, `BitFold::new`; the lift's pool pass; the frees).
4. **The levels** (the loop at 1554, `.LStack_open_open_192`, the level in RBX): `Dense::new` (`Folded::transpose`
   twice), its rounds (the table's pool pass, `add_scalars`, grind, `sample`s, `Lanes::fold`, `multilinear::fold`),
   then the last level's lane sent, or `commit_words`, `hash_to_scalars`, `add_scalars`, the OOD grind,
   `sample_vec`, `eq_table`, `dot`, `add_scalar`; the query grind, `sample_queries`, the paths (`MerkleTree::open`
   inlined), the hint pushed; the last level's `product_sumcheck`, or `lambda`, `powers` and `induce_basis`'s two
   pool passes; the old oracle dropped.

A cut keeps `Body` (the frame, the caller's words, what is written, the prover state's vectors) and the rest of the
model's program from the transcript in memory (`Cont`). Frame offsets are from `B m`, RSP in the body.
-/

namespace X86.Pilot.StackOpenCuts

open X86 X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.StackOpenModel
  X86.Pilot.StackOpenDefs

@[expose] public section

/-! ## The rest of the program at each cut -/

/-- From `lambda` on (cut 281): the batching scalar, its powers, the terms, then WHIR. -/
def restBasis (C : Callees) (cfg : Cfg) (O : Oracle) (logN : Nat) (stack : List (BitVec 64)) (claims : List Claim)
    (ring : RingOpen) (phi : List V) : Mv Unit := do
  let lam ← Mv.sampleE
  let lams := powersE lam (ring.points.length + claims.length)
  let (terms, a) := initialBasis logN (logN - 6) claims lams ring phi
  whirOpen C cfg (LR.new stack terms a) O

/-- From level 0's round head (cut 798) with `left` rounds to go: the rounds, `finish`, the levels. -/
def restRounds (C : Callees) (cfg : Cfg) (O : Oracle) (lr : LR) (left : Nat) : Mv Unit := do
  let l0 ← foldRounds (LR.table C) (LR.fold C) left lr
  let (p, w) := l0.finish C
  levels C cfg cfg.levels 0 p w O

/-- From a level's head (cut 1554). -/
def restLevels (C : Callees) (cfg : Cfg) (level : Nat) (p w : List V) (O : Oracle) : Mv Unit :=
  levels C cfg (cfg.levels - level) level p w O

theorem whole_eq (C : Callees) [XHost] (m : MachineData) :
    whole C m = (do
      Mv.grindE 13
      let ch ← Mv.sampleN 16
      restBasis C (cfgOf m) (oracleAt m.dmem (comP m)) (logN m) (stackOf m) (claimsOf m) (ringOf m)
        (coordWeights ch)) := rfl

/-! ## What every cut keeps -/

section
variable [XHost] [AllocModel]

/-- **What every cut keeps** (relative to the entry `m`, `K` bytes of the callees' stack): RSP at `B m`; the caller's
words and DF (`CallFrame`); only `Wr` written; every entry's data byte outside the freed and reallocated blocks still
data memory, its live block kept; the prover state's vectors well formed; nothing held at a cut. -/
structure Body (K : Nat) (m : MachineData) (st : MachineState) : Prop where
  rsp : rspOf st.data = B m
  cf : CallFrame m (B m) (svWs m) st.data
  fr : SameOutside m.dmem st.data.dmem (Wr K m)
  ko : KeptOut m.dmem st.data.dmem (fun q => Freed m q ∨ PsBlocks m q)
  lv : ∀ q, (m.dmem.get? q).isSome → ¬Freed m q → ¬PsBlocks m q → live st.data.dmem q = live m.dmem q
  psOk : PSOk st.data.dmem (psP m)

/-- The block of a `Vec<F128>` header at `v`: its elements are `xs`, the vector well formed. -/
def VecEAt (d : DataMem) (v : BitVec 64) (xs : List V) : Prop := VecAt d v 16 ∧ vecE d v = xs

/-! ## The cuts -/

/-- **Cut 281**, back from the map's copy: the map's 128 images `phi` at frame 3320; the configuration's vectors at
frame 952 (`log_inv_rates`: capacity, then pointer at 880, length at 960) and 944 (`folds`: capacity, pointer at 280,
length at 288), the queries' slice at 968 and 976; the `Vec<&StackClaim>` (pointer at 296, capacity at 936); the rest
from `lambda` on. -/
structure At281 (C : Callees) (K k : Nat) (m : MachineData) (phi : List V) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 281)
  bd : Body K m st
  phiAt : esAt st.data.dmem (at' (B m) 3320) 128 = phi
  cont : Cont (whole C m) (psOf m.dmem (psP m))
    (restBasis C (cfgOf m) (oracleAt m.dmem (comP m)) (logN m) (stackOf m) (claimsOf m) (ringOf m) phi)
    (psOf st.data.dmem (psP m))

/-- **Cut 798**, level 0's round head: round `r < 6` in R15, `LaneRounds` at frame 688 (`LRAt`), its vectors well
formed, R14 its lanes (frame 840), R12 frame 304, the round count `folds[0] = 6` at frame 160; the rest from round
`r`. -/
structure At798 (C : Callees) (K k : Nat) (m : MachineData) (r : Nat) (lr : LR) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 798)
  bd : Body K m st
  lt : r < 6
  r15 : reg st.data .r15 = BitVec.ofNat 64 r
  r14 : reg st.data .r14 = at' (B m) 840
  r12 : reg st.data .r12 = at' (B m) 304
  w160 : word st.data.dmem (at' (B m) 160) = BitVec.ofNat 64 6
  lrAt : LRAt st.data.dmem (at' (B m) 688) lr
  aOk : VecAt st.data.dmem (at' (B m) 768) 16
  pOk : VecAt st.data.dmem (at' (B m) 792) 16
  pxfOk : VecAt st.data.dmem (at' (B m) 816) 16
  cont : Cont (whole C m) (psOf m.dmem (psP m)) (restRounds C (cfgOf m) (oracleAt m.dmem (comP m)) lr (6 - r))
    (psOf st.data.dmem (psP m))

/-- **Cut 1554**, a level's head: the level in RBX; the folded lane `p` (pointer at frame 64, length in R12) and the
weight `w` (pointer at frame 40, length at 56) owned; the oracle's `ProverData` at frame 624; the `folds` vector at
280 and 288; the rest from this level. -/
structure At1554 (C : Callees) (K k : Nat) (m : MachineData) (level : Nat) (p w : List V) (st : MachineState) :
    Prop where
  pc : st.pc = Host.addrOf (k + 1554)
  bd : Body K m st
  lt : level < (cfgOf m).levels
  rbx : reg st.data .rbx = BitVec.ofNat 64 level
  r12 : reg st.data .r12 = BitVec.ofNat 64 p.length
  pAt : esAt st.data.dmem (word st.data.dmem (at' (B m) 64)) p.length = p
  wl : word st.data.dmem (at' (B m) 56) = BitVec.ofNat 64 w.length
  wAt : esAt st.data.dmem (word st.data.dmem (at' (B m) 40)) w.length = w
  cont : Cont (whole C m) (psOf m.dmem (psP m))
    (restLevels C (cfgOf m) level p w (oracleAt st.data.dmem (at' (B m) 624))) (psOf st.data.dmem (psP m))

/-- The return: `Spec`'s goal. -/
def Ret (C : Callees) (K : Nat) (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post C K m st.data

/-! ## The steps -/

/-- **The head** (0 to 281). -/
def HeadOk (C : Callees) (K k : Nat) : Prop :=
  ∀ m, Pre C K m → Eventually stepX (fun st => ∃ phi, At281 C K k m phi st) ⟨m, Host.addrOf k⟩

/-- **The basis** (281 to 798): to level 0's first round. -/
def BasisOk (C : Callees) (K k : Nat) : Prop :=
  ∀ m, Pre C K m → ∀ phi st, At281 C K k m phi st →
    Eventually stepX (fun st' => ∃ lr, At798 C K k m 0 lr st') st

/-- **A round of level 0** (798 to 798, or after the last round through `finish` to level 0's head). -/
def RoundOk (C : Callees) (K k : Nat) : Prop :=
  ∀ m, Pre C K m → ∀ r lr st, At798 C K k m r lr st →
    Eventually stepX (fun st' => (∃ lr', At798 C K k m (r + 1) lr' st') ∨ ∃ p w, At1554 C K k m 0 p w st') st

/-- **A level** (1554 to the next level's head, or the return). -/
def LevelOk (C : Callees) (K k : Nat) : Prop :=
  ∀ m, Pre C K m → ∀ level p w st, At1554 C K k m level p w st →
    Eventually stepX (fun st' => (∃ p' w', At1554 C K k m (level + 1) p' w' st') ∨ Ret C K m st') st

end

end

end X86.Pilot.StackOpenCuts
