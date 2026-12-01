module

public import X86.Pilot.StackOpenDefs

/-!
# `stack_open::open`: the cuts and the steps between them

The body's phases (directives of `X86.Code.F.Stack_open_open_f2283302`):

1. **Head** (0 to 281): `derive_config`, the `Vec<&StackClaim>` (`__rust_alloc`), the assertions' loops, the grind
   of 13 bits, sixteen `sample`s, `coordinate_weights` (128 turns of `apply_map`, `field::mul` and
   `try_map(reduce)`), the map's 128 images copied to frame 3320 (`memcpy`).
2. **Basis** (281 to 798): `sample` for `lambda`, `powers`, `initial_basis` (the claims' pool task, the patterns,
   `from_elem` for `A`, the claims' and rings' rows, `eq_part`, `BitFold::new`, `Vec::clone`, the `grow_one`s),
   `LaneRounds::new` at frame 688.
3. **Level 0's rounds** (the loop at 798, `.LStack_open_open_f2283302_74`, round `r` in R15): `Lanes::count`, the projections
   (`Terms::project`, `from_elem`, `axpy`), the table's dots (`whir_lanes::row`, `field::dot`), `add_scalars`, the
   grind of 7 bits, two `sample`s, the fold (`multilinear::fold`, `row`, `memcpy`, `axpy`, `Lanes::fold`); after the
   last round `finish` (`RingFold::new`: `eq_table_serial` twice, `BitFold::new`; the lift's pool pass; the frees).
4. **The levels** (the loop at 1554, `.LStack_open_open_f2283302_192`, the level in RBX): `Dense::new` (`Folded::transpose`
   twice), its rounds (the table's pool pass, `add_scalars`, grind, `sample`s, `Lanes::fold`, `multilinear::fold`),
   then the last level's lane sent, or `commit_words`, `hash_to_scalars`, `add_scalars`, the OOD grind,
   `sample_vec`, `eq_table`, `dot`, `add_scalar`; the query grind, `sample_queries`, the paths (`MerkleTree::open`
   inlined), the hint pushed; the last level's `product_sumcheck`, or `lambda`, `powers` and `induce_basis`'s two
   pool passes; the old oracle dropped.

A cut keeps `Body` (the frame, the caller's words, what is written, the prover state's vectors) and the rest of the
model's program from the transcript in memory (`Cont`). Frame offsets are from `B m`, RSP in the body. The values the
body keeps in its frame from the head on (in namespace `StackOpenHead`): the config (`CfgAt`, `Cfg26`, `CfgF`), the
`Vec<&StackClaim>` (`ClV`), and the prover state's vectors' bytes apart from its first 232 and the stack (`PsSep`).
-/

namespace X86.Pilot.StackOpenHead

open X86 X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.StackOpenModel
  X86.Pilot.StackOpenDefs

@[expose] public section

section
variable [XHostV] [AllocModel]

/-! ## Values in the frame -/

/-- **`WhirConfig` in memory** (`derive_config`'s `Ok`, `WdcModel.Post`), each word at its address: `log_inv_rates`'
capacity, pointer and length (`rateAt`), `folds`' (`foldAt`), `queries`' slice (the table's entry); both blocks fresh
since the entry `m`. -/
structure CfgAt (m : MachineData) (d : DataMem) (rc rp rl fc fp fl qp ql : BitVec 64) : Prop where
  rLen : word d rl = BitVec.ofNat 64 (WdcModel.rounds (logN m) + 1)
  rCap : WdcModel.rounds (logN m) + 1 ≤ (word d rc).toNat
  rBlk : WdcModel.Blk m d (word d rp) (word d rc).toNat
  rVal : ∀ i < WdcModel.rounds (logN m) + 1,
    word d (at' (word d rp) (8 * i)) = BitVec.ofNat 64 (WdcModel.rateAt (rateOf m) i)
  fLen : word d fl = BitVec.ofNat 64 (WdcModel.rounds (logN m) + 1)
  fCap : WdcModel.rounds (logN m) + 1 ≤ (word d fc).toNat
  fBlk : WdcModel.Blk m d (word d fp) (word d fc).toNat
  fVal : ∀ i < WdcModel.rounds (logN m) + 1, word d (at' (word d fp) (8 * i)) = BitVec.ofNat 64 (WdcModel.foldAt i)
  qPtr : word d qp = qPtr m.dmem (logN m) (rateOf m)
  qLen : word d ql = word m.dmem (at' (qEnt (logN m) (rateOf m)) 8)

/-- The config as `derive_config` writes it, `out` at frame 1264. -/
abbrev Cfg26 (m : MachineData) (d : DataMem) : Prop :=
  CfgAt m d (at' (B m) 1264) (at' (B m) 1272) (at' (B m) 1280) (at' (B m) 1288) (at' (B m) 1296) (at' (B m) 1304)
    (at' (B m) 1312) (at' (B m) 1320)

/-- The config where the body keeps it from directive 47 on. -/
abbrev CfgF (m : MachineData) (d : DataMem) : Prop :=
  CfgAt m d (at' (B m) 952) (at' (B m) 880) (at' (B m) 960) (at' (B m) 944) (at' (B m) 280) (at' (B m) 288)
    (at' (B m) 968) (at' (B m) 976)

/-- **The `Vec<&StackClaim>`** the body keeps from directive 142 on: its block (fresh since the entry) at frame 296,
its capacity at 936 and length at 168 (`n + 1`), the point claims' addresses then the OOD claim's (frame 1056). -/
structure ClV (m : MachineData) (d : DataMem) : Prop where
  blk : WdcModel.Blk m d (word d (at' (B m) 296)) (clN m + 1)
  cap : word d (at' (B m) 936) = BitVec.ofNat 64 (clN m + 1)
  len : word d (at' (B m) 168) = BitVec.ofNat 64 (clN m + 1)
  el : ∀ j < clN m, word d (at' (word d (at' (B m) 296)) (8 * j)) = at' (clP m) (32 * j)
  ood : word d (at' (word d (at' (B m) 296)) (8 * clN m)) = at' (B m) 1056

/-- The entry's values the head keeps in the frame: `log_n` (88), `ps` (104), `&stack` (152), `&committed` (272), the
OOD claim's four words (1056 to 1080). -/
def headWs (m : MachineData) : List (Nat × BitVec 64) :=
  [(88, word m.dmem (at' (comP m) 96)), (104, psP m), (152, stkV m), (272, comP m),
    (1056, word m.dmem (at' (comP m) 64)), (1064, word m.dmem (at' (comP m) 72)),
    (1072, word m.dmem (at' (comP m) 80)), (1080, word m.dmem (at' (comP m) 88))]

/-- **The values the head's loops leave in the frame** for the basis: the terms' count `n + 1 + p` (64), the point
claims' count `n` (96), the ring's points' count `p` (112), its offset (120) and points' block (144), the stack's
length (160). -/
def loopWs (m : MachineData) : List (Nat × BitVec 64) :=
  [(64, BitVec.ofNat 64 (clN m + 1 + lenAt m.dmem (rgP m))), (96, BitVec.ofNat 64 (clN m)),
    (112, BitVec.ofNat 64 (lenAt m.dmem (rgP m))), (120, word m.dmem (at' (rgP m) 24)), (144, ptrAt m.dmem (rgP m)),
    (160, BitVec.ofNat 64 (lenAt m.dmem (stkV m)))]

/-- The frame's values from cut 142 on. -/
def frameWs (m : MachineData) : List (Nat × BitVec 64) := headWs m ++ loopWs m

/-- Their offsets. -/
def fwO : List Nat := [88, 104, 152, 272, 1056, 1064, 1072, 1080, 64, 96, 112, 120, 144, 160]

omit [XHostV] [AllocModel] in
theorem fwO_le : ∀ o ∈ fwO, 64 ≤ o ∧ o + 8 ≤ 1088 := by decide

omit [XHostV] [AllocModel] in
theorem fw_off (m : MachineData) : ∀ p ∈ frameWs m, p.1 ∈ fwO := by
  intro p hp
  simp only [frameWs, headWs, loopWs, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
    or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (dsimp only; decide)

omit [XHostV] [AllocModel] in
/-- **The frame's values through a step** keeping their words. -/
theorem fw_keep {m : MachineData} {d d' : DataMem} (h : WordsAt d (B m) (frameWs m))
    (hk : ∀ o ∈ fwO, word d' (at' (B m) o) = word d (at' (B m) o)) : WordsAt d' (B m) (frameWs m) :=
  fun p hp => (hk p.1 (fw_off m p hp)).trans (h p hp)

/-- **The vectors' bytes as in `dg`**, outside the state's first 232 bytes, the stack and the registry, data memory
in `dg`. -/
def PsSep (K : Nat) (m : MachineData) (dg d : DataMem) : Prop :=
  ∀ q, (MkBytes dg (psP m) q ∨ StBytes dg (psP m) q) →
    d.get? q = dg.get? q ∧ ¬InRange (psP m) 232 q ∧ ¬InRange (Stack K m).1 (Stack K m).2 q ∧
      ¬InRange base size q ∧ (dg.get? q).isSome


end

end

end X86.Pilot.StackOpenHead

namespace X86.Pilot.StackOpenCuts

open X86 X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.StackOpenModel
  X86.Pilot.StackOpenDefs X86.Pilot.StackOpenHead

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

theorem whole_eq (C : Callees) [XHostV] (m : MachineData) :
    whole C m = (do
      Mv.grindE 13
      let ch ← Mv.sampleN 16
      restBasis C (cfgOf m) (oracleAt m.dmem (comP m)) (logN m) (stackOf m) (claimsOf m) (ringOf m)
        (coordWeights ch)) := rfl

/-! ## What every cut keeps -/

section
variable [XHostV] [AllocModel]

/-- The blocks the call frees or reallocates. -/
def OutX (m : MachineData) (q : BitVec 64) : Prop := Freed m q ∨ PsBlocks m q

open Classical in
/-- **The entry with those blocks erased**: what a cut's `CallFrame` keeps, through frees of them. -/
noncomputable def mE (m : MachineData) : MachineData := { m with dmem := m.dmem.filter fun a _ => !decide (OutX m a) }

omit [XHostV] [AllocModel] in
open Classical in
theorem mE_get (m : MachineData) (a : BitVec 64) :
    (mE m).dmem.get? a = if OutX m a then none else m.dmem.get? a := by
  unfold mE
  simp only [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_filter']
  by_cases h : OutX m a
  · simp [h]
  · cases hx : m.dmem[a]? <;> simp [h, Option.filter]

omit [XHostV] [AllocModel] in
theorem mE_none {m : MachineData} {a : BitVec 64} (h : OutX m a) : (mE m).dmem.get? a = none := by
  rw [mE_get, ite_eq_left_of_eq_true _ _ (eq_true h)]

omit [XHostV] [AllocModel] in
theorem mE_out {m : MachineData} {a : BitVec 64} (h : ¬OutX m a) : (mE m).dmem.get? a = m.dmem.get? a := by
  rw [mE_get, ite_eq_right_of_eq_false _ _ (eq_false h)]

/-- The OOD point's bytes (`oAt m .oodPt`). -/
def oodB (m : MachineData) : BitVec 64 × Nat :=
  (ptrAt m.dmem (at' (comP m) 64), 16 * lenAt m.dmem (at' (comP m) 64))

/-- The OOD point's bytes as at the entry: `open` frees it only after the levels. -/
def OodK (m : MachineData) (d : DataMem) : Prop :=
  ∀ q, InRange (oodB m).1 (oodB m).2 q → d.get? q = m.dmem.get? q

/-- **What every cut keeps** (relative to the entry `m`, `K` bytes of the callees' stack): RSP at `B m`; the caller's
words and DF, every entry's data byte outside the freed and reallocated blocks still data memory (`CallFrame` over
`mE m`); only `Wr` written; the live blocks there kept; the prover state's vectors well formed; nothing held at a
cut; the registry's invariant; the OOD point. -/
structure Body (K : Nat) (m : MachineData) (st : MachineState) : Prop where
  rsp : rspOf st.data = B m
  cf : CallFrame (mE m) (B m) (svWs m) st.data
  fr : SameOutside m.dmem st.data.dmem (Wr K m)
  lv : ∀ q, (m.dmem.get? q).isSome → ¬Freed m q → ¬PsBlocks m q → live st.data.dmem q = live m.dmem q
  psOk : PSOk st.data.dmem (psP m)
  ri : Alloc.RegInv st.data.dmem
  ood : OodK m st.data.dmem

omit [XHostV] [AllocModel] in
theorem mE_df (m : MachineData) : (mE m).df = m.df := rfl

omit [XHostV] [AllocModel] in
/-- **The OOD point through a step** whose writes miss it. -/
theorem OodK.step {m : MachineData} {d d' : DataMem} (h : OodK m d) {X : BitVec 64 → Prop}
    (hf : SameOutside d d' X) (hX : ∀ q, InRange (oodB m).1 (oodB m).2 q → ¬X q) : OodK m d' :=
  fun q hq => (hf q (hX q hq)).trans (h q hq)

/-- **What the OOD point's bytes are not**: the stack, the registry, bytes not data memory, the prover state, the
prover state's blocks. -/
theorem ood_not {C : Callees} {K : Nat} {m : MachineData} {d : DataMem} (hpre : Pre C K m) (h : OodK m d)
    {q : BitVec 64} (hq : InRange (oodB m).1 (oodB m).2 q) :
    ¬InRange (Stack K m).1 (Stack K m).2 q ∧ ¬InRange base size q ∧ (d.get? q).isSome ∧
      ¬InRange (psP m) 280 q ∧ ¬PsBlocks m q := by
  obtain ⟨rM, rN, rS, rG, rP⟩ : RO K m (oodB m).1 (oodB m).2 := hpre.ro .oodPt trivial
  have sN : NoWrap (Stack K m).1 (Stack K m).2 := by
    have := hpre.stk.wNw
    unfold Stack
    rwa [show stack + (FR + 48 + K) + 8 = stack + FR + 48 + K + 8 by omega] at this
  have bN : NoWrap base size := base_nw
  have pN := hpre.psN
  have hq' := (Sym.inRange_iff rN).mp hq
  refine ⟨fun h1 => ?_, fun h1 => ?_, ?_, fun h1 => ?_, hpre.oodX q hq⟩
  · have := (Sym.inRange_iff sN).mp h1; unfold Apart at rS; unfold NoWrap at sN rN; omega
  · have := (Sym.inRange_iff bN).mp h1; unfold Apart at rG; unfold NoWrap at bN rN; omega
  · rw [h q hq]
    have := rM _ hq
    rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at this
  · have := (Sym.inRange_iff pN).mp h1; unfold Apart at rP; unfold NoWrap at pN rN; omega

/-- **The OOD point through a step** writing the stack, the registry, bytes not data memory, the prover state and its
blocks. -/
theorem OodK.stepW {C : Callees} {K : Nat} {m : MachineData} {d d' : DataMem} (hpre : Pre C K m) (h : OodK m d)
    {X : BitVec 64 → Prop} (hf : SameOutside d d' X)
    (hX : ∀ q, X q → InRange (Stack K m).1 (Stack K m).2 q ∨ InRange base size q ∨ d.get? q = none ∨
      InRange (psP m) 280 q ∨ PsBlocks m q) : OodK m d' :=
  h.step hf fun q hq hx => by
    obtain ⟨n1, n2, n3, n4, n5⟩ := ood_not hpre h hq
    rcases hX q hx with h1 | h1 | h1 | h1 | h1
    · exact n1 h1
    · exact n2 h1
    · rw [h1] at n3; exact absurd n3 (by decide)
    · exact n4 h1
    · exact n5 h1

omit [XHostV] in
/-- Every entry's data byte outside the freed and reallocated blocks is still data memory. -/
theorem Body.ko {K : Nat} {m : MachineData} {st : MachineState} (h : Body K m st) :
    KeptOut m.dmem st.data.dmem (fun q => Freed m q ∨ PsBlocks m q) :=
  fun q hq h0 => h.cf.kept q (by rw [mE_out hq]; exact h0)

omit [XHostV] [AllocModel] in
/-- What the entry keeps, its erasure keeps. -/
theorem kept_mE {m : MachineData} {d : DataMem} (h : Kept m.dmem d) : Kept (mE m).dmem d := fun q hq => by
  by_cases hx : OutX m q
  · rw [mE_none hx] at hq; exact absurd hq (by decide)
  · rw [mE_out hx] at hq; exact h q hq

omit [XHostV] [AllocModel] in
theorem _root_.X86.CallFrame.toE {m d : MachineData} {b : BitVec 64} {ws : List (Nat × BitVec 64)}
    (h : CallFrame m b ws d) :
    CallFrame (mE m) b ws d := ⟨h.words, h.df, kept_mE h.kept⟩

omit [XHostV] [AllocModel] in
/-- Back at the entry's base while nothing is freed. -/
theorem _root_.X86.CallFrame.ofE {m d : MachineData} {b : BitVec 64} {ws : List (Nat × BitVec 64)}
    (h : CallFrame (mE m) b ws d)
    (hk : Kept m.dmem d.dmem) : CallFrame m b ws d := ⟨h.words, h.df, hk⟩

omit [XHostV] [AllocModel] in
/-- A range of the entry's data memory outside the freed and reallocated blocks is the erasure's. -/
theorem mapped_mE {m : MachineData} {a : BitVec 64} {n : Nat} (h : Mapped m.dmem a n)
    (hx : ∀ i < n, ¬OutX m (a + BitVec.ofNat 64 i)) : Mapped (mE m).dmem a n := fun i hi => by
  rw [mE_out (hx i hi)]; exact h i hi

omit [XHostV] [AllocModel] in
/-- A byte not data memory now was not at the entry, or is in a freed or reallocated block. -/
theorem none_mE {m : MachineData} {d : DataMem} (hk : Kept (mE m).dmem d) {q : BitVec 64} (h : d.get? q = none) :
    m.dmem.get? q = none ∨ OutX m q := by
  by_cases hx : OutX m q
  · exact .inr hx
  · refine .inl ?_
    have := hk q
    rw [mE_out hx, h] at this
    cases e : m.dmem.get? q with
    | none => rfl
    | some _ => rw [e] at this; exact absurd (this rfl) (by decide)

/-- The block of a `Vec<F128>` header at `v`: its elements are `xs`, the vector well formed. -/
def VecEAt (d : DataMem) (v : BitVec 64) (xs : List V) : Prop := VecAt d v 16 ∧ vecE d v = xs

/-! ## The cuts -/

/-- **Cut 281**, back from the map's copy: the map's 128 images `phi` at frame 3320; the configuration's vectors at
frame 952 (`log_inv_rates`: capacity, then pointer at 880, length at 960) and 944 (`folds`: capacity, pointer at 280,
length at 288), the queries' slice at 968 and 976 (`CfgF`); the `Vec<&StackClaim>` (`ClV`); the prover state's
vectors' bytes apart (`PsSep`); the frame's values (`frameWs`); the rest from `lambda` on. -/
structure At281 (C : Callees) (K k : Nat) (m : MachineData) (phi : List V) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 281)
  bd : Body K m st
  phiAt : esAt st.data.dmem (at' (B m) 3320) 128 = phi
  cfg : CfgF m st.data.dmem
  clv : ClV m st.data.dmem
  sep : ∃ dg, PsSep K m dg st.data.dmem
  cont : Cont (whole C m) (psOf m.dmem (psP m))
    (restBasis C (cfgOf m) (oracleAt m.dmem (comP m)) (logN m) (stackOf m) (claimsOf m) (ringOf m) phi)
    (psOf st.data.dmem (psP m))
  fw : WordsAt st.data.dmem (B m) (frameWs m)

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
