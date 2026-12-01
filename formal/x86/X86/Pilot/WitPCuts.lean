module

public import X86.Pilot.WitPDefs
public import X86.Pilot.StackOpenHeadDefs
public import X86.Cfg.Tac2Kit
public import X86.Pilot.StackOpenPs
public import X86.Pilot.WitPNpsDefs

/-!
# `Witness::prove`: the cuts and the steps between them

The body (directives of `X86.Code.F.Prove_a5ef7a26`), five steps:

1. **`ChalOk`** (0 to 84): the prologue and the stack probe, the two assertions (`ud2` at 277), the grind (73),
   `sample_vec(seg_log)` (78) and `sample_vec(LANE_BITS)` (83).
2. **`HeadOk`** (84 to the layer loop's head, 423, at step 0): `first_claim` (`eq_table` twice, the instance's
   tail and the segment concatenated, the weights by `field::mul`), `word_weights` (`slot_weights`, the stride-64
   copy), `output_words` (`eq_sums`, `dot`), its `add_scalar` when `segments > 1`, `Tables::new` (two blocks, each
   zeroed by the pool), the claim moved to frame 880.
3. **`LayerOk`** (423 to 423 at the next step, or to the loop's exit, 2624): one `prove_layer`, inlined.
4. **`OutOk`** (2624 to 2734): the tables freed, `open_outputs` when `segments > 1` (`product_sumcheck`,
   `add_scalar`, the point concatenated, the words and weights freed), else the words and weights freed.
5. **`InOk`** (2734 to the return): `open_inputs` (`slices`: `eq_table`, `BitFold::new`, the pool; `slot_weights`,
   `dot`, two `product_sumcheck`s around `fold`, `add_scalars`, the point concatenated), the frees, `Openings`
   written, the pops.

A cut keeps `Body` (RSP, the caller's words, what is written, the registry, the prover state's vectors) and the rest
of the model's program from the transcript in memory (`TrW`); the arguments' frame words (`Args`); the objects at
their places. Frame offsets are from `B m`, RSP in the body, checked against the listing (what each range of
directives reads before writing it).
-/

namespace X86.Pilot.WitPCuts

open X86 X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.WitPModel
  X86.Pilot.WitPDefs
open X86.Pilot.StackOpenDefs (at' esAt vecE psOf PSOk)
open X86.Pilot.StackOpenHead (MkBytes StBytes)
open X86.Pilot.StackOpenModel (PS Runs Mv)
open X86.Pilot.Prove2Model (Openings)

@[expose] public section

variable (C : Callees) (R : Rep C)

/-! ## The transcript -/

/-- What a cut keeps of the transcript: the run of `rest` from `σ` ends, and each end is one of `whole`'s from
`s0`. -/
def ContW (whole : Mv Openings) (s0 : PS) (rest : Mv Openings) (σ : PS) : Prop :=
  (∃ r s', Runs rest σ r s') ∧ ∀ r s', Runs rest σ r s' → Runs whole s0 r s'

/-- The witness, shape, committed words and instance of the entry `m`. -/
def wtE (m : MachineData) : C.Wt := R.wtOf m.dmem (selfP m)

section
variable [XHostV] [AllocModel]

/-- The transcript at the prover state: the rest `rest` of the model, the state's vectors well formed. -/
def TrW (m : MachineData) (rest : Mv Openings) (st : MachineState) : Prop :=
  ContW (whole C R m) (psOf m.dmem (psP m)) rest (psOf st.data.dmem (psP m)) ∧ PSOk st.data.dmem (psP m)

/-! ## What every cut keeps -/

/-- **What every cut keeps** (relative to the entry `m`, `K` bytes of the callees' stack): RSP at `B m`; the caller's
words, DF and the data bytes outside the prover state's old blocks (`CallFrameOut`); only `Wr` written; the
registry's entries at those bytes. -/
structure Body (K : Nat) (m : MachineData) (st : MachineState) : Prop where
  rsp : rspOf st.data = B m
  cf : X86.Cfg.CallFrameOut m (PB m) (svWs m) (PsBlocks m) st.data
  fr : SameOutside m.dmem st.data.dmem (Wr K m)
  lv : ∀ q, (m.dmem.get? q).isSome → ¬PsBlocks m q → live st.data.dmem q = live m.dmem q

/-- **The transcript's stream and hints apart**: their bytes those of a memory `dg` (so they stay one object
through a step that keeps them), data memory, off the stack, the registry and the state's first 232 bytes. -/
def Sep (K : Nat) (m : MachineData) (dg d : DataMem) : Prop :=
  ∀ q, (MkBytes dg (psP m) q ∨ StBytes dg (psP m) q) →
    d.get? q = dg.get? q ∧ (dg.get? q).isSome ∧ ¬InRange (Stack K m).1 (Stack K m).2 q ∧ ¬InRange base size q ∧
      ¬InRange (psP m) 232 q

/-- A frame word. -/
def fw (m : MachineData) (d : DataMem) (o : Nat) : BitVec 64 := word d (at' (B m) o)

/-- **The arguments' frame words**: `ps` at 80, `&self` at 336, `depth` at 184, `segments` at 136, the instance's
pointer at 160, `committed`'s pointer at 208 and length at 192. -/
structure Args (m : MachineData) (d : DataMem) : Prop where
  ps : fw m d 80 = psP m
  self : fw m d 336 = selfP m
  depth : fw m d 184 = word m.dmem (at' (selfP m) 32)
  seg : fw m d 136 = word m.dmem (at' (selfP m) 40)
  inst : fw m d 160 = instP m
  cmp : fw m d 208 = cmP m
  cmn : fw m d 192 = reg m .r8

/-- A `Vec<F128>` by its header's words (capacity `c`, pointer `p`, length `n`) wherever they sit: its elements
`xs`, the length at most the capacity, for a nonzero capacity the block owned, mapped, not wrapping, apart from the
registry. -/
structure VecS (d : DataMem) (c p n : BitVec 64) (xs : List V) : Prop where
  le : n.toNat ≤ c.toNat
  capOk : c.toNat * 16 < 2 ^ 63
  own : c.toNat ≠ 0 → p ≠ 0 ∧ live d p = some (c.toNat * 16) ∧ Mapped d p (c.toNat * 16) ∧
    NoWrap p (c.toNat * 16) ∧ Apart p (c.toNat * 16) base size
  els : esAt d p n.toNat = xs

/-- `open_outputs`' point, if any: `None` the niche `-1` in R15, `Some` the vector at frame 856 (R15 its
capacity). -/
def OutsAt (m : MachineData) (st : MachineState) : Option (List V) → Prop
  | none => reg st.data .r15 = BitVec.allOnes 64
  | some p => reg st.data .r15 = fw m st.data.dmem 856 ∧ fw m st.data.dmem 856 ≠ BitVec.allOnes 64 ∧
      VecAt st.data.dmem (at' (B m) 856) 16 ∧ vecE st.data.dmem (at' (B m) 856) = p

/-- A vector's block, if any, was not data memory at the entry or lay in the prover state's old blocks (a block
allocated by the call). -/
def FreshV (m : MachineData) (d : DataMem) (v : BitVec 64) : Prop :=
  capAt d v ≠ 0 → ∀ i < capAt d v * 16,
    m.dmem.get? (ptrAt d v + BitVec.ofNat 64 i) = none ∨ PsBlocks m (ptrAt d v + BitVec.ofNat 64 i)

/-- **What the cuts past the head keep for the end**: `2 ^ n_log` at 120, `n_log - 4` at 536, `64 - slot_log` at
552, the segment's and the lane's challenges (vectors at 784 and 808, the call's blocks, freed at the end). -/
structure Keep (m : MachineData) (d : DataMem) : Prop where
  n2 : fw m d 120 = BitVec.ofNat 64 (2 ^ (shapeOf m).nLog)
  tl : fw m d 536 = BitVec.ofNat 64 ((shapeOf m).nLog - 4)
  sl : fw m d 552 = BitVec.ofNat 64 (64 - (shapeOf m).slotLog)
  seg : VecAt d (at' (B m) 784) 16 ∧ FreshV m d (at' (B m) 784)
  rl : VecAt d (at' (B m) 808) 16 ∧ FreshV m d (at' (B m) 808)

/-- **The stream's block the call's or the entry's**: each byte not data memory at the entry or in the prover state's
old blocks. -/
def SFr (m : MachineData) (d : DataMem) : Prop := FreshV m d (at' (psP m) 232)

omit [XHostV] [AllocModel] in
theorem notIn_ge {a : BitVec 64} {n o : Nat} (h1 : n ≤ o) (h2 : o < 2 ^ 64) :
    ¬InRange a n (a + BitVec.ofNat 64 o) := by
  unfold InRange
  rw [BitVec.add_comm a, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h2]
  omega

omit [XHostV] [AllocModel] in
/-- `SFr` through a step that keeps the stream's header. -/
theorem SFr.keep {m : MachineData} {d d' : DataMem}
    (h : ∀ i, 232 ≤ i → i < 256 → d'.get? (psP m + BitVec.ofNat 64 i) = d.get? (psP m + BitVec.ofNat 64 i))
    (z : SFr m d) : SFr m d' := by
  have hw : ∀ o, 232 ≤ o → o + 8 ≤ 256 → word d' (psP m + BitVec.ofNat 64 o) = word d (psP m + BitVec.ofNat 64 o) :=
    fun o h1 h2 => word_congr fun i hi => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact h (o + i) (by omega) (by omega)
  have hp : ptrAt d' (at' (psP m) 232) = ptrAt d (at' (psP m) 232) := by
    unfold ptrAt at'
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hw 240 (by decide) (by decide)
  have hc : capAt d' (at' (psP m) 232) = capAt d (at' (psP m) 232) := by
    unfold capAt at'
    rw [hw 232 (by decide) (by decide)]
  unfold SFr FreshV at *
  rw [hp, hc]
  exact z

omit [XHostV] [AllocModel] in
/-- At the entry the stream's block is the entry's. -/
theorem sfr_entry (m : MachineData) : SFr m m.dmem := fun _ i hi =>
  .inr (by unfold PsBlocks; exact .inl (StackOpenPs.inR (by rw [Nat.mul_comm]; exact hi)))

/-- **The hints apart**: the stream's block misses the hints' bytes and block, the hints' bytes the state's first
256. -/
def MkS (m : MachineData) (d : DataMem) : Prop :=
  (∀ q, ConstraintsProveCuts.SBk d (psP m) q → ¬MkBytes d (psP m) q ∧ ¬ConstraintsProveCuts.MBk d (psP m) q) ∧
    ∀ q, MkBytes d (psP m) q → ¬InRange (psP m) 256 q

/-- **At most four scalars pending, nothing held** in the transcript's Fiat-Shamir state (the tag's word zero), the
stream's block the call's or the entry's, the hints apart. -/
def FsZ (m : MachineData) (d : DataMem) : Prop :=
  (psOf d (psP m)).t.n ≤ 4 ∧ (psOf d (psP m)).ground = none ∧ SFr m d ∧ word d (psP m) = 0 ∧ MkS m d

omit [XHostV] [AllocModel] in
/-- After `n + 1` samples nothing is held, and nothing is pending once a fresh sample ran. -/
theorem sampleN_fz : ∀ (n : Nat) {s s' : PS} {r : List V}, Runs (Mv.sampleN (n + 1)) s r s' →
    s'.ground = none ∧ (s.ground = none ∨ 0 < n → s'.t.n = 0)
  | n, s, s', r, h => by
    have h' : Runs (.sample fun x => (Mv.sampleN n).bind fun xs => .ret (x :: xs)) s r s' := h
    cases h' with
    | sampleHeld hg h1 =>
      obtain ⟨a, s1, h2, h3⟩ := StackOpenSpec.Runs.bind h1
      cases h3
      cases n with
      | zero =>
        have h4 : Runs (.ret []) _ _ _ := h2
        cases h4
        refine ⟨rfl, fun hc => ?_⟩
        rcases hc with hc | hc
        · rw [hg] at hc; cases hc
        · exact absurd hc (by decide)
      | succ n =>
        obtain ⟨g, z⟩ := sampleN_fz n h2
        exact ⟨g, fun _ => z (.inl rfl)⟩
    | sampleNew hg h1 =>
      obtain ⟨a, s1, h2, h3⟩ := StackOpenSpec.Runs.bind h1
      cases h3
      cases n with
      | zero =>
        have h4 : Runs (.ret []) _ _ _ := h2
        cases h4
        exact ⟨hg, fun _ => rfl⟩
      | succ n =>
        obtain ⟨g, z⟩ := sampleN_fz n h2
        exact ⟨g, fun _ => z (.inl hg)⟩

/-! ## The cuts -/

/-- **Cut 84**, back from the second `sample_vec`: the segment's challenges at frame 784, the lane's at 808 (each a
`Vec<F128>`, its block the call's); `seg_log` at 32, `64 - slot_log` at 552; the result in RBX, the instance's length
in R13, RBP the frame pointer; the challenges' counts; the rest from the first claim on; `FsZ`; the challenges'
blocks apart from the transcript. -/
structure At84 (K k : Nat) (m : MachineData) (seg rl : List V) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 84)
  bd : Body K m st
  sep : ∃ dg, Sep K m dg st.data.dmem
  tr : TrW C R m (fromFirst C (wtE C R m) (shapeOf m) (cmOf m) (instOf m) seg rl) st
  sgL : seg.length = (shapeOf m).segLog
  rlL : rl.length = laneBits
  seg : VecAt st.data.dmem (at' (B m) 784) 16 ∧ vecE st.data.dmem (at' (B m) 784) = seg ∧
    FreshV m st.data.dmem (at' (B m) 784)
  rl : VecAt st.data.dmem (at' (B m) 808) 16 ∧ vecE st.data.dmem (at' (B m) 808) = rl ∧
    FreshV m st.data.dmem (at' (B m) 808)
  sg : fw m st.data.dmem 32 = BitVec.ofNat 64 (shapeOf m).segLog
  sl : fw m st.data.dmem 552 = BitVec.ofNat 64 (64 - (shapeOf m).slotLog)
  args : Args m st.data.dmem
  rbx : reg st.data .rbx = outP m
  r13 : reg st.data .r13 = word m.dmem (at' (rspOf m) 8)
  rbp : reg st.data .rbp = at' (PB m) 40
  fz : FsZ m st.data.dmem
  onp : ∀ r ∈ WitPHead.old m st.data.dmem, WitPHead.NPs m st.data.dmem r.1 r.2

/-- **Cut 423**, the layer loop's head at step `i < depth` (in RCX): the claim `c` at frame 880, the tables `t` by
their words (R15, 304, 296, R12, 368, 360), `output_words`' words (capacity 408, pointer 400, length 528) and the
word weights (416, 128, 424); the result at 544; `eq_table`'s result slot (frame 560) in RDI, the transcript's
parts (`ps + 24` at 392, `ps + 232` at 520); `Keep`; the rest from the layer at step `i` on. -/
structure At423 (K k : Nat) (m : MachineData) (words ws : List V) (i : Nat) (c : C.Cl) (t : C.Tb)
    (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 423)
  bd : Body K m st
  sep : ∃ dg, Sep K m dg st.data.dmem
  step : i < (shapeOf m).depth
  tr : TrW C R m (fromHead C (wtE C R m) (shapeOf m) (cmOf m) (instOf m) words ws i c t) st
  rcx : reg st.data .rcx = BitVec.ofNat 64 i
  rdi : reg st.data .rdi = at' (B m) 560
  p24 : fw m st.data.dmem 392 = at' (psP m) 24
  p232 : fw m st.data.dmem 520 = at' (psP m) 232
  kp : Keep m st.data.dmem
  cl : R.clAt m st.data.dmem (at' (B m) 880) c
  tb : R.tbAt m st.data.dmem [reg st.data .r15, fw m st.data.dmem 304, fw m st.data.dmem 296, reg st.data .r12,
    fw m st.data.dmem 368, fw m st.data.dmem 360] t
  wd : VecS st.data.dmem (fw m st.data.dmem 408) (fw m st.data.dmem 400) (fw m st.data.dmem 528) words
  wt : VecS st.data.dmem (fw m st.data.dmem 416) (fw m st.data.dmem 128) (fw m st.data.dmem 424) ws
  args : Args m st.data.dmem
  out : fw m st.data.dmem 544 = outP m
  rbp : reg st.data .rbp = at' (PB m) 40

/-- **Cut 2624**, the layer loop's exit: the last claim `c` at frame 880, the tables (their words as at the head),
the words and the weights; `ps` in R14; `Keep`; the rest `finish`. (The walks run through 2624 to 2645: the step
into this cut and the one out of it each take a walk with 2624 added to the cuts.) -/
structure At2624 (K k : Nat) (m : MachineData) (words ws : List V) (c : C.Cl) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 2624)
  bd : Body K m st
  sep : ∃ dg, Sep K m dg st.data.dmem
  tr : TrW C R m (finish C (shapeOf m) (cmOf m) (instOf m) words ws c) st
  r14 : reg st.data .r14 = psP m
  kp : Keep m st.data.dmem
  cl : R.clAt m st.data.dmem (at' (B m) 880) c
  tb : ∃ t, R.tbAt m st.data.dmem [reg st.data .r15, fw m st.data.dmem 304, fw m st.data.dmem 296, reg st.data .r12,
    fw m st.data.dmem 368, fw m st.data.dmem 360] t
  wd : VecS st.data.dmem (fw m st.data.dmem 408) (fw m st.data.dmem 400) (fw m st.data.dmem 528) words
  wt : VecS st.data.dmem (fw m st.data.dmem 416) (fw m st.data.dmem 128) (fw m st.data.dmem 424) ws
  args : Args m st.data.dmem
  out : fw m st.data.dmem 544 = outP m
  rbp : reg st.data .rbp = at' (PB m) 40

/-- **Cut 2734**, past `open_outputs` (or its absence), the tables, words and weights freed: the outputs' point
`o` (`OutsAt`), the claim at frame 880; the instance's length in R13, `2 ^ n_log` in R14; `Keep`; the rest
`open_inputs`. -/
structure At2734 (K k : Nat) (m : MachineData) (o : Option (List V)) (c : C.Cl) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 2734)
  bd : Body K m st
  sep : ∃ dg, Sep K m dg st.data.dmem
  tr : TrW C R m ((C.openInputs (shapeOf m) (cmOf m) c).bind fun q => .ret ⟨q, o⟩) st
  outs : OutsAt m st o
  r13 : reg st.data .r13 = word m.dmem (at' (rspOf m) 8)
  r14 : reg st.data .r14 = BitVec.ofNat 64 (2 ^ (shapeOf m).nLog)
  kp : Keep m st.data.dmem
  cl : R.clAt m st.data.dmem (at' (B m) 880) c
  args : Args m st.data.dmem
  out : fw m st.data.dmem 544 = outP m
  rbp : reg st.data .rbp = at' (PB m) 40

/-- The return: `Spec`'s goal. -/
def Ret (K : Nat) (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post C R K m st.data

/-! ## The steps -/

/-- **The challenges** (0 to 84). -/
def ChalOk (K k : Nat) : Prop :=
  ∀ m, Pre C R K m → Eventually stepX (fun st => ∃ seg rl, At84 C R K k m seg rl st) ⟨m, Host.addrOf k⟩

/-- **To the layer loop** (84 to 423): the first claim, the output words and value, the tables. -/
def HeadOk (K k : Nat) : Prop :=
  ∀ m, Pre C R K m → ∀ seg rl st, At84 C R K k m seg rl st →
    Eventually stepX (fun st' => ∃ words ws c t, At423 C R K k m words ws 0 c t st') st

/-- **A layer** (423 to 423 at the next step, or to the exit 2624). -/
def LayerOk (K k : Nat) : Prop :=
  ∀ m, Pre C R K m → ∀ words ws i c t st, At423 C R K k m words ws i c t st →
    Eventually stepX (fun st' => (∃ c' t', At423 C R K k m words ws (i + 1) c' t' st') ∨
      ∃ c', At2624 C R K k m words ws c' st') st

/-- **The outputs' opening** (2624 to 2734). -/
def OutOk (K k : Nat) : Prop :=
  ∀ m, Pre C R K m → ∀ words ws c st, At2624 C R K k m words ws c st →
    Eventually stepX (fun st' => ∃ o, At2734 C R K k m o c st') st

/-- **The inputs' opening and the end** (2734 to the return). -/
def InOk (K k : Nat) : Prop :=
  ∀ m, Pre C R K m → ∀ o c st, At2734 C R K k m o c st → Eventually stepX (Ret C R K m) st

/-- **The five steps.** -/
structure Steps (K k : Nat) : Prop where
  chal : ChalOk C R K k
  head : HeadOk C R K k
  layer : LayerOk C R K k
  out : OutOk C R K k
  inp : InOk C R K k

end

end

end X86.Pilot.WitPCuts
