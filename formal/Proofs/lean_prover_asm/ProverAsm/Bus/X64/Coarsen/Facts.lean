module

public import ProverAsm.Bus.X64.Coarsen.Cuts
public import ProverAsm.Bus.X64.Kit
public import ProverAsm.Runtime.X64.GotSlots
public import Bridge.ProverAsm.Statement.RawVec
public import ProverAsm.Contract.Bus.Balance

/-!
# `gkr::coarsen`: the facts its cuts carry

The function's outer memory `Out` is the runtime's memory at the entry and the stack below the
frame; its heap part `Hp` the runtime's memory at the entry and what was not data memory then (the
blocks it allocates). A byte the function only reads (`Mine`: the runs, the GOT slots, the result
until the exit) is data memory at the entry, not the runtime's and not on the stack: no cut's dirty
range reaches it (`mine_kept`).

- `coarsen_take_succ`: the model's `coarsen` one run further;
- `Inp`: what the entry state gives, unpacked from `CoarsenPre`;
- the invariants of the cuts, `PH1` … `PT`, over the number `j` of runs read and the `Vec` so far
  (`VecInv`).
-/

namespace ProverAsm.Bus.X64.Coarsen

open ProverAsm.Commit.X64 (toNat_sub_ofNat)

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.Balance

set_option Elab.async false

@[expose] public section

/-! ## The model, one run at a time -/

/-- `coarsen` by one level, one run further: the run coarsened if it is not empty. -/
theorem coarsen_take_succ (ones : List (Nat × Nat)) {j : Nat} (hj : j < ones.length) :
    ProverAsm.Model.Gkr.coarsen (ones.take (j + 1)) 1 =
      ProverAsm.Model.Gkr.coarsen (ones.take j) 1 ++
        (if (ones[j].1 + 1) / 2 < ones[j].2 / 2 then [((ones[j].1 + 1) / 2, ones[j].2 / 2)]
          else []) := by
  rw [List.take_add_one, List.getElem?_eq_getElem hj]
  simp only [ProverAsm.Model.Gkr.coarsen, Option.toList_some, List.map_append, List.map_cons,
    List.map_nil, List.filter_append, pow_one]
  congr 1
  simp only [List.filter_cons, List.filter_nil, decide_eq_true_eq, show ones[j].1 + 2 - 1 =
    ones[j].1 + 1 by omega]

/-- The machine's ceiling of a half: `x - x / 2`. -/
theorem ceil_half (x : BitVec 64) :
    (x - (x >>> 1)).toNat = (x.toNat + 1) / 2 := by
  rw [BitVec.toNat_sub, BitVec.toNat_ushiftRight, Nat.shiftRight_one]
  have := x.isLt
  omega

theorem floor_half (x : BitVec 64) : (x >>> 1).toNat = x.toNat / 2 := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_one]

/-! ## Memory -/

/-- The function's outer memory: the runtime's at the entry and the stack below the frame. -/
def Out (σ0 : RtState) (S : Nat) (m0 : MachineData) (a : BitVec 64) : Prop :=
  σ0.own a ∨ InRange (rspOf m0 - BitVec.ofNat 64 S) (S - 96) a

/-- The heap part of the frame: the runtime's memory at the entry and what was not data memory then,
where the blocks the function allocates lie. -/
def Hp (σ0 : RtState) (m0 : MachineData) : (Nat → BitVec 64) → BitVec 64 → Prop :=
  fun _ a => σ0.own a ∨ Unm m0 a

/-- A byte the function only reads: data memory at the entry, not the runtime's, not the stack's. -/
def Mine (σ0 : RtState) (S : Nat) (m0 : MachineData) (a : BitVec 64) : Prop :=
  (m0.dmem.get? a).isSome ∧ ¬σ0.own a ∧ ¬scratchRet m0 S a

/-- Ranges `lim` of a cut are on the frame (region 0, the frame's 104 bytes) or on its born regions,
each within its region. -/
def DirtyIn (c : Cut2) (lim : List (Nat × Nat × Nat)) : Bool :=
  c.rs[0]? == some (17, 104) && lim.all fun q =>
    (q.1 == 0 || c.born.contains q.1) && decide (q.2.2 ≤ sizeAt c.toCut q.1)

/-- A cut's dirty ranges are on the frame or on born regions, each within its region. -/
def DirtyOk (c : Cut2) : Bool := DirtyIn c c.dirty

/-! ## The entry state -/

/-- The C function `coarsen` calls through its GOT slot. -/
def coarsenGot : List Label := ["malloc"]

/-- **What the frame lemmas read of the entry state**: the runtime's precondition, and the result's 24 bytes at
RDI data memory, off the stack, none of the runtime's and apart from its GOT slots. Every function with this frame
(six pushes, 40 bytes of locals, a result at RDI) gives it: `coarsen` (`CoarsenPre.base`) and `isa`'s
`spec_from_iter` (`Isa/FromIter`). -/
def Base [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) : Prop :=
  RtPre rt S σ0 m0 ∧ Mapped m0.dmem (reg m0 .rdi) 24 ∧ Regions σ0 m0 S [(reg m0 .rdi, 24)]

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {ones : List (Nat × Nat)}
  {m0 : MachineData}

/-- The entry state, unpacked. -/
theorem pre_parts (hpre : CoarsenPre rt S σ0 ones m0) :
    m0.df = false ∧ RtPre rt S σ0 m0 ∧ Mapped m0.dmem (reg m0 .rdi) 24 ∧
      (reg m0 .rdx).toNat = ones.length ∧ RangesAt m0.dmem (reg m0 .rsi) ones ∧
      Regions σ0 m0 S [(reg m0 .rdi, 24), (reg m0 .rsi, 16 * ones.length)] ∧
      GotAt m0 S [(reg m0 .rdi, 24)] coarsenGot ∧
      ∀ l ∈ coarsenGot, ∀ i < 8, ¬ σ0.own (off (gotAddr l) i) := by
  obtain ⟨hdf, hrt, hmap, hlen, hr, hreg⟩ := hpre
  obtain ⟨⟨hnw, -⟩, -, hga⟩ := hreg.1 (reg m0 .rdi, 24) (by simp)
  exact ⟨hdf, hrt, hmap, hlen, hr, hreg, hrt.gotAt (by decide)
    (by simp only [List.mem_singleton, forall_eq]; exact ⟨hnw, by decide, hga⟩)⟩

/-- The entry state's runtime precondition. -/
theorem pre_rt (hpre : CoarsenPre rt S σ0 ones m0) : RtPre rt S σ0 m0 :=
  (pre_parts hpre).2.1

/-- `coarsen`'s entry state gives the frame lemmas theirs. -/
theorem _root_.ProverAsm.Contract.Bus.Balance.CoarsenPre.base (hpre : CoarsenPre rt S σ0 ones m0) :
    Base rt S σ0 m0 := by
  obtain ⟨-, hrt, hmap, -, -, ⟨hall, -⟩, -⟩ := pre_parts hpre
  exact ⟨hrt, hmap, fun r hr => hall r (by rw [List.mem_singleton.mp hr]; simp),
    List.pairwise_singleton _ _⟩

/-- The entry's regions with a run: the result's and the runs'. -/
theorem pre_runs (hpre : CoarsenPre rt S σ0 ones m0) (_ : ones.length ≠ 0) :
    Regions σ0 m0 S [(reg m0 .rdi, 24), (reg m0 .rsi, 16 * ones.length)] := by
  exact (pre_parts hpre).2.2.2.2.2.1

/-- The stack's bounds at the entry. -/
theorem stack_facts (hB : Base rt S σ0 m0) :
    S ≤ (rspOf m0).toNat ∧ (rspOf m0).toNat + 8 ≤ 2 ^ 64 :=
  ⟨hB.1.1.1, hB.1.1.2.1⟩

/-- The stack's bytes are data memory at the entry and not the runtime's. -/
theorem stack_ok (hB : Base rt S σ0 m0) {a : BitVec 64} (h : scratchRet m0 S a) :
    (m0.dmem.get? a).isSome ∧ ¬σ0.own a := by
  obtain ⟨hS0, hS1⟩ := stack_facts hB
  have hlo := toNat_sub_ofNat (x := rspOf m0) hS0
  refine ⟨?_, hB.1.2.2.2.1 a h⟩
  unfold scratchRet at h
  rw [inRange_iff (by omega), hlo] at h
  obtain ⟨i, hi, rfl⟩ := addr_of_range (b := rspOf m0 - BitVec.ofNat 64 S) (a := a) (n := S + 8)
    (by omega) (by omega)
  exact hB.1.1.2.2 i hi

/-- The frame's 104 bytes, from 96 below the entry's RSP. -/
theorem frame_stack (hB : Base rt S σ0 m0) (hS : 96 ≤ S) {a : BitVec 64}
    (h1 : (rspOf m0).toNat - 96 ≤ a.toNat) (h2 : a.toNat < (rspOf m0).toNat + 8) :
    scratchRet m0 S a := by
  obtain ⟨hS0, hS1⟩ := stack_facts hB
  unfold scratchRet
  rw [inRange_iff (by rw [toNat_sub_ofNat hS0]; omega), toNat_sub_ofNat hS0]
  omega

/-- The outer memory is the runtime's at the entry or on the stack. -/
theorem out_cases (hB : Base rt S σ0 m0) {a : BitVec 64} (h : Out σ0 S m0 a) :
    σ0.own a ∨ scratchRet m0 S a := by
  obtain ⟨hS0, hS1⟩ := stack_facts hB
  refine h.imp id fun h => ?_
  unfold scratchRet
  rw [inRange_iff (by rw [toNat_sub_ofNat hS0]; omega)] at h ⊢
  omega

/-- A byte the function only reads is not outer memory. -/
theorem Mine.not_out (hB : Base rt S σ0 m0) {a : BitVec 64} (h : Mine σ0 S m0 a) :
    ¬Out σ0 S m0 a := fun ho => (out_cases hB ho).elim h.2.1 h.2.2

omit [Host] in
/-- A byte the function only reads is not where the entry had no data memory. -/
theorem Mine.not_unm {a : BitVec 64} (h : Mine σ0 S m0 a) : ¬Unm m0 a := fun hu => by
  have := h.1
  unfold Unm at hu
  rw [Option.isNone_iff_eq_none.mp hu] at this
  cases this

/-- A range of bytes at the entry that is data memory, none the runtime's, off the stack. -/
theorem mine_of_region (hB : Base rt S σ0 m0) {b : BitVec 64} {n : Nat}
    (hmap : Mapped m0.dmem b n) (hoff : OffStack m0 S b n) (hown : ∀ i < n, ¬σ0.own (off b i))
    {i : Nat} (hi : i < n) : Mine σ0 S m0 (b + BitVec.ofNat 64 i) := by
  obtain ⟨hS0, hS1⟩ := stack_facts hB
  obtain ⟨hnw, hap⟩ := hoff
  refine ⟨hmap i hi, hown i hi, fun hs => ?_⟩
  unfold scratchRet at hs
  unfold Apart at hap
  unfold NoWrap at hnw
  rw [inRange_iff (by rw [toNat_sub_ofNat hS0]; omega), toNat_sub_ofNat hS0, toNat_add_ofNat _ _ (by omega)] at hs
  rw [toNat_sub_ofNat hS0] at hap
  omega

/-! ## Dirty ranges -/

variable {k : Nat} {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
  {st : MachineState}

/-- The frame's base. -/
theorem base17 {rel : Option (BitVec 64 → Prop)}
    (hA : At2 k m0 96 (Out σ0 S m0) (Hp σ0 m0) c P g st rel) :
    g 17 = rspOf m0 - BitVec.ofNat 64 96 := by
  rw [← hA.fixed.base]; bv_omega

/-- **A byte of ranges on the frame or born regions** (a cut's dirty ranges, a leaf's writes) is on the stack, the
runtime's at the entry, or was not data memory then. -/
theorem dirty_cases {rel : Option (BitVec 64 → Prop)}
    (hB : Base rt S σ0 m0) (hS : 96 ≤ S)
    (hA : At2 k m0 96 (Out σ0 S m0) (Hp σ0 m0) c P g st rel) {lim : List (Nat × Nat × Nat)}
    (hc : DirtyIn c lim = true) {a : BitVec 64}
    (h : InLim (c.envAt k g st.data) lim a) : scratchRet m0 S a ∨ σ0.own a ∨ Unm m0 a := by
  obtain ⟨hS0, hS1⟩ := stack_facts hB
  simp only [DirtyIn, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Bool.or_eq_true,
    List.contains_eq_mem, decide_eq_true_eq] at hc
  obtain ⟨hrs, hd⟩ := hc
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  have hb' : (c.regions g)[q.1]? = some (b, sz) := hb
  obtain ⟨hr, hsz⟩ := hd q hq
  rw [sizeAt_of hb'] at hsz
  have hnw := hA.wf.noWrap q.1 b sz hb
  rcases hr with h0 | hborn
  · rw [h0] at hb'
    rw [Cut.regions_get, hrs] at hb'
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb'
    obtain ⟨rfl, rfl⟩ := hb'
    rw [base17 hA, toNat_sub_ofNat (by omega)] at h1 h2
    exact .inl (frame_stack hB hS (by omega) (by omega))
  · obtain ⟨i, hi, rfl⟩ := addr_of_range (b := b) (a := a) (n := sz) (by omega) (by omega)
    rcases hA.born q.1 hborn b sz hb' i hi with h | h
    · exact (out_cases hB h).elim (fun h => .inr (.inl h)) .inl
    · exact .inr (.inr (by unfold Unm; rw [h]; rfl))

/-- **A byte the function only reads is as at the entry.** -/
theorem mine_kept (hB : Base rt S σ0 m0) (hS : 96 ≤ S)
    (hA : At2 k m0 96 (Out σ0 S m0) (Hp σ0 m0) c P g st (rtRel σ0.own)) (hc : DirtyOk c = true) {a : BitVec 64}
    (ha : Mine σ0 S m0 a) : st.data.dmem.get? a = m0.dmem.get? a := by
  refine hA.frame a fun h => ?_
  rcases h with h | h | h | h
  · rcases dirty_cases hB hS hA hc h with h | h | h
    · exact ha.2.2 h
    · exact ha.2.1 h
    · exact ha.not_unm h
  · exact h.elim ha.2.1 ha.not_unm
  · exact ha.not_out hB h
  · exact ha.not_unm h

/-- **A byte the function only reads is as at the entry** after a leaf from a cut whose writes are on the frame or
born regions. -/
theorem mine_leaf (hB : Base rt S σ0 m0) (hS : 96 ≤ S)
    (hA : At2 k m0 96 (Out σ0 S m0) (Hp σ0 m0) c P g st (rtRel σ0.own)) (hc : DirtyOk c = true) {Sy : SState} {d : MachineData}
    (hm : Match (c.envAt k g st.data) Sy d) {lim : List (Nat × Nat × Nat)} (hw : writesWithin Sy lim = true)
    (hl : DirtyIn c lim = true) {a : BitVec 64} (ha : Mine σ0 S m0 a) : d.dmem.get? a = m0.dmem.get? a := by
  refine (hm.sameOutside_within hA.wf hw a fun h => ?_).trans (mine_kept hB hS hA hc ha)
  rcases dirty_cases hB hS hA hl h with h | h | h
  · exact ha.2.2 h
  · exact ha.2.1 h
  · exact ha.not_unm h

/-! ## The inputs -/

omit [Host] in
/-- The runs' bytes are data memory. -/
theorem ranges_mapped {d : DataMem} {a : BitVec 64} {rs : List (Nat × Nat)} (h : RangesAt d a rs) :
    Mapped d a (16 * rs.length) := by
  intro i hi
  have hj : i / 16 < rs.length := by omega
  obtain ⟨h1, h2⟩ := h.2 (i / 16) hj
  have hb : ∀ {x : Nat}, UsizeAt d (off a (16 * (i / 16) + 8 * (i % 16 / 8))) x →
      (d.get? (a + BitVec.ofNat 64 i)).isSome := by
    intro x hx
    have := bytes_of_usizeAt hx (i % 8) (by omega)
    rw [off, BitVec.add_assoc, ← BitVec.ofNat_add,
      show 16 * (i / 16) + 8 * (i % 16 / 8) + i % 8 = i by omega] at this
    rw [this]; rfl
  by_cases ht : i % 16 < 8
  · exact hb (x := rs[i / 16].1) (by rwa [show i % 16 / 8 = 0 by omega, Nat.mul_zero, Nat.add_zero])
  · exact hb (x := rs[i / 16].2) (by rwa [show i % 16 / 8 = 1 by omega, Nat.mul_one])

/-- **The runs are the function's to read**: their bytes. -/
theorem ones_mine (hpre : CoarsenPre rt S σ0 ones m0) {i : Nat} (hi : i < 16 * ones.length) :
    Mine σ0 S m0 (reg m0 .rsi + BitVec.ofNat 64 i) := by
  obtain ⟨-, -, -, -, hr, -⟩ := pre_parts hpre
  obtain ⟨hoff, hown, -⟩ := (pre_runs hpre (by omega)).1 (reg m0 .rsi, 16 * ones.length) (by simp)
  exact mine_of_region hpre.base (ranges_mapped hr) hoff hown hi

/-- **The result is the function's** until the exit: its 24 bytes. -/
theorem res_mine (hB : Base rt S σ0 m0) {i : Nat} (hi : i < 24) :
    Mine σ0 S m0 (reg m0 .rdi + BitVec.ofNat 64 i) := by
  obtain ⟨hoff, hown, -⟩ := hB.2.2.1 (reg m0 .rdi, 24) (by simp)
  exact mine_of_region hB hB.2.1 hoff hown hi

/-- **A GOT slot of the runtime's is the function's to read**, and not the result's. -/
theorem got_mine (hB : Base rt S σ0 m0) {l : Label} (hl : l ∈ runtimeSyms) {i : Nat}
    (hi : i < 8) : Mine σ0 S m0 (gotAddr l + BitVec.ofNat 64 i) ∧
      ¬InRange (reg m0 .rdi) 24 (gotAddr l + BitVec.ofNat 64 i) := by
  obtain ⟨hw, -, hno⟩ := hB.1.2.2.2.2.1.1 l hl
  exact ⟨⟨hw.1 i hi, hno i hi, hB.1.2.2.2.2.2 l hl i hi⟩,
    (hB.2.2.1 (reg m0 .rdi, 24) (by simp)).2.2 l hl i hi⟩

end

/-! ## The executor's arithmetic at 64 bits -/

theorem add64 (x y : BitVec 64) : BinOp.apply .add .W64 x y = x + y := by
  simp [BinOp.apply, low, ext]

theorem sub64 (x y : BitVec 64) : BinOp.apply .sub .W64 x y = x - y := by
  simp [BinOp.apply, low, ext]

theorem and64 (x : BitVec 64) : BinOp.apply .and .W64 x x = x := by
  simp [BinOp.apply, low, ext]

theorem shr1 (x : BitVec 64) : BinOp.apply .shr .W64 x 1#64 = x >>> 1 := by
  simp [BinOp.apply, low, ext, shiftCount, shiftMask]

theorem shl4 (x : BitVec 64) : BinOp.apply .shl .W64 x 4#64 = x <<< 4 := by
  simp [BinOp.apply, low, ext, shiftCount, shiftMask]

theorem eq64 (x y : BitVec 64) : CmpOp.apply .eq .W64 x y = (x == y) := by
  simp [CmpOp.apply, low]

theorem ult64 (x y : BitVec 64) : CmpOp.apply .ult .W64 x y = decide (x.toNat < y.toNat) := by
  simp [CmpOp.apply, low, BitVec.ult]

theorem shl4_toNat (x : BitVec 64) (h : 16 * x.toNat < 2 ^ 64) : (x <<< 4).toNat = 16 * x.toNat := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega

/-! ## The cuts' invariants -/

/-- The slice's end (ghost 19) and the next run's address (ghost 20), `j` runs read. -/
def Pos (ones : List (Nat × Nat)) (m0 : MachineData) (g : Nat → BitVec 64) (j : Nat) : Prop :=
  g 19 = reg m0 .rsi + BitVec.ofNat 64 (16 * ones.length) ∧
    g 20 = reg m0 .rsi + BitVec.ofNat 64 (16 * j)

/-- The runs coarsened from the first `j`. -/
abbrev outOf (ones : List (Nat × Nat)) (j : Nat) : List (Nat × Nat) :=
  ProverAsm.Model.Gkr.coarsen (ones.take j) 1

/-- **The `Vec` so far**, its capacity at ghost `cp`, its pointer at `pp`, its length at 26: the
runtime at some `σ` whose live blocks are the entry's and the `Vec`'s, a block it handed out during
the call, holding the runs coarsened from the first `j`. -/
def VecInv [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (ones : List (Nat × Nat)) (j cp pp : Nat)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ σ, RtAt rt σ0 m0 σ d ∧ σ.live = (g pp, 16 * (g cp).toNat) :: σ0.live ∧
    NewBlk σ0 m0 σ d (g pp) (16 * (g cp).toNat) ∧ RangesAt d.dmem (g pp) (outOf ones j) ∧
    (outOf ones j).length = (g 26).toNat ∧ (g 26).toNat ≤ (g cp).toNat ∧
    16 * (g cp).toNat < 2 ^ 63 ∧ g pp ≠ 0 ∧ (g pp).toNat % 8 = 0 ∧ 0 < (g cp).toNat

/-- At `h1`: no run so far coarsens to anything; RDX the bytes left. -/
def PH1 [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (ones : List (Nat × Nat))
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  d.df = false ∧ RtAt rt σ0 m0 σ0 d ∧ ∃ j ≤ ones.length, Pos ones m0 g j ∧
    (g 21).toNat = 16 * (ones.length - j) ∧ outOf ones j = []

/-- At `l1`: as `h1`, a run left. -/
def PL1 [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (ones : List (Nat × Nat))
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  d.df = false ∧ RtAt rt σ0 m0 σ0 d ∧ ∃ j < ones.length, Pos ones m0 g j ∧
    (g 21).toNat = 16 * (ones.length - j) ∧ outOf ones j = []

/-- After `malloc`: the first run (ghosts 23, 24), and RAX (ghost 22) null with the live blocks as
they were, or a new live block of 64 bytes. -/
def PPm [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (ones : List (Nat × Nat))
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  d.df = false ∧ (∃ j ≤ ones.length, Pos ones m0 g j ∧ outOf ones j = [((g 23).toNat, (g 24).toNat)]) ∧
    ∃ σ1, RtAt rt σ0 m0 σ1 d ∧ ((g 22 = 0 ∧ σ1.live = σ0.live) ∨
      (g 22 ≠ 0 ∧ σ1.live = (g 22, 64) :: σ0.live ∧ NewBlk σ0 m0 σ1 d (g 22) 64 ∧
        (g 22).toNat % 16 = 0))

/-- At `blk`: the new block of 64 bytes at ghost 22. -/
def PBlk [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (ones : List (Nat × Nat))
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  d.df = false ∧ (∃ j ≤ ones.length, Pos ones m0 g j ∧ outOf ones j = [((g 23).toNat, (g 24).toNat)]) ∧
    ∃ σ1, RtAt rt σ0 m0 σ1 d ∧ g 22 ≠ 0 ∧ σ1.live = (g 22, 64) :: σ0.live ∧
      NewBlk σ0 m0 σ1 d (g 22) 64 ∧ (g 22).toNat % 16 = 0

/-- At `h2`: the `Vec` of the runs read so far. -/
def PH2 [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (ones : List (Nat × Nat))
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  d.df = false ∧ ∃ j ≤ ones.length, Pos ones m0 g j ∧ VecInv rt σ0 m0 ones j 27 25 g d

/-- At `l2`: as `h2`, a run left. -/
def PL2 [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (ones : List (Nat × Nat))
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  d.df = false ∧ ∃ j < ones.length, Pos ones m0 g j ∧ VecInv rt σ0 m0 ones j 27 25 g d

/-- At `rv`: run `j` read, nonempty coarsened (ghosts 28, 29), the `Vec` regrown (capacity 30,
pointer 31) with room for it. -/
def PRv [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (ones : List (Nat × Nat))
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  d.df = false ∧ ∃ j < ones.length, Pos ones m0 g (j + 1) ∧ VecInv rt σ0 m0 ones j 30 31 g d ∧
    (g 26).toNat < (g 30).toNat ∧ outOf ones (j + 1) = outOf ones j ++ [((g 28).toNat, (g 29).toNat)]

/-- At `t`: as `rv` with the `Vec` at ghosts 27 and 25, the slot (ghost 32) after its runs. -/
def PT [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (ones : List (Nat × Nat))
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  d.df = false ∧ ∃ j < ones.length, Pos ones m0 g (j + 1) ∧ VecInv rt σ0 m0 ones j 27 25 g d ∧
    (g 26).toNat < (g 27).toNat ∧ outOf ones (j + 1) = outOf ones j ++ [((g 28).toNat, (g 29).toNat)] ∧
    g 32 = g 25 + BitVec.ofNat 64 (16 * (g 26).toNat)

end

end ProverAsm.Bus.X64.Coarsen
