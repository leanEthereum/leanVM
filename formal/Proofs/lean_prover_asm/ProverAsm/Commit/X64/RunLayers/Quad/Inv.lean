module

public import ProverAsm.Commit.X64.RunLayers.Quad.Calls
public import ProverAsm.Commit.X64.RunLayers.Lone.Inv
public import ProverAsm.Commit.X64.RunLayers.Memcpy

/-!
# The radix-4 closure: the block's invariant and the loop's facts

The block is `QuadArgs.shape`: four slabs of `q` rows of `n` words, group `r < q` the rows `r`,
`q + r`, `2q + r`, `3q + r`. At the loop's cuts it holds `a.shape.Rows d0 d j c` (`RunLayers/Rows`);
`a.shape.Rows d0 d q 0` is `QuadPost`'s block (`Shape.Rows.post`).

From the loop on, the block is outer memory and the heap (`OutB`, `HB`); the closure's ends are
`Fin`.
-/

namespace ProverAsm.Commit.X64.RunLayers.Quad

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Commit.X64.RunLayers ProverAsm.Model.Ntt ProverAsm.Statement.Commit
open LeanVM.Parameters

set_option Elab.async false

@[expose] public section

/-! ## The block as outer memory -/

section
variable [Host] {k S : Nat} {a : QuadArgs} {m0 : MachineData}

/-- The outer memory from the loop on: the stack below the frame and the block. -/
abbrev OutB (S : Nat) (a : QuadArgs) (m0 : MachineData) : BitVec 64 → Prop :=
  OutBlk 680 S a.blk (8 * a.be) m0

/-- The heap from the loop on: the block. -/
abbrev HB (a : QuadArgs) : (Nat → BitVec 64) → BitVec 64 → Prop := HBlk a.blk (8 * a.be)

/-- The closure's ends: the return with `QuadPost`, or a stop entry. -/
def Fin (S : Nat) (a : QuadArgs) (m0 : MachineData) (st : MachineState) : Prop :=
  (st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ QuadPost S a m0 st.data) ∨ AtStop st

/-- **The block as at the entry**, at a cut whose regions are `R13`'s and whose writable bytes are
the pushes' frame and the frame: they are on the stack, apart from the block. -/
theorem blk_same (h : QuadPre S a m0) (hS : 800 ≤ S) {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out 680 S m0) NoH A P g st) (hR : A.regions g = R13 a m0)
    (hd : A.dirty = [(0, 0, 48), (4, 0, 680)]) :
    ∀ i < 8 * a.be, st.data.dmem.get? (a.blk + BitVec.ofNat 64 i) =
      m0.dmem.get? (a.blk + BitVec.ofNat 64 i) := by
  obtain ⟨hS0, hS1⟩ := stack_facts h
  obtain ⟨-, -, -, -, -, -, -, -, hbm, hbo⟩ := pre_parts h
  have hnw := blk_nw h
  have hg := frame_geom 680 (m0 := m0) (by omega)
  rw [offStack_iff hS0] at hbo
  intro i hi
  have hx : (a.blk + BitVec.ofNat 64 i).toNat = a.blk.toNat + i := toNat_add_ofNat _ _ (by omega)
  have hns : ¬scratch m0 S (a.blk + BitVec.ofNat 64 i) := by
    rw [scratch_iff hS0, hx]; omega
  refine hA.frame _ fun hc => ?_
  rcases hc with hc | hc | hc | hc
  · rw [hd] at hc
    exact hns (scr_of_inLim h hS (env := A.envAt k g st.data)
      (by show (A.regions g)[0]? = _; rw [hR]; rfl) (.inl (by show (A.regions g)[4]? = _; rw [hR]; rfl))
      (by decide) hc)
  · exact hc
  · rw [out_iff hS0 hS, hx] at hc; omega
  · have hm := hbm i hi
    unfold Unm at hc
    rw [Option.isNone_iff_eq_none.mp hc] at hm
    cases hm

/-- **No byte of `R13`'s regions is outer memory** from the loop on. -/
theorem R13_outB (h : QuadPre S a m0) (hS : 800 ≤ S) {r : Nat} {b : BitVec 64} {n : Nat}
    (hr : (R13 a m0)[r]? = some (b, n)) {i : Nat} (hi : i < n) :
    ¬OutB S a m0 (b + BitVec.ofNat 64 i) := by
  obtain ⟨hS0, hS1⟩ := stack_facts h
  obtain ⟨-, -, -, -, -, -, -, -, -, hbo⟩ := pre_parts h
  have hnw := blk_nw h
  have hg := frame_geom 680 (m0 := m0) (by omega)
  have h48 := rsp_sub (x := rspOf m0) (n := 48) (by omega)
  rw [offStack_iff hS0] at hbo
  rintro (ho | hb)
  · rw [out_iff hS0 hS] at ho
    exact above h hS (R13_cases hr) hi rfl ho.1 ho.2
  · rw [inRange_iff hnw] at hb
    rcases R13_cases hr with hx | hx | hx
    · obtain ⟨hnw', -, -, hap⟩ := offs_ok h _ hx
      dsimp only at hnw' hap
      unfold Apart at hap
      rw [toNat_add_ofNat _ _ (by omega)] at hb
      omega
    · cases hx
      rw [toNat_add_ofNat _ _ (by rw [h48]; omega), h48] at hb
      omega
    · cases hx
      rw [toNat_add_ofNat _ _ (by omega)] at hb
      omega

/-- **A cut of the setup, as a cut of the loop**: `R13`'s regions, the frames its only writable
bytes; the block as at the entry. -/
theorem At2.toB (h : QuadPre S a m0) (hS : 800 ≤ S) {A : Cut2}
    {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out 680 S m0) NoH A P g st) (hR : A.regions g = R13 a m0)
    (hd : A.dirty = [(0, 0, 48), (4, 0, 680)])
    (hP : P g st.data → a.shape.Rows m0.dmem st.data.dmem 0 0 → P' g st.data) :
    At2 k m0 48 (OutB S a m0) (HB a) A P' g st :=
  At2.widen hA (fun x hx => .inl hx) (fun x hx => hx.elim)
    (hP hA.p (Shape.Rows.init (blk_same h hS hA hR hd)))
    fun r b n hr _ i hi => R13_outB h hS (by rw [← hR]; exact hr) hi

end

/-! ## The loop's facts -/

section
variable [Host]

/-- The three twiddles, in ghosts `29` to `31`. -/
def TwG (a : QuadArgs) (g : Nat → BitVec 64) : Prop :=
  g 29 = (twiddleOf a.N a.layer a.gb).lane.toBitVec ∧
    g 30 = (twiddleOf a.N (a.layer + 1) (2 * a.gb)).lane.toBitVec ∧
    g 31 = (twiddleOf a.N (a.layer + 1) (2 * a.gb + 1)).lane.toBitVec

/-- Group `i`'s rows: its index (`41`), its rows in the block (`42` to `45`), its first row in the
source (`46`), or `0` without one; the source's others in the frame at `584(%rsp)` to `600(%rsp)`. -/
def GrpG (a : QuadArgs) (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) (i : Nat) : Prop :=
  g 41 = BitVec.ofNat 64 i ∧ g 42 = a.shape.row 0 i ∧ g 43 = a.shape.row 1 i ∧ g 44 = a.shape.row 2 i ∧
    g 45 = a.shape.row 3 i ∧
    match a.src with
    | none => g 46 = 0
    | some (p, _) => g 46 = a.shape.srow p 0 i ∧ ∀ s, 1 ≤ s → s < 4 →
        wordOf d.dmem (fBase 680 m0 + BitVec.ofNat 64 (584 + 8 * s)) 8 = (a.shape.srow p s i).toNat

/-- **The loop's facts**: `P11`, the twiddles, `quarter` and `num_ntts`, which is not zero (the
setup's division by it). -/
def QL (S : Nat) (a : QuadArgs) (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  P11 S a m0 g d ∧ TwG a g ∧ g 55 = BitVec.ofNat 64 a.q ∧ g 56 = BitVec.ofNat 64 a.n ∧ 0 < a.n

/-- **The loop's head** (`c193`): group `i < q` next, the groups before it done. -/
def P193 (S : Nat) (a : QuadArgs) (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) :
    Prop :=
  QL S a m0 g d ∧ ∃ i < a.q, GrpG a m0 g d i ∧ a.shape.Rows m0.dmem d.dmem i 0

/-- **The return's block** (`c1431`): every group done. -/
def P1431 (S : Nat) (a : QuadArgs) (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) :
    Prop :=
  P11 S a m0 g d ∧ a.shape.Rows m0.dmem d.dmem a.q 0

end

end

end ProverAsm.Commit.X64.RunLayers.Quad
