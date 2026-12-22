module

public import ProverAsm.Commit.X64.RunLayers.Quad.Calls
public import ProverAsm.Commit.X64.RunLayers.Lone.Inv

/-!
# The radix-4 closure: the block's invariant and the loop's facts

The block is four slabs of `q` rows of `n` words; group `r < q` is the rows `r`, `q + r`, `2q + r`,
`3q + r`. At the loop's cuts the block holds `QRows a d0 d j c`: the lanes of the groups before `j`,
and the lanes before `c` of group `j`, hold the radix-4 schedule (`runSchedule radix4Schedule` with
the block's three twiddles) of the input; the others are as at the entry `d0`. The input is the
block as the closure reads it at the entry (the source's when there is one). `QRows a d0 d q 0` is
`QuadPost`'s block (`QRows.post`).

From the loop on, the block is outer memory and the heap (`OutB`, `HB`); the closure's ends are
`Fin`.
-/

namespace ProverAsm.Commit.X64.RunLayers.Quad

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Commit.X64.RunLayers ProverAsm.Model.Ntt ProverAsm.Statement.Commit
open ProverAsm.Commit.X64.RunLayers.Lone (Done rsp_sub scratch_iff offStack_iff wordOf_congr base_of)
open LeanVM.Parameters

set_option Elab.async false

@[expose] public section

/-! ## The block -/

/-- Word `(r, l)` of the block in `d`. -/
def qblkAt (a : QuadArgs) (d : DataMem) (r l : Nat) : K :=
  kAt d (a.blk + BitVec.ofNat 64 (8 * (r * a.n + l)))

/-- Word `(r, l)` of the input in `d`: the block where the closure reads it. -/
def qinAt (a : QuadArgs) (d : DataMem) (r l : Nat) : K :=
  kAt d (a.inPtr + BitVec.ofNat 64 (8 * (a.start + r * a.n + l)))

/-- Lane `l` of group `r` after the schedule, from the input `d0`: its four words. -/
def grpOut (a : QuadArgs) (d0 : DataMem) (r l : Nat) : List K :=
  runSchedule radix4Schedule a.tws ((List.range 4).map fun i ↦ qinAt a d0 (i * a.q + r) l)

/-- **The block at `(j, c)`**: the done lanes of each group hold the schedule of the input `d0`'s,
the others are as in `d0`. -/
def QRows (a : QuadArgs) (d0 d : DataMem) (j c : Nat) : Prop :=
  ∀ r < a.q, ∀ l < a.n, ∀ i < 4,
    (Done j c r l → qblkAt a d (i * a.q + r) l = (grpOut a d0 r l).getD i 0) ∧
      (¬Done j c r l → qblkAt a d (i * a.q + r) l = qblkAt a d0 (i * a.q + r) l)

/-- Row `r` of slab `i` is a row of the block. -/
theorem slab_row_lt {q i r : Nat} (hi : i < 4) (hr : r < q) : i * q + r < 4 * q := by
  have := Nat.mul_le_mul_right q (show i + 1 ≤ 4 by omega)
  rw [Nat.add_mul, Nat.one_mul] at this
  omega

/-- A word of the block lies in it. -/
theorem qword_in (a : QuadArgs) {r l : Nat} (hr : r < 4 * a.q) (hl : l < a.n) :
    8 * (r * a.n + l) + 8 ≤ 8 * a.be := by
  have : (r + 1) * a.n ≤ 4 * a.q * a.n := Nat.mul_le_mul_right _ (by omega)
  unfold QuadArgs.be
  rw [Nat.add_mul, Nat.one_mul] at this
  omega

/-- A word of the block where the block's bytes agree. -/
theorem qblkAt_congr {a : QuadArgs} {d d' : DataMem}
    (h : ∀ i < 8 * a.be, d'.get? (a.blk + BitVec.ofNat 64 i) = d.get? (a.blk + BitVec.ofNat 64 i))
    {r l : Nat} (hr : r < 4 * a.q) (hl : l < a.n) : qblkAt a d' r l = qblkAt a d r l := by
  have hw := qword_in a hr hl
  have he : wordOf d' (a.blk + BitVec.ofNat 64 (8 * (r * a.n + l))) 8 =
      wordOf d (a.blk + BitVec.ofNat 64 (8 * (r * a.n + l))) 8 :=
    wordOf_congr fun i hi => by rw [addr_add]; exact h _ (by omega)
  unfold qblkAt kAt
  rw [he]

/-- **The block where its bytes are as in `d`.** -/
theorem QRows.frame {a : QuadArgs} {d0 d d' : DataMem} {j c : Nat} (h : QRows a d0 d j c)
    (hs : ∀ i < 8 * a.be, d'.get? (a.blk + BitVec.ofNat 64 i) = d.get? (a.blk + BitVec.ofNat 64 i)) :
    QRows a d0 d' j c := fun r hr l hl i hi => by
  rw [qblkAt_congr hs (slab_row_lt hi hr) hl]
  exact h r hr l hl i hi

/-- **Nothing done**: the block as at the entry. -/
theorem QRows.init {a : QuadArgs} {d0 d : DataMem}
    (h : ∀ i < 8 * a.be, d.get? (a.blk + BitVec.ofNat 64 i) = d0.get? (a.blk + BitVec.ofNat 64 i)) :
    QRows a d0 d 0 0 := fun r hr l hl i hi =>
  ⟨fun hd => by unfold Done at hd; omega, fun _ => qblkAt_congr h (slab_row_lt hi hr) hl⟩

/-- **No group or no lane**: every lane done. -/
theorem QRows.of_empty {a : QuadArgs} {d0 d : DataMem} {j c : Nat} (h : a.q = 0 ∨ a.n = 0) :
    QRows a d0 d j c := fun r hr l hl => by omega

/-- **Every group done**: `QuadPost`'s block. -/
theorem QRows.post {a : QuadArgs} {d0 d : DataMem} (h : QRows a d0 d a.q 0) :
    ∀ r < a.q, ∀ l < a.n, ∀ i < 4,
      kAt d (a.blk + BitVec.ofNat 64 (8 * ((i * a.q + r) * a.n + l))) =
        (runSchedule radix4Schedule a.tws ((List.range 4).map fun i ↦
          kAt d0 (a.inPtr + BitVec.ofNat 64 (8 * (a.start + (i * a.q + r) * a.n + l))))).getD i 0 :=
  fun r hr l hl i hi => (h r hr l hl i hi).1 (.inl hr)

/-- A group's lanes all done: the next group's head. -/
theorem QRows.next {a : QuadArgs} {d0 d : DataMem} {j : Nat} (h : QRows a d0 d j a.n) :
    QRows a d0 d (j + 1) 0 := fun r hr l hl i hi => by
  have he : Done (j + 1) 0 r l ↔ Done j a.n r l := by unfold Done; omega
  rw [he]
  exact h r hr l hl i hi

/-! ## The block as outer memory -/

section
variable [Host] {k S : Nat} {a : QuadArgs} {m0 : MachineData}

/-- The outer memory from the loop on: the stack below the frame and the block. -/
def OutB (S : Nat) (a : QuadArgs) (m0 : MachineData) (x : BitVec 64) : Prop :=
  Out S m0 x ∨ InRange a.blk (8 * a.be) x

/-- The heap from the loop on: the block. -/
abbrev HB (a : QuadArgs) : (Nat → BitVec 64) → BitVec 64 → Prop := fun _ x => InRange a.blk (8 * a.be) x

/-- The closure's ends: the return with `QuadPost`, or a stop entry. -/
def Fin (S : Nat) (a : QuadArgs) (m0 : MachineData) (st : MachineState) : Prop :=
  (st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ QuadPost S a m0 st.data) ∨ AtStop st

/-- **The block as at the entry**, at a cut whose regions are `R13`'s and whose writable bytes are
the pushes' frame and the frame: they are on the stack, apart from the block. -/
theorem blk_same (h : QuadPre S a m0) (hS : 800 ≤ S) {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out S m0) NoH A P g st) (hR : A.regions g = R13 a m0)
    (hd : A.dirty = [(0, 0, 48), (4, 0, 680)]) :
    ∀ i < 8 * a.be, st.data.dmem.get? (a.blk + BitVec.ofNat 64 i) =
      m0.dmem.get? (a.blk + BitVec.ofNat 64 i) := by
  obtain ⟨hS0, hS1⟩ := stack_facts h
  obtain ⟨-, -, -, -, -, -, -, -, hbm, hbo⟩ := pre_parts h
  have hnw := blk_nw h
  have hg := frame_geom (m0 := m0) (by omega)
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
  have hg := frame_geom (m0 := m0) (by omega)
  have h48 := rsp_sub (x := rspOf m0) (n := 48) (by omega)
  rw [offStack_iff hS0] at hbo
  rintro (ho | hb)
  · rw [out_iff hS0 hS] at ho
    exact R13_above h hS hr hi rfl ho.1 ho.2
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

/-- **A cut with more outer memory and heap**, its regions apart from the new outer memory. -/
theorem At2.widen {fsz : Nat} {Out Out' : BitVec 64 → Prop}
    {H H' : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2}
    {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz Out H A P g st) (hO : ∀ x, Out x → Out' x) (hH : ∀ x, H g x → H' g x)
    (hP : P' g st.data)
    (hout : ∀ r b n, (A.regions g)[r]? = some (b, n) → r ∉ A.born → ∀ i < n,
      ¬Out' (b + BitVec.ofNat 64 i)) :
    At2 k m0 fsz Out' H' A P' g st :=
  ⟨hA.pc, hA.fixed, hA.wf, hA.m, hA.kept,
    hA.frame.mono fun x hx => hx.imp id fun h => h.imp (hH x) fun h => h.imp (hO x) id, hout,
    fun r hr b n hb i hi => (hA.born r hr b n hb i hi).imp (hO _) id, hP⟩

/-- **A cut of the setup, as a cut of the loop**: `R13`'s regions, the frames its only writable
bytes; the block as at the entry. -/
theorem At2.toB (h : QuadPre S a m0) (hS : 800 ≤ S) {A : Cut2}
    {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out S m0) NoH A P g st) (hR : A.regions g = R13 a m0)
    (hd : A.dirty = [(0, 0, 48), (4, 0, 680)])
    (hP : P g st.data → QRows a m0.dmem st.data.dmem 0 0 → P' g st.data) :
    At2 k m0 48 (OutB S a m0) (HB a) A P' g st :=
  At2.widen hA (fun x hx => .inl hx) (fun x hx => hx.elim)
    (hP hA.p (QRows.init (blk_same h hS hA hR hd)))
    fun r b n hr _ i hi => R13_outB h hS (by rw [← hR]; exact hr) hi

end

/-! ## The loop's facts -/

section
variable [Host]

/-- Row `i` of slab `s` of the block. -/
def qrow (a : QuadArgs) (s i : Nat) : BitVec 64 := a.blk + BitVec.ofNat 64 (8 * ((s * a.q + i) * a.n))

/-- Row `i` of slab `s` of the source's block, at `p`. -/
def srow (a : QuadArgs) (p : BitVec 64) (s i : Nat) : BitVec 64 :=
  p + BitVec.ofNat 64 (8 * (a.start + (s * a.q + i) * a.n))

/-- The three twiddles, in ghosts `29` to `31`. -/
def TwG (a : QuadArgs) (g : Nat → BitVec 64) : Prop :=
  g 29 = (twiddleOf a.N a.layer a.gb).lane.toBitVec ∧
    g 30 = (twiddleOf a.N (a.layer + 1) (2 * a.gb)).lane.toBitVec ∧
    g 31 = (twiddleOf a.N (a.layer + 1) (2 * a.gb + 1)).lane.toBitVec

/-- Group `i`'s rows: its index (`41`), its rows in the block (`42` to `45`), its first row in the
source (`46`), or `0` without one; the source's others in the frame at `584(%rsp)` to `600(%rsp)`. -/
def GrpG (a : QuadArgs) (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) (i : Nat) : Prop :=
  g 41 = BitVec.ofNat 64 i ∧ g 42 = qrow a 0 i ∧ g 43 = qrow a 1 i ∧ g 44 = qrow a 2 i ∧
    g 45 = qrow a 3 i ∧
    match a.src with
    | none => g 46 = 0
    | some (p, _) => g 46 = srow a p 0 i ∧ ∀ s, 1 ≤ s → s < 4 →
        wordOf d.dmem (fBase m0 + BitVec.ofNat 64 (584 + 8 * s)) 8 = (srow a p s i).toNat

/-- **The loop's head** (`c193`): group `i < q` next, the groups before it done. -/
def P193 (S : Nat) (a : QuadArgs) (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) :
    Prop :=
  P11 S a m0 g d ∧ TwG a g ∧ ∃ i < a.q, GrpG a m0 g d i ∧ QRows a m0.dmem d.dmem i 0

/-- **The return's block** (`c1431`): every group done. -/
def P1431 (S : Nat) (a : QuadArgs) (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) :
    Prop :=
  P11 S a m0 g d ∧ QRows a m0.dmem d.dmem a.q 0

end

end

end ProverAsm.Commit.X64.RunLayers.Quad
