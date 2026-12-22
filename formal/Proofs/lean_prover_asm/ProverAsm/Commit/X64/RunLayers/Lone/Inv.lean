module

public import ProverAsm.Commit.X64.RunLayers.Lone.Entry

/-!
# The lone-layer closure: the block's invariant and the loops' facts

The block is `2 · half` rows of `n` words; row `r < half` pairs with row `half + r`. At the loops'
cuts the block holds `Rows a d0 d j c`: the pairs of rows before `j`, and of lanes before `c` in row
`j`, hold their butterfly (`bfly` with the block's twiddle) of the input, the rest the input; the
input is the block as the closure reads it at the entry `d0` (the source's when there is one).
`Rows a d0 d half 0` is `LonePost`'s block (`Rows.post`).

The loops' facts: `MulG` and `AddG`, the numbers the mul path (twiddle nonzero) and the add path keep
in ghosts (`c109`'s and `c239`'s registers and frame words); `P109`, `P239` at a row's head.
-/

namespace ProverAsm.Commit.X64.RunLayers.Lone

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Commit.X64.RunLayers ProverAsm.Model.Ntt
open LeanVM.Parameters

set_option Elab.async false

@[expose] public section

/-! ## The block -/

/-- Word `(r, l)` of the block in `d`. -/
def blkAt (a : LoneArgs) (d : DataMem) (r l : Nat) : K :=
  kAt d (a.blk + BitVec.ofNat 64 (8 * (r * a.n + l)))

/-- Word `(r, l)` of the input in `d`: the block where the closure reads it. -/
def inAt (a : LoneArgs) (d : DataMem) (r l : Nat) : K :=
  kAt d (a.inPtr + BitVec.ofNat 64 (8 * (a.start + r * a.n + l)))

/-- Lane `l` of row pair `r` is done at `(j, c)`: a row pair before `j`, or a lane before `c` of
row pair `j`. -/
def Done (j c r l : Nat) : Prop := r < j ∨ (r = j ∧ l < c)

/-- **The block at `(j, c)`**: the done pairs of words hold their butterfly of the input `d0`'s, the
others the input. -/
def Rows (a : LoneArgs) (d0 d : DataMem) (j c : Nat) : Prop :=
  ∀ r < a.half, ∀ l < a.n,
    (Done j c r l → blkAt a d r l = (bfly a.tw (inAt a d0 r l) (inAt a d0 (a.half + r) l)).1 ∧
      blkAt a d (a.half + r) l = (bfly a.tw (inAt a d0 r l) (inAt a d0 (a.half + r) l)).2) ∧
    (¬Done j c r l → blkAt a d r l = inAt a d0 r l ∧
      blkAt a d (a.half + r) l = inAt a d0 (a.half + r) l)

/-- A word of the block lies in it. -/
theorem word_in (a : LoneArgs) {r l : Nat} (hr : r < 2 * a.half) (hl : l < a.n) :
    8 * (r * a.n + l) + 8 ≤ 8 * a.be := by
  have : (r + 1) * a.n ≤ 2 * a.half * a.n := Nat.mul_le_mul_right _ (by omega)
  unfold LoneArgs.be
  rw [Nat.add_mul, Nat.one_mul] at this
  omega

/-- A word of the block where the block's bytes agree. -/
theorem blkAt_congr {a : LoneArgs} {d d' : DataMem}
    (h : ∀ i < 8 * a.be, d'.get? (a.blk + BitVec.ofNat 64 i) = d.get? (a.blk + BitVec.ofNat 64 i))
    {r l : Nat} (hr : r < 2 * a.half) (hl : l < a.n) : blkAt a d' r l = blkAt a d r l := by
  have hw := word_in a hr hl
  have he : wordOf d' (a.blk + BitVec.ofNat 64 (8 * (r * a.n + l))) 8 =
      wordOf d (a.blk + BitVec.ofNat 64 (8 * (r * a.n + l))) 8 :=
    wordOf_congr fun i hi => by rw [addr_add]; exact h _ (by omega)
  unfold blkAt kAt
  rw [he]

/-- **The block where its bytes are as in `d`.** -/
theorem Rows.frame {a : LoneArgs} {d0 d d' : DataMem} {j c : Nat} (h : Rows a d0 d j c)
    (hs : ∀ i < 8 * a.be, d'.get? (a.blk + BitVec.ofNat 64 i) = d.get? (a.blk + BitVec.ofNat 64 i)) :
    Rows a d0 d' j c := fun r hr l hl => by
  rw [blkAt_congr hs (by omega) hl, blkAt_congr hs (by omega) hl]
  exact h r hr l hl

/-- **No pair done**: the block is the input. -/
theorem Rows.init {a : LoneArgs} {d0 d : DataMem}
    (h : ∀ r < 2 * a.half, ∀ l < a.n, blkAt a d r l = inAt a d0 r l) : Rows a d0 d 0 0 :=
  fun r hr l hl => ⟨fun hd => by unfold Done at hd; omega,
    fun _ => ⟨h r (by omega) l hl, h (a.half + r) (by omega) l hl⟩⟩

/-- A row pair's lanes all done: the next row pair's head. -/
theorem Rows.next {a : LoneArgs} {d0 d : DataMem} {j : Nat} (h : Rows a d0 d j a.n) :
    Rows a d0 d (j + 1) 0 := fun r hr l hl => by
  have he : Done (j + 1) 0 r l ↔ Done j a.n r l := by unfold Done; omega
  rw [he]
  exact h r hr l hl

/-- **Every row pair done**: `LonePost`'s block. -/
theorem Rows.post {a : LoneArgs} {d0 d : DataMem} (h : Rows a d0 d a.half 0) :
    ∀ r < a.half, ∀ l < a.n,
      let u := kAt d0 (a.inPtr + BitVec.ofNat 64 (8 * (a.start + r * a.n + l)))
      let v := kAt d0 (a.inPtr + BitVec.ofNat 64 (8 * (a.start + (a.half + r) * a.n + l)))
      kAt d (a.blk + BitVec.ofNat 64 (8 * (r * a.n + l))) = (bfly a.tw u v).1 ∧
        kAt d (a.blk + BitVec.ofNat 64 (8 * ((a.half + r) * a.n + l))) = (bfly a.tw u v).2 :=
  fun r hr l hl => (h r hr l hl).1 (.inl hr)

/-- With no source, the input is the block. -/
theorem inAt_none {a : LoneArgs} (hs : a.src = none) (d : DataMem) (r l : Nat) :
    inAt a d r l = blkAt a d r l := by
  unfold inAt blkAt LoneArgs.inPtr LoneArgs.blk
  rw [hs, Option.map_none, Option.getD_none, BitVec.add_assoc, ← BitVec.ofNat_add,
    show 8 * a.start + 8 * (r * a.n + l) = 8 * (a.start + r * a.n + l) by omega]

/-! ## The block at the cuts before the loops -/

section
variable [Host] {k S : Nat} {a : LoneArgs} {m0 : MachineData}

/-- **The block as at the entry**, at a cut whose regions are `R13`'s and whose writable bytes are
the pushes' frame and the frame: they are on the stack, apart from the block. -/
theorem blk_same (h : LonePre S a m0) (hS : 400 ≤ S) {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out 296 S m0) NoH A P g st) (hR : A.regions g = R13 a m0)
    (hd : A.dirty = [(0, 0, 48), (4, 0, 296)]) :
    ∀ i < 8 * a.be, st.data.dmem.get? (a.blk + BitVec.ofNat 64 i) =
      m0.dmem.get? (a.blk + BitVec.ofNat 64 i) := by
  obtain ⟨hS0, hS1⟩ := stack_facts h
  obtain ⟨-, -, -, -, -, -, -, -, hbm, hbo⟩ := pre_parts h
  have hnw := blk_nw h
  have hg := frame_geom 296 (m0 := m0) (by omega)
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

end

/-! ## The loops' facts -/

section
variable [Host]

/-- The mul path's numbers, as `c109`'s ghosts hold them: the twiddle (`29`, broadcast in YMM5 and
the frame), `n` (`31`), `half` (`32`), the block (`33`), `n · half` (`42`, and `39`, the bottom
half's length), `(n + 4) / 4` (`40`), `n / 4` (`41`), `n` rounded down to 4 (`43`), `n mod 4`
(`44`) and its bytes (`45`), a row's bytes (`46`), the bottom half (`47`). -/
def MulG (a : LoneArgs) (g : Nat → BitVec 64) : Prop :=
  g 29 = a.tw.lane.toBitVec ∧ g 31 = BitVec.ofNat 64 a.n ∧ g 32 = BitVec.ofNat 64 a.half ∧
    g 33 = a.blk ∧ g 39 = BitVec.ofNat 64 (a.n * a.half) ∧ g 40 = BitVec.ofNat 64 ((a.n + 4) / 4) ∧
    g 41 = BitVec.ofNat 64 (a.n / 4) ∧ g 42 = BitVec.ofNat 64 (a.n * a.half) ∧
    g 43 = BitVec.ofNat 64 (4 * (a.n / 4)) ∧ g 44 = BitVec.ofNat 64 (a.n % 4) ∧
    g 45 = BitVec.ofNat 64 (8 * (a.n % 4)) ∧ g 46 = BitVec.ofNat 64 (8 * a.n) ∧
    g 47 = a.blk + BitVec.ofNat 64 (8 * (a.n * a.half))

/-- Row pair `j` of the mul path: its index (`30`), its top row (`37`) and its bottom row (`38`). -/
def MulRow (a : LoneArgs) (g : Nat → BitVec 64) (j : Nat) : Prop :=
  g 30 = BitVec.ofNat 64 j ∧ g 37 = a.blk + BitVec.ofNat 64 (8 * (j * a.n)) ∧
    g 38 = a.blk + BitVec.ofNat 64 (8 * ((a.half + j) * a.n))

/-- **A row's head on the mul path** (`c109`): the twiddle nonzero, row pair `j < half` next, the
pairs before it done. -/
def P109 (S : Nat) (a : LoneArgs) (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) :
    Prop :=
  P11 S a m0 g d ∧ MulG a g ∧ a.tw ≠ 0 ∧
    ∃ j < a.half, MulRow a g j ∧ Rows a m0.dmem d.dmem j 0

/-- The add path's numbers, as `c239`'s ghosts hold them: `n` (`31`), `half` (`32`), the bottom
half's bytes (`39`), `n` rounded down to 16 (`40`) and to 4 (`41`), `n · half` (`42`, `43`), a
row's bytes (`46`). -/
def AddG (a : LoneArgs) (g : Nat → BitVec 64) : Prop :=
  g 31 = BitVec.ofNat 64 a.n ∧ g 32 = BitVec.ofNat 64 a.half ∧
    g 39 = BitVec.ofNat 64 (8 * (a.n * a.half)) ∧ g 40 = BitVec.ofNat 64 (16 * (a.n / 16)) ∧
    g 41 = BitVec.ofNat 64 (4 * (a.n / 4)) ∧ g 42 = BitVec.ofNat 64 (a.n * a.half) ∧
    g 43 = BitVec.ofNat 64 (a.n * a.half) ∧ g 46 = BitVec.ofNat 64 (8 * a.n)

/-- Row pair `j` of the add path: its index (`30`), its top row (`38`) and 96 bytes on (`37`). -/
def AddRow (a : LoneArgs) (g : Nat → BitVec 64) (j : Nat) : Prop :=
  g 30 = BitVec.ofNat 64 j ∧ g 38 = a.blk + BitVec.ofNat 64 (8 * (j * a.n)) ∧
    g 37 = g 38 + 96#64

/-- **A row's head on the add path** (`c239`): the twiddle zero, `n` nonzero, row pair `j < half`
next, the pairs before it done. -/
def P239 (S : Nat) (a : LoneArgs) (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) :
    Prop :=
  P11 S a m0 g d ∧ AddG a g ∧ a.tw = 0 ∧ 0 < a.n ∧
    ∃ j < a.half, AddRow a g j ∧ Rows a m0.dmem d.dmem j 0

end

end

end ProverAsm.Commit.X64.RunLayers.Lone
