module

public import ProverAsm.Layout.FillJob.Inv
public import ProverAsm.Layout.FillJob.Model

/-!
# The fills' windows, byte by byte

A trampoline streams task `t`'s block into rows `[32 t, 32 t + L)` of each window of the height, column by column,
the window's index `i` the column's. `want kind a i o` is byte `o` of window `i` as the model has it: byte `o % 8`
of word `o / 8 % 32` of column `i` of block `o / 256` (`blockOut`). `WinMem W dS d`: every byte `o` of every window
of the height is `want` where `W i o`, `dS`'s elsewhere.

- `fill_size`, `fillAddrs_eq`, `mem_fillCols`: the windows of the height, in the windows' order, are the effect's
  columns, each with its window's column of the model;
- `winMem_step`: a write of window `c`'s bytes `[lo, hi)` with the model's bytes adds them to `W`;
- `winMem_eff`: when `W` is the claim's rows, the windows are the claim's effect's (`fillEff`).
-/

namespace ProverAsm.Contract.Layout.FillTramp

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Build.X64 ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Layout
open ProverAsm.Model.Witness.Tables (TableKind runRows Buf FillCtx fillBlock)
open LeanVM.Parameters (K)
open Classical

@[expose] public section

/-- Byte `o` of window `i` of the model: byte `o % 8` of word `o / 8 % 32` of column `i` of block `o / 256`. -/
def want (kind : TableKind) (a : FillArgs) (i o : Nat) : UInt8 :=
  (K.toBytes (((blockOut kind a (o / 256))[i]?.getD (Vector.replicate _ 0))[o / 8 % 32]?.getD 0)).getD (o % 8) 0

/-- Window `i`. -/
def winAt (a : FillArgs) (i : Nat) : BitVec 64 × Nat := a.windows.getD i (0, 0)

/-- **The windows of the height, byte by byte**: byte `o` of window `i` is the model's where `W i o`, `dS`'s
elsewhere. -/
def WinMem (kind : TableKind) (a : FillArgs) (W : Nat → Nat → Prop) (dS d : DataMem) : Prop :=
  ∀ i < a.windows.length, (winAt a i).2 ≠ 0 → ∀ o < 8 * a.height,
    d.get? ((winAt a i).1 + BitVec.ofNat 64 o) =
      if W i o then some (want kind a i o) else dS.get? ((winAt a i).1 + BitVec.ofNat 64 o)

end

public section

/-! ## The effect's columns are the windows of the height -/

theorem size_fillBlock {N : Nat} (padding : Buf N) (n nRows : Nat) (f : Nat → Nat → Buf N → Buf N)
    (out : Array (Array K)) (b : Nat) : (fillBlock padding n nRows f out b).size = out.size := by
  simp [fillBlock]

theorem size_runs {N : Nat} (padding : Buf N) (n nRows : Nat) (f : Nat → Nat → Buf N → Buf N) :
    ∀ (l : List Nat) (out : Array (Array K)), (l.foldl (fillBlock padding n nRows f) out).size = out.size
  | [], _ => rfl
  | b :: l, out => by rw [List.foldl_cons, size_runs padding n nRows f l, size_fillBlock]

/-- **A fill keeps the windows' count.** -/
theorem fill_size (kind : TableKind) (ctx : FillCtx) (out : Array (Array K)) :
    (kind.fill ctx out).size = out.size := by
  cases kind <;> simp only [TableKind.fill, FillCtx.runs] <;> exact size_runs _ _ _ _ _ _

variable {kind : TableKind} {a : FillArgs}

theorem length_fill : (kind.fill (a.ctx kind) a.out).toList.length = a.windows.length := by
  simp [fill_size, FillArgs.out]

/-- **A column of the effect is a window of the height**, with its column of the model. -/
theorem mem_fillCols {x : BitVec 64 × Array K} (h : x ∈ fillCols kind a) :
    ∃ i, ∃ (hi : i < a.windows.length), a.windows[i].2 ≠ 0 ∧ x.1 = a.windows[i].1 ∧
      x.2 = (kind.fill (a.ctx kind) a.out).getD i #[] := by
  simp only [fillCols, List.mem_map, List.mem_filter] at h
  obtain ⟨y, ⟨hy, hne⟩, rfl⟩ := h
  obtain ⟨i, hi, hyi⟩ := List.getElem_of_mem hy
  have hl := length_fill (kind := kind) (a := a)
  simp only [List.length_zip, hl, Nat.min_self] at hi
  rw [List.getElem_zip] at hyi
  subst hyi
  refine ⟨i, hi, by simpa using hne, rfl, ?_⟩
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem
    (show i < (kind.fill (a.ctx kind) a.out).size by rw [fill_size]; simpa [FillArgs.out] using hi),
    Option.getD_some, Array.getElem_toList]

/-- **A window of the height is a column of the effect.** -/
theorem fillAddrs_mem {i : Nat} (hi : i < a.windows.length) (hne : a.windows[i].2 ≠ 0) :
    a.windows[i].1 ∈ fillAddrs kind a := by
  have hl := length_fill (kind := kind) (a := a)
  simp only [fillAddrs, fillCols, List.map_map, List.mem_map, List.mem_filter]
  refine ⟨(a.windows.zip (kind.fill (a.ctx kind) a.out).toList)[i]'(by simp [hl, hi]), ⟨List.getElem_mem _, ?_⟩, ?_⟩
  · simpa [List.getElem_zip] using hne
  · simp [List.getElem_zip]

/-! ## Bytes of the windows -/

theorem winAt_eq {i : Nat} (hi : i < a.windows.length) : winAt a i = a.windows[i] := by
  simp [winAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

/-- `o + i`th byte from `b`, `b`'s `o`'s. -/
theorem sub_add_toNat {b : BitVec 64} {o n : Nat} (hnw : NoWrap b n) (ho : o < n) :
    (b + BitVec.ofNat 64 o - b).toNat = o := by
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
  unfold NoWrap at hnw
  omega

/-- **A byte is in one window of the height at most**, at one offset. -/
theorem win_unique (hl : FillLayout kind a) {i i' o o' : Nat} (hi : i < a.windows.length)
    (hi' : i' < a.windows.length) (hne : a.windows[i].2 ≠ 0) (hne' : a.windows[i'].2 ≠ 0)
    (ho : o < 8 * a.height) (ho' : o' < 8 * a.height)
    (h : a.windows[i].1 + BitVec.ofNat 64 o = a.windows[i'].1 + BitVec.ofNat 64 o') :
    a.windows[i].1 = a.windows[i'].1 ∧ o = o' := by
  have m := fillAddrs_mem (kind := kind) hi hne
  have m' := fillAddrs_mem (kind := kind) hi' hne'
  obtain ⟨k, hk, ek⟩ := List.getElem_of_mem m
  obtain ⟨k', hk', ek'⟩ := List.getElem_of_mem m'
  have hnw := hl.noWrap _ m
  have hnw' := hl.noWrap _ m'
  have c1 : colOff (fillAddrs kind a) k (a.windows[i].1 + BitVec.ofNat 64 o) = o := by
    unfold colOff; rw [getD_eq hk, ek]; exact sub_add_toNat hnw ho
  have c2 : colOff (fillAddrs kind a) k' (a.windows[i].1 + BitVec.ofNat 64 o) = o' := by
    unfold colOff; rw [getD_eq hk', ek', h]; exact sub_add_toNat hnw' ho'
  have hkk := col_unique hl.noWrap hl.apart hk hk' (by rw [c1]; exact ho) (by rw [c2]; exact ho')
  subst hkk
  rw [← ek, ← ek']
  exact ⟨rfl, c1.symm.trans c2⟩

/-- A byte of the windows of the height is one of a window's. -/
theorem inRegions_fillColRegions {p : BitVec 64} (h : InRegions (fillColRegions kind a) p) :
    ∃ i, ∃ (hi : i < a.windows.length), a.windows[i].2 ≠ 0 ∧ ∃ o < 8 * a.height,
      p = a.windows[i].1 + BitVec.ofNat 64 o := by
  obtain ⟨r, hr, hin⟩ := h
  simp only [fillColRegions, List.mem_map] at hr
  obtain ⟨x, hx, rfl⟩ := hr
  obtain ⟨i, hi, hne, e1, -⟩ := mem_fillCols hx
  refine ⟨i, hi, hne, (p - x.1).toNat, hin, ?_⟩
  rw [← e1, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]

/-- A window's byte is one of the windows of the height. -/
theorem fillColRegions_of {i : Nat} (hi : i < a.windows.length) (hne : a.windows[i].2 ≠ 0) {o : Nat}
    (ho : o < 8 * a.height) (hl : FillLayout kind a) :
    InRegions (fillColRegions kind a) (a.windows[i].1 + BitVec.ofNat 64 o) := by
  have m := fillAddrs_mem (kind := kind) hi hne
  refine ⟨(a.windows[i].1, 8 * a.height), ?_, ?_⟩
  · rw [show fillColRegions kind a = fillWindows kind a from rfl, fillWindows_eq]
    exact List.mem_map.mpr ⟨_, m, rfl⟩
  · show (_ - _ : BitVec 64).toNat < _
    rw [sub_add_toNat (hl.noWrap _ m) ho]
    exact ho

/-- **Two windows of the height at one address are one**, the height positive. -/
theorem win_inj (hl : FillLayout kind a) {i c : Nat} (hi : i < a.windows.length) (hc : c < a.windows.length)
    (hne : a.windows[i].2 ≠ 0) (hcne : a.windows[c].2 ≠ 0) (hh : 0 < a.height)
    (he : a.windows[i].1 = a.windows[c].1) : i = c := by
  have hap := hl.apart
  have hlen := length_fill (kind := kind) (a := a)
  simp only [fillAddrs, fillCols, List.map_map, List.pairwise_map, List.pairwise_filter] at hap
  have key : ∀ u v (_ : u < v) (hv : v < a.windows.length), a.windows[u].2 ≠ 0 → a.windows[v].2 ≠ 0 →
      a.windows[u].1 = a.windows[v].1 → False := by
    intro u v huv hv hu' hv' e
    have := List.pairwise_iff_getElem.1 hap u v (by simp [hlen]; omega) (by simp [hlen]; omega) huv
      (by simpa [List.getElem_zip] using hu') (by simpa [List.getElem_zip] using hv')
    simp only [Function.comp, List.getElem_zip] at this
    rw [e] at this
    unfold Apart at this
    omega
  rcases Nat.lt_trichotomy i c with h | h | h
  · exact (key i c h hc hne hcne he).elim
  · exact h
  · exact (key c i h hi hcne hne he.symm).elim

/-! ## Writing the windows -/

/-- **A write of window `c`'s bytes `[lo, hi)`** with the model's, memory elsewhere in the windows of the height
kept, adds them to `W`. -/
theorem winMem_step (hl : FillLayout kind a) {W W' : Nat → Nat → Prop} {dS d d' : DataMem}
    (h : WinMem kind a W dS d) {c lo up : Nat} (hc : c < a.windows.length) (hcne : a.windows[c].2 ≠ 0)
    (hW : ∀ i o, W' i o ↔ W i o ∨ (i = c ∧ lo ≤ o ∧ o < up))
    (hnew : ∀ o, lo ≤ o → o < up → d'.get? (a.windows[c].1 + BitVec.ofNat 64 o) = some (want kind a c o))
    (hold : ∀ i (hi : i < a.windows.length), a.windows[i].2 ≠ 0 → ∀ o < 8 * a.height,
      ¬ (a.windows[i].1 = a.windows[c].1 ∧ lo ≤ o ∧ o < up) →
      d'.get? (a.windows[i].1 + BitVec.ofNat 64 o) = d.get? (a.windows[i].1 + BitVec.ofNat 64 o)) :
    WinMem kind a W' dS d' := by
  intro i hi hne o ho
  rw [winAt_eq hi] at hne ⊢
  by_cases hin : a.windows[i].1 = a.windows[c].1 ∧ lo ≤ o ∧ o < up
  · have hic : i = c := win_inj hl hi hc hne hcne (by omega) hin.1
    subst hic
    rw [hnew o hin.2.1 hin.2.2]
    simp only [(hW i o).2 (.inr ⟨rfl, hin.2⟩), ↓reduceIte]
  · rw [hold i hi hne o ho hin]
    have h0 := h i hi (by rw [winAt_eq hi]; exact hne) o ho
    rw [winAt_eq hi] at h0
    rw [h0]
    have hiff : W' i o ↔ W i o := by
      rw [hW]
      exact ⟨fun h ↦ h.resolve_right fun ⟨e, h1, h2⟩ ↦ hin ⟨by subst e; rfl, h1, h2⟩, .inl⟩
    by_cases hw : W i o
    · simp only [hw, hiff.2 hw, ↓reduceIte]
    · have hw' : ¬ W' i o := fun h ↦ hw (hiff.1 h)
      simp only [hw, hw', ↓reduceIte]

/-! ## The claim's effect -/

/-- A chunked fill's byte, as a number. -/
theorem wordsByte_eq (cols : List (BitVec 64)) (val : Nat → Nat → BitVec 64) (k : Nat) (p : BitVec 64) :
    wordsByte cols val k p = UInt8.ofNat ((val k (colOff cols k p / 8)).toNat / 256 ^ (colOff cols k p % 8)) := by
  unfold wordsByte
  rfl

/-- An `F64`'s byte `t`. -/
theorem toBytes_getD (x : K) {t : Nat} (ht : t < 8) :
    (K.toBytes x).getD t 0 = UInt8.ofNat (x.lane.toNat / 256 ^ t) := by
  have hl : (K.toBytes x).length = 8 := length_wordBytes8 _
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
  simp only [K.toBytes, LeanVM.Protocol.KeccakHash.wordBytes, List.getElem_map, List.getElem_range]
  apply UInt8.toNat_inj.mp
  rw [UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, Nat.toUInt64_eq, UInt64.toNat_ofNat',
    UInt8.toNat_ofNat', Nat.shiftRight_eq_div_pow, show 8 * t % 2 ^ 64 % 64 = 8 * t by omega, Nat.pow_mul]

/-- The model's window `i` of the height, its column of the fill. -/
theorem out_getD_size {i : Nat} (hi : i < a.windows.length) (hne : a.windows[i].2 ≠ 0) :
    (a.out.getD i #[]).size = a.height := by
  simp [FillArgs.out, Array.getD_eq_getD_getElem?, hi, hne]

/-- **The windows are the claim's effect's**: when the windows' bytes written are the claim's rows, every byte of
the windows of the height is the claim's effect's from `dS`. -/
theorem winMem_eff (hl : FillLayout kind a) {W : Nat → Nat → Prop} {dS d : DataMem} (h : WinMem kind a W dS d)
    {c : Claim} (hW : ∀ i o, W i o ↔ c.start ≤ o / 256 ∧ o / 256 < c.stop) {p : BitVec 64}
    (hp : InRegions (fillColRegions kind a) p) : d.get? p = (fillEff kind a c dS).get? p := by
  obtain ⟨i, hi, hne, o, ho, rfl⟩ := inRegions_fillColRegions hp
  have m := fillAddrs_mem (kind := kind) hi hne
  obtain ⟨k, hk, ek⟩ := List.getElem_of_mem m
  have hcol : colOff (fillAddrs kind a) k (a.windows[i].1 + BitVec.ofNat 64 o) = o := by
    unfold colOff; rw [getD_eq hk, ek]; exact sub_add_toNat (hl.noWrap _ m) ho
  have h0 := h i hi (by rw [winAt_eq hi]; exact hne) o ho
  rw [winAt_eq hi] at h0
  rw [h0, fillEff_eq]
  have hr : runRows = 32 := rfl
  by_cases hw : W i o
  · have hw' := (hW i o).1 hw
    simp only [hw, ↓reduceIte]
    rw [get?_wordsEff_of hl.noWrap hl.apart c dS (k := k) ⟨hk, by rw [hcol, hr]; omega, by
      rw [hcol, hr]; omega⟩, wordsByte_eq, hcol]
    congr 1
    -- the column of the effect at `k` is window `i`'s
    have hkc : k < (fillCols kind a).length := by simpa [fillAddrs] using hk
    obtain ⟨i', hi', hne', e1, e2⟩ := mem_fillCols (List.getElem_mem hkc)
    have hii : i' = i := win_inj hl hi' hi hne' hne (by omega) (by
      rw [← e1, ← ek]; simp [fillAddrs])
    subst hii
    have hj : o / 8 < a.height := by omega
    have hf := fill_getD kind a (out_getD_size hi' hne) hj
    simp only [fillVal, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkc, Option.getD_some, e2, hf]
    unfold want
    rw [toBytes_getD _ (Nat.mod_lt _ (by decide)), show o / 8 / runRows = o / 256 by rw [hr]; omega,
      show o / 8 % runRows = o / 8 % 32 from rfl]
    rfl
  · simp only [hw, ↓reduceIte]
    rw [get?_wordsEff_not hl.noWrap c dS]
    intro k' hk'
    have hin := hk'.inRange (n := a.height) (Nat.min_le_right _ _)
    have hkk : k' = k := col_unique hl.noWrap hl.apart hk'.1 hk (by
      have := hin; unfold InRange at this; unfold colOff; exact this) (by rw [hcol]; exact ho)
    subst hkk
    obtain ⟨-, h1, h2⟩ := hk'
    rw [hcol, hr] at h1 h2
    exact hw ((hW i o).2 ⟨by omega, by
      have := Nat.lt_of_lt_of_le h2 (Nat.mul_le_mul_left 8 (Nat.min_le_left _ _)); omega⟩)

end

end ProverAsm.Contract.Layout.FillTramp
