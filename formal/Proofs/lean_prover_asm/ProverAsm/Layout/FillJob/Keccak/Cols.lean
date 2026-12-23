module

public import ProverAsm.Layout.FillJob.Keccak.Block

/-!
# `KECCAK`'s fill's trampoline: the windows' rows of a task

What the column loop proves of the windows, apart from the machine:

* `colDone_skip`, `colDone_fill`: task `t`'s rows of window `c` hold the effect's bytes once the
  window is empty, or once its bytes are block `t`'s column `c`'s words (`blockOut`);
* `done_succ`: all `137` windows' rows of task `t` and the tasks before it are the tasks up to
  `t + 1`;
* `done_frame`, `colDone_frame`: a change of memory off the job's bytes or on task `t`'s rows of
  the windows from `c` on keeps them;
* `win_inWords`: the copy's bytes of window `c` (`dstA`) are task `t`'s rows of its column.
-/

namespace ProverAsm.Contract.Layout.FillJobKeccak

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.Build.X64 ProverAsm.Statement.Commit.X64
open ProverAsm.Model.Witness.Tables (TableKind runRows)
open LeanVM.Parameters (K)

@[expose] public section

section
variable [Kraken.Labels]

/-- Task `t`'s rows of window `c`: where the column loop copies block `t`'s column `c`. -/
def dstA (x : Ctx) (t c : Nat) : BitVec 64 := (win x c).1 + BitVec.ofNat 64 (256 * t)

/-- Column `c` of the block's buffer. -/
def srcA (x : Ctx) (c : Nat) : BitVec 64 := bufA x + BitVec.ofNat 64 (256 * c)

/-- Block `t`'s column `c`. -/
def colOf (x : Ctx) (t c : Nat) : Vector K runRows :=
  (blockOut .keccak x.a t)[c]?.getD (Vector.replicate _ 0)

/-- Task `t`'s rows of window `c` of the height: its column's words `[32 t, 32 (t + 1))`. -/
def RowsAt (x : Ctx) (t c : Nat) (p : BitVec 64) : Prop :=
  ∃ hc : c < x.a.windows.length, x.a.windows[c].2 ≠ 0 ∧
    InWordsOf (fillAddrs .keccak x.a) (t * runRows) (min ((t + 1) * runRows) x.a.height)
      (colIdx .keccak x.a c) p

end

section
variable [Kraken.Labels] {x : Ctx}

theorem Ok.layout (hx : Ok x) : FillLayout .keccak x.a :=
  FillLayout.of_columnsOut hx.inv.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem Ok.winLen (hx : Ok x) : x.a.windows.length = 137 := by
  rw [hx.inv.2.2.2.1, keccakN_eq]

omit [Kraken.Labels] in
/-- Byte `t` of `wordBytes x` is byte `t` of its bits. -/
theorem wordBytes_getElem? (x : UInt64) {t : Nat} (ht : t < 8) :
    (LeanVM.Protocol.KeccakHash.wordBytes x)[t]? = some (Sym.byteOf x.toBitVec t) := by
  rw [LeanVM.Protocol.KeccakHash.wordBytes, List.getElem?_map, List.getElem?_range ht, Option.map_some]
  congr 1
  apply UInt8.toNat_inj.mp
  rw [Sym.byteOf, UInt8.toNat_ofNat', UInt64.toNat_toUInt8, UInt64.toNat_shiftRight,
    show (8 * t).toUInt64.toNat % 64 = 8 * t by rw [Nat.toUInt64_eq, UInt64.toNat_ofNat']; omega,
    Nat.shiftRight_eq_div_pow]
  rfl

omit [Kraken.Labels] in
/-- Byte `i` of words laid out as bytes. -/
theorem ksBytes_getElem? : ∀ (xs : List K) {i : Nat}, i < 8 * xs.length →
    (xs.flatMap K.toBytes)[i]? = some (Sym.byteOf (kWord (xs.getD (i / 8) 0)) (i % 8))
  | [], i, hi => by simp at hi
  | x :: xs, i, hi => by
    rw [List.flatMap_cons]
    by_cases h8 : i < 8
    · rw [List.getElem?_append_left (by rw [show x.toBytes.length = 8 from length_wordBytes8 _]; exact h8),
        show i / 8 = 0 by omega, List.getD_cons_zero, show i % 8 = i by omega]
      exact wordBytes_getElem? x.lane h8
    · rw [List.getElem?_append_right (by rw [show x.toBytes.length = 8 from length_wordBytes8 _]; omega),
        show x.toBytes.length = 8 from length_wordBytes8 _,
        ksBytes_getElem? xs (i := i - 8) (by simp at hi; omega),
        show i / 8 = (i - 8) / 8 + 1 by omega, List.getD_cons_succ, show (i - 8) % 8 = i % 8 by omega]

omit [Kraken.Labels] in
/-- Window `c`'s index among the windows of the height grows with `c`. -/
theorem colIdx_lt {c' c : Nat} (hcc : c' < c) (hc : c' < x.a.windows.length) (hne : x.a.windows[c'].2 ≠ 0) :
    colIdx .keccak x.a c' < colIdx .keccak x.a c := by
  unfold colIdx
  have hl : c' < (winCols .keccak x.a).length := by rw [length_winCols]; exact hc
  have e : (winCols .keccak x.a).take c = (winCols .keccak x.a).take c' ++
      ([(winCols .keccak x.a)[c']] ++ ((winCols .keccak x.a).drop (c' + 1)).take (c - (c' + 1))) := by
    rw [← List.append_assoc, ← List.take_succ_eq_append_getElem hl, ← List.take_add,
      show c' + 1 + (c - (c' + 1)) = c by omega]
  rw [e, List.countP_append, List.countP_append]
  have : decide (((winCols .keccak x.a)[c']).1.2 ≠ 0) = true := by
    rw [getElem_winCols]; simpa using hne
  simp only [List.countP_singleton, this, ite_true]
  omega

/-- A byte of two columns' words of the height is of one column. -/
theorem Ok.colEq (hx : Ok x) {lo hi lo' hi' k k' : Nat} {p : BitVec 64}
    (h : InWordsOf (fillAddrs .keccak x.a) lo hi k p) (h' : InWordsOf (fillAddrs .keccak x.a) lo' hi' k' p)
    (hhi : hi ≤ x.a.height) (hhi' : hi' ≤ x.a.height) : k = k' :=
  col_unique (n := x.a.height) (p := p) hx.layout.noWrap hx.layout.apart h.1 h'.1 (by have := h.2.2; omega) (by have := h'.2.2; omega)

omit [Kraken.Labels] in
/-- An empty window's rows hold nothing to write. -/
theorem colDone_skip {t c : Nat} {d : DataMem} (h : ColDone x t c d)
    (h0 : ∀ hc : c < x.a.windows.length, x.a.windows[c].2 = 0) : ColDone x t (c + 1) d := by
  intro c' hc' hl hne p hp
  rcases Nat.lt_succ_iff_lt_or_eq.mp hc' with hlt | rfl
  · exact h c' hlt hl hne p hp
  · exact absurd (h0 hl) hne

omit [Kraken.Labels] in
/-- **Window `c`'s rows of task `t` are written** when its bytes are block `t`'s column `c`'s. -/
theorem colDone_fill {t c : Nat} {d : DataMem} (h : ColDone x t c d) (hc : c < x.a.windows.length)
    (hne : x.a.windows[c].2 ≠ 0) (ht : runRows * t < x.a.height)
    (hb : ∀ i < 8 * rowsOf x t, d.get? (dstA x t c + BitVec.ofNat 64 i) =
      some (Sym.byteOf (kWord ((colOf x t c).toList.getD (i / 8) 0)) (i % 8))) :
    ColDone x t (c + 1) d := by
  intro c' hc' hl hne' p hp
  rcases Nat.lt_succ_iff_lt_or_eq.mp hc' with hlt | rfl
  · exact h c' hlt hl hne' p hp
  obtain ⟨hk, hlo, hhi⟩ := hp
  have hA := fillAddrs_getD (kind := .keccak) hl hne
  unfold colOff at hlo hhi
  rw [hA] at hlo hhi
  set o := (p - (x.a.windows[c']).1).toNat with ho
  have hp : p = dstA x t c' + BitVec.ofNat 64 (o - 256 * t) := by
    unfold dstA win
    rw [show x.a.windows.getD c' (0, 0) = x.a.windows[c'] by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl, Option.getD_some],
      BitVec.add_assoc, ← BitVec.ofNat_add, show 256 * t + (o - 256 * t) = o by unfold runRows at hlo; omega,
      ho, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm]
    exact (BitVec.sub_add_cancel p _).symm
  have hrows : o - 256 * t < 8 * rowsOf x t := by unfold rowsOf runRows at *; omega
  rw [hp, hb _ hrows]
  unfold wordsByte colOff
  rw [hA, ← hp, ← ho]
  have hj : o / 8 < x.a.height := by unfold runRows at *; omega
  rw [fillVal_colIdx hl hne hj]
  unfold colOf runRows at *
  have e1 : o / 8 / 32 = t := by omega
  have e2 : o / 8 % 32 = (o - 256 * t) / 8 := by omega
  rw [e1, e2, show (o - 256 * t) % 8 = o % 8 by omega, List.getD_eq_getElem?_getD, Vector.getElem?_toList,
    ProverAsm.Witness.X64.Tramp.Run.byteOf_eq]
  rfl

/-- **A task's end**: all windows' rows of task `t` and the tasks before it are the tasks up to `t + 1`. -/
theorem done_succ (hx : Ok x) {t : Nat} {d : DataMem} (hd : Done x t d) (hc : ColDone x t 137 d) :
    Done x (t + 1) d := by
  intro k p hp
  obtain ⟨hk, hlo, hhi⟩ := hp
  by_cases hlt : colOff (fillAddrs .keccak x.a) k p < 8 * min (t * runRows) x.a.height
  · exact hd k p ⟨hk, hlo, hlt⟩
  obtain ⟨c, hcl, hne, rfl⟩ := fillCols_mem (kind := .keccak) (a := x.a) (by simpa [fillAddrs] using hk)
  exact hc c (by rw [← hx.winLen]; exact hcl) hcl hne p ⟨hk, by omega, hhi⟩

/-- **The tasks before `t` stay** through a change of memory off the job's bytes or on task `t`'s rows. -/
theorem done_frame (hx : Ok x) {t : Nat} {d d' : DataMem} (hd : Done x t d) {W : BitVec 64 → Prop}
    (hs : SameOutside d d' W) (hW : ∀ p, W p → ¬ x.J p ∨ ∃ c, RowsAt x t c p) : Done x t d' := by
  intro k p hp
  rw [hs p fun h ↦ ?_]
  · exact hd k p hp
  have hJ : x.J p := hx.col_J (inWords_col hp (Nat.min_le_right _ _))
  rcases hW p h with h | ⟨c, -, -, hr⟩
  · exact h hJ
  · have := hx.colEq hp hr (Nat.min_le_right _ _) (Nat.min_le_right _ _)
    subst this
    have := hp.2.2
    have := hr.2.1
    unfold runRows at *
    omega

/-- **Task `t`'s rows of the windows before `c` stay** through a change of memory off the job's bytes or
on task `t`'s rows of the windows from `c` on. -/
theorem colDone_frame (hx : Ok x) {t c : Nat} {d d' : DataMem} (hd : ColDone x t c d) {W : BitVec 64 → Prop}
    (hs : SameOutside d d' W) (hW : ∀ p, W p → ¬ x.J p ∨ ∃ c₂, c ≤ c₂ ∧ RowsAt x t c₂ p) :
    ColDone x t (c) d' := by
  intro c' hc' hl hne p hp
  rw [hs p fun h ↦ ?_]
  · exact hd c' hc' hl hne p hp
  have hJ : x.J p := hx.col_J (inWords_col hp (Nat.min_le_right _ _))
  rcases hW p h with h | ⟨c₂, hc₂, hl₂, hne₂, hr⟩
  · exact h hJ
  · have := hx.colEq hp hr (Nat.min_le_right _ _) (Nat.min_le_right _ _)
    have := colIdx_lt (Nat.lt_of_lt_of_le hc' hc₂) hl hne
    omega

/-- **The copy's bytes of window `c`** are task `t`'s rows of its column. -/
theorem win_inWords (hx : Ok x) {t c : Nat} (hc : c < x.a.windows.length) (hne : x.a.windows[c].2 ≠ 0)
    {i : Nat} (hi : i < 8 * rowsOf x t) : RowsAt x t c (dstA x t c + BitVec.ofNat 64 i) := by
  have hA := fillAddrs_getD (kind := .keccak) hc hne
  have hh : x.a.windows[c].1 ∈ fillAddrs .keccak x.a := mem_fillAddrs hc hne
  have hnw := hx.layout.noWrap _ hh
  have hk := (fillCols_getD (kind := .keccak) hc hne).1
  refine ⟨hc, hne, by simpa [fillAddrs] using hk, ?_⟩
  unfold colOff
  rw [hA]
  unfold dstA win
  rw [show x.a.windows.getD c (0, 0) = x.a.windows[c] by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc, Option.getD_some],
    BitVec.add_assoc, BitVec.add_comm (x.a.windows[c]).1, BitVec.add_sub_cancel, ← BitVec.ofNat_add,
    BitVec.toNat_ofNat]
  unfold rowsOf runRows at *
  unfold NoWrap at hnw
  have := (x.a.windows[c]).1.isLt
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

omit [Kraken.Labels] in
/-- The copy's bytes of window `c` are of the claim's footprint. -/
theorem rowsAt_out {t c : Nat} {p : BitVec 64} (h : RowsAt x t c p) (ht1 : x.cl.start ≤ t)
    (ht2 : t < x.cl.stop) : fillW .keccak x.a x.cl p := by
  obtain ⟨-, -, hk, hlo, hhi⟩ := h
  refine ⟨_, hk, ?_, ?_⟩
  · have := Nat.mul_le_mul_right runRows ht1
    omega
  · have : min ((t + 1) * runRows) x.a.height ≤ min (x.cl.stop * runRows) x.a.height :=
      min_le_min_right _ (Nat.mul_le_mul_right _ ht2)
    omega

/-- The copy's bytes of window `c` are the job's. -/
theorem rowsAt_J (hx : Ok x) {t c : Nat} {p : BitVec 64} (h : RowsAt x t c p) : x.J p :=
  hx.col_J (inWords_col h.2.2 (Nat.min_le_right _ _))

end

end

end ProverAsm.Contract.Layout.FillJobKeccak
