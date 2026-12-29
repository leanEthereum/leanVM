module

public import ProverX64V3Clmul.Trace.Append.Tasks
public import ProverX64V3Clmul.Trace.Append.Seg
public import ProverX64V3Clmul.Runtime.Publish

/-!
# `RowSet::append`'s six tables, and the rows it reads (x86-64)

`RowSet::append` appends its tables in turn (`Tbl`: `XOR`, `MUL`, `SET`, `DEREF`, `JUMP`, `KECCAK`). This module
has what a caller names of a table: its place in the `RowSet` (`Tbl.H`), its rows' layout (`Tbl.kind`), a chunk's
bytes
(`Tbl.cb`) and its dispatch's vtable (`Tbl.vt`).

`SrcRow` says how the dispatch reads row `j` of chunk `c` of part `p`, and which bytes it writes for it: the row's,
with
the count of its pc of the part's offsets added to `bytecode_read`. `rowVal` is that value read in a memory, and
`Parts.byRow` gives it as a function of the row's index in the table, as the dispatch takes it. The rows of two
sources
have two indices (`Parts.row_inj`), so the function exists.
-/

namespace ProverX64V3Clmul.Trace.Append

open NativeRustcX64 ProverAsm.Runtime

@[expose] public section

/-- `RowSet::append`'s tables, in the order it dispatches them. -/
inductive Tbl where
  | xor | mul | set | deref | jump | kec
  deriving DecidableEq, Repr

namespace Tbl

/-- The table's place in the order. -/
def idx : Tbl → Nat
  | xor => 0 | mul => 1 | set => 2 | deref => 3 | jump => 4 | kec => 5

def all : List Tbl := [.xor, .mul, .set, .deref, .jump, .kec]

/-- The table's `Rows` in the `RowSet`, 32 bytes a table: its chunks' `Vec` at `H`, its length at `H + 24`. -/
def H (t : Tbl) : Nat := 32 * t.idx

/-- The table's row layout. -/
def kind : Tbl → RowKind
  | set => .srow | kec => .krow | _ => .drow

/-- A chunk's bytes: `2 ^ 14` rows. -/
def cb (t : Tbl) : Nat := 16384 * t.kind.size

/-- The dispatch closure's vtable (`appendVts`). -/
def vtLabel : Tbl → Label
  | xor => ".Lanon.fa7bb112913a791c48da4d7d7df50f96.27"
  | mul => ".Lanon.fa7bb112913a791c48da4d7d7df50f96.28"
  | set => ".Lanon.fa7bb112913a791c48da4d7d7df50f96.26"
  | deref => ".Lanon.fa7bb112913a791c48da4d7d7df50f96.23"
  | jump => ".Lanon.fa7bb112913a791c48da4d7d7df50f96.24"
  | kec => ".Lanon.fa7bb112913a791c48da4d7d7df50f96.25"

/-- Its address. -/
def vt [Kraken.Labels] (t : Tbl) : BitVec 64 := (Kraken.label! t.vtLabel).toBitVec

end Tbl

/-! ## The rows -/

/-- The source bytes the job reads of chunk `c` of part `p`: its `Vec`'s pointer and length, its
rows, its part's offsets. -/
def SrcBytes (k : RowKind) (Q : Parts) (src : Nat → Nat → BitVec 64) (q : BitVec 64) : Prop :=
  ∃ p < Q.P, ∃ c < Q.nc p, InRange (Q.vec p c + 8#64) 16 q ∨ InRange (src p c) (k.size * Q.cl p c) q ∨
    InRange (Q.op p) (4 * Q.ol p) q

/-- Row `j` of chunk `c` of part `p`, as the trampoline reads it in memory `d`: its pc, its
`bytecode_read` and its offset, the pc below the part's offsets' count, and the bytes `bytes`
of the table's row `start + rowsBefore p c + j` (`AppendEnvAt.rows`). -/
def SrcRow (k : RowKind) (Q : Parts) (start : Nat) (src : Nat → Nat → BitVec 64) (bytes : Nat → Nat → UInt8)
    (d : DataMem) (p c j : Nat) : Prop :=
  ∃ pc br off : Nat,
    WordAt d (src p c + BitVec.ofNat 64 (k.size * j) + BitVec.ofNat 64 k.pcOff) 4 pc ∧
    WordAt d (src p c + BitVec.ofNat 64 (k.size * j) + BitVec.ofNat 64 k.brOff) 4 br ∧
    pc < Q.ol p ∧ WordAt d (Q.op p + BitVec.ofNat 64 (4 * pc)) 4 off ∧
    ∀ b < k.size, bytes (start + Q.rowsBefore p c + j) b =
      if k.brOff ≤ b ∧ b < k.brOff + 4 then
        u32Byte ((br + off) % 2 ^ 32) (b - k.brOff)
      else (d.get? (src p c + BitVec.ofNat 64 (k.size * j) + BitVec.ofNat 64 b)).getD 0

/-- **A source row's bytes as `RowSet::append` writes them**, read in memory `M`: row `j` of chunk `c` of
part `p`, its `bytecode_read` increased by its pc's offset. -/
def rowVal (k : RowKind) (Q : Parts) (src : Nat → Nat → BitVec 64) (M : DataMem) (p c j b : Nat) : UInt8 :=
  let a := src p c + BitVec.ofNat 64 (k.size * j)
  if k.brOff ≤ b ∧ b < k.brOff + 4 then
    u32Byte ((wordOf M (a + BitVec.ofNat 64 k.brOff) 4 +
      wordOf M (Q.op p + BitVec.ofNat 64 (4 * wordOf M (a + BitVec.ofNat 64 k.pcOff) 4)) 4) % 2 ^ 32) (b - k.brOff)
  else (M.get? (a + BitVec.ofNat 64 b)).getD 0

open Classical in
/-- **A value per source row, by the row's index in the table**: `V p c j` at row `j` of chunk `c` of part
`p`. -/
noncomputable def Parts.byRow (Q : Parts) (start : Nat) (V : Nat → Nat → Nat → Nat → UInt8) (t b : Nat) : UInt8 :=
  if h : ∃ x : Nat × Nat × Nat, x.1 < Q.P ∧ x.2.1 < Q.nc x.1 ∧ x.2.2 < Q.cl x.1 x.2.1 ∧
      t = start + Q.rowsBefore x.1 x.2.1 + x.2.2 then
    V h.choose.1 h.choose.2.1 h.choose.2.2 b
  else 0

end

public section

theorem Tbl.idx_le : ∀ tb : Tbl, tb.idx ≤ 5
  | .xor | .mul | .set | .deref | .jump | .kec => by decide

theorem Tbl.H_le (tb : Tbl) : tb.H ≤ 160 := by
  have := tb.idx_le
  unfold Tbl.H
  omega

/-- The chunks' bytes and the places are the ones that the walks of `RowSet::append`'s resizes take (`Tab`). -/
theorem Tbl.tabs : (Tbl.mul.H, Tbl.mul.cb) = (mulTab.H, mulTab.cb) ∧ (Tbl.set.H, Tbl.set.cb) = (setTab.H, setTab.cb) ∧
    (Tbl.deref.H, Tbl.deref.cb) = (derefTab.H, derefTab.cb) ∧ (Tbl.jump.H, Tbl.jump.cb) = (jumpTab.H, jumpTab.cb) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- A `RowSet` word is one of the `RowSet`'s 192 bytes. -/
theorem Tbl.hdr_rows {rows : BitVec 64} (hnw : NoWrap rows 192) (tb : Tbl) {q : BitVec 64}
    (hq : InRange (rows + BitVec.ofNat 64 tb.H) 32 q) : InRange rows 192 q := by
  unfold NoWrap at hnw
  have hH := tb.H_le
  have e : (rows + BitVec.ofNat 64 tb.H).toNat = rows.toNat + tb.H := NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega)
  rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [e]; omega), e] at hq
  rw [ProverX64V3Clmul.Runtime.inRange_iff hnw]
  omega

/-! ## The rows' indices -/

private theorem Parts.rowsBefore_succ' (Q : Parts) (p c : Nat) :
    Q.rowsBefore p (c + 1) = Q.rowsBefore p c + Q.cl p c := by
  unfold Parts.rowsBefore
  rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
  omega

private theorem Parts.rowsBefore_last' (Q : Parts) (p : Nat) :
    Q.rowsBefore p (Q.nc p) = Q.rowsBefore (p + 1) 0 := by
  unfold Parts.rowsBefore Parts.partRows
  rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
  simp

private theorem Parts.rowsBefore_le (Q : Parts) (p : Nat) {c c' : Nat} (h : c ≤ c') :
    Q.rowsBefore p c ≤ Q.rowsBefore p c' := by
  induction c' with
  | zero => obtain rfl : c = 0 := by omega
            exact Nat.le_refl _
  | succ n ih =>
    rcases Nat.lt_or_ge n c with hn | hn
    · obtain rfl : c = n + 1 := by omega
      exact Nat.le_refl _
    · exact Nat.le_trans (ih hn) (by rw [Parts.rowsBefore_succ']; omega)

private theorem Parts.rowsBefore_le0 (Q : Parts) {p p' : Nat} (h : p ≤ p') :
    Q.rowsBefore p 0 ≤ Q.rowsBefore p' 0 := by
  induction p' with
  | zero => obtain rfl : p = 0 := by omega
            exact Nat.le_refl _
  | succ n ih =>
    rcases Nat.lt_or_ge n p with hn | hn
    · obtain rfl : p = n + 1 := by omega
      exact Nat.le_refl _
    · refine Nat.le_trans (ih hn) ?_
      rw [← Parts.rowsBefore_last']
      exact Parts.rowsBefore_le _ _ (Nat.zero_le _)

/-- The rows of the chunk before are before. -/
private theorem Parts.row_lt (Q : Parts) {p p' c c' j : Nat} (hc : c < Q.nc p) (hj : j < Q.cl p c)
    (h : p < p' ∨ p = p' ∧ c < c') : Q.rowsBefore p c + j < Q.rowsBefore p' c' := by
  have h1 : Q.rowsBefore p c + j < Q.rowsBefore p (c + 1) := by
    rw [Parts.rowsBefore_succ']
    omega
  rcases h with h | ⟨rfl, h⟩
  · calc Q.rowsBefore p c + j < Q.rowsBefore p (c + 1) := h1
      _ ≤ Q.rowsBefore p (Q.nc p) := Parts.rowsBefore_le _ _ hc
      _ = Q.rowsBefore (p + 1) 0 := Parts.rowsBefore_last' _ _
      _ ≤ Q.rowsBefore p' 0 := Parts.rowsBefore_le0 _ h
      _ ≤ Q.rowsBefore p' c' := Parts.rowsBefore_le _ _ (Nat.zero_le _)
  · exact Nat.lt_of_lt_of_le h1 (Parts.rowsBefore_le _ _ h)

/-- **Two source rows have two indices.** -/
theorem Parts.row_inj (Q : Parts) {p p' c c' j j' : Nat} (hc : c < Q.nc p) (hj : j < Q.cl p c)
    (hc' : c' < Q.nc p') (hj' : j' < Q.cl p' c') (h : Q.rowsBefore p c + j = Q.rowsBefore p' c' + j') :
    p = p' ∧ c = c' ∧ j = j' := by
  by_cases e : p = p' ∧ c = c'
  · obtain ⟨rfl, rfl⟩ := e
    exact ⟨rfl, rfl, by omega⟩
  · by_cases h1 : p < p' ∨ p = p' ∧ c < c'
    · have := Q.row_lt (c' := c') hc hj h1
      omega
    · have := Q.row_lt (c' := c) hc' hj' (p' := p) (by omega)
      omega

theorem Parts.byRow_eq (Q : Parts) (start : Nat) (V : Nat → Nat → Nat → Nat → UInt8) {p c j : Nat}
    (hp : p < Q.P) (hc : c < Q.nc p) (hj : j < Q.cl p c) (b : Nat) :
    Q.byRow start V (start + Q.rowsBefore p c + j) b = V p c j b := by
  have h : ∃ x : Nat × Nat × Nat, x.1 < Q.P ∧ x.2.1 < Q.nc x.1 ∧ x.2.2 < Q.cl x.1 x.2.1 ∧
      start + Q.rowsBefore p c + j = start + Q.rowsBefore x.1 x.2.1 + x.2.2 := ⟨(p, c, j), hp, hc, hj, rfl⟩
  unfold Parts.byRow
  rw [dite_eq_left h]
  obtain ⟨-, h2, h3, h4⟩ := h.choose_spec
  obtain ⟨e1, e2, e3⟩ := Q.row_inj hc hj h2 h3 (by omega)
  rw [← e1, ← e2, ← e3]

/-- **`SrcRow` in `m`** for the bytes read in `M`, where the two agree on the row and its offset. -/
theorem srcRow_of {k : RowKind} {Q : Parts} {start : Nat} {src : Nat → Nat → BitVec 64}
    {bytes : Nat → Nat → UInt8} {M m : DataMem} {p c j pc off br : Nat}
    (hpc : WordAt m (src p c + BitVec.ofNat 64 (k.size * j) + BitVec.ofNat 64 k.pcOff) 4 pc)
    (hbr : WordAt m (src p c + BitVec.ofNat 64 (k.size * j) + BitVec.ofNat 64 k.brOff) 4 br)
    (hlt : pc < Q.ol p) (hoff : WordAt m (Q.op p + BitVec.ofNat 64 (4 * pc)) 4 off)
    (hrow : ∀ b < k.size, M.get? (src p c + BitVec.ofNat 64 (k.size * j) + BitVec.ofNat 64 b) =
      m.get? (src p c + BitVec.ofNat 64 (k.size * j) + BitVec.ofNat 64 b))
    (hrowO : ∀ b < 4, M.get? (Q.op p + BitVec.ofNat 64 (4 * pc) + BitVec.ofNat 64 b) =
      m.get? (Q.op p + BitVec.ofNat 64 (4 * pc) + BitVec.ofNat 64 b))
    (hb : ∀ b < k.size, bytes (start + Q.rowsBefore p c + j) b = rowVal k Q src M p c j b) :
    SrcRow k Q start src bytes m p c j := by
  have hs : k.pcOff + 4 ≤ k.size ∧ k.brOff + 4 ≤ k.size := by cases k <;> decide
  have hw : ∀ o, o + 4 ≤ k.size → wordOf M (src p c + BitVec.ofNat 64 (k.size * j) + BitVec.ofNat 64 o) 4 =
      wordOf m (src p c + BitVec.ofNat 64 (k.size * j) + BitVec.ofNat 64 o) 4 := fun o ho ↦ by
    unfold wordOf
    congr 1
    refine List.map_congr_left fun i hi ↦ ?_
    have := List.mem_range.mp hi
    rw [BitVec.add_assoc _ (BitVec.ofNat 64 o), ← BitVec.ofNat_add, hrow _ (by omega)]
  have hO : wordOf M (Q.op p + BitVec.ofNat 64 (4 * pc)) 4 = off := by
    rw [← hoff.2]
    unfold wordOf
    congr 1
    exact List.map_congr_left fun i hi ↦ by rw [hrowO _ (List.mem_range.mp hi)]
  refine ⟨pc, br, off, hpc, hbr, hlt, hoff, fun b hb' ↦ ?_⟩
  rw [hb b hb']
  unfold rowVal
  dsimp only
  rw [hw _ hs.1, hw _ hs.2, hpc.2, hbr.2, hO]
  split
  · rfl
  · rw [hrow b hb']

end

end ProverX64V3Clmul.Trace.Append
