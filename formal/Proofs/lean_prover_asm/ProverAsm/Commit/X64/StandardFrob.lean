module

public import ProverAsm.Contract.Commit.Standard
public import ProverAsm.FieldE.FrobeniusTable
public import ProverX64V3Clmul.Field.Inv.Contract
public import NativeRustcX64.Hasher.Bytes
import ProverAsm.Heavy
meta import ProverAsm.FieldE.FrobeniusTable
meta import Bridge.ProverAsm.Statement.Commit.X64

/-!
# `FROBENIUS`'s bytes are `F64::inv`'s words

The statement states `FROBENIUS` as bytes (`frobeniusBytes`: the words of `frobenius_table(6, 12, 24)` as
`gf2_64.rs` builds them, little-endian), `F64::inv`'s contract reads it as words (`FrobeniusAt`: the model's
`frobeniusTable (sqCount j)`, `j < 3`). `frobeniusAt_of_bytes`: memory holding the bytes holds the words.

The statement's tables are the literal words `ProverAsm.FieldE` checks the model's against (`table_6`, `table_12`,
`table_24`, each from its basis, `basis_6`, …, so the squarings run once per basis word), so `frobeniusBytes` is
the bytes of `frobeniusLit6 ++ frobeniusLit12 ++ frobeniusLit24` (`frobeniusBytes_eq`), and word `i` of a list
stored as its bytes is at byte `8 i` (`wordAt_of_flat`).
-/

namespace ProverAsm.Commit.X64.Standard

open NativeRustcX64 ProverAsm.FieldE ProverX64V3Clmul.Field.Inv ProverX64V3Clmul.Field.Frobenius
open LeanVM.Protocol.KeccakHash NativeRustcX64.Sym

@[expose] public section

/-- The statement's basis of `frobenius_table(6)` is `ProverAsm.FieldE`'s literal one. -/
theorem basis_6 : ProverAsm.Statement.Commit.X64.frobeniusBasis 6 = frobeniusBasisLit6.map BitVec.toNat := by
  heavy_decide

/-- The statement's basis of `frobenius_table(12)` is `ProverAsm.FieldE`'s literal one. -/
theorem basis_12 : ProverAsm.Statement.Commit.X64.frobeniusBasis 12 = frobeniusBasisLit12.map BitVec.toNat := by
  heavy_decide

/-- The statement's basis of `frobenius_table(24)` is `ProverAsm.FieldE`'s literal one. -/
theorem basis_24 : ProverAsm.Statement.Commit.X64.frobeniusBasis 24 = frobeniusBasisLit24.map BitVec.toNat := by
  heavy_decide

/-- The statement's `frobenius_table(6)` is `FROBENIUS[0]`'s literal words. -/
theorem table_6 : ProverAsm.Statement.Commit.X64.frobeniusTable 6 = frobeniusLit6.map BitVec.toNat := by
  rw [ProverAsm.Statement.Commit.X64.frobeniusTable, basis_6]
  heavy_decide

/-- The statement's `frobenius_table(12)` is `FROBENIUS[1]`'s literal words. -/
theorem table_12 : ProverAsm.Statement.Commit.X64.frobeniusTable 12 = frobeniusLit12.map BitVec.toNat := by
  rw [ProverAsm.Statement.Commit.X64.frobeniusTable, basis_12]
  heavy_decide

/-- The statement's `frobenius_table(24)` is `FROBENIUS[2]`'s literal words. -/
theorem table_24 : ProverAsm.Statement.Commit.X64.frobeniusTable 24 = frobeniusLit24.map BitVec.toNat := by
  rw [ProverAsm.Statement.Commit.X64.frobeniusTable, basis_24]
  heavy_decide

/-- The 768 words of `FROBENIUS`, as `frobenius` reads them. -/
def frobWords : List (BitVec 64) := frobeniusLit6 ++ frobeniusLit12 ++ frobeniusLit24

/-- **`frobeniusBytes` is the bytes of `frobWords`**, little-endian. -/
theorem frobeniusBytes_eq :
    ProverAsm.Statement.Commit.X64.frobeniusBytes = frobWords.flatMap fun w ↦ (List.range 8).map (byteOf w) := by
  have h : ∀ w : BitVec 64, wordBytes w.toNat.toUInt64 = (List.range 8).map (byteOf w) := fun w ↦ by
    rw [← Hasher.wordBytes_ofBitVec]
    congr 1
    exact UInt64.toBitVec_inj.mp (by simp)
  simp only [ProverAsm.Statement.Commit.X64.frobeniusBytes, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    table_6, table_12, table_24, List.flatMap_map, h, frobWords, List.flatMap_append, List.append_assoc]

/-- **Word `i` of a list stored as its bytes from `a`** is at `a + 8 i`. -/
theorem wordAt_of_flat {d : DataMem} : ∀ {ws : List (BitVec 64)} {a : BitVec 64},
    BytesAt d a (ws.flatMap fun w ↦ (List.range 8).map (byteOf w)) →
      ∀ i (hi : i < ws.length), KeccakF.WordAt d (a + BitVec.ofNat 64 (8 * i)) ws[i]
  | [], _, _, i, hi => absurd hi (Nat.not_lt_zero i)
  | w :: ws, a, h, i, hi => by
    rw [List.flatMap_cons] at h
    have hl : ((List.range 8).map (byteOf w)).length = 8 := by simp
    cases i with
    | zero =>
      intro t ht
      simp only [List.getElem_cons_zero, List.length_map, List.length_range] at ht ⊢
      have := h t (by rw [List.length_append, hl]; omega)
      rw [List.getElem_append_left (by rw [hl]; omega)] at this
      simpa using this
    | succ i =>
      have hr : BytesAt d (a + BitVec.ofNat 64 8) (ws.flatMap fun w ↦ (List.range 8).map (byteOf w)) := by
        intro t ht
        have := h (8 + t) (by rw [List.length_append]; omega)
        rw [List.getElem_append_right (by omega)] at this
        simp only [hl, Nat.add_sub_cancel_left] at this
        rw [← this, BitVec.add_assoc, ← BitVec.ofNat_add]
      have := wordAt_of_flat hr i (by simpa using hi)
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 8 + 8 * i = 8 * (i + 1) by omega] at this
      exact this

/-- **`FROBENIUS`'s bytes hold `F64::inv`'s words**: table `j < 3`, `frobeniusTable (sqCount j)`, at `a + 2048 j`. -/
theorem frobeniusAt_of_bytes {d : DataMem} {a : BitVec 64}
    (h : BytesAt d a ProverAsm.Statement.Commit.X64.frobeniusBytes) : FrobeniusAt d a := by
  rw [frobeniusBytes_eq] at h
  have hw := wordAt_of_flat h
  have h6 : frobeniusLit6.length = 256 := by
    rw [← List.length_map (f := BitVec.toNat), ← table_6]; exact ProverAsm.Contract.Commit.Standard.length_frobeniusTable 6
  have h12 : frobeniusLit12.length = 256 := by
    rw [← List.length_map (f := BitVec.toNat), ← table_12]; exact ProverAsm.Contract.Commit.Standard.length_frobeniusTable 12
  have h24 : frobeniusLit24.length = 256 := by
    rw [← List.length_map (f := BitVec.toNat), ← table_24]; exact ProverAsm.Contract.Commit.Standard.length_frobeniusTable 24
  intro j hj i hi
  have hv : (tableVec (frobeniusTable (sqCount j)))[i].toBitVec = frobWords[256 * j + i]'(by
      simp only [frobWords, List.length_append, h6, h12, h24]; omega) := by
    simp only [tableVec, Vector.getElem_ofFn, UInt64.toBitVec_ofBitVec]
    have hf : ∀ (l : List (BitVec 64)) (n : Nat) (hn : n < l.length), l.getD n 0#64 = l[n] := fun l n hn ↦ by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hn, Option.getD_some]
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
    · rw [show sqCount 0 = 6 from rfl, frobeniusTable_6 ⟨i, hi⟩, Fin.val_mk, hf frobeniusLit6 i (by omega)]
      simp only [frobWords, List.append_assoc, Nat.mul_zero, Nat.zero_add]
      rw [List.getElem_append_left (by omega)]
    · rw [show sqCount 1 = 12 from rfl, frobeniusTable_12 ⟨i, hi⟩, Fin.val_mk, hf frobeniusLit12 i (by omega)]
      simp only [frobWords, List.append_assoc]
      rw [List.getElem_append_right (by omega), List.getElem_append_left (by omega)]
      simp only [h6, show 256 * 1 + i - 256 = i by omega]
    · rw [show sqCount 2 = 24 from rfl, frobeniusTable_24 ⟨i, hi⟩, Fin.val_mk, hf frobeniusLit24 i (by omega)]
      simp only [frobWords, List.append_assoc]
      rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
      simp only [h6, h12, show 256 * 2 + i - 256 - 256 = i by omega]
  rw [hv, BitVec.add_assoc, ← BitVec.ofNat_add, show 2048 * j + 8 * i = 8 * (256 * j + i) by omega]
  exact hw _ _

end

end ProverAsm.Commit.X64.Standard
