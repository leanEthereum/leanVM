module

public import ProverAsm.Contract.Commit.MleEvalJump
public import ProverX64V3Clmul.Mle.EqEval.Contract
public import ProverX64V3Clmul.Mle.FillDbl.CtrlExec
public import ProverX64V3Clmul.Mle.FillDbl.TailExec
public import ProverX64V3Clmul.Mle.FillDbl.Contract
public import ProverX64V3Clmul.Mle.FoldLadder.Contract
public import ProverX64V3Clmul.Mle.MleEval.Exec
public import ProverAsm.Bus.X64.Kit
public import ProverAsm.Bus.X64.LayoutTables.Kit

/-!
# What `mle_eval`'s precondition holds, word by word

`MleEvalPre` states its arguments and read-only data as bytes; the proof reads them as the words
its walks load:

- an element of `E` at `a`, as bytes (`E.toBytes`) or as its three words (`EqEval.EAt`), both
  ways (`eAt_of_bytes`, `bytes_of_eAt`); the point's coordinates (`esAt_of_flatMap`);
- word `i` of the table (`ksAt_word`);
- a table of `oodTables` as the number its bytes spell (`tableWord`), so the constants the code
  and its callees load: `G_SPILL_256`'s lane at `mle_eval`'s `.LCPI751_0` and `fold_ladder`'s
  `.LCPI761_0` (`mleConstWord`), and `fill_eq_doubling`'s one and spill tables (`oneTable`,
  `spill32Table`, `spill16Table`), with their alignments.
-/

namespace ProverX64V3Clmul.Mle.MleEval

open NativeRustcX64 LeanVM.Parameters ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit
  ProverAsm.Statement.Commit.X64
open ProverX64V3Clmul.Mle.EqEval (EAt)

@[expose] public section

/-- The number the bytes `bs` spell, little-endian. -/
def bytesVal (bs : List UInt8) : Nat := ((List.range bs.length).map fun i ↦ (bs.getD i 0).toNat * 256 ^ i).sum

end

public section

theorem ofE_c0 (x : E) : (ProverAsm.Mle.F192.ofE x).c0.toNat = (x.limb 0).lane.toNat := rfl
theorem ofE_c1 (x : E) : (ProverAsm.Mle.F192.ofE x).c1.toNat = (x.limb 1).lane.toNat := rfl
theorem ofE_c2 (x : E) : (ProverAsm.Mle.F192.ofE x).c2.toNat = (x.limb 2).lane.toNat := rfl

/-- **The bytes of an element are its three words.** -/
theorem eAt_of_bytes {d : DataMem} {a : BitVec 64} {x : E} (hnw : NoWrap a 24)
    (h : BytesAt d a x.toBytes) : EAt d a x := by
  have hes : ProverAsm.Statement.Bus.EsAt d a [x] := ⟨by simpa using hnw, by simpa using h⟩
  have hl := fun j ↦ ProverAsm.Bus.X64.wordAt_of_usizeAt (ProverAsm.Bus.X64.LayoutTables.esAt_limb hes j)
  refine ⟨?_, ?_, ?_⟩
  · rw [ofE_c0]; simpa using hl 0
  · rw [ofE_c1]; simpa using hl 1
  · rw [ofE_c2]; simpa using hl 2

/-- **The three words of an element are its bytes.** -/
theorem bytes_of_eAt {d : DataMem} {a : BitVec 64} {x : E} (hnw : NoWrap a 24) (h : EAt d a x) :
    BytesAt d a x.toBytes := by
  have hes : ProverAsm.Statement.Bus.EsAt d a [x] :=
    ProverAsm.Bus.X64.LayoutTables.esAt_of_limbs hnw fun j ↦ by
      refine ProverAsm.Bus.X64.usizeAt_of_wordAt ?_ (UInt64.toNat_lt _)
      match j with
      | 0 => have := h.1; rw [ofE_c0] at this; simpa using this
      | 1 => have := h.2.1; rw [ofE_c1] at this; simpa using this
      | 2 => have := h.2.2; rw [ofE_c2] at this; simpa using this
  simpa using hes.2

/-- Byte `24 i + t` of elements' bytes is byte `t` of element `i`. -/
theorem getElem_flatMap_toBytes : ∀ (xs : List E) (i t : Nat) (hi : i < xs.length) (ht : t < 24),
    (xs.flatMap E.toBytes)[24 * i + t]'(by
      rw [ProverAsm.Contract.Commit.MleEvalPar.length_flatMap_E]; omega) =
      (xs[i].toBytes)[t]'(by rw [ProverAsm.Bus.X64.LayoutTables.E_toBytes_length]; exact ht)
  | x :: xs, 0, t, _, ht => by
    simp only [List.flatMap_cons, Nat.mul_zero, Nat.zero_add, List.getElem_cons_zero]
    rw [List.getElem_append_left (by rw [ProverAsm.Bus.X64.LayoutTables.E_toBytes_length]; exact ht)]
  | x :: xs, i + 1, t, hi, ht => by
    simp only [List.flatMap_cons, List.getElem_cons_succ]
    rw [List.getElem_append_right (by rw [ProverAsm.Bus.X64.LayoutTables.E_toBytes_length]; omega)]
    simp only [ProverAsm.Bus.X64.LayoutTables.E_toBytes_length,
      show 24 * (i + 1) + t - 24 = 24 * i + t by omega]
    exact getElem_flatMap_toBytes xs i t (by simp at hi; omega) ht

/-- **The elements' bytes are the elements, word by word.** -/
theorem esAt_of_flatMap {d : DataMem} {a : BitVec 64} {xs : List E} (hnw : NoWrap a (24 * xs.length))
    (h : BytesAt d a (xs.flatMap E.toBytes)) : EqEval.EsAt d a xs := by
  intro i hi
  refine eAt_of_bytes (by unfold NoWrap at hnw ⊢; rw [toNat_add_ofNat' (by omega)]; omega) fun t ht ↦ ?_
  rw [ProverAsm.Bus.X64.LayoutTables.E_toBytes_length] at ht
  have := h (24 * i + t) (by rw [ProverAsm.Contract.Commit.MleEvalPar.length_flatMap_E]; omega)
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, this, getElem_flatMap_toBytes xs i t hi ht]
where
  toNat_add_ofNat' {a : BitVec 64} {c : Nat} (h : a.toNat + c < 2 ^ 64) :
      (a + BitVec.ofNat 64 c).toNat = a.toNat + c := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : c < 2 ^ 64),
      Nat.mod_eq_of_lt h]

/-- Elements from `L` on are the elements at `a + 24 L`. -/
theorem EsAt.drop {d : DataMem} {a : BitVec 64} {xs : List E} (h : EqEval.EsAt d a xs) (L : Nat) :
    EqEval.EsAt d (a + BitVec.ofNat 64 (24 * L)) (xs.drop L) := by
  intro i hi
  rw [List.length_drop] at hi
  have := h (L + i) (by omega)
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 24 * L + 24 * i = 24 * (L + i) by ring]
  simpa using this

/-- The first `L` elements are the elements' first `L`. -/
theorem EsAt.take {d : DataMem} {a : BitVec 64} {xs : List E} (h : EqEval.EsAt d a xs) (L : Nat) :
    EqEval.EsAt d a (xs.take L) := fun i hi ↦ by
  rw [List.length_take] at hi
  simpa using h i (by omega)

/-- Byte `8 i + t` of words' bytes is byte `t` of word `i`. -/
theorem getElem_flatMap_K : ∀ (xs : List K) (i t : Nat) (hi : i < xs.length) (ht : t < 8),
    (xs.flatMap K.toBytes)[8 * i + t]'(by
      rw [ProverAsm.Contract.Commit.MleEvalPar.length_flatMap_K]; omega) =
      (xs[i].toBytes)[t]'(by simp [K.toBytes, LeanVM.Protocol.KeccakHash.wordBytes]; exact ht)
  | x :: xs, 0, t, _, ht => by
    simp only [List.flatMap_cons, Nat.mul_zero, Nat.zero_add, List.getElem_cons_zero]
    rw [List.getElem_append_left (by simp [K.toBytes, LeanVM.Protocol.KeccakHash.wordBytes]; exact ht)]
  | x :: xs, i + 1, t, hi, ht => by
    simp only [List.flatMap_cons, List.getElem_cons_succ]
    rw [List.getElem_append_right (by simp [K.toBytes, LeanVM.Protocol.KeccakHash.wordBytes]; omega)]
    simp only [K.toBytes, LeanVM.Protocol.KeccakHash.wordBytes, List.length_map, List.length_range,
      show 8 * (i + 1) + t - 8 = 8 * i + t by omega]
    exact getElem_flatMap_K xs i t (by simp at hi; omega) ht

/-- **Word `i` of the table.** -/
theorem ksAt_word {d : DataMem} {a : BitVec 64} {xs : List K} (h : KsAt d a xs) {i : Nat}
    (hi : i < xs.length) : WordAt d (a + BitVec.ofNat 64 (8 * i)) 8 (xs.getD i 0).lane.toNat := by
  refine ProverAsm.Bus.X64.wordAt_of_usizeAt ⟨UInt64.toNat_lt _, fun t ht ↦ ?_⟩
  have ht8 : t < 8 := by simpa [LeanVM.Protocol.KeccakHash.wordBytes] using ht
  have := h.2 (8 * i + t) (by rw [ProverAsm.Contract.Commit.MleEvalPar.length_flatMap_K]; omega)
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, this, getElem_flatMap_K xs i t hi ht8]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, K.toBytes]

/-- **A table's bytes, as the number they spell.** -/
theorem tableWord [Kraken.Labels] {m : MachineData} {S : Nat} {ts : List (Label × List UInt8)}
    (h : TablesAt m S ts) {l : Label} {bs : List UInt8} (hm : (l, bs) ∈ ts) :
    WordAt m.dmem (addrOf l) bs.length (bytesVal bs) ∧ (addrOf l).toNat % tableAlign l = 0 ∧
      NoWrap (addrOf l) bs.length := by
  obtain ⟨⟨hb, hal⟩, ⟨-, hnw, -⟩⟩ := h _ hm
  refine ⟨⟨fun i hi ↦ by rw [show addrOf l = (Kraken.label! l).toBitVec from rfl, hb i hi]; rfl, ?_⟩,
    hal, hnw⟩
  unfold wordOf bytesVal
  refine congrArg List.sum (List.map_congr_left fun i hi ↦ ?_)
  rw [List.mem_range] at hi
  rw [show addrOf l = (Kraken.label! l).toBitVec from rfl, hb i hi]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

theorem bytesVal_reduceShuffle : bytesVal reduceShuffleBytes = mleConstWord := by decide

theorem bytesVal_one : bytesVal (LeanVM.Protocol.KeccakHash.wordBytes 1 ++ List.replicate 16 0) = 1 := by decide

theorem bytesVal_layers : bytesVal layersShuffleBytes = FillDbl.spill32Word := by decide

theorem bytesVal_spill16 : bytesVal reduceShuffleBytes = EqEval.spillWord := by decide

end

end ProverX64V3Clmul.Mle.MleEval
