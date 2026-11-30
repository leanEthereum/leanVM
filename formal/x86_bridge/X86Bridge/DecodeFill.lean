module

public import X86Bridge.DecodeRead
public import X86.Pilot.ReaderFill
public import X86.Pilot.HasherModel

/-!
# `isa::bytes::Reader::fill`: the x86 contract is the model's step

`Program::from_bytes` (`crates/isa/src/bytes.rs`) reads its records with `words::<N>`, which `fill`s `N` words, each
the next four bytes of the reader as a little-endian `u32` (`wordsW N`, a loop of `lenW`). Its x86 contract
(`X86.Pilot.ReaderFill`, at `Fill` in the program) writes the reader's next bytes to the output byte for byte and
advances the reader. Read as words, that is the model's step: where the reader holds the `n` words, `wordsW n` over
the reader's bytes gives the output's words and the bytes after them (`fill_words`); where it does not, `wordsW n`
fails and `fill` answers `None` (AL zero, `fill_none`).
-/

@[expose] public section

namespace X86Bridge.Decode

open X86 X86.Sym X86.Pilot.ReaderFill

/-- **`words::<N>`** (`fill`): `N` little-endian `u32`s. -/
def wordsW (N : ℕ) : RdW (List ℕ) := loopW lenW N []

/-- A loop of reads of `N` bytes, `g` of each. -/
theorem loopW_take {α : Type} (N : ℕ) (g : List UInt8 → α) (f : RdW α)
    (hf : ∀ r, f.run r = ((takeW N).run r).map fun p ↦ (g p.1, p.2)) :
    ∀ (n : ℕ) (acc : List α) (r : List UInt8),
      (loopW f n acc).run r =
        if n * N ≤ r.length then some (acc ++ (chunksW N n (r.take (n * N))).map g, r.drop (n * N)) else none
  | 0, acc, r => by simp [loopW, chunksW]
  | n + 1, acc, r => by
    simp only [loopW, StateT.run_bind, Option.bind_eq_bind, hf, takeW_eq, take_run]
    by_cases h : N ≤ r.length
    · rw [ite_eq_left h, Option.map_some, Option.bind_some, loopW_take N g f hf n]
      simp only [List.length_drop, Nat.succ_mul]
      by_cases h2 : n * N ≤ r.length - N
      · rw [ite_eq_left h2, ite_eq_left (by omega)]
        simp only [chunksW, List.take_take, List.drop_take, List.drop_drop, List.map_cons, List.append_assoc,
          List.singleton_append, Nat.min_eq_left (Nat.le_add_left N (n * N)), Nat.add_sub_cancel]
        rw [Nat.add_comm N (n * N)]
      · rw [ite_eq_right h2, ite_eq_right (by omega)]
    · rw [ite_eq_right h, Option.map_none, Option.bind_none, ite_eq_right]
      rw [Nat.succ_mul]
      omega

theorem chunksW_eq (N : ℕ) : ∀ (n : ℕ) (bs : List UInt8),
    chunksW N n (bs.take (n * N)) = (List.range n).map fun j ↦ (bs.drop (N * j)).take N
  | 0, _ => rfl
  | n + 1, bs => by
    rw [chunksW, List.range_succ_eq_map, List.map_cons, List.map_map]
    congr 1
    · rw [List.take_take, Nat.min_eq_left (by rw [Nat.succ_mul]; omega), Nat.mul_zero, List.drop_zero]
    · rw [List.drop_take, show (n + 1) * N - N = n * N by rw [Nat.succ_mul]; omega, chunksW_eq N n (bs.drop N)]
      refine List.map_congr_left fun j _ ↦ ?_
      simp only [Function.comp_apply, List.drop_drop]
      congr 2
      rw [Nat.mul_succ]
      omega

theorem lenW_run (r : List UInt8) : lenW.run r = ((takeW 4).run r).map fun p ↦ (Nat.ofBytes p.1, p.2) := by
  simp only [lenW, StateT.run_bind, StateT.run_pure]
  cases (takeW 4).run r <;> rfl

/-- **`words::<n>`** over bytes: the `n` words of the first `4 n` bytes, or `None`. -/
theorem wordsW_run (n : ℕ) (r : List UInt8) :
    (wordsW n).run r =
      if 4 * n ≤ r.length then
        some ((List.range n).map fun j ↦ Nat.ofBytes ((r.drop (4 * j)).take 4), r.drop (4 * n))
      else none := by
  unfold wordsW
  rw [loopW_take 4 Nat.ofBytes lenW lenW_run, chunksW_eq, Nat.mul_comm n 4]
  simp only [List.nil_append, List.map_map]
  rfl

/-! ## The x86 contract -/

/-- The reader's bytes at `fill`'s entry. -/
def inBytes (m : MachineData) : List UInt8 := bytesOf m.dmem (inOf m) (lenOf m)

/-- **`fill` where the reader holds the words**: `words::<n>` over the reader's bytes is the output's words, the
reader's bytes after them left. -/
theorem fill_words {m m' : MachineData} (hpost : Post m m') (hk : nOf m ≤ lenOf m / 4) :
    (wordsW (nOf m)).run (inBytes m) =
      some ((List.range (nOf m)).map (fun j ↦ Nat.ofBytes (bytesOf m'.dmem (outOf m + BitVec.ofNat 64 (4 * j)) 4)),
        (inBytes m).drop (4 * nOf m)) := by
  have hkn : kOf m = nOf m := by unfold kOf; omega
  have hlen : (inBytes m).length = lenOf m := X86.Pilot.HasherModel.bytesOf_length _ _ _
  rw [wordsW_run, ite_eq_left (by omega)]
  congr 2
  refine List.map_congr_left fun j hj ↦ ?_
  have hj' : j < nOf m := List.mem_range.mp hj
  congr 1
  apply List.ext_getElem (by simp [X86.Pilot.HasherModel.bytesOf_length, hlen]; omega)
  intro t h1 h2
  have ht : t < 4 := by simpa [X86.Pilot.HasherModel.bytesOf_length] using h2
  rw [List.getElem_eq_getD 0, List.getElem_eq_getD 0, X86.Pilot.HasherModel.bytesOf_getD ht,
    List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop, ite_eq_left ht,
    ← List.getD_eq_getElem?_getD, inBytes, X86.Pilot.HasherModel.bytesOf_getD (by omega),
    BitVec.add_assoc, ← BitVec.ofNat_add, hpost.1 j (by omega) t ht]
  rfl

/-- **`fill` where the reader does not hold the words**: `words::<n>` fails, and `fill` answers `None`. -/
theorem fill_none {m m' : MachineData} (hpost : Post m m') (hk : ¬nOf m ≤ lenOf m / 4) :
    (wordsW (nOf m)).run (inBytes m) = none ∧ low .W8 (m'.regs.get64 .rax) = 0 := by
  have hlen : (inBytes m).length = lenOf m := X86.Pilot.HasherModel.bytesOf_length _ _ _
  refine ⟨?_, ?_⟩
  · rw [wordsW_run, ite_eq_right (by omega)]
  · rw [hpost.2.2.2.1, ite_eq_right hk]

end X86Bridge.Decode

end
