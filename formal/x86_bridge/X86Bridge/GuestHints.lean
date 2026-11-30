module

public import X86Bridge.GuestRead

/-!
# `Program::from_bytes`' hints: the x86 model's are the bridge's, as their kept words

`FvPModel.hintR` keeps a hint record's words (`HintV`: the words its variant keeps, an `AllocArm`'s sizes, a name's
bytes) where the bridge's `Decode.hintW` decodes it to `formal/`'s `Hint` or `Print`. The kept words are the first
`hintLen` of the words `hint_words` writes (`hintVOf`), so `hintR = hintVOf <$> hintW` on every record of ten `u32`s
(`hintR_eq`), and the hint records' loop is the bridge's, each group's hints mapped (`hintsR_eq`).
-/

@[expose] public section

namespace X86Bridge.GuestHints

open LeanVM.Guest LeanVM.Prover.Exec
open X86.Pilot.FvPModel
open X86Bridge.Decode (RdW HintW hintWords hintW stringW nameB wordsW loopW u64Words)
open X86Bridge.GuestRead

/-! ## The kept hint -/

/-- **The hint `prove` holds of the bridge's**: the first `hintLen` words `hint_words` writes, an `AllocArm`'s sizes,
a name's bytes. -/
def hintVOf (h : HintW) : HintV :=
  ⟨(hintWords h).1.take (hintLen (hintWords h).1),
    match h with
    | .hint (.allocArm _ _ sizes) => sizes
    | _ => [],
    match h with
    | .hint (.allocArm _ _ _) => []
    | _ => (hintWords h).2⟩

/-- A group of hints at a pc, kept. -/
def gOf (g : ℕ × List HintW) : ℕ × List HintV := (g.1, g.2.map hintVOf)

/-! ## Names and sizes -/

theorem ofNat_ascii {b : UInt8} (hb : b.toNat < 128) : (Char.ofNat b.toNat).toNat.toUInt8 = b := by
  rw [Char.toNat_ofNat, ite_eq_left (by simp [Nat.isValidChar]; omega)]
  simp

theorem nameB_ofList {bs : List UInt8} (h : bs.all (·.toNat < 128) = true) :
    nameB (String.ofList (bs.map fun b => Char.ofNat b.toNat)) = bs := by
  rw [nameB, String.toList_ofList, List.map_map]
  conv_rhs => rw [← List.map_id bs]
  refine List.map_congr_left fun b hb => ?_
  simp only [List.all_eq_true, decide_eq_true_eq] at h
  exact ofNat_ascii (h b hb)

theorem map_failure {α β : Type} (g : α → β) : g <$> (failure : Rd α) = failure := by
  apply StateT.ext
  intro s
  rw [StateT.run_map, StateT.run_failure, StateT.run_failure]
  rfl

/-- **`string(n)`**: `nameR` keeps the bytes of the name `stringW` reads. -/
theorem nameR_eq (n : ℕ) : nameR n = nameB <$> stringW n := by
  unfold nameR stringW
  rw [map_bind, takeR_eq]
  congr 1
  funext bs
  by_cases h : bs.all (·.toNat < 128) = true
  · rw [ite_eq_left h, ite_eq_left h, map_pure, nameB_ofList h]
  · rw [ite_eq_right h, ite_eq_right h, failR_eq, map_failure]

/-- The sizes' loop is the bridge's. -/
theorem sizesR_eq (k : ℕ) :
    loopR (do return (← wordsR 1).getD 0 0) k [] = loopW (do return (← wordsW 1).getD 0 0) k [] := by
  rw [wordsR_eq]
  exact (EndDecode.loop_id _ k []).symm

/-! ## A hint record -/

/-- A list of length 10. -/
theorem len10 {w : List ℕ} (h : w.length = 10) : ∃ a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : ℕ,
    w = [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9] := by
  rcases w with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7, _ | ⟨a8, _ | ⟨a9, _ |
    ⟨a10, w⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp at h
  exact ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, rfl⟩

theorem u64_toK {x y : ℕ} (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) :
    u64Words (Decode.toK (BitVec.ofNat 64 (x + 2 ^ 32 * y))).toBitVec.toNat = [x, y] := by
  rw [show (Decode.toK (BitVec.ofNat 64 (x + 2 ^ 32 * y))).toBitVec = BitVec.ofNat 64 (x + 2 ^ 32 * y) from rfl,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact u64Words_split hx

/-- **A hint record** of ten `u32`s after its pc: `hintR` keeps the words of the hint `hintW` decodes. -/
theorem hintR_eq {w : List ℕ} (hl : w.length = 10) (hb : ∀ x ∈ w, x < 2 ^ 32) :
    hintR w = hintVOf <$> hintW w := by
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, rfl⟩ := len10 hl
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hb
  obtain ⟨-, -, -, -, h4, h5, -⟩ := hb
  rcases a0 with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | a0
  · rfl
  · show (pure _ : Rd HintV) = hintVOf <$> pure _
    rw [map_pure]
    congr 1
    simp only [hintVOf, hintWords, Decode.u64At, List.getD_cons_zero, List.getD_cons_succ, u64_toK h4 h5]
    rfl
  · rfl
  · rfl
  · show (do return ⟨_, ← loopR (do return (← wordsR 1).getD 0 0) a3 [], []⟩ : Rd HintV) =
      hintVOf <$> (do pure (HintW.hint (.allocArm a1 a2 (← loopW (do return (← wordsW 1).getD 0 0) a3 []))))
    rw [sizesR_eq, map_bind]
    rfl
  · rfl
  · show (do return ⟨_, [], ← nameR a3⟩ : Rd HintV) =
      hintVOf <$> (do pure (HintW.hint (.witnessStack (← stringW a3) a1 a2)))
    rw [nameR_eq, map_bind, bind_map_left]
    rfl
  · show (do return ⟨_, [], ← nameR a4⟩ : Rd HintV) =
      hintVOf <$> (do pure (HintW.hint (.witnessHeap (← stringW a4) a1 a2 a3)))
    rw [nameR_eq, map_bind, bind_map_left]
    rfl
  · rcases a1 with _ | _ | a1
    · rfl
    · rfl
    · show failR = hintVOf <$> failure
      rw [failR_eq, map_failure]
  · rcases a2 with _ | _ | a2
    · rfl
    · rfl
    · show failR = hintVOf <$> failure
      rw [failR_eq, map_failure]
  · rcases a2 with _ | _ | a2
    · rfl
    · rfl
    · show failR = hintVOf <$> failure
      rw [failR_eq, map_failure]
  · rcases a2 with _ | _ | a2 <;> rcases a8 with _ | _ | a8
    all_goals first
      | rfl
      | (show failR = hintVOf <$> failure
         rw [failR_eq, map_failure])
  · rcases a2 with _ | _ | a2
    · rfl
    · rfl
    · show failR = hintVOf <$> failure
      rw [failR_eq, map_failure]
  · rfl
  · rfl
  · show (do return ⟨_, [], ← nameR a2⟩ : Rd HintV) =
      hintVOf <$> (do pure (HintW.print a1 (← stringW a2)))
    rw [nameR_eq, map_bind, bind_map_left]
    rfl
  · show failR = hintVOf <$> failure
    rw [failR_eq, map_failure]

/-! ## The hint records -/

theorem pushHint_map (hs : List (ℕ × List HintW)) (pc : ℕ) (h : HintW) :
    pushHint (hs.map gOf) pc (hintVOf h) = (Decode.pushHint hs pc h).map gOf := by
  unfold pushHint Decode.pushHint
  rw [List.getLast?_map]
  cases hs.getLast? with
  | none => simp [gOf]
  | some q =>
    obtain ⟨p, l⟩ := q
    by_cases hp : p = pc
    · simp [gOf, hp, List.map_dropLast]
    · simp [gOf, hp]

/-- **The hint records**: `hintsR` is the bridge's `hintsW`, each group's hints kept. -/
theorem hintsR_eq (n : ℕ) : ∀ (k last : ℕ) (hs : List (ℕ × List HintW)),
    hintsR n k last (hs.map gOf) = List.map gOf <$> Decode.hintsW n k last hs
  | 0, _, hs => by
    show pure _ = List.map gOf <$> pure hs
    rw [map_pure]
  | k + 1, last, hs => by
    unfold hintsR Decode.hintsW
    rw [wordsR_eq, map_bind]
    refine bind_congr_of (fun w => w.length = 11 ∧ ∀ x ∈ w, x < 2 ^ 32) (fun _ _ _ h => wordsW_ok h) ?_
    rintro w ⟨hl, hb⟩
    by_cases hc : w.getD 0 0 < last ∨ n ≤ w.getD 0 0
    · rw [ite_eq_left hc, ite_eq_left hc, failR_eq, map_failure]
    · rw [ite_eq_right hc, ite_eq_right hc,
        hintR_eq (by simp [hl]) (fun x hx => hb x (List.mem_of_mem_drop hx)), map_bind, bind_map_left]
      congr 1
      funext h
      rw [pushHint_map, hintsR_eq n k]

theorem hintsR_eq0 (n k last : ℕ) : hintsR n k last [] = List.map gOf <$> Decode.hintsW n k last [] :=
  hintsR_eq n k last []

end X86Bridge.GuestHints

end
