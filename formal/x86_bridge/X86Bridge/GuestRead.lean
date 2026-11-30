module

public import X86Bridge.DecodeGuest
public import X86Bridge.EndDecode

/-!
# `Program::from_bytes`' readers: the x86 model's are the bridge's, mapped

`FvPModel` (`formal/x86`) reads the guest with the same reads as the bridge's `Decode.programW`, keeping words where
the bridge decodes to `formal/`'s `OffsetInstruction`. Here the reads agree: `words::<n>` is the same function
(`wordsR_eq`), every word it reads is a `u32` (`wordsW_ok`), and an instruction record reads as the words `op_words`
writes of the bridge's instruction (`opR_eq`: `opR = opWords <$> opRecordW`), so the loop over the instructions is the
bridge's mapped (`opsR_eq`).
-/

@[expose] public section

namespace X86Bridge.GuestRead

open LeanVM.Guest
open X86.Pilot.FvPModel
open X86Bridge.Decode (RdW takeW wordsW wordsW_run opOf opWords opRecordW loopW u64At u64Words)

/-! ## Words -/

theorem takeR_eq (n : ℕ) : takeR n = takeW n := rfl

theorem failR_eq {α : Type} : (failR : Rd α) = failure := by
  apply StateT.ext
  intro s
  rw [StateT.run_failure]
  rfl

theorem wordsR_eq (n : ℕ) : wordsR n = wordsW n := by
  apply StateT.ext
  intro r
  rw [wordsW_run]
  show (do return (chunks 4 n (← takeR (4 * n))).map Nat.ofBytes : Rd (List ℕ)).run r = _
  rw [StateT.run_bind, takeR_eq, Decode.takeW_eq, Decode.take_run]
  by_cases h : 4 * n ≤ r.length
  · rw [ite_eq_left h, ite_eq_left h]
    simp only [Option.bind_eq_bind, Option.bind_some, StateT.run_pure, Option.pure_def]
    rw [EndDecode.chunks_eq, show 4 * n = n * 4 from Nat.mul_comm 4 n, Decode.chunksW_eq, List.map_map]
    rfl
  · rw [ite_eq_right h, ite_eq_right h]
    rfl

theorem ofBytes_take4 (l : List UInt8) : Nat.ofBytes (l.take 4) < 2 ^ 32 := by
  have h := Decode.ofBytes_lt (l.take 4)
  have hl : (l.take 4).length ≤ 4 := by simp
  have : 256 ^ (l.take 4).length ≤ 256 ^ 4 := Nat.pow_le_pow_right (by decide) hl
  have e : (256 : ℕ) ^ 4 = 2 ^ 32 := by decide
  omega

/-- **What `words::<n>` reads**: `n` words, each a `u32`. -/
theorem wordsW_ok {n : ℕ} {s s' : List UInt8} {w : List ℕ} (h : (wordsW n).run s = some (w, s')) :
    w.length = n ∧ ∀ x ∈ w, x < 2 ^ 32 := by
  rw [wordsW_run] at h
  split at h
  · cases h
    refine ⟨by simp, fun x hx => ?_⟩
    simp only [List.mem_map, List.mem_range] at hx
    obtain ⟨j, -, rfl⟩ := hx
    exact ofBytes_take4 _
  · cases h

/-- A bind whose continuations agree on every value the first read can give. -/
theorem bind_congr_of {α β : Type} {x : Rd α} {f g : α → Rd β} (P : α → Prop)
    (hx : ∀ s a s', x.run s = some (a, s') → P a) (hfg : ∀ a, P a → f a = g a) : x >>= f = x >>= g := by
  apply StateT.ext
  intro s
  rw [StateT.run_bind, StateT.run_bind]
  cases h : x.run s with
  | none => rfl
  | some p =>
    obtain ⟨a, s'⟩ := p
    show (f a).run s' = (g a).run s'
    rw [hfg a (hx s a s' h)]

/-- A list of length 12. -/
theorem len12 {w : List ℕ} (h : w.length = 12) : ∃ a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : ℕ,
    w = [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11] := by
  rcases w with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7, _ | ⟨a8, _ | ⟨a9, _ |
    ⟨a10, _ | ⟨a11, _ | ⟨a12, w⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp at h
  exact ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, rfl⟩

/-! ## Instructions -/

theorem u64Words_split {x y : ℕ} (hx : x < 2 ^ 32) : u64Words (x + 2 ^ 32 * y) = [x, y] := by
  simp only [u64Words, List.cons.injEq, and_true]
  omega

/-- **An instruction record's words**: `op` succeeds exactly where `opOk` holds, and `op_words` of the instruction is
the words `opR` keeps. -/
theorem opOf_eq {w : List ℕ} (hl : w.length = 12) (hb : ∀ x ∈ w, x < 2 ^ 32) :
    (opOf w).map opWords = if opOk w then some (w.take (opLen w)) else none := by
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, rfl⟩ := len12 hl
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hb
  obtain ⟨-, -, h2, h3, h4, -⟩ := hb
  rcases a0 with _ | _ | _ | _ | _ | _ | a0
  · rfl
  · rfl
  · simp only [opOf, opOk, opLen, Option.map_some, u64At, List.getD_cons_zero, List.getD_cons_succ, opWords,
      u64Words_split h2, u64Words_split h4]
    rfl
  · rcases a4 with _ | _ | _ | a4
    · rfl
    · rfl
    · rfl
    · simp [opOf, opOk, Decode.derefModeOf]
  · rfl
  · rcases a9 with _ | _ | a9 <;> rcases a10 with _ | _ | a10 <;> rcases a11 with _ | _ | _ | a11 <;>
      rfl
  · simp [opOf, opOk]

/-- **An instruction record**: `opR` keeps `op_words` of the bridge's instruction. -/
theorem opR_eq : opR = opWords <$> opRecordW := by
  unfold opR opRecordW
  rw [map_bind, wordsR_eq]
  refine bind_congr_of (fun w => w.length = 12 ∧ ∀ x ∈ w, x < 2 ^ 32) (fun _ _ _ h => wordsW_ok h) ?_
  rintro w ⟨hl, hb⟩
  have h := opOf_eq hl hb
  apply StateT.ext
  intro s
  cases ho : opOf w with
  | none =>
    rw [ho, Option.map_none] at h
    by_cases hy : opOk w = true
    · rw [ite_eq_left hy] at h
      cases h
    · rw [ite_eq_right hy, failR_eq, StateT.run_map, StateT.run_failure, StateT.run_failure]
      rfl
  | some op =>
    rw [ho, Option.map_some] at h
    by_cases hy : opOk w = true
    · rw [ite_eq_left hy] at h
      rw [ite_eq_left hy, ← Option.some.inj h]
      rfl
    · rw [ite_eq_right hy] at h
      cases h

/-- A loop of a mapped read is the loop mapped. -/
theorem loopR_map {α β : Type} (f : Rd α) (g : α → β) (n : ℕ) :
    loopR (g <$> f) n [] = List.map g <$> loopW f n [] := by
  rw [← EndDecode.loop_id (g <$> f) n [], EndDecode.loop_map0 f g n, EndDecode.loop_id f n []]

/-- **The instructions**: `loopR opR n` is the bridge's loop, each instruction as its words. -/
theorem opsR_eq (n : ℕ) : loopR opR n [] = List.map opWords <$> loopW opRecordW n [] := by
  rw [opR_eq, loopR_map]

end X86Bridge.GuestRead

end
