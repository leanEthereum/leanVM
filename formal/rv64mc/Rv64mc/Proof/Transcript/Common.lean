/-
  Rv64mc.Proof.Transcript.Common

  What the transcript's proofs share: address arithmetic in the forms `rv_sym` computes (stores into a caller's
  frame, reads through stores at other offsets of a base), a transcript through a memory that keeps its words
  (`TranscriptAt.through`), and the sponge's fields updated one at a time (`SpongeAt.push`, `SpongeAt.setGround`,
  `SpongeAt.clearGround`).
-/

import Rv64mc.Spec.Transcript.Repr

namespace Rv64mc.Proof.Transcript

open RiscvZkvm.Rv64 LeanVM.Parameters LeanVM.Protocol.Compile Rv64mc.Spec.Transcript

variable {env : Env}

/-! ## Stores into a caller's frame -/

/-- A `usize` the code shifts by four, as the address of element `o`. -/
theorem shl4 (o : Nat) : BitVec.ofNat 64 o <<< 4 = BitVec.ofNat 64 (16 * o) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mul_comm, Nat.mul_mod]

theorem ofNat_lt_iff {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BitVec.ofNat 64 a < BitVec.ofNat 64 b ↔ a < b := by
  rw [BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

theorem ofNat_inj {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BitVec.ofNat 64 a = BitVec.ofNat 64 b ↔ a = b := by
  rw [← BitVec.toNat_inj, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

theorem ofNat_succ (o : Nat) : BitVec.ofNat 64 o + 1#64 = BitVec.ofNat 64 (o + 1) := by
  apply BitVec.eq_of_toNat_eq; simp

/-! ## Reads through stores at other bases -/

/-- A store at another offset of the same base. -/
theorem getMem_setMem_off {M : MachineState} {t c d v : Word} (h : c ≠ d) :
    (M.setMem (t + d) v).getMem (t + c) = M.getMem (t + c) :=
  MachineState.getMem_setMem_ne fun he => h ((BitVec.add_right_inj t).1 he)

theorem add_ofNat_lit {a : Word} {k c : Nat} :
    a + BitVec.ofNat 64 k + BitVec.ofNat 64 c = a + BitVec.ofNat 64 (k + c) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

/-- `t - k` written as the code writes it, `t + (2^64 - k)`. -/
theorem toNat_sub_lit {t : Word} {k : Nat} (hk : k ≤ t.toNat) (hk0 : 0 < k) :
    (t + BitVec.ofNat 64 (2 ^ 64 - k)).toNat = t.toNat - k := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  have := t.isLt
  rw [Nat.mod_eq_of_lt (a := 2 ^ 64 - k) (by omega)]
  omega

/-! ## A transcript's fields -/

/-- Two offsets of a footprint that does not wrap name different words. -/
theorem add_ne_add {a : Word} {j k n : Nat} (ha : a.toNat + n < 2 ^ 64) (hj : j < n) (hk : k < n) (h : j ≠ k) :
    a + BitVec.ofNat 64 j ≠ a + BitVec.ofNat 64 k := fun he => by
  rw [← BitVec.toNat_inj, toNat_add_ofNat (by omega), toNat_add_ofNat (by omega)] at he; exact h (by omega)

theorem ne_add_self {a : Word} {k n : Nat} (ha : a.toNat + n < 2 ^ 64) (hk : 0 < k) (hkn : k < n) :
    a ≠ a + BitVec.ofNat 64 k := fun he => by
  have := congrArg BitVec.toNat he; rw [toNat_add_ofNat (by omega)] at this; omega

/-- **A transcript through a memory that keeps its words, its proof and the heap**: every word outside
    `[a + lo, a + 328)` (the part of the sponge a call writes) that lies below `NEXT` or at or above `top`, `NEXT`
    not lower, the transcript and its proof safe from `top`. The sponge is the one stated in the new memory. -/
theorem _root_.Rv64mc.Spec.Transcript.TranscriptAt.through {m M : MachineState} {a top : Word} {t : Model.TState}
    {s : Model.SpongeRust} (ht : TranscriptAt env m a t) (hs : SpongeAt M (a + BitVec.ofNat 64 0) s)
    (ha : a.toNat + Gen.Layouts.Transcript.byteSize < 2 ^ 64) (hta : top.toNat ≤ a.toNat)
    (hq : ProofSafe env m top a) (hn : (env.next m).toNat ≤ (env.next M).toNat)
    (hnx : (env.next m).toNat ≤ env.heapEnd.toNat) (hlim : env.stackLimit.toNat ≤ top.toNat)
    (hk : ∀ b : Word, ¬ InRange a 328 b → (b.toNat < (env.next m).toNat ∨ top.toNat ≤ b.toNat) →
      M.getMem b = m.getMem b) :
    TranscriptAt env M a { t with sponge := s } := by
  simp only [Gen.Layouts.Transcript.byteSize] at ha
  have hk' : ∀ k, 328 ≤ k → k < 360 → M.getMem (a + BitVec.ofNat 64 k) = m.getMem (a + BitVec.ofNat 64 k) :=
    fun k h1 h2 => hk _ (by rw [InRange, toNat_add_ofNat (by omega)]; omega)
      (Or.inr (by rw [toNat_add_ofNat (by omega)]; omega))
  obtain ⟨hb1, hb2, -, hp, hap, h1, h2, h3⟩ := ht
  have hheap : HeapKept env m M := ⟨hn, fun b hb => hk b (fun h => by
    unfold InRange at h; have := env.layout; omega) (Or.inl hb)⟩
  simp only [Gen.Layouts.Transcript.proof, Gen.Layouts.Transcript.stream_offset,
    Gen.Layouts.Transcript.opening_offset, Gen.Layouts.Transcript.checked] at hp hap h1 h2 h3 ⊢
  have e328 := hk' 328 (by decide) (by decide)
  refine ⟨hb1, hb2, hs, ?_, ?_, by rw [hk' 336 (by decide) (by decide)]; exact h1,
    by rw [hk' 344 (by decide) (by decide)]; exact h2, ?_⟩
  · rw [e328]
    refine hp.keep hheap fun b hb => ?_
    simp only [Gen.Layouts.Proof.byteSize] at hb
    unfold ProofSafe proofAddr at hq
    simp only [Gen.Layouts.Transcript.proof, Gen.Layouts.Proof.byteSize] at hq
    unfold Apart at hap; simp only [Gen.Layouts.Proof.byteSize, Gen.Layouts.Transcript.byteSize] at hap
    rcases hq with hl | hf
    · unfold Env.Live at hl
      exact hk b (fun h => by unfold InRange at h hb; omega) (Or.inl (by unfold InRange at hb; omega))
    · exact hk b (fun h => by unfold InRange at h hb; omega) (Or.inr (by unfold InRange at hb; omega))
  · rw [e328]; exact hap
  · rw [getByte_congr]; exact h3
    have h352 : (a + 352#64).toNat = a.toNat + 352 := toNat_add_ofNat (by omega)
    have ha' : alignToDword (a + 352#64) = a + BitVec.ofNat 64 (352 - (a.toNat + 352) % 8) := by
      apply BitVec.eq_of_toNat_eq; rw [toNat_alignToDword, h352, toNat_add_ofNat (by omega)]; omega
    rw [ha']; exact hk' _ (by omega) (by omega)

/-! ## A waiting scalar pushed -/

/-- The memory after `absorb`'s four stores: the slot's limbs and tag, then the count. -/
abbrev pushMem (B : MachineState) (a : Word) (n : Nat) (c0 c1 tag : Word) : MachineState :=
  (((B.setMem (a + BitVec.ofNat 64 (24 * n + 224)) c0).setMem (a + BitVec.ofNat 64 (24 * n + 232)) c1).setMem
    (a + BitVec.ofNat 64 (24 * n + 240)) tag).setMem (a + 320#64) (BitVec.ofNat 64 n + 1#64)

theorem pushMem_get {B : MachineState} {a : Word} {n k : Nat} {c0 c1 tag : Word} (ha : a.toNat + 328 < 2 ^ 64)
    (hn : n < 4) (hk : k < 328) (h0 : k ≠ 24 * n + 224) (h1 : k ≠ 24 * n + 232) (h2 : k ≠ 24 * n + 240)
    (h3 : k ≠ 320) : (pushMem B a n c0 c1 tag).getMem (a + BitVec.ofNat 64 k) = B.getMem (a + BitVec.ofNat 64 k) := by
  simp only [pushMem]
  rw [show (320#64 : Word) = BitVec.ofNat 64 320 from rfl]
  rw [MachineState.getMem_setMem_ne (add_ne_add (n := 328) ha hk (by omega) h3),
    MachineState.getMem_setMem_ne (add_ne_add (n := 328) ha hk (by omega) h2),
    MachineState.getMem_setMem_ne (add_ne_add (n := 328) ha hk (by omega) h1),
    MachineState.getMem_setMem_ne (add_ne_add (n := 328) ha hk (by omega) h0)]

/-- **A waiting scalar pushed**: `absorb`'s stores make the sponge `r.push (e, tag)`. -/
theorem _root_.Rv64mc.Spec.Transcript.SpongeAt.push {B : MachineState} {a : Word} {r : Model.SpongeRust}
    (h : SpongeAt B a r) (ha : a.toNat + 328 < 2 ^ 64) (hn : r.nPending < 4) (e : LeanVM.Parameters.E)
    (tag : Word) :
    SpongeAt (pushMem B a r.nPending (Model.limbs e).1 (Model.limbs e).2 tag) a (r.push (e, tag)) := by
  obtain ⟨hal, hi, hst, hp, -, hg⟩ := h
  have add : ∀ j k, a + BitVec.ofNat 64 j + BitVec.ofNat 64 k = a + BitVec.ofNat 64 (j + k) :=
    fun _ _ => add_ofNat_lit
  have get := fun {k : Nat} (hk : k < 328) (h0 : k ≠ 24 * r.nPending + 224) (h1 : k ≠ 24 * r.nPending + 232)
    (h2 : k ≠ 24 * r.nPending + 240) (h3 : k ≠ 320) =>
    pushMem_get (B := B) (c0 := (Model.limbs e).1) (c1 := (Model.limbs e).2) (tag := tag) ha hn hk h0 h1 h2 h3
  simp only [PendingAt, EAt, pendingSlot, pendingTag, Gen.Layouts.Sponge.state, Gen.Layouts.Sponge.pending,
    Gen.Layouts.Sponge.n_pending, Gen.Layouts.Sponge.ground, Gen.Layouts.E.c0, Gen.Layouts.E.c1,
    Gen.Layouts.E.byteSize] at hst hp hg
  refine ⟨hal, ⟨hi.1, by simp [hi.2.1], by simp; omega⟩, ⟨hst.1, fun k hk' => ?_⟩, fun k hk' => ?_, ?_, ?_⟩
  · have := hi.1; simp only [Model.push_state] at hk' ⊢
    simp only [Gen.Layouts.Sponge.state]; rw [add, get (by omega) (by omega) (by omega) (by omega) (by omega), ← add]
    exact hst.2 k hk'
  · have h4 := hi.2.1
    simp only [Model.push_pending, Model.push_nPending, List.length_take, List.length_set] at hk'
    simp only [EAt, pendingSlot, pendingTag, Gen.Layouts.Sponge.pending, Gen.Layouts.Sponge.n_pending, Gen.Layouts.E.c0,
      Gen.Layouts.E.c1, Gen.Layouts.E.byteSize, Model.push_pending, Model.push_nPending, List.getElem_take]
    by_cases hkn : k < r.nPending
    · obtain ⟨⟨h0, h1⟩, h2⟩ := hp k (by simp; omega)
      simp only [List.getElem_take] at h0 h1 h2
      rw [List.getElem_set_ne (by omega)]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rw [add, add, get (by omega) (by omega) (by omega) (by omega) (by omega), ← add, ← add]; exact h0
      · rw [add, add, get (by omega) (by omega) (by omega) (by omega) (by omega), ← add, ← add]; exact h1
      · rw [add, get (by omega) (by omega) (by omega) (by omega) (by omega), ← add]; exact h2
    · have hk : k = r.nPending := by omega
      subst hk
      rw [List.getElem_set_self]
      have hne := fun {i j : Nat} (hi : i < 328) (hj : j < 328) (hij : i ≠ j) => add_ne_add (n := 328) ha hi hj hij
      simp only [pushMem, add, add_zero]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rw [show (320#64 : Word) = BitVec.ofNat 64 320 from rfl,
          MachineState.getMem_setMem_ne (hne (by omega) (by omega) (by omega)),
          MachineState.getMem_setMem_ne (hne (by omega) (by omega) (by omega)),
          MachineState.getMem_setMem_ne (hne (by omega) (by omega) (by omega)),
          show 224 + 24 * r.nPending = 24 * r.nPending + 224 by omega, MachineState.getMem_setMem_eq]
      · rw [show (320#64 : Word) = BitVec.ofNat 64 320 from rfl,
          MachineState.getMem_setMem_ne (hne (by omega) (by omega) (by omega)),
          MachineState.getMem_setMem_ne (hne (by omega) (by omega) (by omega)),
          show 224 + 24 * r.nPending + 8 = 24 * r.nPending + 232 by omega, MachineState.getMem_setMem_eq]
      · rw [show (320#64 : Word) = BitVec.ofNat 64 320 from rfl,
          MachineState.getMem_setMem_ne (hne (by omega) (by omega) (by omega)),
          show 224 + (24 * r.nPending + 16) = 24 * r.nPending + 240 by omega, MachineState.getMem_setMem_eq]
  · simp only [pushMem, Gen.Layouts.Sponge.n_pending, Model.push_nPending, ofNat_succ]
    exact MachineState.getMem_setMem_eq
  · simp only [Gen.Layouts.Sponge.ground, Model.push_ground]
    cases hr : r.ground with
    | none =>
      rw [hr] at hg
      simp only [OptionEAt, Gen.Layouts.OptionE.tagOffset, Gen.Layouts.OptionE.None.tag] at hg ⊢
      rw [add, get (by omega) (by omega) (by omega) (by omega) (by omega), ← add]; exact hg
    | some e' =>
      rw [hr] at hg
      simp only [OptionEAt, EAt, Gen.Layouts.OptionE.tagOffset, Gen.Layouts.OptionE.Some.f0,
        Gen.Layouts.OptionE.Some.tag, Gen.Layouts.E.c0, Gen.Layouts.E.c1] at hg ⊢
      refine ⟨?_, ?_, ?_⟩
      · rw [add, get (by omega) (by omega) (by omega) (by omega) (by omega), ← add]; exact hg.1
      · rw [add, add, get (by omega) (by omega) (by omega) (by omega) (by omega), ← add, ← add]; exact hg.2.1
      · rw [add, add, get (by omega) (by omega) (by omega) (by omega) (by omega), ← add, ← add]; exact hg.2.2

/-- **A sponge whose ground challenge changed**: every word past the ground kept, the new ground in place. -/
theorem _root_.Rv64mc.Spec.Transcript.SpongeAt.setGround {B M : MachineState} {a : Word} {r : Model.SpongeRust}
    (h : SpongeAt B a r)
    (hk : ∀ k, 24 ≤ k → k < 328 → M.getMem (a + BitVec.ofNat 64 k) = B.getMem (a + BitVec.ofNat 64 k))
    {g : Option LeanVM.Parameters.E} (hg : OptionEAt M (a + BitVec.ofNat 64 Gen.Layouts.Sponge.ground) g) :
    SpongeAt M a { r with ground := g } := by
  obtain ⟨hal, hi, hst, hp, hn, -⟩ := h
  have add : ∀ j k, a + BitVec.ofNat 64 j + BitVec.ofNat 64 k = a + BitVec.ofNat 64 (j + k) :=
    fun _ _ => add_ofNat_lit
  simp only [PendingAt, EAt, pendingSlot, pendingTag, Gen.Layouts.Sponge.state, Gen.Layouts.Sponge.pending,
    Gen.Layouts.Sponge.n_pending, Gen.Layouts.E.c0, Gen.Layouts.E.c1, Gen.Layouts.E.byteSize] at hst hp hn
  refine ⟨hal, hi, ⟨hst.1, fun k hk' => ?_⟩, fun k hk' => ?_, ?_, hg⟩
  · have := hi.1; simp only [Gen.Layouts.Sponge.state] at hk' ⊢; rw [add, hk _ (by omega) (by omega), ← add]
    exact hst.2 k hk'
  · have hk4 : k < 4 := by have := hi.2.2; simp at hk'; omega
    obtain ⟨⟨h0, h1⟩, h2⟩ := hp k hk'
    simp only [EAt, pendingSlot, pendingTag, Gen.Layouts.Sponge.pending, Gen.Layouts.Sponge.n_pending, Gen.Layouts.E.c0,
      Gen.Layouts.E.c1, Gen.Layouts.E.byteSize]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [add, add, hk _ (by omega) (by omega), ← add, ← add]; exact h0
    · rw [add, add, hk _ (by omega) (by omega), ← add, ← add]; exact h1
    · rw [add, hk _ (by omega) (by omega), ← add]; exact h2
  · simp only [Gen.Layouts.Sponge.n_pending]; rw [hk _ (by decide) (by decide)]; exact hn

/-- **The ground challenge taken**: its tag cleared. -/
theorem _root_.Rv64mc.Spec.Transcript.SpongeAt.clearGround {B : MachineState} {a : Word} {r : Model.SpongeRust}
    (h : SpongeAt B a r) (ha : a.toNat + 328 < 2 ^ 64) :
    SpongeAt (B.setMem a 0#64) a { r with ground := none } :=
  h.setGround (fun k hk hk' => MachineState.getMem_setMem_ne (ne_add_self (n := 328) ha (by omega) hk').symm)
    (by simp [OptionEAt])

end Rv64mc.Proof.Transcript
