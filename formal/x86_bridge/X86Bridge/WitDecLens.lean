module

public import X86Bridge.EndDecode

/-!
# The decoded input's byte lengths

A decoded signer's key and message are 32 bytes and its signature `2404` (leanXMSS) or `7740` (leanSPHINCS) bytes, and
a child's claims are 32-byte keys and messages (`decode_claims` cuts `count * 64` bytes into 64-byte pairs), and every
Merkle sibling of a child's proof is 32 bytes (`items::<32>`, `ProofSibs`).
-/

@[expose] public section

namespace X86Bridge.Decode

theorem bindO_iff {α β : Type} {x : Option α} {f : α → Option β} {b : β} :
    (x >>= f) = some b ↔ ∃ a, x = some a ∧ f a = some b := Option.bind_eq_some_iff

theorem takeW_len {n : ℕ} {r b r' : List UInt8} (h : (takeW n).run r = some (b, r')) : b.length = n := by
  have h : (if n ≤ r.length then some (r.take n, r.drop n) else none) = some (b, r') := h
  by_cases hn : n ≤ r.length
  · simp only [hn, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1]
    simp only [List.length_take]
    omega
  · simp [hn] at h

theorem takeW_rest {n : ℕ} {r b r' : List UInt8} (h : (takeW n).run r = some (b, r')) : n ≤ r.length := by
  have h : (if n ≤ r.length then some (r.take n, r.drop n) else none) = some (b, r') := h
  by_contra hn
  simp [hn] at h

theorem loopW_forall {α : Type} (P : α → Prop) (f : RdW α) (hf : ∀ r x r', f.run r = some (x, r') → P x) :
    ∀ (n : ℕ) (acc : List α) (r : List UInt8) (l : List α) (r' : List UInt8),
      (loopW f n acc).run r = some (l, r') → (∀ x ∈ acc, P x) → ∀ x ∈ l, P x
  | 0, acc, r, l, r', h, ha => by
    simp only [loopW, StateT.run_pure, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1]
    exact ha
  | n + 1, acc, r, l, r', h, ha => by
    simp only [loopW, StateT.run_bind, bindO_iff] at h
    obtain ⟨p, hf1, h⟩ := h
    exact loopW_forall P f hf n _ _ l r' h (fun x hx => by
      rcases List.mem_append.mp hx with hx | hx
      · exact ha x hx
      · rw [List.mem_singleton.mp hx]
        exact hf r p.1 p.2 hf1)

/-- A signer's key and message are 32 bytes and its signature `sigLen`. -/
def SigLens (sigLen : ℕ) (s : List UInt8 × List UInt8 × List UInt8) : Prop :=
  s.1.length = 32 ∧ s.2.1.length = 32 ∧ s.2.2.length = sigLen

theorem signerW_lens (sigLen : ℕ) {r : List UInt8} {x : List UInt8 × List UInt8 × List UInt8} {r' : List UInt8}
    (h : (signerW sigLen).run r = some (x, r')) : SigLens sigLen x := by
  simp only [signerW, StateT.run_bind, bindO_iff, StateT.run_pure, Option.pure_def,
    Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨p1, h1, p2, h2, p3, h3, h⟩ := h
  rw [← h.1]
  exact ⟨takeW_len h1, takeW_len h2, takeW_len h3⟩

theorem signersW_lens (sigLen : ℕ) {r : List UInt8} {l : List (List UInt8 × List UInt8 × List UInt8)}
    {r' : List UInt8} (h : (signersW sigLen).run r = some (l, r')) : ∀ x ∈ l, SigLens sigLen x := by
  simp only [signersW, StateT.run_bind, bindO_iff] at h
  obtain ⟨p1, h1, h⟩ := h
  exact loopW_forall (SigLens sigLen) (signerW sigLen) (fun _ _ _ => signerW_lens sigLen) _ [] _ l r' h
    (fun x hx => absurd hx List.not_mem_nil)

/-- A claim's key and message are 32 bytes. -/
def ClLens (c : List UInt8 × List UInt8) : Prop := c.1.length = 32 ∧ c.2.length = 32

theorem decodeClaimsW_lens {b : List UInt8} {l : List (List UInt8 × List UInt8)} {r : List UInt8}
    (h : decodeClaimsW b = some (l, r)) : ∀ c ∈ l, ClLens c := by
  unfold decodeClaimsW at h
  simp only [bindO_iff] at h
  obtain ⟨p1, h1, h⟩ := h
  split at h
  · simp only [bindO_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨p2, h2, h⟩ := h
    rw [← h.1]
    intro c hc'
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hc'
    have hl := chunksW_length 64 _ p2.1 (by rw [takeW_len h2]) p hp
    exact ⟨by simp [hl], by simp [hl]⟩
  · exact absurd h (by simp)

theorem claimsFromBytesW_lens {b : List UInt8} {c : ClaimsW} (h : claimsFromBytesW b = some c) :
    (∀ x ∈ c.xmss, ClLens x) ∧ ∀ x ∈ c.sphincs, ClLens x := by
  unfold claimsFromBytesW at h
  simp only [bindO_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨p1, h1, p2, h2, da, h3, h⟩ := h
  rw [← h]
  exact ⟨decodeClaimsW_lens h1, decodeClaimsW_lens h2⟩

/-- Every claim of every child is 32 bytes and 32 bytes. -/
theorem childW_lens {vars : ℕ} {r : List UInt8} {x : ClaimsW × ProofW} {r' : List UInt8}
    (h : (childW vars).run r = some (x, r')) : (∀ c ∈ x.1.xmss, ClLens c) ∧ ∀ c ∈ x.1.sphincs, ClLens c := by
  simp only [childW, StateT.run_bind, bindO_iff] at h
  obtain ⟨p1, h1, h⟩ := h
  cases h2 : claimsFromBytesW p1.1 with
  | none => simp [h2] at h
  | some cl =>
    cases h3 : (proofW vars).run p1.2 with
    | none => simp [h2, h3] at h
    | some p3 =>
      simp [h2, h3] at h
      rw [← h.1]
      exact claimsFromBytesW_lens h2

/-- `items::<N>()`'s chunks are `N` bytes each. -/
theorem itemsW_lens {N : ℕ} {r : List UInt8} {l : List (List UInt8)} {r' : List UInt8}
    (h : (itemsW N).run r = some (l, r')) : ∀ c ∈ l, c.length = N := by
  simp only [itemsW, StateT.run_bind, bindO_iff, StateT.run_pure, Option.pure_def, Option.some.injEq,
    Prod.mk.injEq] at h
  obtain ⟨p1, _, p2, h2, h⟩ := h
  rw [← h.1]
  exact chunksW_length N p1.1 p2.1 (takeW_len h2)

/-- **Every Merkle sibling of a proof is 32 bytes.** -/
def ProofSibs (p : ProofW) : Prop := ∀ ph ∈ p.openings, ∀ q ∈ ph, ∀ s ∈ q.siblings, s.length = 32

theorem pathW_sibs {r : List UInt8} {q : PathW} {r' : List UInt8} (h : pathW.run r = some (q, r')) :
    ∀ s ∈ q.siblings, s.length = 32 := by
  simp only [pathW, StateT.run_bind, bindO_iff, StateT.run_pure, Option.pure_def, Option.some.injEq,
    Prod.mk.injEq] at h
  obtain ⟨_, -, _, -, p3, h3, h⟩ := h
  rw [← h.1]
  exact itemsW_lens h3

theorem openingsW_sibs {r : List UInt8} {l : List (List PathW)} {r' : List UInt8}
    (h : openingsW.run r = some (l, r')) : ∀ ph ∈ l, ∀ q ∈ ph, ∀ s ∈ q.siblings, s.length = 32 := by
  simp only [openingsW, StateT.run_bind, bindO_iff] at h
  obtain ⟨p1, -, h⟩ := h
  refine loopW_forall (fun ph => ∀ q ∈ ph, ∀ s ∈ q.siblings, s.length = 32) _ (fun r0 x r0' hx => ?_)
    _ [] _ l r' h (fun x hx => absurd hx List.not_mem_nil)
  simp only [StateT.run_bind, bindO_iff] at hx
  obtain ⟨p2, -, hx⟩ := hx
  exact loopW_forall (fun q => ∀ s ∈ q.siblings, s.length = 32) pathW (fun _ _ _ hq => pathW_sibs hq) _ [] _ x r0'
    hx (fun x hx => absurd hx List.not_mem_nil)

theorem proofW_sibs {vars : ℕ} {r : List UInt8} {p : ProofW} {r' : List UInt8}
    (h : (proofW vars).run r = some (p, r')) : ProofSibs p := by
  simp only [proofW, StateT.run_bind, bindO_iff] at h
  obtain ⟨_, -, _, -, p3, h3, h⟩ := h
  split at h
  · simp only [StateT.run_pure, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1]
    exact openingsW_sibs h3
  · exact absurd h (by simp)

theorem childW_sibs {vars : ℕ} {r : List UInt8} {x : ClaimsW × ProofW} {r' : List UInt8}
    (h : (childW vars).run r = some (x, r')) : ProofSibs x.2 := by
  simp only [childW, StateT.run_bind, bindO_iff] at h
  obtain ⟨p1, h1, h⟩ := h
  cases h2 : claimsFromBytesW p1.1 with
  | none => simp [h2] at h
  | some cl =>
    cases h3 : (proofW vars).run p1.2 with
    | none => simp [h2, h3] at h
    | some p3 =>
      simp [h2, h3] at h
      rw [← h.1]
      exact proofW_sibs h3

/-- **The decoded input's lengths.** -/
structure DecLens (i : InputW) : Prop where
  xmss : ∀ s ∈ i.xmss, SigLens 2404 s
  sphincs : ∀ s ∈ i.sphincs, SigLens 7740 s
  childX : ∀ c ∈ i.children, ∀ p ∈ c.1.xmss, ClLens p
  childS : ∀ c ∈ i.children, ∀ p ∈ c.1.sphincs, ClLens p
  childP : ∀ c ∈ i.children, ProofSibs c.2

theorem decodeW_lens {vars : ℕ} {input : List UInt8} {i : InputW} (h : decodeW vars input = some i) : DecLens i := by
  unfold decodeW at h
  cases h0 : (inputW vars).run input with
  | none => simp [h0] at h
  | some p =>
    obtain ⟨d, rest⟩ := p
    cases rest with
    | cons _ _ => simp [h0] at h
    | nil =>
      simp only [h0, Option.some.injEq] at h
      subst h
      simp only [inputW, StateT.run_bind, bindO_iff, StateT.run_pure, Option.pure_def, Option.some.injEq,
        Prod.mk.injEq] at h0
      obtain ⟨a1, -, a2, h2, a3, h3, a4, h4, h⟩ := h0
      rw [← h.1]
      refine ⟨signersW_lens _ h3, signersW_lens _ h4, fun c hc => ?_, fun c hc => ?_, fun c hc => ?_⟩
      · simp only [childrenW, StateT.run_bind, bindO_iff] at h2
        obtain ⟨q1, -, h2⟩ := h2
        exact (loopW_forall (fun x => (∀ c ∈ x.1.xmss, ClLens c) ∧ ∀ c ∈ x.1.sphincs, ClLens c) (childW vars)
          (fun _ _ _ => childW_lens) _ [] _ _ _ h2 (fun x hx => absurd hx List.not_mem_nil) c hc).1
      · simp only [childrenW, StateT.run_bind, bindO_iff] at h2
        obtain ⟨q1, -, h2⟩ := h2
        exact (loopW_forall (fun x => (∀ c ∈ x.1.xmss, ClLens c) ∧ ∀ c ∈ x.1.sphincs, ClLens c) (childW vars)
          (fun _ _ _ => childW_lens) _ [] _ _ _ h2 (fun x hx => absurd hx List.not_mem_nil) c hc).2
      · simp only [childrenW, StateT.run_bind, bindO_iff] at h2
        obtain ⟨q1, -, h2⟩ := h2
        exact loopW_forall (fun x => ProofSibs x.2) (childW vars) (fun _ _ _ => childW_sibs) _ [] _ _ _ h2
          (fun x hx => absurd hx List.not_mem_nil) c hc

end X86Bridge.Decode

end
