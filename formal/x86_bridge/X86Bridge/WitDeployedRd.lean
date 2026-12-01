module

public import X86Bridge.EndDecode

/-!
# The decoded input's size

The decoder reads at least 64 bytes per signer and per claim, so a decoded input's signers and claims are at most
a 64th of its bytes (`decodeW_total`).
-/

@[expose] public section

namespace X86Bridge.Wit

open X86.Pilot.FvPModel

theorem run_bind' {α β : Type} {x : Rd α} {f : α → Rd β} {s : List UInt8} {b : β} {r : List UInt8} :
    (x >>= f).run s = some (b, r) ↔ ∃ a s', x.run s = some (a, s') ∧ (f a).run s' = some (b, r) := by
  rw [StateT.run_bind]
  constructor
  · intro h
    obtain ⟨⟨a, s'⟩, h1, h2⟩ := Option.bind_eq_some_iff.mp h
    exact ⟨a, s', h1, h2⟩
  · rintro ⟨a, s', h1, h2⟩
    exact Option.bind_eq_some_iff.mpr ⟨(a, s'), h1, h2⟩

theorem run_pure' {α : Type} {a b : α} {s r : List UInt8} : (pure a : Rd α).run s = some (b, r) ↔ a = b ∧ s = r := by
  show some (a, s) = some (b, r) ↔ _
  simp

/-- A read never leaves more bytes than it found. -/
def Mono {α : Type} (m : Rd α) : Prop := ∀ r a r', m.run r = some (a, r') → r'.length ≤ r.length

theorem Mono.pure {α : Type} (a : α) : Mono (pure a : Rd α) := fun r b r' h => by
  obtain ⟨-, rfl⟩ := run_pure'.mp h
  exact le_rfl

theorem Mono.bind {α β : Type} {m : Rd α} {f : α → Rd β} (hm : Mono m) (hf : ∀ a, Mono (f a)) : Mono (m >>= f) :=
  fun r b r' h => by
    obtain ⟨a, s, h1, h2⟩ := run_bind'.mp h
    exact le_trans (hf a _ _ _ h2) (hm _ _ _ h1)

theorem takeR_run {n : ℕ} {r b r' : List UInt8} (h : (takeR n).run r = some (b, r')) :
    b.length = n ∧ n + r'.length = r.length := by
  have h : (if n ≤ r.length then some (r.take n, r.drop n) else none) = some (b, r') := h
  by_cases hn : n ≤ r.length
  · simp only [hn, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp only [List.length_take, List.length_drop]
    omega
  · simp [hn] at h

theorem mono_takeR (n : ℕ) : Mono (takeR n) := fun r b r' h => by
  have := (takeR_run h).2
  omega

theorem mono_lenR : Mono lenR := by
  unfold lenR
  exact Mono.bind (mono_takeR 4) fun _ => Mono.pure _

theorem mono_wordR : Mono wordR := by
  unfold wordR
  exact Mono.bind (mono_takeR 8) fun _ => Mono.pure _

theorem mono_itemsR (N : ℕ) : Mono (itemsR N) := by
  unfold itemsR
  exact Mono.bind mono_lenR fun n => Mono.bind (mono_takeR _) fun _ => Mono.pure _

theorem mono_loopR {α : Type} {f : Rd α} (hf : Mono f) : ∀ (n : ℕ) (acc : List α), Mono (loopR f n acc)
  | 0, _ => Mono.pure _
  | n + 1, _ => Mono.bind hf fun _ => mono_loopR hf n _

theorem mono_pathW : Mono pathW := by
  unfold pathW
  exact Mono.bind mono_wordR fun _ => Mono.bind (mono_itemsR 8) fun _ => Mono.bind (mono_itemsR 32) fun _ =>
    Mono.pure _

theorem mono_openingsW : Mono openingsW := by
  unfold openingsW
  exact Mono.bind mono_lenR fun n => mono_loopR (Mono.bind mono_lenR fun m => mono_loopR mono_pathW m []) n []

theorem mono_proofW (vars : ℕ) : Mono (proofW vars) := by
  unfold proofW
  refine Mono.bind (mono_itemsR 16) fun _ => Mono.bind (mono_itemsR 16) fun _ => Mono.bind mono_openingsW fun _ => ?_
  intro r a r' h
  split at h
  · obtain ⟨-, rfl⟩ := run_pure'.mp h
    exact le_rfl
  · have e : (failR : Rd ProofW).run r = none := rfl
    rw [e] at h
    cases h

theorem chunks_length (N : ℕ) : ∀ (n : ℕ) (bs : List UInt8), (chunks N n bs).length = n
  | 0, _ => rfl
  | n + 1, bs => by simp [chunks, chunks_length N n]

/-- A claim list's pairs: `64` bytes each, with the count's eight. -/
theorem decodeClaimsW_size {bytes : List UInt8} {l : List (List UInt8 × List UInt8)} {rest : List UInt8}
    (h : decodeClaimsW bytes = some (l, rest)) : 64 * l.length + rest.length ≤ bytes.length := by
  unfold decodeClaimsW at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨c, r1⟩, h1, h⟩ := h
  split at h
  · simp only [Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨p, r2⟩, h2, h⟩ := h
    obtain ⟨rfl, rfl⟩ := h
    have a1 := takeR_run (r := bytes) h1
    have a2 := takeR_run h2
    simp only [List.length_map, chunks_length]
    omega
  · exact absurd h (by simp)

theorem claimsFromBytesW_size {bytes : List UInt8} {c : ClaimsW} (h : claimsFromBytesW bytes = some c) :
    64 * (c.xmss.length + c.sphincs.length) ≤ bytes.length := by
  unfold claimsFromBytesW at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨⟨x, r1⟩, h1, ⟨s, r2⟩, h2, d, h3, rfl⟩ := h
  have a1 : 64 * x.length + r1.length ≤ bytes.length := decodeClaimsW_size h1
  have a2 : 64 * s.length + r2.length ≤ r1.length := decodeClaimsW_size h2
  simp only []
  omega

/-- A child's claims, in the bytes it consumes. -/
theorem childW_size {vars : ℕ} {r : List UInt8} {x : ClaimsW × ProofW} {r' : List UInt8}
    (h : (childW vars).run r = some (x, r')) : 64 * (x.1.xmss.length + x.1.sphincs.length) + r'.length ≤ r.length := by
  unfold childW at h
  obtain ⟨b, s1, h1, h⟩ := run_bind'.mp h
  have hb : (bytesR.run r = some (b, s1)) := h1
  unfold bytesR at hb
  obtain ⟨n, s0, hn, hb⟩ := run_bind'.mp hb
  have a1 := takeR_run hb
  have a0 := mono_lenR r n s0 hn
  have a00 := takeR_run (r := s0) hb
  cases hc : claimsFromBytesW b with
  | none => simp [hc] at h
  | some cl =>
    simp only [hc] at h
    obtain ⟨p, s2, h2, h⟩ := run_bind'.mp h
    obtain ⟨rfl, rfl⟩ := run_pure'.mp h
    have a2 := mono_proofW vars _ _ _ h2
    have a3 := claimsFromBytesW_size hc
    have a4 := mono_lenR r n s0 hn
    simp only []
    omega


/-- A loop's weight: the sum of its items' weights, over the bytes consumed. -/
theorem loopR_weight {α : Type} {f : Rd α} (w : α → ℕ)
    (hf : ∀ r a r', f.run r = some (a, r') → w a + r'.length ≤ r.length) :
    ∀ (n : ℕ) (acc : List α) (r : List UInt8) (xs : List α) (r' : List UInt8),
      (loopR f n acc).run r = some (xs, r') → (xs.map w).sum + r'.length ≤ r.length + (acc.map w).sum
  | 0, acc, r, xs, r', h => by
    unfold loopR at h
    obtain ⟨rfl, rfl⟩ := run_pure'.mp h
    omega
  | n + 1, acc, r, xs, r', h => by
    unfold loopR at h
    obtain ⟨a, s, h1, h2⟩ := run_bind'.mp h
    have e1 := hf _ _ _ h1
    have e2 := loopR_weight w hf n _ s xs r' h2
    simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons, List.map_nil, List.sum_nil] at e2
    omega

theorem signerW_size (sigLen : ℕ) {r : List UInt8} {x : List UInt8 × List UInt8 × List UInt8} {r' : List UInt8}
    (h : (signerW sigLen).run r = some (x, r')) : 64 + r'.length ≤ r.length := by
  unfold signerW at h
  obtain ⟨a, s1, h1, h⟩ := run_bind'.mp h
  obtain ⟨b, s2, h2, h⟩ := run_bind'.mp h
  obtain ⟨c, s3, h3, h⟩ := run_bind'.mp h
  obtain ⟨-, rfl⟩ := run_pure'.mp h
  have := takeR_run h1
  have := takeR_run h2
  have := takeR_run h3
  omega

theorem signersW_size (sigLen : ℕ) {r : List UInt8} {l : List (List UInt8 × List UInt8 × List UInt8)}
    {r' : List UInt8} (h : (signersW sigLen).run r = some (l, r')) : 64 * l.length + r'.length ≤ r.length := by
  unfold signersW at h
  obtain ⟨n, s, h1, h⟩ := run_bind'.mp h
  have := loopR_weight (fun _ => 64) (fun _ _ _ => signerW_size sigLen) n [] s l r' h
  simp only [List.map_const', List.sum_replicate, smul_eq_mul, List.length_nil] at this
  have a := mono_lenR r n s h1
  omega

/-- **The decoded input's signers and claims are at most a 64th of its bytes.** -/
theorem decodeW_total {vars : ℕ} {input : List UInt8} {i : InputW} (h : decodeW vars input = some i) :
    64 * (i.xmss.length + i.sphincs.length + (i.children.map fun c => c.1.xmss.length + c.1.sphincs.length).sum) ≤
      input.length := by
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
      unfold inputW at h0
      obtain ⟨a1, s1, h1, h0⟩ := run_bind'.mp h0
      obtain ⟨a2, s2, h2, h0⟩ := run_bind'.mp h0
      obtain ⟨a3, s3, h3, h0⟩ := run_bind'.mp h0
      obtain ⟨a4, s4, h4, h0⟩ := run_bind'.mp h0
      obtain ⟨rfl, hs⟩ := run_pure'.mp h0
      have e1 := (takeR_run h1).2
      have e3 := signersW_size _ h3
      have e4 := signersW_size _ h4
      unfold childrenW at h2
      obtain ⟨n, t, hn, h2⟩ := run_bind'.mp h2
      have e2 := loopR_weight (fun c : ClaimsW × ProofW => 64 * (c.1.xmss.length + c.1.sphincs.length))
        (fun _ _ _ => childW_size) n [] t a2 s2 h2
      simp only [List.map_nil, List.sum_nil] at e2
      have e5 := mono_lenR _ _ _ hn
      have e6 : ((a2.map fun c : ClaimsW × ProofW => 64 * (c.1.xmss.length + c.1.sphincs.length)).sum) =
          64 * (a2.map fun c => c.1.xmss.length + c.1.sphincs.length).sum := by
        rw [List.sum_map_mul_left]
      have e7 : s4.length = 0 := by rw [hs]; rfl
      show 64 * (a3.length + a4.length + (a2.map fun c => c.1.xmss.length + c.1.sphincs.length).sum) ≤ _
      omega

end X86Bridge.Wit

end
