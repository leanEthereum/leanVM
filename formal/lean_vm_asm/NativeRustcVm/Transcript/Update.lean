module

public import NativeRustcVm.Transcript.Frame

/-!
# The transcript's state after a change of one of its parts

A memory that agrees with another on an area but at offsets `W` (`Agree`, from `SameOutside` by
`agree_of_sameOutside`) keeps the bytes there (`bytesAt_agree`), the proof's bytes in an area
nothing writes (`bytesAt_agree_area`, `SliceAt.agree`) and the parts of a sponge or a `TState`
that `W` avoids. The representations after a change: the sponge's lanes (`SpongeAt.with_state`),
its queue (`with_pending`), its ground challenge (`with_ground`); the `TState`'s sponge
(`TStateAt.with_sponge`), the proof's bytes between the cursors (`with_proof`), a root pushed
(`with_root`); nothing (`SpongeAt.frame`, `TStateAt.frame`).
-/

namespace NativeRustcVm.Transcript

open NativeVm NativeVm.Model LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Semantics

@[expose] public section

/-- `d'` agrees with `d` on the `N` bytes from `b` but at the offsets `W`. -/
def Agree (d d' : Mem 64) (b : BitVec 64) (N : Nat) (W : Nat → Prop) : Prop :=
  ∀ j < N, ¬ W j → d'.get? (off b j) = d.get? (off b j)

end

public section

variable {d d' : Mem 64}

theorem agree_of_sameOutside {b : BitVec 64} {N : Nat} {W : Nat → Prop} {R : BitVec 64 → Prop}
    (hN : NoWrap b N) (hR : ∀ q, R q → ¬ InRange b N q)
    (hs : SameOutside d d' (fun q ↦ Touch b N W q ∨ R q)) : Agree d d' b N W := by
  intro j hj hW
  refine hs _ ?_
  have hN' := hN
  unfold NoWrap at hN'
  rintro (⟨i, hi, hWi, hq⟩ | hq)
  · have e : j = i := off_inj hN hi hj hq
    exact hW (e ▸ hWi)
  · exact hR _ hq (inRange_off_self hj (by omega))

/-- An area apart from the one changed agrees everywhere. -/
theorem agree_of_apart {b a : BitVec 64} {N n : Nat} {W : Nat → Prop} {R : BitVec 64 → Prop}
    (hN : NoWrap b N) (hn : NoWrap a n) (hA : Apart b N a n) (hR : ∀ q, R q → ¬ InRange a n q)
    (hs : SameOutside d d' (fun q ↦ Touch b N W q ∨ R q)) : Agree d d' a n (fun _ ↦ False) := by
  intro j hj _
  refine hs _ ?_
  have hn' := hn
  unfold NoWrap at hn'
  have hin : InRange a n (off a j) := inRange_off_self hj (by omega)
  rintro (⟨i, hi, -, hq⟩ | hq)
  · have hN' := hN
    unfold NoWrap at hN'
    exact not_inRange_of_apart hA hN hn (hq ▸ inRange_off_self hi (by omega)) hin
  · exact hR _ hq hin

theorem Agree.mono {b : BitVec 64} {N : Nat} {W W' : Nat → Prop} (h : Agree d d' b N W)
    (hW : ∀ j, W j → W' j) : Agree d d' b N W' :=
  fun j hj hw ↦ h j hj fun h' ↦ hw (hW j h')

theorem bytesAt_agree {b : BitVec 64} {N : Nat} {W : Nat → Prop} (h : Agree d d' b N W)
    {o : Nat} {bs : List UInt8} (hle : o + bs.length ≤ N) (hW : ∀ i < bs.length, ¬ W (o + i))
    (hb : BytesAt d (off b o) bs) : BytesAt d' (off b o) bs :=
  bytesAt_congr hb fun i hi ↦ by rw [off_add]; exact h _ (by omega) (hW i hi)

section agree
variable {b : BitVec 64} {N : Nat} {W : Nat → Prop} (h : Agree d d' b N W)
include h

theorem wordAt_agree {o : Nat} {w : UInt64} (hle : o + 8 ≤ N) (hW : ∀ i < 8, ¬ W (o + i))
    (hb : WordAt d (off b o) w) : WordAt d' (off b o) w :=
  bytesAt_agree h hle hW hb

theorem ewAt_agree {o : Nat} {x : EW} (hle : o + 24 ≤ N) (hW : ∀ i < 24, ¬ W (o + i))
    (hb : EWAt d (off b o) x) : EWAt d' (off b o) x :=
  bytesAt_agree h hle hW hb

theorem wordsAt_agree {o : Nat} {ws : List UInt64} (hle : o + 8 * ws.length ≤ N)
    (hW : ∀ i < 8 * ws.length, ¬ W (o + i)) (hb : WordsAt d (off b o) ws) :
    WordsAt d' (off b o) ws :=
  bytesAt_agree h (by rw [length_flatMap_wordBytes]; omega)
    (fun i hi ↦ hW i (by rw [length_flatMap_wordBytes] at hi; omega)) hb

theorem optEWAt_agree {o : Nat} {g : Option EW} (hle : o + 32 ≤ N)
    (hW : ∀ i < 32, ¬ W (o + i)) (hb : OptEWAt d (off b o) g) : OptEWAt d' (off b o) g := by
  cases g with
  | none => exact wordAt_agree h (by omega) (fun i hi ↦ hW i (by omega)) hb
  | some c =>
    refine ⟨wordAt_agree h (by omega) (fun i hi ↦ hW i (by omega)) hb.1, ?_⟩
    have := hb.2
    rw [off_off] at this ⊢
    exact ewAt_agree h (by omega) (fun i hi ↦ by
      have := hW (8 + i) (by omega); rwa [← Nat.add_assoc] at this) this

end agree

/-! ## The proof's bytes -/

/-- Bytes in the area `a`, which agrees everywhere, are kept. -/
theorem bytesAt_agree_area {a : Region} (hA : Agree d d' a.addr a.size (fun _ ↦ False))
    {q : BitVec 64} {bs : List UInt8} (hin : InArea a q bs.length) (hb : BytesAt d q bs) :
    BytesAt d' q bs := by
  rcases Nat.eq_zero_or_pos bs.length with h0 | hpos
  · intro i hi
    omega
  · obtain ⟨h1, h2⟩ := hin hpos
    have hq : q = off a.addr (q.toNat - a.addr.toNat) := by
      apply BitVec.eq_of_toNat_eq
      rw [off, BitVec.toNat_add, BitVec.toNat_ofNat]
      have := q.isLt
      omega
    rw [hq] at hb ⊢
    exact bytesAt_agree hA (by omega) (fun _ _ ↦ id) hb

/-- The slice at offset `o` of the `N` bytes from `b` is kept where the memory agrees there but
at `W`, and everywhere on the proof area. -/
theorem SliceAt.agree {b : BitVec 64} {N : Nat} {W : Nat → Prop} {a : Region} {o : Nat}
    {bs : List UInt8} (hB : Agree d d' b N W) (hA : Agree d d' a.addr a.size (fun _ ↦ False))
    (hle : o + 16 ≤ N) (hW : ∀ i < 16, ¬ W (o + i)) (h : SliceAt d (off b o) a bs) :
    SliceAt d' (off b o) a bs := by
  obtain ⟨q, hq0, hp, hl, hb, hin⟩ := h
  refine ⟨q, hq0, wordAt_agree hB (by omega) (fun i hi ↦ hW i (by omega)) hp, ?_,
    bytesAt_agree_area hA hin hb, hin⟩
  rw [off_off] at hl ⊢
  exact wordAt_agree hB (by omega) (fun i hi ↦ by
    have := hW (8 + i) (by omega); rwa [← Nat.add_assoc] at this) hl

/-! ## The sponge -/

section sponge
variable {p : BitVec 64} {sp : SpongeW}

theorem pendingAt_agree {N : Nat} {W : Nat → Prop} (hA : Agree d d' p N W) {o : Nat}
    {x : EW × UInt64} (hle : o + 32 ≤ N) (hW : ∀ i < 32, ¬ W (o + i))
    (h : PendingAt d (off p o) x) : PendingAt d' (off p o) x := by
  refine ⟨ewAt_agree hA (by omega) (fun i hi ↦ hW i (by omega)) h.1, ?_⟩
  have := h.2
  rw [off_off] at this ⊢
  exact wordAt_agree hA (by omega) (fun i hi ↦ by
    have := hW (24 + i) (by omega); rwa [← Nat.add_assoc] at this) this

/-- The sponge kept where the memory agrees with the old one on its 368 bytes. -/
theorem SpongeAt.agree {N : Nat} {W : Nat → Prop} (h : SpongeAt d p sp) (hA : Agree d d' p N W)
    (hN : spongeBytes ≤ N) (hW : ∀ j < spongeBytes, ¬ W j) : SpongeAt d' p sp := by
  unfold spongeBytes at hN hW
  have hle := h.pending_le
  unfold rateScalars at hle
  refine ⟨?_, h.pending_le, ?_, fun i hi ↦ ?_, ?_⟩
  · have := h.state
    rw [← off_zero p] at this ⊢
    exact wordsAt_agree hA (by simp; omega) (fun i hi ↦ hW _ (by simp at hi; omega)) this
  · exact wordAt_agree hA (by omega) (fun i hi ↦ hW _ (by omega)) h.n_pending
  · exact pendingAt_agree hA (by omega) (fun j hj ↦ hW _ (by omega)) (h.pending i hi)
  · exact optEWAt_agree hA (by omega) (fun i hi ↦ hW _ (by omega)) h.ground

theorem SpongeAt.frame {R : BitVec 64 → Prop} (h : SpongeAt d p sp) (hN : NoWrap p spongeBytes)
    (hR : ∀ q, R q → ¬ InRange p spongeBytes q) (hs : SameOutside d d' R) : SpongeAt d' p sp :=
  h.agree (agree_of_sameOutside (W := fun _ ↦ False) hN hR
    (SameOutside.mono hs fun _ hq ↦ Or.inr hq)) le_rfl (fun _ _ ↦ id)

/-- **The lanes changed.** -/
theorem SpongeAt.with_state (h : SpongeAt d p sp) (hA : Agree d d' p spongeBytes (· < 200))
    {st : KeccakState} (hst : WordsAt d' p st.toList) : SpongeAt d' p { sp with state := st } := by
  unfold spongeBytes at hA
  have hle := h.pending_le
  unfold rateScalars at hle
  refine ⟨hst, h.pending_le, ?_, fun i hi ↦ ?_, ?_⟩
  · exact wordAt_agree hA (by omega) (fun i hi ↦ by omega) h.n_pending
  · have hi' : i < sp.pending.size := hi
    exact pendingAt_agree hA (by omega) (fun j hj ↦ by omega) (h.pending i hi)
  · exact optEWAt_agree hA (by omega) (fun i hi ↦ by omega) h.ground

/-- **The queue changed**: its slots and count. -/
theorem SpongeAt.with_pending (h : SpongeAt d p sp)
    (hA : Agree d d' p spongeBytes (fun j ↦ 200 ≤ j ∧ j < 336)) {pend : Array (EW × UInt64)}
    (hle : pend.size ≤ rateScalars) (hn : WordAt d' (off p 328) pend.size.toUInt64)
    (hp : ∀ i (h : i < pend.size), PendingAt d' (off p (200 + 32 * i)) pend[i]) :
    SpongeAt d' p { sp with pending := pend } := by
  unfold spongeBytes at hA
  refine ⟨?_, hle, hn, hp, ?_⟩
  · have := h.state
    rw [← off_zero p] at this ⊢
    exact wordsAt_agree hA (by simp) (fun i hi ↦ by simp at hi; omega) this
  · exact optEWAt_agree hA (by omega) (fun i hi ↦ by omega) h.ground

/-- **A scalar pushed** on a queue of `n < rateScalars`: its slot and the count written. -/
theorem SpongeAt.push (h : SpongeAt d p sp) (hlt : sp.pending.size < rateScalars)
    (hA : Agree d d' p spongeBytes (fun j ↦ (200 + 32 * sp.pending.size ≤ j ∧
      j < 232 + 32 * sp.pending.size) ∨ (328 ≤ j ∧ j < 336)))
    {x : EW × UInt64} (hn : WordAt d' (off p 328) (sp.pending.size + 1).toUInt64)
    (hx : PendingAt d' (off p (200 + 32 * sp.pending.size)) x) :
    SpongeAt d' p { sp with pending := sp.pending.push x } := by
  unfold rateScalars at hlt
  unfold spongeBytes at hA
  have hle : (sp.pending.push x).size ≤ rateScalars := by
    rw [Array.size_push]; unfold rateScalars; omega
  refine h.with_pending (hA.mono fun j hj ↦ by omega) hle
    (by rw [Array.size_push]; exact hn) fun i hi ↦ ?_
  simp only [Array.size_push] at hi
  by_cases hlt' : i < sp.pending.size
  · rw [Array.getElem_push_lt hlt']
    exact pendingAt_agree hA (by omega) (fun j hj ↦ by omega) (h.pending i hlt')
  · have : i = sp.pending.size := by omega
    subst this
    rw [Array.getElem_push_eq]
    exact hx

/-- **The ground challenge changed.** -/
theorem SpongeAt.with_ground (h : SpongeAt d p sp)
    (hA : Agree d d' p spongeBytes (fun j ↦ 336 ≤ j)) {g : Option EW}
    (hg : OptEWAt d' (off p 336) g) : SpongeAt d' p { sp with ground := g } := by
  unfold spongeBytes at hA
  have hle := h.pending_le
  unfold rateScalars at hle
  refine ⟨?_, h.pending_le, ?_, fun i hi ↦ ?_, hg⟩
  · have := h.state
    rw [← off_zero p] at this ⊢
    exact wordsAt_agree hA (by simp) (fun i hi ↦ by simp at hi; omega) this
  · exact wordAt_agree hA (by omega) (fun i hi ↦ by omega) h.n_pending
  · have hi' : i < sp.pending.size := hi
    exact pendingAt_agree hA (by omega) (fun j hj ↦ by omega) (h.pending i hi)

end sponge

/-! ## The `TState` -/

section tstate
variable {t : BitVec 64} {a : Region} {s : TState}

theorem rootAt_agree {N : Nat} {W : Nat → Prop} (hA : Agree d d' t N W) {o : Nat} {r : RootW}
    (hle : o + 56 ≤ N) (hW : ∀ i < 56, ¬ W (o + i)) (h : RootAt d (off t o) r) :
    RootAt d' (off t o) r := by
  obtain ⟨hh, hw, hr, hd, h1, h2, h3⟩ := h
  refine ⟨hh, hw, hr,
    wordsAt_agree hA (by simp; omega) (fun i hi ↦ hW i (by simp at hi; omega)) hd, ?_, ?_, ?_⟩
  · rw [off_off] at h1 ⊢
    exact wordAt_agree hA (by omega) (fun i hi ↦ by
      have := hW (32 + i) (by omega); rwa [← Nat.add_assoc] at this) h1
  · rw [off_off] at h2 ⊢
    exact wordAt_agree hA (by omega) (fun i hi ↦ by
      have := hW (40 + i) (by omega); rwa [← Nat.add_assoc] at this) h2
  · rw [off_off] at h3 ⊢
    exact wordAt_agree hA (by omega) (fun i hi ↦ by
      have := hW (48 + i) (by omega); rwa [← Nat.add_assoc] at this) h3

/-- The `TState` with its parts given anew, the footprint kept. -/
theorem TStateAt.agree (h : TStateAt d t a s) (hk : Keeps d d') {s' : TState}
    (hsp : SpongeAt d' t s'.sponge) (hp : SliceAt d' (off t 368) a s'.proof)
    (hrl : s'.roots.size ≤ maxRoots) (hnr : WordAt d' (off t 720) s'.roots.size.toUInt64)
    (hr : ∀ i (hi : i < s'.roots.size), RootAt d' (off t (384 + 56 * i)) s'.roots[i]) :
    TStateAt d' t a s' :=
  have hf := h.footprint
  ⟨⟨Region.Ok.keeps hf.1 hk, Region.Ok.keeps hf.2.1 hk, hf.2.2⟩, h.proof_end, hsp, hp, hrl, hnr,
    hr⟩

/-- The `TState`'s footprint: the memory agrees outside it. -/
theorem TStateAt.agrees {W : Nat → Prop} {R : BitVec 64 → Prop} (h : TStateAt d t a s)
    (hR : ∀ q, R q → ¬ InRange t tstateBytes q ∧ ¬ InRange a.addr a.size q)
    (hs : SameOutside d d' (fun q ↦ Touch t tstateBytes W q ∨ R q)) :
    Agree d d' t tstateBytes W ∧ Agree d d' a.addr a.size (fun _ ↦ False) :=
  ⟨agree_of_sameOutside h.footprint.1.2 (fun q hq ↦ (hR q hq).1) hs,
    agree_of_apart h.footprint.1.2 h.footprint.2.1.2 h.footprint.2.2 (fun q hq ↦ (hR q hq).2) hs⟩

/-- The roots kept where the memory agrees on the `TState` but at offsets `W` before them. -/
theorem TStateAt.roots_agree {W : Nat → Prop} (h : TStateAt d t a s)
    (hA : Agree d d' t tstateBytes W) (hW : ∀ j, W j → j < 384) :
    ∀ i (hi : i < s.roots.size), RootAt d' (off t (384 + 56 * i)) s.roots[i] := fun i hi ↦ by
  have := h.roots_le
  unfold maxRoots at this
  unfold tstateBytes at hA
  exact rootAt_agree hA (by omega) (fun j _ hw ↦ by have := hW _ hw; omega) (h.roots i hi)

/-- **The sponge changed.** -/
theorem TStateAt.with_sponge {R : BitVec 64 → Prop} (h : TStateAt d t a s) (hk : Keeps d d')
    (hR : ∀ q, R q → ¬ InRange t tstateBytes q ∧ ¬ InRange a.addr a.size q)
    (hs : SameOutside d d' (fun q ↦ Touch t tstateBytes (· < spongeBytes) q ∨ R q))
    {sp : SpongeW} (hsp : SpongeAt d' t sp) : TStateAt d' t a { s with sponge := sp } := by
  obtain ⟨hA, hD⟩ := h.agrees hR hs
  unfold spongeBytes at hA
  have hA' := hA
  unfold tstateBytes at hA'
  exact h.agree hk hsp (h.proof.agree hA' hD (by omega) (fun i hi ↦ by omega)) h.roots_le
    (wordAt_agree hA' (by omega) (fun i hi ↦ by omega) h.n_roots)
    (h.roots_agree hA fun j hj ↦ by omega)

/-- **The proof's bytes between the cursors changed** (`next_scalar`, `back`). -/
theorem TStateAt.with_proof {R : BitVec 64 → Prop} (h : TStateAt d t a s) (hk : Keeps d d')
    (hR : ∀ q, R q → ¬ InRange t tstateBytes q ∧ ¬ InRange a.addr a.size q)
    (hs : SameOutside d d' (fun q ↦ Touch t tstateBytes (fun j ↦ 368 ≤ j ∧ j < 384) q ∨ R q))
    {bs : List UInt8} (hp : SliceAt d' (off t 368) a bs) :
    TStateAt d' t a { s with proof := bs } := by
  obtain ⟨hA, -⟩ := h.agrees hR hs
  have hA' := hA
  unfold tstateBytes at hA'
  exact h.agree hk (h.sponge.agree hA' (by unfold spongeBytes; omega)
      (fun j hj ⟨h1, _⟩ ↦ by unfold spongeBytes at hj; omega)) hp h.roots_le
    (wordAt_agree hA' (by omega) (fun i hi ↦ by omega) h.n_roots)
    (h.roots_agree hA fun j hj ↦ hj.2)

/-- A front read can advance the proof slice and observe its value in the sponge together. -/
theorem TStateAt.with_sponge_proof {R : BitVec 64 → Prop} (h : TStateAt d t a s) (hk : Keeps d d')
    (hR : ∀ q, R q → ¬ InRange t tstateBytes q ∧ ¬ InRange a.addr a.size q)
    (hs : SameOutside d d' (fun q ↦ Touch t tstateBytes (· < 384) q ∨ R q))
    {sp : SpongeW} {bs : List UInt8} (hsp : SpongeAt d' t sp) (hp : SliceAt d' (off t 368) a bs) :
    TStateAt d' t a { s with sponge := sp, proof := bs } := by
  obtain ⟨hA, _⟩ := h.agrees hR hs
  have hA' := hA
  unfold tstateBytes at hA'
  exact h.agree hk hsp hp h.roots_le
    (wordAt_agree hA' (by omega) (fun i hi ↦ by omega) h.n_roots) (h.roots_agree hA fun _ hj ↦ hj)

/-- **A root pushed.** -/
theorem TStateAt.with_root {R : BitVec 64 → Prop} (h : TStateAt d t a s) (hk : Keeps d d')
    (hR : ∀ q, R q → ¬ InRange t tstateBytes q ∧ ¬ InRange a.addr a.size q)
    (hs : SameOutside d d' (fun q ↦ Touch t tstateBytes (fun j ↦
      (384 + 56 * s.roots.size ≤ j ∧ j < 440 + 56 * s.roots.size) ∨ 720 ≤ j) q ∨ R q))
    (hlt : s.roots.size < maxRoots) {r : RootW}
    (hr : RootAt d' (off t (384 + 56 * s.roots.size)) r)
    (hn : WordAt d' (off t 720) (s.roots.size + 1).toUInt64) :
    TStateAt d' t a { s with roots := s.roots.push r } := by
  obtain ⟨hA, hD⟩ := h.agrees hR hs
  unfold tstateBytes at hA
  unfold maxRoots at hlt
  refine h.agree hk (h.sponge.agree hA (by unfold spongeBytes; omega)
      (fun j hj hw ↦ by unfold spongeBytes at hj; omega))
    (h.proof.agree hA hD (by omega) (fun i hi hw ↦ by omega))
    (by simp only [Array.size_push]; unfold maxRoots; omega)
    (by simpa only [Array.size_push] using hn) (fun i hi ↦ ?_)
  simp only [Array.size_push] at hi
  by_cases hlt' : i < s.roots.size
  · rw [Array.getElem_push_lt hlt']
    exact rootAt_agree hA (by omega) (fun j hj hw ↦ by
      have : 56 * i + 56 ≤ 56 * s.roots.size := by omega
      omega) (h.roots i hlt')
  · have hi' : i = s.roots.size := by omega
    subst hi'
    rw [Array.getElem_push_eq]
    exact hr

/-- **Nothing changed** of the `TState`. -/
theorem TStateAt.frame {R : BitVec 64 → Prop} (h : TStateAt d t a s) (hk : Keeps d d')
    (hR : ∀ q, R q → ¬ InRange t tstateBytes q ∧ ¬ InRange a.addr a.size q)
    (hs : SameOutside d d' R) : TStateAt d' t a s := by
  obtain ⟨hA, hD⟩ := h.agrees (W := fun _ ↦ False) hR (SameOutside.mono hs fun _ hq ↦ Or.inr hq)
  have hA' := hA
  unfold tstateBytes at hA'
  exact h.agree hk (h.sponge.agree hA' (by unfold spongeBytes; omega) (fun _ _ ↦ id))
    (h.proof.agree hA' hD (by omega) (fun _ _ ↦ id)) h.roots_le
    (wordAt_agree hA' (by omega) (fun _ _ ↦ id) h.n_roots) (h.roots_agree hA fun _ h ↦ h.elim)

end tstate

end

end NativeRustcVm.Transcript
