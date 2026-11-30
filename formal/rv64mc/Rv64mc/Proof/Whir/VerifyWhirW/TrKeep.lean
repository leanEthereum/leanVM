/-
  Rv64mc.Proof.Whir.VerifyWhirW.TrKeep

  The run's transcript survives `verify_whir`'s own stores into what it allocated and into its frame. A
  `TranscriptAt` reads its proof's buffers wherever the memory's headers point, and stating it in a later memory does
  not say they lie below the entry's `NEXT`; the entry's `TranscriptAt` does. Its proof's headers are words below the
  entry's `NEXT` (or the proof's own 48 bytes, in a caller's frame) that the run never writes, so the later proof's
  buffers are the entry's places (`lv2`, at each level of a `Proof`), and a memory agreeing below the entry's `NEXT`
  and at or above the stack top keeps it.

  ## Main results

  * `lv2`, `arr2`: a `LiveVecAt`, an `ArrayAt` kept through the entry's footprint
  * `digest2`, `path2`, `phase2`, `proof2`, `tr2`: a digest, a Merkle path, a phase, a `Proof`, a transcript kept
    so
  * `runAt_keep`: `RunAt` across a memory agreeing below the entry's `NEXT` and at or above the stack top
-/

import Rv64mc.Proof.Whir.VerifyWhirW.Defs

namespace Rv64mc.Proof.Whir.VerifyWhirW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Compile Rv64mc.Spec.Transcript
open Rv64mc.Spec.Runtime
open Rv64mc.Proof.Transcript.TranscriptReprT (OwnedT)
open Rv64mc.Proof.Whir.VerifyWhirT (BaseM PreT)

section Keep

variable {env : Env} {m M Z : MachineState}

/-- A region below `N` is kept by a memory agreeing below `N`. -/
theorem kb {N : Nat} {a : Word} {n : Nat} (hz : ∀ b : Word, b.toNat < N → Z.getMem b = M.getMem b)
    (h : a.toNat + n ≤ N) : Keeps M Z a n :=
  fun b hb => hz b (by have := hb.2; omega)

/-- **A vector kept through the entry's footprint**: its header the entry's (`m`), kept (`Z`), its elements kept
    where the entry's lie. -/
theorem lv2 {α : Type} {size : Nat} {El : MachineState → Word → List α → Prop} {a : Word} {xs xs0 : List α}
    (hM : LiveVecAt env size El M a xs) (h0 : LiveVecAt env size El m a xs0)
    (ha : a.toNat + Layouts.Vec.byteSize < 2 ^ 64) (hm : Keeps m M a Layouts.Vec.byteSize)
    (hz : Keeps M Z a Layouts.Vec.byteSize) (hn : env.next Z = env.next M)
    (he : ∀ ptr, ptr.toNat + size * xs.length ≤ (env.next m).toNat → xs.length = xs0.length →
      El M ptr xs → El m ptr xs0 → El Z ptr xs) :
    LiveVecAt env size El Z a xs := by
  obtain ⟨p, c, v, l⟩ := hM
  obtain ⟨p0, c0, v0, l0⟩ := h0
  change a.toNat + 24 < 2 ^ 64 at ha
  change Keeps m M a 24 at hm
  have e : ∀ k, k < 24 → M.getMem (a + BitVec.ofNat 64 k) = m.getMem (a + BitVec.ofNat 64 k) :=
    fun k hk => hm _ ⟨by rw [toNat_add_ofNat (by omega)]; omega, by rw [toNat_add_ofNat (by omega)]; omega⟩
  have hp : p = p0 := by rw [← v.ptr_eq, ← v0.ptr_eq, vecPtr, vecPtr, e _ (by decide)]
  have hl : xs.length = xs0.length := by
    have h1 := v.len_eq
    have h2 := v0.len_eq
    rw [vecLen, e _ (by decide)] at h1
    rw [vecLen] at h2
    have hc := congrArg BitVec.toNat (h1.symm.trans h2)
    have := v.len_le; have := v.cap_lt; have := v0.len_le; have := v0.cap_lt
    simp only [BitVec.toNat_ofNat] at hc
    rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hc
  subst hp
  refine ⟨p, c, v.keep (by simpa using ha) hz fun h => he p ?_ hl h v0.elems, ?_⟩
  · unfold Env.Live at l0; rw [hl]; exact l0
  · unfold Env.Live at l ⊢; rw [hn]; exact l

/-- **An array kept through the entry's footprint**, below `N`. -/
theorem arr2 {α : Type} {size : Nat} {El : MachineState → Word → α → Prop} {p : Word} {xs xs0 : List α} {N : Nat}
    (hl : xs.length = xs0.length) (hb : p.toNat + size * xs.length ≤ N) (hN : N < 2 ^ 64)
    (hM : ArrayAt size El M p xs) (h0 : ArrayAt size El m p xs0)
    (he : ∀ k (hk : k < xs.length) (hk0 : k < xs0.length), (p + BitVec.ofNat 64 (size * k)).toNat + size ≤ N →
      El M (p + BitVec.ofNat 64 (size * k)) xs[k] → El m (p + BitVec.ofNat 64 (size * k)) xs0[k] →
      El Z (p + BitVec.ofNat 64 (size * k)) xs[k]) :
    ArrayAt size El Z p xs := fun k hk => by
  have h1 : size * (k + 1) ≤ size * xs.length := Nat.mul_le_mul_left _ hk
  rw [Nat.mul_add, Nat.mul_one] at h1
  exact he k hk (hl ▸ hk) (by rw [toNat_add_ofNat (by omega)]; omega) (hM k hk) (h0 k (hl ▸ hk))

/-- A digest below `N` kept by a memory agreeing below `N`. -/
theorem digest2 {N : Nat} (hz : ∀ b : Word, b.toNat < N → Z.getMem b = M.getMem b) {a : Word}
    {d : List (BitVec 8)} (h : DigestAt M a d) (hb : a.toNat + Layouts.Digest.byteSize ≤ N) : DigestAt Z a d :=
  ⟨h.1, h.2.keep fun k hk => getByte_congr (hz _ (by
    rw [toNat_alignToDword, toNat_add_ofNat (by have := h.2.1; omega)]
    rw [h.1] at hk; simp only [Layouts.Digest.byteSize] at hb hk; omega))⟩

variable (hm : ∀ b : Word, b.toNat < (env.next m).toNat → M.getMem b = m.getMem b)
  (hz : ∀ b : Word, b.toNat < (env.next m).toNat → Z.getMem b = M.getMem b) (hn : env.next Z = env.next M)
include hm hz hn

/-- **A Merkle path kept through the entry's footprint**, its 56 bytes below the entry's `NEXT`. -/
theorem path2 {a : Word} {o o0 : Opening} (hM : PathAt env M a o) (h0 : PathAt env m a o0)
    (hb : a.toNat + Layouts.MerklePath.byteSize ≤ (env.next m).toNat) : PathAt env Z a o := by
  have hN := (env.next m).isLt
  simp only [Layouts.MerklePath.byteSize] at hb
  obtain ⟨l1, s1, i1⟩ := hM
  obtain ⟨l0, s0, -⟩ := h0
  have hk : ∀ c, c + 24 ≤ 56 → ∀ (Y Y' : MachineState), (∀ b : Word, b.toNat < (env.next m).toNat →
      Y'.getMem b = Y.getMem b) → Keeps Y Y' (a + BitVec.ofNat 64 c) Layouts.Vec.byteSize := fun c hc Y Y' h =>
    kb h (by rw [toNat_add_ofNat (by omega)]; simp only [Layouts.Vec.byteSize]; omega)
  have hna : ∀ c, c + 24 ≤ 56 → (a + BitVec.ofNat 64 c).toNat + Layouts.Vec.byteSize < 2 ^ 64 := fun c hc => by
    rw [toNat_add_ofNat (by omega)]; simp only [Layouts.Vec.byteSize]; omega
  refine ⟨lv2 l1 l0 (hna _ (by decide)) (hk _ (by decide) _ _ hm) (hk _ (by decide) _ _ hz) hn
    fun ptr hp _ h _ => h.keep (kb hz (by simpa [Layouts.K.byteSize] using hp)),
    lv2 s1 s0 (hna _ (by decide)) (hk _ (by decide) _ _ hm) (hk _ (by decide) _ _ hz) hn
    fun ptr hp hl h h' => arr2 hl hp hN h h' fun k _ _ hb' d _ => digest2 hz d hb', ?_⟩
  simp only [Layouts.MerklePath.leaf_index] at i1 ⊢
  rw [hz _ (by rw [toNat_add_ofNat (by omega)]; omega)]
  exact i1

/-- **A phase kept through the entry's footprint**, its header below the entry's `NEXT`. -/
theorem phase2 {a : Word} {ph ph0 : List Opening} (hM : PhaseAt env M a ph) (h0 : PhaseAt env m a ph0)
    (hb : a.toNat + Layouts.Vec.byteSize ≤ (env.next m).toNat) : PhaseAt env Z a ph := by
  have hN := (env.next m).isLt
  simp only [Layouts.Vec.byteSize] at hb
  exact lv2 hM h0 (by simp only [Layouts.Vec.byteSize]; omega) (kb hm (by simp only [Layouts.Vec.byteSize]; omega))
    (kb hz (by simp only [Layouts.Vec.byteSize]; omega)) hn
    fun ptr hp hl h h' => arr2 hl hp hN h h' fun k _ _ hb' p p' => path2 hm hz hn p p' hb'

/-- **A `Proof` kept through the entry's footprint**: its 48 bytes the entry's and kept. -/
theorem proof2 {q : Word} {pf pf0 : Proof} (hM : ProofAt env M q pf) (h0 : ProofAt env m q pf0)
    (hqm : Keeps m M q Layouts.Proof.byteSize) (hqz : Keeps M Z q Layouts.Proof.byteSize) : ProofAt env Z q pf := by
  have hN := (env.next m).isLt
  obtain ⟨hw, s1, o1⟩ := hM
  obtain ⟨-, s0, o0⟩ := h0
  simp only [Layouts.Proof.byteSize] at hw hqm hqz
  have hk : ∀ c, c + 24 ≤ 48 → ∀ (Y Y' : MachineState), Keeps Y Y' q 48 →
      Keeps Y Y' (q + BitVec.ofNat 64 c) Layouts.Vec.byteSize := fun c hc Y Y' h =>
    h.mono (by rw [toNat_add_ofNat (by omega)]; omega)
      (by rw [toNat_add_ofNat (by omega)]; simp only [Layouts.Vec.byteSize]; omega)
  have hna : ∀ c, c + 24 ≤ 48 → (q + BitVec.ofNat 64 c).toNat + Layouts.Vec.byteSize < 2 ^ 64 := fun c hc => by
    rw [toNat_add_ofNat (by omega)]; simp only [Layouts.Vec.byteSize]; omega
  refine ⟨hw, lv2 s1 s0 (hna _ (by decide)) (hk _ (by decide) _ _ hqm) (hk _ (by decide) _ _ hqz) hn
    fun ptr hp _ h _ => h.keep (kb hz (by simpa [Layouts.E.byteSize] using hp)),
    lv2 o1 o0 (hna _ (by decide)) (hk _ (by decide) _ _ hqm) (hk _ (by decide) _ _ hqz) hn
    fun ptr hp hl h h' => arr2 hl hp hN h h' fun k _ _ hb' p p' => phase2 hm hz hn p p' hb'⟩

/-- **A transcript kept through the entry's footprint**: its 360 bytes kept, its proof's address the entry's, the
    proof's 48 bytes the entry's and kept. -/
theorem tr2 {a : Word} {tk t0 : Model.TState} (ht : TranscriptAt env M a tk) (h0 : TranscriptAt env m a t0)
    (ha : a.toNat + Layouts.Transcript.byteSize < 2 ^ 64) (hka : Keeps M Z a Layouts.Transcript.byteSize)
    (hq : M.getMem (a + BitVec.ofNat 64 Layouts.Transcript.proof) =
      m.getMem (a + BitVec.ofNat 64 Layouts.Transcript.proof))
    (hqm : Keeps m M (m.getMem (a + BitVec.ofNat 64 Layouts.Transcript.proof)) Layouts.Proof.byteSize)
    (hqz : Keeps M Z (m.getMem (a + BitVec.ofNat 64 Layouts.Transcript.proof)) Layouts.Proof.byteSize) :
    TranscriptAt env Z a tk := by
  have hp := proof2 hm hz hn (hq ▸ ht.proof) h0.proof hqm hqz
  obtain ⟨hb1, hb2, hs, -, hap, h1, h2, h3⟩ := ht
  simp only [Layouts.Transcript.byteSize, Layouts.Transcript.sponge, Layouts.Transcript.proof,
    Layouts.Transcript.stream_offset, Layouts.Transcript.opening_offset, Layouts.Transcript.checked] at *
  have get : ∀ k, k + 8 ≤ 360 → Z.getMem (a + BitVec.ofNat 64 k) = M.getMem (a + BitVec.ofNat 64 k) :=
    fun k hkn => keeps_get hka ha hkn
  refine ⟨hb1, hb2, hs.keep (by simpa using (by omega : a.toNat + 328 < 2 ^ 64)) ?_, ?_, ?_,
    by rw [get _ (by decide)]; exact h1, by rw [get _ (by decide)]; exact h2, ?_⟩
  · simpa using hka.mono (a' := a) (n' := 328) (by simp) (by omega)
  · rw [get _ (by decide), hq]; exact hp
  · rw [get _ (by decide)]; exact hap
  · rw [getByte_congr]; exact h3
    have h352 : (a + 352#64).toNat = a.toNat + 352 := toNat_add_ofNat (by omega)
    apply hka
    constructor <;> rw [toNat_alignToDword, h352] <;> omega

end Keep

/-- **The run kept** by a memory agreeing with `M` below the entry's `NEXT` and at or above the stack top, `NEXT`
    the same: the transcript's proof is the entry's (`BaseM`'s frame writes neither below the entry's `NEXT` nor the
    proof). -/
theorem runAt_keep {env : Env} {ret top : Word} {regs : Reg → Word} {m M Z : MachineState}
    {G : Option (Unit × Model.TState)} {k : Model.TM Unit} {t0 : Model.TState}
    (h : RunAt env M (regs .x10) G k) (hB : BaseM env ret top regs m M) (hpre : PreT env regs m)
    (hre : regs .x2 = top) (ht0 : TranscriptAt env m (regs .x10) t0)
    (hlim : env.stackLimit.toNat ≤ top.toNat)
    (hz : ∀ b : Word, b.toNat < (env.next m).toNat ∨ top.toNat ≤ b.toNat → Z.getMem b = M.getMem b)
    (hn : env.next Z = env.next M) : RunAt env Z (regs .x10) G k := by
  obtain ⟨tk, hG, ht⟩ := h
  have hlay := env.layout
  have hF := hB.1.1
  have hnx : (env.next m).toNat ≤ env.heapEnd.toNat := le_trans hF.1 hF.2.1
  obtain ⟨-, ⟨⟨-, haw⟩, ⟨hql, hqw⟩⟩, h2a, -, -, -, h2r, -, hrp, -⟩ := hpre
  rw [hre] at h2a h2r hql
  have hpa := ht0.proof_apart
  simp only [Layouts.Transcript.proof, Layouts.Proof.byteSize, Layouts.Transcript.byteSize] at hpa hql hqw hrp haw
  unfold Apart at hpa
  unfold Rv64mc.Spec.Transcript.Apart at hrp
  have hm : ∀ b : Word, b.toNat < (env.next m).toNat → M.getMem b = m.getMem b := fun b hb =>
    hF.getMem_below_next hnx hb fun ho => by
      rcases ho with ho | ho <;> (unfold InRange at ho; omega)
  refine ⟨tk, hG, tr2 hm (fun b hb => hz b (.inl hb)) hn ht ht0 (by simpa using haw)
    (fun b hb => hz b (.inr (by unfold InRange at hb; omega))) hB.2.2.2 (fun b hb => ?_)
    (fun b hb => hz b ?_)⟩
  · simp only [InRange, Layouts.Proof.byteSize, Layouts.Transcript.proof] at hb
    rcases hql with hql | hql
    · exact hm b (by omega)
    · exact hF.getMem_above hlim (by omega) fun ho => by
        rcases ho with ho | ho <;> (simp only [InRange, Layouts.Transcript.byteSize] at ho; omega)
  · simp only [InRange, Layouts.Proof.byteSize, Layouts.Transcript.proof] at hb
    rcases hql with hql | hql
    · exact .inl (by omega)
    · exact .inr (by omega)

end Rv64mc.Proof.Whir.VerifyWhirW
