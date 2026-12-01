/-
  Rv64mc.Proof.Whir.VerifyStackedOpeningW.Keep

  What `Kp` keeps of `verify_stacked_opening` (66)'s caller's objects, and `verify_whir`'s partial precondition at
  its call from them (`whirPreAl_of`): the transcript (`kp_transcript0` before `sample`, `TranscriptAt.through`
  after), its proof's address and its leaves' alignment, the root (in a caller's frame, apart from the transcript),
  the claims (below the entry's `NEXT`: `claims_keep`, after `VerifyWhirW.FinK3`'s lemmas, restated here so that
  this file does not depend on 74's parts), and the closure's captures at `sp + 0x18`.

  ## Main results

  * `kp_keeps`, `kp_transcript0`, `kp_get`, `kp_digest`, `evec_keep`, `sw_keep`, `claims_keep`, `whirPreAl_of`,
    `sPost_of_whir`
-/

import Rv64mc.Proof.Whir.VerifyStackedOpeningW.Defs

namespace Rv64mc.Proof.Whir.VerifyStackedOpeningW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Spec.Whir
open Rv64mc.Spec.Whir.StackedOpening (BasisEnvAt ClaimsAt basisRust)
open Rv64mc.Spec.Whir.RingWeight (EVecAt RingWeightAt)
open Rv64mc.Spec.Whir.StackWeight (StackWeightAt)

variable {env : Env}

/-- **The words `Kp` keeps**: those of `[x, x + n)`, each outside `[a, a + k)`, below the entry's `NEXT` or at or
    above `top`. -/
theorem kp_keeps {top a x : Word} {k n : Nat} {m M : MachineState} (h : Kp env top m M a k)
    (hx : ∀ b, InRange x n b → ¬ InRange a k b ∧ (b.toNat < (env.next m).toNat ∨ top.toNat ≤ b.toNat)) :
    Keeps m M x n :=
  fun b hb => h.2 b (hx b hb).1 (hx b hb).2

/-- **The transcript before `sample`**, in a caller's frame, its proof safe. -/
theorem kp_transcript0 {top a : Word} {m M : MachineState} {t : Model.TState} (h : Kp env top m M a 0)
    (ht : TranscriptAt env m a t) (hf : InFrame top a Layouts.Transcript.byteSize) (hq : ProofSafe env m top a)
    (hlim : (env.next m).toNat ≤ top.toNat) : TranscriptAt env M a t := by
  have n0 : ∀ b, ¬ InRange a 0 b := fun b hb => by unfold InRange at hb; omega
  have hf1 := hf.1
  refine ht.keep hf.2 (kp_keeps h fun b hb => ⟨n0 b, .inr (by unfold InRange at hb; omega)⟩) ?_
    (h.heap (fun b hb => absurd hb (n0 b)) hlim)
  refine kp_keeps h fun b hb => ⟨n0 b, ?_⟩
  unfold ProofSafe proofAddr Env.Live at hq
  unfold InRange at hb
  rcases hq with hq | hq
  · exact .inl (by omega)
  · exact .inr (by omega)

/-- **A word at or above `top` outside `[a, a + k)` kept.** -/
theorem kp_get {top a b : Word} {k : Nat} {m M : MachineState} (h : Kp env top m M a k)
    (hb : top.toNat ≤ b.toNat) (hna : ¬ InRange a k b) : M.getMem b = m.getMem b :=
  h.2 b hna (.inr hb)

/-- **The root kept**: 8-byte aligned in a caller's frame, apart from `[a, a + k)`. -/
theorem kp_digest {top a x : Word} {k : Nat} {m M : MachineState} {d : List (BitVec 8)} (h : Kp env top m M a k)
    (hd : DigestAt m x d) (hf : InFrame top x Layouts.Digest.byteSize) (hal : x.toNat % 8 = 0)
    (hap : Apart x Layouts.Digest.byteSize a k) : DigestAt M x d := by
  refine ⟨hd.1, hd.2.keep fun j hj => getByte_congr ?_⟩
  have hl := hd.1
  simp only [Layouts.Digest.byteSize] at hl hf hap
  rw [hl] at hj
  have hxj : (x + BitVec.ofNat 64 j).toNat = x.toNat + j := toNat_add_ofNat (by unfold InFrame at hf; omega)
  have ha := toNat_alignToDword (x + BitVec.ofNat 64 j)
  rw [hxj] at ha
  unfold InFrame at hf
  unfold Apart at hap
  refine h.2 _ (fun hr => by unfold InRange at hr; omega) (.inr (by omega))

/-- **An `E` vector kept** by a memory keeping its header and the heap. -/
theorem evec_keep {m M : MachineState} {a : Word} {xs : List E} (hH : HeapKept env m M)
    (h : EVecAt env m a xs) (ha : a.toNat + Layouts.Vec.byteSize < 2 ^ 64) (hk : Keeps m M a Layouts.Vec.byteSize) :
    EVecAt env M a xs := by
  obtain ⟨ptr, cap, hv, hl⟩ := h
  exact ⟨ptr, cap, hv.keep ha hk fun he => keepEList hH he (by rwa [List.length_map]), hH.live hl⟩

/-- **A stack weight below `NEXT` kept** by a memory keeping the heap. -/
theorem sw_keep {m M : MachineState} {a : Word} {w : Model.StackWeightRust} (hH : HeapKept env m M)
    (hl : a.toNat + 64 ≤ (env.next m).toNat) (h : StackWeightAt env m a w) : StackWeightAt env M a w := by
  have hb := (env.next m).isLt
  have hx : ∀ c, c ≤ 64 → (a + BitVec.ofNat 64 c).toNat = a.toNat + c := fun c hc => toNat_add_ofNat (by omega)
  have get : ∀ c, c + 8 ≤ 64 → M.getMem (a + BitVec.ofNat 64 c) = m.getMem (a + BitVec.ofNat 64 c) :=
    fun c hc => hH.2 _ (by rw [hx c (by omega)]; omega)
  have ev : ∀ b : Word, a.toNat ≤ b.toNat → b.toNat + 24 ≤ a.toNat + 64 → ∀ xs, EVecAt env m b xs →
      EVecAt env M b xs := fun b h1 h2 xs h =>
    evec_keep hH h (by simp only [Layouts.Vec.byteSize]; omega) fun y hy => hH.2 y (by
      unfold InRange at hy; simp only [Layouts.Vec.byteSize] at hy; omega)
  have hx2 : ∀ c d, c + d ≤ 64 → (a + BitVec.ofNat 64 c + BitVec.ofNat 64 d).toNat = a.toNat + c + d :=
    fun c d hcd => by rw [toNat_add_ofNat (by rw [hx c (by omega)]; omega), hx c (by omega)]
  cases w with
  | eq point =>
    obtain ⟨h1, h2⟩ := h
    simp only [Layouts.StackWeight.tagOffset, Layouts.StackWeight.Eq.f0] at h1 h2 ⊢
    exact ⟨by rw [get _ (by decide)]; exact h1, ev _ (by rw [hx 8 (by decide)]; omega)
      (by rw [hx 8 (by decide)]; omega) _ h2⟩
  | ring w =>
    obtain ⟨h1, h2, h3⟩ := h
    simp only [Layouts.StackWeight.tagOffset, Layouts.StackWeight.Ring.f0, Layouts.RingWeight.point,
      Layouts.RingWeight.coefficients] at h1 h2 h3 ⊢
    exact ⟨by rw [get _ (by decide)]; exact h1, ev _ (by rw [hx2 8 0 (by decide)]; omega)
      (by rw [hx2 8 0 (by decide)]; omega) _ h2, ev _ (by rw [hx2 8 24 (by decide)]; omega)
      (by rw [hx2 8 24 (by decide)]; omega) _ h3⟩
  | placedRing pl w =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := h
    simp only [Layouts.StackWeight.PlacedRing.f0, Layouts.StackWeight.PlacedRing.f1, Layouts.Placement.variables,
      Layouts.Placement.index, Layouts.RingWeight.point, Layouts.RingWeight.coefficients] at h1 h3 h4 h5 ⊢
    exact ⟨by rw [get _ (by decide)]; exact h1, h2, by rw [get _ (by decide)]; exact h3,
      ev _ (by rw [hx2 0 0 (by decide)]; omega) (by rw [hx2 0 0 (by decide)]; omega) _ h4,
      ev _ (by rw [hx2 0 24 (by decide)]; omega) (by rw [hx2 0 24 (by decide)]; omega) _ h5⟩

/-- **The claims kept** by a memory keeping the heap. -/
theorem claims_keep {m M : MachineState} {a : Word} {cs : List (Model.StackWeightRust × E)}
    (hH : HeapKept env m M) (h : ClaimsAt env m a cs) : ClaimsAt env M a cs := by
  obtain ⟨hl, hc⟩ := h
  refine ⟨hH.live hl, fun k hk => ?_⟩
  obtain ⟨h1, h2⟩ := hc k hk
  have hle := ArrayAt.live_elem (size := Layouts.StackClaim.byteSize) hl hk
  unfold Env.Live at hle hl
  have hb := (env.next m).isLt
  simp only [Layouts.StackClaim.byteSize, Layouts.StackClaim.f0, Layouts.StackClaim.f1, Nat.add_zero]
    at h1 h2 hle hl ⊢
  have e64 : (a + BitVec.ofNat 64 (80 * k + 64)).toNat = (a + BitVec.ofNat 64 (80 * k)).toNat + 64 := by
    rw [toNat_add_ofNat (by omega), toNat_add_ofNat (by omega)]; omega
  refine ⟨sw_keep hH (by omega) h1, h2.keep (by simp only [Layouts.E.byteSize]; omega) fun y hy => hH.2 y ?_⟩
  unfold InRange at hy; simp only [Layouts.E.byteSize] at hy; omega

/-- **`verify_whir`'s run gives `SPost`**: with at most `512` claims the mirror's run is `verify_whir`'s
    (`run_ok`), the transcript and the bounds passed on. -/
theorem sPost_of_whir {t : Model.TState} {root : List (BitVec 8)} {cs : List (Model.StackWeightRust × E)}
    {regs r r' : Reg → Word} {m m' : MachineState} (h512 : cs.length ≤ 512)
    (h : StackedOpening.WhirPost env (t1Of t) (targetOf t cs) root cs (scalesOf t cs.length) r m r' m')
    (h10 : r .x10 = regs .x10) (h11 : r .x11 = regs .x12) (h12 : r .x12 = regs .x13) :
    SPost env t root cs regs (r' .x10) m' := by
  unfold SPost StackedOpening.StepPost
  rw [run_ok t h512]
  unfold StackedOpening.WhirPost StackedOpening.StepPost at h
  rw [h11, h12, h10] at h
  exact h

end Rv64mc.Proof.Whir.VerifyStackedOpeningW
