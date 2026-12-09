/-
  LeanVM.Guest.B1.KeccakGkr.VkKidsK

  `verify_keccak`'s callees complete where it places them, by trees whose permutations write their sponges' words.
-/

module

public import LeanVM.Guest.B1.KeccakGkr.VkOblK

/-!
# `verify_keccak`'s callees, their permutations' words the Spec's

`VkData.kids_completeK`: `kids_complete` by trees of `exKT`, from the layers', the plain rounds' and the opening's
loop's completeness by such trees.
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Guest.Memory LeanVM.Protocol.KeccakGkr
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ}

/-- `layer_completeAtFBE` by trees of `exKT`: the Spec's grind passing, the first layer given the committed word
and its tag. -/
def LayerCompleteK (fs : FnId → ℕ) (cert : FnId → V → ℕ) : Prop :=
  ∀ {first : ℕ}, first < 2 → ∀ {κ : ℕ}, 11 ≤ κ → ∀ (D : LayerData) (CL : ClaimLay) (bcur bout tbE : ℕ)
    {fs0 p0 p1 iota st t' : E} {KP KR : ℕ},
    TotalLeOn coreProgram fs (packLoopName first) LoopPre
      (fun a ↦ logG (a.getD 1 0) * KP + fs (packLoopName first)) →
    TotalLeOn coreProgram fs (remLoopName first) LoopPre
      (fun a ↦ logG (a.getD 1 0) * KR + fs (remLoopName first)) →
    D.Ok first iota → CL.Ok first D.c D.y → (∀ f, fs (tailKey f) ≤ fs f) →
    ((D.s0 first).absorbAll D.product dsObserve).GrindOk sGrindBits D.nonce →
    (first = 1 → p0 = D.w0 ∧ p1 = word 0 dsObserve) →
    CompleteAtFBT fs cert κ (layerName first)
      (fun fp ↦ layerLin D first CL bcur bout tbE (fp + fs (layerName first)))
      [fs0, p0, p1, ptr bcur, gen ^ D.y, gen ^ (D.y / 8), gen ^ (D.y % 8), ptr CL.bclaim,
        ptr bout, iota, ptr tbE, st]
      (fun fp rets Lout ↦ rets = [t', ptr bcur * gen ^ D.xs.length] ∧
        Lout = layerBufs D first (ptr bcur) (fp + fs (layerName first)))
      exKT (layerWords fs first D.y KP KR)

/-- `plain4_complete` by trees of `exKT`. -/
def Plain4CompleteK (fs : FnId → ℕ) (cert : FnId → V → ℕ) : Prop :=
  ∀ {D : VkData}, D.Ok → ∀ {K : ℕ}, TotalLe coreProgram fs (plainName 4) (fun _ ↦ K) →
    ∀ (κ curE rhoE wtsE zvE slE tbE : ℕ),
    CompleteAtDTBR fs cert κ (plainName 4) (D.lin curE rhoE wtsE zvE slE tbE)
      [0, ptr (curE + D.lcur 12), D.v0, ptr zvE, ptr tbE]
      (Returns [0, ptr (curE + D.lcur 12 + 8 + 2 * 0), (plainRun (D.ms.take (4 + 0)) D.v0 D.g.2).2.1])
      exKT K

/-- `plain6_complete` by trees of `exKT`. -/
def Plain6CompleteK (fs : FnId → ℕ) (cert : FnId → V → ℕ) : Prop :=
  ∀ {D : VkData}, D.Ok → ∀ {K : ℕ}, TotalLe coreProgram fs (plainName 6) (fun _ ↦ K) →
    ∀ (κ curE rhoE wtsE zvE slE tbE : ℕ),
    CompleteAtDTBR fs cert κ (plainName 6) (D.lin curE rhoE wtsE zvE slE tbE)
      [0, ptr (curE + D.lcur 12 + 8 + 2 * (D.τ - 4)),
        (plainRun (D.ms.take (4 + (D.τ - 4))) D.v0 D.g.2).2.1, ptr zvE * gen ^ D.τ, ptr tbE]
      (Returns [0, ptr (curE + D.lcur 12 + 8 + 2 * (D.τ - 4)) * gen ^ 12, D.P.2.1]) exKT K

/-- `loop0_complete` by trees of `exKT`. -/
def Loop0CompleteK (fs : FnId → ℕ) (cert : FnId → V → ℕ) : Prop :=
  ∀ {D : VkData}, D.Ok → ∀ {KC : ℕ}, TotalLeOn coreProgram fs fn_idx% «verify_keccak_loop0» LoopPre
      (fun a ↦ logG (a.getD 1 0) * KC + fs fn_idx% «verify_keccak_loop0») →
    ∀ (κ OB curE rhoE zvE tbE LB : ℕ),
    CompleteAtDTBR fs cert κ fn_idx% «verify_keccak_loop0»
      [(OB, D.openW curE), (curE, D.xs), (zvE, D.point), (rhoE, D.inst ++ D.q.1),
        (LB, (D.layer 11).chs (firstOf 11))]
      [1, gen ^ (D.τ - 4), ptr OB, ptr tbE, ptr zvE * gen ^ 4, ptr LB, ptr rhoE * gen ^ 4]
      (Returns []) exKT ((D.τ - 4) * KC + fs fn_idx% «verify_keccak_loop0»)

namespace VkData

variable {D : VkData}

/-- **`verify_keccak`'s calls, complete where it places them**, within `vkKidsB`, by trees whose permutations write
their sponges' words. -/
theorem kids_completeK (hLK : LayerCompleteK fs cert) (h4K : Plain4CompleteK fs cert)
    (h6K : Plain6CompleteK fs cert) (hCK : Loop0CompleteK fs cert)
    (h : D.Ok) {κ : ℕ} (hκ : 11 ≤ κ) {KP KR KC K4 K6 : ℕ}
    (hP : ∀ first < 2, TotalLeOn coreProgram fs (packLoopName first) LoopPre
      fun a ↦ logG (a.getD 1 0) * KP + fs (packLoopName first))
    (hR : ∀ first < 2, TotalLeOn coreProgram fs (remLoopName first) LoopPre
      fun a ↦ logG (a.getD 1 0) * KR + fs (remLoopName first))
    (hC : TotalLeOn coreProgram fs fn_idx% «verify_keccak_loop0» LoopPre
      fun a ↦ logG (a.getD 1 0) * KC + fs fn_idx% «verify_keccak_loop0»)
    (h4 : TotalLe coreProgram fs (plainName 4) fun _ ↦ K4)
    (h6 : TotalLe coreProgram fs (plainName 6) fun _ ↦ K6) (htk : ∀ f, fs (tailKey f) ≤ fs f)
    (OB curE rhoE wtsE zvE slE tbE : ℕ) (stream : E) :
    KidsGBT fs cert κ exKT (D.kids fs OB curE rhoE wtsE zvE slE tbE stream)
      (vkKidsB fs D.τ KP KR KC K4 K6) := by
  refine kidsGBT_of_zip (by simp [kids, vkKidsB]) fun kb hkb _ ps ↦ ?_
  rw [kids, vkKidsB, List.zip_append (by simp), List.zip_map'] at hkb
  simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_append, List.mem_cons,
    List.mem_map, List.mem_range, List.not_mem_nil, or_false] at hkb
  rcases hkb with ⟨s, hs, rfl⟩ | rfl | rfl | rfl
  · -- layer `s`
    have hy := D.layer_y h (k := s) (by omega)
    have hf2 : firstOf s < 2 := by unfold firstOf; split <;> omega
    have H := hLK hf2 hκ (D.layer s)
      (D.CLk fs (OB + 5 * (D.τ - 3)) rhoE wtsE s (ps.getLast?.getD 0)) (curE + D.lcur s)
      (OB + 5 * (D.τ - 3) + 22 * (s + 1)) tbE (fs0 := 0)
      (p0 := if s = 0 then D.committed else 0) (p1 := if s = 0 then word 0 dsObserve else 0)
      (iota := keccakIota D.τ s (D.layer s).c) (st := stream) (t' := 0) (hP _ hf2) (hR _ hf2)
      (D.layer_ok h hs) (CLk_ok h fs _ rhoE wtsE hs _) htk (D.layer_grind h hs)
      (fun h1 ↦ by
        have hs0 : s = 0 := by unfold firstOf at h1; split at h1 <;> omega
        subst hs0
        exact ⟨rfl, rfl⟩)
    have hb : (D.CLk fs (OB + 5 * (D.τ - 3)) rhoE wtsE s (ps.getLast?.getD 0)).bclaim =
        OB + 5 * (D.τ - 3) + 22 * s := by
      cases s <;> rfl
    rw [hb, hy] at H
    simp only [layKid, List.dropLast_concat, List.getLast?_concat, Option.getD_some, lb]
    exact H
  · exact CompleteAtDTBR.toFBT (h4K h h4 κ curE rhoE wtsE zvE slE tbE)
  · have H := CompleteAtDTBR.toFBT (hCK h hC κ OB curE rhoE zvE tbE
      (lb fs 11 (ps.getD 11 0)))
    simp only [loop0K, List.dropLast_concat]
    exact H
  · exact CompleteAtDTBR.toFBT (h6K h h6 κ curE rhoE wtsE zvE slE tbE)

end VkData

end
end LeanVM.Guest.B1.VerifySub
