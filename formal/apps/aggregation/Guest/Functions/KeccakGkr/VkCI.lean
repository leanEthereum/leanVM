/-
  Guest.Functions.KeccakGkr.VkCI

  `verify_keccak`'s callees with demands, by exact trees: the plain rounds, the opening's loop, the
  layers.
-/

module

public import Guest.Functions.KeccakGkr.OpenLoopP
public import Guest.Functions.KeccakGkr.PlainCompleteIn
public import Guest.Functions.KeccakGkr.LayerCPlaced
import Guest.Exact.FreeVk

/-!
# The callees

`verify_keccak`'s calls are composed by `completeAt_flatDem`, so each callee is complete with a
demand (`CompleteAtDem`) by trees exact at every node:

* `CompleteAtDTB.toDemE`: a callee complete at a fixed layout and exact for free, with no demand;
  `plain_completeAtDem`: the plain rounds (`keccak_plain_rounds__L4`, `__L6`).
* `openLoop_completeAtDem`: the opening's loop, its demand the next records.
* `layer_completeAtDem`: a layer (`layer_completeAtFBE`), with no demand.
-/

namespace LeanVM.Guest.Functions.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Functions
open LeanVM.Guest.Memory
open LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Common Common.Parameters

@[expose] public section

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ}

/-- **A callee complete at a fixed layout and exact for free** is complete with no demand, by
exact trees. -/
theorem CompleteAtDTB.toDemE {κ : ℕ} {f : FnId} {Lin : Main.Layout} {args : List E}
    {Out : List E → Main.Layout → Prop} {B : ℕ}
    (h : CompleteAtDTB fs cert κ f Lin args Out (fun _ ↦ True) B) (hg : ExactOk f) :
    CompleteAtDem fs cert κ f (fun _ ↦ Lin) args (fun _ rets Lout Ldem ↦ Out rets Lout ∧ Ldem = [])
      exT B :=
  CompleteAtDem.toE (CompleteAtDem.ofFBT (Out := fun _ ↦ Out) (T := fun _ _ ↦ True) fun fp ↦ h fp) hg

theorem plain_exactOk {n : ℕ} (hn : n ∈ [4, 6]) : ExactOk (plainName n) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl
  · exact .free plain4_exactFree
  · exact .free plain6_exactFree

/-- **The plain rounds**, with no demand, by exact trees. -/
theorem plain_completeAtDem (hfit : Lift.RunsFit fs cert) (κ : ℕ) {n : ℕ} (hn : n ∈ [4, 6])
    (S : KeccakState) (ms : List (E × E)) (hm : ms.length = n) (v tabs : E) (fsE curE ptE : ℕ) :
    CompleteAtDem fs cert κ (plainName n)
      (fun _ ↦ [(fsE, cellsList S), (curE, ms.flatMap fun m ↦ [m.1, m.2]),
        (ptE, (plainRun ms v ⟨S, []⟩).1)])
      [ptr fsE, ptr curE, v, ptr ptE, tabs]
      (fun _ rets Lout Ldem ↦ RunOut (plainRun ms v ⟨S, []⟩).2.2.state []
        [ptr curE * gen ^ (2 * n), (plainRun ms v ⟨S, []⟩).2.1] rets Lout ∧ Ldem = [])
      exT (fs (plainName n)) :=
  CompleteAtDTB.toDemE (keccak_plain_rounds_completeAt fs cert hfit κ hn S ms hm v tabs fsE curE ptE)
    (plain_exactOk hn)

/-- **A layer**, with no demand, by exact trees. -/
theorem layer_completeAtDem {first : ℕ} (hf : first < 2) {κ : ℕ} (hκ : 11 ≤ κ) (D : LayerData)
    (CL : ClaimLay) (spE bcur bout tbE : ℕ) {p0 p1 iota st : E} {KP KR : ℕ}
    (hrf : Lift.RunsFit fs cert)
    (hri : ∀ f fn, coreProgram.find? f = some fn → ∀ p r rs p' r' rs',
      Atom.frameAddr p (r :: rs) ∈ Lift.blockAtoms fn.body →
      Atom.frameAddr p' (r' :: rs') ∈ Lift.blockAtoms fn.body →
      ∀ (k : ℕ) (hk : k < (r :: rs).length) (k' : ℕ) (hk' : k' < (r' :: rs').length),
        cert f r + k = cert f r' + k' → (r :: rs)[k] = (r' :: rs')[k'])
    (hKP : fs (packLoopName first) ≤ KP) (hKR : fs (remLoopName first) ≤ KR)
    (hD : D.Ok first iota p0 p1) (hCL : CL.Ok first D.c D.y) (htk : ∀ f, fs (tailKey f) ≤ fs f) :
    CompleteAtDem fs cert κ (layerName first)
      (fun fp ↦ layerLin D first CL spE bcur bout tbE (fp + fs (layerName first)))
      [ptr spE, p0, p1, ptr bcur, gen ^ D.y, gen ^ (D.y / 8), gen ^ (D.y % 8), ptr CL.bclaim,
        ptr bout, iota, ptr tbE, st]
      (fun fp rets Lout Ldem ↦ (rets = D.rets (ptr bcur) (ptr (layRunAt cert first fp)) ∧
        ∃ rp : ℕ → E, Lout = layerBufs D first (ptr bcur) rp (fp + fs (layerName first)) ++
          [(layRunAt cert first fp, cellsList (D.betaSt first))]) ∧ Ldem = [])
      exT (layerWords fs first D.y KP KR) :=
  CompleteAtDem.ofFBT (layer_completeAtFBE (cert := cert) hf hκ D CL spE bcur bout tbE hrf hri hKP hKR hD hCL htk)

end
end LeanVM.Guest.Functions.VerifySub
