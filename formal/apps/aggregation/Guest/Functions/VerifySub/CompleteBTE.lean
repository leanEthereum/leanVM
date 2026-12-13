/-
  Guest.Functions.VerifySub.CompleteBTE

  `verify_sub` complete on an honest child by a node exact at every node, given its slots' and
  `verify_keccak`'s callees, its lift obligations and what its valuation's property gives.
-/

module

public import Guest.Functions.VerifySub.KidsV
public import Guest.Functions.Exact.FlatShape
public import Guest.Functions.VerifySub.Completeness.Obl
import Guest.Exact.Free
import Guest.Functions.VerifySub.Body

/-!
# `verify_sub`, every node exact

`C/Obl`'s `vsGrindHints`, the four window hints of `verify_sub`'s two inlined grinds, are its only computed
hints not pinned by their next atom (`vs_pinnedSites`).
`verify_sub_completeE`: on an honest child (`VsRunFacts`), from the slots' and `verify_keccak`'s `KidOk`
by exact trees, the lift obligations `VsObl` and a property `Qn` of the valuation dispatching its body and
making those hints exact, `verify_sub` is complete within its frame, its buffers `vsSizes` and its
callees' bounds `vsBsE`, by a node of flat shape on `vsPsE P` whose valuation satisfies `Qn`, exact at
every node.
-/

namespace LeanVM.Guest.Functions.VerifySub

open LeanVM.Parameters Common.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Functions
  Common.Parameters
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier Iop
  Common Common.Parameters
open LeanVM.Node LeanVM.Guest.Memory

@[expose] public section

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ}

/-- `verify_sub`'s computed hints not pinned by their next atom are its inlined grinds' window hints. -/
theorem vs_pinnedSites :
    Stmt.blockNextOk (fun a ↦ isComputed a && !decide (a ∈ vsGrindHints)) pinsInverse
      (fn% «verify_sub»).body = true := by
  decide +kernel

/-- **A node of flat shape whose function's computed hints are pinned but those `p2` holds of is exact** when the
atoms `p2` holds of are and each of its callees' predicates gives it. -/
theorem flatShape_every_sites {rd : Reader} {f : FnId} {fn : Fn} (hf : coreProgram.find? f = some fn)
    {p2 : Atom → Bool} (hpin : Stmt.blockNextOk (fun a ↦ isComputed a && !p2 a) pinsInverse fn.body = true)
    {Ts : List (Tree → Prop)} {σ : Val} {bufs : List ℕ} {ks : List Tree} {args rets : List E}
    (h : Budget.FlatShape coreProgram f Ts (.node f σ bufs ks))
    (hv : (Memory.Tree.node f σ bufs ks).Valid coreProgram rd args rets) (hs : ∀ a, p2 a = true → a.Exact rd σ)
    (hT : ∀ T ∈ Ts, ∀ t, T t → t.Every (ExactAt coreProgram rd)) :
    (Memory.Tree.node f σ bufs ks).Every (ExactAt coreProgram rd) := by
  obtain ⟨σ', bufs', ks', e, hw⟩ := h
  cases e
  have hv' := hv
  obtain ⟨fn', hf', -, es, vs, hwk, -, hes, hkv⟩ := hv'
  rw [hf] at hf'
  cases hf'
  obtain ⟨hl, hK⟩ := hw fn es vs hf hwk
  exact Tree.every_node.mpr ⟨exactAt_of_walk hf hwk (exact_of_pinned_except hpin hwk hes fun a _ h ↦ hs a h),
    everyKids_of_kidsT hkv hl hK fun _ T hm _ t _ _ hTt => hT T (List.of_mem_zip hm).2 t hTt⟩

/-- **A node's valid trees satisfy the predicate**, from their validity and buffers. -/
theorem _root_.LeanVM.Guest.Functions.CompleteAtDTBR.monoVB {k : ℕ} {f : FnId} {Lin : Main.Layout} {args : List E}
    {Out : List E → Main.Layout → Prop} {T T' : Reader → Tree → Prop} {B B' : ℕ}
    (h : CompleteAtDTBR fs cert k f Lin args Out T B) (hB : B ≤ B')
    (hT : ∀ rd t rets, t.Valid coreProgram rd args rets → t.BufsOk coreProgram → T rd t → T' rd t) :
    CompleteAtDTBR fs cert k f Lin args Out T' B' := fun fp =>
  let ⟨n, Lown, rets, Lout, hn, ho, hw, hd, hr⟩ := h fp
  ⟨n, Lown, rets, Lout, hn.trans hB, ho, hw, hd, fun rd hl hm =>
    let ⟨t, ht, hT'⟩ := hr rd hl hm
    ⟨t, ht, hT rd t rets ht.2.1 ht.2.2.1 hT'⟩⟩

/-- **`verify_sub`'s path allocates `vsSizes`** at a valuation dispatching its body. -/
theorem vs_allocs_events {σ : Val} (hdo : ∀ s ∈ vsCPre, DispOk σ s) :
    allocs σ ((Memory.Tree.node fn_idx% «verify_sub» σ [] []).events coreProgram) = vsSizes := by
  unfold Tree.events
  simp only [Memory.Tree.name, Memory.Tree.val, find_vs, vs_body.trans vsT_splitPre, walk_flat σ _ _ vs_cflat hdo]
  exact (flat_parts σ _ vs_cflat).2.1.trans (vs_allocSizes σ)

theorem vsPsE_every {P : ℕ → Reader → Tree → Prop} (hPE : ∀ j ∈ vsSlotKids, ∀ rd t, P j rd t → ExE rd t)
    (rd : Reader) : ∀ P' ∈ (vsPsE P).map (· rd), ∀ t, P' t → ExE rd t := by
  intro P' hP' t ht
  simp only [vsPsE, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hP'
  rcases hP' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | exact ht | exact hPE _ (by decide) rd t ht

/-- **`verify_sub` is complete on an honest child, exact at every node**: on its facts `VsRunFacts`, from the
slots' and `verify_keccak`'s `KidOk` (`hk`) by exact trees (`hPE`), the lift obligations `VsObl` and a
property `Qn` of the valuation dispatching its body (`hQd`) and making its inlined grinds' window hints
exact (`hQx`): within its frame, `vsSizes` and `vsBsE`, by a node of flat shape on `vsPsE P` with the
buffers `vsSizes`, whose valuation satisfies `Qn`, exact at every node. -/
theorem verify_sub_completeE {bytecode : List K} {iv : Digest256} {c : Child} {S : ChildSegs bytecode iv c}
    (H : VsRunFacts S) (hfit : Lift.RunsFit fs cert) (hap : VsRunsApart cert) (hinj : RunsInj cert) {κ : ℕ}
    (hκ : 11 ≤ κ) (sqE : ℕ)
    (Q : ℕ → VsKidSlots) (own : ℕ → List (List E))
    (hown : ∀ fp, List.Forall₂ (fun c s => c.length ≤ s) (own fp) vsSizes) (Lin : Main.Layout) (args : List E)
    (Qn : Reader → Val → Prop) {Krho Bg B14 : ℕ} (W : Tables.VbgWords fs)
    (hg : TotalLe coreProgram fs fn_idx% «g_power_of_word» fun _ ↦ Bg)
    (hl14 : TotalLeOn coreProgram fs fn_idx% «ring_switch_target_loop0» (fun a => a.getD 0 0 = 1) fun _ => B14)
    (hT : TotalLeOn coreProgram fs fn_idx% «verify_sub_loop0» LoopPre
      fun a ↦ logG (a.getD 1 0) * Krho + fs fn_idx% «verify_sub_loop0»)
    (htk : fs (tailKey fn_idx% «verify_sub_loop0») ≤ fs fn_idx% «verify_sub_loop0»)
    (hτ : S.τ ≤ S.kPt.length) (hτ64 : S.τ < 2 ^ 64 - 1) (b : ℕ → ℕ) (P : ℕ → Reader → Tree → Prop)
    {ncp nvt nos nterm : FnId}
    (hQ : ∀ fp pv, ((Q fp).cp pv).f = ncp ∧ ((Q fp).vt pv).f = nvt ∧ ((Q fp).os pv).f = nos ∧
      ((Q fp).term pv).f = nterm)
    (hk : ∀ fp, ∀ j ∈ vsSlotKids, KidOk fs cert κ ((vsKidsAt S fs cert sqE Q fp).getD j noKid) (b j) (P j))
    (hPE : ∀ j ∈ vsSlotKids, ∀ rd t, P j rd t → ExE rd t)
    (hob : VsObl S fs cert κ sqE Q own Lin args Qn)
    (hQd : ∀ rd σ, Qn rd σ → ∀ s ∈ vsCPre, DispOk σ s)
    (hQx : ∀ rd σ, Qn rd σ → ∀ a ∈ vsGrindHints, a.Exact rd σ) :
    CompleteAtDTBR fs cert κ fn_idx% «verify_sub» Lin args (Returns [])
      (fun rd t => (Budget.FlatShape coreProgram fn_idx% «verify_sub»
          (namedP fs (vsNamesA S.μs S.d ncp nvt nos nterm) (vsBsE fs S.μs S.d S.τ Krho Bg B14 W b)
            ((vsPsE P).map (· rd))) t ∧
        ∃ σ ks, t = .node fn_idx% «verify_sub» σ vsSizes ks ∧ Qn rd σ) ∧ ExE rd t)
      (fs fn_idx% «verify_sub» + vsSizes.sum + (vsBsE fs S.μs S.d S.τ Krho Bg B14 W b).sum) := by
  have h := verify_sub_completeA S hfit hap κ sqE Q own hown Lin args _ _ _ Qn
    (fun fp ↦ vs_namesA S _ sqE _ (Q fp) (hQ fp))
    (fun fp ↦ vs_kidsDepBPRE H hfit hinj hκ _ sqE _ (Q fp) W hg hl14 hT htk hτ hτ64 b P (hk fp)) hob
  refine h.monoVB le_rfl fun rd t rets hv hbo ⟨hF, σ, bufs, ks, e, hq⟩ ↦ ?_
  subst e
  obtain rfl : bufs = vsSizes := by
    rw [hbo.1, ← vs_allocs_events (hQd rd σ hq)]
    simp only [Tree.events, Memory.Tree.name, Memory.Tree.val]
  exact ⟨⟨hF, σ, ks, rfl, hq⟩, flatShape_every_sites find_vs vs_pinnedSites hF hv
    (fun a h ↦ hQx rd σ hq a (of_decide_eq_true (by simpa using h)))
    (namedP_every _ _ _ (vsPsE_every hPE rd))⟩

end
end LeanVM.Guest.Functions.VerifySub
