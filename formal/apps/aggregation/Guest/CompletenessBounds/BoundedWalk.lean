/-
  Guest.CompletenessBounds.BoundedWalk

  Placed completeness within a bound of a function with `HeapBuf`s and callees, from a valuation
  its body holds on and the path that valuation walks; and from a valuation of a reference
  function linked to it.
-/

module

public import Guest.CompletenessBounds.Bounded
public import Guest.CompletenessBounds.Kids
public import Guest.Ref.Link
import Guest.Memory.GuestWf
import Guest.Memory.GuestFresh
import Guest.Memory.Retemp

/-!
# Bounded placed completeness along a path

`completeAtDTB_of_relIn` places a pure function. A function that allocates `HeapBuf`s writes
cells the memory must hold before its tree exists, so its completeness names them: `own fp`, the
cells of its buffers when its frame is at `fp`.

* `WalkAt`: what a returning path at `σ` places with its frame at `fp`: its buffers `sizes` after
  its frame, its frame runs in its frame, its calls the callees `ks` with results `outs`, its
  loads in the caller's region or its own data.
* `completeAt_walkDTBR`, `completeAt_walkOutDTBR`: a function that is not a loop, complete within
  its frame, its buffers and its callees' bounds, when at every frame pointer and on every memory
  holding the caller's words and `own fp` some valuation satisfies its body (calls under any
  relation: the callees are placed by `KidsDTB`) and its path is `WalkAt`. The tree is
  `Budget.NodeHonest`, its calls the path's (`retEvs`).
* `completeAtL_walkStep`: one iteration of a loop (`WalkAtL`: its buffers from the start `c` of
  its own words, its calls the callees then the tail call), then the rest (`completeAtL_tail`);
  `completeAtL_iter`: `r` iterations by induction, the trees `iterT`.
* `completeAt_refDTBR`, `completeAt_refOutDTBR`, `completeAtL_refStep`: the same from a valuation `ρ` of a linked reference
  function's names (`Map.checkC`), its commands holding with calls dropped (`Cmd.SatListC` under
  `trueRel`, which `Cmd.satListC_true` gives from `Cmd.SatList`); the core valuation is
  `m.sig ρ`. The cells the function writes are loads of the reference function, so `ρ` names them
  and they hold `own fp` at the honest pointers.
-/

namespace LeanVM.Guest.Functions

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Memory
open LeanVM.Guest.Functions.Main (Layout MemL RegionL)
open Common.Parameters

@[expose] public section

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ}

/-- The events of `fn`'s body at `σ` when it returns, none otherwise. -/
noncomputable def retEvs (fn : Fn) (σ : Val) : List Ev :=
  match walk σ fn.body with
  | .ret es _ => es
  | _ => []

theorem retEvs_of_walk {fn : Fn} {σ : Val} {es : List Ev} {vs : List V}
    (hw : walk σ fn.body = .ret es vs) : retEvs fn σ = es := by
  rw [retEvs, hw]

/-- **A returning path placed at `fp`**: its `HeapBuf`s are `sizes`, at the frame's end; its frame
runs in its frame; its calls are the callees `ks` with results `outs`; its loads read `R` or its
own data. -/
def WalkAt (fs : FnId → ℕ) (cert : FnId → V → ℕ) (f : FnId) (fp : ℕ) (sizes : List ℕ)
    (R : ℕ → Prop) (ks : List Kid) (outs : List (List E × Layout)) (σ : Val) (es : List Ev) :
    Prop :=
  allocs σ es = sizes ∧
    (allocDsts es).map σ = (bases (fp + fs f) sizes).map (fun b => ofK (addressOfIndex b)) ∧
    (∀ q ∈ addrs es, σ q.1 = ofK (addressOfIndex (fp + cert f q.2))) ∧
    CallsMatch σ (calls es) ks outs ∧
    ∀ A ∈ loadAddrs σ es, ∃ i, A = addressOfIndex i ∧ (R i ∨ ownData cert fp (fp + fs f) f sizes es i)

private theorem callsMatch_length' {σ : Val} : ∀ {cs : List Call} {ks : List Kid}
    {outs : List (List E × Layout)}, CallsMatch σ cs ks outs → cs.length = ks.length
  | [], [], [], _ => rfl
  | _ :: _, _ :: _, _ :: _, ⟨_, _, _, h⟩ => by simp [callsMatch_length' h]
  | [], _ :: _, _, h | [], [], _ :: _, h | _ :: _, [], _, h | _ :: _, _ :: _, [], h => h.elim

/-- **One memory**: the node at `σ`, placed at `fp`, its callees from the frame's end and its
buffers. -/
private theorem relAtInT_walk {f : FnId} {fn : Fn} (hf : coreProgram.find? f = some fn)
    (hl : coreProgram.loop f = false) {κ : ℕ} {Lin L : Layout} {args rets : List E} {D : ℕ → Prop}
    {sizes : List ℕ} {fp : ℕ} {Lb : Layout} (hLb : ∀ i, RegionL Lb i →
      ∃ q ∈ sizes.zip (bases (fp + fs f) sizes), q.2 ≤ i ∧ i < q.2 + q.1)
    {ks : List Kid} {Ts : List (Tree → Prop)} {N : ℕ} {outs : List (List E × Layout)} {Q : Val → Prop}
    (hkl : ks.length ≤ Ts.length)
    (hkr : ∀ k ∈ ks, k.taken = true → ∀ i, RegionL k.Lin i → RegionL Lin i ∨ RegionL Lb i)
    (hK : ∀ (rd : Reader) (σ : Val) (cs : List Call) (R Dacc : ℕ → Prop), CallsMatch σ cs ks outs →
        LowDef κ rd → MemL rd L → MemL rd (Kid.lins ks) → RegionsOk R Dacc ks outs →
        KidsFromInT coreProgram fs cert rd σ R Dacc cs Ts (fp + fs f + sizes.sum) N
          (fun i => Dacc i ∨ outRegion ks outs i))
    (hD : ∀ i, D i → RegionL Lb i ∨ outRegion ks outs i)
    {rd : Reader} (hlow : LowDef κ rd) (hL : MemL rd L) (hLk : MemL rd (Kid.lins ks)) {σ : Val} {C : CallRel}
    (hp : fn.params.map σ = args) (hh : Stmt.HoldsList C rd σ fn.body False (fun r => r = rets))
    (hwk : ∀ es vs, walk σ fn.body = .ret es vs → WalkAt fs cert f fp sizes (RegionL Lin) ks outs σ es)
    (hQ : Q σ) :
    RelAtInT coreProgram fs cert rd (RegionL Lin) D fp (fs f + sizes.sum + N) f args rets
      (Budget.NodeHonest coreProgram f Q (fun σ ↦ calls (retEvs fn σ)) (fun _ ↦ sizes) Ts) := by
  have hsat := walk_sat (P := coreProgram) fn.body (coreProgram_wf fn (List.mem_of_find?_eq_some hf)) hh
  obtain ⟨es, vs, hw⟩ : ∃ es vs, walk σ fn.body = .ret es vs := by
    match walk σ fn.body, hsat with
    | .ret es vs, _ => exact ⟨es, vs, rfl⟩
    | .fall _, h => exact h.2.elim
    | .stuck, h => exact h.elim
  rw [hw] at hsat
  obtain ⟨hal, hbuf, haddr, hcm, hld⟩ := hwk es vs hw
  subst hal
  have hown : ∀ i, RegionL Lb i → ownData cert fp (fp + fs f) f (allocs σ es) es i :=
    fun i hi => Or.inl (hLb i hi)
  have hk := hK rd σ (calls es) (fun i => RegionL Lin i ∨ ownData cert fp (fp + fs f) f (allocs σ es) es i)
    (fun _ => False) hcm hlow hL hLk
    (regionsOk_of fun k hk ht i hi => Or.inl ((hkr k hk ht i hi).imp_right (hown i)))
  obtain ⟨t, ht, ks', rfl, hkT⟩ := relAtInWT_of_walk (P := coreProgram) (R := RegionL Lin) (D := D)
    (Dk := fun i => False ∨ outRegion ks outs i) coreProgram_wf hf (Or.inl hl) hp hw hsat.2
    (fun e he => (hsat.1 e he).1) hbuf haddr Ts hk
    (fun A hA => by
      obtain ⟨i, hi, h | h⟩ := hld A hA
      · exact ⟨i, hi, Or.inr (Or.inl h)⟩
      · exact ⟨i, hi, Or.inl h⟩)
    (fun i hi => (hD i hi).imp (hown i) Or.inr)
  refine ⟨_, ht, σ, ks', rfl, hQ, fun fn' es' vs' hf' hw' => ?_,
    by beta_reduce; rw [retEvs_of_walk hw, callsMatch_length' hcm]; exact hkl,
    by beta_reduce; rw [retEvs_of_walk hw]; exact hkT⟩
  rw [hf] at hf'
  cases hf'
  beta_reduce
  rw [retEvs_of_walk hw]
  rw [hw] at hw'
  cases hw'
  rfl

/-- **A function that is not a loop, complete, placed, by a node of honest shape, within a
bound**, from a valuation its body holds on at every frame pointer and memory, and its path: the
frame, the `HeapBuf`s `sizes` holding `own fp` (the cells it writes), the callees' bounds `Bs`
(`kidsBoundL`, at most `KB`). -/
theorem completeAt_walkDTBR {f : FnId} {fn : Fn} (hf : coreProgram.find? f = some fn)
    (hl : coreProgram.loop f = false) (κ : ℕ) (Lin : Layout) (args rets : List E)
    (sizes : List ℕ) (own : ℕ → List (List E))
    (hown : ∀ fp, List.Forall₂ (fun c s => c.length ≤ s) (own fp) sizes) (kids : ℕ → List Kid)
    (Q : Reader → Val → Prop) (Ts : List (Tree → Prop)) (Bs : List ℕ) (KB : ℕ)
    (hkc : ∀ fp, KidsDTB fs cert κ (kids fp) Ts Bs) (hKB : ∀ fp, kidsBoundL fs (kids fp) Bs ≤ KB)
    (hkl : ∀ fp, (kids fp).length ≤ Ts.length)
    (hkr : ∀ fp, ∀ k ∈ kids fp, k.taken = true → ∀ i, RegionL k.Lin i →
      RegionL Lin i ∨ RegionL (bufL (fp + fs f) sizes (own fp)) i)
    (hkm : ∀ fp rd, MemL rd (bufL (fp + fs f) sizes (own fp)) → MemL rd Lin → ∀ k ∈ kids fp,
      MemL rd k.Lin)
    (hσ : ∀ fp (outs : List (List E × Layout)), OutsOk (kids fp) outs → ∀ rd, LowDef κ rd →
      MemL rd (bufL (fp + fs f) sizes (own fp)) → MemL rd Lin →
      ∃ (σ : Val) (C : CallRel), fn.params.map σ = args ∧
        Stmt.HoldsList C rd σ fn.body False (fun r => r = rets) ∧
        (∀ es vs, walk σ fn.body = .ret es vs →
          WalkAt fs cert f fp sizes (RegionL Lin) (kids fp) outs σ es) ∧ Q rd σ) :
    CompleteAtDTBR fs cert κ f Lin args (Returns rets)
      (fun rd ↦ Budget.NodeHonest coreProgram f (Q rd) (fun σ ↦ calls (retEvs fn σ)) (fun _ ↦ sizes) Ts)
      (fs f + sizes.sum + KB) := by
  intro fp
  obtain ⟨N, L, outs, hNB, ho, hW, hD, -, hK⟩ := kidsFromInT_of_kidsDTB (fs := fs) (cert := cert) κ
    (kids fp) Ts Bs (hkc fp) (fp + fs f + sizes.sum)
  refine ⟨fs f + sizes.sum + N, bufL (fp + fs f) sizes (own fp) ++ L, rets, [],
    by have := hKB fp; omega, ⟨rfl, rfl⟩, ?_,
    by simpa using disj_append (bufL_disj _ _ _ (hown fp)) hD (bufL_within _ _ _ (hown fp)) hW le_rfl,
    fun rd hlow hL => ?_⟩
  · simp only [List.nil_append, within_append]
    exact ⟨(bufL_within _ _ _ (hown fp)).mono (by omega) (by omega), hW.mono (by omega) (by omega)⟩
  simp only [List.nil_append] at hL
  obtain ⟨hLm, hLin⟩ := Main.memL_append.mp hL
  obtain ⟨hB, hLk⟩ := Main.memL_append.mp hLm
  obtain ⟨σ, C, hp, hh, hwk, hQ⟩ := hσ fp outs ho rd hlow hB hLin
  exact relAtInT_walk hf hl (bufL_region _ _ _ (hown fp)) (hkl fp) (hkr fp) hK
    (fun i hi => by obtain ⟨q, hq, _⟩ := hi; simp at hq) hlow hLk (memL_lins (hkm fp rd hB hLin)) hp hh hwk hQ

/-- **`completeAt_walkDTBR` returning its buffers**: the caller reads `own fp` as the function's
output layout `Res (rets fp) (bufL ..)`. -/
theorem completeAt_walkOutDTBR {f : FnId} {fn : Fn} (hf : coreProgram.find? f = some fn)
    (hl : coreProgram.loop f = false) (κ : ℕ) (Lin : Layout) (args : List E) (rets : ℕ → List E)
    (Res : List E → Layout → Prop) (sizes : List ℕ) (own : ℕ → List (List E))
    (hown : ∀ fp, List.Forall₂ (fun c s => c.length ≤ s) (own fp) sizes)
    (hout : ∀ fp, Res (rets fp) (bufL (fp + fs f) sizes (own fp))) (kids : ℕ → List Kid)
    (Q : Reader → Val → Prop) (Ts : List (Tree → Prop)) (Bs : List ℕ) (KB : ℕ)
    (hkc : ∀ fp, KidsDTB fs cert κ (kids fp) Ts Bs) (hKB : ∀ fp, kidsBoundL fs (kids fp) Bs ≤ KB)
    (hkl : ∀ fp, (kids fp).length ≤ Ts.length)
    (hkr : ∀ fp, ∀ k ∈ kids fp, k.taken = true → ∀ i, RegionL k.Lin i →
      RegionL Lin i ∨ RegionL (bufL (fp + fs f) sizes (own fp)) i)
    (hkm : ∀ fp rd, MemL rd (bufL (fp + fs f) sizes (own fp)) → MemL rd Lin → ∀ k ∈ kids fp,
      MemL rd k.Lin)
    (hσ : ∀ fp (outs : List (List E × Layout)), OutsOk (kids fp) outs → ∀ rd, LowDef κ rd →
      MemL rd (bufL (fp + fs f) sizes (own fp)) → MemL rd Lin →
      ∃ (σ : Val) (C : CallRel), fn.params.map σ = args ∧
        Stmt.HoldsList C rd σ fn.body False (fun r => r = rets fp) ∧
        (∀ es vs, walk σ fn.body = .ret es vs →
          WalkAt fs cert f fp sizes (RegionL Lin) (kids fp) outs σ es) ∧ Q rd σ) :
    CompleteAtDTBR fs cert κ f Lin args Res
      (fun rd ↦ Budget.NodeHonest coreProgram f (Q rd) (fun σ ↦ calls (retEvs fn σ)) (fun _ ↦ sizes) Ts)
      (fs f + sizes.sum + KB) := by
  intro fp
  obtain ⟨N, L, outs, hNB, ho, hW, hD, -, hK⟩ := kidsFromInT_of_kidsDTB (fs := fs) (cert := cert) κ
    (kids fp) Ts Bs (hkc fp) (fp + fs f + sizes.sum)
  refine ⟨fs f + sizes.sum + N, L, rets fp, bufL (fp + fs f) sizes (own fp),
    by have := hKB fp; omega, hout fp, ?_,
    disj_append (bufL_disj _ _ _ (hown fp)) hD (bufL_within _ _ _ (hown fp)) hW le_rfl,
    fun rd hlow hL => ?_⟩
  · simp only [within_append]
    exact ⟨(bufL_within _ _ _ (hown fp)).mono (by omega) (by omega), hW.mono (by omega) (by omega)⟩
  obtain ⟨hLm, hLin⟩ := Main.memL_append.mp hL
  obtain ⟨hB, hLk⟩ := Main.memL_append.mp hLm
  obtain ⟨σ, C, hp, hh, hwk, hQ⟩ := hσ fp outs ho rd hlow hB hLin
  exact relAtInT_walk hf hl (bufL_region _ _ _ (hown fp)) (hkl fp) (hkr fp) hK (fun i hi => Or.inl hi)
    hlow hLk (memL_lins (hkm fp rd hB hLin)) hp hh hwk hQ

/-! ## Loops -/

/-- **A returning loop iteration placed at frame `fp`, its own words from `c`**: its `HeapBuf`s are
`sizes` from `c`; its frame runs in its frame; its calls are the callees `ks` with results `outs`,
then the tail call of `f` on `args'`, entered iff `tk`, returning nothing; its loads read `R` or its
own data. -/
def WalkAtL (cert : FnId → V → ℕ) (f : FnId) (fp c : ℕ) (sizes : List ℕ)
    (R : ℕ → Prop) (ks : List Kid) (outs : List (List E × Layout)) (tk : Bool) (args' : List E)
    (σ : Val) (es : List Ev) : Prop :=
  allocs σ es = sizes ∧
    (allocDsts es).map σ = (bases c sizes).map (fun b => ofK (addressOfIndex b)) ∧
    (∀ q ∈ addrs es, σ q.1 = ofK (addressOfIndex (fp + cert f q.2))) ∧
    (∃ cs ct, calls es = cs ++ [ct] ∧ CallsMatch σ cs ks outs ∧ ct.f = f ∧ ct.taken = tk ∧
      ct.args.map σ = args' ∧ ct.rets = []) ∧
    ∀ A ∈ loadAddrs σ es, ∃ i, A = addressOfIndex i ∧ (R i ∨ ownData cert fp c f sizes es i)

/-- **One loop iteration, complete, placed, by a node of honest shape**: its frame, its `HeapBuf`s
`sizes` holding `own c` (the cells it writes when its words start at `c`), its callees within
`KB`, then the rest of the loop (`completeAtL_tail`: unless `last`, the iterations from the tail
call's arguments `args'` within `Bt`, by a tree of `Tt`). -/
theorem completeAtL_walkStep {f : FnId} {fn : Fn} (hf : coreProgram.find? f = some fn)
    (hl : coreProgram.loop f = true) (κ : ℕ) (Lin : Layout) (args args' : List E) (last : Prop)
    [Decidable last] (sizes : List ℕ) (own : ℕ → List (List E))
    (hown : ∀ c, List.Forall₂ (fun c s => c.length ≤ s) (own c) sizes) (kids : ℕ → List Kid)
    (Q : Val → Prop) (Ts : List (Tree → Prop)) (Tt : Tree → Prop) (Bs : List ℕ) (KB Bt : ℕ)
    (hkc : ∀ c, KidsDTB fs cert κ (kids c) Ts Bs) (hKB : ∀ c, kidsBoundL fs (kids c) Bs ≤ KB)
    (hkl : ∀ c, (kids c).length = Ts.length)
    (hkr : ∀ c, ∀ k ∈ kids c, k.taken = true → ∀ i, RegionL k.Lin i →
      RegionL Lin i ∨ RegionL (bufL c sizes (own c)) i)
    (hkm : ∀ c rd, MemL rd (bufL c sizes (own c)) → MemL rd Lin → ∀ k ∈ kids c, MemL rd k.Lin)
    (htail : ¬ last → CompleteAtL fs cert κ f Lin args' (Returns []) Tt (· ≤ Bt))
    (htk : fs (tailKey f) ≤ Bt)
    (hσ : ∀ fp c (outs : List (List E × Layout)), OutsOk (kids c) outs → ∀ rd, LowDef κ rd →
      MemL rd (bufL c sizes (own c)) → MemL rd Lin →
      ∃ (σ : Val) (C : CallRel), fn.params.map σ = args ∧
        Stmt.HoldsList C rd σ fn.body False (fun r => r = []) ∧
        (∀ es vs, walk σ fn.body = .ret es vs →
          WalkAtL cert f fp c sizes (RegionL Lin) (kids c) outs (decide (¬ last)) args' σ es) ∧ Q σ) :
    CompleteAtL fs cert κ f Lin args (Returns [])
      (Budget.NodeHonest coreProgram f Q (fun σ ↦ calls (retEvs fn σ)) (fun _ ↦ sizes) (Ts ++ [Tt]))
      (· ≤ (fs f + sizes.sum + KB) + Bt) := by
  obtain ⟨Bt', hRest⟩ := completeAtL_tail (fs := fs) (cert := cert) (g := f) (last := last) htail
  refine ⟨fs f + Bt', fun fp c hc => ?_⟩
  obtain ⟨N, L, outs, hNB, ho, hW, hD, -, hK⟩ := kidsFromInT_of_kidsDTB (fs := fs) (cert := cert) κ
    (kids c) Ts Bs (hkc c) (c + sizes.sum)
  obtain ⟨nt, Lt, hlt, hBdt, hWt, hDt, hRt⟩ := hRest (fp + fs f) (c + sizes.sum + N) (by omega)
  have hWb := bufL_within c sizes (own c) (hown c)
  have hDb := bufL_disj c sizes (own c) (hown c)
  refine ⟨sizes.sum + N + nt, bufL c sizes (own c) ++ L ++ Lt, [], [], ?_, ⟨rfl, rfl⟩, ?_, ?_,
    fun rd hlow hm => ?_⟩
  · have := hKB c
    by_cases hlast : last
    · obtain ⟨rfl, rfl⟩ := hlt hlast
      show _ ≤ _
      omega
    · have := hBdt hlast
      show _ ≤ _
      omega
  · rw [List.nil_append, within_append, within_append]
    exact ⟨⟨hWb.mono le_rfl (by omega), hW.mono (by omega) (by omega)⟩, hWt.mono (by omega) (by omega)⟩
  · rw [List.nil_append]
    exact disj_append (disj_append hDb hD hWb hW le_rfl) hDt
      (show Within (bufL c sizes (own c) ++ L) c (sizes.sum + N) from
        within_append.mpr ⟨hWb.mono le_rfl (by omega), hW.mono (by omega) (by omega)⟩) hWt (by omega)
  simp only [List.nil_append] at hm
  obtain ⟨hm1, hLin⟩ := Main.memL_append.mp hm
  obtain ⟨hm2, hmt⟩ := Main.memL_append.mp hm1
  obtain ⟨hB, hLk⟩ := Main.memL_append.mp hm2
  have ht := hRt rd hlow (Main.memL_append.mpr ⟨hmt, hLin⟩)
  obtain ⟨σ, C, hp, hh, hwk, hQ⟩ := hσ fp c outs ho rd hlow hB hLin
  have hsat := walk_sat (P := coreProgram) fn.body (coreProgram_wf fn (List.mem_of_find?_eq_some hf)) hh
  obtain ⟨es, vs, hw⟩ : ∃ es vs, walk σ fn.body = .ret es vs := by
    match walk σ fn.body, hsat with
    | .ret es vs, _ => exact ⟨es, vs, rfl⟩
    | .fall _, h => exact h.2.elim
    | .stuck, h => exact h.elim
  rw [hw] at hsat
  obtain ⟨hal, hbuf, haddr, ⟨cs, ct, hcs, hcm, hctf, hctt, hcta, hctr⟩, hld⟩ := hwk es vs hw
  have hown' : ∀ i, RegionL (bufL c sizes (own c)) i → ownData cert fp c f sizes es i :=
    fun i hi => Or.inl (bufL_region _ _ _ (hown c) i hi)
  have hk := hK rd σ cs (fun i => RegionL Lin i ∨ ownData cert fp c f sizes es i)
    (fun _ => False) hcm hlow hLk (memL_lins (hkm c rd hB hLin))
    (regionsOk_of fun k hk ht i hi => Or.inl ((hkr c k hk ht i hi).imp_right (hown' i)))
  have htail' : if ct.taken then
      RelAtInCT coreProgram fs cert rd (RegionL Lin) (RegionL []) (fp + fs f) (c + (allocs σ es).sum + N) Bt' nt
        ct.f (ct.args.map σ) (ct.rets.map σ) Tt
    else Bt' = fs (tailKey ct.f) ∧ nt = 0 := by
    rw [hal, hctt, hctf, hcta, hctr]
    exact ht
  subst hal
  obtain ⟨t, ht', ks', he, hkT⟩ := relAtInWT_of_walk_loop (P := coreProgram) (R := RegionL Lin)
    (D := RegionL []) (Dk := fun i => False ∨ outRegion (kids c) outs i) (Rt := RegionL Lin) (Dt := RegionL [])
    (Ts := Ts) (Tt := Tt) coreProgram_wf hf hl hp hw hsat.2 (fun e he => (hsat.1 e he).1) hcs htail' hbuf haddr
    (by rw [callsMatch_length' hcm, hkl c]) hk (fun i hi => Or.inl hi)
    (fun A hA => by
      obtain ⟨i, hi, h | h⟩ := hld A hA
      · exact ⟨i, hi, Or.inr (Or.inl h)⟩
      · exact ⟨i, hi, Or.inl h⟩)
    (fun i hi => by obtain ⟨q, hq, _⟩ := hi; simp at hq)
  refine ⟨t, ht', σ, ks', he, hQ, fun fn' es' vs' hf' hw' => ?_, ?_, ?_⟩
  · rw [hf] at hf'
    cases hf'
    beta_reduce
    rw [retEvs_of_walk hw]
    rw [hw] at hw'
    cases hw'
    rfl
  · beta_reduce
    rw [retEvs_of_walk hw, hcs, List.length_append, List.length_append, callsMatch_length' hcm, hkl c]
    rfl
  · beta_reduce
    rw [retEvs_of_walk hw]
    exact hkT

/-- **Loop iterations from `i`, `t` of them**, iteration `i` by a tree of `S i` given the rest's
predicate; none past the last. -/
def iterT (S : ℕ → (Tree → Prop) → Tree → Prop) : ℕ → ℕ → Tree → Prop
  | 0, _ => fun _ => False
  | t + 1, i => S i (iterT S t (i + 1))

/-- **A loop of `r` iterations, complete**, from each iteration complete within `K` and the rest
(`completeAtL_walkStep`): iterations `i` to `r - 1`, on the arguments `argsOf i`, within
`(r - i) · K` and a tail frame. -/
theorem completeAtL_iter {κ : ℕ} {f : FnId} {Lin : Layout} {r K : ℕ} (argsOf : ℕ → List E)
    (S : ℕ → (Tree → Prop) → Tree → Prop)
    (hstep : ∀ i, i < r → ∀ (Tt : Tree → Prop) (Bt : ℕ),
      (i + 1 < r → CompleteAtL fs cert κ f Lin (argsOf (i + 1)) (Returns []) Tt (· ≤ Bt)) →
      fs (tailKey f) ≤ Bt → CompleteAtL fs cert κ f Lin (argsOf i) (Returns []) (S i Tt) (· ≤ K + Bt)) :
    ∀ t i, i + 1 + t = r →
      CompleteAtL fs cert κ f Lin (argsOf i) (Returns []) (iterT S (t + 1) i)
        (· ≤ (t + 1) * K + fs (tailKey f)) := by
  intro t
  induction t with
  | zero =>
    intro i hi
    exact (hstep i (by omega) _ _ (fun h => absurd h (by omega)) le_rfl).mono
      (fun x hx => by omega) fun _ h => h
  | succ t ih =>
    intro i hi
    exact (hstep i (by omega) _ _ (fun _ => ih (i + 1) (by omega)) (Nat.le_add_left _ _)).mono
      (fun x hx => by rw [Nat.succ_mul]; omega) fun _ h => h

/-! ## From a linked reference function -/

section Ref

open LeanVM.Guest.Ref
open Common.Parameters

variable {X : Type} [DecidableEq X]

/-- The call relation that holds of every call. -/
def trueRel : CallRel := fun _ _ _ => True

omit [DecidableEq X] in
mutual
/-- A command that holds holds with its calls dropped. -/
theorem Cmd.satC_true {rd : Reader} {ρ : X → E} : ∀ c : Cmd X, c.Sat rd ρ → c.SatC trueRel rd ρ
  | .call .., _ => trivial
  | .ifNz _ z n, h => by
    rw [Cmd.Sat] at h
    rw [Cmd.SatC]
    exact ⟨h.1, fun h0 => Cmd.satListC_true z (h.2.1 h0), fun h0 => Cmd.satListC_true n (h.2.2 h0)⟩
  | .match_ _ arms, h => by
    rw [Cmd.Sat] at h
    rw [Cmd.SatC]
    exact Cmd.satArmsC_true arms _ _ h
  | .load .., h | .hash2 .., h | .eq .., h | .range .., h | .keccak .., h
  | .inK .., h => by
    rw [Cmd.Sat] at h
    rw [Cmd.SatC]
    exact h

/-- **A block that holds holds with its calls dropped.** -/
theorem Cmd.satListC_true {rd : Reader} {ρ : X → E} :
    ∀ cs : List (Cmd X), Cmd.SatList rd ρ cs → Cmd.SatListC trueRel rd ρ cs
  | [], _ => trivial
  | c :: cs, h => ⟨Cmd.satC_true c h.1, Cmd.satListC_true cs h.2⟩

theorem Cmd.satArmsC_true {rd : Reader} {ρ : X → E} : ∀ (arms : List (List (Cmd X))) (j : Nat) (w : E),
    Cmd.SatArms rd ρ w j arms → Cmd.SatArmsC trueRel rd ρ w j arms
  | [], _, _, h => h
  | a :: as, j, w, h => by
    rw [Cmd.SatArms] at h
    rw [Cmd.SatArmsC]
    exact h.imp (fun h => ⟨h.1, Cmd.satListC_true a h.2⟩) (Cmd.satArmsC_true as (j + 1) w)
end

/-- **A checked map carries a reference valuation to the core function**, its calls under `C`:
the parameters' words and the body, which returns the reference function's returns. -/
theorem Map.checkC_bwd_satC [Coded X] {m : Map X} {fn : Fn} {r : Func X} (h : m.checkC fn r = true)
    {C : CallRel} {rd : Reader} {ρ : X → E} {args rets : List E} (hpar : r.params.map ρ = args)
    (hsat : Cmd.SatListC C rd ρ r.body) (hret : r.rets.map (Tm.eval ρ) = rets) :
    fn.params.map (m.sig ρ) = args ∧ Stmt.HoldsList C rd (m.sig ρ) fn.body False (fun r => r = rets) := by
  obtain ⟨-, K, -, hp, hb⟩ := Map.checkC_parts h
  refine ⟨?_, Map.body_bwd _ _ _ _ hb hsat hret⟩
  rw [← hpar, show fn.params.map (m.sig ρ) = (fn.params.map m.h).map (Tm.eval ρ) from
    (List.map_map ..).symm, hp, List.map_map]
  rfl

/-- **A function linked to a reference function, complete, placed, by a node of honest shape,
within a bound** (`completeAt_walkDTBR`): at every frame pointer and memory holding the caller's
words and the cells `own fp` it writes, a valuation `ρ` of the names satisfies the reference
function's commands, calls dropped, and the core path at `m.sig ρ` is `WalkAt`. -/
theorem completeAt_refDTBR [Coded X] {m : Map X} {r : Func X} {f : FnId} {fn : Fn}
    (hf : coreProgram.find? f = some fn) (hlink : m.checkC fn r = true)
    (hl : coreProgram.loop f = false) (κ : ℕ) (Lin : Layout) (args rets : List E)
    (sizes : List ℕ) (own : ℕ → List (List E))
    (hown : ∀ fp, List.Forall₂ (fun c s => c.length ≤ s) (own fp) sizes) (kids : ℕ → List Kid)
    (Q : Reader → Val → Prop) (Ts : List (Tree → Prop)) (Bs : List ℕ) (KB : ℕ)
    (hkc : ∀ fp, KidsDTB fs cert κ (kids fp) Ts Bs) (hKB : ∀ fp, kidsBoundL fs (kids fp) Bs ≤ KB)
    (hkl : ∀ fp, (kids fp).length ≤ Ts.length)
    (hkr : ∀ fp, ∀ k ∈ kids fp, k.taken = true → ∀ i, RegionL k.Lin i →
      RegionL Lin i ∨ RegionL (bufL (fp + fs f) sizes (own fp)) i)
    (hkm : ∀ fp rd, MemL rd (bufL (fp + fs f) sizes (own fp)) → MemL rd Lin → ∀ k ∈ kids fp,
      MemL rd k.Lin)
    (hρ : ∀ fp (outs : List (List E × Layout)), OutsOk (kids fp) outs → ∀ rd, LowDef κ rd →
      MemL rd (bufL (fp + fs f) sizes (own fp)) → MemL rd Lin →
      ∃ ρ : X → E, r.params.map ρ = args ∧ Cmd.SatListC trueRel rd ρ r.body ∧
        r.rets.map (Tm.eval ρ) = rets ∧
        (∀ es vs, walk (m.sig ρ) fn.body = .ret es vs →
          WalkAt fs cert f fp sizes (RegionL Lin) (kids fp) outs (m.sig ρ) es) ∧ Q rd (m.sig ρ)) :
    CompleteAtDTBR fs cert κ f Lin args (Returns rets)
      (fun rd ↦ Budget.NodeHonest coreProgram f (Q rd) (fun σ ↦ calls (retEvs fn σ)) (fun _ ↦ sizes) Ts)
      (fs f + sizes.sum + KB) :=
  completeAt_walkDTBR hf hl κ Lin args rets sizes own hown kids Q Ts Bs KB hkc hKB hkl hkr hkm
    fun fp outs ho rd hlow hB hLin =>
      let ⟨ρ, hpar, hsat, hret, hwk, hQ⟩ := hρ fp outs ho rd hlow hB hLin
      let h := Map.checkC_bwd_satC hlink hpar hsat hret
      ⟨m.sig ρ, trueRel, h.1, h.2, hwk, hQ⟩

/-- **`completeAt_refDTBR` returning its buffers** (`completeAt_walkOutDTBR`). -/
theorem completeAt_refOutDTBR [Coded X] {m : Map X} {r : Func X} {f : FnId} {fn : Fn}
    (hf : coreProgram.find? f = some fn) (hlink : m.checkC fn r = true)
    (hl : coreProgram.loop f = false) (κ : ℕ) (Lin : Layout) (args : List E) (rets : ℕ → List E)
    (Res : List E → Layout → Prop) (sizes : List ℕ) (own : ℕ → List (List E))
    (hown : ∀ fp, List.Forall₂ (fun c s => c.length ≤ s) (own fp) sizes)
    (hout : ∀ fp, Res (rets fp) (bufL (fp + fs f) sizes (own fp))) (kids : ℕ → List Kid)
    (Q : Reader → Val → Prop) (Ts : List (Tree → Prop)) (Bs : List ℕ) (KB : ℕ)
    (hkc : ∀ fp, KidsDTB fs cert κ (kids fp) Ts Bs) (hKB : ∀ fp, kidsBoundL fs (kids fp) Bs ≤ KB)
    (hkl : ∀ fp, (kids fp).length ≤ Ts.length)
    (hkr : ∀ fp, ∀ k ∈ kids fp, k.taken = true → ∀ i, RegionL k.Lin i →
      RegionL Lin i ∨ RegionL (bufL (fp + fs f) sizes (own fp)) i)
    (hkm : ∀ fp rd, MemL rd (bufL (fp + fs f) sizes (own fp)) → MemL rd Lin → ∀ k ∈ kids fp,
      MemL rd k.Lin)
    (hρ : ∀ fp (outs : List (List E × Layout)), OutsOk (kids fp) outs → ∀ rd, LowDef κ rd →
      MemL rd (bufL (fp + fs f) sizes (own fp)) → MemL rd Lin →
      ∃ ρ : X → E, r.params.map ρ = args ∧ Cmd.SatListC trueRel rd ρ r.body ∧
        r.rets.map (Tm.eval ρ) = rets fp ∧
        (∀ es vs, walk (m.sig ρ) fn.body = .ret es vs →
          WalkAt fs cert f fp sizes (RegionL Lin) (kids fp) outs (m.sig ρ) es) ∧ Q rd (m.sig ρ)) :
    CompleteAtDTBR fs cert κ f Lin args Res
      (fun rd ↦ Budget.NodeHonest coreProgram f (Q rd) (fun σ ↦ calls (retEvs fn σ)) (fun _ ↦ sizes) Ts)
      (fs f + sizes.sum + KB) :=
  completeAt_walkOutDTBR hf hl κ Lin args rets Res sizes own hown hout kids Q Ts Bs KB hkc hKB hkl hkr hkm
    fun fp outs ho rd hlow hB hLin =>
      let ⟨ρ, hpar, hsat, hret, hwk, hQ⟩ := hρ fp outs ho rd hlow hB hLin
      let h := Map.checkC_bwd_satC hlink hpar hsat hret
      ⟨m.sig ρ, trueRel, h.1, h.2, hwk, hQ⟩

/-- **`completeAtL_walkStep` from a linked reference function**: at every frame pointer, start of
its own words and memory, a valuation `ρ` of the names satisfies the reference function's commands,
calls dropped, and the core path at `m.sig ρ` is `WalkAtL`. -/
theorem completeAtL_refStep [Coded X] {m : Map X} {r : Func X} {f : FnId} {fn : Fn}
    (hf : coreProgram.find? f = some fn) (hlink : m.checkC fn r = true)
    (hl : coreProgram.loop f = true) (κ : ℕ) (Lin : Layout) (args args' : List E) (last : Prop)
    [Decidable last] (sizes : List ℕ) (own : ℕ → List (List E))
    (hown : ∀ c, List.Forall₂ (fun c s => c.length ≤ s) (own c) sizes) (kids : ℕ → List Kid)
    (Q : Val → Prop) (Ts : List (Tree → Prop)) (Tt : Tree → Prop) (Bs : List ℕ) (KB Bt : ℕ)
    (hkc : ∀ c, KidsDTB fs cert κ (kids c) Ts Bs) (hKB : ∀ c, kidsBoundL fs (kids c) Bs ≤ KB)
    (hkl : ∀ c, (kids c).length = Ts.length)
    (hkr : ∀ c, ∀ k ∈ kids c, k.taken = true → ∀ i, RegionL k.Lin i →
      RegionL Lin i ∨ RegionL (bufL c sizes (own c)) i)
    (hkm : ∀ c rd, MemL rd (bufL c sizes (own c)) → MemL rd Lin → ∀ k ∈ kids c, MemL rd k.Lin)
    (htail : ¬ last → CompleteAtL fs cert κ f Lin args' (Returns []) Tt (· ≤ Bt))
    (htk : fs (tailKey f) ≤ Bt)
    (hρ : ∀ fp c (outs : List (List E × Layout)), OutsOk (kids c) outs → ∀ rd, LowDef κ rd →
      MemL rd (bufL c sizes (own c)) → MemL rd Lin →
      ∃ ρ : X → E, r.params.map ρ = args ∧ Cmd.SatListC trueRel rd ρ r.body ∧ r.rets.map (Tm.eval ρ) = [] ∧
        (∀ es vs, walk (m.sig ρ) fn.body = .ret es vs →
          WalkAtL cert f fp c sizes (RegionL Lin) (kids c) outs (decide (¬ last)) args' (m.sig ρ) es) ∧
        Q (m.sig ρ)) :
    CompleteAtL fs cert κ f Lin args (Returns [])
      (Budget.NodeHonest coreProgram f Q (fun σ ↦ calls (retEvs fn σ)) (fun _ ↦ sizes) (Ts ++ [Tt]))
      (· ≤ (fs f + sizes.sum + KB) + Bt) :=
  completeAtL_walkStep hf hl κ Lin args args' last sizes own hown kids Q Ts Tt Bs KB Bt hkc hKB hkl hkr hkm
    htail htk fun fp c outs ho rd hlow hB hLin =>
      let ⟨ρ, hpar, hsat, hret, hwk, hQ⟩ := hρ fp c outs ho rd hlow hB hLin
      let h := Map.checkC_bwd_satC hlink hpar hsat hret
      ⟨m.sig ρ, trueRel, h.1, h.2, hwk, hQ⟩

end Ref

end
end LeanVM.Guest.Functions
