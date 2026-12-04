/-
  LeanVM.Guest.B1.KeccakGkr.VkKidsB

  `verify_keccak`'s callees, complete where it places them, within their bounds (`KidsGB`), as
  `completeAt_flatGB` takes them.
-/

module

public import LeanVM.Guest.B1.KeccakGkr.VkCI
public import LeanVM.Guest.B1.KeccakGkr.FlatGB
public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.B1.Exact.VkExact
public import LeanVM.Guest.Exact.FreeVk
public import LeanVM.Guest.B1.KeccakGkr.FlatGI
public import LeanVM.Guest.Budget.BoundedR
public import LeanVM.Guest.Exact.Ok
public import LeanVM.Guest.Exact.Kids
public import LeanVM.Guest.B1.Tables.FlatAtT
import LeanVM.Guest.StmtsAppend
public import LeanVM.Guest.B1.KeccakGkr.LayerCPlaced
public import LeanVM.Guest.B1.Tables.FlatAt
public import LeanVM.Guest.Memory.UniformF
public import LeanVM.Guest.Budget.Bounded
public import LeanVM.Guest.Memory.LoopPre

/-!
# Flat bodies, exact

`exT rd t`: `t` exact at every node on `rd`. `CompleteAtFBT`: `CompleteAtFB` by a tree satisfying a predicate of the
memory; `CompleteAtFB.toFBE`, `CompleteAtB.toDTBE`: a callee of `ExactOk` gains `exT`.

`completeAt_flatOutFBE`: a flat function whose caller's words and result depend on the frame pointer, within a
bound (`CompleteAtFBT`); `completeAt_flatGBE`: `completeAt_flatGB`; both by trees of `exT`, given the honest
valuation's path exact (the former) or the function's paths exact (`PathExactFn`, the latter) and its callees
complete by trees of `exT` (`KidsGBT` for the latter, `kidsFromInT_of_kidsGBT` placing them). The node is
`relAtInT_flat`'s, exact by `exactAt_of_walk` and `everyKids_of_kidsT`.
-/

/-!
# `keccak_layer`, complete and placed within a bound

`layer_completeAtFBE` (`VkKidsB`) bounds the size of the layer's run before the memory, by

  `layerWords fs first y KP KR = fs (layerName first) + (y + 120)
    + (fs (packLoopName first) + ⌊y/8⌋ * KP) + (fs (remLoopName first) + (y % 8) * KR)`:

the layer's frame; its buffers (`allocDyn` of `y` words for the pack challenges, then 77 for the
round records, 11 for the local point, 25 for the next claim's lanes and 7 for its flips); the
eight-round pack loop's call (`⌊y/8⌋` iterations of at most `KP` words each and its run's one
phantom frame `fs (packLoopName first)` when it is entered, that frame alone when it is skipped,
which is when `y < 8`); the remainder loop's likewise (`y % 8` iterations of at most `KR` words and
its frame, its frame alone when `8 ∣ y`).

The hypotheses on the callees are fs-generic: each loop's run's words, per iteration and its one
phantom frame (`TotalLeOn … LoopPre`, the form of `Count.wSKt_totalLeOn`). The proof is
`completeAt_flatOutFBE`'s, the pure callees placed within their bounds by
`completeAtDTB_of_relIn`, the honest valuation `layer_obl`.
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Guest.Memory LeanVM.Guest.Lift LeanVM.Guest.B1.Fwd
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Main (MemL RegionL)
open LeanVM.Protocol.KeccakGkr

@[expose] public section

/-- **`keccak_layer`'s words**: its frame, its buffers (`y + 77 + 11 + 25 + 7`), the eight-round
pack loop's (its frame and `⌊y/8⌋` iterations of at most `KP` words) and the remainder loop's (its
frame and `y % 8` iterations of at most `KR` words). -/
def layerWords (fs : FnId → ℕ) (first y KP KR : ℕ) : ℕ :=
  fs (layerName first) + (y + 120) + (fs (packLoopName first) + y / 8 * KP) +
    (fs (remLoopName first) + y % 8 * KR)

theorem packLoopName_ne_rem (first : ℕ) : packLoopName first ≠ remLoopName first := by
  unfold packLoopName remLoopName; split <;> decide

/-- The callees' bounds: the pack loop's run (its iterations and its one phantom frame), the
remainder loop's. -/
def layerKidBd (fs : FnId → ℕ) (first y KP KR : ℕ) (k : Kid) : ℕ :=
  if k.f = packLoopName first then y / 8 * KP + fs (packLoopName first)
  else y % 8 * KR + fs (remLoopName first)

/-- The words of the layer's callees, an entered one's bound, a skipped one's frame. -/
theorem layerKids_bound (fs : FnId → ℕ) (D : LayerData) (first : ℕ)
    (CL : ClaimLay) (bcur bout tbE b KP KR : ℕ) (htk : ∀ f, fs (tailKey f) ≤ fs f) :
    kidsBound fs (layerKidBd fs first D.y KP KR) (layerKids D first CL bcur bout tbE b) ≤
      fs (packLoopName first) + D.y / 8 * KP +
        (fs (remLoopName first) + D.y % 8 * KR) := by
  have hne := packLoopName_ne_rem first
  simp only [kidsBound, layerKids, layerKidBd, hne.symm, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, ↓reduceIte]
  have h1 := htk (packLoopName first)
  have h2 := htk (remLoopName first)
  split_ifs <;> omega

theorem lt_of_taken {m : ℕ} (h : decide (1 + gen ^ m ≠ 0) = true) : 0 < m := by
  rcases Nat.eq_zero_or_pos m with h0 | h0
  · subst h0
    exact absurd (e_add_eq_zero_iff.mpr (pow_zero gen).symm) (by simpa using h)
  · exact h0

end
end LeanVM.Guest.B1.VerifySub

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
open LeanVM.Guest.B1.Main (Layout MemL RegionL)

@[expose] public section

/-- A tree exact at every node on `rd`. -/
abbrev exT (rd : Reader) (t : Tree) : Prop := t.Every (ExactAt coreProgram rd)

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ}

/-- **`CompleteAtFB` by a tree satisfying a predicate of the memory.** -/
def CompleteAtFBT (fs : FnId → ℕ) (cert : FnId → V → ℕ) (k : ℕ) (f : FnId) (Lin : ℕ → Layout)
    (args : List E) (Out : ℕ → List E → Layout → Prop) (T : Reader → Tree → Prop) (B : ℕ) : Prop :=
  ∀ fp, ∃ (n : ℕ) (Lown : Layout) (rets : List E) (Lout : Layout), n ≤ B ∧ Out fp rets Lout ∧
    Within (Lout ++ Lown) fp n ∧ DisjL (Lout ++ Lown) ∧ ∀ rd, LowDef k rd →
      MemL rd (Lout ++ Lown ++ Lin fp) →
      RelAtInT coreProgram fs cert rd (RegionL (Lin fp)) (RegionL Lout) fp n f args rets (T rd)

theorem CompleteAtFBT.mono_bound {k : ℕ} {f : FnId} {Lin : ℕ → Layout} {args : List E}
    {Out : ℕ → List E → Layout → Prop} {T : Reader → Tree → Prop} {B B' : ℕ}
    (h : CompleteAtFBT fs cert k f Lin args Out T B) (hB : B ≤ B') : CompleteAtFBT fs cert k f Lin args Out T B' :=
  fun fp => let ⟨n, Lown, rets, Lout, hn, ho, hw, hd, hr⟩ := h fp; ⟨n, Lown, rets, Lout, hn.trans hB, ho, hw, hd, hr⟩

/-- **`CompleteAtFBT` without its trees' predicate.** -/
theorem CompleteAtFBT.toFB {k : ℕ} {f : FnId} {Lin : ℕ → Layout} {args : List E}
    {Out : ℕ → List E → Layout → Prop} {T : Reader → Tree → Prop} {B : ℕ}
    (h : CompleteAtFBT fs cert k f Lin args Out T B) : CompleteAtFB fs cert k f Lin args Out B :=
  fun fp => let ⟨n, Lown, rets, Lout, hn, ho, hw, hd, hr⟩ := h fp
    ⟨n, Lown, rets, Lout, hn, ho, hw, hd, fun rd hl hm => (hr rd hl hm).relAtIn⟩

/-- **A callee of `ExactOk` complete within a bound is so by trees of `exT`.** -/
theorem CompleteAtFB.toFBE {k : ℕ} {f : FnId} {Lin : ℕ → Layout} {args : List E}
    {Out : ℕ → List E → Layout → Prop} {B : ℕ} (h : CompleteAtFB fs cert k f Lin args Out B) (hg : ExactOk f) :
    CompleteAtFBT fs cert k f Lin args Out exT B := fun fp =>
  let ⟨n, Lown, rets, Lout, hn, ho, hw, hd, hr⟩ := h fp
  ⟨n, Lown, rets, Lout, hn, ho, hw, hd, fun rd hl hm =>
    let ⟨t, ht⟩ := hr rd hl hm
    ⟨t, ht, every_exact_of_ok hg ht.2.1 ht.1⟩⟩

/-- **A callee of `ExactOk` complete within a bound is so by trees of `exT`.** -/
theorem CompleteAtB.toDTBE {k : ℕ} {f : FnId} {Lin : Layout} {args : List E} {Out : List E → Layout → Prop}
    {B : ℕ} (h : CompleteAtB fs cert k f Lin args Out B) (hg : ExactOk f) :
    CompleteAtDTBR fs cert k f Lin args Out exT B := fun fp =>
  let ⟨n, Lown, rets, Lout, ho, hw, hd, hn, hr⟩ := h fp
  ⟨n, Lown, rets, Lout, hn, ho, hw, hd, fun rd hl hm =>
    let ⟨t, ht⟩ := hr rd hl hm
    ⟨t, ht, every_exact_of_ok hg ht.2.1 ht.1⟩⟩

/-- Calls complete within `bd` by trees of `T` are `KidsDTBR`. -/
theorem kidsDTBR_of (κ : ℕ) (T : Reader → Tree → Prop) (bd : Kid → ℕ) : ∀ ks : List Kid,
    (∀ k ∈ ks, k.taken = true → CompleteAtDTBR fs cert κ k.f k.Lin k.args k.Out T (bd k)) →
    KidsDTBR fs cert κ ks (fun rd => ks.map fun _ => T rd) (ks.map bd)
  | [], _ => trivial
  | k :: ks, h => ⟨fun ht => h k List.mem_cons_self ht,
      kidsDTBR_of κ T bd ks fun k' hk' ht => h k' (List.mem_cons_of_mem _ hk') ht⟩

theorem kidsBoundL_map (bd : Kid → ℕ) : ∀ ks : List Kid, kidsBoundL fs ks (ks.map bd) = kidsBound fs bd ks
  | [] => rfl
  | k :: ks => by
    simp only [kidsBoundL, List.map_cons, List.headD_cons, List.tail_cons, kidsBoundL_map bd ks, kidsBound,
      List.sum_cons]

/-- A node whose path is exact, its callees' trees of `exT`, is of `exT`. -/
theorem every_node_of_exact {rd : Reader} {f : FnId} {fn : Fn} {σ : Val} {es : List Ev} {vs : List V}
    {bufs : List ℕ} {ks : List Tree} {Ts : List (Tree → Prop)} {args rets : List E}
    (hf : coreProgram.find? f = some fn) (hw : walk σ fn.body = .ret es vs) (hex : ∀ e ∈ es, e.Exact rd σ)
    (hv : (Memory.Tree.node f σ bufs ks).Valid coreProgram rd args rets) (hl : (calls es).length ≤ Ts.length)
    (hT : ∀ T ∈ Ts, ∀ t, T t → exT rd t) (hK : KidsT (calls es) Ts ks) :
    exT rd (Memory.Tree.node f σ bufs ks) := by
  obtain ⟨fn', hf', -, es', vs', hw', -, -, hkv⟩ := hv
  rw [hf, Option.some.injEq] at hf'
  subst hf'
  rw [hw, Out.ret.injEq] at hw'
  obtain ⟨rfl, rfl⟩ := hw'
  exact Tree.every_node.mpr ⟨exactAt_of_walk hf hw hex,
    everyKids_of_kidsT hkv hl hK fun _ T hc _ t _ _ hTt => hT T (List.of_mem_zip hc).2 t hTt⟩

/-- **A flat function at the frame pointer, within `fs f + sizes.sum + NB` words, by trees of `exT`**: the honest
valuation's path exact, its callees complete within their bounds `bd` (`kidsBound` at most `NB`) by trees of
`exT`. -/
theorem completeAt_flatOutFBE {f : FnId} {fn : Fn} (hf : coreProgram.find? f = some fn)
    (hl : coreProgram.loop f = false) (κ : ℕ) (Lin : ℕ → Layout) (args : List E)
    (rets : ℕ → List E) (Out : ℕ → List E → Layout → Prop)
    {pre : List Stmt} {vs : List V} (hb : fn.body = pre ⧺ [.ret vs])
    (hst : pre.all Stmt.flat = true) (haddrs : pre.filterMap Main.Stmt.addrS = [])
    (hnl : pre.all noLoadIte = true)
    (sizes : List ℕ) (own : ℕ → List (List E))
    (hown : ∀ fp, List.Forall₂ (fun c s => c.length ≤ s) (own fp) sizes)
    (hout : ∀ fp, Out fp (rets fp) (bufL (fp + fs f) sizes (own fp))) (kids : ℕ → List Kid)
    (bd : Kid → ℕ) (NB : ℕ)
    (hkc : ∀ fp, ∀ k ∈ kids fp, k.taken = true → CompleteAtDTBR fs cert κ k.f k.Lin k.args k.Out exT (bd k))
    (hkB : ∀ fp, kidsBound fs bd (kids fp) ≤ NB)
    (hkr : ∀ fp, ∀ k ∈ kids fp, k.taken = true → ∀ i, RegionL k.Lin i →
      RegionL (Lin fp) i ∨ RegionL (bufL (fp + fs f) sizes (own fp)) i)
    (hkm : ∀ fp rd, MemL rd (bufL (fp + fs f) sizes (own fp)) → MemL rd (Lin fp) → ∀ k ∈ kids fp,
      MemL rd k.Lin)
    (hσ : ∀ fp (outs : List (List E × Layout)), OutsOk (kids fp) outs → ∀ rd, LowDef κ rd →
      MemL rd (bufL (fp + fs f) sizes (own fp)) → MemL rd (Lin fp) →
      ∃ σ : Val, fn.params.map σ = args ∧ (∀ s ∈ pre, DispOk σ s) ∧
        Stmt.HoldsList (coreProgram.Rel rd) rd σ fn.body False (fun r => r = rets fp) ∧
        (pre.filterMap Main.Stmt.allocSz).map (fun x => x.2.elim id fun s => logG (σ s)) = sizes ∧
        ((pre.filterMap Main.Stmt.allocSz).map Prod.fst).map σ =
          (bases (fp + fs f) sizes).map (fun b => ofK (addressOfIndex b)) ∧
        CallsMatch σ ((pre.filterMap (Stmt.callSF σ)).map (Main.mkCall σ)) (kids fp) outs ∧
        (∀ q ∈ pre.filterMap Stmt.loadS, ∃ i, (σ q.1).limb 0 * addressOfIndex q.2 =
            addressOfIndex i ∧
          (RegionL (Lin fp) i ∨ RegionL (bufL (fp + fs f) sizes (own fp)) i)) ∧
        ∀ e ∈ pre.flatMap (flEvs σ), e.Exact rd σ) :
    CompleteAtFBT fs cert κ f Lin args Out exT (fs f + sizes.sum + NB) := by
  intro fp
  obtain ⟨N, L, outs, hNB, ho, hW, hD, -, hK⟩ := kidsFromInT_of_kidsDTBR (fs := fs) (cert := cert) κ
    (kids fp) _ _ (kidsDTBR_of κ exT bd (kids fp) (hkc fp)) (fp + fs f + sizes.sum)
  rw [kidsBoundL_map] at hNB
  refine ⟨fs f + sizes.sum + N, L, rets fp, bufL (fp + fs f) sizes (own fp),
    by have := hkB fp; omega, hout fp, ?_,
    disj_append (bufL_disj _ _ _ (hown fp)) hD (bufL_within _ _ _ (hown fp)) hW le_rfl,
    fun rd hlow hL => ?_⟩
  · simp only [within_append]
    exact ⟨(bufL_within _ _ _ (hown fp)).mono (by omega) (by omega), hW.mono (by omega) (by omega)⟩
  obtain ⟨hLm, hLin⟩ := Main.memL_append.mp hL
  obtain ⟨hB, hLk⟩ := Main.memL_append.mp hLm
  obtain ⟨σ, hp, hdo, hh, hsz, hbuf, hcm, hld, hex⟩ := hσ fp outs ho rd hlow hB hLin
  have hw : walk σ fn.body = .ret (pre.flatMap (flEvs σ)) vs := hb ▸ walk_flat σ vs pre hst hdo
  have hc : calls (pre.flatMap (flEvs σ)) = flatCalls pre σ := (flat_parts σ pre hst).2.2.2.1
  obtain ⟨t, ht, ks, rfl, hkT⟩ := relAtInT_flat (R := RegionL (Lin fp)) hf hl hb hst haddrs (hown fp) hp hdo
    hh hsz hbuf _ (hK rd σ _ _ _ hcm hlow hLk (memL_lins (hkm fp rd hB hLin))
      (regionsOk_of fun k hk ht i hi => Or.inl (hkr fp k hk ht i hi)))
    (fun q hq => (hld q (by rwa [flatMap_loadsEv σ pre hnl] at hq)).imp fun _ h =>
      ⟨h.1, h.2.imp_right Or.inl⟩)
    (fun i hi => Or.inl hi)
  refine ⟨_, ht, every_node_of_exact (Ts := (kids fp).map fun _ => exT rd) hf hw hex ht.2.1
    (by rw [hc, List.length_map]; exact (callsMatch_length hcm).le) (fun T hT t hTt => ?_) (hc ▸ hkT)⟩
  obtain ⟨_, -, rfl⟩ := List.mem_map.mp hT
  exact hTt

/-- The entered calls are complete within their bounds `Bs` (in order), at every prefix of frame pointers, by trees
of `T`. -/
def KidsGBT (fs : FnId → ℕ) (cert : FnId → V → ℕ) (κ : ℕ) (T : Reader → Tree → Prop) :
    List KidG → List ℕ → Prop
  | k :: ks, Bs => (k.taken = true → ∀ ps, CompleteAtFBT fs cert κ k.f (fun p => k.Lin (ps ++ [p]))
      (k.args ps) (fun p => k.Out (ps ++ [p])) T (Bs.headD 0)) ∧ KidsGBT fs cert κ T ks Bs.tail
  | [], _ => True

theorem kidsGBT_of_zip {κ : ℕ} {T : Reader → Tree → Prop} : ∀ {ks : List KidG} {Bs : List ℕ},
    ks.length = Bs.length →
    (∀ kb ∈ ks.zip Bs, kb.1.taken = true → ∀ ps, CompleteAtFBT fs cert κ kb.1.f
      (fun p ↦ kb.1.Lin (ps ++ [p])) (kb.1.args ps) (fun p ↦ kb.1.Out (ps ++ [p])) T kb.2) →
    KidsGBT fs cert κ T ks Bs
  | [], _, _, _ => trivial
  | _ :: _, [], hl, _ => by simp at hl
  | k :: ks, B :: Bs, hl, h =>
    ⟨fun ht ps ↦ h (k, B) (by simp) ht ps,
      kidsGBT_of_zip (by simpa using hl) fun kb hkb ↦ h kb (List.mem_cons_of_mem _ hkb)⟩

theorem kidsGB_zip {κ : ℕ} : ∀ {ks : List KidG} {Bs : List ℕ}, KidsGB fs cert κ ks Bs →
    ∀ kb ∈ ks.zip Bs, kb.1.taken = true → ∀ ps, CompleteAtFB fs cert κ kb.1.f
      (fun p ↦ kb.1.Lin (ps ++ [p])) (kb.1.args ps) (fun p ↦ kb.1.Out (ps ++ [p])) kb.2
  | [], _, _, _, h, _ => by simp at h
  | _ :: _, [], _, _, h, _ => by simp at h
  | k :: ks, B :: Bs, ⟨h1, h2⟩, kb, hkb, ht => by
    rcases List.mem_cons.mp hkb with rfl | hkb
    · exact h1 ht
    · exact kidsGB_zip h2 kb hkb ht

/-- **`kidsFromIn_of_kidsGB` by trees of `T`.** -/
theorem kidsFromInT_of_kidsGBT (κ : ℕ) (T : Reader → Tree → Prop) : ∀ (pre : List ℕ) (ks : List KidG)
    (Bs : List ℕ), KidsGBT fs cert κ T ks Bs →
    ∀ b : ℕ, ∃ (N : ℕ) (L : Layout) (outs : List (List E × Layout)) (fps : List ℕ),
      N ≤ kidsGBound fs ks Bs ∧ fps.length = ks.length ∧ (∀ p ∈ fps, b ≤ p) ∧
      OutsOk (atAllG pre ks fps) outs ∧ Within L b N ∧ DisjL L ∧
      OutsIn (atAllG pre ks fps) outs L ∧
      ∀ (rd : Reader) (σ : Val) (cs : List Call) (R Dacc : ℕ → Prop),
        CallsMatch σ cs (atAllG pre ks fps) outs → LowDef κ rd → MemL rd L →
        MemL rd (Kid.lins (atAllG pre ks fps)) → RegionsOk R Dacc (atAllG pre ks fps) outs →
        KidsFromInT coreProgram fs cert rd σ R Dacc cs (ks.map fun _ => T rd) b N
          (fun i => Dacc i ∨ outRegion (atAllG pre ks fps) outs i)
  | _, [], _, _, b => ⟨0, [], [], [], le_rfl, rfl, fun _ h => by simp at h, trivial, fun _ h => by simp at h,
      disj_nil, trivial, fun rd σ cs R Dacc hc _ _ _ _ => by
      match cs, hc with
      | [], _ => exact ⟨rfl, fun i hi => hi.elim id fun h => h.elim⟩⟩
  | pre, k :: ks, Bs, hok, b => by
    by_cases ht : k.taken = true
    · obtain ⟨n, Lown, rets, Lout, hnB, hout, hw, hd, hrel⟩ := hok.1 ht pre b
      obtain ⟨N, L, outs, fps, hNB, hlen, hge, ho, hW, hD, hI, hK⟩ :=
        kidsFromInT_of_kidsGBT κ T (pre ++ [b]) ks Bs.tail hok.2 (b + n)
      refine ⟨n + N, Lout ++ Lown ++ L, (rets, Lout) :: outs, b :: fps,
        by simp only [kidsGBound, ht, ↓reduceIte]; omega, by simp [hlen],
        fun p hp => ?_, ⟨fun _ => hout, ho⟩, ?_, disj_append hd hD hw hW le_rfl,
        ⟨fun _ q hq => by simp [hq], hI.mono fun q hq => by simp [hq]⟩, ?_⟩
      · rcases List.mem_cons.mp hp with rfl | hp
        · exact le_rfl
        · have := hge p hp; omega
      · rw [within_append]
        exact ⟨hw.mono le_rfl (by omega), hW.mono (by omega) (by omega)⟩
      · intro rd σ cs R Dacc hc hlow hL hLin hRg
        match cs, hc with
        | c :: cs, ⟨hf, hct, hcar, hc⟩ =>
          obtain ⟨hL1, hL2⟩ := Main.memL_append.mp hL
          simp only [atAllG, Kid.lins, List.flatMap_cons] at hLin
          obtain ⟨hLk, hLs⟩ := Main.memL_append.mp hLin
          obtain ⟨hR1, hR2⟩ := hRg
          obtain ⟨ha, hr⟩ := hcar ht
          refine ⟨n, N, RegionL (k.Lin (pre ++ [b])), RegionL Lout, rfl, hR1 ht, ?_, ?_⟩
          · rw [hct]
            simp only [ht, ↓reduceIte, List.map_cons, List.headD_cons]
            rw [hf, ha, hr]
            exact hrel rd hlow (Main.memL_append.mpr ⟨hL1, hLk⟩)
          · refine kidsFromInT_dend cs _ _ _ _ ?_ (hK rd σ cs R _ hc hlow hL2 hLs ?_)
            · intro i hi
              rcases hi with hi | ⟨_, hi⟩ | hi
              · exact Or.inl (Or.inl hi)
              · exact Or.inl (Or.inr ⟨by rw [hct]; exact ht, hi⟩)
              · exact Or.inr hi
            · simpa [hct, atAllG] using hR2
    · obtain ⟨N, L, outs, fps, hNB, hlen, hge, ho, hW, hD, hI, hK⟩ :=
        kidsFromInT_of_kidsGBT κ T (pre ++ [b]) ks Bs.tail hok.2 (b + fs (tailKey k.f))
      refine ⟨fs (tailKey k.f) + N, L, ([], []) :: outs, b :: fps,
        by simp only [kidsGBound, ht, Bool.false_eq_true, ↓reduceIte]; omega, by simp [hlen],
        fun p hp => ?_,
        ⟨fun h => absurd h ht, ho⟩, hW.mono (by omega) (by omega), hD, ⟨fun h => absurd h ht, hI⟩,
        ?_⟩
      · rcases List.mem_cons.mp hp with rfl | hp
        · exact le_rfl
        · have := hge p hp; omega
      intro rd σ cs R Dacc hc hlow hL hLin hRg
      match cs, hc with
      | c :: cs, ⟨hf, hct, _, hc⟩ =>
        simp only [atAllG, Kid.lins, List.flatMap_cons] at hLin
        refine ⟨fs (tailKey k.f), N, fun _ => False, fun _ => False, rfl, fun _ h => h.elim, ?_, ?_⟩
        · have ht' : k.taken = false := by simpa using ht
          rw [hct]
          simp only [ht', Bool.false_eq_true, ↓reduceIte]
          rw [hf]
        · refine kidsFromInT_dend cs _ _ _ _ ?_ (hK rd σ cs R _ hc hlow hL (Main.memL_append.mp hLin).2 ?_)
          · intro i hi
            rcases hi with hi | ⟨h, _⟩ | hi
            · exact Or.inl (Or.inl hi)
            · exact absurd h ht
            · exact Or.inr hi
          · have := hRg.2
            simp only [hct, ht, Bool.false_eq_true, false_and, or_false] at this ⊢
            exact this

/-- **`completeAt_flatGB` by trees of `exT`**: the function's paths exact, its callees within `Bs` by trees of
`exT`. -/
theorem completeAt_flatGBE {f : FnId} {fn : Fn} (hf : coreProgram.find? f = some fn)
    (hl : coreProgram.loop f = false) (hpx : PathExactFn fn) (κ : ℕ) (Lin : Layout) (args rets : List E)
    {pre : List Stmt} {vs : List V} (hb : fn.body = pre ⧺ [.ret vs])
    (hst : pre.all Stmt.flat = true) (haddrs : pre.filterMap Main.Stmt.addrS = [])
    (hnl : pre.all noLoadIte = true)
    (sizes : List ℕ) (own : ℕ → List ℕ → List (List E))
    (hown : ∀ fp fps, List.Forall₂ (fun c s => c.length ≤ s) (own fp fps) sizes)
    (kids : ℕ → List KidG) (Bs : List ℕ) (NB : ℕ) (hkc : ∀ fp, KidsGBT fs cert κ exT (kids fp) Bs)
    (hkB : ∀ fp, kidsGBound fs (kids fp) Bs ≤ NB)
    (hσ : ∀ fp (fps : List ℕ) (outs : List (List E × Layout)), fps.length = (kids fp).length →
      (∀ p ∈ fps, fp + fs f + sizes.sum ≤ p) → OutsOk (atAllG [] (kids fp) fps) outs →
      ∀ rd, LowDef κ rd → MemL rd (bufL (fp + fs f) sizes (own fp fps)) → MemL rd Lin →
      MemL rd (takenOuts (atAllG [] (kids fp) fps) outs) →
      MemL rd (Kid.lins (atAllG [] (kids fp) fps)) ∧
      RegionsOk (fun i => RegionL Lin i ∨ RegionL (bufL (fp + fs f) sizes (own fp fps)) i)
        (fun _ => False) (atAllG [] (kids fp) fps) outs ∧
      ∃ σ : Val, fn.params.map σ = args ∧ (∀ s ∈ pre, DispOk σ s) ∧
        Stmt.HoldsList (fun _ _ _ => True) rd σ fn.body False (fun r => r = rets) ∧
        (pre.filterMap Main.Stmt.allocSz).map (fun x => x.2.elim id fun s => logG (σ s)) = sizes ∧
        ((pre.filterMap Main.Stmt.allocSz).map Prod.fst).map σ =
          (bases (fp + fs f) sizes).map (fun b => ofK (addressOfIndex b)) ∧
        CallsMatch σ ((pre.filterMap (Stmt.callSF σ)).map (Main.mkCall σ))
          (atAllG [] (kids fp) fps) outs ∧
        ∀ q ∈ pre.filterMap Stmt.loadS, ∃ i, (σ q.1).limb 0 * addressOfIndex q.2 =
            addressOfIndex i ∧
          (RegionL Lin i ∨ RegionL (bufL (fp + fs f) sizes (own fp fps)) i ∨
            outRegion (atAllG [] (kids fp) fps) outs i)) :
    CompleteAtDTBR fs cert κ f Lin args (Returns rets) exT (fs f + sizes.sum + NB) := by
  intro fp
  obtain ⟨N, L, outs, fps, hNB, hlen, hge, ho, hW, hD, hI, hK⟩ := kidsFromInT_of_kidsGBT (fs := fs)
    (cert := cert) κ exT [] (kids fp) Bs (hkc fp) (fp + fs f + sizes.sum)
  have hdj := disj_append (bufL_disj _ _ _ (hown fp fps)) hD (bufL_within _ _ _ (hown fp fps)) hW
    le_rfl
  refine ⟨fs f + sizes.sum + N, bufL (fp + fs f) sizes (own fp fps) ++ L, rets, [],
    by have := hkB fp; omega, ⟨rfl, rfl⟩, ?_, by simpa using hdj, fun rd hlow hL => ?_⟩
  · simp only [List.nil_append, within_append]
    exact ⟨(bufL_within _ _ _ (hown fp fps)).mono (by omega) (by omega),
      hW.mono (by omega) (by omega)⟩
  simp only [List.nil_append] at hL
  obtain ⟨hLm, hLin⟩ := Main.memL_append.mp hL
  obtain ⟨hB, hLk⟩ := Main.memL_append.mp hLm
  have hto : MemL rd (takenOuts (atAllG [] (kids fp) fps) outs) :=
    fun q hq => hLk q (takenOuts_sub hI q hq)
  obtain ⟨hlins, hreg, σ, hp, hdo, hh, hsz, hbuf, hcm, hld⟩ :=
    hσ fp fps outs hlen hge ho rd hlow hB hLin hto
  have hw : walk σ fn.body = .ret (pre.flatMap (flEvs σ)) vs := hb ▸ walk_flat σ vs pre hst hdo
  have hc : calls (pre.flatMap (flEvs σ)) = flatCalls pre σ := (flat_parts σ pre hst).2.2.2.1
  have hsat := walk_sat (P := coreProgram) fn.body (coreProgram_wf fn (List.mem_of_find?_eq_some hf)) hh
  rw [hw] at hsat
  obtain ⟨t, ht, ks, rfl, hkT⟩ := relAtInT_flat (R := RegionL Lin) (D := RegionL []) hf hl hb hst haddrs
    (hown fp fps) hp hdo hh hsz hbuf _ (hK rd σ _ _ _ hcm hlow hLk hlins hreg)
    (fun q hq => (hld q (by rwa [flatMap_loadsEv σ pre hnl] at hq)).imp fun _ h =>
      ⟨h.1, h.2.imp_right (Or.imp_right Or.inr)⟩)
    (fun i hi => by obtain ⟨q, hq, _⟩ := hi; simp at hq)
  refine ⟨_, ht, every_node_of_exact (Ts := (kids fp).map fun _ => exT rd) hf hw
    (hpx rd σ _ vs hw fun e he => (hsat.1 e he).1) ht.2.1
    (by
      rw [hc, List.length_map]
      exact (callsMatch_length hcm).trans_le (by rw [atAllG_length, hlen, Nat.min_self]))
    (fun T hT t hTt => ?_) (hc ▸ hkT)⟩
  obtain ⟨_, -, rfl⟩ := List.mem_map.mp hT
  exact hTt

end
end LeanVM.Guest.B1

/-!
# `keccak_layer`, exact

`layer_completeAtFBE`: the layer complete and placed within `layerWords` (`LayerCPlacedB`), by a tree exact at every
node (`completeAt_flatOutFBE`): the honest valuation's path exact (`layer_obl`: the inlined `grind_check`'s windows the
word's), the two loops exact for free.
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Guest.Memory LeanVM.Guest.Lift LeanVM.Guest.B1.Fwd
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Main (MemL RegionL)
open LeanVM.Protocol.KeccakGkr

@[expose] public section

theorem packLoop_exactOk (first : ℕ) : ExactOk (packLoopName first) := by
  unfold packLoopName
  split
  · exact .free layer1_loop0_exactFree
  · exact .free layer0_loop0_exactFree

theorem remLoop_exactOk (first : ℕ) : ExactOk (remLoopName first) := by
  unfold remLoopName
  split
  · exact .free layer1_loop1_exactFree
  · exact .free layer0_loop1_exactFree

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ}

/-- **The layer complete and placed within `layerWords`**, by a tree exact at every node. -/
theorem layer_completeAtFBE {first : ℕ} (hf : first < 2) {κ : ℕ} (hκ : 11 ≤ κ) (D : LayerData)
    (CL : ClaimLay) (bcur bout tbE : ℕ) {p0 p1 iota st : E} {KP KR : ℕ}
    (hP : TotalLeOn coreProgram fs (packLoopName first) LoopPre
      fun a ↦ logG (a.getD 1 0) * KP + fs (packLoopName first))
    (hR : TotalLeOn coreProgram fs (remLoopName first) LoopPre
      fun a ↦ logG (a.getD 1 0) * KR + fs (remLoopName first))
    (hcl : D.cap.length = 5)
    (hw : first = 1 → (p0, p1) = Keccak.scalarCells D.w0 dsObserve)
    (hy1 : 1 ≤ D.y) (hy30 : D.y ≤ 30) (hpl : D.product.length = 47)
    (hpm : D.packMsgs.length = D.y) (hlm : D.localMsgs.length = 11)
    (hproj : projectedOf D.c D.product + iota * sumE D.c.mu = D.c.value)
    (hgrind : ((D.s0 first).absorbAll D.product dsObserve).GrindOk sGrindBits D.nonce)
    (hfin : LayerFinal D.c (D.s0 first) D.product D.nonce D.packMsgs D.localMsgs D.t)
    (hCL : CL.Ok first D.c D.y) (htk : ∀ f, fs (tailKey f) ≤ fs f) :
    CompleteAtFBT fs cert κ (layerName first)
      (fun fp ↦ layerLin D first CL bcur bout tbE (fp + fs (layerName first)))
      (D.cap ++ [p0, p1, ptr bcur, gen ^ D.y, gen ^ (D.y / 8), gen ^ (D.y % 8), ptr CL.bclaim,
        ptr bout, iota, ptr tbE, st])
      (fun fp rets Lout ↦ rets = D.rets first (ptr bcur) ∧
        Lout = layerBufs D first (ptr bcur) (fp + fs (layerName first)))
      exT (layerWords fs first D.y KP KR) := by
  obtain ⟨fn, hfind, hbody, hparams⟩ := layer_fn hf
  obtain ⟨hflat, haddrs, -, -, -, -⟩ := layerPre_kernel hf
  have hlocL : (D.locPt first).length = 11 := by
    rw [LayerData.locPt, LayerData.loc, layerLocal, localRunF_length, hlm]
  have hne := packLoopName_ne_rem first
  refine CompleteAtFBT.mono_bound ?_ (show fs (layerName first) + (layerSizes D).sum +
      (fs (packLoopName first) + D.y / 8 * KP +
        (fs (remLoopName first) + D.y % 8 * KR)) ≤
        layerWords fs first D.y KP KR by
    simp only [layerSizes, layerWords, List.sum_cons, List.sum_nil]; omega)
  refine completeAt_flatOutFBE (fs := fs) (cert := cert) hfind (layer_loop hf) κ _ _
    (fun _ ↦ D.rets first (ptr bcur)) _ (hbody.trans (layerT_pre first)) hflat haddrs
    (layerPre_noLoadIte hf)
    (layerSizes D) (fun _ ↦ layerOwn D first (ptr bcur)) (fun _ ↦ ?_) (fun _ ↦ ⟨rfl, rfl⟩)
    (fun fp ↦ layerKids D first CL bcur bout tbE (fp + fs (layerName first)))
    (layerKidBd fs first D.y KP KR)
    (fs (packLoopName first) + D.y / 8 * KP +
      (fs (remLoopName first) + D.y % 8 * KR)) ?_
    (fun fp ↦ layerKids_bound fs D first CL bcur bout tbE _ KP KR htk) ?_ ?_ ?_
  · -- the buffers' words fit
    simp only [layerOwn, layerSizes, List.forall₂_cons, List.Forall₂.nil, and_true]
    refine ⟨by rw [LayerData.chs_length hpm], by rw [recWords_length], by rw [hlocL],
      by rw [lanesOut_length], by simp [flipsOf]⟩
  · -- the callees, placed within their bounds
    intro fp k hk ht
    simp only [layerKids, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl
    · have hne1 : 1 + gen ^ (D.y / 8) ≠ 0 := by simpa using ht
      have hm0 : 0 < D.y / 8 := lt_of_taken ht
      simp only [layerKidBd, ↓reduceIte]
      refine (CompleteAtDTB.toCompleteAtB (completeAtDTB_of_relIn
        layerKidS_pure (packLoopName_mem first) (fun rd t rets' hn hv hb ↦ ?_)
        fun rd _ hm ↦ (layer_kids hf D CL bcur bout tbE _ hy30 hpl hpm hlm hm).1 hne1)).toDTBE
        (packLoop_exactOk first)
      have h1 := hP rd t _ rets' hn (loopPre_gen hm0 (by omega) _) hv hb
      simp only [List.getD_cons_succ, List.getD_cons_zero] at h1
      rwa [gen_pow_eq_ofK, logG_spec (by omega)] at h1
    · have hne1 : 1 + gen ^ (D.y % 8) ≠ 0 := by simpa using ht
      have hm0 : 0 < D.y % 8 := lt_of_taken ht
      simp only [layerKidBd, hne.symm, ↓reduceIte]
      refine (CompleteAtDTB.toCompleteAtB (completeAtDTB_of_relIn
        layerKidS_pure (remLoopName_mem first) (fun rd t rets' hn hv hb ↦ ?_)
        fun rd _ hm ↦ (layer_kids hf D CL bcur bout tbE _ hy30 hpl hpm hlm hm).2 hne1)).toDTBE
        (remLoop_exactOk first)
      have h1 := hR rd t _ rets' hn (loopPre_gen hm0 (by omega) _) hv hb
      simp only [List.getD_cons_succ, List.getD_cons_zero] at h1
      rwa [gen_pow_eq_ofK, logG_spec (by omega)] at h1
  · intro fp k hk _ i hi
    rw [layerKids_lin k hk] at hi
    obtain ⟨q, hq, h1, h2⟩ := hi
    rcases List.mem_append.mp hq with hq | hq
    · exact Or.inl ⟨q, hq, h1, h2⟩
    · exact Or.inr ⟨q, hq, h1, h2⟩
  · intro fp rd hB hLin k hk
    rw [layerKids_lin k hk]
    exact Main.memL_append.mpr ⟨hLin, hB⟩
  · -- the honest valuation
    intro fp outs hout rd hlow hB hLin
    rw [hparams, hbody]
    exact layer_obl hf hκ D CL bcur bout tbE hcl hw hy1 hy30 hpl hpm hlm hproj hgrind hfin hCL _
      outs hout rd hlow hB hLin

/-- **`keccak_layer` is complete, placed, within `layerWords fs first D.y KP KR` words**, for
its two specializations, the pack loop's run at most `KP` words per
iteration and its frame, the remainder loop's at most `KR` and its frame. -/
theorem layer_completeAtFB {first : ℕ} (hf : first < 2) {κ : ℕ} (hκ : 11 ≤ κ) (D : LayerData)
    (CL : ClaimLay) (bcur bout tbE : ℕ) {p0 p1 iota st : E} {KP KR : ℕ}
    (hP : TotalLeOn coreProgram fs (packLoopName first) LoopPre
      fun a ↦ logG (a.getD 1 0) * KP + fs (packLoopName first))
    (hR : TotalLeOn coreProgram fs (remLoopName first) LoopPre
      fun a ↦ logG (a.getD 1 0) * KR + fs (remLoopName first))
    (hcl : D.cap.length = 5)
    (hw : first = 1 → (p0, p1) = Keccak.scalarCells D.w0 dsObserve)
    (hy1 : 1 ≤ D.y) (hy30 : D.y ≤ 30) (hpl : D.product.length = 47)
    (hpm : D.packMsgs.length = D.y) (hlm : D.localMsgs.length = 11)
    (hproj : projectedOf D.c D.product + iota * sumE D.c.mu = D.c.value)
    (hgrind : ((D.s0 first).absorbAll D.product dsObserve).GrindOk sGrindBits D.nonce)
    (hfin : LayerFinal D.c (D.s0 first) D.product D.nonce D.packMsgs D.localMsgs D.t)
    (hCL : CL.Ok first D.c D.y) (htk : ∀ f, fs (tailKey f) ≤ fs f) :
    CompleteAtFB fs cert κ (layerName first)
      (fun fp ↦ layerLin D first CL bcur bout tbE (fp + fs (layerName first)))
      (D.cap ++ [p0, p1, ptr bcur, gen ^ D.y, gen ^ (D.y / 8), gen ^ (D.y % 8), ptr CL.bclaim,
        ptr bout, iota, ptr tbE, st])
      (fun fp rets Lout ↦ rets = D.rets first (ptr bcur) ∧
        Lout = layerBufs D first (ptr bcur) (fp + fs (layerName first)))
      (layerWords fs first D.y KP KR) :=
  (layer_completeAtFBE hf hκ D CL bcur bout tbE hP hR hcl hw hy1 hy30 hpl hpm hlm hproj hgrind hfin hCL htk).toFB

end
end LeanVM.Guest.B1.VerifySub

/-!
# `verify_keccak`'s callees within their bounds

`kids_completeB`: each call of `D.kids` is complete within its bound in `D.kidsB` (in order):

* the copy loops `verify_keccak_loop0`, `verify_keccak_loop1`, `verify_keccak_loop2` (`τ - 4` words
  each): `(τ - 4) * KC` and the loop's frame, from their runs' words (`TotalLeOn … LoopPre`, at most
  `KC` per iteration and their one phantom frame);
* the twelve layers: `layerWords fs (firstOf s) (D.layer s).y KP KR` (`layer_completeAtFB`);
* the committed outputs' and the inputs' opening's rounds (`plainName 0`): `KO`; the inputs'
  rounds (`plainName 1`): `KI` (`TotalLe`).

Every call is entered, so the callees' words (`kidsGBound`) are at most `(D.kidsB …).sum`
(`kids_boundB`), which is `3 * ((τ - 4) * KC)` and the copy loops' frames, `2 * KO + KI` and
`Σ_{s < 12} layerWords …` (`kidsB_sum`).
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Guest.Memory LeanVM.Guest.Lift
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakGkr
open LeanVM.Guest.B1.Main (MemL RegionL)

@[expose] public noncomputable section

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ}

/-! ## Bounded callees, entry by entry -/

/-- `KidsGB` from the calls and their bounds, pairwise. -/
theorem kidsGB_of_zip {κ : ℕ} : ∀ {ks : List KidG} {Bs : List ℕ}, ks.length = Bs.length →
    (∀ kb ∈ ks.zip Bs, kb.1.taken = true → ∀ ps, CompleteAtFB fs cert κ kb.1.f
      (fun p ↦ kb.1.Lin (ps ++ [p])) (kb.1.args ps) (fun p ↦ kb.1.Out (ps ++ [p])) kb.2) →
    KidsGB fs cert κ ks Bs
  | [], _, _, _ => trivial
  | _ :: _, [], hl, _ => by simp at hl
  | k :: ks, B :: Bs, hl, h =>
    ⟨fun ht ps ↦ h (k, B) (by simp) ht ps,
      kidsGB_of_zip (by simpa using hl) fun kb hkb ↦ h kb (List.mem_cons_of_mem _ hkb)⟩

/-- Every call entered, the callees' words are at most the bounds' sum. -/
theorem kidsGBound_le_sum : ∀ (ks : List KidG) (Bs : List ℕ), (∀ k ∈ ks, k.taken = true) →
    kidsGBound fs ks Bs ≤ Bs.sum
  | [], _, _ => Nat.zero_le _
  | k :: ks, [], h => by
    have := kidsGBound_le_sum ks [] fun k' hk' ↦ h k' (List.mem_cons_of_mem _ hk')
    simp only [kidsGBound, h k List.mem_cons_self, ↓reduceIte, List.headD_nil, List.tail_nil,
      List.sum_nil] at this ⊢
    omega
  | k :: ks, B :: Bs, h => by
    have := kidsGBound_le_sum ks Bs fun k' hk' ↦ h k' (List.mem_cons_of_mem _ hk')
    simp only [kidsGBound, h k List.mem_cons_self, ↓reduceIte, List.headD_cons, List.tail_cons,
      List.sum_cons]
    omega

/-- **A copy loop, complete within `m * KC` and its frame**: `loop_complete` with its run's words,
per iteration and its one phantom frame. -/
theorem loop_completeB {name : FnId} {fn : Fn} (hf : coreProgram.find? name = some fn)
    (hb : fn.body = copyLoopT name) (hpar : fn.params = [.n 0, .n 1, .n 2, .n 3])
    (hS : name ∈ vkKidS) {KC : ℕ}
    (hT : TotalLeOn coreProgram fs name LoopPre fun a ↦ logG (a.getD 1 0) * KC + fs name)
    (κ : ℕ) {L : Main.Layout} {m : ℕ} (hm1 : 0 < m) (hm2 : m < ordG)
    {db sb dj sj : ℕ} {dw sw : List E} (hd : (db, dw) ∈ L) (hs : (sb, sw) ∈ L)
    (hdl : dj + m ≤ dw.length) (hsl : sj + m ≤ sw.length)
    (heq : ∀ j < m, dw.getD (dj + j) 0 = sw.getD (sj + j) 0) {dst src : E}
    (hdst : dst = ptr db * gen ^ dj) (hsrc : src = ptr sb * gen ^ sj) :
    CompleteAtB fs cert κ name L [1, gen ^ m, dst, src] (Returns []) (m * KC + fs name) := by
  refine CompleteAtDTB.toCompleteAtB (completeAtDTB_of_relIn vkKidS_pure hS
    (fun rd t rets' hn hv hb' ↦ ?_) fun rd _ hmem ↦ ?_)
  · have h1 := hT rd t _ rets' hn (loopPre_gen hm1 (by unfold ordG at hm2; omega) _) hv hb'
    simp only [List.getD_cons_succ, List.getD_cons_zero] at h1
    rwa [gen_pow_eq_ofK, logG_spec (by unfold ordG at hm2; omega)] at h1
  have hD := memL_entry hmem hd
  have hS' := memL_entry hmem hs
  subst hdst hsrc
  refine (copyLoop_relIn hf hb hpar (m := m) (fun j hj ↦ ⟨dw.getD (dj + j) 0, ?_, ?_⟩)
    (fun j hj ↦ ⟨?_, ?_⟩)).2 (gen_pow_ne_one hm1 hm2)
  · rw [mul_assoc, ← pow_add, loadHolds_mul_gen_pow, heq j hj, add_zero]
    exact ClaimLay.getD_load hS' (by omega)
  · rw [mul_assoc, ← pow_add, loadHolds_mul_gen_pow, add_zero]
    exact ClaimLay.getD_load hD (by omega)
  · rw [mul_assoc, ← pow_add]; exact inR_entry hs (by omega)
  · rw [mul_assoc, ← pow_add]; exact inR_entry hd (by omega)

/-- **The openings' rounds, complete within `K`.** -/
theorem plain_completeB {k0 : ℕ} (hk : k0 < 2) {K : ℕ}
    (hT : TotalLe coreProgram fs (plainName k0) fun _ ↦ K) (κ : ℕ) {L : Main.Layout}
    {args rets : List E} (hpc : PlainCellsOk k0 args)
    (hm : ∀ rd, MemL rd L → MeaningPlainRounds (plainCount k0) k0 rd args rets)
    (hcur : ∀ k < 2 * plainCount k0, InR (RegionL L) (args.getD 7 0) k)
    (hpt : ∀ k < plainCount k0, InR (RegionL L) (args.getD 9 0) k) :
    CompleteAtB fs cert κ (plainName k0) L args (Returns rets) K :=
  CompleteAtDTB.toCompleteAtB (completeAtDTB_of_relIn vkKidS_pure
    (by interval_cases k0 <;> simp [vkKidS, plainName])
    (fun rd t rets' hn hv hb ↦ hT rd t args rets' hn hv hb)
    fun rd _ hmem ↦ keccak_plain_rounds_relIn hk hpc (hm rd hmem) hcur hpt)

namespace VkData

/-- **The calls' bounds**, in order: `verify_keccak_loop0`, the twelve layers, the committed
outputs'
rounds, `verify_keccak_loop1`, the inputs' rounds, their opening's rounds, `verify_keccak_loop2`. -/
def kidsB (D : VkData) (fs : FnId → ℕ) (KC KP KR KO KI : ℕ) : List ℕ :=
  [(D.τ - 4) * KC + fs fn_idx% «verify_keccak_loop0»] ++
  (List.range 12).map (fun s ↦ layerWords fs (firstOf s) (D.layer s).y KP KR) ++
  [KO, (D.τ - 4) * KC + fs fn_idx% «verify_keccak_loop1», KI, KO,
      (D.τ - 4) * KC + fs fn_idx% «verify_keccak_loop2»]

variable {D : VkData}

/-- The bounds' sum. -/
theorem kidsB_sum (D : VkData) (fs : FnId → ℕ) (KC KP KR KO KI : ℕ) :
    (D.kidsB fs KC KP KR KO KI).sum = 3 * ((D.τ - 4) * KC) +
      (fs fn_idx% «verify_keccak_loop0» + fs fn_idx% «verify_keccak_loop1» + fs
          fn_idx% «verify_keccak_loop2») + 2 * KO + KI +
      ((List.range 12).map (fun s ↦ layerWords fs (firstOf s) (D.layer s).y KP KR)).sum := by
  simp only [kidsB, List.sum_append, List.sum_cons, List.sum_nil]
  omega

/-- **Every call is entered: the callees' words are at most the bounds' sum.** -/
theorem kids_boundB (B curE chiE olE zvE slE tbE stE KC KP KR KO KI : ℕ) :
    kidsGBound fs (D.kids fs B curE chiE olE zvE slE tbE stE) (D.kidsB fs KC KP KR KO KI) ≤
      (D.kidsB fs KC KP KR KO KI).sum := by
  refine kidsGBound_le_sum _ _ fun k hk ↦ ?_
  simp only [kids, List.mem_append, List.mem_cons, List.mem_map, List.mem_range,
    List.not_mem_nil, or_false] at hk
  rcases hk with ((rfl | ⟨s, -, rfl⟩) | rfl | rfl | rfl | rfl | rfl) <;> rfl

/-- **The calls, complete where `verify_keccak` places them, within `D.kidsB`**: the copy loops
at most `KC` words per iteration, the layers' eight-round loops `KP` and remainder loops `KR` (each
loop's run and its one phantom frame), the openings' rounds `KO` (`plainName 0`) and `KI`
(`plainName 1`). -/
theorem kids_completeB (h : D.Ok) {κ : ℕ} (hκ : 11 ≤ κ) (B curE chiE olE zvE slE tbE stE : ℕ)
    {KC KP KR KO KI : ℕ}
    (hC : ∀ name ∈ [fn_idx% «verify_keccak_loop0», fn_idx% «verify_keccak_loop1»,
        fn_idx% «verify_keccak_loop2»],
      TotalLeOn coreProgram fs name LoopPre fun a ↦ logG (a.getD 1 0) * KC + fs name)
    (hP : ∀ first < 2, TotalLeOn coreProgram fs (packLoopName first) LoopPre
      fun a ↦ logG (a.getD 1 0) * KP + fs (packLoopName first))
    (hR : ∀ first < 2, TotalLeOn coreProgram fs (remLoopName first) LoopPre
      fun a ↦ logG (a.getD 1 0) * KR + fs (remLoopName first))
    (hO : TotalLe coreProgram fs (plainName 0) fun _ ↦ KO)
    (hI : TotalLe coreProgram fs (plainName 1) fun _ ↦ KI) (htk : ∀ f, fs (tailKey f) ≤ fs f) :
    KidsGB fs cert κ (D.kids fs B curE chiE olE zvE slE tbE stE) (D.kidsB fs KC KP KR KO KI) := by
  have hτ1 := h.1
  have hτ2 := h.2.1
  have hchis := h.2.2.1
  have hord : D.τ - 4 < ordG := by unfold ordG; omega
  have hlin : ∀ {b ws}, (b, ws) ∈ [(curE, D.xs), (chiE, D.chis), (olE, D.outs), (zvE, D.op),
      (zvE + qkeccakVarsCap, D.point), (slE, D.slices), (tbE, winTabWords)] →
      (b, ws) ∈ D.lin curE chiE olE zvE slE tbE :=
    fun h ↦ h
  refine kidsGB_of_zip (by simp [kids, kidsB]) fun kb hkb _ ps ↦ ?_
  rw [kids, kidsB, List.zip_append (by simp), List.zip_append (by simp), List.zip_map'] at hkb
  simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_append, List.mem_cons,
    List.mem_map, List.mem_range, List.not_mem_nil, or_false] at hkb
  rcases hkb with ((rfl | ⟨s, hs, rfl⟩) | rfl | rfl | rfl | rfl | rfl)
  · -- `verify_keccak_loop0`
    exact (loop_completeB find_copyLoop11 copyLoop_body11 rfl (by simp [vkKidS])
      (hC _ (by simp)) κ
      (L := [(chiE, D.chis), (B, D.c0.point)]) (dw := D.c0.point) (sw := D.chis)
      (m := D.τ - 4) (by omega) hord (db := B) (dj := 0) (sb := chiE) (sj := 4)
      (by simp) (by simp) (by rw [LeanVM.Guest.B1.VerifySub.VkData.c0_point h]; omega) (by omega)
      (fun j hj ↦ by rw [zero_add, c0_point_getD h hj]) (by simp) rfl).toFB
  · -- the layers
    have hy := D.layer_y h (k := s) (by omega)
    have hcl := D.layer_cap h hs
    obtain ⟨hpl, hgr, hpm, hlm, hproj, hfin⟩ := D.layer_facts h hs
    have hf2 : firstOf s < 2 := by unfold firstOf; split <;> omega
    have H := layer_completeAtFB (fs := fs) (cert := cert) (first := firstOf s)
      hf2 hκ (D.layer s)
      (D.CL B (D.lsOf fs ps) s) (curE + D.lcur s) (B + D.o201 + 22 * (s + 1)) tbE
      (p0 := (D.cells s).1) (p1 := (D.cells s).2) (st := ptr stE) (hP _ hf2) (hR _ hf2) hcl (fun hf1 ↦ by
        obtain rfl : s = 0 := by unfold firstOf at hf1; split at hf1 <;> omega
        rfl) (by rw [hy]; omega) (by rw [hy]; omega) hpl hpm hlm hproj hgr hfin
      (D.CL_ok h B _ (by omega)) htk
    have hb : (D.CL B (D.lsOf fs ps) s).bclaim = B + D.o201 + 22 * s := by cases s <;> rfl
    rw [hb] at H
    simp only [layKid, List.dropLast_concat, List.getLast?_concat, Option.getD_some]
    exact H
  · -- the committed outputs' rounds
    obtain ⟨a, b, c, d, e, hc⟩ := five_of_length (L_ok h).2
    refine (plain_completeB (k0 := 0) (by norm_num) hO κ (L := D.lin curE chiE olE zvE slE tbE)
      (fun h0 ↦ absurd h0 (by decide)) (fun rd hm ↦ oMeaning h hm) (fun j hj ↦ ?_)
      (fun j hj ↦ ?_)).toFB
    · have e : (D.oArgs curE zvE tbE).getD 7 0 = ptr curE * gen ^ D.lcur 12 := by
        rw [oArgs, hc, ← cL_eq]; rfl
      rw [e]
      exact inR_entry (ws := D.xs) (hlin (by simp))
        (by rw [xs_length h]; simp [plainCount] at hj; omega)
    · have e : (D.oArgs curE zvE tbE).getD 9 0 = ptr zvE * gen ^ D.τ := by rw [oArgs, hc]; rfl
      rw [e]
      exact inR_entry (ws := D.op) (hlin (by simp))
        (by rw [op_length h]; simp [plainCount] at hj; omega)
  · -- `verify_keccak_loop1`
    refine (loop_completeB find_copyLoop12 copyLoop_body12 rfl (by simp [vkKidS])
      (hC _ (by simp)) κ
      (L := [(zvE, D.op), (B, D.c0.point)]) (dw := D.op) (sw := D.c0.point) (m := D.τ - 4)
      (by omega) hord (db := zvE) (dj := 4) (sb := B) (sj := 0)
      (by simp) (by simp) (by rw [op_length h]; omega) (by rw [LeanVM.Guest.B1.VerifySub.VkData.c0_point h]; omega)
      (fun j hj ↦ ?_) rfl (by simp)).toFB
    rw [zero_add, c0_point_getD h hj, op_eq,
      List.getD_append _ _ _ _ (by rw [inst_length h]; omega), inst_getD h (by omega)]
  · -- the inputs' rounds
    obtain ⟨a, b, c, d, e, hc⟩ := five_of_length (O_ok h).2
    refine (plain_completeB (k0 := 1) (by norm_num) hI κ (L := D.lin curE chiE olE zvE slE tbE)
      (fun _ ↦ ⟨D.word, by rw [iArgs, hc]; rfl⟩) (fun rd hm ↦ iMeaning h hm) (fun j hj ↦ ?_)
      (fun j hj ↦ ?_)).toFB
    · have e : (D.iArgs curE zvE tbE).getD 7 0 = ptr curE * gen ^ (D.lcur 12 + 13) := by
        rw [iArgs, hc]
        show D.cL curE * gen ^ (2 * 6) * gen = _
        rw [cL, ptr_mul_gen, ptr_mul_gen1, ptr_mul_gen]
        congr 1
      rw [e]
      exact inR_entry (ws := D.xs) (hlin (by simp))
        (by rw [xs_length h]; simp [plainCount] at hj; omega)
    · have e : (D.iArgs curE zvE tbE).getD 9 0 = ptr (zvE + qkeccakVarsCap) * gen ^ 0 := by
        rw [iArgs, hc]
        show ptr zvE * gen ^ 39 = _
        rw [ptr_mul_gen, ptr_mul_gen]
      rw [e]
      exact inR_entry (ws := D.point) (hlin (by simp))
        (by rw [point_length h]; simp [plainCount] at hj; omega)
  · -- the inputs' opening's rounds
    obtain ⟨a, b, c, d, e, hc⟩ := five_of_length (I_ok h).2
    refine (plain_completeB (k0 := 0) (by norm_num) hO κ (L := D.lin curE chiE olE zvE slE tbE)
      (fun h0 ↦ absurd h0 (by decide)) (fun rd hm ↦ sMeaning h hm) (fun j hj ↦ ?_)
      (fun j hj ↦ ?_)).toFB
    · have e : (D.sArgs curE zvE tbE).getD 7 0 = ptr curE * gen ^ (D.lcur 12 + 21) := by
        rw [sArgs, hc]
        show D.cL curE * gen ^ (2 * 6) * gen * gen ^ (2 * 4) = _
        rw [cL, ptr_mul_gen, ptr_mul_gen1, ptr_mul_gen, ptr_mul_gen]
        congr 1
      rw [e]
      exact inR_entry (ws := D.xs) (hlin (by simp))
        (by rw [xs_length h]; simp [plainCount] at hj; omega)
    · have e : (D.sArgs curE zvE tbE).getD 9 0 = ptr (zvE + qkeccakVarsCap) * gen ^ D.τ := by
        rw [sArgs, hc]
        show ptr zvE * gen ^ 39 * gen ^ D.τ = _
        rw [ptr_mul_gen]
      rw [e]
      exact inR_entry (ws := D.point) (hlin (by simp))
        (by rw [point_length h]; simp [plainCount] at hj; omega)
  · -- `verify_keccak_loop2`
    have hL : (fun p ↦ [(zvE + qkeccakVarsCap, D.point),
        (D.lsOf fs (ps ++ [p]).dropLast 11, (D.layer 11).chs (firstOf 11))]) =
        fun _ ↦ [(zvE + qkeccakVarsCap, D.point),
          (D.lsOf fs ps 11, (D.layer 11).chs (firstOf 11))] :=
      funext fun p ↦ by rw [List.dropLast_concat]
    simp only
    rw [hL]
    refine (loop_completeB find_copyLoop13 copyLoop_body13 rfl (by simp [vkKidS])
      (hC _ (by simp)) κ
      (L := [(zvE + qkeccakVarsCap, D.point), (D.lsOf fs ps 11, (D.layer 11).chs (firstOf 11))])
      (dw := D.point) (sw := (D.layer 11).chs (firstOf 11)) (m := D.τ - 4) (by omega) hord
      (db := zvE + qkeccakVarsCap) (dj := 4)
      (sb := D.lsOf fs ps 11) (sj := 0) (by simp) (by simp)
      (by rw [point_length h]; omega) (by rw [← L1_point h, L_point h]; omega)
      (fun j hj ↦ ?_) (by rw [ptr_mul_gen, ptr_mul_gen]) (by simp)).toFB
    rw [zero_add, ← L1_point h, point,
      List.getD_append _ _ _ _ (by simp [I1_length h, L_point h]; omega),
      List.getD_append_right _ _ _ _ (by rw [I1_length h]; omega), I1_length h,
      List.getD_eq_getElem?_getD, List.getElem?_take]
    simp [show 4 + j - 4 = j by omega, hj, List.getD_eq_getElem?_getD]

end VkData

end
end LeanVM.Guest.B1.VerifySub
