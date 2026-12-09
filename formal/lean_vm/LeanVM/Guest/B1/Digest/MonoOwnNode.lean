/-
  LeanVM.Guest.B1.Digest.MonoOwnNode

  `child_claim_list_mono`'s tree owns its chain buffer: its token accesses are its records' (`mrecAccs`) and every
  heap giving each record the sponge after its frames decorates it.
-/

module

public import LeanVM.Guest.B1.Digest.MonoOwnTail
import LeanVM.Guest.B1.Digest.MonoHonest
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.child_claim_list_mono
import LeanVM.Guest.B1.Da.AtBase
import Mathlib.Tactic.Ring

/-!
# The gap walk's tree

`mono_own`: a valid `child_claim_list_mono` tree of honest shape on a child's `n` claims `cells` (`ChildMem`),
popping their gaps and returning their digest, its chain buffer at `g^c0`: its accesses are `mrecAccs c0 (a + b)`
(`a` big frames, `b` groups), and every heap giving record `r` the sponge after its frames' claims,
`clSt cells (clCnt a r)`, decorates it.
-/

namespace LeanVM.Guest.B1.Digest

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.EndExec
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Guest.Value LeanVM.Guest.Value.Keccak
open LeanVM.Protocol.Verifier (gen)

@[expose] public section

set_option hygiene false in
/-- Arithmetic on the list's split `hn'`. -/
local macro "ar" : tactic => `(tactic| (simp only [claimBig, claimGroup, claimCells] at hn' ⊢ <;> omega))

/-- The chain buffer's pointer. -/
abbrev mbCh : V := .n (val% «child_claim_list_mono» "chain")

theorem frameOk_parts {l : List Stmt} {s : ChainSpec} {G cw ew : ℕ} {kc ke cv ev tout : V}
    (h : frameOk l s G cw ew kc ke cv ev tout = true) :
    witsFirst l = true ∧ ((mbAs l).flatMap atomWit).length = G ∧
      sItems (tb mcBits) [] l = .ld true tout mbCh (monoRec + fsToken) ::
        List.replicate ((l.filterMap Main.Stmt.callS).length + 1) .kid ∧
      tokLoads (tb mcBits) l = [(tout, mbCh, monoRec + fsToken)] := by
  simp only [frameOk, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at h
  obtain ⟨h1, h2, -, -, -, -, -, -, -, -, -, -, -, -, h3, h4⟩ := h
  exact ⟨h1, h2, h3, h4⟩

theorem mbAs_holds {l : List Stmt} {rd : Reader} {σ : Val} (h : ∀ a ∈ atomsIn l, a.Holds rd σ) :
    ∀ a ∈ mbAs l, a.Holds rd σ := fun a ha =>
  h a (((List.take_sublist _ _).filterMap _).subset ha)

theorem mrecTok_one (c0 : ℕ) :
    (gen ^ c0 : E).limb 0 * addressOfIndex (monoRec + fsToken) = mrecTok c0 1 := by
  rw [Da.limb0_gen_pow_mul, mrecTok, Nat.mul_one, Nat.add_assoc]

theorem mrecTok_of (c0 r : ℕ) : (gen ^ (c0 + monoRec * r) : E).limb 0 * addressOfIndex fsToken = mrecTok c0 r := by
  rw [Da.limb0_gen_pow_mul]; rfl

theorem gapPops_zero (o : ℕ → ℕ) (s : ℕ) : gapPops o s 0 = [] := by simp [gapPops]

theorem gapPops_cancel {o : ℕ → ℕ} {s A B : ℕ} {ys : List Pop} (h : gapPops o s A ++ ys = gapPops o s (A + B)) :
    ys = gapPops o (s + A) B := by
  rw [← gapPops_append] at h
  exact List.append_cancel_left h

/-- **`child_claim_list_mono`'s tree owns its records.** -/
theorem mono_own {tk : FnId → V → Bool} (hK : MonoKinds tk) {n eP rg L c0 : ℕ} {o : ℕ → ℕ} {cells : List E}
    {base : E} (hn0 : 0 < n) (hn : n < 2 ^ 23) {rd : Reader} (hl : cells.length = claimCells * n)
    (hmem : ChildMem rd rg eP L n o cells (fun _ => base)) (hinc : ∀ j < n, mStart o j ≤ o j) {t : Tree}
    {d0 d1 : E} (hd : [d0, d1] = digestCells (keccak256 (cellsBytes cells)))
    (hv : t.Valid coreProgram rd [gen ^ eP, gen ^ rg, base, gen ^ L, gen ^ bigsOf n, gen ^ groupsOf n,
      gen ^ (n % claimGroup)] [d0, d1])
    (hH : monoHonest n t) (hp : t.pops coreProgram rd = gapPops o 0 n)
    (hc0 : ∀ σ bufs ks, t = .node fn_idx% «child_claim_list_mono» σ bufs ks → σ mbCh = gen ^ c0) :
    t.accs coreProgram tk = mrecAccs c0 (bigsOf n + groupsOf n) ∧
      ∀ H : K → KeccakState, (∀ r, 1 ≤ r → r ≤ bigsOf n + groupsOf n →
        H (mrecTok c0 r) = clSt cells (clCnt (bigsOf n) r)) →
        ∃ d, ∀ ins outs, t.KSpec coreProgram tk H d ins outs := by
  obtain ⟨σ, ks, rfl, hQ, hcs, -, -⟩ := hH
  have hσc := hc0 σ _ ks rfl
  obtain ⟨hb, hg, hr, -, h1, h0⟩ := hQ
  obtain ⟨fn', hf', hp0, es, vs, hw, hret, hes, hk⟩ := hv
  rw [mb_find] at hf'
  obtain rfl := Option.some.inj hf'
  have hn' := split_eq n
  have hr17 : n % claimGroup < claimGroup := Nat.mod_lt _ (by decide)
  have hw' := hw
  rw [mb_walk hr17 hr] at hw'
  obtain ⟨rfl, rfl⟩ := Out.ret.inj hw'
  have hcalls := hcs _ _ _ mb_find hw
  rw [hcalls] at hk
  have hkl := B1.kidsValid_length hk
  simp only [List.map_cons, List.map_nil] at hret
  rw [mb_params] at hp0
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hp0
  obtain ⟨pE, pR, pB, -, -, -, -⟩ := hp0
  rw [Tree.pops_node mb_find hw] at hp
  obtain ⟨hpa, hvs, hkp, htks, hgd⟩ := mbo_knode
  obtain ⟨⟨⟨⟨⟨hfret, hfpaths⟩, -⟩, -⟩, -⟩, -⟩ : _ := by
    have := ccm_framesOk
    simp only [framesOk, Bool.and_eq_true] at this
    exact this
  have htk : ∀ v, tk fn_idx% «child_claim_list_mono» v = tb mcBits v := hK.1
  have hnil : (fn% «child_claim_list_mono»).params.filter (tk fn_idx% «child_claim_list_mono») = [] := by
    rw [List.filter_eq_nil_iff]
    intro v hv
    have := List.all_eq_true.mp hpa v hv
    simp only [Bool.not_eq_true'] at this
    simp [htk, this]
  -- the node's decoration
  set sp : V → KeccakState := if σ mbC = 0 then (grpSpec (fn% «child_claim_list_mono»)).spOf σ zeroState
    else (bigSpec (fn% «child_claim_list_mono»)).spOf σ zeroState with hsp
  have hknode : KNode coreProgram tk fn_idx% «child_claim_list_mono» σ sp [] := by
    refine KNode.of_paths mb_find ml_not_free.1 hfret hfpaths (fun v hv => ?_) (fun p hp c hc => ?_)
      (fun v hv => by rw [htk]; exact List.all_eq_true.mp htks v hv) hw fun gs hgs p hp hg hsub _ => ?_
    · have := List.all_eq_true.mp hkp v hv
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at this
      refine ⟨by rw [htk]; exact this.1, ?_⟩
      simp only [Program.temps, mb_find]; exact this.2
    · rw [← pathsK_eq] at hp
      have := List.all_eq_true.mp (List.all_eq_true.mp hgd p hp) c hc
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at this
      refine ⟨by rw [htk]; exact this.1, ?_⟩
      simp only [Program.temps, mb_find]; exact this.2
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hgs
      rcases hgs with rfl | rfl
      · have hcb : σ mbC ≠ 0 := fun h => absurd ((hg _ (of_decide_eq_true (List.all_eq_true.mp hsub _
          List.mem_cons_self))).1 h) (by simp)
        refine ⟨zeroState, ?_, fun h => absurd h (by simp [bigSpec, frameSpec])⟩
        simp only [hsp, hcb, ↓reduceIte]
        exact ChainSpec.sp_spOf (mbo_sel2.2.2 |> fun h => by
          simp only [frameOk, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at h; exact h.2.2.2.2.2.2.2.2.2.2.2.1) σ
          fun _ => rfl
      · have hcb : σ mbC = 0 := (hg _ (of_decide_eq_true (List.all_eq_true.mp hsub _ List.mem_cons_self))).2 rfl
        refine ⟨zeroState, ?_, fun h => absurd h (by simp [grpSpec, frameSpec])⟩
        simp only [hsp, hcb, ↓reduceIte]
        exact ChainSpec.sp_spOf (mbo_sel1.2.2.1 |> fun h => by
          simp only [frameOk, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at h; exact h.2.2.2.2.2.2.2.2.2.2.2.1) σ
          fun _ => rfl
  -- the node's clauses, from its run
  have hnode : ∀ (sel : List Stmt) (H : K → KeccakState) (ds : List KDec) ins outs, sel.all sFlat = true →
      noTokCopy (tb mcBits) sel = true →
      (if σ mbC = 0 then (if σ mbC2 = 0 then mbSel0 else mbSel1) else mbSel2) = sel →
      (∀ x p off, (x, p, off) ∈ tokLoads (tb mcBits) sel → sp x = H ((σ p).limb 0 * addressOfIndex off)) →
      Tree.KSpecKids coreProgram tk H sp (monoCalls n σ) ks ds →
      (Memory.Tree.node fn_idx% «child_claim_list_mono» σ (monoBufs n σ) ks).KSpec coreProgram tk H
        (.node sp [] ds) ins outs := by
    intro sel H ds ins outs hfl hcp hsel hld hks
    rw [Tree.KSpec]
    refine ⟨hknode, fn% «child_claim_list_mono», _, _, mb_find, hw, fun i p hp' ht => ?_, fun i p hp' ht => ?_,
      fun x y hx ht => ?_, fun x p off hx ht => ?_, by rw [hcalls]; exact hks⟩
    · rw [htk, (by simpa using List.all_eq_true.mp hpa p (List.mem_of_getElem? hp') : tb mcBits p = false)] at ht
      cases ht
    · rw [htk, (by simpa using List.all_eq_true.mp hvs p (List.mem_of_getElem? hp') : tb mcBits p = false)] at ht
      cases ht
    · rw [hsel] at hx
      have := List.all_eq_true.mp hcp _ (atom_mem_flat hfl hx)
      rw [htk] at ht
      revert this; simp [ht]
    · rw [hsel] at hx
      rw [htk] at ht
      exact hld x p off (mem_tokLoads (atom_mem_flat hfl hx) ht)
  -- the node's accesses
  have hacc : ∀ sel : List Stmt, sel.all sFlat = true →
      (if σ mbC = 0 then (if σ mbC2 = 0 then mbSel0 else mbSel1) else mbSel2) = sel →
      (Memory.Tree.node fn_idx% «child_claim_list_mono» σ (monoBufs n σ) ks).accs coreProgram tk =
        realize σ (sItems (tb mcBits) [] sel) (Tree.accsKids coreProgram tk ks) := by
    intro sel hfl hsel
    rw [accs_node mb_find hw, hnil, hsel, evAccs_flat _ _ _ hfl, funext htk]
  have hrec1 : ldAddr σ mbCh (monoRec + fsToken) = mrecTok c0 1 := by rw [ldAddr, hσc, mrecTok_one]
  have hlen : cells.length = claimCells * n := hl

  have hb34 : bigsOf n < 2 ^ 34 := by simp only [bigsOf]; omega
  have hg34 : groupsOf n < 2 ^ 34 := by simp only [groupsOf]; omega
  have vlast : ∀ l dd0 dd1, runOk l dd0 dd1 = true → (∀ a ∈ atomsIn l, a.Holds rd σ) →
      σ (.n (val% «child_claim_list_mono» "last")) = gen ^ (c0 + monoRec * (bigsOf n + groupsOf n)) := by
    intro l dd0 dd1 hro hat
    simp only [runOk, Bool.and_eq_true, and_assoc] at hro
    rw [mono_sound hat 40, (List.isPerm_iff.mp hro.2.2.1).map σ |>.prod_eq]
    simp only [List.map_cons, List.map_append, List.map_replicate, List.prod_cons, List.prod_append,
      List.prod_replicate, hσc, hb, hg, ← pow_mul, ← pow_add]
    exact congrArg (HPow.hPow gen) (by ring)
  -- the last claims' callee on the list's last claims
  have htail : ∀ (l : List Stmt) (k : Tree) (lc le dd0 dd1 : V), (∀ a ∈ atomsIn l, a.Holds rd σ) →
      l.all sFlat = true → runOk l dd0 dd1 = true → k.name = mlNames[lastIdx n]! →
      σ le = gen ^ (eP + claimCells * mStart o (n - n % claimGroup)) →
      k.Valid coreProgram rd [σ (.n (val% «child_claim_list_mono» "last")), σ lc, σ le,
        σ (.n (val% «child_claim_list_mono» "region")), σ (.n (val% «child_claim_list_mono» "base")),
        σ (.n (val% «child_claim_list_mono» "limit_g"))] [σ dd0, σ dd1] →
      k.pops coreProgram rd = gapPops o (n - n % claimGroup) (n % claimGroup) →
      k.accs coreProgram tk = (if bigsOf n = 0 ∧ groupsOf n = 0 then [] else
        [(false, mrecTok c0 (bigsOf n + groupsOf n))]) ∧
      ∀ H : K → KeccakState, (¬(bigsOf n = 0 ∧ groupsOf n = 0) → H (mrecTok c0 (bigsOf n + groupsOf n)) =
        clSt cells (clCnt (bigsOf n) (bigsOf n + groupsOf n))) →
        ∃ d, ∀ ins outs, k.KSpec coreProgram tk H d ins outs := by
    intro l k lc le dd0 dd1 hat hfl hro hkn hle hkv hkp
    have hro' := hro
    simp only [runOk, Bool.and_eq_true, and_assoc] at hro'
    obtain ⟨-, -, -, -, cp0, cp1, cp2, cp3, -⟩ := hro'
    have e0 : σ dd0 = d0 := by
      rw [← copy_sound cp1 hat, ← copy_sound cp0 hat]; exact (List.cons.inj hret).1
    have e1 : σ dd1 = d1 := by
      rw [← copy_sound cp3 hat, ← copy_sound cp2 hat]; exact (List.cons.inj (List.cons.inj hret).2).1
    rw [hle, e0, e1] at hkv
    have hla := vlast l dd0 dd1 hro hat
    obtain ⟨ha, hk⟩ := mono_tail hK hl hmem hinc hd hkn hkv hkp
    rw [hla, mrecTok_of] at ha hk
    exact ⟨ha, hk⟩

  have hfl_pops : ∀ (sel : List Stmt) (dd0 dd1 : V), runOk sel dd0 dd1 = true → sel.all sFlat = true := by
    intro sel dd0 dd1 h
    simp only [runOk, Bool.and_eq_true, and_assoc] at h
    exact h.1
  have hcp_of : ∀ (sel : List Stmt) (dd0 dd1 : V), runOk sel dd0 dd1 = true → noTokCopy (tb mcBits) sel = true := by
    intro sel dd0 dd1 h
    simp only [runOk, Bool.and_eq_true, and_assoc] at h
    exact h.2.1
  have hC_of : ∀ (sel : List Stmt) (dd0 dd1 : V), runOk sel dd0 dd1 = true → (∀ a ∈ atomsIn sel, a.Holds rd σ) →
      (σ mbC = 0 ↔ bigsOf n = 0) := by
    intro sel dd0 dd1 h hat
    simp only [runOk, Bool.and_eq_true, and_assoc] at h
    rw [add_sound h.2.2.2.2.2.2.2.2.1 hat, const_sound h.2.2.2.2.2.2.2.2.2 hat]
    exact one_add_ne hb hb34
  by_cases hC : σ mbC = 0
  · by_cases hC2 : σ mbC2 = 0
    · -- the fresh last claims
      have hsel : (if σ mbC = 0 then (if σ mbC2 = 0 then mbSel0 else mbSel1) else mbSel2) = mbSel0 := by
        simp [hC, hC2]
      rw [hsel] at hes hcalls hp
      have hat := atoms_hold_of hes
      obtain ⟨hro, hsi, -, hwit, hadd2, hc24⟩ := mbo_sel0
      have hfl := hfl_pops _ _ _ hro
      have ha0 : bigsOf n = 0 := (hC_of _ _ _ hro hat).mp hC
      have hb0 : groupsOf n = 0 := (one_add_ne hg hg34).mp (by
        rw [← const_sound hc24 hat, ← add_sound hadd2 hat]; exact hC2)
      simp only [monoCalls, ha0, hb0, ↓reduceIte] at hk hcalls
      obtain ⟨k, rfl⟩ : ∃ k, ks = [k] := by
        match ks, hkl with
        | [k], _ => exact ⟨k, rfl⟩
      obtain ⟨hkn, hkv, -⟩ := hk
      simp only [monoLast, ↓reduceIte, List.map_cons, List.map_nil] at hkv
      have hnw : mbSel0.all noWitStmt = true := List.all_eq_true.mpr fun s hs => by
        cases s with
        | atom a =>
          simp only [noWitStmt, List.isEmpty_iff]
          refine List.eq_nil_iff_forall_not_mem.mpr fun x hx => ?_
          have : x ∈ (atomsIn mbSel0).flatMap atomWit := List.mem_flatMap.mpr ⟨a, List.mem_filterMap.mpr ⟨_, hs, rfl⟩, hx⟩
          rw [hwit] at this; simp at this
        | _ => rfl
      rw [splice_noPops _ _ (noWit_pops _ hfl hnw), hcalls] at hp
      simp only [Tree.popsKids, List.length_cons, List.length_nil, List.take_succ_cons, List.take_zero,
        List.flatten_cons, List.flatten_nil, List.append_nil] at hp
      have hr0 : n % claimGroup = n := by rw [ha0, hb0] at hn'; ar
      have hS0 : n - n % claimGroup = 0 := by omega
      obtain ⟨hka, hkk⟩ := htail mbSel0 k _ _ _ _ hat hfl hro hkn
        (by rw [pE, hS0]; simp [mStart]) hkv (by rw [hp, hS0, hr0])
      simp only [ha0, hb0, and_self, ↓reduceIte] at hka hkk
      refine ⟨?_, fun H _ => ?_⟩
      · rw [hacc mbSel0 hfl hsel, hsi, Tree.accsKids, Tree.accsKids, hka, ha0, hb0]
        simp [realize, mrecAccs]
      · obtain ⟨dk, hdk⟩ := hkk H (fun h => absurd trivial h)
        refine ⟨.node sp [] [dk], fun ins outs => hnode mbSel0 H _ ins outs hfl (hcp_of _ _ _ hro) hsel
          (fun x p off hx => by rw [mbo_sel0.2.2.1] at hx; simp at hx) ?_⟩
        simp only [monoCalls, ha0, hb0, ↓reduceIte, Tree.KSpecKids]
        exact ⟨fun _ => hdk _ _, trivial⟩
    · -- a first group frame, the groups' loop, the last claims
      have hsel : (if σ mbC = 0 then (if σ mbC2 = 0 then mbSel0 else mbSel1) else mbSel2) = mbSel1 := by
        simp [hC, hC2]
      rw [hsel] at hes hcalls hp
      have hat := atoms_hold_of hes
      obtain ⟨hro, hll, hfo, hadd2, hc24⟩ := mbo_sel1
      have hfl := hfl_pops _ _ _ hro
      have ha0 : bigsOf n = 0 := (hC_of _ _ _ hro hat).mp hC
      have hb0 : groupsOf n ≠ 0 := fun h => hC2 (by
        rw [add_sound hadd2 hat, const_sound hc24 hat]; exact (one_add_ne hg hg34).mpr h)
      simp only [monoCalls, ha0, hb0, ↓reduceIte] at hk hcalls
      obtain ⟨k1, k2, rfl⟩ : ∃ k1 k2, ks = [k1, k2] := by
        match ks, hkl with
        | [k1, k2], _ => exact ⟨k1, k2, rfl⟩
      obtain ⟨hn1, hv1, hn2, hv2, -⟩ := hk
      simp only [monoLast, ↓reduceIte, List.map_cons, List.map_nil] at hv2
      obtain ⟨hwf, hwl, hsi, htl⟩ := frameOk_parts hfo
      rw [splice_witSplit hfl hwf _ (by rw [hcalls, popsKids_length]; rfl)] at hp
      simp only [Tree.popsKids, List.flatten_cons, List.flatten_nil, List.append_nil] at hp
      rw [ha0] at hn'
      have hp' : ((mbAs mbSel1).flatMap atomWit).map (fun p => (p.1, p.2.words rd σ)) ++
          (k1.pops coreProgram rd ++ k2.pops coreProgram rd) =
          gapPops o 0 (claimGroup + (n - claimGroup)) := by rw [show claimGroup + (n - claimGroup) = n by ar]; exact hp
      obtain ⟨hown, hrest⟩ := gapPops_split hp' (by rw [List.length_map]; exact hwl)
      obtain ⟨hrw1, hsp1⟩ := mono_first hfo cGroup_eq eGroup_eq (by decide) rfl (mbAs_holds hat) hmem hinc
        (by ar) hl pR pE hσc hown
      -- the groups after the first
      have hloop : k1.pops coreProgram rd = gapPops o claimGroup (claimGroup * (groupsOf n - 1)) ∧
          k1.accs coreProgram tk = mrecRun c0 1 (groupsOf n - 1) ∧
          RecWalk rd c0 rg eP o (groupsOf n) (claimGroup * groupsOf n) ∧ ∀ H : K → KeccakState,
          (∀ i, 1 ≤ i → i ≤ groupsOf n → H (mrecTok c0 i) = clSt cells (claimGroup * i)) →
          ∃ d, ∀ ins outs, k1.KSpec coreProgram tk H d ins outs := by
        by_cases hb1 : groupsOf n = 1
        · simp only [hb1, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte] at hv1
          obtain ⟨⟨g, σk, rfl⟩, -⟩ := hv1
          exact ⟨by rw [pops_phantom, hb1, Nat.sub_self, Nat.mul_zero, gapPops_zero], by rw [accs_phantom, hb1]; rfl,
            by rw [hb1, Nat.mul_one]; exact hrw1, fun _ _ => ⟨KDec.none, fun _ _ => by rw [Tree.KSpec]; trivial⟩⟩
        · simp only [hb1, ne_eq, not_false_eq_true, decide_true, ↓reduceIte, List.map_cons, List.map_nil] at hv1
          rw [h0 ha0, hg, hσc, pB, ← pow_one gen] at hv1
          have := mloop_own mlp_find0 ml_not_free.2.1 mlo0_ok cGroup_eq eGroup_eq (by decide) hK.2.1 hmem hinc
            (M := groupsOf n) (c := c0) (s0 := 0) (base := base) (by omega) (by ar)
            (T := fun i => clSt cells (0 + claimGroup * i))
            (mframes_step hl (.inl rfl) (dvd_zero _) (MLoopOk.nb_eq mlo0_ok) (by ar))
            (groupsOf n - 2) 1 k1 (k2.pops coreProgram rd) (n % claimGroup) (by omega) hn1 hv1
            (by rw [hrest, show claimGroup * (groupsOf n - 2 + 1) + n % claimGroup = n - claimGroup by ar]; rfl)
            (by simpa using hrw1)
          obtain ⟨h1p, h1a, h1w, h1k⟩ := this
          refine ⟨by rw [h1p, show groupsOf n - 2 + 1 = groupsOf n - 1 by omega]; simp,
            by rw [h1a, show groupsOf n - 2 + 1 = groupsOf n - 1 by omega], by simpa using h1w,
            fun H hH => h1k H fun i h1 h2 => by rw [hH i h1 h2, Nat.zero_add]⟩
      have hk2p : k2.pops coreProgram rd = gapPops o (n - n % claimGroup) (n % claimGroup) := by
        rw [Nat.zero_add, hloop.1, show n - claimGroup = claimGroup * (groupsOf n - 1) + n % claimGroup by ar] at hrest
        rw [gapPops_cancel hrest, show claimGroup + claimGroup * (groupsOf n - 1) = n - n % claimGroup by ar]
      have hle : σ (.n (val% «child_claim_list_mono» "s4.e.s0.t.s4#0")) =
          gen ^ (eP + claimCells * mStart o (n - n % claimGroup)) := by
        simp only [lastLoadsB, Bool.and_eq_true] at hll
        have h := loadedAt_sound hll.2 hat
        rw [vlast _ _ _ hro hat, ha0, Nat.zero_add] at h
        rw [loadHolds_eq h hloop.2.2.1.2, show claimGroup * groupsOf n = n - n % claimGroup by ar]
      obtain ⟨hka, hkk⟩ := htail mbSel1 k2 _ _ _ _ hat hfl hro hn2 hle hv2 hk2p
      simp only [ha0, hb0, and_false, ↓reduceIte, Nat.zero_add] at hka hkk
      refine ⟨?_, fun H hH => ?_⟩
      · rw [hacc mbSel1 hfl hsel, hsi, mbSel_calls1, Tree.accsKids, Tree.accsKids, Tree.accsKids, hloop.2.1, hka, ha0,
          Nat.zero_add]
        simp only [List.length_cons, List.length_nil, List.replicate, realize, hrec1, List.append_nil, mrecAccs,
          hb0, ↓reduceIte]
        simp
      · rw [ha0, Nat.zero_add] at hH
        have hH' : ∀ i, 1 ≤ i → i ≤ groupsOf n → H (mrecTok c0 i) = clSt cells (claimGroup * i) := fun i h1 h2 => by
          rw [hH i h1 h2]
          simp only [clCnt, show ¬ i ≤ 0 by omega, ↓reduceIte, Nat.mul_zero, Nat.zero_add, Nat.sub_zero]
        obtain ⟨d1, hd1⟩ := hloop.2.2.2 H hH'
        obtain ⟨d2, hd2⟩ := hkk H fun _ => hH _ (by omega) le_rfl
        refine ⟨.node sp [] [d1, d2], fun ins outs => hnode mbSel1 H _ ins outs hfl (hcp_of _ _ _ hro) hsel
          (fun x p off hx => ?_) ?_⟩
        · rw [htl, List.mem_singleton, Prod.mk.injEq] at hx
          obtain ⟨rfl, rfl, rfl⟩ := hx
          rw [show (σ mbCh).limb 0 * addressOfIndex (monoRec + fsToken) = mrecTok c0 1 from hrec1,
            hH' 1 le_rfl (by omega), Nat.mul_one]
          simp only [hsp, hC, ↓reduceIte]
          exact hsp1
        · simp only [monoCalls, ha0, hb0, ↓reduceIte, Tree.KSpecKids]
          exact ⟨fun _ => hd1 _ _, fun _ => hd2 _ _, trivial⟩
  · -- a first big frame, the big frames' loop, the groups' loop, the last claims
    have hsel : (if σ mbC = 0 then (if σ mbC2 = 0 then mbSel0 else mbSel1) else mbSel2) = mbSel2 := by
      simp [hC]
    rw [hsel] at hes hcalls hp
    have hat := atoms_hold_of hes
    obtain ⟨hro, hll, hfo⟩ := mbo_sel2
    have hfl := hfl_pops _ _ _ hro
    have ha0 : bigsOf n ≠ 0 := fun h => hC ((hC_of _ _ _ hro hat).mpr h)
    simp only [monoCalls, ha0, ↓reduceIte] at hk hcalls
    obtain ⟨k1, k2, k3, rfl⟩ : ∃ k1 k2 k3, ks = [k1, k2, k3] := by
      match ks, hkl with
      | [k1, k2, k3], _ => exact ⟨k1, k2, k3, rfl⟩
    obtain ⟨hn1, hv1, hn2, hv2, hn3, hv3, -⟩ := hk
    simp only [monoLast, ↓reduceIte, List.map_cons, List.map_nil] at hv3
    obtain ⟨hwf, hwl, hsi, htl⟩ := frameOk_parts hfo
    obtain ⟨hq1, hq2⟩ := h1 ha0
    rw [splice_witSplit hfl hwf _ (by rw [hcalls, popsKids_length]; rfl)] at hp
    simp only [Tree.popsKids, List.flatten_cons, List.flatten_nil, List.append_nil] at hp
    have hp' : ((mbAs mbSel2).flatMap atomWit).map (fun p => (p.1, p.2.words rd σ)) ++
        (k1.pops coreProgram rd ++ (k2.pops coreProgram rd ++ k3.pops coreProgram rd)) =
        gapPops o 0 (claimBig + (n - claimBig)) := by rw [show claimBig + (n - claimBig) = n by ar]; exact hp
    obtain ⟨hown, hrest⟩ := gapPops_split hp' (by rw [List.length_map]; exact hwl)
    rw [Nat.zero_add] at hrest
    obtain ⟨hrw1, hsp1⟩ := mono_first hfo cBig_eq eBig_eq (by decide) rfl (mbAs_holds hat) hmem hinc
      (by ar) hl pR pE hσc hown
    -- the big frames after the first
    have hloop1 : k1.pops coreProgram rd = gapPops o claimBig (claimBig * (bigsOf n - 1)) ∧
        k1.accs coreProgram tk = mrecRun c0 1 (bigsOf n - 1) ∧
        RecWalk rd c0 rg eP o (bigsOf n) (claimBig * bigsOf n) ∧ ∀ H : K → KeccakState,
        (∀ i, 1 ≤ i → i ≤ bigsOf n → H (mrecTok c0 i) = clSt cells (claimBig * i)) →
        ∃ d, ∀ ins outs, k1.KSpec coreProgram tk H d ins outs := by
      by_cases ha1 : bigsOf n = 1
      · simp only [ha1, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte] at hv1
        obtain ⟨⟨g, σk, rfl⟩, -⟩ := hv1
        exact ⟨by rw [pops_phantom, ha1, Nat.sub_self, Nat.mul_zero, gapPops_zero], by rw [accs_phantom, ha1]; rfl,
          by rw [ha1, Nat.mul_one]; exact hrw1, fun _ _ => ⟨KDec.none, fun _ _ => by rw [Tree.KSpec]; trivial⟩⟩
      · simp only [ha1, ne_eq, not_false_eq_true, decide_true, ↓reduceIte, List.map_cons, List.map_nil] at hv1
        rw [hq1, hb, hσc, pB, ← pow_one gen] at hv1
        have hnb1 := MLoopOk.nb_eq mlo1_ok
        have hT1 := mframes_step (base := 0) (M := bigsOf n) hl (.inr rfl) (dvd_zero _) hnb1 (by ar)
        have := mloop_own (G := claimBig) (cw := 83200) (ew := 4564516864) mlp_find1 ml_not_free.2.2.1 mlo1_ok
          cBig_eq eBig_eq (by decide) hK.2.2.1 hmem hinc
          (M := bigsOf n) (c := c0) (s0 := 0) (base := base) (by omega) (by ar)
          (T := fun i => clSt cells (0 + claimBig * i)) hT1
          (bigsOf n - 2) 1 k1 (k2.pops coreProgram rd ++ k3.pops coreProgram rd) (n - claimBig * bigsOf n)
          (by omega) hn1 hv1
          (by rw [hrest, show claimBig * (bigsOf n - 2 + 1) + (n - claimBig * bigsOf n) = n - claimBig by ar]; rfl)
          (by simpa using hrw1)
        obtain ⟨h1p, h1a, h1w, h1k⟩ := this
        refine ⟨by rw [h1p, show bigsOf n - 2 + 1 = bigsOf n - 1 by omega]; simp,
          by rw [h1a, show bigsOf n - 2 + 1 = bigsOf n - 1 by omega], by simpa using h1w,
          fun H hH => h1k H fun i h1 h2 => by rw [hH i h1 h2, Nat.zero_add]⟩
    have hrest2 : k2.pops coreProgram rd ++ k3.pops coreProgram rd =
        gapPops o (claimBig * bigsOf n) (n - claimBig * bigsOf n) := by
      rw [hloop1.1, show n - claimBig = claimBig * (bigsOf n - 1) + (n - claimBig * bigsOf n) by ar] at hrest
      rw [gapPops_cancel hrest, show claimBig + claimBig * (bigsOf n - 1) = claimBig * bigsOf n by ar]
    have vmid : σ (.n (val% «child_claim_list_mono» "mid")) = gen ^ (c0 + monoRec * bigsOf n) := by
      have h := hro
      simp only [runOk, Bool.and_eq_true, and_assoc] at h
      rw [monoIs_sound h.2.2.2.1 hat, hσc, hb, rec_pow]
    -- the groups after the big frames
    have hloop2 : k2.pops coreProgram rd = gapPops o (claimBig * bigsOf n) (claimGroup * groupsOf n) ∧
        k2.accs coreProgram tk = mrecRun c0 (bigsOf n) (groupsOf n) ∧
        RecWalk rd c0 rg eP o (bigsOf n + groupsOf n) (claimBig * bigsOf n + claimGroup * groupsOf n) ∧
        ∀ H : K → KeccakState, (∀ i, i ≤ groupsOf n → H (mrecTok c0 (bigsOf n + i)) =
          clSt cells (claimBig * bigsOf n + claimGroup * i)) →
        ∃ d, ∀ ins outs, k2.KSpec coreProgram tk H d ins outs := by
      by_cases hb0 : groupsOf n = 0
      · simp only [hb0, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte] at hv2
        obtain ⟨⟨g, σk, rfl⟩, -⟩ := hv2
        exact ⟨by rw [pops_phantom, hb0, Nat.mul_zero, gapPops_zero], by rw [accs_phantom, hb0]; rfl,
          by rw [hb0, Nat.mul_zero, Nat.add_zero, Nat.add_zero]; exact hloop1.2.2.1,
          fun _ _ => ⟨KDec.none, fun _ _ => by rw [Tree.KSpec]; trivial⟩⟩
      · simp only [hb0, ne_eq, not_false_eq_true, decide_true, ↓reduceIte, List.map_cons, List.map_nil] at hv2
        rw [hq2, hg, vmid, pB, ← pow_zero gen] at hv2
        have := mloop_own mlp_find2 ml_not_free.2.2.2 mlo2_ok cGroup_eq eGroup_eq (by decide) hK.2.2.2.1 hmem hinc
          (M := groupsOf n) (c := c0 + monoRec * bigsOf n) (s0 := claimBig * bigsOf n) (base := base) (by omega)
          (by ar) (T := fun i => clSt cells (claimBig * bigsOf n + claimGroup * i))
          (mframes_step hl (.inl rfl) (by simp only [claimBig, claimGroup]; omega) (MLoopOk.nb_eq mlo2_ok) (by ar))
          (groupsOf n - 1) 0 k2 (k3.pops coreProgram rd) (n % claimGroup) (by omega) hn2 hv2
          (by rw [hrest2, show claimGroup * (groupsOf n - 1 + 1) + n % claimGroup = n - claimBig * bigsOf n by ar,
            Nat.mul_zero, Nat.add_zero])
          (by rw [recWalk_shift, Nat.add_zero, Nat.mul_zero, Nat.add_zero]; exact hloop1.2.2.1)
        obtain ⟨h2p, h2a, h2w, h2k⟩ := this
        refine ⟨by rw [h2p, show groupsOf n - 1 + 1 = groupsOf n by omega, Nat.mul_zero, Nat.add_zero],
          by rw [h2a, mrecRun_shift, Nat.add_zero, show groupsOf n - 1 + 1 = groupsOf n by omega],
          by rw [recWalk_shift] at h2w; exact h2w,
          fun H hH => h2k H fun i _ h2 => by rw [mrecTok_shift]; exact hH i h2⟩
    have hk3p : k3.pops coreProgram rd = gapPops o (n - n % claimGroup) (n % claimGroup) := by
      rw [hloop2.1, show n - claimBig * bigsOf n = claimGroup * groupsOf n + n % claimGroup by ar] at hrest2
      rw [gapPops_cancel hrest2, show claimBig * bigsOf n + claimGroup * groupsOf n = n - n % claimGroup by ar]
    have hle : σ (.n (val% «child_claim_list_mono» "s4.t.s5#0")) =
        gen ^ (eP + claimCells * mStart o (n - n % claimGroup)) := by
      simp only [lastLoadsB, Bool.and_eq_true] at hll
      have h := loadedAt_sound hll.2 hat
      rw [vlast _ _ _ hro hat] at h
      rw [loadHolds_eq h hloop2.2.2.1.2, show claimBig * bigsOf n + claimGroup * groupsOf n = n - n % claimGroup by ar]
    obtain ⟨hka, hkk⟩ := htail mbSel2 k3 _ _ _ _ hat hfl hro hn3 hle hv3 hk3p
    simp only [ha0, false_and, ↓reduceIte] at hka hkk
    refine ⟨?_, fun H hH => ?_⟩
    · rw [hacc mbSel2 hfl hsel, hsi, mbSel_calls2, Tree.accsKids, Tree.accsKids, Tree.accsKids, Tree.accsKids,
        hloop1.2.1, hloop2.2.1, hka]
      simp only [List.length_cons, List.length_nil, List.replicate, realize, hrec1, List.append_nil, mrecAccs,
        show bigsOf n + groupsOf n ≠ 0 by omega, ↓reduceIte]
      rw [show mrecRun c0 (bigsOf n) (groupsOf n) = mrecRun c0 (1 + (bigsOf n - 1)) (groupsOf n) by
        rw [show 1 + (bigsOf n - 1) = bigsOf n by omega], ← List.append_assoc, mrecRun_append,
        show bigsOf n - 1 + groupsOf n = bigsOf n + groupsOf n - 1 by omega]
      simp
    · have hH1 : ∀ i, 1 ≤ i → i ≤ bigsOf n → H (mrecTok c0 i) = clSt cells (claimBig * i) := fun i h1 h2 => by
        rw [hH i h1 (by omega)]
        simp only [clCnt, h2, ↓reduceIte]
      have hH2 : ∀ i, i ≤ groupsOf n → H (mrecTok c0 (bigsOf n + i)) =
          clSt cells (claimBig * bigsOf n + claimGroup * i) := fun i h2 => by
        have e : clCnt (bigsOf n) (bigsOf n + i) = claimBig * bigsOf n + claimGroup * i := by
          simp only [clCnt]
          split_ifs with h
          · have : i = 0 := by omega
            subst this; simp
          · rw [show bigsOf n + i - bigsOf n = i by omega]
        rw [hH (bigsOf n + i) (by omega) (by omega), e]
      obtain ⟨d1, hd1⟩ := hloop1.2.2.2 H hH1
      obtain ⟨d2, hd2⟩ := hloop2.2.2.2 H hH2
      obtain ⟨d3, hd3⟩ := hkk H fun _ => hH _ (by omega) le_rfl
      refine ⟨.node sp [] [d1, d2, d3], fun ins outs => hnode mbSel2 H _ ins outs hfl (hcp_of _ _ _ hro) hsel
        (fun x p off hx => ?_) ?_⟩
      · rw [htl, List.mem_singleton, Prod.mk.injEq] at hx
        obtain ⟨rfl, rfl, rfl⟩ := hx
        rw [show (σ mbCh).limb 0 * addressOfIndex (monoRec + fsToken) = mrecTok c0 1 from hrec1,
          hH1 1 le_rfl (by omega), Nat.mul_one]
        simp only [hsp, hC, ↓reduceIte]
        exact hsp1
      · simp only [monoCalls, ha0, ↓reduceIte, Tree.KSpecKids]
        exact ⟨fun _ => hd1 _ _, fun _ => hd2 _ _, fun _ => hd3 _ _, trivial⟩

end

end LeanVM.Guest.B1.Digest
