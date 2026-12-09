/-
  LeanVM.Guest.B1.Digest.AnyOwnNode

  `child_claim_list_any`'s tree: its token accesses are its records' and every heap giving each record its sponge
  state decorates it.
-/

module

public import LeanVM.Guest.B1.Digest.AnyOwnCh
public import LeanVM.Guest.B1.Digest.ClaimOwnChNode
import LeanVM.Guest.ValRef
import LeanVM.Guest.Value.Bits
import LeanVM.Guest.Data.ValNames.child_claim_list_any
import LeanVM.Guest.B1.Da.AtBase
import Mathlib.Tactic.Ring

/-!
# The walk by hinted indices' tree

`any_own`: a valid `child_claim_list_any` tree of honest shape on a child's `n` claims `cells` (`ChildMem`),
returning their digest, popping their indices in order (`idxPops o 0 n`), its chain buffer at `g^c0`: its accesses
are `recAccs c0 (a + b)` (`a` big frames, `b` groups), and every heap giving record `r` the sponge after its frames'
claims, `clSt cells (clCnt a r)`, decorates it. Its frames read the claims in the list's order, so the records are
the declared list's.
-/

namespace LeanVM.Guest.B1.Digest

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.EndExec
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Guest.Value LeanVM.Guest.Value.Keccak
open LeanVM.Protocol.Verifier (gen)
open LeanVM.Guest.B1.Main (spliceS)

@[expose] public section

/-- A skeleton of hints then `r` frames splices the hints' entries, then the first `r` callees'. -/
theorem spliceS_wits {rd : Reader} {σ : Val} (r : ℕ) (ks : List (List Pop)) :
    ∀ W : List (String × Dest), spliceS rd σ (W.map some ++ List.replicate r none) ks =
      W.map (fun p => (p.1, p.2.words rd σ)) ++ ((List.range r).map fun i => ks.getD i []).flatten
  | [] => spliceS_nones r ks
  | w :: W => by
    rw [List.map_cons, List.cons_append, List.map_cons, List.cons_append, ← spliceS_wits r ks W]
    rfl

/-- **Frames from claim `base` step the sponge**, each frame's claims in the list's order. -/
theorem any_frames_step {cells : List E} {n : ℕ} (hl : cells.length = claimCells * n) {base G nb M : ℕ}
    (hG : G = claimGroup ∨ G = claimBig) (hbase : claimGroup ∣ base) (hnb : 16 * (claimCells * G) = rate * nb)
    (hM : base + G * M ≤ n) :
    ∀ i < M, clSt cells (base + G * (i + 1)) = absorbChunks nb (clSt cells (base + G * i))
      (cellsBytes (cellsOf cells (base + G * i) G)) := by
  intro i hi
  have hle : G * (i + 1) ≤ G * M := Nat.mul_le_mul_left _ hi
  rw [frames_step hl hG hbase hnb hM rfl i hi, List.drop_drop, cellsOf_take (by
    rw [hl]; apply Nat.mul_le_mul_left; rw [Nat.mul_add, Nat.mul_one] at hle; omega)]
  congr 4
  ring

theorem idxPops_congr (o : ℕ → ℕ) {s s' m m' : ℕ} (h1 : s = s') (h2 : m = m') : idxPops o s m = idxPops o s' m' := by
  subst h1 h2; rfl

theorem flatten_range2 (x y : List Pop) : ((List.range 2).map fun i => [x, y].getD i []).flatten = x ++ y := by
  simp [List.range_succ]

theorem flatten_range3 (x y z : List Pop) :
    ((List.range 3).map fun i => [x, y, z].getD i []).flatten = x ++ (y ++ z) := by
  simp [List.range_succ]

theorem idxPops_split3 (o : ℕ → ℕ) {s A B C D : ℕ} (h : s + A + B + C = D) :
    idxPops o s (D - s) = idxPops o s A ++ (idxPops o (s + A) B ++ idxPops o (s + A + B) C) := by
  rw [idxPops_append, idxPops_append]
  congr 1; omega

/-- **`child_claim_list_any`'s tree owns its records.** -/
theorem any_own {tk : FnId → V → Bool} (hK : AnyKinds tk) {n eP rg Lr c0 : ℕ} {o : ℕ → ℕ} (hn0 : 0 < n)
    (hn : n < 2 ^ 23) {rdm : Reader} {t : Tree} {cells : List E} {mks : ℕ → E} {base lim d0 d1 : E}
    (hl : cells.length = claimCells * n) (hmem : ChildMem rdm rg eP Lr n o cells mks)
    (hd : [d0, d1] = digestCells (keccak256 (cellsBytes cells)))
    (hv : t.Valid coreProgram rdm [gen ^ eP, gen ^ rg, base, lim, gen ^ bigsOf n, gen ^ groupsOf n,
      gen ^ (n % claimGroup)] [d0, d1])
    (hH : anyHonest n t) (hpo : t.pops coreProgram rdm = idxPops o 0 n)
    (hc0 : ∀ σ bufs ks, t = .node fn_idx% «child_claim_list_any» σ bufs ks → σ anChain = gen ^ c0) :
    t.accs coreProgram tk = recAccs c0 (bigsOf n + groupsOf n) ∧
      ∀ H : K → KeccakState, (∀ r, 1 ≤ r → r ≤ bigsOf n + groupsOf n →
        H (recTok c0 r) = clSt cells (clCnt (bigsOf n) r)) →
        ∃ d, ∀ ins outs, t.KSpec coreProgram tk H d ins outs := by
  obtain ⟨σ, ks, rfl, hQ, hcs, -, -⟩ := hH
  have hσc := hc0 σ _ ks rfl
  have hv0 := hv
  obtain ⟨hb, hg, hr, -, h1, h0⟩ := hQ
  obtain ⟨fn', hf', hp, es, vs, hw, hret, hes, hk⟩ := hv
  rw [an_find] at hf'
  obtain rfl := Option.some.inj hf'
  have hr17 : n % claimGroup < 17 := Nat.mod_lt _ (by decide)
  have hwalk := an_walk σ hr hr17
  have hw' := hw
  rw [hwalk] at hw'
  obtain ⟨rfl, rfl⟩ := Out.ret.inj hw'
  rw [hcs _ _ _ an_find hw] at hk
  have hpk := hpo
  rw [Tree.pops_node an_find hwalk] at hpk
  simp only [List.map_cons, List.map_nil] at hret
  rw [an_params] at hp
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hp
  obtain ⟨pe, pr, -, -, -, -, -⟩ := hp
  obtain ⟨c36, cC, c38, cC2, olast, omid, f0, f1, f2, si0, si1, si2, tl0, tl1, tl2, cp0, cp1, cp2, hpa, hvs, gsp, bsp,
    gto, gmo, bto, bmo, gml, gld, gnb, gnb0, bml, bld, bnb, bnb0⟩ := any_ownOk
  obtain ⟨w1, w2, sk0, sk1, sk2, hkp, htks, hgd⟩ := any_ownOk2
  obtain ⟨y0, y0', y1, y1', z0, z0', z1, z1', x0, x0', x1, x1'⟩ := any_copies
  obtain ⟨⟨⟨⟨⟨hfret, hfpaths⟩, -⟩, -⟩, -⟩, -⟩ : _ := by
    have := cca_framesOk
    simp only [framesOk, Bool.and_eq_true] at this
    exact this
  obtain ⟨fl0, fl1, fl2⟩ := anSel_flatND
  have htk : ∀ v, tk fn_idx% «child_claim_list_any» v = tb anyBits v := hK.2.2.1
  set a := bigsOf n with ha
  set b := groupsOf n with hb'
  set r := n % claimGroup with hr'
  have hn' : n = claimBig * a + claimGroup * b + r := by
    simp only [ha, hb', hr', bigsOf, groupsOf, claimBig, claimGroup]; omega
  have hb8 : b < 8 := by simp only [hb', groupsOf]; omega
  have hpre : ∀ a' ∈ atomsIn anPre, a'.Holds rdm σ := by
    have hsub : ∀ l : List Stmt, (∀ e ∈ l.flatMap (flEvs σ), e.Holds rdm σ) → ∀ l', l = anPre ++ l' →
        ∀ a' ∈ atomsIn anPre, a'.Holds rdm σ := fun l h l' e a' ha' => by
      subst e
      exact atoms_hold_of (l := anPre ++ l') h a' (by rw [atomsIn_append]; exact List.mem_append_left _ ha')
    split_ifs at hes
    · exact hsub _ hes _ rfl
    · exact hsub _ hes _ rfl
    · exact hsub _ hes _ rfl
  have hC : σ anC = 0 ↔ a = 0 := by
    rw [add_sound cC hpre, const_sound c36 hpre]
    exact one_add_ne hb (by simp only [ha, bigsOf]; omega)
  have vlast : σ (.n (val% «child_claim_list_any» "last")) = gen ^ (c0 + keccakState * (a + b)) := by
    rw [mono_sound hpre 40, (List.isPerm_iff.mp olast).map σ |>.prod_eq]
    simp only [List.map_cons, List.map_append, List.map_replicate, List.prod_cons, List.prod_append,
      List.prod_replicate, hσc, hb, hg, ← pow_mul, ← pow_add]
    exact congrArg (HPow.hPow gen) (by ring)
  have vmid : σ (.n (val% «child_claim_list_any» "mid")) = gen ^ (c0 + keccakState * a) := by
    rw [monoIs_sound omid hpre, hσc, hb, ← pow_mul, ← pow_add, Nat.mul_comm a]
  have hpreF : (clPre n cells).length % rate = 0 := clPre_rate n hl
  have hpreS : absorbChunks ((clPre n cells).length / rate) zeroState (clPre n cells) =
      clSt cells (clCnt a (a + b)) := by
    rw [clCnt_last]; rfl
  have hSn : claimBig * a + claimGroup * b + r = n := hn'.symm
  -- the last claims, on the list's last claims
  have htl : ∀ (f : ℕ) (k : Tree) (d0' d1' : V), f < 2 → (f = 1 ↔ a + b = 0) →
      lastIdx n = claimGroup * f + r → k.name = cclNames[lastIdx n]! → [σ d0', σ d1'] = [d0, d1] →
      k.Valid coreProgram rdm [σ (.n (val% «child_claim_list_any» "last")),
        σ (.n (val% «child_claim_list_any» "entries_ptr")), σ (.n (val% «child_claim_list_any» "region")),
        σ (.n (val% «child_claim_list_any» "tail_base")), σ (.n (val% «child_claim_list_any» "last_g"))]
        [σ d0', σ d1'] →
      k.pops coreProgram rdm = idxPops o (claimBig * a + claimGroup * b) r →
      k.accs coreProgram tk = (if a + b = 0 then [] else [(false, recTok c0 (a + b))]) ∧
        ∀ H : K → KeccakState, (0 < a + b → H (recTok c0 (a + b)) = clSt cells (clCnt a (a + b))) →
          ∃ d, ∀ ins outs, k.KSpec coreProgram tk H d ins outs := by
    intro f k d0' d1' hf hfe hfi hkn hdd hkv hkp
    have hname : k.name = ccaLastIdx r f + 1 := by
      rw [hkn, cclNames_getElem! _ (lastIdx_lt34 n), hfi, cclNames_idx _ hr17 _ hf]
    have hdig : [σ d0', σ d1'] = digestCells (keccak256 (clPre n cells ++
        cellsBytes (cellsOf cells (claimBig * a + claimGroup * b) r))) := by
      rw [hdd, cellsOf_drop hl hSn, clPre_append, hd]
    rw [hdig, vlast, pe, pr] at hkv
    obtain ⟨hka, hkk⟩ := anyLast_own hK hr17 hf hpreF (fun h1 => by
        have h0 : a + b = 0 := hfe.mp h1
        rw [clPre, show bigsOf n = 0 by omega, show groupsOf n = 0 by omega]
        simp [cellsBytes])
      hname hkv hkp hmem (by omega)
    have hstF : (gen ^ (c0 + keccakState * (a + b)) : E).limb 0 * addressOfIndex fsToken = recTok c0 (a + b) :=
      recTok_of c0 (a + b)
    refine ⟨?_, fun H hH => hkk H fun hf0 => ?_⟩
    · rw [hka, hstF]
      by_cases h : a + b = 0
      · simp [hfe.mpr h, h]
      · have : f ≠ 1 := fun h' => h (hfe.mp h')
        simp only [this, h, ↓reduceIte]
    · have hpos : 0 < a + b := Nat.pos_of_ne_zero fun h => (show f ≠ 1 by omega) (hfe.mpr h)
      rw [hstF, hH hpos, hpreS]
  -- the node's decoration
  set sp : V → KeccakState := if σ anC = 0 then (grpSpec (fn% «child_claim_list_any»)).spOf σ zeroState
    else (bigSpec (fn% «child_claim_list_any»)).spOf σ zeroState with hsp
  have hgS : (grpSpec (fn% «child_claim_list_any»)).Sp ((grpSpec (fn% «child_claim_list_any»)).spOf σ zeroState) σ
      zeroState := ChainSpec.sp_spOf gsp σ fun _ => rfl
  have hbS : (bigSpec (fn% «child_claim_list_any»)).Sp ((bigSpec (fn% «child_claim_list_any»)).spOf σ zeroState) σ
      zeroState := ChainSpec.sp_spOf bsp σ fun _ => rfl
  have hknode : KNode coreProgram tk fn_idx% «child_claim_list_any» σ sp [] := by
    refine KNode.of_paths an_find any_not_free.1 hfret hfpaths (fun v hv => ?_) (fun p hp c hc => ?_)
      (fun v hv => by rw [htk]; exact List.all_eq_true.mp htks v hv) hw fun gs hgs p hp hg hsub _ => ?_
    · have := List.all_eq_true.mp hkp v hv
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at this
      refine ⟨by rw [htk]; exact this.1, ?_⟩
      simp only [Program.temps, an_find]; exact this.2
    · rw [← pathsK_eq] at hp
      have := List.all_eq_true.mp (List.all_eq_true.mp hgd p hp) c hc
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at this
      refine ⟨by rw [htk]; exact this.1, ?_⟩
      simp only [Program.temps, an_find]; exact this.2
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hgs
      rcases hgs with rfl | rfl
      · have hcb : σ anC ≠ 0 := fun h => absurd ((hg _ (of_decide_eq_true (List.all_eq_true.mp hsub _
          List.mem_cons_self))).1 h) (by simp)
        refine ⟨zeroState, ?_, fun h => absurd h (by simp [bigSpec, frameSpec])⟩
        simp only [hsp, hcb, ↓reduceIte]; exact hbS
      · have hcb : σ anC = 0 := (hg _ (of_decide_eq_true (List.all_eq_true.mp hsub _ List.mem_cons_self))).2 rfl
        refine ⟨zeroState, ?_, fun h => absurd h (by simp [grpSpec, frameSpec])⟩
        simp only [hsp, hcb, ↓reduceIte]; exact hgS
  have hnil : (fn% «child_claim_list_any»).params.filter (tk fn_idx% «child_claim_list_any») = [] := by
    rw [List.filter_eq_nil_iff]
    intro v hv
    have := List.all_eq_true.mp hpa v hv
    simp only [Bool.not_eq_true'] at this
    simp [htk, this]
  -- the node's clauses, from its run
  have hnode : ∀ (sel : List Stmt) (H : K → KeccakState) (ds : List KDec) ins outs, sel.all sFlat = true →
      noTokCopy (tb anyBits) sel = true →
      (if σ anC = 0 then (if σ anC2 = 0 then anSel0 else anSel1) else anSel2) = sel →
      (∀ x p off, (x, p, off) ∈ tokLoads (tb anyBits) sel → sp x = H ((σ p).limb 0 * addressOfIndex off)) →
      Tree.KSpecKids coreProgram tk H sp (anyCalls n σ) ks ds →
      (Memory.Tree.node fn_idx% «child_claim_list_any» σ (anyBufs n σ) ks).KSpec coreProgram tk H
        (.node sp [] ds) ins outs := by
    intro sel H ds ins outs hfl hcp hsel hld hks
    rw [Tree.KSpec]
    refine ⟨hknode, fn% «child_claim_list_any», _, _, an_find, hwalk, fun i p hp' ht => ?_,
      fun i p hp' ht => ?_, fun x y hx ht => ?_, fun x p off hx ht => ?_, ?_⟩
    · rw [htk, (by simpa using List.all_eq_true.mp hpa p (List.mem_of_getElem? hp') : tb anyBits p = false)] at ht
      cases ht
    · rw [htk, (by simpa using List.all_eq_true.mp hvs p (List.mem_of_getElem? hp') : tb anyBits p = false)] at ht
      cases ht
    · rw [hsel] at hx
      have := List.all_eq_true.mp hcp _ (atom_mem_flat hfl hx)
      rw [htk] at ht
      revert this; simp [ht]
    · rw [hsel] at hx
      rw [htk] at ht
      exact hld x p off (mem_tokLoads (atom_mem_flat hfl hx) ht)
    · rw [hcs _ _ _ an_find hwalk]; exact hks
  -- the node's accesses
  have hacc : ∀ sel : List Stmt, sel.all sFlat = true →
      (if σ anC = 0 then (if σ anC2 = 0 then anSel0 else anSel1) else anSel2) = sel →
      (Memory.Tree.node fn_idx% «child_claim_list_any» σ (anyBufs n σ) ks).accs coreProgram tk =
        realize σ (sItems (tb anyBits) [] sel) (Tree.accsKids coreProgram tk ks) := by
    intro sel hfl hsel
    rw [accs_node an_find hwalk, hnil, hsel, evAccs_flat _ _ _ hfl, funext htk]
  -- the node's pops
  have hpops : ∀ sel : List Stmt, sel.all flatND = true →
      (if σ anC = 0 then (if σ anC2 = 0 then anSel0 else anSel1) else anSel2) = sel →
      spliceS rdm σ (sel.filterMap popSD) (Tree.popsKids coreProgram rdm ks) = idxPops o 0 n := by
    intro sel hfl hsel
    rw [← splice_flatND _ hfl, ← hsel]; exact hpk
  have hrec1 : (σ anChain).limb 0 * addressOfIndex (keccakState + fsToken) = recTok c0 1 := by
    rw [hσc, Da.limb0_gen_pow_mul]; rfl
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, l0nb, -⟩ := AnyLoopOk.parts any_loop0_ok
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, l1nb, -⟩ := AnyLoopOk.parts any_loop1_ok
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, l2nb, -⟩ := AnyLoopOk.parts any_loop2_ok
  have hlen : cells.length = claimCells * n := hl
  -- the first frame's message, at the node's first `G` pops
  have hfirst : ∀ (sel : List Stmt) (s : ChainSpec) (G : ℕ), (∀ e ∈ sel.flatMap (flEvs σ), e.Holds rdm σ) →
      s.final = false → 16 * (claimCells * G) = rate * s.nb → s.msg.length = claimCells * G →
      (List.range (claimCells * G)).all (fun i => msgCellOk (atomsIn sel)
        (.n (val% «child_claim_list_any» "entries_ptr")) (i % claimCells) (s.msg.getD i none)
        (witVar ((atomsIn sel).flatMap atomWit) (i / claimCells))) = true → G ≤ n →
      ((atomsIn sel).flatMap atomWit).map (fun p => (p.1, p.2.words rdm σ)) = idxPops o 0 G →
      s.state σ zeroState s.nb = clSt cells G := by
    intro sel s G hes' hfin hnb' hml hld hGn hpo'
    refine first_frame hfin hnb' ?_ (by rw [hlen]; exact Nat.mul_le_mul_left _ hGn)
    rw [idx_vals hml (fun i hi => List.all_eq_true.mp hld i (List.mem_range.mpr hi)) (atoms_hold_of hes') pe hpo'
      hmem (by omega), cellsOf_take (by rw [hlen]; exact Nat.mul_le_mul_left _ (by omega))]
    simp
  by_cases ha0 : a = 0
  · have hC0 : σ anC = 0 := hC.mpr ha0
    rw [ite_eq_left hC0] at hes
    have hz : ∀ a' ∈ atomsIn anZpre, a'.Holds rdm σ := by
      have hsub : ∀ z : List Stmt, (∀ e ∈ (anPre ++ .ite anC [] [] :: (anZpre ++ z)).flatMap (flEvs σ),
          e.Holds rdm σ) → ∀ a' ∈ atomsIn anZpre, a'.Holds rdm σ := fun z h a' ha' =>
        atoms_hold_of h a' (by
          rw [atomsIn_append, show atomsIn (Stmt.ite anC [] [] :: (anZpre ++ z)) = atomsIn anZpre ++ atomsIn z by
            rw [← atomsIn_append]; rfl]
          exact List.mem_append_right _ (List.mem_append_left _ ha'))
      split_ifs at hes
      · exact hsub (.ite anC2 [] [] :: (anZ1 ++ anPost)) hes
      · exact hsub (.ite anC2 [] [] :: (anZ2 ++ anPost)) hes
    have hC2 : σ anC2 = 0 ↔ b = 0 := by
      rw [add_sound cC2 hz, const_sound c38 hz]
      exact one_add_ne hg (by simp only [hb', groupsOf]; omega)
    by_cases hb0 : b = 0
    · have hC2' : σ anC2 = 0 := hC2.mpr hb0
      have hsel : (if σ anC = 0 then (if σ anC2 = 0 then anSel0 else anSel1) else anSel2) = anSel0 := by
        simp [hC0, hC2']
      rw [ite_eq_left hC2'] at hes
      simp only [anyCalls, ← ha, ← hb', ha0, hb0, ↓reduceIte, anyLast] at hk
      obtain ⟨k, rfl⟩ : ∃ k, ks = [k] := by
        have := B1.kidsValid_length hk
        simp only [List.length_cons, List.length_nil] at this
        match ks, this with
        | [k], _ => exact ⟨k, rfl⟩
      obtain ⟨hkn, hkv, -⟩ := hk
      simp only [ite_true, List.map_cons, List.map_nil] at hkv
      have hkp : k.pops coreProgram rdm = idxPops o (claimBig * a + claimGroup * b) r := by
        have := hpops anSel0 fl0 hsel
        rw [sk0, show ([none] : List (Option (String × Dest))) = (([] : List (String × Dest)).map some ++
          List.replicate 1 none) from rfl, spliceS_wits] at this
        simp only [List.map_nil, List.nil_append, List.range_one, List.map_cons, Tree.popsKids, List.getD_cons_zero,
          List.flatten_cons, List.flatten_nil, List.append_nil] at this
        rw [this]
        refine idxPops_congr o (by rw [ha0, hb0]; simp) ?_
        rw [ha0, hb0] at hn'; simpa using hn'
      have hfi : lastIdx n = claimGroup * 1 + r := by
        unfold lastIdx
        rw [ite_eq_left (show bigsOf n = 0 ∧ groupsOf n = 0 from ⟨ha0, hb0⟩), Nat.mul_one]
      obtain ⟨hka, hkk⟩ := htl 1 k _ _ (by norm_num) (by simp [ha0, hb0]) hfi hkn
        (by rw [← copy2 hes y0 y1, ← copy2 hes y0' y1', hret]) hkv hkp
      refine ⟨?_, fun H hH => ?_⟩
      · rw [hacc anSel0 f0 hsel, si0, Tree.accsKids, Tree.accsKids, hka]
        simp [realize, recAccs, ha0, hb0]
      · obtain ⟨dk, hdk⟩ := hkk H (fun h => absurd h (by omega))
        refine ⟨.node sp [] [dk], fun ins outs => hnode anSel0 H _ ins outs f0 cp0 hsel
          (fun x p off hx => by rw [tl0] at hx; simp at hx) ?_⟩
        simp only [anyCalls, ← ha, ← hb', ha0, hb0, ↓reduceIte, Tree.KSpecKids]
        exact ⟨fun _ => hdk _ _, trivial⟩
    · have hC2' : σ anC2 ≠ 0 := fun h => hb0 (hC2.mp h)
      have hsel : (if σ anC = 0 then (if σ anC2 = 0 then anSel0 else anSel1) else anSel2) = anSel1 := by
        simp [hC0, hC2']
      rw [ite_eq_right hC2'] at hes
      simp only [anyCalls, ← ha, ← hb', ha0, hb0, ↓reduceIte, anyLast] at hk
      obtain ⟨k1, k2, rfl⟩ : ∃ k1 k2, ks = [k1, k2] := by
        have := B1.kidsValid_length hk
        simp only [List.length_cons, List.length_nil] at this
        match ks, this with
        | [k1, k2], _ => exact ⟨k1, k2, rfl⟩
      obtain ⟨hn1, hv1, hn2, hv2, -⟩ := hk
      simp only [ite_true, List.map_cons, List.map_nil] at hv2
      -- the loop over the groups after the first
      have hT : ∀ i < b, clSt cells (0 + claimGroup * (i + 1)) = absorbChunks
          (loopSpec (fn% «child_claim_list_any_loop0»)).nb (clSt cells (0 + claimGroup * i))
            (cellsBytes (cellsOf cells (0 + claimGroup * i) claimGroup)) :=
        any_frames_step hlen (.inl rfl) (dvd_zero _) l0nb (by simp only [claimBig, claimGroup] at hn' ⊢; omega)
      have hloop : (k1.pops coreProgram rdm).length = claimGroup * (b - 1) ∧
          (k1.pops coreProgram rdm = idxPops o claimGroup (claimGroup * (b - 1)) →
            k1.accs coreProgram tk = recRun c0 1 (b - 1) ∧ ∀ H : K → KeccakState,
              (∀ i, 1 ≤ i → i ≤ b → H (recTok c0 i) = clSt cells (claimGroup * i)) →
              ∃ d, ∀ ins outs, k1.KSpec coreProgram tk H d ins outs) := by
        by_cases hb1 : b = 1
        · simp only [hb1, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte] at hv1
          obtain ⟨⟨g, σk, rfl⟩, -⟩ := hv1
          refine ⟨by rw [Tree.pops, hb1]; rfl, fun _ => ⟨by rw [accs_phantom, hb1]; rfl,
            fun _ _ => ⟨KDec.none, fun _ _ => by rw [Tree.KSpec]; trivial⟩⟩⟩
        · simp only [hb1, ne_eq, not_false_eq_true, decide_true, ↓reduceIte, List.map_cons, List.map_nil] at hv1
          rw [(h0 ha0), hg, hσc, pe, pr, ← pow_one gen] at hv1
          have := anyLoop_own any_find0 any_not_free.2.1 any_loop0_ok
            hK.2.2.2.1 (M := b) (by omega) hmem (I0 := 0) (by simp only [claimBig, claimGroup] at hn' ⊢; omega)
            (T := fun i => clSt cells (0 + claimGroup * i)) hT (b - 2) 1 k1 (by omega) hn1 hv1
          rw [show b - 2 + 1 = b - 1 by omega, show 0 + claimGroup * 1 = claimGroup by ring] at this
          refine ⟨this.1, fun hp1 => ?_⟩
          obtain ⟨h1a, h1k⟩ := this.2 hp1
          refine ⟨by rw [h1a, loopAccs_eq, show b - 2 + 1 = b - 1 by omega], fun H hH => h1k H fun i h1 h2 => ?_⟩
          rw [hH i h1 h2, Nat.zero_add]
      -- the pops
      have hsplit := hpops anSel1 fl1 hsel
      rw [sk1, show ([none, none] : List (Option (String × Dest))) = List.replicate 2 none from rfl,
        spliceS_wits] at hsplit
      simp only [Tree.popsKids] at hsplit
      rw [flatten_range2] at hsplit
      rw [show idxPops o 0 n = idxPops o 0 (n - 0) by rw [Nat.sub_zero],
        idxPops_split3 o (A := claimGroup) (B := claimGroup * (b - 1)) (C := r)
          (by simp only [claimGroup, claimBig] at hn' ⊢; rw [ha0] at hn'; omega)] at hsplit
      obtain ⟨hp0, hp12⟩ := List.append_inj hsplit (by rw [List.length_map, w1, length_idxPops])
      obtain ⟨hp1, hp2⟩ := List.append_inj hp12 (by rw [hloop.1, length_idxPops])
      obtain ⟨h1a, h1k⟩ := hloop.2 (by rw [hp1, Nat.zero_add])
      have hfi : lastIdx n = claimGroup * 0 + r := by
        unfold lastIdx
        rw [ite_eq_right (show ¬(bigsOf n = 0 ∧ groupsOf n = 0) from fun h => hb0 h.2), Nat.mul_zero, Nat.zero_add]
      obtain ⟨hka, hkk⟩ := htl 0 k2 _ _ (by norm_num) (by simp; omega) hfi hn2
        (by rw [← copy2 hes z0 z1, ← copy2 hes z0' z1', hret]) hv2
        (by rw [hp2]; exact idxPops_congr o (by rw [ha0]; simp only [claimGroup, claimBig]; omega) rfl)
      refine ⟨?_, fun H hH => ?_⟩
      · rw [hacc anSel1 f1 hsel, si1, Tree.accsKids, Tree.accsKids, Tree.accsKids, h1a, hka]
        simp only [realize, ldAddr, hrec1, List.append_nil, ha0, Nat.zero_add, hb0, ↓reduceIte]
        rw [recAccs_eq (by omega)]
        simp
      · have hH' : ∀ i, 1 ≤ i → i ≤ b → H (recTok c0 i) = clSt cells (claimGroup * i) := fun i h1 h2 => by
          have e : clCnt a i = claimGroup * i := by
            simp only [clCnt, ha0]
            split_ifs with h
            · omega
            · simp
          rw [hH i h1 (by omega), e]
        obtain ⟨d1, hd1⟩ := h1k H hH'
        obtain ⟨d2, hd2⟩ := hkk H fun hpos => by rw [hH _ hpos le_rfl]
        refine ⟨.node sp [] [d1, d2], fun ins outs => hnode anSel1 H _ ins outs f1 cp1 hsel
          (fun x p off hx => ?_) ?_⟩
        · rw [tl1, List.mem_singleton, Prod.mk.injEq] at hx
          obtain ⟨rfl, rfl, rfl⟩ := hx
          rw [hrec1, hH' 1 le_rfl (by omega), Nat.mul_one]
          simp only [hsp, hC0, ↓reduceIte]
          have hlt : (grpSpec (fn% «child_claim_list_any»)).nb - 1 < (grpSpec (fn% «child_claim_list_any»)).nb := by
            omega
          have h : (grpSpec (fn% «child_claim_list_any»)).spOf σ zeroState
              ((grpSpec (fn% «child_claim_list_any»)).outTok
              ((grpSpec (fn% «child_claim_list_any»)).nb - 1)) = _ := (hgS.2.2 _ hlt gmo).2
          rw [gto, show (grpSpec (fn% «child_claim_list_any»)).nb - 1 + 1 = (grpSpec (fn% «child_claim_list_any»)).nb by
            omega] at h
          rw [h]
          exact hfirst anSel1 _ claimGroup hes rfl gnb gml gld (by simp only [claimGroup, claimBig] at hn' ⊢; omega)
            hp0
        · simp only [anyCalls, ← ha, ← hb', ha0, ↓reduceIte, hb0, Tree.KSpecKids]
          exact ⟨fun _ => hd1 _ _, fun _ => hd2 _ _, trivial⟩
  · have hC0 : σ anC ≠ 0 := fun h => ha0 (hC.mp h)
    have hsel : (if σ anC = 0 then (if σ anC2 = 0 then anSel0 else anSel1) else anSel2) = anSel2 := by
      simp [hC0]
    rw [ite_eq_right hC0] at hes
    obtain ⟨hq1, hq2⟩ := h1 ha0
    simp only [anyCalls, ← ha, ← hb', ha0, ↓reduceIte, anyLast] at hk
    obtain ⟨k1, k2, k3, rfl⟩ : ∃ k1 k2 k3, ks = [k1, k2, k3] := by
      have := B1.kidsValid_length hk
      simp only [List.length_cons, List.length_nil] at this
      match ks, this with
      | [k1, k2, k3], _ => exact ⟨k1, k2, k3, rfl⟩
    obtain ⟨hn1, hv1, hn2, hv2, hn3, hv3, -⟩ := hk
    simp only [ite_true, List.map_cons, List.map_nil] at hv3
    have ha' : a < 2 ^ 23 := by simp only [ha, bigsOf]; omega
    -- the big frames after the first
    have hT1 : ∀ i < a, clSt cells (0 + claimBig * (i + 1)) = absorbChunks
        (loopSpec (fn% «child_claim_list_any_loop1»)).nb (clSt cells (0 + claimBig * i))
          (cellsBytes (cellsOf cells (0 + claimBig * i) claimBig)) :=
      any_frames_step hlen (.inr rfl) (dvd_zero _) l1nb (by simp only [claimBig, claimGroup] at hn' ⊢; omega)
    have hloop1 : (k1.pops coreProgram rdm).length = claimBig * (a - 1) ∧
        (k1.pops coreProgram rdm = idxPops o claimBig (claimBig * (a - 1)) →
          k1.accs coreProgram tk = recRun c0 1 (a - 1) ∧ ∀ H : K → KeccakState,
            (∀ i, 1 ≤ i → i ≤ a → H (recTok c0 i) = clSt cells (claimBig * i)) →
            ∃ d, ∀ ins outs, k1.KSpec coreProgram tk H d ins outs) := by
      by_cases ha1 : a = 1
      · simp only [ha1, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte] at hv1
        obtain ⟨⟨g, σk, rfl⟩, -⟩ := hv1
        refine ⟨by rw [Tree.pops, ha1]; rfl, fun _ => ⟨by rw [accs_phantom, ha1]; rfl,
          fun _ _ => ⟨KDec.none, fun _ _ => by rw [Tree.KSpec]; trivial⟩⟩⟩
      · simp only [ha1, ne_eq, not_false_eq_true, decide_true, ↓reduceIte, List.map_cons, List.map_nil] at hv1
        rw [hq1, hb, hσc, pe, pr, ← pow_one gen] at hv1
        have := anyLoop_own any_find1 any_not_free.2.2.1 any_loop1_ok
          hK.2.2.2.2.1 (M := a) (by omega) hmem (I0 := 0) (by simp only [claimBig, claimGroup] at hn' ⊢; omega)
          (T := fun i => clSt cells (0 + claimBig * i)) hT1 (a - 2) 1 k1 (by omega) hn1 hv1
        rw [show a - 2 + 1 = a - 1 by omega, show 0 + claimBig * 1 = claimBig by ring] at this
        refine ⟨this.1, fun hp1 => ?_⟩
        obtain ⟨h1a, h1k⟩ := this.2 hp1
        refine ⟨by rw [h1a, loopAccs_eq, show a - 2 + 1 = a - 1 by omega], fun H hH => h1k H fun i h1 h2 => ?_⟩
        rw [hH i h1 h2, Nat.zero_add]
    -- the groups after the big frames
    have hT2 : ∀ i < b, clSt cells (claimBig * a + claimGroup * (i + 1)) =
        absorbChunks (loopSpec (fn% «child_claim_list_any_loop2»)).nb (clSt cells (claimBig * a + claimGroup * i))
          (cellsBytes (cellsOf cells (claimBig * a + claimGroup * i) claimGroup)) :=
      any_frames_step hlen (.inl rfl) (by simp only [claimBig, claimGroup]; omega) l2nb
        (by simp only [claimBig, claimGroup] at hn' ⊢; omega)
    have hloop2 : (k2.pops coreProgram rdm).length = claimGroup * b ∧
        (k2.pops coreProgram rdm = idxPops o (claimBig * a) (claimGroup * b) →
          k2.accs coreProgram tk = recRun c0 a b ∧ ∀ H : K → KeccakState,
            (∀ i, i ≤ b → H (recTok c0 (a + i)) = clSt cells (claimBig * a + claimGroup * i)) →
            ∃ d, ∀ ins outs, k2.KSpec coreProgram tk H d ins outs) := by
      by_cases hb0 : b = 0
      · simp only [hb0, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte] at hv2
        obtain ⟨⟨g, σk, rfl⟩, -⟩ := hv2
        refine ⟨by rw [Tree.pops, hb0]; rfl, fun _ => ⟨by rw [accs_phantom, hb0]; rfl,
          fun _ _ => ⟨KDec.none, fun _ _ => by rw [Tree.KSpec]; trivial⟩⟩⟩
      · simp only [hb0, ne_eq, not_false_eq_true, decide_true, ↓reduceIte, List.map_cons, List.map_nil] at hv2
        rw [hq2, hg, vmid, pe, pr, ← pow_zero gen] at hv2
        have := anyLoop_own any_find2 any_not_free.2.2.2 any_loop2_ok
          hK.2.2.2.2.2.1 (M := b) (by omega) hmem (I0 := claimBig * a)
          (by simp only [claimBig, claimGroup] at hn' ⊢; omega)
          (T := fun i => clSt cells (claimBig * a + claimGroup * i)) hT2 (b - 1) 0 k2 (by omega) hn2 hv2
        rw [show b - 1 + 1 = b by omega, show claimBig * a + claimGroup * 0 = claimBig * a by ring] at this
        refine ⟨this.1, fun hp2 => ?_⟩
        obtain ⟨h2a, h2k⟩ := this.2 hp2
        refine ⟨by rw [h2a, loopAccs_eq, show b - 1 + 1 = b by omega, recRun_shift, Nat.add_zero],
          fun H hH => h2k H fun i _ h2 => ?_⟩
        rw [recTok_shift]; exact hH i h2
    -- the pops
    have hsplit := hpops anSel2 fl2 hsel
    rw [sk2, show ([none, none, none] : List (Option (String × Dest))) = List.replicate 3 none from rfl,
      spliceS_wits] at hsplit
    simp only [Tree.popsKids] at hsplit
    rw [flatten_range3] at hsplit
    rw [show idxPops o 0 n = idxPops o 0 claimBig ++ idxPops o (0 + claimBig) (n - claimBig) by
      rw [idxPops_append]; exact idxPops_congr o rfl (by simp only [claimBig, claimGroup] at hn' ⊢; omega)] at hsplit
    rw [show 0 + claimBig = claimBig by ring,
      show n - claimBig = (claimBig * a + claimGroup * b + r) - claimBig by omega,
      idxPops_split3 o (s := claimBig) (A := claimBig * (a - 1)) (B := claimGroup * b) (C := r)
        (by simp only [claimGroup, claimBig] at hn' ⊢; omega)] at hsplit
    obtain ⟨hp0, hp123⟩ := List.append_inj hsplit (by rw [List.length_map, w2, length_idxPops])
    obtain ⟨hp1, hp23⟩ := List.append_inj hp123 (by rw [hloop1.1, length_idxPops])
    obtain ⟨hp2, hp3⟩ := List.append_inj hp23 (by rw [hloop2.1, length_idxPops])
    obtain ⟨h1a, h1k⟩ := hloop1.2 hp1
    obtain ⟨h2a, h2k⟩ := hloop2.2 (by
      rw [hp2]; exact idxPops_congr o (by simp only [claimBig] at ha0 ⊢; rw [Nat.mul_sub, Nat.mul_one]; omega) rfl)
    have hfi : lastIdx n = claimGroup * 0 + r := by
      unfold lastIdx
      rw [ite_eq_right (show ¬(bigsOf n = 0 ∧ groupsOf n = 0) from fun h => ha0 h.1), Nat.mul_zero, Nat.zero_add]
    obtain ⟨hka, hkk⟩ := htl 0 k3 _ _ (by norm_num) (by simp; omega) hfi hn3
      (by rw [← copy2 hes x0 x1, ← copy2 hes x0' x1', hret]) hv3
      (by rw [hp3]; exact idxPops_congr o (by simp only [claimBig] at ha0 ⊢; rw [Nat.mul_sub, Nat.mul_one]; omega) rfl)
    refine ⟨?_, fun H hH => ?_⟩
    · rw [hacc anSel2 f2 hsel, si2, Tree.accsKids, Tree.accsKids, Tree.accsKids, Tree.accsKids, h1a, h2a, hka]
      simp only [realize, ldAddr, hrec1, List.append_nil, show a + b ≠ 0 by omega, ↓reduceIte]
      rw [recAccs_eq (by omega), show recRun c0 a b = recRun c0 (1 + (a - 1)) b by rw [show 1 + (a - 1) = a by omega],
        ← List.append_assoc, recRun_append, show a - 1 + b = a + b - 1 by omega, List.cons_append]
    · have hH1 : ∀ i, 1 ≤ i → i ≤ a → H (recTok c0 i) = clSt cells (claimBig * i) := fun i h1 h2 => by
        have e : clCnt a i = claimBig * i := by simp only [clCnt, h2, ↓reduceIte]
        rw [hH i h1 (by omega), e]
      have hH2 : ∀ i, i ≤ b → H (recTok c0 (a + i)) = clSt cells (claimBig * a + claimGroup * i) := fun i h2 => by
        have e : clCnt a (a + i) = claimBig * a + claimGroup * i := by
          simp only [clCnt]
          split_ifs with h
          · have : i = 0 := by omega
            subst this; simp
          · rw [show a + i - a = i by omega]
        rw [hH (a + i) (by omega) (by omega), e]
      obtain ⟨d1, hd1⟩ := h1k H hH1
      obtain ⟨d2, hd2⟩ := h2k H hH2
      obtain ⟨d3, hd3⟩ := hkk H fun hpos => by rw [hH _ hpos le_rfl]
      refine ⟨.node sp [] [d1, d2, d3], fun ins outs => hnode anSel2 H _ ins outs f2 cp2 hsel
        (fun x p off hx => ?_) ?_⟩
      · rw [tl2, List.mem_singleton, Prod.mk.injEq] at hx
        obtain ⟨rfl, rfl, rfl⟩ := hx
        rw [hrec1, hH1 1 le_rfl (by omega), Nat.mul_one]
        simp only [hsp, hC0, ↓reduceIte]
        have hlt : (bigSpec (fn% «child_claim_list_any»)).nb - 1 < (bigSpec (fn% «child_claim_list_any»)).nb := by
          omega
        have h : (bigSpec (fn% «child_claim_list_any»)).spOf σ zeroState ((bigSpec (fn% «child_claim_list_any»)).outTok
            ((bigSpec (fn% «child_claim_list_any»)).nb - 1)) = _ := (hbS.2.2 _ hlt bmo).2
        rw [bto, show (bigSpec (fn% «child_claim_list_any»)).nb - 1 + 1 = (bigSpec (fn% «child_claim_list_any»)).nb by
          omega] at h
        rw [h]
        exact hfirst anSel2 _ claimBig hes rfl bnb bml bld (by simp only [claimGroup, claimBig] at hn' ⊢; omega) hp0
      · simp only [anyCalls, ← ha, ← hb', ha0, ↓reduceIte, Tree.KSpecKids]
        exact ⟨fun _ => hd1 _ _, fun _ => hd2 _ _, fun _ => hd3 _ _, trivial⟩

end

end LeanVM.Guest.B1.Digest
