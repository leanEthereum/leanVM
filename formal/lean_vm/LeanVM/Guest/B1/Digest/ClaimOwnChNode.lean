/-
  LeanVM.Guest.B1.Digest.ClaimOwnChNode

  `claim_list_chain`'s tree: its token accesses are its records' and every heap giving each record its sponge state
  decorates it.
-/

module

public import LeanVM.Guest.B1.Digest.ClaimOwnCh
import LeanVM.Guest.ValRef
import LeanVM.Guest.Value.Bits
import LeanVM.Guest.Data.ValNames.claim_list_chain
import LeanVM.Guest.B1.Da.AtBase
import Mathlib.Tactic.Ring

/-!
# The chain's tree

`chain_own`: a valid `claim_list_chain` tree of honest shape on `n` claims `cells` from `g^eP`, returning their
digest, its chain buffer at `g^c0`: its accesses are `recAccs c0 (a + b)` (`a` big frames, `b` groups), and every
heap giving record `r` the sponge after its frames' claims, `clSt cells (clCnt a r)`, decorates it.
-/

namespace LeanVM.Guest.B1.Digest

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.EndExec
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Guest.Value LeanVM.Guest.Value.Keccak
open LeanVM.Protocol.Verifier (gen)
open LeanVM.Guest.Budget (NodeHonest)

@[expose] public section

theorem clSt_zero (cells : List E) : clSt cells 0 = zeroState := by
  simp [clSt, cellsBytes, absorbChunks]

/-- A first frame's sponge: its chain's state after its blocks from zero, its message the first `G` claims. -/
theorem first_frame {s : ChainSpec} {G : ℕ} (hfin : s.final = false) (hnb : 16 * (claimCells * G) = rate * s.nb)
    {cells : List E} {σ : Val} (hvals : s.vals σ = cells.take (claimCells * G)) (hl : claimCells * G ≤ cells.length) :
    s.state σ zeroState s.nb = clSt cells G := by
  have h := clSt_step (cells := cells) (m := 0) (G := G) (by simp) hnb (by simpa using hl)
  rw [Nat.zero_add] at h
  rw [h, clSt_zero, ChainSpec.state, ChainSpec.words, hfin, hvals]
  simp

theorem recTok_of (c0 r : ℕ) : (gen ^ (c0 + keccakState * r) : E).limb 0 * addressOfIndex fsToken = recTok c0 r := by
  rw [Da.limb0_gen_pow_mul]; rfl

theorem ch_not_free : fn_idx% «claim_list_chain» ∉ freeFns ∧ fn_idx% «claim_list_chain_loop0» ∉ freeFns ∧
    fn_idx% «claim_list_chain_loop1» ∉ freeFns ∧ fn_idx% «claim_list_chain_loop2» ∉ freeFns := by
  decide +kernel

theorem clCnt_last (a b : ℕ) : clCnt a (a + b) = claimBig * a + claimGroup * b := by
  unfold clCnt; split_ifs with h
  · have : b = 0 := by omega
    subst this; simp
  · congr 2; omega

/-- **Frames from claim `base` step the sponge**: frame `i` of `G` claims after the first `base` claims. -/
theorem frames_step {cells : List E} {n : ℕ} (hl : cells.length = claimCells * n) {base G nb M : ℕ}
    (hG : G = claimGroup ∨ G = claimBig) (hbase : claimGroup ∣ base) (hnb : 16 * (claimCells * G) = rate * nb)
    (hM : base + G * M ≤ n) {xs : List E} (hxs : xs = cells.drop (claimCells * base)) :
    ∀ i < M, clSt cells (base + G * (i + 1)) = absorbChunks nb (clSt cells (base + G * i))
      (cellsBytes ((xs.drop (claimCells * G * i)).take (claimCells * G))) := by
  intro i hi
  have hle : G * (i + 1) ≤ G * M := Nat.mul_le_mul_left _ hi
  rw [show base + G * (i + 1) = (base + G * i) + G by ring]
  rw [clSt_step (m := base + G * i) (G := G) ?_ hnb ?_, hxs, List.drop_drop]
  · congr 4; ring
  · obtain ⟨k, rfl⟩ := hbase
    rcases hG with rfl | rfl <;> simp only [claimCells, claimGroup, claimBig, rate] <;> omega
  · rw [hl]; apply Nat.mul_le_mul_left; rw [Nat.mul_add, Nat.mul_one] at hle; omega

/-- **`claim_list_chain`'s tree owns its records.** -/
theorem chain_own {tk : FnId → V → Bool} (hK : ClKinds tk) {n eP c0 : ℕ} (hn0 : 0 < n) (hn : n < 2 ^ 23)
    {rdm : Reader} {t : Tree} {as cells : List E} (hl : cells.length = claimCells * n)
    (hrd : ReadsAt rdm (gen ^ eP) cells)
    (hv : t.Valid coreProgram rdm (gen ^ eP :: as) (digestCells (keccak256 (cellsBytes cells))))
    (hH : chHonest n t)
    (hc0 : ∀ σ bufs ks, t = .node fn_idx% «claim_list_chain» σ bufs ks → σ chChain = gen ^ c0) :
    t.accs coreProgram tk = recAccs c0 (bigsOf n + groupsOf n) ∧
      ∀ H : K → KeccakState, (∀ r, 1 ≤ r → r ≤ bigsOf n + groupsOf n →
        H (recTok c0 r) = clSt cells (clCnt (bigsOf n) r)) →
        ∃ d, ∀ ins outs, t.KSpec coreProgram tk H d ins outs := by
  obtain ⟨σ, ks, rfl, hQ, hcs, -, -⟩ := hH
  have hσc := hc0 σ _ ks rfl
  have hv0 := hv
  obtain ⟨hb, hg, hr, -, h1, h0⟩ := hQ
  obtain ⟨fn', hf', hp, es, vs, hw, hret, hes, hk⟩ := hv
  rw [ch_find] at hf'
  obtain rfl := Option.some.inj hf'
  have hw' := hw
  rw [ch_walk] at hw'
  obtain ⟨rfl, rfl⟩ := Out.ret.inj hw'
  rw [hcs _ _ _ ch_find hw] at hk
  simp only [List.map_cons, List.map_nil] at hret
  have h0e : σ (.n (val% «claim_list_chain» "entries_ptr")) = gen ^ eP := by
    rw [ch_params] at hp
    exact (List.cons.inj hp).1
  obtain ⟨c0', c1', c2', c3', m0, m1⟩ := chPre_atoms
  obtain ⟨y0, y0', y1, y1', z0, z0', z1, z1', w0, w0', w1, w1'⟩ := ch_copies
  obtain ⟨t0p, t0b, t1p, t1b⟩ := tail_shape
  obtain ⟨olast, omid, f0, f1, f2, si0, si1, si2, tl0, tl1, tl2, cp0, cp1, cp2, hpa, hvs, gsp, bsp, gto, gmo, bto, bmo,
    gml, gld, gnb, gnb0, bml, bld, bnb, bnb0, hkp, htks, hgd⟩ := ch_ownOk
  obtain ⟨⟨⟨⟨⟨hfret, hfpaths⟩, -⟩, -⟩, -⟩, -⟩ : _ := by
    have := clc_framesOk
    simp only [framesOk, Bool.and_eq_true] at this
    exact this
  have htk : ∀ v, tk fn_idx% «claim_list_chain» v = tb clChainBits v := hK.2.2.2.2.1
  set a := bigsOf n with ha
  set b := groupsOf n with hb'
  set r := n % claimGroup with hr'
  have hn' : n = claimBig * a + claimGroup * b + r := by
    simp only [ha, hb', hr', bigsOf, groupsOf, claimBig, claimGroup]; omega
  have hr17 : r < claimGroup := Nat.mod_lt _ (by norm_num)
  have hb8 : b < 8 := by simp only [hb', groupsOf]; omega
  have hpre : ∀ a' ∈ atomsIn chPre, a'.Holds rdm σ := by
    have hsub : ∀ l : List Stmt, (∀ e ∈ l.flatMap (flEvs σ), e.Holds rdm σ) → ∀ l', l = chPre ++ l' →
        ∀ a' ∈ atomsIn chPre, a'.Holds rdm σ := fun l h l' e a' ha' => by
      subst e
      exact atoms_hold_of (l := chPre ++ l') h a' (by rw [atomsIn_append]; exact List.mem_append_left _ ha')
    split_ifs at hes
    · exact hsub _ hes _ rfl
    · exact hsub _ hes _ rfl
    · exact hsub _ hes _ rfl
  have hC : σ chC = 0 ↔ a = 0 := by
    rw [add_sound c1' hpre, const_sound c0' hpre]
    exact one_add_ne hb (by simp only [ha, bigsOf]; omega)
  have vtail : σ (.n (val% «claim_list_chain» "tail")) =
      gen ^ (eP + claimCells * (claimBig * a + claimGroup * b)) := by
    rw [mono_sound hpre 40, (List.isPerm_iff.mp m1).map σ |>.prod_eq]
    simp only [List.map_cons, List.map_append, List.map_replicate, List.prod_cons, List.prod_append,
      List.prod_replicate, h0e, hb, hg, ← pow_mul, ← pow_add]
    exact congrArg (HPow.hPow gen) (by ring)
  have vlast : σ (.n (val% «claim_list_chain» "last")) = gen ^ (c0 + keccakState * (a + b)) := by
    rw [mono_sound hpre 40, (List.isPerm_iff.mp olast).map σ |>.prod_eq]
    simp only [List.map_cons, List.map_append, List.map_replicate, List.prod_cons, List.prod_append,
      List.prod_replicate, hσc, hb, hg, ← pow_mul, ← pow_add]
    exact congrArg (HPow.hPow gen) (by ring)
  have vmid : σ (.n (val% «claim_list_chain» "mid")) = gen ^ (c0 + keccakState * a) := by
    rw [monoIs_sound omid hpre, hσc, hb, ← pow_mul, ← pow_add, Nat.mul_comm a]
  have vme : σ (.n (val% «claim_list_chain» "mid_entries")) = gen ^ (eP + claimCells * claimBig * a) := by
    rw [monoIs_sound m0 hpre, h0e, hb, ← pow_mul, ← pow_add, Nat.mul_comm a]
  have hstF : (gen ^ (c0 + keccakState * (a + b)) : E).limb 0 * addressOfIndex fsToken = recTok c0 (a + b) :=
    recTok_of c0 (a + b)
  have hpreF : (clPre n cells).length % rate = 0 := clPre_rate n hl
  have hpreS : absorbChunks ((clPre n cells).length / rate) zeroState (clPre n cells) = clSt cells (clCnt a (a + b)) := by
    rw [clCnt_last]; rfl
  -- the tail, on the list's last claims
  have htl : ∀ (f : ℕ) (k : Tree) (tf : FnId) (fn : Fn) (d0 d1 : V), f < 2 → coreProgram.find? tf = some fn →
      fn.params = tlPar → fn.body = tlBody f → (∀ v, tk tf v = false) → tf ∉ keccakFns → (f = 1 ↔ a + b = 0) →
      k.name = tf → [σ d0, σ d1] = digestCells (keccak256 (cellsBytes cells)) →
      k.Valid coreProgram rdm [σ (.n (val% «claim_list_chain» "last")), σ (.n (val% «claim_list_chain» "tail")),
        σ (.n (val% «claim_list_chain» "rest"))] [σ d0, σ d1] →
      k.accs coreProgram tk = (if a + b = 0 then [] else [(false, recTok c0 (a + b))]) ∧
        ∀ H : K → KeccakState, (0 < a + b → H (recTok c0 (a + b)) = clSt cells (clCnt a (a + b))) →
          ∃ d, ∀ ins outs, k.KSpec coreProgram tk H d ins outs := by
    intro f k tf fn d0 d1 hf hfd hpar hbody htf hkf hfe hkn hd hkv
    rw [vtail, hr, hd, ← clPre_append n cells, vlast] at hkv
    obtain ⟨hka, hkk⟩ := tail_own hK hf hr17 hfd hpar hbody htf hkf hpreF (fun h1 => by
        have h0 : a + b = 0 := hfe.mp h1
        rw [clPre, show bigsOf n = 0 by omega, show groupsOf n = 0 by omega]
        simp [cellsBytes])
      hkn hkv (readsAt_dropG hrd _) (by
        rw [List.length_drop, hl]; simp only [claimCells, claimBig, claimGroup] at hn' ⊢; omega)
    refine ⟨?_, fun H hH => hkk H fun hf0 => ?_⟩
    · rw [hka, hstF]
      by_cases h : a + b = 0
      · simp [hfe.mpr h, h]
      · have : f ≠ 1 := fun h' => h (hfe.mp h')
        simp only [this, h, ↓reduceIte]
    · have hpos : 0 < a + b := Nat.pos_of_ne_zero fun h => (show f ≠ 1 by omega) (hfe.mpr h)
      rw [hstF, hH hpos, hpreS]
  -- the node's decoration
  set sp : V → KeccakState := if σ chC = 0 then (grpSpec (fn% «claim_list_chain»)).spOf σ zeroState
    else (bigSpec (fn% «claim_list_chain»)).spOf σ zeroState with hsp
  have hgS : (grpSpec (fn% «claim_list_chain»)).Sp ((grpSpec (fn% «claim_list_chain»)).spOf σ zeroState) σ zeroState :=
    ChainSpec.sp_spOf gsp σ fun _ => rfl
  have hbS : (bigSpec (fn% «claim_list_chain»)).Sp ((bigSpec (fn% «claim_list_chain»)).spOf σ zeroState) σ zeroState :=
    ChainSpec.sp_spOf bsp σ fun _ => rfl
  have hknode : KNode coreProgram tk fn_idx% «claim_list_chain» σ sp [] := by
    refine KNode.of_paths ch_find ch_not_free.1 hfret hfpaths (fun v hv => ?_) (fun p hp c hc => ?_)
      (fun v hv => by rw [htk]; exact List.all_eq_true.mp htks v hv) (ch_walk σ) fun gs hgs p hp hg hsub _ => ?_
    · have := List.all_eq_true.mp hkp v hv
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at this
      refine ⟨by rw [htk]; exact this.1, ?_⟩
      simp only [Program.temps, ch_find]; exact this.2
    · rw [← pathsK_eq] at hp
      have := List.all_eq_true.mp (List.all_eq_true.mp hgd p hp) c hc
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at this
      refine ⟨by rw [htk]; exact this.1, ?_⟩
      simp only [Program.temps, ch_find]; exact this.2
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hgs
      rcases hgs with rfl | rfl
      · have hcb : σ chC ≠ 0 := fun h => absurd ((hg _ (of_decide_eq_true (List.all_eq_true.mp hsub _
          List.mem_cons_self))).1 h) (by simp)
        refine ⟨zeroState, ?_, fun h => absurd h (by simp [bigSpec, frameSpec])⟩
        simp only [hsp, hcb, ↓reduceIte]; exact hbS
      · have hcb : σ chC = 0 := (hg _ (of_decide_eq_true (List.all_eq_true.mp hsub _ List.mem_cons_self))).2 rfl
        refine ⟨zeroState, ?_, fun h => absurd h (by simp [grpSpec, frameSpec])⟩
        simp only [hsp, hcb, ↓reduceIte]; exact hgS
  have hnil : (fn% «claim_list_chain»).params.filter (tk fn_idx% «claim_list_chain») = [] := by
    rw [List.filter_eq_nil_iff]
    intro v hv
    have := List.all_eq_true.mp hpa v hv
    simp only [Bool.not_eq_true'] at this
    simp [htk, this]
  -- the node's clauses, from its run
  have hnode : ∀ (sel : List Stmt) (H : K → KeccakState) (ds : List KDec) ins outs, sel.all sFlat = true →
      noTokCopy (tb clChainBits) sel = true →
      (if σ chC = 0 then (if σ chC2 = 0 then chSel0 else chSel1) else chSel2) = sel →
      (∀ x p off, (x, p, off) ∈ tokLoads (tb clChainBits) sel → sp x = H ((σ p).limb 0 * addressOfIndex off)) →
      Tree.KSpecKids coreProgram tk H sp (chCalls n σ) ks ds →
      (Memory.Tree.node fn_idx% «claim_list_chain» σ (chBufs n σ) ks).KSpec coreProgram tk H (.node sp [] ds) ins outs := by
    intro sel H ds ins outs hfl hcp hsel hld hks
    rw [Tree.KSpec]
    refine ⟨hknode, fn% «claim_list_chain», _, _, ch_find, ch_walk σ, fun i p hp' ht => ?_, fun i p hp' ht => ?_,
      fun x y hx ht => ?_, fun x p off hx ht => ?_, ?_⟩
    · rw [htk, (by simpa using List.all_eq_true.mp hpa p (List.mem_of_getElem? hp') : tb clChainBits p = false)] at ht
      cases ht
    · rw [htk, (by simpa using List.all_eq_true.mp hvs p (List.mem_of_getElem? hp') : tb clChainBits p = false)] at ht
      cases ht
    · rw [hsel] at hx
      have := List.all_eq_true.mp hcp _ (atom_mem_flat hfl hx)
      rw [htk] at ht
      revert this; simp [ht]
    · rw [hsel] at hx
      rw [htk] at ht
      exact hld x p off (mem_tokLoads (atom_mem_flat hfl hx) ht)
    · rw [hcs _ _ _ ch_find (by rw [ch_walk σ])]; exact hks
  -- the node's accesses
  have hacc : ∀ sel : List Stmt, sel.all sFlat = true →
      (if σ chC = 0 then (if σ chC2 = 0 then chSel0 else chSel1) else chSel2) = sel →
      (Memory.Tree.node fn_idx% «claim_list_chain» σ (chBufs n σ) ks).accs coreProgram tk =
        realize σ (sItems (tb clChainBits) [] sel) (Tree.accsKids coreProgram tk ks) := by
    intro sel hfl hsel
    rw [accs_node ch_find (ch_walk σ), hnil, hsel, evAccs_flat _ _ _ hfl, funext htk]
  have hrec1 : (σ chChain).limb 0 * addressOfIndex (keccakState + fsToken) = recTok c0 1 := by
    rw [hσc, Da.limb0_gen_pow_mul]; rfl
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, l0nb, -⟩ := LoopOk.parts cl_loop0_ok
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, l1nb, -⟩ := LoopOk.parts cl_loop1_ok
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, l2nb, -⟩ := LoopOk.parts cl_loop2_ok
  have hlen : cells.length = claimCells * n := hl
  by_cases ha0 : a = 0
  · have hC0 : σ chC = 0 := hC.mpr ha0
    rw [ite_eq_left hC0] at hes
    have hz : ∀ a' ∈ atomsIn chZpre, a'.Holds rdm σ := by
      have hsub : ∀ z : List Stmt, (∀ e ∈ (chPre ++ .ite chC [] [] :: (chZpre ++ z)).flatMap (flEvs σ),
          e.Holds rdm σ) → ∀ a' ∈ atomsIn chZpre, a'.Holds rdm σ := fun z h a' ha' =>
        atoms_hold_of h a' (by
          rw [atomsIn_append, show atomsIn (Stmt.ite chC [] [] :: (chZpre ++ z)) = atomsIn chZpre ++ atomsIn z by
            rw [← atomsIn_append]; rfl]
          exact List.mem_append_right _ (List.mem_append_left _ ha'))
      split_ifs at hes
      · exact hsub (.ite chC2 [] [] :: (chZ1 ++ chPost)) hes
      · exact hsub (.ite chC2 [] [] :: (chZ2 ++ chPost)) hes
    have hC2 : σ chC2 = 0 ↔ b = 0 := by
      rw [add_sound c3' hz, const_sound c2' hz]
      exact one_add_ne hg (by simp only [hb', groupsOf]; omega)
    by_cases hb0 : b = 0
    · have hC2' : σ chC2 = 0 := hC2.mpr hb0
      have hsel : (if σ chC = 0 then (if σ chC2 = 0 then chSel0 else chSel1) else chSel2) = chSel0 := by
        simp [hC0, hC2']
      rw [ite_eq_left hC2'] at hes
      simp only [chCalls, ← ha, ← hb', ha0, hb0, ↓reduceIte] at hk
      obtain ⟨k, rfl⟩ : ∃ k, ks = [k] := by
        have := B1.kidsValid_length hk
        simp only [List.length_cons, List.length_nil] at this
        match ks, this with
        | [k], _ => exact ⟨k, rfl⟩
      obtain ⟨hkn, hkv, -⟩ := hk
      simp only [ite_true] at hkv
      obtain ⟨hka, hkk⟩ := htl 1 k _ _ _ _ (by norm_num) tail_find1 t1p t1b hK.2.2.2.1 tails_not_keccak.2.1
        (by simp [ha0, hb0]) hkn (by rw [← copy2 hes y0 y1, ← copy2 hes y0' y1', hret]) hkv
      refine ⟨?_, fun H hH => ?_⟩
      · rw [hacc chSel0 f0 hsel, si0, Tree.accsKids, Tree.accsKids, hka]
        simp [realize, recAccs, ha0, hb0]
      · obtain ⟨dk, hdk⟩ := hkk H (fun h => absurd h (by omega))
        refine ⟨.node sp [] [dk], fun ins outs => hnode chSel0 H _ ins outs f0 cp0 hsel
          (fun x p off hx => by rw [tl0] at hx; simp at hx) ?_⟩
        simp only [chCalls, ← ha, ← hb', ha0, hb0, ↓reduceIte, Tree.KSpecKids]
        exact ⟨fun _ => hdk _ _, trivial⟩
    · have hC2' : σ chC2 ≠ 0 := fun h => hb0 (hC2.mp h)
      have hsel : (if σ chC = 0 then (if σ chC2 = 0 then chSel0 else chSel1) else chSel2) = chSel1 := by
        simp [hC0, hC2']
      rw [ite_eq_right hC2'] at hes
      have hat1 := atoms_hold_of hes
      simp only [chCalls, ← ha, ← hb', ha0, hb0, ↓reduceIte] at hk
      obtain ⟨k1, k2, rfl⟩ : ∃ k1 k2, ks = [k1, k2] := by
        have := B1.kidsValid_length hk
        simp only [List.length_cons, List.length_nil] at this
        match ks, this with
        | [k1, k2], _ => exact ⟨k1, k2, rfl⟩
      obtain ⟨hn1, hv1, hn2, hv2, -⟩ := hk
      simp only [ite_true] at hv2
      obtain ⟨hka, hkk⟩ := htl 0 k2 _ _ _ _ (by norm_num) tail_find0 t0p t0b hK.2.2.1 tails_not_keccak.1
        (by simp; omega) hn2 (by rw [← copy2 hes z0 z1, ← copy2 hes z0' z1', hret]) hv2
      -- the loop over the groups after the first
      have hT : ∀ i < b, clSt cells (0 + claimGroup * (i + 1)) = absorbChunks (loopSpec (fn% «claim_list_chain_loop0»)).nb
          (clSt cells (0 + claimGroup * i)) (cellsBytes ((cells.drop (claimCells * claimGroup * i)).take
            (claimCells * claimGroup))) :=
        frames_step hlen (.inl rfl) (dvd_zero _) l0nb (by simp only [claimBig, claimGroup] at hn' ⊢; omega)
          (by simp)
      have hloop : k1.accs coreProgram tk = recRun c0 1 (b - 1) ∧ ∀ H : K → KeccakState,
          (∀ i, 1 ≤ i → i ≤ b → H (recTok c0 i) = clSt cells (claimGroup * i)) →
          ∃ d, ∀ ins outs, k1.KSpec coreProgram tk H d ins outs := by
        by_cases hb1 : b = 1
        · simp only [hb1, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte] at hv1
          obtain ⟨⟨g, σk, rfl⟩, -⟩ := hv1
          exact ⟨by rw [accs_phantom, hb1]; rfl, fun _ _ => ⟨KDec.none, fun _ _ => by rw [Tree.KSpec]; trivial⟩⟩
        · simp only [hb1, ne_eq, not_false_eq_true, decide_true, ↓reduceIte, List.map_cons, List.map_nil] at hv1
          rw [(h0 ha0), hg, hσc, h0e, ← pow_one gen] at hv1
          have := loop_own lp_find0 ch_not_free.2.1 cl_loop0_ok hK.2.2.2.2.2.1 (M := b) (by omega) hrd
            (by simp only [claimCells, claimBig, claimGroup] at hn' hlen ⊢; omega)
            (T := fun i => clSt cells (0 + claimGroup * i)) hT (b - 2) 1 k1 (by omega) hn1 hv1
          refine ⟨by rw [this.1, loopAccs_eq, show b - 2 + 1 = b - 1 by omega], fun H hH => this.2 H fun i h1 h2 => ?_⟩
          rw [hH i h1 h2, Nat.zero_add]
      refine ⟨?_, fun H hH => ?_⟩
      · rw [hacc chSel1 f1 hsel, si1, Tree.accsKids, Tree.accsKids, Tree.accsKids, hloop.1, hka]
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
        obtain ⟨d1, hd1⟩ := hloop.2 H hH'
        obtain ⟨d2, hd2⟩ := hkk H fun hpos => by rw [hH _ hpos le_rfl]
        refine ⟨.node sp [] [d1, d2], fun ins outs => hnode chSel1 H _ ins outs f1 cp1 hsel (fun x p off hx => ?_) ?_⟩
        · rw [tl1, List.mem_singleton, Prod.mk.injEq] at hx
          obtain ⟨rfl, rfl, rfl⟩ := hx
          rw [hrec1, hH' 1 le_rfl (by omega), Nat.mul_one]
          simp only [hsp, hC0, ↓reduceIte]
          have hlt : (grpSpec (fn% «claim_list_chain»)).nb - 1 < (grpSpec (fn% «claim_list_chain»)).nb := by omega
          have h : (grpSpec (fn% «claim_list_chain»)).spOf σ zeroState ((grpSpec (fn% «claim_list_chain»)).outTok
              ((grpSpec (fn% «claim_list_chain»)).nb - 1)) = _ := (hgS.2.2 _ hlt gmo).2
          rw [gto, show (grpSpec (fn% «claim_list_chain»)).nb - 1 + 1 = (grpSpec (fn% «claim_list_chain»)).nb by omega] at h
          rw [h]
          refine first_frame rfl gnb (frame_vals gml (msg_loaded gld) hat1 ?_ ?_) ?_
          · rw [h0e]; exact readsAt_takeG hrd _
          · rw [List.length_take, hlen]; simp only [claimCells, claimBig, claimGroup] at hn' ⊢; omega
          · rw [hlen]; simp only [claimCells, claimBig, claimGroup] at hn' ⊢; omega
        · simp only [chCalls, ← ha, ← hb', ha0, ↓reduceIte, hb0, Tree.KSpecKids]
          exact ⟨fun _ => hd1 _ _, fun _ => hd2 _ _, trivial⟩
  · have hC0 : σ chC ≠ 0 := fun h => ha0 (hC.mp h)
    have hsel : (if σ chC = 0 then (if σ chC2 = 0 then chSel0 else chSel1) else chSel2) = chSel2 := by
      simp [hC0]
    rw [ite_eq_right hC0] at hes
    have hat2 := atoms_hold_of hes
    obtain ⟨hq1, hq2⟩ := h1 ha0
    simp only [chCalls, ← ha, ← hb', ha0, ↓reduceIte] at hk
    obtain ⟨k1, k2, k3, rfl⟩ : ∃ k1 k2 k3, ks = [k1, k2, k3] := by
      have := B1.kidsValid_length hk
      simp only [List.length_cons, List.length_nil] at this
      match ks, this with
      | [k1, k2, k3], _ => exact ⟨k1, k2, k3, rfl⟩
    obtain ⟨hn1, hv1, hn2, hv2, hn3, hv3, -⟩ := hk
    simp only [ite_true] at hv3
    obtain ⟨hka, hkk⟩ := htl 0 k3 _ _ _ _ (by norm_num) tail_find0 t0p t0b hK.2.2.1 tails_not_keccak.1
      (by simp; omega) hn3 (by rw [← copy2 hes w0 w1, ← copy2 hes w0' w1', hret]) hv3
    -- the big frames after the first
    have hT1 : ∀ i < a, clSt cells (0 + claimBig * (i + 1)) = absorbChunks (loopSpec (fn% «claim_list_chain_loop1»)).nb
        (clSt cells (0 + claimBig * i)) (cellsBytes ((cells.drop (claimCells * claimBig * i)).take
          (claimCells * claimBig))) :=
      frames_step hlen (.inr rfl) (dvd_zero _) l1nb (by simp only [claimBig, claimGroup] at hn' ⊢; omega) (by simp)
    have hloop1 : k1.accs coreProgram tk = recRun c0 1 (a - 1) ∧ ∀ H : K → KeccakState,
        (∀ i, 1 ≤ i → i ≤ a → H (recTok c0 i) = clSt cells (claimBig * i)) →
        ∃ d, ∀ ins outs, k1.KSpec coreProgram tk H d ins outs := by
      by_cases ha1 : a = 1
      · simp only [ha1, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte] at hv1
        obtain ⟨⟨g, σk, rfl⟩, -⟩ := hv1
        exact ⟨by rw [accs_phantom, ha1]; rfl, fun _ _ => ⟨KDec.none, fun _ _ => by rw [Tree.KSpec]; trivial⟩⟩
      · simp only [ha1, ne_eq, not_false_eq_true, decide_true, ↓reduceIte, List.map_cons, List.map_nil] at hv1
        rw [hq1, hb, hσc, h0e, ← pow_one gen] at hv1
        have ha' : a < 2 ^ 23 := by simp only [ha, bigsOf]; omega
        have := loop_own lp_find1 ch_not_free.2.2.1 cl_loop1_ok hK.2.2.2.2.2.2.1 (M := a) (by omega) hrd
          (by simp only [claimCells, claimBig, claimGroup] at hn' hlen ⊢; omega)
          (T := fun i => clSt cells (0 + claimBig * i)) hT1 (a - 2) 1 k1 (by omega) hn1 hv1
        refine ⟨by rw [this.1, loopAccs_eq, show a - 2 + 1 = a - 1 by omega], fun H hH => this.2 H fun i h1 h2 => ?_⟩
        rw [hH i h1 h2, Nat.zero_add]
    -- the groups after the big frames
    have hT2 : ∀ i < b, clSt cells (claimBig * a + claimGroup * (i + 1)) =
        absorbChunks (loopSpec (fn% «claim_list_chain_loop2»)).nb (clSt cells (claimBig * a + claimGroup * i))
          (cellsBytes (((cells.drop (claimCells * claimBig * a)).drop (claimCells * claimGroup * i)).take
            (claimCells * claimGroup))) :=
      frames_step hlen (.inl rfl) (by simp only [claimBig, claimGroup]; omega) l2nb
        (by simp only [claimBig, claimGroup] at hn' ⊢; omega) (by rw [Nat.mul_assoc])
    have hloop2 : k2.accs coreProgram tk = recRun c0 a b ∧ ∀ H : K → KeccakState,
        (∀ i, i ≤ b → H (recTok c0 (a + i)) = clSt cells (claimBig * a + claimGroup * i)) →
        ∃ d, ∀ ins outs, k2.KSpec coreProgram tk H d ins outs := by
      by_cases hb0 : b = 0
      · simp only [hb0, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte] at hv2
        obtain ⟨⟨g, σk, rfl⟩, -⟩ := hv2
        exact ⟨by rw [accs_phantom, hb0]; rfl, fun _ _ => ⟨KDec.none, fun _ _ => by rw [Tree.KSpec]; trivial⟩⟩
      · simp only [hb0, ne_eq, not_false_eq_true, decide_true, ↓reduceIte, List.map_cons, List.map_nil] at hv2
        rw [hq2, hg, vmid, vme, ← pow_zero gen] at hv2
        have := loop_own lp_find2 ch_not_free.2.2.2 cl_loop2_ok hK.2.2.2.2.2.2.2.1 (M := b) (by omega)
          (readsAt_dropG hrd _) (by
            rw [List.length_drop, hlen]; simp only [claimCells, claimBig, claimGroup] at hn' ⊢; omega)
          (T := fun i => clSt cells (claimBig * a + claimGroup * i)) hT2 (b - 1) 0 k2 (by omega) hn2 hv2
        refine ⟨by rw [this.1, loopAccs_eq, show b - 1 + 1 = b by omega, recRun_shift, Nat.add_zero],
          fun H hH => this.2 H fun i _ h2 => ?_⟩
        rw [recTok_shift]; exact hH i h2
    refine ⟨?_, fun H hH => ?_⟩
    · rw [hacc chSel2 f2 hsel, si2, Tree.accsKids, Tree.accsKids, Tree.accsKids, Tree.accsKids, hloop1.1,
        hloop2.1, hka]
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
      obtain ⟨d1, hd1⟩ := hloop1.2 H hH1
      obtain ⟨d2, hd2⟩ := hloop2.2 H hH2
      obtain ⟨d3, hd3⟩ := hkk H fun hpos => by rw [hH _ hpos le_rfl]
      refine ⟨.node sp [] [d1, d2, d3], fun ins outs => hnode chSel2 H _ ins outs f2 cp2 hsel
        (fun x p off hx => ?_) ?_⟩
      · rw [tl2, List.mem_singleton, Prod.mk.injEq] at hx
        obtain ⟨rfl, rfl, rfl⟩ := hx
        rw [hrec1, hH1 1 le_rfl (by omega), Nat.mul_one]
        simp only [hsp, hC0, ↓reduceIte]
        have hlt : (bigSpec (fn% «claim_list_chain»)).nb - 1 < (bigSpec (fn% «claim_list_chain»)).nb := by omega
        have h : (bigSpec (fn% «claim_list_chain»)).spOf σ zeroState ((bigSpec (fn% «claim_list_chain»)).outTok
            ((bigSpec (fn% «claim_list_chain»)).nb - 1)) = _ := (hbS.2.2 _ hlt bmo).2
        rw [bto, show (bigSpec (fn% «claim_list_chain»)).nb - 1 + 1 = (bigSpec (fn% «claim_list_chain»)).nb by omega] at h
        rw [h]
        refine first_frame rfl bnb (frame_vals (M := claimCells * claimBig) bml
          (msg_loaded (M := claimCells * claimBig) bld) hat2 ?_ ?_) ?_
        · rw [h0e]; exact readsAt_takeG hrd _
        · rw [List.length_take, hlen]; simp only [claimCells, claimBig, claimGroup] at hn' ⊢; omega
        · rw [hlen]; simp only [claimCells, claimBig, claimGroup] at hn' ⊢; omega
      · simp only [chCalls, ← ha, ← hb', ha0, ↓reduceIte, Tree.KSpecKids]
        exact ⟨fun _ => hd1 _ _, fun _ => hd2 _ _, fun _ => hd3 _ _, trivial⟩

end

end LeanVM.Guest.B1.Digest
