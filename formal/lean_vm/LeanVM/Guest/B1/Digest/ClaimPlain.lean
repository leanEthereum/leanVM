/-
  LeanVM.Guest.B1.Digest.ClaimPlain

  `claim_list_digest`'s tree reads, but its token loads, only its claims' cells: its hints and loads go through
  the claims' pointer, each frame's block and the last block, within the list.
-/

module

public import LeanVM.Guest.B1.Digest.ClaimOwn
public import LeanVM.Guest.B1.Digest.ClaimOwnLast
public import LeanVM.Guest.B1.Common.PlainFlat
import LeanVM.Guest.ValRef
import LeanVM.Guest.Value.Bits
import LeanVM.Guest.Data.ValNames.claim_list_digest
import LeanVM.Guest.Data.ValNames.claim_list_chain
import LeanVM.Guest.Data.ValNames.«claim_list_tail__L»
import Mathlib.Tactic.Ring

/-!
# The claim list's plain reads

Every read of a claim list's tree on `n` claims from `g^eP` but a token load reads one of the words
`eP … eP + CLAIM_CELLS·n - 1` (`cl_plain`, `Tree.PlainAt`): each function reads through one pointer below a bound
(`readsVia`, decided on its body): a frame loop its frame's block (`loop_plain`), a last claims' function its block
(`last_plain`, through `tail_plain`), `claim_list_chain` its first frame's (`chain_plain`), `list_split` and
`claim_list_digest` nothing.
-/

namespace LeanVM.Guest.B1.Digest

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.EndExec
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Guest.Value LeanVM.Guest.Value.Keccak
open LeanVM.Protocol.Verifier (gen)
open LeanVM.Guest.Budget (NodeHonest)

@[expose] public section

/-! ## Atoms-only functions -/

/-- **An atoms-only node reading through pointers `g^c` below their bounds** reads words `c + k` below them. -/
theorem atoms_plainAt {tk : FnId → V → Bool} {f : FnId} {fn : Fn} {as : List Atom} {vs : List V}
    (hf : coreProgram.find? f = some fn) (ha : atomsRet fn.body = some (as, vs)) {ptrs : List (V × ℕ)}
    (hp : (as.map Stmt.atom).all (readsVia (tk f) ptrs) = true) {rd : Reader} {σ : Val} {b : List ℕ}
    {ks : List Tree} {args rets : List E} (hv : (Memory.Tree.node f σ b ks).Valid coreProgram rd args rets)
    {X : ℕ → Prop} (hX : ∀ q ∈ ptrs, ∃ c, σ q.1 = gen ^ c ∧ ∀ k < q.2, X (c + k)) :
    (Memory.Tree.node f σ b ks).PlainAt coreProgram tk X := by
  obtain rfl := kids_nil_of_atoms hf ha hv
  have hw : walk σ fn.body = .ret ((as.map Stmt.atom).flatMap (flEvs σ)) vs := by
    rw [atoms_flEvs, atomsRet_eq ha, vp_walk_atoms]
    simp [walk, walk1, Out.seq, Out.pre]
  refine plainAt_node ?_ fun k hk => (List.not_mem_nil hk).elim
  rw [Memory.events_node hf hw]
  exact plain_flat (all_atom_sFlat as) hp hX

/-! ## The frame loops -/

theorem cl_loops_plain :
    (fn% «claim_list_chain_loop0»).body.dropLast.all (readsVia (tb clLoopBits) [(.n 13, claimCells * claimGroup)]) ∧
    (fn% «claim_list_chain_loop1»).body.dropLast.all (readsVia (tb clLoop1Bits) [(.n 16, claimCells * claimBig)]) ∧
    (fn% «claim_list_chain_loop2»).body.dropLast.all
      (readsVia (tb clLoopBits) [(.n 13, claimCells * claimGroup)]) := by
  decide +kernel

/-- **A frame loop from iteration `j`, `d + 1` iterations left**, reads, but its tokens, only frames `j … M - 1` of
its claims from `g^eb`. -/
theorem loop_plain {L : FnId} {fn : Fn} {B : ℕ} {rec blk tin tout cond m k1 nx k2 : V} {G : ℕ}
    (hfind : coreProgram.find? L = some fn) (hok : LoopOk L fn B rec blk tin tout cond m k1 nx k2 G = true)
    (hpv : fn.body.dropLast.all (readsVia (tb B) [(blk, claimCells * G)]) = true) {tk : FnId → V → Bool}
    (htk : ∀ v, tk L v = tb B v) {rdm : Reader} {M eb : ℕ} {c : E} (hM : M < 2 ^ 64 - 1) {X : ℕ → Prop}
    (hX : ∀ i < claimCells * G * M, X (eb + i)) :
    ∀ (d j : ℕ) (t : Tree), j + d + 1 = M → t.name = L →
      t.Valid coreProgram rdm [gen ^ j, gen ^ M, c, gen ^ eb] [] → t.PlainAt coreProgram tk X := by
  obtain ⟨hpar, hbody, hst, hfl, hcs, -, hblk, hk1, hmm, hcond, hk2, hnx, -⟩ := LoopOk.parts hok
  have hstruct : ∀ σ, walk σ fn.body = .ret (fn.body.dropLast.flatMap (flEvs σ)) [] := fun σ => by
    rw [hbody, walk_straight σ [] _ hst, flEvs_straight σ _ hst, List.dropLast_concat]
  intro d
  induction d with
  | zero => ?_
  | succ d ih => ?_
  all_goals
    intro j t hjd hn hv
    cases t with
    | phantom => exact hv.elim
    | node f σ bufs kids => ?_
    simp only [Tree.name] at hn
    subst f
    obtain ⟨fn, hf', hp, es, vs, hw, -, hes, hk⟩ := hv
    rw [hfind, Option.some.injEq] at hf'
    subst hf'
    rw [hpar] at hp
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hp
    obtain ⟨p0, p1, p2, p3⟩ := hp
    have hw0 := hw
    rw [hstruct σ, Out.ret.injEq] at hw0
    obtain ⟨rfl, rfl⟩ := hw0
    have hat : ∀ a ∈ leadAtoms fn.body, a.Holds rdm σ := fun a ha =>
      lead_holds hw hes (List.any_eq_true.mpr ⟨a, ha, atomEqb_self a⟩)
    have vblk : σ blk = gen ^ (eb + claimCells * G * j) := by
      rw [mono_sound hat 40, (List.isPerm_iff.mp hblk).map σ |>.prod_eq]
      simp only [List.map_cons, List.map_replicate, List.prod_cons, List.prod_replicate, p0, p3, ← pow_mul,
        ← pow_add]
      congr 1; ring
    have vnx : σ nx = gen ^ (j + 1) := by
      rw [mono_sound hat 40, (List.isPerm_iff.mp hnx).map σ |>.prod_eq]
      simp [p0, const_sound hk2 hat, word_gen, pow_succ]
    have vcond : σ cond = gen ^ (j + 1) + gen ^ M := by
      rw [add_sound hcond hat, mono_sound hat 40 m, (List.isPerm_iff.mp hmm).map σ |>.prod_eq]
      simp [p0, p1, const_sound hk1 hat, word_gen, pow_succ]
    have hown : ∀ e ∈ (Memory.Tree.node L σ bufs kids).events coreProgram, ∀ A ∈ e.plainAddrs (tk L) σ,
        ∃ i, A = addressOfIndex i ∧ X i := by
      rw [Memory.events_node hfind (hstruct σ), funext htk]
      refine plain_flat hfl hpv fun q hq => ?_
      rw [List.mem_singleton] at hq
      subst hq
      refine ⟨_, vblk, fun k hk => ?_⟩
      have h1 : claimCells * G * (j + 1) ≤ claimCells * G * M := Nat.mul_le_mul_left _ (by omega)
      rw [Nat.mul_succ] at h1
      rw [Nat.add_assoc]
      exact hX _ (by omega)
    have hcalls : calls (fn.body.dropLast.flatMap (flEvs σ)) =
        [⟨L, [nx, .n 1, .n 2, .n 3], [], decide (σ cond ≠ 0)⟩] := by
      rw [← flEvs_straight σ _ hst, (straight_parts σ _ hst).2.2.2, hcs]; rfl
    rw [hcalls] at hk
    obtain _ | ⟨k, _ | ⟨k', ks⟩⟩ := kids
    · exact hk.elim
    · obtain ⟨hkn, hkv, -⟩ := hk
      refine plainAt_node hown fun k'' hk'' => ?_
      rw [List.mem_singleton] at hk''
      subst hk''
      by_cases hlast : j + 1 = M
      · first
        | exact absurd hjd (by omega)
        | (have hc0 : σ cond = 0 := vcond.trans (hlast ▸ CharTwo.add_self_eq_zero _)
           simp only [hc0, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte] at hkv
           obtain ⟨⟨g, σk, rfl⟩, -⟩ := hkv
           exact plainAt_phantom)
      · first
        | exact absurd hjd (by omega)
        | (have hc0 : σ cond ≠ 0 := fun h => absurd ((gen_add_gen_eq_zero (by omega) hM).mp (vcond ▸ h)) (by omega)
           simp only [hc0, ne_eq, not_false_eq_true, decide_true, ↓reduceIte, List.map_cons, List.map_nil] at hkv
           rw [vnx, p1, p2, p3] at hkv
           exact ih (j + 1) _ (by omega) hkn hkv)
    · exact hk.2.2.elim

/-! ## The last claims and the tails -/

/-- A last claims' function reads, but its token, only its block's first `m` words. -/
noncomputable def lastPlainOk (fn : Fn) (m B : ℕ) : Bool :=
  match atomsRet fn.body, fn.params with
  | some (as, _), [_, p1] => (as.map Stmt.atom).all (readsVia (tb B) [(p1, m)])
  | _, _ => false

theorem clLast_plainOk : (List.range claimGroup).all (fun k => (List.range 2).all fun f =>
    lastPlainOk (clLastFn k f) (claimCells * k) (clLastBits k f)) = true := by
  decide +kernel

/-- **A last claims' node on `[st, g^e]`** reads, but its token, only its claims from `g^e`. -/
theorem last_plain {tk : FnId → V → Bool} (hK : ClKinds tk) {k f : ℕ} (hk : k < claimGroup) (hf : f < 2)
    {rdm : Reader} {t : Tree} {st : E} {e : ℕ} {rets : List E} (hn : t.name = clLastIdx k f + 1)
    (hv : t.Valid coreProgram rdm [st, gen ^ e] rets) {X : ℕ → Prop} (hX : ∀ i < claimCells * k, X (e + i)) :
    t.PlainAt coreProgram tk X := by
  have hok := List.all_eq_true.mp (List.all_eq_true.mp clLast_plainOk k (List.mem_range.mpr hk)) f
    (List.mem_range.mpr hf)
  have htk : tk (clLastIdx k f + 1) = tb (clLastBits k f) := funext (hK.2.2.2.2.2.2.2.2 k hk f hf)
  obtain ⟨as, vs, p0, p1, has, hpar, hok'⟩ : ∃ as vs p0 p1, atomsRet (clLastFn k f).body = some (as, vs) ∧
      (clLastFn k f).params = [p0, p1] ∧
      (as.map Stmt.atom).all (readsVia (tb (clLastBits k f)) [(p1, claimCells * k)]) = true := by
    unfold lastPlainOk at hok
    split at hok
    · exact ⟨_, _, _, _, by assumption, by assumption, hok⟩
    · exact absurd hok (by simp)
  cases t with
  | phantom => exact hv.elim
  | node g σ bufs ks =>
    simp only [Tree.name] at hn
    subst g
    have hv0 := hv
    obtain ⟨fn', hf', hp, -⟩ := hv
    rw [clLast_find hk, Option.some.injEq] at hf'
    subst hf'
    rw [hpar] at hp
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hp
    rw [← htk] at hok'
    exact atoms_plainAt (clLast_find hk) has hok' hv0 fun q hq => by
      rw [List.mem_singleton] at hq
      subst hq
      exact ⟨e, hp.2, hX⟩

/-- **A valid `claim_list_tail__L{f}` on `[st, g^e, g^r]`** reads, but its token, only its last claims from `g^e`. -/
theorem tail_plain {tk : FnId → V → Bool} (hK : ClKinds tk) {f r : ℕ} (hf : f < 2) (hr : r < claimGroup)
    {tf : FnId} {fn : Fn} (hfd : coreProgram.find? tf = some fn) (hpar : fn.params = tlPar)
    (hbody : fn.body = tlBody f) {rdm : Reader} {t : Tree} {st : E} {e : ℕ} {rets : List E} (hn : t.name = tf)
    (hv : t.Valid coreProgram rdm [st, gen ^ e, gen ^ r] rets) {X : ℕ → Prop}
    (hX : ∀ i < claimCells * r, X (e + i)) : t.PlainAt coreProgram tk X := by
  cases t with
  | phantom _ _ => exact hv.elim
  | node g σ bufs ks =>
    obtain rfl : g = tf := hn
    obtain ⟨fn', hf', hp, es, vs, hw, -, -, hk⟩ := hv
    rw [hfd] at hf'
    obtain rfl := Option.some.inj hf'
    rw [hpar] at hp
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hp
    obtain ⟨h0, h1, h2⟩ := hp
    have hw2 := walk_dispatch σ []
      [.atom (.copy (.n (valf% «claim_list_tail» "s1#0")) (.n (valf% «claim_list_tail» "s0#0"))),
      .atom (.copy (.n (valf% «claim_list_tail» "s1#0[1]")) (.n (valf% «claim_list_tail» "s0#0[1]")))] rfl rfl
      (.n (valf% «claim_list_tail» "rest")) ((clNames.drop (claimGroup * f)).take claimGroup)
      [.n (valf% «claim_list_tail» "state"), .n (valf% «claim_list_tail» "blk")]
      [.n (valf% «claim_list_tail» "s0#0"), .n (valf% «claim_list_tail» "s0#0[1]")]
      [.n (valf% «claim_list_tail» "s1#0"), .n (valf% «claim_list_tail» "s1#0[1]")] (i := r)
      (by rcases (by omega : f = 0 ∨ f = 1) with rfl | rfl <;> simp [clNames] <;> omega)
      (by rcases (by omega : f = 0 ∨ f = 1) with rfl | rfl <;> simp [clNames])
      (by rw [h2, gen_pow_eq_ofK])
    have hw' := hw
    rw [hbody, tlBody, hw2] at hw'
    obtain ⟨rfl, rfl⟩ := Out.ret.inj hw'
    obtain ⟨k, rfl⟩ : ∃ k, ks = [k] := by
      match ks, hk with
      | [k], _ => exact ⟨k, rfl⟩
    obtain ⟨hnk, hvk, -⟩ := hk
    simp only [ite_true] at hvk
    have hvk' : k.Valid coreProgram rdm
        [σ (.n (valf% «claim_list_tail» "state")), σ (.n (valf% «claim_list_tail» "blk"))]
        [σ (.n (valf% «claim_list_tail» "s0#0")), σ (.n (valf% «claim_list_tail» "s0#0[1]"))] := hvk
    rw [h0, h1] at hvk'
    refine plainAt_node (fun ev hev A hA => ?_) fun k' hk' => ?_
    · rw [Memory.events_node hfd (by rw [hbody, tlBody, hw2])] at hev
      simp only [List.flatMap_nil, List.nil_append, List.mem_cons, List.flatMap_cons, List.mem_append,
        List.not_mem_nil, or_false, Main.slEvs] at hev
      rcases hev with rfl | rfl | rfl <;> simp [Ev.plainAddrs, atomEqns] at hA
    · rw [List.mem_singleton] at hk'
      subst hk'
      exact last_plain hK hr hf (by rw [hnk, tl_names f hf r hr, clNames_idx r hr f hf]) hvk' hX

/-! ## The chain -/

theorem ch_plainOk : chSel0.all (readsVia (tb clChainBits) []) = true ∧
    chSel1.all (readsVia (tb clChainBits) [(.n (val% «claim_list_chain» "entries_ptr"), claimCells * claimGroup)]) =
      true ∧
    chSel2.all (readsVia (tb clChainBits) [(.n (val% «claim_list_chain» "entries_ptr"), claimCells * claimBig)]) =
      true := by
  decide +kernel

/-- **`claim_list_chain`'s tree on `n` claims from `g^eP`** reads, but its tokens, only those claims. -/
theorem chain_plain {tk : FnId → V → Bool} (hK : ClKinds tk) {n eP : ℕ} (hn : n < 2 ^ 23) {rdm : Reader}
    {t : Tree} {as rets : List E} (hv : t.Valid coreProgram rdm (gen ^ eP :: as) rets) (hH : chHonest n t)
    {X : ℕ → Prop} (hX : ∀ i < claimCells * n, X (eP + i)) : t.PlainAt coreProgram tk X := by
  obtain ⟨σ, ks, rfl, hQ, hcs, -, -⟩ := hH
  obtain ⟨hb, hg, hr, -, h1, h0⟩ := hQ
  obtain ⟨fn', hf', hp, es, vs, hw, -, hes, hk⟩ := hv
  rw [ch_find] at hf'
  obtain rfl := Option.some.inj hf'
  have hw' := hw
  rw [ch_walk] at hw'
  obtain ⟨rfl, rfl⟩ := Out.ret.inj hw'
  rw [hcs _ _ _ ch_find hw] at hk
  have h0e : σ (.n (val% «claim_list_chain» "entries_ptr")) = gen ^ eP := by
    rw [ch_params] at hp
    exact (List.cons.inj hp).1
  obtain ⟨c0', c1', c2', c3', m0, m1⟩ := chPre_atoms
  obtain ⟨t0p, t0b, t1p, t1b⟩ := tail_shape
  obtain ⟨-, -, f0, f1, f2, -⟩ := ch_ownOk
  obtain ⟨r0, r1, r2⟩ := ch_plainOk
  have htk : tk fn_idx% «claim_list_chain» = tb clChainBits := funext hK.2.2.2.2.1
  set a := bigsOf n with ha
  set b := groupsOf n with hb'
  set r := n % claimGroup with hr'
  have hn' : n = claimBig * a + claimGroup * b + r := by
    simp only [ha, hb', hr', bigsOf, groupsOf, claimBig, claimGroup]; omega
  have hr17 : r < claimGroup := Nat.mod_lt _ (by norm_num)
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
  have vme : σ (.n (val% «claim_list_chain» "mid_entries")) = gen ^ (eP + claimCells * claimBig * a) := by
    rw [monoIs_sound m0 hpre, h0e, hb, ← pow_mul, ← pow_add, Nat.mul_comm a]
  -- the tail, on the list's last claims
  have htl : ∀ (f : ℕ) (k : Tree) (tf : FnId) (fn : Fn) (rets' : List E), f < 2 →
      coreProgram.find? tf = some fn → fn.params = tlPar → fn.body = tlBody f → k.name = tf →
      k.Valid coreProgram rdm [σ (.n (val% «claim_list_chain» "last")), σ (.n (val% «claim_list_chain» "tail")),
        σ (.n (val% «claim_list_chain» "rest"))] rets' → k.PlainAt coreProgram tk X := by
    intro f k tf fn rets' hf hfd hpar hbody hkn hkv
    rw [vtail, hr] at hkv
    refine tail_plain hK hf hr17 hfd hpar hbody hkn hkv fun i hi => ?_
    rw [Nat.add_assoc]
    exact hX _ (by simp only [claimCells, claimBig, claimGroup] at hn' hi ⊢; omega)
  -- the node's own reads
  have hown : ∀ (sel : List Stmt) (ptrs : List (V × ℕ)), sel.all sFlat = true →
      sel.all (readsVia (tb clChainBits) ptrs) = true →
      (if σ chC = 0 then (if σ chC2 = 0 then chSel0 else chSel1) else chSel2) = sel →
      (∀ q ∈ ptrs, ∃ c, σ q.1 = gen ^ c ∧ ∀ k < q.2, X (c + k)) →
      ∀ e ∈ (Memory.Tree.node fn_idx% «claim_list_chain» σ (chBufs n σ) ks).events coreProgram,
        ∀ A ∈ e.plainAddrs (tk fn_idx% «claim_list_chain») σ, ∃ i, A = addressOfIndex i ∧ X i := by
    intro sel ptrs hfl hpv hsel hq
    rw [Memory.events_node ch_find (ch_walk σ), hsel, htk]
    exact plain_flat hfl hpv hq
  have hentries : ∀ m, m ≤ n → ∀ q ∈ [(V.n (val% «claim_list_chain» "entries_ptr"), claimCells * m)],
      ∃ c, σ q.1 = gen ^ c ∧ ∀ k < q.2, X (c + k) := fun m hm q hq => by
    rw [List.mem_singleton] at hq
    subst hq
    exact ⟨eP, h0e, fun k hk => hX k (by
      have : claimCells * m ≤ claimCells * n := Nat.mul_le_mul_left _ hm
      omega)⟩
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
      simp only [chCalls, ← ha, ← hb', ha0, hb0, ↓reduceIte] at hk
      obtain ⟨k, rfl⟩ : ∃ k, ks = [k] := by
        have := B1.kidsValid_length hk
        simp only [List.length_cons, List.length_nil] at this
        match ks, this with
        | [k], _ => exact ⟨k, rfl⟩
      obtain ⟨hkn, hkv, -⟩ := hk
      simp only [ite_true] at hkv
      refine plainAt_node (hown chSel0 [] f0 r0 hsel fun q hq => (List.not_mem_nil hq).elim) fun k' hk' => ?_
      rw [List.mem_singleton] at hk'
      subst hk'
      exact htl 1 _ _ _ _ (by norm_num) tail_find1 t1p t1b hkn hkv
    · have hC2' : σ chC2 ≠ 0 := fun h => hb0 (hC2.mp h)
      have hsel : (if σ chC = 0 then (if σ chC2 = 0 then chSel0 else chSel1) else chSel2) = chSel1 := by
        simp [hC0, hC2']
      simp only [chCalls, ← ha, ← hb', ha0, hb0, ↓reduceIte] at hk
      obtain ⟨k1, k2, rfl⟩ : ∃ k1 k2, ks = [k1, k2] := by
        have := B1.kidsValid_length hk
        simp only [List.length_cons, List.length_nil] at this
        match ks, this with
        | [k1, k2], _ => exact ⟨k1, k2, rfl⟩
      obtain ⟨hn1, hv1, hn2, hv2, -⟩ := hk
      simp only [ite_true] at hv2
      refine plainAt_node (hown chSel1 _ f1 r1 hsel (hentries claimGroup
        (by simp only [claimBig, claimGroup] at hn' ⊢; omega))) fun k' hk' => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk'
      rcases hk' with rfl | rfl
      · by_cases hb1 : b = 1
        · simp only [hb1, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte] at hv1
          obtain ⟨⟨g, σk, rfl⟩, -⟩ := hv1
          exact plainAt_phantom
        · simp only [hb1, ne_eq, not_false_eq_true, decide_true, ↓reduceIte, List.map_cons, List.map_nil] at hv1
          rw [(h0 ha0), hg, h0e, ← pow_one gen] at hv1
          exact loop_plain lp_find0 cl_loop0_ok cl_loops_plain.1 hK.2.2.2.2.2.1 (M := b)
            (by simp only [hb', groupsOf]; omega)
            (fun i hi => hX i (by simp only [claimCells, claimBig, claimGroup] at hn' hi ⊢; omega))
            (b - 2) 1 _ (by omega) hn1 hv1
      · exact htl 0 _ _ _ _ (by norm_num) tail_find0 t0p t0b hn2 hv2
  · have hC0 : σ chC ≠ 0 := fun h => ha0 (hC.mp h)
    have hsel : (if σ chC = 0 then (if σ chC2 = 0 then chSel0 else chSel1) else chSel2) = chSel2 := by
      simp [hC0]
    obtain ⟨hq1, hq2⟩ := h1 ha0
    simp only [chCalls, ← ha, ← hb', ha0, ↓reduceIte] at hk
    obtain ⟨k1, k2, k3, rfl⟩ : ∃ k1 k2 k3, ks = [k1, k2, k3] := by
      have := B1.kidsValid_length hk
      simp only [List.length_cons, List.length_nil] at this
      match ks, this with
      | [k1, k2, k3], _ => exact ⟨k1, k2, k3, rfl⟩
    obtain ⟨hn1, hv1, hn2, hv2, hn3, hv3, -⟩ := hk
    simp only [ite_true] at hv3
    refine plainAt_node (hown chSel2 _ f2 r2 hsel (hentries claimBig
        (by simp only [claimBig, claimGroup] at hn' ⊢; omega))) fun k' hk' => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk'
    rcases hk' with rfl | rfl | rfl
    · by_cases ha1 : a = 1
      · simp only [ha1, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte] at hv1
        obtain ⟨⟨g, σk, rfl⟩, -⟩ := hv1
        exact plainAt_phantom
      · simp only [ha1, ne_eq, not_false_eq_true, decide_true, ↓reduceIte, List.map_cons, List.map_nil] at hv1
        rw [hq1, hb, h0e, ← pow_one gen] at hv1
        exact loop_plain lp_find1 cl_loop1_ok cl_loops_plain.2.1 hK.2.2.2.2.2.2.1 (M := a)
          (by simp only [ha, bigsOf]; omega)
          (fun i hi => hX i (by simp only [claimCells, claimBig, claimGroup] at hn' hi ⊢; omega))
          (a - 2) 1 _ (by omega) hn1 hv1
    · by_cases hb0 : b = 0
      · simp only [hb0, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte] at hv2
        obtain ⟨⟨g, σk, rfl⟩, -⟩ := hv2
        exact plainAt_phantom
      · simp only [hb0, ne_eq, not_false_eq_true, decide_true, ↓reduceIte, List.map_cons, List.map_nil] at hv2
        rw [hq2, hg, vme, ← pow_zero gen] at hv2
        exact loop_plain lp_find2 cl_loop2_ok cl_loops_plain.2.2 hK.2.2.2.2.2.2.2.1 (M := b)
          (by simp only [hb', groupsOf]; omega)
          (fun i hi => by
            rw [Nat.add_assoc]
            exact hX _ (by simp only [claimCells, claimBig, claimGroup] at hn' hi ⊢; omega))
          (b - 1) 0 _ (by omega) hn2 hv2
    · exact htl 0 _ _ _ _ (by norm_num) tail_find0 t0p t0b hn3 hv3

/-! ## The list -/

theorem cd_plainOk : cdSel0.all sFlat = true ∧ cdSel1.all sFlat = true ∧
    cdSel0.all (readsVia (fun _ => false) []) = true ∧ cdSel1.all (readsVia (fun _ => false) []) = true ∧
    ((atomsRet (fn% «list_split»).body).map fun p => (p.1.map Stmt.atom).all (readsVia (fun _ => false) [])) =
      some true := by
  decide +kernel

/-- **A valid `claim_list_digest` tree of honest shape on `n` claims from `g^eP`** reads, but its tokens, only
those claims' cells. -/
theorem cl_plain {tk : FnId → V → Bool} (hK : ClKinds tk) {n eP : ℕ} (hn : n < 2 ^ 23) {rdm : Reader} {t : Tree}
    {rets : List E} (hv : t.Valid coreProgram rdm [gen ^ eP, gen ^ n] rets)
    (hH : NodeHonest coreProgram fn_idx% «claim_list_digest» (clQ n) (clCalls n) (clBufs n) (clTs n) t)
    {X : ℕ → Prop} (hX : ∀ i < claimCells * n, X (eP + i)) : t.PlainAt coreProgram tk X := by
  obtain ⟨σ, ks, rfl, hQ, hcs, -, hT⟩ := hH
  obtain ⟨fn', hf', hp0, es, vs, hw, -, -, hk⟩ := hv
  rw [cd_find] at hf'
  obtain rfl := Option.some.inj hf'
  rw [hcs _ es vs cd_find hw] at hk
  have hw' := hw
  rw [cd_walk] at hw'
  obtain ⟨rfl, rfl⟩ := Out.ret.inj hw'
  obtain ⟨s0, s1, q0, q1, ql⟩ := cd_plainOk
  have hown : ∀ e ∈ (Memory.Tree.node fn_idx% «claim_list_digest» σ (clBufs n σ) ks).events coreProgram,
      ∀ A ∈ e.plainAddrs (tk fn_idx% «claim_list_digest») σ, ∃ i, A = addressOfIndex i ∧ X i := by
    rw [Memory.events_node cd_find (cd_walk σ), show tk fn_idx% «claim_list_digest» = fun _ => false from
      funext hK.1]
    split_ifs
    · exact plain_flat s0 q0 fun q hq => (List.not_mem_nil hq).elim
    · exact plain_flat s1 q1 fun q hq => (List.not_mem_nil hq).elim
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · simp only [clCalls, ↓reduceIte] at hk
    obtain rfl : ks = [] := by
      cases ks with
      | nil => rfl
      | cons _ _ => exact hk.elim
    exact plainAt_node hown fun k hk => (List.not_mem_nil hk).elim
  · have h0 : σ (.n (val% «claim_list_digest» "entries_ptr")) = gen ^ eP := by
      rw [cd_params] at hp0
      exact (List.cons.inj hp0).1
    rw [clCalls, ite_eq_right (by omega)] at hk hT
    obtain ⟨k1, k2, rfl⟩ : ∃ k1 k2, ks = [k1, k2] := by
      have := B1.kidsValid_length hk
      simp only [List.length_cons, List.length_nil] at this
      match ks, this with
      | [k1, k2], _ => exact ⟨k1, k2, rfl⟩
    obtain ⟨hn1', hv1, hn2', hv2, -⟩ := hk
    refine plainAt_node hown fun k hk => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with h | h <;> rw [h]
    · cases k1 with
      | phantom => exact plainAt_phantom
      | node g σ1 b1 ks1 =>
        obtain rfl : g = fn_idx% «list_split» := hn1'
        cases has : atomsRet (fn% «list_split»).body with
        | none => rw [has] at ql; cases ql
        | some p =>
          obtain ⟨as, vs⟩ := p
          rw [has, Option.map_some, Option.some.injEq] at ql
          exact atoms_plainAt ls_find has (by rw [funext hK.2.1]; exact ql) hv1
            fun q hq => (List.not_mem_nil hq).elim
    · have hv2' : k2.Valid coreProgram rdm (σ (.n (val% «claim_list_digest» "entries_ptr")) ::
          [σ (.n (val% «claim_list_digest» "n_g")), σ (.n (val% «claim_list_digest» "bigs")),
            σ (.n (val% «claim_list_digest» "groups")), σ (.n (val% «claim_list_digest» "rest"))])
          [σ (.n (val% «claim_list_digest» "d0")), σ (.n (val% «claim_list_digest» "d1"))] := hv2
      rw [h0] at hv2'
      exact chain_plain hK hn hv2' (hT.2.1 rfl) hX

end

end LeanVM.Guest.B1.Digest
