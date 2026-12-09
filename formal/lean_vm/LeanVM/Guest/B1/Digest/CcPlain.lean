/-
  LeanVM.Guest.B1.Digest.CcPlain

  `child_claim_list_digest`'s tree reads in its caller's tables or off its token cells, on either walk: the node and
  `list_split` read no memory, the walk reads so.
-/

module

public import LeanVM.Guest.B1.Digest.AnyPlain
public import LeanVM.Guest.B1.Digest.MonoPlain
public import LeanVM.Guest.B1.Digest.CcOwn
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.child_claim_list_digest

/-!
# A child's claim list's plain reads

`cc_plainIn`: a valid placed `child_claim_list_digest` tree of honest shape reads, but its token loads, in `R` or off
its token cells when its walk's tree does (`hW`); `child_claim_list_digest` and `list_split` read no memory
(`ccSel_via`). `cc_plainIn_walk`: so, on a child's claims at slots `o j` of a coverage table and a claims table in
`R`, their indices or gaps popped.
-/

namespace LeanVM.Guest.B1.Digest

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.EndExec
open LeanVM.Protocol.Verifier (gen)
open LeanVM.Guest.B1.Main (ccHonest ccHint spliceS)

@[expose] public section

theorem ccSel_via : ccSel0.all sFlat = true ∧ ccSelM.all sFlat = true ∧ ccSelA.all sFlat = true ∧
    ccSel0.all (plainVia (fun _ => false) []) = true ∧ ccSelM.all (plainVia (fun _ => false) []) = true ∧
    ccSelA.all (plainVia (fun _ => false) []) = true ∧
    ((atomsRet (fn% «list_split»).body).map fun p => (p.1.map Stmt.atom).all (plainVia (fun _ => false) [])) =
      some true := by
  decide +kernel

/-- **A valid placed `child_claim_list_digest` tree of honest shape reads in `R` or off its token cells** when its
walk's tree, on the walk's arguments, of honest shape, popping the walk's entries `ws` and placed, does. -/
theorem cc_plainIn {n eP rg L : ℕ} (hn : n < 2 ^ 23) {base : E} {mono : Bool} {rdm : Reader} {t : Tree}
    {rets : List E} {ws : List Pop} (hv : t.Valid coreProgram rdm [gen ^ eP, gen ^ rg, base, gen ^ L, gen ^ n] rets)
    (hH : ccHonest n mono t) (hpo : t.pops coreProgram rdm = ccPopsW n (ccHint mono) ws)
    {fs : FnId → ℕ} {cert : FnId → V → ℕ} {p : ℕ × ℕ} (hpl : t.Placed coreProgram fs cert p) {R : ℕ → Prop}
    (hW : ∀ (k : Tree) (q : ℕ × ℕ), 0 < n →
      k.Valid coreProgram rdm [gen ^ eP, gen ^ rg, base, gen ^ L, gen ^ bigsOf n, gen ^ groupsOf n,
        gen ^ (n % claimGroup)] rets →
      (if mono then monoHonest n else anyHonest n) k → k.pops coreProgram rdm = ws →
      k.Placed coreProgram fs cert q → k.PlainIn coreProgram guestTk R) :
    t.PlainIn coreProgram guestTk R := by
  obtain ⟨σ, ks, rfl, hQ, hcs, -, hT⟩ := hH
  have hv0 := hv
  obtain ⟨fn', hf', hp0, es, vs, hw, hret, hes, hk⟩ := hv
  rw [cc_find] at hf'
  obtain rfl := Option.some.inj hf'
  rw [hcs _ es vs cc_find hw] at hk
  have hw' := hw
  rw [cc_walk] at hw'
  obtain ⟨rfl, rfl⟩ := Out.ret.inj hw'
  simp only [List.map_cons, List.map_nil] at hret
  rw [cc_params] at hp0
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hp0
  obtain ⟨pe, pr, pb, pl, -⟩ := hp0
  obtain ⟨s0, sM, sA, q0, qM, qA, ql⟩ := ccSel_via
  have h0 : ∀ v, guestTk fn_idx% «child_claim_list_digest» v = false := anyKinds_guest.1
  have h1 : ∀ v, guestTk fn_idx% «list_split» v = false := anyKinds_guest.2.1
  have hnil : ∀ q ∈ ([] : List (V × ℕ × ℕ)), ∃ b, σ q.1 = gen ^ b ∧ ∀ k, q.2.1 ≤ k → k < q.2.2 → False :=
    fun q hq => (List.not_mem_nil hq).elim
  -- the node reads no memory
  have hown : ∀ e ∈ (Memory.Tree.node fn_idx% «child_claim_list_digest» σ (ccBufs n σ) ks).events coreProgram,
      ∀ A ∈ e.plainAddrs (guestTk fn_idx% «child_claim_list_digest») σ, False := by
    intro e he A hA
    rw [Memory.events_node cc_find (cc_walk σ)] at he
    rw [funext h0] at hA
    have key : ∀ l : List Stmt, l.all sFlat = true → l.all (plainVia (fun _ => false) []) = true →
        e ∈ l.flatMap (flEvs σ) → False := fun l hl hq hel =>
      let ⟨_, _, h⟩ := plain_via (X := fun _ => False) hl hq hnil e hel A hA
      h
    split_ifs at he
    · exact key _ s0 q0 he
    · exact key _ sM qM he
    · exact key _ sA qA he
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · simp only [ccCallsM, ↓reduceIte] at hk
    obtain rfl : ks = [] := by
      cases ks with
      | nil => rfl
      | cons _ _ => exact hk.elim
    intro A hA
    rcases mem_plainAddrs_node.mp hA with ⟨e, he, hAe⟩ | ⟨k, hk', -⟩
    · exact (hown e he A hAe).elim
    · exact (List.not_mem_nil hk').elim
  · obtain ⟨hb, hg, hr, hm⟩ := hQ.2.1 (by omega)
    rw [ccCallsM, ite_eq_right (by omega)] at hk hT
    obtain ⟨k1, k2, rfl⟩ : ∃ k1 k2, ks = [k1, k2] := by
      have := B1.kidsValid_length hk
      simp only [List.length_cons, List.length_nil] at this
      match ks, this with
      | [k1, k2], _ => exact ⟨k1, k2, rfl⟩
    have hwk : (if mono then monoHonest n else anyHonest n) k2 := hT.2.1 (by cases mono <;> rfl)
    obtain ⟨hn1', hv1, hn2', hv2, -⟩ := hk
    have hv1' : k1.Valid coreProgram rdm [σ (.n (val% «child_claim_list_digest» "n_g"))]
        [σ (.n (val% «child_claim_list_digest» "bigs")), σ (.n (val% «child_claim_list_digest» "groups")),
          σ (.n (val% «child_claim_list_digest» "rest"))] := hv1
    -- the run's pops: the walk's
    rw [Tree.pops_node cc_find (cc_walk σ)] at hpo
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, fl0, flM, flA⟩ := ccSel_parts
    obtain ⟨sk0, skM, skA⟩ := ccSel_pops
    obtain ⟨c17, cC2, yM, yM', zM, zM', yA, yA', zA, zA'⟩ := cc_ownOk
    have hC : σ ccC ≠ 0 := by
      intro h
      rw [ite_eq_left h, splice_flatND _ fl0, sk0] at hpo
      simp [spliceS, ccPopsW, show n ≠ 0 by omega] at hpo
    rw [ite_eq_right hC] at hes hpo
    have hnp : ∀ a' ∈ atomsIn ccNpre, a'.Holds rdm σ := by
      have hsub : ∀ z : List Stmt, (∀ e ∈ (ccPre ++ .ite ccC [] [] :: (ccNpre ++ z)).flatMap (flEvs σ),
          e.Holds rdm σ) → ∀ a' ∈ atomsIn ccNpre, a'.Holds rdm σ := fun z h a' ha' =>
        atoms_hold_of h a' (by
          rw [atomsIn_append, show atomsIn (Stmt.ite ccC [] [] :: (ccNpre ++ z)) = atomsIn ccNpre ++ atomsIn z by
            rw [← atomsIn_append]; rfl]
          exact List.mem_append_right _ (List.mem_append_left _ ha'))
      split_ifs at hes
      · exact hsub (.ite ccC2 [] [] :: (ccM ++ ccPost)) hes
      · exact hsub (.ite ccC2 [] [] :: (ccA ++ ccPost)) hes
    have hC2 : σ ccC2 = 0 ↔ mono = true := by
      rw [add_sound cC2 hnp, const_sound c17 hnp, hm]
      exact ccHint_ne mono
    have hp2 : k2.pops coreProgram rdm = ws := by
      have hsk : (if σ ccC2 = 0 then ccSelM else ccSelA).filterMap popSD =
          [none, some ("child_mono", .stack [.n (val% «child_claim_list_digest» "mono")]), none] := by
        split_ifs
        exacts [skM, skA]
      have hfl' : (if σ ccC2 = 0 then ccSelM else ccSelA).all flatND = true := by
        split_ifs
        exacts [flM, flA]
      rw [splice_flatND _ hfl', hsk, Tree.popsKids, Tree.popsKids, Tree.popsKids, list_split_pops hn1' hv1'] at hpo
      simp only [ccPopsW, show n ≠ 0 by omega, ↓reduceIte, spliceS, List.headD_cons, List.tail_cons,
        List.singleton_append, List.cons.injEq, List.append_nil] at hpo
      exact hpo.2.2
    have hrk : ∀ d0 d1 : V, (atomsIn (if σ ccC2 = 0 then ccSelM else ccSelA)).any
        (isCopyAt (.n (val% «child_claim_list_digest» "s2#0")) (.n 11)) = true →
        (atomsIn (if σ ccC2 = 0 then ccSelM else ccSelA)).any
          (isCopyAt (.n (val% «child_claim_list_digest» "s2#0[1]")) (.n 12)) = true →
        (atomsIn (if σ ccC2 = 0 then ccSelM else ccSelA)).any (isCopyAt (.n 11) d0) = true →
        (atomsIn (if σ ccC2 = 0 then ccSelM else ccSelA)).any (isCopyAt (.n 12) d1) = true →
        [σ d0, σ d1] = rets := by
      intro d0 d1 a0 a1 a2 a3
      rw [← copy2 hes a0 a2, ← copy2 hes a1 a3, hret]
    have hv2' : k2.Valid coreProgram rdm [gen ^ eP, gen ^ rg, base, gen ^ L, gen ^ bigsOf n, gen ^ groupsOf n,
        gen ^ (n % claimGroup)] rets := by
      cases mono
      · have hs : (if σ ccC2 = 0 then ccSelM else ccSelA) = ccSelA := by
          rw [ite_eq_right (fun h => by simpa using hC2.mp h)]
        have := hrk _ _ (by rw [hs]; exact yA) (by rw [hs]; exact yA') (by rw [hs]; exact zA) (by rw [hs]; exact zA')
        have hv2'' : k2.Valid coreProgram rdm [σ (.n (val% «child_claim_list_digest» "entries_ptr")),
            σ (.n (val% «child_claim_list_digest» "region")), σ (.n (val% «child_claim_list_digest» "base")),
            σ (.n (val% «child_claim_list_digest» "limit_g")), σ (.n (val% «child_claim_list_digest» "bigs")),
            σ (.n (val% «child_claim_list_digest» "groups")), σ (.n (val% «child_claim_list_digest» "rest"))]
            [σ (.n (val% «child_claim_list_digest» "d0@2")), σ (.n (val% «child_claim_list_digest» "d1@2"))] := hv2
        rwa [pe, pr, pb, pl, hb, hg, hr, this] at hv2''
      · have hs : (if σ ccC2 = 0 then ccSelM else ccSelA) = ccSelM := by rw [ite_eq_left (hC2.mpr rfl)]
        have := hrk _ _ (by rw [hs]; exact yM) (by rw [hs]; exact yM') (by rw [hs]; exact zM) (by rw [hs]; exact zM')
        have hv2'' : k2.Valid coreProgram rdm [σ (.n (val% «child_claim_list_digest» "entries_ptr")),
            σ (.n (val% «child_claim_list_digest» "region")), σ (.n (val% «child_claim_list_digest» "base")),
            σ (.n (val% «child_claim_list_digest» "limit_g")), σ (.n (val% «child_claim_list_digest» "bigs")),
            σ (.n (val% «child_claim_list_digest» "groups")), σ (.n (val% «child_claim_list_digest» "rest"))]
            [σ (.n (val% «child_claim_list_digest» "d0@1")), σ (.n (val% «child_claim_list_digest» "d1@1"))] := hv2
        rwa [pe, pr, pb, pl, hb, hg, hr, this] at hv2''
    -- the walk's placement
    obtain ⟨-, hpk⟩ := placed_node.mp hpl
    obtain ⟨q1, q2, hq⟩ : ∃ q1 q2, kidPos fs coreProgram.loop p fn_idx% «child_claim_list_digest» (ccBufs n σ)
        ([k1, k2].map (Tree.sz fs coreProgram.loop)) = [q1, q2] :=
      List.length_eq_two.mp (by rw [length_kidPos_kids]; rfl)
    rw [hq] at hpk
    obtain ⟨-, hq2, -⟩ := hpk
    have hW2 := hW k2 q2 hn0 hv2' hwk hp2 hq2
    -- `list_split` reads no memory and loads no token
    have hl1 : k1.accs coreProgram guestTk = [] ∧ ∀ A ∈ k1.plainAddrs coreProgram guestTk, False := by
      cases k1 with
      | phantom => exact hv1'.elim
      | node g σ1 b1 ks1 =>
        obtain rfl : g = fn_idx% «list_split» := hn1'
        have hnil1 := kids_nil_of_atoms ls_find (atomsRet_of ls_ok.1) hv1'
        subst hnil1
        refine ⟨by rw [accs_noTok hv1' h1, Tree.accsKids]; rfl, fun A hA => ?_⟩
        cases has : atomsRet (fn% «list_split»).body with
        | none => rw [has] at ql; cases ql
        | some pr' =>
          obtain ⟨as, vs'⟩ := pr'
          rw [has, Option.map_some, Option.some.injEq] at ql
          have hw1 : walk σ1 (fn% «list_split»).body = .ret ((as.map Stmt.atom).flatMap (flEvs σ1)) vs' := by
            rw [atoms_flEvs, atomsRet_eq has, vp_walk_atoms]
            simp [walk, walk1, Out.seq, Out.pre]
          rcases mem_plainAddrs_node.mp hA with ⟨e, he, hAe⟩ | ⟨k, hk', -⟩
          · rw [Memory.events_node ls_find hw1] at he
            rw [funext h1] at hAe
            obtain ⟨_, _, h⟩ := plain_via (σ := σ1) (X := fun _ => False) (all_atom_sFlat as) ql
              (fun q hq => (List.not_mem_nil hq).elim) e he A hAe
            exact h
          · exact (List.not_mem_nil hk').elim
    have hacc : (Memory.Tree.node fn_idx% «child_claim_list_digest» σ (ccBufs n σ) [k1, k2]).accs coreProgram
        guestTk = k2.accs coreProgram guestTk := by
      rw [accs_noTok hv0 h0, Tree.accsKids, Tree.accsKids, Tree.accsKids, hl1.1]
      simp
    intro A hA
    rcases mem_plainAddrs_node.mp hA with ⟨e, he, hAe⟩ | ⟨k, hk', hAk⟩
    · exact (hown e he A hAe).elim
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hk'
      rcases hk' with rfl | rfl
      · exact (hl1.2 A hAk).elim
      · rcases hW2 A hAk with h | ⟨hd, hnt⟩
        · exact Or.inl h
        · exact Or.inr ⟨dataAddrs_kid (by simp) hd, fun hT' => hnt (by rw [hacc] at hT'; exact hT')⟩

/-- **A child's claim list's tree reads in `R` or off its token cells**: on a child's `n` claims at slots `o j` of
a coverage table at `g^rg` and a claims table at `g^eP` in `R`, their indices or gaps popped (the gaps' slots
increasing). -/
theorem cc_plainIn_walk {n eP rg L : ℕ} (hn : n < 2 ^ 23) {base : E} {mono : Bool} {o : ℕ → ℕ}
    (hinc : mono = true → ∀ j < n, mStart o j ≤ o j) {rdm : Reader} {t : Tree} {rets : List E}
    (hv : t.Valid coreProgram rdm [gen ^ eP, gen ^ rg, base, gen ^ L, gen ^ n] rets) (hH : ccHonest n mono t)
    (hpo : t.pops coreProgram rdm = ccPopsW n (ccHint mono) (if mono then gapPops o 0 n else idxPops o 0 n))
    {fs : FnId → ℕ} {cert : FnId → V → ℕ} {p : ℕ × ℕ} (hpl : t.Placed coreProgram fs cert p) {R : ℕ → Prop}
    (hRc : ∀ j < n, R (rg + o j)) (hRe : ∀ j < n, ∀ c < claimCells, R (eP + claimCells * o j + c)) :
    t.PlainIn coreProgram guestTk R := by
  refine cc_plainIn hn hv hH hpo hpl fun k q hn0 hkv hkH hkp hkq => ?_
  cases mono
  · exact (any_plain anyKinds_guest hn0 hn hkv hkH hkp hRc hRe).plainIn
  · exact mono_plainIn hn0 hn (hinc rfl) hkv hkH hkp hkq hRc hRe

end

end LeanVM.Guest.B1.Digest
