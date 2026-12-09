/-
  LeanVM.Guest.B1.Digest.CcOwn

  `child_claim_list_digest`'s tree owns its walk's token cells: it accesses no token cell of its own, so its walk's
  ownership is its own.
-/

module

public import LeanVM.Guest.B1.Digest.AnyOwn
import LeanVM.Guest.ValRef
import LeanVM.Guest.Value.Bits
import LeanVM.KernelRfl
import LeanVM.Guest.Data.ValNames.child_claim_list_digest

/-!
# A child's claim list owns its records

`child_claim_list_digest` and `list_split` have no token value: the root's token accesses are its walk's
(`child_claim_list_mono` or `child_claim_list_any`, as the hint `child_mono` picks), and its decoration is its walk's.

* `ccd_knode`: `child_claim_list_digest` is `KNode` with no states.
* `cc_own`: a valid placed `child_claim_list_digest` tree of honest shape has `CcOwn` when its walk's tree, valid
  on the walk's arguments, of honest shape, popping the walk's entries and placed, has.
* `childDigestAny_okKO`: `childDigestAny_okK` by a tree with `CcOwn guestTk`.
-/

namespace LeanVM.Guest.B1.Digest

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.EndExec
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Guest.Value LeanVM.Guest.Value.Keccak
open LeanVM.Protocol.Verifier (gen)
open LeanVM.Guest.B1 (Kid KidsDTBR CompleteAtDTBR Returns LowDef)
open LeanVM.Guest.B1.Main (Layout MemL RegionL ccHonest ccHint spliceS)

@[expose] public section

theorem cc_params : (fn% «child_claim_list_digest»).params =
    [.n (val% «child_claim_list_digest» "entries_ptr"), .n (val% «child_claim_list_digest» "region"),
      .n (val% «child_claim_list_digest» "base"), .n (val% «child_claim_list_digest» "limit_g"),
      .n (val% «child_claim_list_digest» "n_g")] := by
  kernel_rfl

/-- **`child_claim_list_digest`'s static facts**: the walk's condition from the hint `mono`, each walk's returned
words copied out. -/
theorem cc_ownOk :
    (atomsIn ccNpre).any (isConstAt (.n 17) 2 0) = true ∧
    (atomsIn ccNpre).any (isAddAt ccC2 (.n (val% «child_claim_list_digest» "mono")) (.n 17)) = true ∧
    (atomsIn ccSelM).any (isCopyAt (.n (val% «child_claim_list_digest» "s2#0")) (.n 11)) = true ∧
    (atomsIn ccSelM).any (isCopyAt (.n (val% «child_claim_list_digest» "s2#0[1]")) (.n 12)) = true ∧
    (atomsIn ccSelM).any (isCopyAt (.n 11) (.n (val% «child_claim_list_digest» "d0@1"))) = true ∧
    (atomsIn ccSelM).any (isCopyAt (.n 12) (.n (val% «child_claim_list_digest» "d1@1"))) = true ∧
    (atomsIn ccSelA).any (isCopyAt (.n (val% «child_claim_list_digest» "s2#0")) (.n 11)) = true ∧
    (atomsIn ccSelA).any (isCopyAt (.n (val% «child_claim_list_digest» "s2#0[1]")) (.n 12)) = true ∧
    (atomsIn ccSelA).any (isCopyAt (.n 11) (.n (val% «child_claim_list_digest» "d0@2"))) = true ∧
    (atomsIn ccSelA).any (isCopyAt (.n 12) (.n (val% «child_claim_list_digest» "d1@2"))) = true := by
  decide +kernel

theorem ccd_not_free : fn_idx% «child_claim_list_digest» ∉ freeFns := by decide +kernel

/-- `child_claim_list_digest`'s count and returned words: data. -/
def ccdKeep : List V :=
  [.n (val% «child_claim_list_digest» "n_g"), .n (val% «child_claim_list_digest» "s2#0"),
    .n (val% «child_claim_list_digest» "s2#0[1]")]

theorem ccdKeep_temps : ∀ v ∈ ccdKeep, v ∉ Stmt.tmpsList (fn% «child_claim_list_digest»).body := by decide +kernel

/-- **`child_claim_list_digest` is `KNode`** with no states, its empty list's digest data. -/
theorem ccd_knode {tk : FnId → V → Bool} (h0 : ∀ v, tk fn_idx% «child_claim_list_digest» v = false) {σ : Val}
    (hD : CdD (ccdKeep.map σ)) : KNode coreProgram tk fn_idx% «child_claim_list_digest» σ (fun _ => zeroState) [] :=
  KNode.of_keep ccd_not_free ccdKeep
    (fun v hv => ⟨h0 v, by simp only [Program.temps, cc_find]; exact ccdKeep_temps v hv⟩)
    CdD hD fun σ' _ _ fn es vs hf hw hes hd _ => by
      rw [cc_find] at hf
      cases hf
      have hw' := hw
      rw [cc_walk, Out.ret.injEq] at hw'
      obtain ⟨-, rfl⟩ := hw'
      exact child_claim_list_digest_keccakExact hw hes fun h1 => hd h1

/-- **A valid placed `child_claim_list_digest` tree of honest shape owns its records** when its walk's does: the
walk's tree on the walk's arguments, returning the list's returns, of honest shape, popping the walk's entries `ws`
and placed, has `CcOwn`. -/
theorem cc_own {tk : FnId → V → Bool} (h0 : ∀ v, tk fn_idx% «child_claim_list_digest» v = false)
    (h1 : ∀ v, tk fn_idx% «list_split» v = false) {n eP rg L : ℕ} (hn : n < 2 ^ 23) {base : E} {mono : Bool}
    {rdm : Reader} {t : Tree} {rets : List E} {ws : List Pop}
    (hv : t.Valid coreProgram rdm [gen ^ eP, gen ^ rg, base, gen ^ L, gen ^ n] rets)
    (hH : ccHonest n mono t) (hpo : t.pops coreProgram rdm = ccPopsW n (ccHint mono) ws)
    {fs : FnId → ℕ} {cert : FnId → V → ℕ} {p : ℕ × ℕ} (hpl : t.Placed coreProgram fs cert p)
    (hW : ∀ (k : Tree) (q : ℕ × ℕ), 0 < n →
      k.Valid coreProgram rdm [gen ^ eP, gen ^ rg, base, gen ^ L, gen ^ bigsOf n, gen ^ groupsOf n,
        gen ^ (n % claimGroup)] rets →
      (if mono then monoHonest n else anyHonest n) k → k.pops coreProgram rdm = ws →
      k.Placed coreProgram fs cert q → CcOwn tk k) :
    CcOwn tk t := by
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
  have hkn := ccd_knode h0 (σ := σ) hQ.2.2
  rw [cc_params] at hp0
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hp0
  obtain ⟨pe, pr, pb, pl, pn⟩ := hp0
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · simp only [ccCallsM, ↓reduceIte] at hk
    obtain rfl : ks = [] := by
      cases ks with
      | nil => rfl
      | cons _ _ => exact hk.elim
    have hacc : (Memory.Tree.node fn_idx% «child_claim_list_digest» σ (ccBufs 0 σ) []).accs coreProgram tk = [] := by
      rw [accs_noTok hv0 h0, Tree.accsKids]; rfl
    refine ⟨by rw [hacc]; trivial, by rw [hacc]; exact fun _ => Or.inl rfl, ?_, tokCover_noTok h0 (by simp)⟩
    rw [hacc]
    exact ⟨fun _ => none, fun _ h => by simp at h, fun H _ => kspec_noTok hv0 h0 hkn (by simp)⟩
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
    -- the run, its pops and its returned words
    rw [Tree.pops_node cc_find (cc_walk σ)] at hpo
    have hfl := ccSel_parts
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, fl0, flM, flA⟩ := hfl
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
    obtain ⟨hwa, hwr, ⟨Hp, hHp, hHk⟩, hwc⟩ := hW k2 q2 hn0 hv2' hwk hp2 hq2
    -- `list_split`
    obtain ⟨hl1, hl2⟩ : k1.accs coreProgram tk = [] ∧ ∀ H : K → KeccakState, ∃ d, ∀ ins outs,
        k1.KSpec coreProgram tk H d ins outs := by
      cases k1 with
      | phantom => exact hv1'.elim
      | node g σ1 b1 ks1 =>
        obtain rfl : g = fn_idx% «list_split» := hn1'
        have hnil := kids_nil_of_atoms ls_find (atomsRet_of ls_ok.1) hv1'
        subst hnil
        refine ⟨by rw [accs_noTok hv1' h1, Tree.accsKids]; rfl, fun H =>
          kspec_noTok hv1' h1 (KNode.of_free tails_not_keccak.2.2) (by simp)⟩
    have hacc : (Memory.Tree.node fn_idx% «child_claim_list_digest» σ (ccBufs n σ) [k1, k2]).accs coreProgram tk =
        k2.accs coreProgram tk := by
      rw [accs_noTok hv0 h0, Tree.accsKids, Tree.accsKids, Tree.accsKids, hl1]
      simp
    refine ⟨by rw [hacc]; exact hwa, by rw [hacc]; exact hwr,
      ⟨Hp, by rw [hacc]; exact hHp, fun H hH => kspec_noTok hv0 h0 hkn fun k hk => ?_⟩,
      tokCover_noTok h0 fun k hk => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    · rcases hk with rfl | rfl
      · exact hl2 H
      · exact hHk H hH
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl
      · exact cover_of_tokOwn (tokOwn_of_nil hl1)
      · exact hwc

/-- **`child_claim_list_digest` complete on the walk by hinted indices, owning its records** (`CcOwn`), its last
claims' `KECCAK`s exact given their tokens. -/
theorem childDigestAny_okKO (fs : FnId → ℕ) (cert : FnId → V → ℕ) {κ : ℕ} {Lin : Layout} {eP rg L n : ℕ}
    {base : E} {o : ℕ → ℕ} {cells : List E} {SB : FnId → ℕ} (hκ : 23 ≤ κ) (hn : n < 2 ^ 23)
    (hl : cells.length = claimCells * n) (hL : L < 2 ^ 23)
    (hmem : ∀ rd, MemL rd Lin → ChildMem rd rg eP L n o cells (fun j => base * gen ^ j))
    (hR2 : ∀ j < n, RegionL Lin (rg + o j))
    (hR3 : ∀ j < n, ∀ c < claimCells, RegionL Lin (eP + claimCells * o j + c))
    (hLS : TotalLe coreProgram fs fn_idx% «list_split» (fun _ => SB fn_idx% «list_split»)) (d0 d1 : E)
    (hd : [d0, d1] = digestCells (keccak256 (cellsBytes cells))) :
    CompleteAtDTBR fs cert κ fn_idx% «child_claim_list_digest» Lin [gen ^ eP, gen ^ rg, base, gen ^ L, gen ^ n]
      (Returns [d0, d1])
      (fun rd t => ((ccHonest n false t ∧ t.pops coreProgram rd = ccPopsW n (ccHint false) (idxPops o 0 n)) ∧
        AnyLastAll (clPre n cells) t) ∧ CcOwn guestTk t)
      (ccBM fs SB false n) :=
  completeAtDTBR_and_placed (childDigestAny_okK fs cert hκ hn hl hL hmem hR2 hR3 hLS d0 d1 hd)
    fun rd _ hLin t rets Lout _ ho hv hpl hT => by
      obtain ⟨rfl, -⟩ := ho
      exact cc_own anyKinds_guest.1 anyKinds_guest.2.1 hn hv hT.1.1 hT.1.2 hpl
        fun k q hn0 hkv hkH hkp hkq => (any_listOwn anyKinds_guest hn0 hn hl (hmem rd hLin) hd hkv hkH hkp hkq).cc

end

end LeanVM.Guest.B1.Digest
