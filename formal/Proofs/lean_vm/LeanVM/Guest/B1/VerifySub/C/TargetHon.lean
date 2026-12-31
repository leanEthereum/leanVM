/-
  LeanVM.Guest.B1.VerifySub.C.TargetHon

  On an honest child, the stacked opening's target `verify_sub` computes on the oracle `vsWo 0` is the child's.
-/

module

public import LeanVM.Guest.B1.VerifySub.C.SlotsHon
public import LeanVM.Guest.B1.VerifySub.C.SpongeHon
import LeanVM.Guest.B1.VerifySub.C.Body
import LeanVM.Guest.B1.VerifySub.H.Facts
import LeanVM.Guest.B1.VerifySub.H.Vt
import LeanVM.Guest.B1.VerifySub.H.Runs
import LeanVM.Guest.B1.VerifySub.H.Claims
import LeanVM.Guest.B1.VerifySub.Lam
import LeanVM.Guest.B1.VerifySub.Ctab
import LeanVM.Guest.B1.VerifySub.Lanes
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«verify_sub»
import LeanVM.Guest.LitRef

/-!
# The target, honestly

`vs_lamHolds`: the batching's statements (`vsLamT`) hold on the honest valuation when its loads read words
(the claims' values where `vsClaimAt` puts them). `vs_targetHon`: on the oracle `vsWo 0` at the slots
`honQ`, with the own buffers `S.ownW` in memory, the batching's target (`batch_target`) is `S.target`:
`claim_pool` holds the bus's and the public input's claims' values (`VtHonest.poolW`), `col_eval_words` the
tables' evaluations (the tables' segment's last words), the stream the out-of-domain value, and
`ring_switch_target` returns the ring switch's target.
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Node LeanVM.Core.Memory LeanVM.Guest.Memory LeanVM.Guest.B1.Fwd
open LeanVM.Guest.B1.Main (MemL)

@[expose] public section

/-- The words `o .. o + m` of a read buffer are read from its pointer times `g^o`. -/
theorem vs_readsSlice {rd : Reader} {p : E} {xs : List E} (h : ReadsAt rd p xs) (o m : ℕ)
    (hm : o + m ≤ xs.length) : ReadsAt rd (p * gen ^ o) ((xs.drop o).take m) := fun k hk ↦ by
  simp only [List.length_take, List.length_drop] at hk
  rw [loadHolds_mul_gen_pow, List.getElem_take, List.getElem_drop]
  exact h _ (by omega)

section
variable {rd : Reader} {w : ℕ → E} {args : List E}

local notation "ς" => vsσ rd w args

/-- **A list of the body's statements holds** when each is `sp_holdsAuto`'s or a fresh load of a defined
word. -/
theorem vs_holdsLd {C : CallRel} (hl : args.length = 6) (hb : ∀ v ∈ vsKecBase, (ς (.n v)).limb 2 = 0)
    {kret : List E → Prop} :
    ∀ (l : List Stmt), (∀ s ∈ l, s ∈ vsCPre) →
      (∀ s ∈ l, spAutoB s = true ∨ ∃ d p off v, s = .atom (.load d p off) ∧ Atom.load d p off ∉ vsSL ∧
        LoadHolds rd (ς p) off v) →
      ∀ {next : Prop}, next → Stmt.HoldsList C rd ς l next kret
  | [], _, _, _, hn => hn
  | s :: l, hm, ha, _, hn => by
    rw [holds_cons1]
    have ih := vs_holdsLd (C := C) (kret := kret) hl hb l (fun s hs ↦ hm s (List.mem_cons_of_mem _ hs))
      (fun s hs ↦ ha s (List.mem_cons_of_mem _ hs)) hn
    rcases ha s List.mem_cons_self with h | ⟨d, p, off, v, rfl, hS, hv⟩
    · exact sp_holdsAuto hl hb [s] (fun t ht ↦ by rw [List.mem_singleton.1 ht]; exact hm s List.mem_cons_self)
        (by simp [h]) ih
    · exact holds_atom1.2 ⟨vs_ld_new (vs_goodS hl (hm _ List.mem_cons_self)) hS hv, ih⟩

/-- The batching's statements other than its steps. -/
theorem vsLamT_auto : ∀ t ∈ (permA (vsZeroRate ++ vRun 839 5) (vRun 1363 13) 8 :: challengeT (.n 1363) (.n 1364) 1376) ++
    [vsMul lit% (vsPw vsBatched + 1) lit% (vsPw vsBatched) 365, vsAdd (val% «verify_sub» "batch_target") lit% (vsTg vsBatched) lit% (vsPw vsBatched + 1)], spAutoB t = true := by decide +kernel

/-- **The batching's statements hold** on the honest valuation whose claims' words are read. -/
theorem vs_lamHolds (hl : args.length = 6) (hb : ∀ v ∈ vsKecBase, (ς (.n v)).limb 2 = 0)
    {sc : List ColumnClaim} (hcl : sc.length = lit% Tables.nClaims)
    (hpool : ReadsAt rd (ς (.n (val% «verify_sub» "claim_pool"))) ((sc.take 5).map (·.value)))
    (hcew : ReadsAt rd (ς (.n (val% «verify_sub» "col_eval_words"))) (((sc.drop 5).take lit% Tables.nColEvals).map (·.value)))
    (hpi : ReadsAt rd (ς (.n (val% «verify_sub» "claim_pool")) * gen ^ lit% Tables.nPooled) ((sc.drop lit% Tables.nPooled).map (·.value))) :
    Stmt.HoldsList (fun _ _ _ ↦ True) rd ς vsLamT True (fun _ ↦ True) := by
  refine vs_holdsLd hl hb vsLamT vsLamT_mem (fun s hs ↦ ?_) trivial
  have hs' : s ∈ (permA (vsZeroRate ++ vRun 839 5) (vRun 1363 13) 8 :: challengeT (.n (val% «verify_sub» "nxt[0]@24")) (.n (val% «verify_sub» "nxt[1]@24")) 1376) ++
      [vsMul lit% (vsPw vsBatched + 1) lit% (vsPw vsBatched) 365, vsAdd (val% «verify_sub» "batch_target") lit% (vsTg vsBatched) lit% (vsPw vsBatched + 1)] ∨ ∃ i < vsBatched, s ∈ vsLamStep i := by
    rw [vsLamT, List.mem_append, List.mem_append] at hs
    rcases hs with (h | h) | h
    · exact Or.inl (List.mem_append_left _ h)
    · obtain ⟨i, hi, h⟩ := List.mem_flatMap.1 h
      exact Or.inr ⟨i, List.mem_range.1 hi, h⟩
    · exact Or.inl (List.mem_append_right _ h)
  rcases hs' with h | ⟨i, hi, hs⟩
  · exact Or.inl (vsLamT_auto s h)
  · have hbatched : vsBatched = lit% vsBatched := vsBatched_eq
    have hp : vsPw i < 1380 + 4 * i := by unfold vsPw; split <;> omega
    simp only [vsLamStep, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · exact Or.inr ⟨_, _, _, _, rfl, vs_freshMem (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩))))))),
        claim_load hcl hpool hcew hpi (vsKept i) (by rw [vsKept_eq]; split <;> omega)⟩
    · exact Or.inl (by simp [spAutoB, vsMul, needsSide, hp, show 1379 + 4 * i < 1380 + 4 * i by omega])
    · exact Or.inl rfl
    · exact Or.inl (by simp [spAutoB, vsMul, needsSide, show vsPw i < 1382 + 4 * i by omega,
        show 1378 < 1382 + 4 * i by omega])

end

set_option maxRecDepth 100000 in
/-- **The batching's target on an honest child** is the child's stacked opening's target. -/
theorem vs_targetHon {bytecode : List K} (hbl : bytecode.length = 2 ^ 23) {iv : Digest256} {c : Child}
    (S : ChildSegs bytecode iv c) (hs3 : S.s3.state = S.busEnd) {bs : List ℕ} {sqE : ℕ} {ra : ℕ × ℕ × ℕ}
    {outs : List (List E × Main.Layout)} (ho : OutsOk (kidsAt (S.kids bs sqE ra (S.honQ bs sqE ra)) [] outs) outs)
    (hlen : outs.length = 14) {rd : Reader}
    (hLo : MemL rd (outsL (kidsAt (S.kids bs sqE ra (S.honQ bs sqE ra)) [] outs) outs))
    (hown : ∀ i < 17, ReadsAt rd (ptr (bs.getD i 0)) (S.ownW.getD i [])) {args : List E} (hl : args.length = 6)
    (hpi : (args.getD 0 0, args.getD 1 0) = digestHalves (statementDigest iv c.statement))
    (hiv : (args.getD 2 0, args.getD 3 0) = digestHalves iv) :
    vsσ rd (vsWo 0 bs ra outs) args (.n (val% «verify_sub» "batch_target")) = S.target := by
  have F := S.vsSigFacts hbl
  -- the tables' segment: the claims' values are the bus's, the tables' evaluations and the public input's
  obtain ⟨hOk, hxsT, -, hlT⟩ := S.H_run (S.s4_pend hbl)
  have hNW : Tables.vtNW = lit% Tables.nColEvals := by decide +kernel
  have hCE : Tables.nColEvals = lit% Tables.nColEvals := by decide +kernel
  have hx5 : S.H.xs5.length = 5 := hOk.hx5
  have hpc : S.H.pcW.length = 3 := by simp [Tables.VtHonest.pcW]
  have hevl : (S.xsT.drop (6 + 3 * S.nT)).length = lit% Tables.nColEvals := by rw [List.length_drop, hlT, hNW]; omega
  have hval : S.claims.map (·.value) = S.H.xs5 ++ S.xsT.drop (6 + 3 * S.nT) ++ S.H.pcW := by
    have e := Tables.VtHonest.vtH_values hOk
    rwa [show S.H.evsT.flatten = S.xsT.drop (6 + 3 * S.nT) from
      Tables.chunks_flatten _ _ (by rw [hevl]; exact hNW.symm)] at e
  have hcl : S.claims.length = lit% Tables.nClaims := by
    have := congrArg List.length hval
    simp only [List.length_map, List.length_append, hx5, hevl, hpc] at this
    omega
  -- `claim_pool`
  have hP : ReadsAt rd (ptr (bs.getD 0 0)) (S.H.xs5 ++ List.replicate Tables.nColEvals 0 ++ S.H.pcW) :=
    hown 0 (by norm_num)
  have hPl : (S.H.xs5 ++ List.replicate Tables.nColEvals 0 ++ S.H.pcW).length = lit% Tables.nClaims := by
    simp [hx5, hpc, hCE]
  have hfront : (S.H.xs5 ++ S.xsT.drop (6 + 3 * S.nT)).length = lit% Tables.nPooled := by simp [hx5, hevl]
  have hfront' : (S.H.xs5 ++ List.replicate Tables.nColEvals 0).length = lit% Tables.nPooled := by simp [hx5, hCE]
  have e6 : vsσ rd (vsWo 0 bs ra outs) args (.n 6) = ptr (bs.getD 0 0) := by
    rw [vs_w hl (a := 6) (by decide)]; exact vsWo_alloc _ _ _ _ (i := 0) (a := 6) (by norm_num) rfl
  have hpool : ReadsAt rd (vsσ rd (vsWo 0 bs ra outs) args (.n 6)) ((S.claims.take 5).map (·.value)) := by
    rw [e6, List.map_take, hval, List.append_assoc, List.take_left' hx5]
    have h := vs_readsSlice hP 0 5 (by omega)
    rwa [pow_zero, mul_one, List.drop_zero, List.append_assoc, List.take_left' hx5] at h
  have hpi' : ReadsAt rd (vsσ rd (vsWo 0 bs ra outs) args (.n 6) * gen ^ lit% Tables.nPooled)
      ((S.claims.drop lit% Tables.nPooled).map (·.value)) := by
    rw [e6, List.map_drop, hval, List.drop_left' hfront]
    have h := vs_readsSlice hP lit% Tables.nPooled 3 (by omega)
    rwa [List.drop_left' hfront', List.take_of_length_le (i := 3) (l := S.H.pcW) (by omega)] at h
  -- `col_eval_words`: the tables' segment's last words in the stream buffer
  have hwl : S.H.words.length = S.xsT.length := by rw [← hxsT]
  have hcew : S.H.cewAt + Tables.nColEvals = S.xsT.length := by
    show 6 + 3 * S.nT + Tables.nColEvals = _
    rw [hlT, hCE, hNW]
  have e570 : vsσ rd (vsWo 0 bs ra outs) args (.n 570) = ptr (S.cE bs) := by
    rw [vs_w hl (a := 570) (by decide), vsWo_ret (rd := rd) hl 0 bs ra outs (j := 7) (k := 5) (a := 570)
      (by norm_num) (by decide) rfl]
    exact (vs_slotRets S ho hlen hwl hcew).2.2.2
  have hS : ReadsAt rd (ptr (bs.getD 1 0)) (vsStreamW (Coverage.childStream bytecode iv c)) := hown 1 (by norm_num)
  obtain ⟨A, R, hsw, hAl⟩ : ∃ A R, vsStreamW (Coverage.childStream bytecode iv c) = A ++ (S.xsT ++ R) ∧
      A.length = 11 + S.xsG.length := by
    refine ⟨sizeWords S.logMem S.rowsN S.rate ++ [S.x0, S.x1] ++ S.xsO ++ S.xsB ++ S.xsG,
      S.xsK ++ S.xsR ++ S.xsW ++
        List.replicate (Coverage.childStreamCap - (Coverage.childStream bytecode iv c).length) 0, ?_, ?_⟩
    · conv_lhs => rw [vsStreamW]; arg 1; rw [S.hstream]
      simp only [List.append_assoc]
    · have := F.hxsO; have := F.hxsB; have := S.sizeWords_length
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega
  have hev : ((A ++ (S.xsT ++ R)).drop (11 + S.xsG.length + (6 + 3 * S.nT))).take lit% Tables.nColEvals =
      S.xsT.drop (6 + 3 * S.nT) := by
    rw [← hAl, List.drop_append, List.drop_eq_nil_of_le (as := A) (Nat.le_add_right _ _), List.nil_append,
      Nat.add_sub_cancel_left, List.drop_append_of_le_length (i := 6 + 3 * S.nT) (l₁ := S.xsT) (by omega),
      List.take_left' hevl]
  have hcE : S.cE bs = bs.getD 1 0 + (11 + S.xsG.length + (6 + 3 * S.nT)) := by
    have e : S.cE bs = bs.getD 1 0 + 11 + S.xsG.length + S.xsT.length - Tables.nColEvals := rfl
    rw [e, hlT, hCE, hNW]
    omega
  have hcew' : ReadsAt rd (vsσ rd (vsWo 0 bs ra outs) args (.n 570))
      (((S.claims.drop 5).take lit% Tables.nColEvals).map (·.value)) := by
    rw [e570, List.map_take, List.map_drop, hval, List.append_assoc, List.drop_left' hx5, List.take_left' hevl, hcE,
      ptr_add]
    have h := vs_readsSlice hS (11 + S.xsG.length + (6 + 3 * S.nT)) lit% Tables.nColEvals (by
      rw [hsw]; simp only [List.length_append]; omega)
    rwa [hsw, hev] at h
  -- the sponge: `λ`, the out-of-domain value and the run `839` the batching's permutation reads
  have H := vs_spongeIn S ho hlen hLo hS hl hpi hiv hs3
  have Ch := vs_chain H
  have e365 : vsσ rd (vsWo 0 bs ra outs) args (.n 365) = S.oodV := by
    rw [show (365 : ℕ) = vsWv 10 from rfl, sp_word H (by omega), show (10 : ℕ) = 8 + 2 from rfl,
      sp_head8 2 (by omega)]
    rfl
  obtain ⟨-, -, htg, -⟩ := vsLamT_holds (sp_padRun H) (sp_maps H).2.2 hcl hpool hcew' hpi' e365
    (vs_lamHolds hl (sp_base H) hcl hpool hcew' hpi')
  have e1378 : vsσ rd (vsWo 0 bs ra outs) args (.n 1378) = S.lam := Ch.lamCh
  -- `ring_switch_target`'s result
  have e11 : kidAt (S.kids bs sqE ra (S.honQ bs sqE ra)) [] outs 11 =
      ⟨fn_idx% «ring_switch_target», true, [ptr (vb bs 12), ptr (vb bs 15)],
        [(vb bs 12, S.kc.2.2), (vb bs 15, S.rchs)], fun rets _ ↦ rets = [S.rs.1]⟩ := by
    rw [vs_kidAt_take]; rfl
  have h11 : (outs.getD 11 ([], [])).1 = [S.rs.1] := by
    have h := vs_outAt S ho hlen (j := 11) (by norm_num) (by rw [e11]); rw [e11] at h; exact h
  have e1362 : vsσ rd (vsWo 0 bs ra outs) args (.n 1362) = S.rs.1 := by
    rw [vs_w hl (a := 1362) (by decide), vsWo_ret (rd := rd) hl 0 bs ra outs (j := 11) (k := 0) (a := 1362)
      (by norm_num) (by decide) rfl, h11, List.getD_cons_zero]
  -- the stacked opening's claims: the ring switch's, the kept claims, the out-of-domain one
  have hcol : S.claims.map (·.column) = Tables.claimColumns := Tables.VtHonest.vtH_columns hOk S.hrowsL
  have hnl := filter_notLanes_eq hcol
  show _ = batchTarget (stackClaims S.layout S.kc.1 S.rs.1 S.rs.2 S.ood) S.lam
  rw [htg, e1378, e1362, batchTarget, S.hkc1, hnl, S.ood_inv.2.1]
  have hcl8 : (stackClaims S.layout (S.claims.take lit% Tables.virtAt ++ S.claims.drop lit% Tables.virtEnd) S.rs.1 S.rs.2
      (fun x ↦ eqEval S.oodZ x, S.oodV)).length = lit% (vsBatched + 2) := by
    simp [stackClaims, hcl]
  rw [hcl8]
  simp only [stackClaims, ringSwitchClaim, ColumnClaim.stackClaim, List.map_cons, List.map_append, List.map_map,
    Function.comp_def, List.map_nil, List.cons_append, List.append_assoc]

end
end LeanVM.Guest.B1.VerifySub
