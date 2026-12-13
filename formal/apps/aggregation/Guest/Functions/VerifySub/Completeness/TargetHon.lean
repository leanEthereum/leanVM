/-
  Guest.Functions.VerifySub.Completeness.TargetHon

  On an honest child, the stacked opening's target `verify_sub` computes on the oracle `vsWo S.kw` is the child's.
-/

module

public import Guest.Functions.VerifySub.Completeness.SlotsHon
public import Guest.Functions.VerifySub.Completeness.SpongeHon
import Guest.Functions.VerifySub.Completeness.Body
import Guest.Functions.VerifySub.Honest.Facts
import Guest.Functions.VerifySub.Honest.Vt
import Guest.Functions.VerifySub.Honest.Runs
import Guest.Functions.VerifySub.Honest.Claims
import Guest.Functions.VerifySub.Lam
import Guest.Functions.VerifySub.Ctab
import Guest.Functions.VerifySub.Lanes

/-!
# The target, honestly

`vs_lamHolds`: the batching's statements (`vsLamT`) hold on the honest valuation when its loads read words
(the claims' values where `vsClaimAt` puts them, the out-of-domain value). `vs_targetHon`: on the oracle
`vsWo S.kw` at the slots `honQ`, with the own buffers `S.ownW` in memory, the batching's target (`.n 2042`) is
`S.target`: `claim_pool` holds the bus's and the public input's claims' values (`VtHonest.poolW`),
`col_eval_words` the tables' evaluations (the tables' segment's last words), `ood_value` the out-of-domain
value, and `ring_switch_target` returns the ring switch's target.
-/

namespace LeanVM.Guest.Functions.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Functions
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Node LeanVM.Guest.Memory LeanVM.Guest.Functions.ForwardEval
open LeanVM.Guest.Functions.Main (MemL)
open Common.KeccakHash Common.Transcript Iop
open Common Common.Parameters

@[expose] public section

/-- The words `o .. o + m` of a read buffer are read from its pointer times `g^o`. -/
theorem vs_readsSlice {rd : Reader} {p : E} {xs : List E} (h : ReadsAt rd p xs) (o m : ℕ)
    (hm : o + m ≤ xs.length) : ReadsAt rd (p * gen ^ o) ((xs.drop o).take m) := fun k hk ↦ by
  simp only [List.length_take, List.length_drop] at hk
  rw [loadHolds_mul_gen_pow, List.getElem_take, List.getElem_drop]
  exact h _ (by omega)

/-- **A list of the body's statements holds** when each is `sp_holdsAuto`'s or a fresh load of a defined
word. -/
theorem vs_holdsLd {C : CallRel} {rd : Reader} {w : ℕ → E} {σ : Val} (h89 : σ (.n 8) = 0 ∧ σ (.n 9) = 0)
    {kret : List E → Prop} :
    ∀ (l : List Stmt), (∀ s ∈ l, GoodS rd vsSL w σ s) →
      (∀ s ∈ l, spAutoB s = true ∨ ∃ d p off v, s = .atom (.load d p off) ∧ Atom.load d p off ∉ vsSL ∧
        LoadHolds rd (σ p) off v) →
      ∀ {next : Prop}, next → Stmt.HoldsList C rd σ l next kret
  | [], _, _, _, hn => hn
  | s :: l, hg, ha, _, hn => by
    rw [holds_cons1]
    have ih := vs_holdsLd (C := C) (kret := kret) h89 l (fun s hs ↦ hg s (List.mem_cons_of_mem _ hs))
      (fun s hs ↦ ha s (List.mem_cons_of_mem _ hs)) hn
    rcases ha s List.mem_cons_self with h | ⟨d, p, off, v, rfl, hS, hv⟩
    · exact sp_holdsAuto h89 [s] (fun t ht ↦ by rw [List.mem_singleton.1 ht]; exact hg s List.mem_cons_self)
        (by simp [h]) ih
    · exact holds_atom1.2 ⟨vs_ld_new (hg _ List.mem_cons_self) hS hv, ih⟩

section
variable {rd : Reader} {w : ℕ → E} {args : List E}

local notation "ς" => vsσ rd w args

/-- **The batching's statements hold** on the honest valuation whose claims' words and out-of-domain value
are read. -/
theorem vs_lamHolds (hl : args.length = 6) {sc : List ColumnClaim} (hcl : sc.length = 195)
    (hpool : ReadsAt rd (ς (.n 6)) ((sc.take 4).map (·.value)))
    (hcew : ReadsAt rd (ς (.n 652)) (((sc.drop 4).take 189).map (·.value)))
    (hpi : ReadsAt rd (ς (.n 6) * gen ^ 193) ((sc.drop 193).map (·.value)))
    {v : E} (hv : ReadsAt rd (ς (.n 372)) [v]) :
    Stmt.HoldsList (fun _ _ _ ↦ True) rd ς vsLamT True (fun _ ↦ True) := by
  refine vs_holdsLd (vs_zero hl) vsLamT (vsLamT_good hl) (fun s hs ↦ ?_) trivial
  simp only [vsLamT, List.mem_append, List.mem_cons, List.mem_flatMap, List.mem_range, List.not_mem_nil,
    or_false] at hs
  rcases hs with (rfl | ⟨i, hi, hs⟩) | rfl | rfl | rfl
  · exact Or.inl (by decide +kernel)
  · have hb : vsBatched = 139 := vsBatched_eq
    have hp : vsPw i < 1485 + 4 * i := by unfold vsPw; split <;> omega
    simp only [vsLamStep, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · exact Or.inr ⟨_, _, _, _, rfl, vs_freshMem (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩))))))))),
        claim_load hcl hpool hcew hpi (vsKept i) (by rw [vsKept_eq]; split <;> omega)⟩
    · exact Or.inl (by simp [spAutoB, vsMul, needsSide, hp, show 1484 + 4 * i < 1485 + 4 * i by omega])
    · exact Or.inl rfl
    · exact Or.inl (by simp [spAutoB, vsMul, needsSide, show vsPw i < 1487 + 4 * i by omega,
        show 1471 < 1487 + 4 * i by omega])
  · exact Or.inr ⟨_, _, _, _, rfl,
      vs_freshMem (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (List.mem_singleton_self _)))))))),
      hv 0 (by simp)⟩
  · exact Or.inl (by decide +kernel)
  · exact Or.inl rfl

end

set_option maxRecDepth 100000 in
/-- **The batching's target on an honest child** is the child's stacked opening's target. -/
theorem vs_targetHon {bytecode : List K} (hbl : bytecode.length = 2 ^ 23) {iv : Digest256} {c : Child}
    (S : ChildSegs bytecode iv c) (hs3 : S.s3.state = S.busEnd) {bs : List ℕ} {sqE : ℕ} {ra : ℕ × ℕ × ℕ}
    {outs : List (List E × Main.Layout)} (ho : OutsOk (kidsAt (S.kids bs sqE ra (S.honQ bs sqE ra)) [] outs) outs)
    (hlen : outs.length = 16) {rd : Reader}
    (hLo : MemL rd (outsL (kidsAt (S.kids bs sqE ra (S.honQ bs sqE ra)) [] outs) outs))
    (hown : ∀ i < 18, ReadsAt rd (ptr (bs.getD i 0)) (S.ownW.getD i [])) {args : List E} (hl : args.length = 6)
    (hpi : (args.getD 0 0, args.getD 1 0) = digestHalves (statementDigest iv c.statement))
    (hiv : (args.getD 2 0, args.getD 3 0) = digestHalves iv) :
    vsσ rd (vsWo S.kw bs ra outs) args (.n 2042) = S.target := by
  have F := S.vsSigFacts hbl
  -- the tables' segment: the claims' values are the bus's, the tables' evaluations and the public input's
  obtain ⟨hOk, hxsT, -, hlT⟩ := S.H_run (S.s4_pend hbl)
  have hNW : Tables.vtNW = 189 := by decide +kernel
  have hCE : Tables.nColEvals = 189 := by decide +kernel
  have hx4 : S.H.xs4.length = 4 := hOk.hx4
  have hpc : S.H.pcW.length = 2 := by simp [Tables.VtHonest.pcW]
  have hevl : (S.xsT.drop (14 + 3 * S.nT)).length = 189 := by rw [List.length_drop, hlT, hNW]; omega
  have hval : S.claims.map (·.value) = S.H.xs4 ++ S.xsT.drop (14 + 3 * S.nT) ++ S.H.pcW := by
    have e := Tables.VtHonest.vtH_values hOk
    rwa [show S.H.evsT.flatten = S.xsT.drop (14 + 3 * S.nT) from
      Tables.chunks_flatten _ _ (by rw [hevl]; exact hNW.symm)] at e
  have hcl : S.claims.length = 195 := by
    have := congrArg List.length hval
    simp only [List.length_map, List.length_append, hx4, hevl, hpc] at this
    omega
  -- `claim_pool`
  have hP : ReadsAt rd (ptr (bs.getD 0 0)) (S.H.xs4 ++ List.replicate Tables.nColEvals 0 ++ S.H.pcW) :=
    hown 0 (by norm_num)
  have hPl : (S.H.xs4 ++ List.replicate Tables.nColEvals 0 ++ S.H.pcW).length = 195 := by
    simp [hx4, hpc, hCE]
  have h193 : (S.H.xs4 ++ S.xsT.drop (14 + 3 * S.nT)).length = 193 := by simp [hx4, hevl]
  have h193' : (S.H.xs4 ++ List.replicate Tables.nColEvals 0).length = 193 := by simp [hx4, hCE]
  have e6 : vsσ rd (vsWo S.kw bs ra outs) args (.n 6) = ptr (bs.getD 0 0) := by
    rw [vs_w hl (a := 6) (by decide)]; exact vsWo_alloc _ _ _ _ (i := 0) (a := 6) (by norm_num) rfl
  have hpool : ReadsAt rd (vsσ rd (vsWo S.kw bs ra outs) args (.n 6)) ((S.claims.take 4).map (·.value)) := by
    rw [e6, List.map_take, hval, List.append_assoc, List.take_left' hx4]
    have h := vs_readsSlice hP 0 4 (by omega)
    rwa [pow_zero, mul_one, List.drop_zero, List.append_assoc, List.take_left' hx4] at h
  have hpi' : ReadsAt rd (vsσ rd (vsWo S.kw bs ra outs) args (.n 6) * gen ^ 193)
      ((S.claims.drop 193).map (·.value)) := by
    rw [e6, List.map_drop, hval, List.drop_left' h193]
    have h := vs_readsSlice hP 193 2 (by omega)
    rwa [List.drop_left' h193', List.take_of_length_le (i := 2) (l := S.H.pcW) (by omega)] at h
  -- `col_eval_words`: the tables' segment's last words in the stream buffer
  have hwl : S.H.words.length = S.xsT.length := by rw [← hxsT]
  have hcew : S.H.cewAt + Tables.nColEvals = S.xsT.length := by
    show 14 + 3 * S.nT + Tables.nColEvals = _
    rw [hlT, hCE, hNW]
  have e652 : vsσ rd (vsWo S.kw bs ra outs) args (.n 652) = ptr (S.cE bs) := by
    rw [vs_w hl (a := 652) (by decide), vsWo_ret (rd := rd) hl S.kw bs ra outs (j := 9) (k := 5) (a := 652)
      (by norm_num) (by decide) rfl]
    exact (vs_slotRets S ho hlen hwl hcew).2.2.2
  have hS : ReadsAt rd (ptr (bs.getD 1 0)) (vsStreamW (Coverage.childStream bytecode iv c)) := hown 1 (by norm_num)
  obtain ⟨A, R, hsw, hAl⟩ : ∃ A R, vsStreamW (Coverage.childStream bytecode iv c) = A ++ (S.xsT ++ R) ∧
      A.length = 13 + S.xsG.length := by
    refine ⟨sizeWords S.logMem S.rowsN S.rate ++ [S.x0, S.x1] ++ S.xsO ++ S.xsB ++ S.xsG,
      S.xsK ++ S.xsR ++ S.xsW ++
        List.replicate (Coverage.childStreamCap - (Coverage.childStream bytecode iv c).length) 0, ?_, ?_⟩
    · conv_lhs => rw [vsStreamW]; arg 1; rw [S.hstream]
      simp only [List.append_assoc]
    · have := F.hxsO; have := F.hxsB; have := S.sizeWords_length
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega
  have hev : ((A ++ (S.xsT ++ R)).drop (13 + S.xsG.length + (14 + 3 * S.nT))).take 189 =
      S.xsT.drop (14 + 3 * S.nT) := by
    rw [← hAl, List.drop_append, List.drop_eq_nil_of_le (as := A) (Nat.le_add_right _ _), List.nil_append,
      Nat.add_sub_cancel_left, List.drop_append_of_le_length (i := 14 + 3 * S.nT) (l₁ := S.xsT) (by omega),
      List.take_left' hevl]
  have hcE : S.cE bs = bs.getD 1 0 + (13 + S.xsG.length + (14 + 3 * S.nT)) := by
    have e : S.cE bs = bs.getD 1 0 + 13 + S.xsG.length + S.xsT.length - Tables.nColEvals := rfl
    rw [e, hlT, hCE, hNW]
    omega
  have hcew' : ReadsAt rd (vsσ rd (vsWo S.kw bs ra outs) args (.n 652))
      (((S.claims.drop 4).take 189).map (·.value)) := by
    rw [e652, List.map_take, List.map_drop, hval, List.append_assoc, List.drop_left' hx4, List.take_left' hevl, hcE,
      vs_ptr_add]
    have h := vs_readsSlice hS (13 + S.xsG.length + (14 + 3 * S.nT)) 189 (by
      rw [hsw]; simp only [List.length_append]; omega)
    rwa [hsw, hev] at h
  -- `ood_value`
  have hv : ReadsAt rd (vsσ rd (vsWo S.kw bs ra outs) args (.n 372)) [S.oodV] := by
    rw [vs_w hl (a := 372) (by decide), vsWo_alloc _ _ _ _ (i := 7) (a := 372) (by norm_num) rfl]
    exact hown 7 (by norm_num)
  -- the sponge: `λ`, and the run `942` the batching's permutation reads
  have H := vs_spongeIn hbl S ho hlen hLo hS hl hpi hiv hs3
  have Ch := vs_chain H
  have hM := vsMapsT_good (rd := rd) (w := vsWo S.kw bs ra outs) hl
  obtain ⟨hr15, -, -⟩ := maps_loop (C := fun _ _ _ ↦ True) (rd := rd) (kret := fun _ ↦ True)
    (sp_padRun hl) (sp_ringRun H) 15 (nx := True) (sp_holdsAuto (vs_zero hl) _
      (fun s hs ↦ hM s (List.mem_append_left _ (List.mem_append_right _ hs))) (by decide +kernel) trivial)
  rw [show vsMapPrev 15 = 942 from rfl] at hr15
  obtain ⟨-, -, htg, -⟩ := vsLamT_holds (sp_padRun hl) hr15 hcl hpool hcew' hpi' hv
    (vs_lamHolds hl hcl hpool hcew' hpi' hv)
  have e1471 : vsσ rd (vsWo S.kw bs ra outs) args (.n 1471) = S.lam := by
    show _ = challengeOf S.s7.perm
    have := congrArg (·.getD 0 0) Ch.lam
    simpa [cellsList, cellsOfState_zero] using this
  -- `ring_switch_target`'s result
  have e13 : kidAt (S.kids bs sqE ra (S.honQ bs sqE ra)) [] outs 13 =
      ⟨fn_idx% «ring_switch_target», true, [ptr (vb bs 13), ptr (vb bs 16)],
        [(vb bs 13, S.kc.2.2), (vb bs 16, S.rchs)], fun rets _ ↦ rets = [S.rs.1]⟩ := by
    rw [vs_kidAt_take]; rfl
  have h13 : (outs.getD 13 ([], [])).1 = [S.rs.1] := by
    have h := vs_outAt S ho hlen (j := 13) (by norm_num) (by rw [e13]); rw [e13] at h; exact h
  have e1470 : vsσ rd (vsWo S.kw bs ra outs) args (.n 1470) = S.rs.1 := by
    rw [vs_w hl (a := 1470) (by decide), vsWo_ret (rd := rd) hl S.kw bs ra outs (j := 13) (k := 0) (a := 1470)
      (by norm_num) (by decide) rfl, h13, List.getD_cons_zero]
  -- the stacked opening's claims: the ring switch's, the kept claims, the out-of-domain one
  have hcol : S.claims.map (·.column) = Tables.claimColumns := Tables.VtHonest.vtH_columns hOk S.hrowsL
  have hnl := filter_notLanes_eq hcol
  show _ = batchTarget (stackClaims S.layout S.kc.1 S.rs.1 S.rs.2 S.ood) S.lam
  rw [htg, e1471, e1470, batchTarget, S.hkc1, hnl, S.ood_inv.2.2.1]
  have hcl8 : (stackClaims S.layout (S.claims.take 106 ++ S.claims.drop 162) S.rs.1 S.rs.2
      (fun x ↦ eqEval S.oodZ x, S.oodV)).length = 141 := by
    simp [stackClaims, hcl]
  rw [hcl8]
  simp only [stackClaims, ringSwitchClaim, ColumnClaim.stackClaim, List.map_cons, List.map_append, List.map_map,
    Function.comp_def, List.map_nil, List.cons_append, List.append_assoc]

end
end LeanVM.Guest.Functions.VerifySub
