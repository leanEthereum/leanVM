/-
  Guest.Functions.VerifySub.Honest.TermC

  `check_opening_terminal` on an honest child: the WHIR terminal equation, its precondition on
  the honest memory, and its placed completeness within its bound as `verify_sub`'s last callee.
-/

module

public import Guest.Functions.VerifySub.Honest.Keccak
public import Guest.Functions.VerifySub.Honest.TermCtx
public import Guest.Functions.VerifySub.Honest.WhirLen
public import Guest.Functions.VerifySub.TermGlue
public import Guest.Functions.Terminal.TermCompleteB
public import Guest.Functions.Terminal.TermWeight
public import Guest.Data.NameStrings
public import Guest.Functions.VerifySub.Honest.Lin
public import Guest.Functions.Bits.Log2Placed

/-!
# The callees' regions

`expTableWords_sq`, `expTableWords_rank`: the squares and the rank keys are sections of the
exponent table. `kid_lin_sub`: callee `j` (not `10`, `11`, `15`) reads slices of the caller's
words `Lin` (holding the exponent tables, `vsExpLin`) and of the own buffers.
-/

namespace LeanVM.Guest.Functions.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Functions
  Common.Parameters
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
  Common
open LeanVM.Node LeanVM.Guest.Memory

@[expose] public section

theorem expTableWords_sq : (expTabAllWords.drop 0).take 34 = Tables.gSquaresList := by
  apply List.ext_getElem (by simp [length_expTabAllWords, Tables.gSquaresList])
  intro k h1 h2
  have hk : k < 34 := by simpa [Tables.gSquaresList] using h2
  rw [List.getElem_take, List.getElem_drop, ← List.getD_eq_getElem _ 0, Nat.zero_add,
    expTabAllWords_getD, ite_eq_left_of_eq_true _ _ (eq_true (by omega)), expTabWord,
    ite_eq_left_of_eq_true _ _ (eq_true (by omega)), expTableWords_getD k (by omega),
    etListK_sq k hk, ofK_pow, ← gen_eq_ofK]
  simp [Tables.gSquaresList]

theorem expTableWords_rank : (expTabAllWords.drop 178).take 34 = Tables.rankKeysList := by
  apply List.ext_getElem (by simp [length_expTabAllWords, Tables.rankKeysList])
  intro k h1 h2
  have hk : k < 34 := by simpa [Tables.rankKeysList] using h2
  rw [List.getElem_take, List.getElem_drop, ← List.getD_eq_getElem _ 0, expTabAllWords_getD,
    ite_eq_left_of_eq_true _ _ (eq_true (by omega)), expTabWord,
    ite_eq_left_of_eq_true _ _ (eq_true (by omega)), expTableWords_getD _ (by omega),
    etListK_rank k hk, ofK_pow, ← gen_eq_ofK]
  simp [Tables.rankKeysList, Tables.rankStride]

/-- **The callees but `verify_tables`, `verify_keccak` and the terminal read the caller's words
and the own buffers.** -/
theorem kid_lin_sub {bytecode : List K} (hbl : bytecode.length = 2 ^ 23) {iv : Digest256}
    {c : Child} (S : ChildSegs bytecode iv c) (b : ℕ) {sqE : ℕ} {Lin : Main.Layout}
    (hexp : ∀ q ∈ vsExpLin sqE, q ∈ Lin) {j : ℕ} (hj : j < 14) (h10 : j ≠ 9) (h11 : j ≠ 10)
    (h15 : j ≠ 13) (pv : List (List E × Main.Layout)) :
    ∀ q ∈ ((S.kids (bases b (vsSizes)) sqE).getD j noKid pv).Lin,
      SubOf Lin q ∨ SubOf (bufL b (vsSizes) S.ownW) q := by
  have own : ∀ i < 15, SubOf (bufL b (vsSizes) S.ownW)
      (vb (bases b (vsSizes)) i, S.ownW.getD i []) := fun i hi ↦ S.sub_own b hi
  have hE : SubOf Lin (sqE, expTabAllWords) := subOf_self (hexp _ List.mem_cons_self)
  interval_cases j
  · intro q hq; simp [ChildSegs.kids] at hq
  · intro q hq; simp [ChildSegs.kids] at hq
  · intro q hq
    simp only [ChildSegs.kids, List.getD_cons_succ, List.getD_cons_zero, log2Lin,
      List.mem_singleton] at hq
    subst hq; exact Or.inl (subOf_expTableWords hexp)
  · intro q hq
    simp only [ChildSegs.kids, List.getD_cons_succ, List.getD_cons_zero, Tables.cpLin,
      List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · have := own 4 (by norm_num)
      rw [show S.ownW.getD 4 [] = vsKbW S.logMem S.hs from rfl, S.kbW_eq hbl] at this
      exact Or.inr this
    · have := subOf_exp hexp 0 Tables.gSquaresList (by simp [Tables.gSquaresList])
        (by rw [show Tables.gSquaresList.length = 34 by simp [Tables.gSquaresList],
          expTableWords_sq])
      rw [Nat.add_zero] at this
      exact Or.inl this
    · exact Or.inl (subOf_exp hexp 178 Tables.rankKeysList (by simp [Tables.rankKeysList])
        (by rw [show Tables.rankKeysList.length = 34 by simp [Tables.rankKeysList],
          expTableWords_rank]))
  · intro q hq
    simp only [ChildSegs.kids, List.getD_cons_succ, List.getD_cons_zero, log2Lin,
      List.mem_singleton] at hq
    subst hq; exact Or.inl (subOf_expTableWords hexp)
  · intro q hq
    simp only [ChildSegs.kids, List.getD_cons_succ, List.getD_cons_zero,
      List.mem_singleton] at hq
    subst hq; exact Or.inr (own 6 (by norm_num))
  · intro q hq
    simp only [ChildSegs.kids, List.getD_cons_succ, List.getD_cons_zero, List.mem_cons,
      List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact Or.inr (S.sub_omWords b hbl)
    · exact Or.inr (own 7 (by norm_num))
  · intro q hq
    simp only [ChildSegs.kids, List.getD_cons_succ, List.getD_cons_zero, vsExpLin,
      List.mem_singleton] at hq
    subst hq; exact Or.inl hE
  · intro q hq
    simp only [ChildSegs.kids, List.getD_cons_succ, List.getD_cons_zero, List.mem_cons,
      List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact Or.inr (S.sub_xsG b hbl)
    · exact Or.inr (own 5 (by norm_num))
  · exact absurd rfl h10
  · exact absurd rfl h11
  · intro q hq
    simp only [ChildSegs.kids, List.getD_cons_succ, List.getD_cons_zero, List.mem_cons,
      List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact Or.inr (own 12 (by norm_num))
    · exact Or.inr (own 13 (by norm_num))
  · intro q hq
    simp only [ChildSegs.kids, List.getD_cons_succ, List.getD_cons_zero, List.mem_cons,
      List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact Or.inr (S.sub_xsW b hbl)
    · exact Or.inl hE
  · exact absurd rfl h15

end
end LeanVM.Guest.Functions.VerifySub
/-!
# The terminal, honestly

`batchBasis_eq`: the stacked opening's batched weight is the terminal's `stackWeight`.
`ChildSegs.fin`: the WHIR terminal equation on the honest child (`ChildSegs.acc`).
`ChildSegs.termPre`: on a memory holding `certify_placement`'s buffers, `open_stacked`'s points
and the terminal's words (`termLin`), `TermPre` holds of the honest child.
`ChildSegs.term_via`: the terminal callee, entered (`termOk`), is a call on those words and
arguments, its precondition and regions holding.
-/

namespace LeanVM.Guest.Functions.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Functions
  Common.Parameters
open LeanVM.Protocol Iop Snark LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile
  LeanVM.Protocol.Verifier Pcs.Verifier Common Common.Parameters
open LeanVM.Node LeanVM.Guest.Memory

@[expose] public section

/-- **The batched weight is the terminal's.** -/
theorem batchBasis_eq (L : Layout) (cl : List ColumnClaim) (t : E) (rp coeffs z : List E)
    (v lam : E) (x : List E) :
    batchBasis (stackClaims L cl t (fun r ↦ ringWeight rp r coeffs) (fun y ↦ eqEval z y, v)) lam x =
      stackWeight L cl rp coeffs z lam x := by
  simp [batchBasis, stackWeight, stackClaims, ringSwitchClaim]

theorem ringCoeffs_fold_length : ∀ (f a b : List E),
    (f.foldl (fun (acc : List E × List E) fP ↦
      (acc.1 ++ acc.2.map (fP * ·), acc.2.map (frobenius8 · 1))) (a, b)).1.length =
      a.length + f.length * b.length
  | [], a, b => by simp
  | x :: f, a, b => by
    rw [List.foldl_cons, ringCoeffs_fold_length f]
    simp only [List.length_append, List.length_map, List.length_cons]
    ring

theorem ringCoefficients_length {f g : List E} (hf : f.length = 8) (hg : g.length = 8) :
    (ringCoefficients f g).length = 64 := by
  unfold ringCoefficients
  rw [ringCoeffs_fold_length, hf, hg]; rfl

/-- A committed column's log is at most the log of the stack's total. -/
theorem committed_lt31 {kappas : List ℕ} (h : Tables.stackTotal kappas ≤ 2 ^ 30) :
    Tables.KappasBelow kappas := by
  intro c _
  rw [List.getD_eq_getElem?_getD]
  cases hc : (Tables.committedKappas kappas)[c]? with
  | none => simp
  | some x =>
    have hm := List.mem_of_getElem? hc
    have : 2 ^ x ≤ Tables.stackTotal kappas :=
      List.le_sum_of_mem (List.mem_map.2 ⟨x, hm, rfl⟩)
    have : 2 ^ x ≤ 2 ^ 30 := this.trans h
    have := (Nat.pow_le_pow_iff_right (by norm_num)).mp this
    simp only [Option.getD_some]
    omega

namespace ChildSegs

variable {bytecode : List K} {iv : Digest256} {c : Child} (S : ChildSegs bytecode iv c)

/-- **The WHIR terminal equation**, on the honest child. -/
theorem fin (hbl : bytecode.length = 2 ^ 23) :
    (S.w.inner + stackWeight S.layout (openedClaims S.claims [S.kOut]) S.kc.2.1 S.ctab S.oodZ
      S.lam S.w.point) * S.w.residual = S.w.target := by
  have h := S.acc
  obtain ⟨hk1, -, -⟩ := S.keccak_run hbl
  unfold Whir.WhirEnd.Accepts at h
  rw [S.ood_inv.2.2.1, S.ring_inv.2.2.2.2, hk1, batchBasis_eq] at h
  exact h

theorem layout_logMemory : S.layout.logMemory = S.logMem := by rw [S.hlayout]; rfl

theorem layout_heights : S.layout.tableLogHeights = S.hs := by rw [S.hlayout]; rfl

theorem stackLog_eq' (hbl : bytecode.length = 2 ^ 23) :
    S.layout.stackLog = max 16 (log2Ceil (Tables.stackTotal S.kappas)) := by
  rw [S.hlayout, stackLog_eq hbl]; rfl

/-- The terminal's bases at `certify_placement`'s offsets `e` and `open_stacked`'s points. -/
def termBases (bs : List ℕ) (sqE e pb pb1 : ℕ) : TermBases :=
  ⟨sqE, vb bs 5, vb bs 9, vb bs 4, e, vb bs 11, vb bs 14, pb, pb1, vb bs 6⟩

/-- The terminal's arguments at its bases. -/
noncomputable def termArgsH (B : TermBases) : List E :=
  termArgs B S.H.rm (gen ^ S.d) (gen ^ S.nT) (gen ^ S.logMem) (gen ^ S.τ) S.lam S.w.inner
    S.w.residual S.w.target (gen ^ max 16 (log2Ceil (Tables.stackTotal S.kappas)))

/-- **The terminal's precondition on the honest child.** -/
theorem termPre (hbl : bytecode.length = 2 ^ 23) (bs : List ℕ) (sqE e10 e11 e136 e137 e293 pb pb1 : ℕ)
    {rd : Reader} (hcp : Main.MemL rd (Tables.cpOwn S.logMem S.hs e10 e11 e136 e137 e293))
    (hpt : ReadsAt rd (ptr pb) (S.w.point ++ List.replicate (Whir.pointCap - S.μs) 0))
    (hpt1 : ReadsAt rd (ptr pb1) (S.w.point.map (1 + ·) ++ List.replicate (Whir.pointCap - S.μs) 1))
    (ht : Main.MemL rd (S.termLin bs sqE)) :
    TermPre rd S.layout S.bus S.claims S.kOut S.lam S.kc.2.1 S.ctab S.oodZ S.w.point
      (S.termArgsH (termBases bs sqE e293 pb pb1)) := by
  have hm : ∀ q ∈ S.termLin bs sqE, ReadsAt rd (ptr q.1) q.2 := ht
  have mZ := hm (vb bs 5, S.rG.2.1) (by simp [ChildSegs.termLin])
  have mC := hm (vb bs 9, S.H.chiW) (by simp [ChildSegs.termLin])
  have mK := hm (vb bs 4, 1 :: gen ^ S.logMem :: S.hs.map (gen ^ ·)) (by simp [ChildSegs.termLin])
  have mE := hm (sqE, expTabAllWords) (by simp [ChildSegs.termLin])
  have mV := hm (vb bs 11, S.kOut.point ++ List.replicate (qkeccakVarsCap - S.kOut.point.length) 0 ++
    S.kc.2.1) (by simp [ChildSegs.termLin])
  have mT := hm (vb bs 14, S.ctab) (by simp [ChildSegs.termLin, ChildSegs.ctab])
  have mO := hm (vb bs 6, S.oodZ) (by simp [ChildSegs.termLin])
  obtain ⟨hτ9, hτ22, -, -, -, hopl, hkpl, -⟩ := S.keccak_facts hbl
  obtain ⟨-, hkO, -⟩ := S.keccak_run hbl
  have hd := S.d_bounds hbl
  obtain ⟨-, -, -, -, hpl, -⟩ := S.gkr_inv hbl
  obtain ⟨hbus, -, -⟩ := S.H_spec hbl
  have hhs := S.hs_lt33 hbl
  have hwl := S.w_point_length
  -- `z_vals`
  have mV' := Main.readsAt_append'.mp mV
  have mOp : ReadsAt rd (ptr (vb bs 11)) S.kOut.point := (Main.readsAt_append'.mp mV'.1).1
  have mKp : ReadsAt rd (ptr (vb bs 11) * gen ^ qkeccakVarsCap) S.kc.2.1 := by
    have := mV'.2
    rwa [List.length_append, List.length_replicate,
      show S.kOut.point.length + (qkeccakVarsCap - S.kOut.point.length) = qkeccakVarsCap by
        simp only [qkeccakVarsCap]; omega] at this
  -- the exponent table
  have hexp : ExpTables rd (ptr sqE) := ((expTabAll_iff rd _).2 fun o ho ↦ by
    have := mE o (by rw [length_expTabAllWords]; exact ho)
    simpa [expTabAllWords] using this).1
  -- `certify_placement`'s offsets
  have hP := Tables.cp_out_ctx (show Tables.cpOut S.logMem S.hs
    [gen ^ Tables.stackTotal (columnKappas S.logMem Tables.guestLogBytecode S.hs), ptr e293]
    (Tables.cpOwn S.logMem S.hs e10 e11 e136 e137 e293) from ⟨_, _, _, _, _, rfl, rfl⟩) hcp
  have hct := S.H_tctx hbl mZ mC
  have hτ : S.τ = S.hs.getD opKeccak 0 := by
    show S.layout.tableLogHeights.getD opKeccak 0 = _; rw [S.layout_heights]
  have hsl := S.stackLog_eq' hbl
  have hμ : S.μs = S.layout.stackLog := rfl
  simp only [TermPre, ChildSegs.termArgsH, termArgs, termBases]
  rw [S.layout_logMemory, S.layout_heights]
  refine ⟨hct, hP, committed_lt31 (S.stackTotal_le hbl), ?_, ?_, S.hmu30,
    by have := S.hlm1; omega, (S.h30.trans (by norm_num)), ?_, heights_length6 S.rowsN S.hrowsL, hhs, by trivial, by rw [hτ],
    mK, gTabs_of_exp hexp, by trivial, by rw [hkO], ?_, mOp, ?_, mKp,
    by rw [ChildSegs.ctab, ringCoefficients_length (by simp [S.rchs_length, ringMapWidth])
      (by simp [S.rchs_length, ringMapWidth])]; rfl, mT, hwl, ?_, ?_, S.oodZ_length, mO,
    by rw [hsl]⟩
  · rw [← S.layout_logMemory, ← S.layout_heights, S.hlayout]
    exact layoutOf_placements hbl _ _
  · rw [S.hlayout]; exact layoutOf_stackLog hbl _ _
  · rw [hbus]; show S.rG.2.1.length ≤ 40; omega
  · rw [hopl, Tables.qkeccakSlotBits_eq, hτ]
  · rw [hkpl, Tables.qkeccakSlotBits_eq, hτ]
  · unfold padPoint
    rw [hwl, show termPointCap = Whir.pointCap from rfl]; exact hpt
  · unfold padPoint
    rw [hwl, show termPointCap = Whir.pointCap from rfl, List.map_append, List.map_replicate,
      add_zero]
    exact hpt1

theorem regionL_of {L : Main.Layout} {q : ℕ × List E} (hq : q ∈ L) {i : ℕ} (h1 : q.1 ≤ i)
    (h2 : i < q.1 + q.2.length) : Main.RegionL L i := ⟨q, hq, h1, h2⟩

/-- **The terminal callee, entered, is a call on its honest words**: any property `Q` of a call of
`check_opening_terminal` on words `Lin` holding its precondition and its regions, at its honest
arguments. -/
theorem term_via (hbl : bytecode.length = 2 ^ 23) (bs : List ℕ) (sqE : ℕ)
    (pv : List (List E × Main.Layout)) (ht : ((S.kids bs sqE).getD 13 noKid pv).taken = true)
    (Q : FnId → Main.Layout → List E → (List E → Main.Layout → Prop) → Prop)
    (hQ : ∀ (Lin : Main.Layout) (B : TermBases),
      (∀ rd, Main.MemL rd Lin → TermPre rd S.layout S.bus S.claims S.kOut S.lam S.kc.2.1 S.ctab
        S.oodZ S.w.point (S.termArgsH B)) →
      (∀ i, TermRegion B S.bus.point.length S.nT (S.layout.tableLogHeights.getD opKeccak 0)
        S.layout.stackLog i → Main.RegionL Lin i) →
      Q fn_idx% «check_opening_terminal» Lin (S.termArgsH B) (Returns [])) :
    Q ((S.kids bs sqE).getD 13 noKid pv).f ((S.kids bs sqE).getD 13 noKid pv).Lin
      ((S.kids bs sqE).getD 13 noKid pv).args ((S.kids bs sqE).getD 13 noKid pv).Out := by
  have hok : S.termOk pv := @of_decide_eq_true _ (Classical.propDecidable _) ht
  have hLin : ((S.kids bs sqE).getD 13 noKid pv).Lin =
      (ChildSegs.cpRes pv).2 ++ (ChildSegs.osRes pv).2 ++ S.termLin bs sqE := by
    show @ite _ _ (Classical.propDecidable _) _ _ = _
    rw [@ite_pos' _ _ (Classical.propDecidable _) _ _ hok]
  obtain ⟨⟨e10, e11, e136, e137, e293, -, hL3⟩, ⟨pb, pb1, -, hL14⟩⟩ := hok
  have hargs : ((S.kids bs sqE).getD 13 noKid pv).args =
      S.termArgsH (termBases bs sqE e293 pb pb1) := by
    show termArgs (ChildSegs.termB bs sqE pv) _ _ _ _ _ _ _ _ _ _ = _
    simp only [ChildSegs.termB, ChildSegs.termBs, hL3, hL14]
    rfl
  rw [hLin, hargs, hL3, hL14]
  show Q fn_idx% «check_opening_terminal» _ _ (Returns [])
  have hd := S.d_bounds hbl
  obtain ⟨-, -, -, -, hpl, -⟩ := S.gkr_inv hbl
  obtain ⟨hbus, -, -⟩ := S.H_spec hbl
  have hbp : S.bus.point.length = S.d := by rw [hbus]; exact hpl
  obtain ⟨-, -, -, -, -, hopl, hkpl, -⟩ := S.keccak_facts hbl
  have hwl := S.w_point_length
  have hμ28 : S.μs ≤ 32 := S.hmu32
  refine hQ _ (termBases bs sqE e293 pb pb1) (fun rd hm ↦ ?_) (fun i hi ↦ ?_)
  · obtain ⟨h12, hT⟩ := Main.memL_append.mp hm
    obtain ⟨hC, hO⟩ := Main.memL_append.mp h12
    exact S.termPre hbl bs sqE e10 e11 e136 e137 e293 pb pb1 hC
      (hO (pb, S.w.point ++ List.replicate (Whir.pointCap - S.μs) 0) (by simp))
      (hO (pb1, S.w.point.map (1 + ·) ++ List.replicate (Whir.pointCap - S.μs) 1) (by simp)) hT
  · have hτl : S.layout.tableLogHeights.getD opKeccak 0 = S.τ := rfl
    simp only [TermRegion, termBases, hbp, hτl] at hi
    have hcl := S.chiW_length
    have hzl : (S.kOut.point ++ List.replicate (qkeccakVarsCap - S.kOut.point.length) 0 ++
        S.kc.2.1).length = 39 + (S.τ + 6) := by
      simp only [List.length_append, List.length_replicate, hopl, hkpl, qkeccakVarsCap]
      have := (S.keccak_facts hbl).2.1
      omega
    have hT : ∀ q ∈ S.termLin bs sqE, q ∈ Tables.cpOwn S.logMem S.hs e10 e11 e136 e137 e293 ++
        [(pb, S.w.point ++ List.replicate (Whir.pointCap - S.μs) 0),
          (pb1, S.w.point.map (1 + ·) ++ List.replicate (Whir.pointCap - S.μs) 1)] ++
        S.termLin bs sqE := fun q hq ↦ List.mem_append_right _ hq
    have hctl : S.ctab.length = 64 := by
      rw [ChildSegs.ctab, ringCoefficients_length (by simp [S.rchs_length, ringMapWidth])
        (by simp [S.rchs_length, ringMapWidth])]
    rcases hi with h | h | h | h | h | h | h | h | h | h | h
    · exact regionL_of (hT (vb bs 5, S.rG.2.1) (by simp [ChildSegs.termLin])) h.1 (by simp [hpl]; omega)
    · exact regionL_of (hT (vb bs 9, S.H.chiW) (by simp [ChildSegs.termLin])) h.1
        (by simp [hcl]; omega)
    · exact regionL_of (hT (vb bs 4, 1 :: gen ^ S.logMem :: S.hs.map (gen ^ ·))
        (by simp [ChildSegs.termLin])) h.1 (by simp [heights_length6 S.rowsN S.hrowsL, ChildSegs.hs]; omega)
    · exact regionL_of (q := (e293, (stackOffsets (Tables.cpKs S.logMem S.hs)).1.map (gen ^ ·)))
        (by simp [Tables.cpOwn]) h.1
        (by have : Tables.nCommittedCols = 94 := rfl
            simp [Tables.tb_stackOffsets_length, Tables.cpKs_length]; omega)
    · exact regionL_of (hT (sqE, expTabAllWords) (by simp [ChildSegs.termLin])) (by omega)
        (by simp [length_expTabAllWords]; omega)
    · exact regionL_of (hT (vb bs 11, S.kOut.point ++ List.replicate (qkeccakVarsCap -
        S.kOut.point.length) 0 ++ S.kc.2.1) (by simp [ChildSegs.termLin])) h.1 (by rw [hzl]; omega)
    · exact regionL_of (hT (vb bs 11, S.kOut.point ++ List.replicate (qkeccakVarsCap -
        S.kOut.point.length) 0 ++ S.kc.2.1) (by simp [ChildSegs.termLin])) (by omega)
        (by rw [hzl]; omega)
    · exact regionL_of (hT (vb bs 14, S.ctab) (by simp [ChildSegs.termLin, ChildSegs.ctab])) h.1
        (by rw [hctl]; omega)
    · exact regionL_of (q := (pb, S.w.point ++ List.replicate (Whir.pointCap - S.μs) 0))
        (by simp) h.1 (by simp [hwl, Whir.pointCap]; omega)
    · exact regionL_of (q := (pb1, S.w.point.map (1 + ·) ++ List.replicate (Whir.pointCap - S.μs) 1))
        (by simp) h.1 (by simp [hwl, Whir.pointCap]; omega)
    · exact regionL_of (hT (vb bs 6, S.oodZ) (by simp [ChildSegs.termLin])) h.1
        (by rw [S.oodZ_length]; exact h.2)

theorem bus_point_le34 (hbl : bytecode.length = 2 ^ 23) : S.bus.point.length ≤ 34 := by
  have hd := S.d_bounds hbl
  obtain ⟨-, -, -, -, hpl, -⟩ := S.gkr_inv hbl
  obtain ⟨hbus, -, -⟩ := S.H_spec hbl
  rw [hbus]; show S.rG.2.1.length ≤ 34; omega

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ}

end ChildSegs

end
end LeanVM.Guest.Functions.VerifySub
