/-
  Guest.Functions.VerifySub.Honest.TermC

  `check_opening_terminal` on an honest child: the WHIR terminal equation, its precondition on
  the honest memory, and its slot (`honQ.term`) complete within its bound.
-/

module

public import Guest.Functions.VerifySub.Honest.TermCtx
public import Guest.Functions.VerifySub.Honest.Slots
public import Guest.Functions.VerifySub.Honest.WhirLen
public import Guest.Functions.VerifySub.KidsA
public import Guest.Functions.Exact.Terminal
import Guest.Functions.VerifySub.TermGlue
import Guest.Functions.VerifySub.RunId
import Guest.Functions.KeccakGkr.VkSpec
public import Guest.Data.NameStrings
import Guest.Functions.Placement.Kappas

/-!
# The terminal, honestly

`batchBasis_eq`: the stacked opening's batched weight is the terminal's `stackWeight`.
`ChildSegs.fin`: the WHIR terminal equation on the honest child (`ChildSegs.acc`), over the claims
the opening batches (`openedClaims`).
`ChildSegs.termPre`: on a memory holding `certify_placement`'s buffers, `open_stacked`'s points
and the terminal's words (`termLin`), `TermPre` holds of the honest child.
`ChildSegs.term_via`: the terminal's slot, entered (`termOk`), is a call on those words and
arguments, its precondition and regions holding. `ChildSegs.term_kidOk`: the slot within `termBound` by a
tree within its weights and exact at every node (`check_opening_terminal_completeAtBWE`).
-/

namespace LeanVM.Guest.Functions.VerifySub

open LeanVM.Protocol.Verifier LeanVM.Parameters Common.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Functions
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
    have hb : 30 < Tables.nColumnLogs := by decide
    simp only [Option.getD_some]
    omega

/-- Every return of `verifyKeccak τ` has a point of `τ + qkeccakSlotBits` coordinates. -/
theorem always_verifyKeccak (τ : ℕ) (inst : List E) (output inputs : List E × E) :
    AlwaysR (verifyKeccak τ inst output inputs) fun r ↦ r.1.length = τ + qkeccakSlotBits := by
  rw [VerifySub.verifyKeccak_eq]
  simp only [VerifierProgram.bind_eq]
  refine always_bind_all fun _ ↦ always_bind_all fun _ ↦ always_bind_all fun _ ↦
    always_bind_all fun _ ↦ ?_
  refine AlwaysR.bind (fun x hx ↦ ?_) (alwaysR_sumcheck 3 _ _)
  refine always_bind_all fun _ ↦ always_bind_all fun _ ↦ alwaysR_ret ?_
  simpa using hx

namespace ChildSegs

variable {bytecode : List K} {iv : Digest256} {c : Child} (S : ChildSegs bytecode iv c)

/-- **The Keccak reduction's point has `τ + qkeccakSlotBits` coordinates.** -/
theorem kc_point_length : S.kc.2.1.length = S.τ + qkeccakSlotBits := by
  obtain ⟨_, -, e⟩ := S.runKk ⟨S.sKc.state, S.sKc.pend, none⟩ ⟨rfl, rfl, rfl⟩ [] [] []
  exact always_verifyKeccak _ _ _ _ _ (returns_of_runId e)

/-- **The WHIR terminal equation**, on the honest child. -/
theorem fin : (S.w.inner + stackWeight S.layout (openedClaims S.claims) S.kc.2.1
    S.ctab S.oodZ S.lam S.w.point) * S.w.residual = S.w.target := by
  have h := S.acc
  unfold Whir.WhirEnd.Accepts at h
  rw [S.ood_inv.2.2.1, S.ring_inv.2.2.2.2, S.hkc1, batchBasis_eq] at h
  exact h

theorem layout_logMemory : S.layout.logMemory = S.logMem := by rw [S.hlayout]; rfl

theorem layout_heights : S.layout.tableLogHeights = S.hs := by rw [S.hlayout]; rfl

theorem stackLog_eq' (hbl : bytecode.length = 2 ^ 23) :
    S.layout.stackLog = max 16 (log2Ceil (Tables.stackTotal S.kappas)) := by
  rw [S.hlayout, stackLog_eq hbl]; rfl

/-- The terminal's bases at `certify_placement`'s offsets `e` and `open_stacked`'s points. -/
def termBases (bs : List ℕ) (sqE e pb pb1 : ℕ) : TermBases :=
  ⟨sqE, vb bs 5, vb bs 9, vb bs 4, e, vb bs 12, vb bs 17, pb, pb1, vb bs 6⟩

/-- The terminal's arguments at its bases. -/
noncomputable def termArgsH (B : TermBases) : List E :=
  termArgs B S.H.rm (gen ^ S.d) (gen ^ S.nT) (gen ^ S.logMem) (gen ^ S.τ) S.lam S.w.inner
    S.w.residual S.w.target (gen ^ max 16 (log2Ceil (Tables.stackTotal S.kappas)))

private theorem ctab_len : S.ctab.length = 64 := by
  rw [ChildSegs.ctab, ringCoefficients_length (by simp [S.rchs_length, ringMapWidth])
    (by simp [S.rchs_length, ringMapWidth])]

/-- **The terminal's precondition on the honest child.** -/
theorem termPre (hbl : bytecode.length = 2 ^ 23) (bs : List ℕ)
    (sqE e10 e11 e134 e135 e291 pb pb1 : ℕ) {rd : Reader}
    (hcp : Main.MemL rd (Tables.cpOwn S.logMem S.hs e10 e11 e134 e135 e291))
    (hpt : ReadsAt rd (ptr pb) (S.w.point ++ List.replicate (Whir.pointCap - S.μs) 0))
    (hpt1 : ReadsAt rd (ptr pb1) (S.w.point.map (1 + ·) ++ List.replicate (Whir.pointCap - S.μs) 1))
    (ht : Main.MemL rd (S.termLin bs sqE)) :
    TermPre rd S.layout S.bus S.claims S.lam S.kc.2.1 S.ctab S.oodZ S.w.point
      (S.termArgsH (termBases bs sqE e291 pb pb1)) := by
  have hm : ∀ q ∈ S.termLin bs sqE, ReadsAt rd (ptr q.1) q.2 := ht
  have mZ := hm (vb bs 5, S.rG.2.1) (by simp [ChildSegs.termLin])
  have mC := hm (vb bs 9, S.H.chiW) (by simp [ChildSegs.termLin])
  have mK := hm (vb bs 4, 1 :: gen ^ S.logMem :: S.hs.map (gen ^ ·)) (by simp [ChildSegs.termLin])
  have mE := hm (sqE, expTabAllWords) (by simp [ChildSegs.termLin])
  have mV := hm (vb bs 12, S.kc.2.1) (by simp [ChildSegs.termLin])
  have mT := hm (vb bs 17, S.ctab) (by simp [ChildSegs.termLin])
  have mO := hm (vb bs 6, S.oodZ) (by simp [ChildSegs.termLin])
  have hd := S.d_bounds hbl
  obtain ⟨-, -, hpl, -⟩ := S.gkr_inv hbl
  obtain ⟨hbus, -⟩ := S.H_spec (congrArg Fs.pend (S.gkr_inv hbl).2.1)
  have hhs := S.hs_lt33 hbl
  have hwl := S.w_point_length
  have hexp : ExpTables rd (ptr sqE) := ((expTabAll_iff rd _).2 fun o ho ↦ by
    have := mE o (by rw [length_expTabAllWords]; exact ho)
    simpa [expTabAllWords] using this).1
  have hP := Tables.cp_out_ctx (show Tables.cpOut S.logMem S.hs
    [gen ^ Tables.stackTotal (columnKappas S.logMem Tables.guestLogBytecode S.hs), ptr e291]
    (Tables.cpOwn S.logMem S.hs e10 e11 e134 e135 e291) from ⟨_, _, _, _, _, rfl, rfl⟩) hcp
  have hct := S.H_tctx hbl mZ mC
  have hsl := S.stackLog_eq' hbl
  simp only [TermPre, ChildSegs.termArgsH, termArgs, termBases]
  rw [S.layout_logMemory, S.layout_heights]
  refine ⟨hct, hP, committed_lt31 (S.stackTotal_le hbl), ?_, ?_, S.hmu30,
    S.hlm1, (S.h30.trans (by norm_num)), ?_, heights_length6 S.rowsN S.hrowsL, hhs, by trivial,
    by rw [ChildSegs.τ, S.layout_heights], mK, gTabs_of_exp hexp, by trivial,
    by rw [S.kc_point_length, ChildSegs.τ, S.layout_heights], mV, S.ctab_len, mT, hwl, ?_, ?_,
    S.oodZ_length, mO, by rw [hsl]⟩
  · rw [← S.layout_logMemory, ← S.layout_heights, S.hlayout]
    exact layoutOf_placements hbl _ _
  · rw [S.hlayout]; exact layoutOf_stackLog hbl _ _
  · rw [hbus]; show S.rG.2.1.length ≤ 40; omega
  · unfold padPoint
    rw [hwl, show termPointCap = Whir.pointCap from rfl]; exact hpt
  · unfold padPoint
    rw [hwl, show termPointCap = Whir.pointCap from rfl, List.map_append, List.map_replicate,
      add_zero]
    exact hpt1

theorem regionL_of {L : Main.Layout} {q : ℕ × List E} (hq : q ∈ L) {i : ℕ} (h1 : q.1 ≤ i)
    (h2 : i < q.1 + q.2.length) : Main.RegionL L i := ⟨q, hq, h1, h2⟩

theorem bus_point_length (hbl : bytecode.length = 2 ^ 23) : S.bus.point.length = S.d := by
  obtain ⟨-, -, hpl, -⟩ := S.gkr_inv hbl
  obtain ⟨hbus, -⟩ := S.H_spec (congrArg Fs.pend (S.gkr_inv hbl).2.1)
  rw [hbus]; exact hpl

theorem bus_point_le34 (hbl : bytecode.length = 2 ^ 23) : S.bus.point.length ≤ 34 := by
  have := S.d_bounds hbl
  rw [S.bus_point_length hbl]; omega

/-- **The terminal's slot, entered, is a call on its honest words**: any property `Q` of a call of
`check_opening_terminal` on words `Lin` holding its precondition and its regions, at its honest
arguments. -/
theorem term_via (hbl : bytecode.length = 2 ^ 23) (bs : List ℕ) (sqE : ℕ) (a : ℕ × ℕ × ℕ)
    (pv : List (List E × Main.Layout)) (ht : ((S.honQ bs sqE a).term pv).taken = true)
    (Q : FnId → Main.Layout → List E → (List E → Main.Layout → Prop) → Prop)
    (hQ : ∀ (Lin : Main.Layout) (B : TermBases),
      (∀ rd, Main.MemL rd Lin → TermPre rd S.layout S.bus S.claims S.lam S.kc.2.1
        S.ctab S.oodZ S.w.point (S.termArgsH B)) →
      (∀ i, TermRegion B S.bus.point.length S.nT (S.layout.tableLogHeights.getD opKeccak 0)
        S.layout.stackLog i → Main.RegionL Lin i) →
      Q fn_idx% «check_opening_terminal» Lin (S.termArgsH B) (Returns [])) :
    Q ((S.honQ bs sqE a).term pv).f ((S.honQ bs sqE a).term pv).Lin
      ((S.honQ bs sqE a).term pv).args ((S.honQ bs sqE a).term pv).Out := by
  have hok : S.termOk pv := @of_decide_eq_true _ (Classical.propDecidable _) ht
  have hLin : ((S.honQ bs sqE a).term pv).Lin =
      (ChildSegs.cpRes pv).2 ++ (ChildSegs.osRes pv).2 ++ S.termLin bs sqE := by
    show @ite _ _ (Classical.propDecidable _) _ _ = _
    rw [@ite_pos' _ _ (Classical.propDecidable _) _ _ hok]
  obtain ⟨⟨e10, e11, e134, e135, e291, -, hL3⟩, ⟨pb, pb1, -, hL14⟩⟩ := hok
  have hargs : ((S.honQ bs sqE a).term pv).args = S.termArgsH (termBases bs sqE e291 pb pb1) := by
    show termArgs (ChildSegs.termB bs sqE pv) _ _ _ _ _ _ _ _ _ _ = _
    simp only [ChildSegs.termB, ChildSegs.termBs, hL3, hL14]
    rfl
  rw [hLin, hargs, hL3, hL14]
  show Q fn_idx% «check_opening_terminal» _ _ (Returns [])
  have hbp := S.bus_point_length hbl
  obtain ⟨-, -, hpl, -⟩ := S.gkr_inv hbl
  have hwl := S.w_point_length
  refine hQ _ (termBases bs sqE e291 pb pb1) (fun rd hm ↦ ?_) (fun i hi ↦ ?_)
  · obtain ⟨h12, hT⟩ := Main.memL_append.mp hm
    obtain ⟨hC, hO⟩ := Main.memL_append.mp h12
    exact S.termPre hbl bs sqE e10 e11 e134 e135 e291 pb pb1 hC
      (hO (pb, S.w.point ++ List.replicate (Whir.pointCap - S.μs) 0) (by simp))
      (hO (pb1, S.w.point.map (1 + ·) ++ List.replicate (Whir.pointCap - S.μs) 1) (by simp)) hT
  · have hτl : S.layout.tableLogHeights.getD opKeccak 0 = S.τ := rfl
    simp only [TermRegion, termBases, hbp, hτl] at hi
    have hcl : S.H.chiW.length = S.nT := Tables.VtHonest.chiW_length S.H
    have hzl : S.kc.2.1.length = S.τ + 6 := by
      rw [S.kc_point_length]; rfl
    have hT : ∀ q ∈ S.termLin bs sqE, q ∈ Tables.cpOwn S.logMem S.hs e10 e11 e134 e135 e291 ++
        [(pb, S.w.point ++ List.replicate (Whir.pointCap - S.μs) 0),
          (pb1, S.w.point.map (1 + ·) ++ List.replicate (Whir.pointCap - S.μs) 1)] ++
        S.termLin bs sqE := fun q hq ↦ List.mem_append_right _ hq
    have hμ : S.μs ≤ 32 := S.hmu32
    rcases hi with h | h | h | h | h | h | h | h | h | h
    · exact regionL_of (hT (vb bs 5, S.rG.2.1) (by simp [ChildSegs.termLin])) h.1
        (by simp only [hpl]; omega)
    · exact regionL_of (hT (vb bs 9, S.H.chiW) (by simp [ChildSegs.termLin])) h.1
        (by simp [hcl]; omega)
    · exact regionL_of (hT (vb bs 4, 1 :: gen ^ S.logMem :: S.hs.map (gen ^ ·))
        (by simp [ChildSegs.termLin])) h.1
        (by have : kbLen = 8 := rfl
            simp [heights_length6 S.rowsN S.hrowsL, ChildSegs.hs]; omega)
    · exact regionL_of (q := (e291, (stackOffsets (Tables.cpKs S.logMem S.hs)).1.map (gen ^ ·)))
        (by simp [Tables.cpOwn]) h.1
        (by simp [Tables.tb_stackOffsets_length, Tables.cpKs_length]; omega)
    · exact regionL_of (hT (sqE, expTabAllWords) (by simp [ChildSegs.termLin])) (by omega)
        (by simp [length_expTabAllWords]; omega)
    · exact regionL_of (hT (vb bs 12, S.kc.2.1) (by simp [ChildSegs.termLin])) h.1
        (by rw [hzl]; omega)
    · exact regionL_of (hT (vb bs 17, S.ctab) (by simp [ChildSegs.termLin])) h.1
        (by rw [S.ctab_len]; omega)
    · exact regionL_of (q := (pb, S.w.point ++ List.replicate (Whir.pointCap - S.μs) 0))
        (by simp) h.1 (by simp [hwl, Whir.pointCap]; omega)
    · exact regionL_of (q := (pb1, S.w.point.map (1 + ·) ++ List.replicate (Whir.pointCap - S.μs) 1))
        (by simp) h.1 (by simp [hwl, Whir.pointCap]; omega)
    · exact regionL_of (hT (vb bs 6, S.oodZ) (by simp [ChildSegs.termLin])) h.1
        (by rw [S.oodZ_length]; exact h.2)

/-- **The terminal's slot on an honest child**: entered, within `termBound` by a tree within its weights and
exact at every node; skipped, its tail frame within that bound. -/
theorem term_kidOk {fs : FnId → ℕ} {cert : FnId → V → ℕ} (hbl : bytecode.length = 2 ^ 23) {κ : ℕ} (hκ : 6 ≤ κ)
    (W : VsWordsOs fs) (bs : List ℕ) (sqE : ℕ) (a : ℕ × ℕ × ℕ) :
    KidOk fs cert κ (S.honQ bs sqE a).term (termBound fs W.Beqc W.K15 W.Bcs W.Brs)
      (fun rd t ↦ (∀ op, Budget.WeighsLe coreProgram (W.ωv op) (termWB W.toVsWords op) t) ∧
        t.Every (ExactAt coreProgram rd)) := fun pv ↦
  ⟨fun ht ↦ S.term_via hbl bs sqE a pv ht (fun f L as O ↦ CompleteAtDTBR fs cert κ f L as O
      (fun rd t ↦ (∀ op, Budget.WeighsLe coreProgram (W.ωv op) (termWB W.toVsWords op) t) ∧
        t.Every (ExactAt coreProgram rd))
      (termBound fs W.Beqc W.K15 W.Bcs W.Brs)) fun Lin B hpre hreg ↦
    check_opening_terminal_completeAtBWE κ hκ B Lin (nc := S.nT) (by have := S.nT_le hbl; omega) rfl
      (fun rd _ hm ↦ hpre rd hm) hreg (S.bus_point_le34 hbl) S.fin W.hEqc W.hL15 W.hCsF
      W.hrs W.ωv W.Weqc W.W15 W.Wst W.Wcs W.Wrsw W.hEqcW W.hStW W.hCsW W.h15W W.hrswW,
    fun _ ↦ (W.htl fn_idx% «check_opening_terminal»).trans (by unfold termBound; omega)⟩

end ChildSegs

end
end LeanVM.Guest.Functions.VerifySub
