/-
  Guest.Functions.VerifySub.CSig

  `verify_sub`'s honest valuation on an honest child: what the body needs of the memory and the
  oracle (`VsSecData`) and the values its frames pass (`VsBodyVals`), from the child's segments, the
  own buffers, the callees' results and the permutations' computed runs.
-/

module

public import Guest.Functions.VerifySub.Completeness.Body
public import Guest.Functions.VerifySub.Completeness.Calls
public import Guest.Functions.VerifySub.Completeness.Obl
public import Guest.Functions.VerifySub.KidsV
public import Guest.Functions.VerifySub.Completeness.Sponge
import Guest.Functions.VerifySub.Honest.KidsB
import Guest.Functions.VerifySub.Mid
import Guest.Functions.Bits.GrindWin
import Guest.Functions.Bits.GrindFwd
import Guest.Functions.Bits.GrindRc
import Mathlib.Data.List.GetD
import Mathlib.Algebra.CharP.Two

/-!
# The honest valuation's data

On an honest child (`S : ChildSegs`), the oracle `vsWo S.kw bs ra outs` (`C/Oracle`) gives:

* `vs_secData`: `VsSecData`, from the own buffers' words (`VsOwnShape`), the exponent tables, the frame
  runs, the callees' results (`vs_outsV`, and two of `verify_tables`' results), the facts of the child's
  run `VsRunFacts` and `VsSigFacts`, and the permutations' runs `VsChain`;
* `vs_bodyVals`: `VsBodyVals`, the values the frames of the non-slot callees pass.

`ChildSegs.kw`: the oracle's own words, the two inlined grinds' windows of the honest grinds' cells
(`315` to `319` of `powCell S.oodSt`, `691` to `695` of `powCell S.ringSt`); a `KECCAK`'s outputs are
computed by the valuation, `VsChain` says they are the honest sponge's.
-/

namespace LeanVM.Guest.Functions.VerifySub

open LeanVM.Guest.Functions.ForwardEval LeanVM.Parameters Common.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Functions
  Common Common.Parameters
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier Iop
  Common Common.KeccakHash Common.Parameters Common.Transcript Pcs.Verifier
open LeanVM.Node LeanVM.Guest.Memory
open LeanVM.Guest.Functions.Main (MemL)

@[expose] public section

namespace ChildSegs

variable {bytecode : List K} {iv : Digest256} {c : Child} (S : ChildSegs bytecode iv c)

/-- **The oracle's own words**: the out-of-domain grind's windows (`315` on), the ring map grind's
(`691` on), of the honest grinds' cells; `0` elsewhere. -/
noncomputable def kw (n : ℕ) : E :=
  if 315 ≤ n ∧ n ≤ 315 + gcW 15 then gcWin 15 (powCell S.oodSt) (n - 315)
  else if 691 ≤ n ∧ n ≤ 691 + gcW 13 then gcWin 13 (powCell S.ringSt) (n - 691) else 0

end ChildSegs

/-! ## The oracle's words -/

theorem vsWo_win : (∀ j ≤ gcW 15, 315 + j ∉ vsAllocVars ∧ 315 + j ≠ 370 ∧ 315 + j ≠ 602 ∧ 315 + j ≠ 2043 ∧
      vsRetVarsV.any (315 + j ∈ ·) = false) ∧
    ∀ j ≤ gcW 13, 691 + j ∉ vsAllocVars ∧ 691 + j ≠ 370 ∧ 691 + j ≠ 602 ∧ 691 + j ≠ 2043 ∧
      vsRetVarsV.any (691 + j ∈ ·) = false := by decide +kernel

/-- An oracle word nothing else defines is `kw`'s. -/
theorem vsWo_kw {kw : ℕ → E} {bs : List ℕ} {ra : ℕ × ℕ × ℕ} {outs : List (List E × Main.Layout)} {n : ℕ}
    (h : n ∉ vsAllocVars ∧ n ≠ 370 ∧ n ≠ 602 ∧ n ≠ 2043 ∧ vsRetVarsV.any (n ∈ ·) = false) :
    vsWo kw bs ra outs n = kw n := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  rw [vsWo, ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_right_of_eq_false _ _ (eq_false h2),
    ite_eq_right_of_eq_false _ _ (eq_false h3), ite_eq_right_of_eq_false _ _ (eq_false h4),
    ite_eq_right_of_eq_false _ _ (eq_false (by rw [h5]; exact Bool.false_ne_true))]

/-- An allocation's oracle word is the pointer to its buffer. -/
theorem vsWo_alloc (kw : ℕ → E) (bs : List ℕ) (ra : ℕ × ℕ × ℕ) (outs : List (List E × Main.Layout)) {i a : ℕ}
    (hi : i < 18) (ha : vsAllocVars.getD i 0 = a) : vsWo kw bs ra outs a = ptr (bs.getD i 0) := by
  subst ha
  obtain ⟨hm, hx, -⟩ := vsWo_allocIdx i hi
  rw [vsWo, ite_eq_left_of_eq_true _ _ (eq_true hm), hx]

/-- A callee's return's oracle word is its result's word. -/
theorem vsWo_ret {rd : Reader} {args : List E} (hl : args.length = 6) (kw : ℕ → E) (bs : List ℕ)
    (ra : ℕ × ℕ × ℕ) (outs : List (List E × Main.Layout)) {j k a : ℕ} (hj : j < 16)
    (hk : k < (vsRetVarsV.getD j []).length) (ha : (vsRetVarsV.getD j []).getD k 0 = a) :
    vsWo kw bs ra outs a = (outs.getD j ([], [])).1.getD k 0 := by
  have hk6 : k < 6 :=
    Nat.lt_of_lt_of_le hk ((by decide : ∀ j < 16, (vsRetVarsV.getD j []).length ≤ 6) j hj)
  subst ha
  rw [← vs_w (rd := rd) (w := vsWo kw bs ra outs) (args := args) hl (vsWo_retIdx j hj k hk6 hk).2.2.2]
  exact vs_oracle_ret kw bs ra outs hl hj hk

/-- A frame run's oracle word is the pointer to the run. -/
theorem vsWo_runs (kw : ℕ → E) (bs : List ℕ) (ra : ℕ × ℕ × ℕ) (outs : List (List E × Main.Layout)) :
    vsWo kw bs ra outs 370 = ptr ra.1 ∧ vsWo kw bs ra outs 602 = ptr ra.2.1 ∧
      vsWo kw bs ra outs 2043 = ptr ra.2.2 := by
  obtain ⟨h1, h2, h3, -, -, -⟩ := vsWo_frames
  refine ⟨?_, ?_, ?_⟩
  · rw [vsWo, ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_left_of_eq_true _ _ (eq_true rfl)]
  · rw [vsWo, ite_eq_right_of_eq_false _ _ (eq_false h2), ite_eq_right_of_eq_false _ _ (eq_false (by decide)),
      ite_eq_left_of_eq_true _ _ (eq_true rfl)]
  · rw [vsWo, ite_eq_right_of_eq_false _ _ (eq_false h3), ite_eq_right_of_eq_false _ _ (eq_false (by decide)),
      ite_eq_right_of_eq_false _ _ (eq_false (by decide)), ite_eq_left_of_eq_true _ _ (eq_true rfl)]

/-! ## Helpers -/

/-- `verify_sub`'s arguments: the statement's and the IV's digests, the exponent tables' pointer, the
deferred claim's. -/
noncomputable def vsArgs (iv : Digest256) (c : Child) (sqE outE : ℕ) : List E :=
  [(digestHalves (statementDigest iv c.statement)).1, (digestHalves (statementDigest iv c.statement)).2,
    (digestHalves iv).1, (digestHalves iv).2, ptr sqE, ptr outE]

theorem vs_ptr_add (a b : ℕ) : ptr (a + b) = ptr a * gen ^ b := by
  rw [ptr, ptr, gen_pow_eq_ofK, ← ofK_mul, Common.Parameters.addressOfIndex, Common.Parameters.addressOfIndex,
    Common.Parameters.addressOfIndex, pow_add]

/-- A load past a buffer's first word `o`, inside it. -/
theorem vs_ldAt {rd : Reader} {p : ℕ} {xs : List E} (h : ReadsAt rd (ptr p) xs) {o k : ℕ}
    (hk : o + k < xs.length) : ∃ v, LoadHolds rd (ptr (p + o)) k v :=
  ⟨_, by rw [vs_ptr_add, loadHolds_mul_gen_pow]; exact vs_rdg h hk⟩

theorem vs_prod_gen (l : List ℕ) : (l.map (gen ^ ·)).prod = gen ^ l.sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.prod_cons, List.sum_cons, ih, pow_add]

/-- The claims the target batches sit in `claim_pool` or among the tables' evaluations. -/
theorem vsKept_at : ∀ i < vsBatched,
    ((vsClaimAt (vsKept i)).1 = 6 ∧ (vsClaimAt (vsKept i)).2 < 195) ∨
      ((vsClaimAt (vsKept i)).1 = 652 ∧ (vsClaimAt (vsKept i)).2 < Tables.nColEvals) := by
  decide +kernel

/-- The exponent tables' words give `ExpTables`. -/
theorem vs_expTables {rd : Reader} {sqE : ℕ} (hexp : MemL rd (vsExpLin sqE)) : ExpTables rd (ptr sqE) := by
  have hr : ∀ o < 3052, LoadHolds rd (ptr sqE) o (expTabWord o) := by
    intro o ho
    have := hexp _ List.mem_cons_self o (by rw [length_expTabAllWords]; exact ho)
    simpa [expTabAllWords] using this
  exact ((expTabAll_iff rd _).2 hr).1

theorem vsGrindHints_heads : stmtsEqb ((vsGrindHints.take 2).map .atom) ((gcInlineT 15 315 (.n 303) (.n 4)).take 2) = true ∧
    stmtsEqb ((vsGrindHints.drop 2).map .atom) ((gcInlineT 13 691 (.n 679) (.n 4)).take 2) = true := by
  decide +kernel

theorem vsGrindHints_mem : (∀ a ∈ vsGrindHints.take 2, Stmt.atom a ∈ gcInlineT 15 315 (.n 303) (.n 4)) ∧
    ∀ a ∈ vsGrindHints.drop 2, Stmt.atom a ∈ gcInlineT 13 691 (.n 679) (.n 4) := by
  have e1 := stmtsEqb_sound vsGrindHints_heads.1
  have e2 := stmtsEqb_sound vsGrindHints_heads.2
  refine ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩
  · have h : Stmt.atom a ∈ (gcInlineT 15 315 (.n 303) (.n 4)).take 2 := by rw [← e1]; exact List.mem_map_of_mem ha
    exact List.mem_of_mem_take h
  · have h : Stmt.atom a ∈ (gcInlineT 13 691 (.n 679) (.n 4)).take 2 := by rw [← e2]; exact List.mem_map_of_mem ha
    exact List.mem_of_mem_take h

/-- **The inlined grinds' window hints are exact** on the honest valuation. -/
theorem vs_grindExact {rd : Reader} {w : ℕ → E} {args : List E} (D : VsSecData rd w args) :
    ∀ a ∈ vsGrindHints, a.Exact rd (vsσ rd w args) := by
  have hrc := gcRc_of_lowDef (by have := D.hκ; omega) D.hlow
  have ht : WinTabs rd (vsσ rd w args (.n 4) * gen ^ winTabAt) := by rw [vs_p4 D.hl]; exact D.hwt
  have h1 := gcInline_exact_of_vals (rd0 := rd) (b := 15) (o := 315) (w := .n 303) (tabs := .n 4) (by decide)
    (gcInlineO_vals_of_good (off := winTabAt) (by decide) (by decide) (by decide)
      (vs_goodL (rd := rd) (w := w) D.hl (n := 269) (by decide +kernel)) (by decide +kernel) hrc ht D.hgw1)
  have h2 := gcInline_exact_of_vals (rd0 := rd) (b := 13) (o := 691) (w := .n 679) (tabs := .n 4) (by decide)
    (gcInlineO_vals_of_good (off := winTabAt) (by decide) (by decide) (by decide)
      (vs_goodL (rd := rd) (w := w) D.hl (n := 465) (by decide +kernel)) (by decide +kernel) hrc ht D.hgw2)
  intro a ha
  rw [← List.take_append_drop 2 vsGrindHints, List.mem_append] at ha
  rcases ha with ha | ha
  · obtain ⟨a', e, hx⟩ := h1 _ (vsGrindHints_mem.1 a ha)
    cases e; exact hx rd
  · obtain ⟨a', e, hx⟩ := h2 _ (vsGrindHints_mem.2 a ha)
    cases e; exact hx rd

/-! ## What the honest child gives -/

/-- **Facts of an honest child's run** the valuation reads, beyond `VsRunFacts`. -/
structure VsSigFacts {bytecode : List K} {iv : Digest256} {c : Child} (S : ChildSegs bytecode iv c) : Prop where
  hs31 : ∀ h ∈ S.hs, h < 31
  hτ : S.hs.getD 5 0 = S.τ
  hμ : S.μs = max 16 (log2Ceil (Tables.stackTotal S.kappas))
  oodPow : ((powCell S.oodSt).limb 0).lane.toNat % 2 ^ 15 = 0
  ringPow : ((powCell S.ringSt).limb 0).lane.toNat % 2 ^ 13 = 0
  hxsO : S.xsO.length = 2
  hxsB : S.xsB.length = 1
  hzl : S.rG.2.1.length = S.d
  hxsT : Tables.nColEvals ≤ S.xsT.length
  hxsR : 0 < S.xsR.length

/-- **The own buffers' words the valuation reads**, in `vsAllocVars`' order. -/
structure VsOwnShape {bytecode : List K} {iv : Digest256} {c : Child} (S : ChildSegs bytecode iv c)
    (own : List (List E)) : Prop where
  pool : (own.getD 0 []).length = 195
  stream : own.getD 1 [] = vsStreamW (Coverage.childStream bytecode iv c)
  rows : own.getD 2 [] = S.rowsN.map eOfNat
  dims : own.getD 3 [] = vsDimsW S.logMem S.hs
  kb : own.getD 4 [] = vsKbW S.logMem S.hs
  zeta : own.getD 5 [] = S.rG.2.1
  oodV : own.getD 7 [] = [S.oodV]
  fpw : own.getD 8 [] = S.wb.1
  idx : own.getD 10 [] = (List.range 34).map fun t ↦ word (vsIdxWords.getD t 0) 0
  slots : (own.getD 11 []).length = 4
  maps : own.getD 16 [] = S.rchs
  ctab : own.getD 17 [] = ringCoefficients (S.rchs.take ringMapWidth) (S.rchs.drop ringMapWidth)

namespace ChildSegs

variable {bytecode : List K} {iv : Digest256} {c : Child} (S : ChildSegs bytecode iv c)

theorem sizeWords_length : (sizeWords S.logMem S.rowsN S.rate).length = 8 := by
  simp [sizeWords, S.hrowsL]

/-- The stream buffer's first eight words are the announced sizes. -/
theorem streamW_getD {k : ℕ} (hk : k < 8) :
    (vsStreamW (Coverage.childStream bytecode iv c)).getD k 0 = (sizeWords S.logMem S.rowsN S.rate).getD k 0 := by
  rw [vsStreamW, S.hstream]
  simp only [List.append_assoc]
  exact List.getD_append _ _ _ _ (by rw [S.sizeWords_length]; exact hk)

theorem stream_length :
    10 + S.xsO.length + S.xsB.length + S.xsG.length + S.xsT.length + S.xsK.length + S.xsR.length ≤
      (vsStreamW (Coverage.childStream bytecode iv c)).length := by
  have := S.sizeWords_length
  simp only [vsStreamW, S.hstream, List.length_append, List.length_replicate, List.length_cons,
    List.length_nil] at this ⊢
  omega

theorem hs_length : S.hs.length = 6 := by
  show (Tables.tableHeightsOf S.rowsN).length = 6
  simp only [Tables.tableHeightsOf, List.length_zipWith, S.hrowsL]
  rfl

theorem hs_count (F : VsSigFacts S) : S.hs.map Hints.count = S.hs.map (gen ^ ·) :=
  List.map_congr_left fun x hx ↦ by
    have := F.hs31 x hx
    rw [Hints.count, Iop.gpow]

theorem kb_pow (F : VsSigFacts S) {s : ℕ} (hs : s < 8) :
    (1 :: gen ^ S.logMem :: S.hs.map Hints.count).getD s 0 = gen ^ ([0, S.logMem] ++ S.hs).getD s 0 := by
  rw [S.hs_count F]
  rcases s with _ | _ | s
  · simp
  · simp
  · have h6 : s < S.hs.length := by rw [S.hs_length]; omega
    simp only [List.getD_cons_succ, List.cons_append, List.nil_append]
    rw [List.getD_eq_getElem _ _ (by simpa using h6), List.getElem_map, List.getD_eq_getElem _ _ h6]

theorem hs5 (F : VsSigFacts S) : (S.hs.map Hints.count).getD 5 0 = gen ^ S.τ := by
  rw [S.hs_count F, List.getD_eq_getElem _ _ (by simp [S.hs_length]), List.getElem_map, ← F.hτ,
    List.getD_eq_getElem _ _ (by simp [S.hs_length])]

end ChildSegs

/-! ## The callees' results -/

section
variable {bytecode : List K} {iv : Digest256} {c : Child} (S : ChildSegs bytecode iv c) {bs : List ℕ} {sqE : ℕ}
  {a : ℕ × ℕ × ℕ} {Q : VsKidSlots} {outs : List (List E × Main.Layout)} {rd : Reader}

/-- **What the body reads of its non-slot callees' results**: the powers of `g`, the bus challenges' state
run, the Keccak reduction's state run and cursor. -/
theorem vs_outsV (ho : OutsOk (kidsAt (S.kids bs sqE a Q) [] outs) outs) (hlen : outs.length = 16)
    (hLo : MemL rd (outsL (kidsAt (S.kids bs sqE a Q) [] outs) outs)) :
    (outs.getD 0 ([], [])).1 = [gen ^ S.rate] ∧ (outs.getD 1 ([], [])).1 = [gen ^ S.logMem] ∧
      (outs.getD 2 ([], [])).1 = [gen ^ max 0 (log2Ceil S.pushT)] ∧
      (outs.getD 4 ([], [])).1 = [gen ^ max 16 (log2Ceil (Tables.stackTotal S.kappas))] ∧
      ReadsAt rd ((outs.getD 6 ([], [])).1.getD 2 0) (cellsList S.busSt) ∧
      (∃ S' : KeccakState, ReadsAt rd ((outs.getD 12 ([], [])).1.getD 0 0) (cellsList S')) ∧
      (outs.getD 12 ([], [])).1.getD 1 0 = ptr (ChildSegs.cK S bs) * gen ^ S.xsKk.length := by
  have ek : ∀ j, kidAt (S.kids bs sqE a Q) [] outs j = (S.kids bs sqE a Q).getD j noKid (outs.take j) :=
    fun j ↦ vs_kidAt_take _ _ _
  have hO : ∀ j < 16, (kidAt (S.kids bs sqE a Q) [] outs j).taken = true →
      (kidAt (S.kids bs sqE a Q) [] outs j).Out (outs.getD j ([], [])).1 (outs.getD j ([], [])).2 :=
    fun j hj ht ↦ vs_outAt S ho hlen hj ht
  have hM : ∀ j < 16, (kidAt (S.kids bs sqE a Q) [] outs j).taken = true → MemL rd (outs.getD j ([], [])).2 :=
    fun j hj ht ↦ memL_outsL_at hLo j (by rw [S.kids_length]; exact hj) (by omega) ht
  have h0 : Returns [gen ^ S.rate] (outs.getD 0 ([], [])).1 (outs.getD 0 ([], [])).2 := by
    have h := hO 0 (by norm_num) (by rw [ek]; rfl); rw [ek] at h; exact h
  have h1 : Returns [gen ^ S.logMem] (outs.getD 1 ([], [])).1 (outs.getD 1 ([], [])).2 := by
    have h := hO 1 (by norm_num) (by rw [ek]; rfl); rw [ek] at h; exact h
  have h2 : Returns [gen ^ max 0 (log2Ceil S.pushT)] (outs.getD 2 ([], [])).1 (outs.getD 2 ([], [])).2 := by
    have h := hO 2 (by norm_num) (by rw [ek]; rfl); rw [ek] at h; exact h
  have h4 : Returns [gen ^ max 16 (log2Ceil (Tables.stackTotal S.kappas))] (outs.getD 4 ([], [])).1 (outs.getD 4 ([], [])).2 := by
    have h := hO 4 (by norm_num) (by rw [ek]; rfl); rw [ek] at h; exact h
  have h6 : RunOut S.busSt [challengeOf S.busSt, powCell S.busSt] [ptr (ChildSegs.cG bs)]
      (outs.getD 6 ([], [])).1 (outs.getD 6 ([], [])).2 := by
    have h := hO 6 (by norm_num) (by rw [ek]; rfl); rw [ek] at h; exact h
  have h12 : StOut S.s6.perm [] [ptr (ChildSegs.cK S bs) * gen ^ S.xsKk.length]
      (outs.getD 12 ([], [])).1 (outs.getD 12 ([], [])).2 := by
    have h := hO 12 (by norm_num) (by rw [ek]; rfl); rw [ek] at h; exact h
  have m6 := hM 6 (by norm_num) (by rw [ek]; rfl)
  have m12 := hM 12 (by norm_num) (by rw [ek]; rfl)
  obtain ⟨q, hq, hL⟩ := h6
  obtain ⟨q', S', -, hq', hL'⟩ := h12
  refine ⟨h0.1, h1.1, h2.1, h4.1, ?_, ⟨S', ?_⟩, by rw [hq']; rfl⟩
  · rw [hq]; exact m6 _ (by rw [hL]; exact List.mem_singleton_self _)
  · rw [hq']; exact m12 _ hL'

end

/-! ## The data -/

section
variable {bytecode : List K} {iv : Digest256} {c : Child} (S : ChildSegs bytecode iv c)
  (H : VsRunFacts S) (F : VsSigFacts S) {bs : List ℕ} (hbs : bs.length = 18) (ra : ℕ × ℕ × ℕ)
  {outs : List (List E × Main.Layout)} {sqE : ℕ} {args : List E} (hl : args.length = 6)
  (ha4 : args.getD 4 0 = ptr sqE) {rd : Reader} {κ : ℕ} (hκ : 14 ≤ κ) (hlow : LowDef κ rd)
  {own : List (List E)} (Ow : VsOwnShape S own) (hown : ∀ i < 18, ReadsAt rd (ptr (bs.getD i 0)) (own.getD i []))
  (hexp : MemL rd (vsExpLin sqE))
  (hfr : ReadsAt rd (ptr ra.1) (cellsList S.oodSt) ∧ ReadsAt rd (ptr ra.2.1) (cellsList S.s3.state) ∧
    ReadsAt rd (ptr ra.2.2) (cellsList S.s7.perm))
  (O : (outs.getD 0 ([], [])).1 = [gen ^ S.rate] ∧ (outs.getD 1 ([], [])).1 = [gen ^ S.logMem] ∧
      (outs.getD 2 ([], [])).1 = [gen ^ max 0 (log2Ceil S.pushT)] ∧
      (outs.getD 4 ([], [])).1 = [gen ^ max 16 (log2Ceil (Tables.stackTotal S.kappas))] ∧
      ReadsAt rd ((outs.getD 6 ([], [])).1.getD 2 0) (cellsList S.busSt) ∧
      (∃ S' : KeccakState, ReadsAt rd ((outs.getD 12 ([], [])).1.getD 0 0) (cellsList S')) ∧
      (outs.getD 12 ([], [])).1.getD 1 0 = ptr (ChildSegs.cK S bs) * gen ^ S.xsKk.length)
  (hvt5 : (outs.getD 9 ([], [])).1.getD 5 0 = ptr (ChildSegs.cE S bs))
  (hout : ReadsAt rd (args.getD 5 0) (S.rG.2.1.take 19 ++ own.getD 11 [] ++ [(outs.getD 9 ([], [])).1.getD 3 0]))
  (Ch : VsChain S (vsσ rd (vsWo S.kw bs ra outs) args))

include H F hbs hl ha4 hκ hlow Ow hown hexp hfr O hvt5 hout Ch

set_option maxRecDepth 100000 in
/-- **The honest valuation's data on an honest child.** -/
noncomputable def vs_secData : VsSecData rd (vsWo S.kw bs ra outs) args := by
  have hd := H.hd
  have ob : ∀ {i n : ℕ}, i < 18 → vsAllocVars.getD i 0 = n → ReadsAt rd (vsWo S.kw bs ra outs n) (own.getD i []) :=
    fun hi hn ↦ by rw [vsWo_alloc _ _ _ _ hi hn]; exact hown _ hi
  have wr : ∀ {j k n : ℕ}, j < 16 → k < (vsRetVarsV.getD j []).length → (vsRetVarsV.getD j []).getD k 0 = n →
      vsWo S.kw bs ra outs n = (outs.getD j ([], [])).1.getD k 0 :=
    fun hj hk hn ↦ vsWo_ret (rd := rd) hl _ _ _ _ hj hk hn
  obtain ⟨o0, o1, o2, o4, o6, o12, o12c⟩ := O
  obtain ⟨r370, r602, r2043⟩ := vsWo_runs S.kw bs ra outs
  have hS : ReadsAt rd (ptr (bs.getD 1 0)) (vsStreamW (Coverage.childStream bytecode iv c)) := by
    have := hown 1 (by norm_num); rwa [Ow.stream] at this
  have := F.hxsO; have := F.hxsB; have := F.hxsT; have := F.hxsR
  have hSl := S.stream_length
  have hxsK : S.xsK.length = S.xsKc.length + S.xsKk.length := by rw [S.hxsK, List.length_append]
  have h64 : vsWo S.kw bs ra outs 64 = gen ^ S.rate := by
    rw [wr (j := 0) (k := 0) (n := 64) (by norm_num) (by decide) rfl, o0]; rfl
  have h72 : vsWo S.kw bs ra outs 72 = gen ^ S.logMem := by
    rw [wr (j := 1) (k := 0) (n := 72) (by norm_num) (by decide) rfl, o1]; rfl
  have h303 : vsσ rd (vsWo S.kw bs ra outs) args (.n 303) = powCell S.oodSt := by
    have := congrArg (·.getD 1 0) Ch.ood
    simpa [cellsList, cellsOfState_one] using this
  have hexpT := vs_expTables hexp
  exact {
    hl := hl
    κ := κ
    hκ := hκ
    hlow := hlow
    ws := vsStreamW (Coverage.childStream bytecode iv c)
    hws := fun k hk ↦ by
      rw [vsWo_alloc _ _ _ _ (i := 1) (a := 25) (by norm_num) rfl]; exact vs_rdg hS (by omega)
    hrows := fun i hi ↦ by
      have hr := ob (i := 2) (n := 26) (by norm_num) rfl
      rw [Ow.rows] at hr
      rw [S.streamW_getD (by omega), sizeWords,
        List.getD_append _ _ _ _ (by simp [S.hrowsL]; exact hi), List.getD_cons_succ]
      exact vs_rdg hr (by simp [S.hrowsL]; exact hi)
    rate := S.rate
    logMem := S.logMem
    hr1 := S.hr1
    hr4 := S.hr4
    hlm1 := S.hlm1
    hlm30 := S.h30
    h64 := h64
    h72 := h72
    hsW := S.hs.map Hints.count
    hsWl := by simp [S.hs_length]
    hdims := by
      have hr := ob (i := 3) (n := 71) (by norm_num) rfl
      rwa [Ow.dims, vsDimsW, ← h72] at hr
    hkb := by
      have hr := ob (i := 4) (n := 83) (by norm_num) rfl
      rwa [Ow.kb, vsKbW, ← h72] at hr
    hpush := fun b hb ↦ by
      have hb58 : b < 58 := by rwa [nPush_eq] at hb
      have hsrc := blockKappaSrc_lt b hb58
      have hk := pushKappa_lt (logMem := S.logMem) (hs := S.hs) (fun x hx ↦ by have := F.hs31 x hx; omega) (by have := S.h30; omega) hb58
      rw [ha4, h72, S.kb_pow F hsrc]
      simp only [loadHolds_mul_gen_pow]
      exact ⟨_, hexpT.1 _ hk⟩
    hτK := by rw [S.hs5 F]; exact gen_pow_isInK _
    m := S.μs
    d := S.d
    hm20 := S.hmu20
    hm30 := S.hmu30
    hd20 := hd.1
    hd33 := by omega
    h288 := by rw [wr (j := 4) (k := 0) (n := 288) (by norm_num) (by decide) rfl, o4, F.hμ]; rfl
    h265 := by rw [wr (j := 2) (k := 0) (n := 265) (by norm_num) (by decide) rfl, o2, H.hdE, Nat.zero_max]; rfl
    hwt := by rw [ha4]; exact winTabs_vsExp hexp
    hgw1 := fun j hj ↦ by
      rw [vsWo_kw (vsWo_win.1 j hj), ChildSegs.kw, ite_eq_left_of_eq_true _ _ (eq_true ⟨by omega, by omega⟩), h303,
        Nat.add_sub_cancel_left]
    hpow1 := by rw [h303]; exact F.oodPow
    hgw2 := fun j hj ↦ by
      have : gcW 15 = 4 := rfl
      rw [vsWo_kw (vsWo_win.2 j hj), ChildSegs.kw, ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
        ite_eq_left_of_eq_true _ _ (eq_true ⟨by omega, by omega⟩), Ch.ring, Nat.add_sub_cancel_left]
    hpow2 := by rw [Ch.ring]; exact F.ringPow
    hfr1 := by rw [r370, Ch.ood]; exact hfr.1
    hfr2 := by rw [r602, Ch.bus]; exact hfr.2.1
    hfr3 := by rw [r2043, Ch.lam]; exact hfr.2.2
    hfpw := by
      have hr := ob (i := 8) (n := 388) (by norm_num) rfl
      rwa [Ow.fpw, ← Ch.fpw] at hr
    hst1 := fun j hj ↦ by
      rw [wr (j := 6) (k := 2) (n := 377) (by norm_num) (by decide) rfl]
      exact ⟨_, vs_rdg o6 (by simp only [cellsList, List.length_cons, List.length_nil]; omega)⟩
    hst2 := fun j hj ↦ by
      rw [wr (j := 12) (k := 0) (n := 668) (by norm_num) (by decide) rfl]
      obtain ⟨S12, o12⟩ := o12
      exact ⟨_, vs_rdg o12 (by simp only [cellsList, List.length_cons, List.length_nil]; omega)⟩
    hidx := by
      have hr := ob (i := 10) (n := 609) (by norm_num) rfl
      rwa [Ow.idx] at hr
    hnonce := by
      rw [wr (j := 12) (k := 1) (n := 669) (by norm_num) (by decide) rfl, o12c, ← vs_ptr_add,
        show ChildSegs.cK S bs + S.xsKk.length = bs.getD 1 0 + (13 + S.xsG.length + S.xsT.length + S.xsKk.length) by
          simp only [ChildSegs.cK, ChildSegs.cT, ChildSegs.cG, vb]; omega]
      exact vs_ldAt hS (by omega)
    hmaps := by
      have hr := ob (i := 16) (n := 956) (by norm_num) rfl
      rwa [Ow.maps, ← Ch.maps] at hr
    hct := by
      have hr := ob (i := 17) (n := 957) (by norm_num) rfl
      rwa [Ow.ctab, ← Ch.ctab] at hr
    hcl := fun i hi ↦ by
      rcases vsKept_at i hi with ⟨h6, hlt⟩ | ⟨h652, hlt⟩
      · rw [h6]
        have hr := ob (i := 0) (n := 6) (by norm_num) rfl
        exact ⟨_, vs_rdg hr (by rw [Ow.pool]; exact hlt)⟩
      · have e : ChildSegs.cE S bs = bs.getD 1 0 + (13 + S.xsG.length + S.xsT.length - Tables.nColEvals) := by
          have := F.hxsT
          unfold ChildSegs.cE ChildSegs.cT ChildSegs.cG vb
          generalize Tables.nColEvals = N at *
          omega
        rw [h652, wr (j := 9) (k := 5) (n := 652) (by norm_num) (by decide) rfl, hvt5, e]
        have := F.hxsT
        generalize Tables.nColEvals = N at *
        exact vs_ldAt hS (by omega)
    hood := by
      have hr := ob (i := 7) (n := 372) (by norm_num) rfl
      rw [Ow.oodV] at hr
      exact ⟨_, vs_rdg hr (by simp)⟩
    zs := own.getD 5 []
    hzl := by rw [Ow.zeta, F.hzl]; omega
    hz := ob (i := 5) (n := 266) (by norm_num) rfl
    al := own.getD 11 []
    hall := Ow.slots
    hal := ob (i := 11) (n := 644) (by norm_num) rfl
    hout := by
      rw [wr (j := 9) (k := 3) (n := 650) (by norm_num) (by decide) rfl, Ow.zeta]
      exact hout }

end

/-! ## The values the frames pass -/

/-- `1 + x` vanishes exactly at `x = 1`. -/
theorem vs_one_add_eq_zero (x : E) : 1 + x = 0 ↔ x = 1 := by
  constructor
  · intro h
    have e : 1 + x + 1 = x := by rw [add_comm 1 x, add_assoc, CharTwo.add_self_eq_zero, add_zero]
    rw [h, zero_add] at e
    exact e.symm
  · intro h; rw [h, CharTwo.add_self_eq_zero]

section
variable {bytecode : List K} {iv : Digest256} {c : Child} (S : ChildSegs bytecode iv c)
  (H : VsRunFacts S) (F : VsSigFacts S) {bs : List ℕ} (ra : ℕ × ℕ × ℕ)
  {outs : List (List E × Main.Layout)} {sqE : ℕ} {args : List E} {rd : Reader} {kw : ℕ → E}
  (D : VsSecData rd (vsWo kw bs ra outs) args) (ha4 : args.getD 4 0 = ptr sqE)
  {own : List (List E)} (Ow : VsOwnShape S own) (hdW : D.ws = own.getD 1 []) (hlm : D.logMem = S.logMem)
  (hsW : D.hsW = S.hs.map Hints.count) (hm : D.m = S.μs) (hdd : D.d = S.d)
  (hexp : MemL rd (vsExpLin sqE))
  (hcp0 : (outs.getD 3 ([], [])).1.getD 0 0 = gen ^ Tables.stackTotal S.kappas)
  (hvt0 : (outs.getD 9 ([], [])).1.getD 0 0 = ptr (stAt (outs.getD 9 ([], [])) 0))
  (hvt1 : (outs.getD 9 ([], [])).1.getD 1 0 = ptr (ChildSegs.cK S bs))
  (hvt5 : (outs.getD 9 ([], [])).1.getD 5 0 = ptr (ChildSegs.cE S bs))
  (Ch : VsChain S (vsσ rd (vsWo kw bs ra outs) args))

include H F D ha4 Ow hdW hlm hsW hm hdd hexp hcp0 hvt0 hvt1 hvt5 Ch

set_option maxRecDepth 100000 in
/-- **The values the frames of the non-slot callees pass**, on an honest child. -/
theorem vs_bodyVals : VsBodyVals S bs sqE outs (vsσ rd (vsWo kw bs ra outs) args) := by
  have hl := D.hl
  have hd := H.hd
  have wr : ∀ {j k n : ℕ}, j < 16 → k < (vsRetVarsV.getD j []).length → (vsRetVarsV.getD j []).getD k 0 = n →
      vsσ rd (vsWo kw bs ra outs) args (.n n) = (outs.getD j ([], [])).1.getD k 0 := fun hj hk hn ↦ by
    subst hn; exact vs_oracle_ret kw bs ra outs hl hj hk
  have h25 : vsWo kw bs ra outs 25 = ptr (bs.getD 1 0) := vsWo_alloc _ _ _ _ (i := 1) (a := 25) (by norm_num) rfl
  have hws : ∀ k < 8, vsσ rd (vsWo kw bs ra outs) args (.n (vsWv k)) =
      (sizeWords S.logMem S.rowsN S.rate).getD k 0 := fun k hk ↦ by
    rw [vs_ws hl (by omega), rdAt_of_load (D.hws k (by omega)), hdW, Ow.stream, S.streamW_getD hk]
  have h653 : vsσ rd (vsWo kw bs ra outs) args (.n 653) = gen ^ S.τ := by
    rw [(vs_callsV hl).2.1, rdAt_of_load (vs_rdg D.hdims (k := 6) (by simp [D.hsWl])), List.getD_cons_succ,
      hsW, S.hs5 F]
  have hτ30 : S.τ < 2 ^ 40 := by
    have hmem : S.hs.getD 5 0 ∈ S.hs := by
      rw [List.getD_eq_getElem _ _ (by rw [S.hs_length]; norm_num)]; exact List.getElem_mem _
    have := F.hs31 _ hmem
    rw [F.hτ] at this
    omega
  obtain ⟨t386, t604, -, t667, -⟩ := vs_tabsV (rd := rd) (w := vsWo kw bs ra outs) hl
  have hexpT := vs_expTables hexp
  refine {
    rate := by
      have := hws 7 (by norm_num)
      rw [show vsWv 7 = 61 from rfl] at this
      rw [this, sizeWords, List.getD_append_right _ _ _ _ (by simp [S.hrowsL])]
      simp [S.hrowsL]
    logMem := by
      have := hws 0 (by norm_num)
      rw [show vsWv 0 = 27 from rfl] at this
      rw [this]; rfl
    push := by
      have hp := vs_pushProd (rd := rd) (w := vsWo kw bs ra outs) hl 57 (by rw [nPush_eq]; norm_num)
      refine hp.trans ?_
      rw [show 57 + 1 = nPush by rw [nPush_eq], ChildSegs.pushT, ← vs_prod_gen, List.map_map]
      refine congrArg List.prod (List.map_congr_left ?_)
      intro b hb
      have hb58 : b < 58 := by rw [← nPush_eq]; exact List.mem_range.1 hb
      have hsrc := blockKappaSrc_lt b hb58
      have hk := pushKappa_lt (logMem := S.logMem) (hs := S.hs) (fun x hx ↦ by have := F.hs31 x hx; omega) (by have := S.h30; omega) hb58
      rw [vs_p4 hl, ha4, vs_kbV D _ hsrc, hsW, D.h72, hlm, S.kb_pow F hsrc]
      refine rdAt_of_load ((loadHolds_mul_gen_pow _ _ _ _ _).2 ?_)
      exact hexpT.1 _ hk
    sqE4 := by rw [vs_p4 hl, ha4]
    depth := by rw [vs_w hl (show 265 ∈ vsWVars by decide), D.h265, hdd]
    stack := by rw [wr (j := 3) (k := 0) (n := 286) (by norm_num) (by decide) rfl, hcp0]
    spfSel := by rw [(vs_sel hl D.hm20 D.h288).1, hm]
    oodCh := by
      have := congrArg (·.getD 0 0) Ch.ood
      simpa [cellsList, cellsOfState_zero] using this
    omCur := by rw [(vs_callsV hl).1, h25]; rfl
    busSel := by rw [(vs_busSel hl D.hd20 D.h265).1, hdd]
    busLt := by omega
    tab386 := by rw [t386, ha4]
    tab604 := by rw [t604, ha4]
    vtSt := by rw [wr (j := 9) (k := 0) (n := 647) (by norm_num) (by decide) rfl, hvt0]
    vtCur := by rw [wr (j := 9) (k := 1) (n := 648) (by norm_num) (by decide) rfl, hvt1]
    tau := h653
    loopIf := by
      rw [(vs_callsV hl).2.2.1, ← (vs_callsV hl).2.1, h653]
      simp only [ne_eq, vs_one_add_eq_zero, not_iff_not]
      constructor
      · intro h; exact gen_pow_eq_iff hτ30 (by norm_num) (h.trans (pow_zero gen).symm)
      · intro h; rw [h, pow_zero]
    one659 := (vs_callsV hl).2.2.2.1
    kcCur := by
      rw [(vs_callsV hl).2.2.2.2.1, ← vs_w (rd := rd) (w := vsWo kw bs ra outs) (args := args) hl (show 652 ∈ vsWVars by decide),
        wr (j := 9) (k := 5) (n := 652) (by norm_num) (by decide) rfl, hvt5, ChildSegs.cL, vs_ptr_add,
        show guest_const% KECCAK_OUT_POOL - Tables.nBusClaims = 102 by decide]
    tab667 := by rw [t667, ha4] }

end

end
end LeanVM.Guest.Functions.VerifySub
