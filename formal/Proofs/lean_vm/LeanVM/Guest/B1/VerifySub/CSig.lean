/-
  LeanVM.Guest.B1.VerifySub.CSig

  `verify_sub`'s honest valuation on an honest child: what the body needs of the memory and the
  oracle (`VsSecData`) and the values its frames pass (`VsBodyVals`), from the child's segments, the
  own buffers, the callees' results and the permutations' computed runs.
-/

module

public import LeanVM.Guest.B1.VerifySub.C.Body
public import LeanVM.Guest.B1.VerifySub.C.Calls
public import LeanVM.Guest.B1.VerifySub.C.Obl
public import LeanVM.Guest.B1.VerifySub.KidsV
public import LeanVM.Guest.B1.VerifySub.C.Sponge
import LeanVM.Guest.B1.VerifySub.H.KidsB
import LeanVM.Guest.B1.VerifySub.Mid
import LeanVM.Guest.B1.Fs.LeafPlaced
import Mathlib.Data.List.GetD
import Mathlib.Algebra.CharP.Two
import LeanVM.Guest.B1.Digest.PairComplete
import LeanVM.Guest.LitRef
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«verify_sub»

/-!
# The honest valuation's data

On an honest child (`S : ChildSegs`), the oracle `vsWo 0 bs ra outs` (`C/Oracle`) gives:

* `vs_secData`: `VsSecData`, from the own buffers' words (`VsOwnShape`), the exponent tables, the frame
  runs, the callees' results (`vs_outsV`, and two of `verify_tables`' results), the facts of the child's
  run `VsRunFacts` and `VsSigFacts`, and the permutations' runs `VsChain`;
* `vs_bodyVals`: `VsBodyVals`, the values the frames of the non-slot callees pass;
* `vs_limbExact`: the limb hints are exact, the valuation evaluates them.

The oracle needs no words of its own: every hint is evaluated, and a `KECCAK`'s outputs are computed by
the valuation, `VsChain` says they are the honest sponge's.
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Node LeanVM.Core.Memory LeanVM.Guest.Memory LeanVM.Guest.B1.Fwd
open LeanVM.Guest.B1.Main (MemL)

@[expose] public section

/-! ## The oracle's words -/

/-- An allocation's oracle word is the pointer to its buffer. -/
theorem vsWo_alloc (kw : ℕ → E) (bs : List ℕ) (ra : ℕ × ℕ × ℕ) (outs : List (List E × Main.Layout)) {i a : ℕ}
    (hi : i < 17) (ha : vsAllocVars.getD i 0 = a) : vsWo kw bs ra outs a = ptr (bs.getD i 0) := by
  subst ha
  obtain ⟨hm, hx, -⟩ := vsWo_allocIdx i hi
  rw [vsWo, ite_eq_left_of_eq_true _ _ (eq_true hm), hx]

/-- A callee's return's oracle word is its result's word. -/
theorem vsWo_ret {rd : Reader} {args : List E} (hl : args.length = 6) (kw : ℕ → E) (bs : List ℕ)
    (ra : ℕ × ℕ × ℕ) (outs : List (List E × Main.Layout)) {j k a : ℕ} (hj : j < 14)
    (hk : k < (vsRetVarsV.getD j []).length) (ha : (vsRetVarsV.getD j []).getD k 0 = a) :
    vsWo kw bs ra outs a = (outs.getD j ([], [])).1.getD k 0 := by
  have hk6 : k < 6 :=
    Nat.lt_of_lt_of_le hk ((by decide : ∀ j < 14, (vsRetVarsV.getD j []).length ≤ 6) j hj)
  subst ha
  rw [← vs_w (rd := rd) (w := vsWo kw bs ra outs) (args := args) hl (vsWo_retIdx j hj k hk6 hk).2.2.2]
  exact vs_oracle_ret kw bs ra outs hl hj hk

/-- A frame run's oracle word is the pointer to the run. -/
theorem vsWo_runs (kw : ℕ → E) (bs : List ℕ) (ra : ℕ × ℕ × ℕ) (outs : List (List E × Main.Layout)) :
    vsWo kw bs ra outs 366 = ptr ra.1 ∧ vsWo kw bs ra outs 524 = ptr ra.2.1 ∧
      vsWo kw bs ra outs (val% «verify_sub» "sumcheck_target~1") = ptr ra.2.2 := by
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

/-- A load past a buffer's first word `o`, inside it. -/
theorem vs_ldAt {rd : Reader} {p : ℕ} {xs : List E} (h : ReadsAt rd (ptr p) xs) {o k : ℕ}
    (hk : o + k < xs.length) : ∃ v, LoadHolds rd (ptr (p + o)) k v :=
  ⟨_, by rw [ptr_add, loadHolds_mul_gen_pow]; exact vs_rdg h hk⟩

theorem vs_prod_gen (l : List ℕ) : (l.map (gen ^ ·)).prod = gen ^ l.sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.prod_cons, List.sum_cons, ih, pow_add]

/-- The claims the target batches sit in `claim_pool` or among the tables' evaluations. -/
theorem vsKept_at : ∀ i < vsBatched,
    ((vsClaimAt (vsKept i)).1 = 6 ∧ (vsClaimAt (vsKept i)).2 < lit% Tables.nClaims) ∨
      ((vsClaimAt (vsKept i)).1 = 573 ∧ (vsClaimAt (vsKept i)).2 < Tables.nColEvals) := by
  decide +kernel

/-- The exponent tables' words give `ExpTables`. -/
theorem vs_expTables {rd : Reader} {sqE : ℕ} (hexp : MemL rd (vsExpLin sqE)) : ExpTables rd (ptr sqE) := by
  have hr : ∀ o < 1262, LoadHolds rd (ptr sqE) o (expTabWord o) := by
    intro o ho
    have := hexp _ List.mem_cons_self o (by rw [length_expTabAllWords]; exact ho)
    simpa [expTabAllWords] using this
  exact ((expTabAll_iff rd _).2 hr).1

set_option maxRecDepth 20000 in
/-- **The limb hints are exact** on the honest valuation: it evaluates them. -/
theorem vs_limbExact {rd : Reader} {w : ℕ → E} {args : List E} (hl : args.length = 6) :
    ∀ a ∈ vsLimbHints, a.Exact rd (vsσ rd w args) := by
  intro a ha
  obtain ⟨k, hk, rfl⟩ := List.mem_map.1 ha
  rw [List.mem_range] at hk
  have hh : ∀ k < 9, stmtsEqb [.atom (.hint (.limbs (.n (if k < 8 then vsRB k + 2 else 370))
      [.n (if k < 8 then vsRB k + 3 else 371)]))] ((vsCPre.drop (vsPkPos k)).take 1) = true := by
    decide +kernel
  have hg := vs_goodL (rd := rd) (w := w) hl (hh k hk) _ List.mem_cons_self
  simp only [GoodS, Good] at hg
  have e := hg 0 (by simp)
  simp only [List.getElem_cons_zero, limbAt] at e
  simp [Atom.Exact, Hint.Exact, e]

/-! ## What the honest child gives -/

/-- **Facts of an honest child's run** the valuation reads, beyond `VsRunFacts`. -/
structure VsSigFacts {bytecode : List K} {iv : Digest256} {c : Child} (S : ChildSegs bytecode iv c) : Prop where
  hs31 : ∀ h ∈ S.hs, h < 31
  hτ : S.hs.getD 5 0 = S.τ
  hμ : S.μs = max 16 (log2Ceil (Tables.stackTotal S.kappas))
  hxsO : S.xsO.length = 1
  hxsB : S.xsB.length = 0
  hzl : S.rG.2.1.length = S.d
  hxsT : Tables.nColEvals ≤ S.xsT.length

/-- **The own buffers' words the valuation reads**, in `vsAllocVars`' order. -/
structure VsOwnShape {bytecode : List K} {iv : Digest256} {c : Child} (S : ChildSegs bytecode iv c)
    (own : List (List E)) : Prop where
  pool : (own.getD 0 []).length = lit% Tables.nClaims
  stream : own.getD 1 [] = vsStreamW (Coverage.childStream bytecode iv c)
  rows : own.getD 2 [] = S.rowsN.map eOfNat
  dims : own.getD 3 [] = vsDimsW S.logMem S.hs
  kb : own.getD 4 [] = vsKbW S.logMem S.hs
  zeta : own.getD 5 [] = S.rG.2.1
  bcp : own.getD 7 [] = S.wb.1
  tree : own.getD 8 [] = vsTreeW S.wb.1
  idx : own.getD 10 [] = (List.range 34).map fun t ↦ word (vsIdxWords.getD t 0) 0
  maps : own.getD 15 [] = S.rchs
  ctab : own.getD 16 [] = ringCoefficients (S.rchs.take ringMapWidth) (S.rchs.drop ringMapWidth)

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

/-- The stream buffer's words before the stream's end are the stream's. -/
theorem streamW_getD_of {k : ℕ} (hk : k < (Coverage.childStream bytecode iv c).length) :
    (vsStreamW (Coverage.childStream bytecode iv c)).getD k 0 = (Coverage.childStream bytecode iv c).getD k 0 := by
  rw [vsStreamW, List.getD_append _ _ _ _ hk]

theorem stream_length :
    10 + S.xsO.length + S.xsB.length + S.xsG.length + S.xsT.length + S.xsK.length + S.xsR.length ≤
      (Coverage.childStream bytecode iv c).length := by
  have := S.sizeWords_length
  simp only [S.hstream, List.length_append, List.length_cons, List.length_nil] at this ⊢
  omega

theorem streamW_length :
    10 + S.xsO.length + S.xsB.length + S.xsG.length + S.xsT.length + S.xsK.length + S.xsR.length ≤
      (vsStreamW (Coverage.childStream bytecode iv c)).length := by
  have := S.stream_length
  simp only [vsStreamW, List.length_append, List.length_replicate] at this ⊢
  omega

/-- The root's halves are the stream buffer's words `8` and `9`. -/
theorem streamW_root :
    (vsStreamW (Coverage.childStream bytecode iv c)).getD 8 0 = S.x0 ∧
      (vsStreamW (Coverage.childStream bytecode iv c)).getD 9 0 = S.x1 := by
  have := S.stream_length
  rw [streamW_getD_of (bytecode := bytecode) (iv := iv) (c := c) (by omega),
    streamW_getD_of (bytecode := bytecode) (iv := iv) (c := c) (by omega), sp_streamHead S (by omega),
    sp_streamHead S (by omega), show (8 : ℕ) = 8 + 0 from rfl, show (9 : ℕ) = 8 + 1 from rfl,
    sp_head8 (S := S) 0 (by omega), sp_head8 (S := S) 1 (by omega)]
  exact ⟨rfl, rfl⟩

theorem hs_length : S.hs.length = 6 := by
  show (Tables.tableHeightsOf S.rowsN).length = 6
  simp only [Tables.tableHeightsOf, List.length_zipWith, S.hrowsL]
  rfl

theorem hs_count (F : VsSigFacts S) : S.hs.map Hints.count = S.hs.map (gen ^ ·) :=
  List.map_congr_left fun x hx ↦ by
    have := F.hs31 x hx
    rw [Hints.count, LeanVM.Protocol.Verifier.gpow]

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

/-- **What the body reads of its non-slot callees' results**: the powers of `g`, the out-of-domain
point's state, the Keccak reduction's state, cursor and challenge. -/
theorem vs_outsV (ho : OutsOk (kidsAt (S.kids bs sqE a Q) [] outs) outs) (hlen : outs.length = 14)
    (hLo : MemL rd (outsL (kidsAt (S.kids bs sqE a Q) [] outs) outs)) :
    (outs.getD 0 ([], [])).1 = [gen ^ S.rate] ∧ (outs.getD 1 ([], [])).1 = [gen ^ S.logMem] ∧
      (outs.getD 2 ([], [])).1 = [gen ^ max 0 (log2Ceil S.pushT)] ∧
      (outs.getD 4 ([], [])).1 = [gen ^ max 16 (log2Ceil (Tables.stackTotal S.kappas))] ∧
      ReadsAt rd ((outs.getD 5 ([], [])).1.getD 0 0) (cellsList S.spfFs.state) ∧
      (∃ T : KeccakState, capOf T = capOf S.s6.perm ∧
        ReadsAt rd ((outs.getD 10 ([], [])).1.getD 0 0) (cellsList T)) ∧
      (outs.getD 10 ([], [])).1.getD 1 0 = ptr (ChildSegs.cK S bs) * gen ^ S.xsKk.length ∧
      (outs.getD 10 ([], [])).1.getD 2 0 = S.s6.squeeze.1 := by
  have ek : ∀ j, kidAt (S.kids bs sqE a Q) [] outs j = (S.kids bs sqE a Q).getD j noKid (outs.take j) :=
    fun j ↦ vs_kidAt_take _ _ _
  have hO : ∀ j < 14, (kidAt (S.kids bs sqE a Q) [] outs j).taken = true →
      (kidAt (S.kids bs sqE a Q) [] outs j).Out (outs.getD j ([], [])).1 (outs.getD j ([], [])).2 :=
    fun j hj ht ↦ vs_outAt S ho hlen hj ht
  have hM : ∀ j < 14, (kidAt (S.kids bs sqE a Q) [] outs j).taken = true → MemL rd (outs.getD j ([], [])).2 :=
    fun j hj ht ↦ memL_outsL_at hLo j (by rw [S.kids_length]; exact hj) (by omega) ht
  have h0 : Returns [gen ^ S.rate] (outs.getD 0 ([], [])).1 (outs.getD 0 ([], [])).2 := by
    have h := hO 0 (by norm_num) (by rw [ek]; rfl); rw [ek] at h; exact h
  have h1 : Returns [gen ^ S.logMem] (outs.getD 1 ([], [])).1 (outs.getD 1 ([], [])).2 := by
    have h := hO 1 (by norm_num) (by rw [ek]; rfl); rw [ek] at h; exact h
  have h2 : Returns [gen ^ max 0 (log2Ceil S.pushT)] (outs.getD 2 ([], [])).1 (outs.getD 2 ([], [])).2 := by
    have h := hO 2 (by norm_num) (by rw [ek]; rfl); rw [ek] at h; exact h
  have h4 : Returns [gen ^ max 16 (log2Ceil (Tables.stackTotal S.kappas))] (outs.getD 4 ([], [])).1
      (outs.getD 4 ([], [])).2 := by
    have h := hO 4 (by norm_num) (by rw [ek]; rfl); rw [ek] at h; exact h
  have h5 : RunOut S.spfFs.state [] [] (outs.getD 5 ([], [])).1 (outs.getD 5 ([], [])).2 := by
    have h := hO 5 (by norm_num) (by rw [ek]; rfl); rw [ek] at h; exact h
  have h10 : StOut S.s6.perm [] [ptr (ChildSegs.cK S bs) * gen ^ S.xsKk.length, S.s6.squeeze.1]
      (outs.getD 10 ([], [])).1 (outs.getD 10 ([], [])).2 := by
    have h := hO 10 (by norm_num) (by rw [ek]; rfl); rw [ek] at h; exact h
  have m5 := hM 5 (by norm_num) (by rw [ek]; rfl)
  have m10 := hM 10 (by norm_num) (by rw [ek]; rfl)
  obtain ⟨q, hq, hL⟩ := h5
  obtain ⟨q', T, hcap, hq', hL'⟩ := h10
  refine ⟨h0.1, h1.1, h2.1, h4.1, ?_, ⟨T, hcap, ?_⟩, by rw [hq']; rfl, by rw [hq']; rfl⟩
  · rw [hq]; exact m5 _ (by rw [hL]; exact List.mem_singleton_self _)
  · rw [hq']; exact m10 _ hL'

end

/-! ## The data -/

section
variable {bytecode : List K} {iv : Digest256} {c : Child} (S : ChildSegs bytecode iv c)
  (H : VsRunFacts S) (F : VsSigFacts S) {bs : List ℕ} (ra : ℕ × ℕ × ℕ)
  {outs : List (List E × Main.Layout)} {sqE : ℕ} {args : List E} (hl : args.length = 6)
  (hargs : ∀ i < 4, (args.getD i 0).limb 2 = 0)
  (ha4 : args.getD 4 0 = ptr sqE) {rd : Reader} {κ : ℕ} (hκ : 14 ≤ κ) (hlow : LowDef κ rd)
  {own : List (List E)} (Ow : VsOwnShape S own) (hown : ∀ i < 17, ReadsAt rd (ptr (bs.getD i 0)) (own.getD i []))
  (hexp : MemL rd (vsExpLin sqE))
  (hfr : ReadsAt rd (ptr ra.1) (cellsList S.oodSt) ∧ ReadsAt rd (ptr ra.2.1) (cellsList S.s3.state) ∧
    ReadsAt rd (ptr ra.2.2) (cellsList S.s7.perm))
  (O : (outs.getD 0 ([], [])).1 = [gen ^ S.rate] ∧ (outs.getD 1 ([], [])).1 = [gen ^ S.logMem] ∧
      (outs.getD 2 ([], [])).1 = [gen ^ max 0 (log2Ceil S.pushT)] ∧
      (outs.getD 4 ([], [])).1 = [gen ^ max 16 (log2Ceil (Tables.stackTotal S.kappas))] ∧
      ReadsAt rd ((outs.getD 5 ([], [])).1.getD 0 0) (cellsList S.spfFs.state) ∧
      (∃ T : KeccakState, capOf T = capOf S.s6.perm ∧
        ReadsAt rd ((outs.getD 10 ([], [])).1.getD 0 0) (cellsList T)) ∧
      (outs.getD 10 ([], [])).1.getD 1 0 = ptr (ChildSegs.cK S bs) * gen ^ S.xsKk.length ∧
      (outs.getD 10 ([], [])).1.getD 2 0 = S.s6.squeeze.1)
  (hvt5 : (outs.getD 7 ([], [])).1.getD 5 0 = ptr (ChildSegs.cE S bs))
  (hout : ReadsAt rd (args.getD 5 0) (S.rG.2.1.take 19 ++ own.getD 7 [] ++ [(outs.getD 7 ([], [])).1.getD 3 0]))
  (Ch : VsChain S (vsσ rd (vsWo 0 bs ra outs) args))

include H F hl hargs ha4 hκ hlow Ow hown hexp hfr O hvt5 hout Ch

set_option maxRecDepth 100000 in
/-- **The honest valuation's data on an honest child.** -/
noncomputable def vs_secData : VsSecData rd (vsWo 0 bs ra outs) args := by
  have hd := H.hd
  have ob : ∀ {i n : ℕ}, i < 17 → vsAllocVars.getD i 0 = n → ReadsAt rd (vsWo 0 bs ra outs n) (own.getD i []) :=
    fun hi hn ↦ by rw [vsWo_alloc _ _ _ _ hi hn]; exact hown _ hi
  have wr : ∀ {j k n : ℕ}, j < 14 → k < (vsRetVarsV.getD j []).length → (vsRetVarsV.getD j []).getD k 0 = n →
      vsWo 0 bs ra outs n = (outs.getD j ([], [])).1.getD k 0 :=
    fun hj hk hn ↦ vsWo_ret (rd := rd) hl _ _ _ _ hj hk hn
  obtain ⟨o0, o1, o2, o4, o5, o10, -, -⟩ := O
  obtain ⟨r363, r521, r1977⟩ := vsWo_runs 0 bs ra outs
  have hS : ReadsAt rd (ptr (bs.getD 1 0)) (vsStreamW (Coverage.childStream bytecode iv c)) := by
    have := hown 1 (by norm_num); rwa [Ow.stream] at this
  have := F.hxsO; have := F.hxsB; have := F.hxsT
  have hSl := S.streamW_length
  have h112 : vsWo 0 bs ra outs 112 = gen ^ S.rate := by
    rw [wr (j := 0) (k := 0) (n := 112) (by norm_num) (by decide) rfl, o0]; rfl
  have h120 : vsWo 0 bs ra outs 120 = gen ^ S.logMem := by
    rw [wr (j := 1) (k := 0) (n := 120) (by norm_num) (by decide) rfl, o1]; rfl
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
    hargs := hargs
    hroot := by rw [S.streamW_root.1, S.streamW_root.2]; exact S.hx01
    rate := S.rate
    logMem := S.logMem
    hr1 := S.hr1
    hr4 := S.hr4
    hlm1 := S.hlm1
    hlm30 := S.h30
    h112 := h112
    h120 := h120
    hsW := S.hs.map Hints.count
    hsWl := by simp [S.hs_length]
    hdims := by
      have hr := ob (i := 3) (n := 119) (by norm_num) rfl
      rwa [Ow.dims, vsDimsW, ← h120] at hr
    hkb := by
      have hr := ob (i := 4) (n := 131) (by norm_num) rfl
      rwa [Ow.kb, vsKbW, ← h120] at hr
    hpush := fun b hb ↦ by
      have hsrc := blockKappaSrc_lt b hb
      have hk := pushKappa_lt (logMem := S.logMem) (hs := S.hs) (fun x hx ↦ by have := F.hs31 x hx; omega)
        (by have := S.h30; omega) hb
      rw [ha4, h120, S.kb_pow F hsrc]
      simp only [loadHolds_mul_gen_pow]
      exact ⟨_, hexpT.1 _ hk⟩
    hτK := by rw [S.hs5 F]; exact gen_pow_isInK _
    m := S.μs
    d := S.d
    hm20 := S.hmu20
    hm32 := S.hmu32
    hd20 := hd.1
    hd33 := by omega
    h339 := by rw [wr (j := 4) (k := 0) (n := 342) (by norm_num) (by decide) rfl, o4, F.hμ]; rfl
    h316 := by rw [wr (j := 2) (k := 0) (n := 319) (by norm_num) (by decide) rfl, o2, H.hdE, Nat.zero_max]; rfl
    hfr1 := by rw [r363, Ch.ood]; exact hfr.1
    hfr2 := by rw [r521, Ch.bus]; exact hfr.2.1
    hfr3 := by rw [r1977, Ch.lam]; exact hfr.2.2
    hbcp := by
      have hr := ob (i := 7) (n := 404) (by norm_num) rfl
      rwa [Ow.bcp, ← Ch.bcp] at hr
    htree := fun t h1 h2 i hi ↦ by
      have hr := ob (i := 8) (n := 453) (by norm_num) rfl
      rw [Ow.tree] at hr
      have hl : (vsTreeW S.wb.1).length = 2 ^ (busBits + 1) - 2 := vsTreeW_length S.wb_length
      have h := vs_rdg hr (k := 2 ^ t - 2 + i) (by
        rw [hl]
        have : 2 ^ t ≤ 2 ^ busBits := Nat.pow_le_pow_right (by norm_num) h2
        have : 2 ≤ 2 ^ t := by
          calc 2 = 2 ^ 1 := rfl
            _ ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) h1
        rw [pow_succ]; omega)
      rwa [vsTreeW_getD S.wb_length h1 h2 hi, ← Ch.bcp] at h
    hst1 := fun j hj ↦ by
      rw [wr (j := 5) (k := 0) (n := 367) (by norm_num) (by decide) rfl]
      exact ⟨_, ptrAt_of_reads o5 j hj, sp_capLimb _ j⟩
    hst2 := fun j hj ↦ by
      rw [wr (j := 10) (k := 0) (n := 586) (by norm_num) (by decide) rfl]
      obtain ⟨T, -, o10⟩ := o10
      exact ⟨_, ptrAt_of_reads o10 j hj, sp_capLimb _ j⟩
    hidx := by
      have hr := ob (i := 10) (n := 531) (by norm_num) rfl
      rwa [Ow.idx] at hr
    hmaps := by
      have hr := ob (i := 15) (n := 850) (by norm_num) rfl
      rwa [Ow.maps, ← Ch.maps] at hr
    hct := by
      have hr := ob (i := 16) (n := 851) (by norm_num) rfl
      rwa [Ow.ctab, ← Ch.ctab] at hr
    hcl := fun i hi ↦ by
      rcases vsKept_at i hi with ⟨h6, hlt⟩ | ⟨h570, hlt⟩
      · rw [h6]
        have hr := ob (i := 0) (n := 6) (by norm_num) rfl
        exact ⟨_, vs_rdg hr (by rw [Ow.pool]; exact hlt)⟩
      · have e : ChildSegs.cE S bs = bs.getD 1 0 + (11 + S.xsG.length + S.xsT.length - Tables.nColEvals) := by
          have := F.hxsT
          unfold ChildSegs.cE ChildSegs.cT ChildSegs.cG vb
          generalize Tables.nColEvals = N at *
          omega
        rw [h570, wr (j := 7) (k := 5) (n := 573) (by norm_num) (by decide) rfl, hvt5, e]
        have := F.hxsT
        generalize Tables.nColEvals = N at *
        exact vs_ldAt hS (by omega)
    zs := own.getD 5 []
    hzl := by rw [Ow.zeta, F.hzl]; omega
    hz := ob (i := 5) (n := 320) (by norm_num) rfl
    al := own.getD 7 []
    hall := by rw [Ow.bcp, S.wb_length]; rfl
    hal := ob (i := 7) (n := 404) (by norm_num) rfl
    hout := by
      rw [wr (j := 7) (k := 3) (n := 571) (by norm_num) (by decide) rfl, Ow.zeta]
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
  (F : VsSigFacts S) {bs : List ℕ} (ra : ℕ × ℕ × ℕ)
  {outs : List (List E × Main.Layout)} {sqE : ℕ} {args : List E} {rd : Reader} {kw : ℕ → E}
  (D : VsSecData rd (vsWo kw bs ra outs) args) (ha4 : args.getD 4 0 = ptr sqE)
  {own : List (List E)} (Ow : VsOwnShape S own) (hdW : D.ws = own.getD 1 []) (hlm : D.logMem = S.logMem)
  (hsW : D.hsW = S.hs.map Hints.count) (hm : D.m = S.μs) (hdd : D.d = S.d)
  (hexp : MemL rd (vsExpLin sqE))
  (hcp0 : (outs.getD 3 ([], [])).1.getD 0 0 = gen ^ Tables.stackTotal S.kappas)
  (hvt0 : (outs.getD 7 ([], [])).1.getD 0 0 = ptr (stAt (outs.getD 7 ([], [])) 0))
  (hvt1 : (outs.getD 7 ([], [])).1.getD 1 0 = ptr (ChildSegs.cK S bs))
  (hvt4 : (outs.getD 7 ([], [])).1.getD 4 0 = S.H.rWord)
  (hvt5 : (outs.getD 7 ([], [])).1.getD 5 0 = ptr (ChildSegs.cE S bs))
  (Ch : VsChain S (vsσ rd (vsWo kw bs ra outs) args))

include F D ha4 Ow hdW hlm hsW hm hdd hexp hcp0 hvt0 hvt1 hvt4 hvt5 Ch

set_option maxRecDepth 100000 in
/-- **The values the frames of the non-slot callees pass**, on an honest child. -/
theorem vs_bodyVals : VsBodyVals S bs sqE outs (vsσ rd (vsWo kw bs ra outs) args) := by
  have hl := D.hl
  have wr : ∀ {j k n : ℕ}, j < 14 → k < (vsRetVarsV.getD j []).length → (vsRetVarsV.getD j []).getD k 0 = n →
      vsσ rd (vsWo kw bs ra outs) args (.n n) = (outs.getD j ([], [])).1.getD k 0 := fun hj hk hn ↦ by
    subst hn; exact vs_oracle_ret kw bs ra outs hl hj hk
  have h25 : vsWo kw bs ra outs 25 = ptr (bs.getD 1 0) := vsWo_alloc _ _ _ _ (i := 1) (a := 25) (by norm_num) rfl
  have hws : ∀ k < 8, vsσ rd (vsWo kw bs ra outs) args (.n (vsWv k)) =
      (sizeWords S.logMem S.rowsN S.rate).getD k 0 := fun k hk ↦ by
    rw [vs_ws hl (by omega), Digest.rdAt_of_load (D.hws k (by omega)), hdW, Ow.stream, S.streamW_getD hk]
  have h571 : vsσ rd (vsWo kw bs ra outs) args (.n 574) = gen ^ S.τ := by
    rw [(vs_callsV hl).2.1, Digest.rdAt_of_load (vs_rdg D.hdims (k := 6) (by simp [D.hsWl])), List.getD_cons_succ,
      hsW, S.hs5 F]
  have hτ30 : S.τ < 2 ^ 40 := by
    have hmem : S.hs.getD 5 0 ∈ S.hs := by
      rw [List.getD_eq_getElem _ _ (by rw [S.hs_length]; norm_num)]; exact List.getElem_mem _
    have := F.hs31 _ hmem
    rw [F.hτ] at this
    omega
  have hexpT := vs_expTables hexp
  refine {
    rate := by
      have := hws 7 (by norm_num)
      rw [show vsWv 7 = 103 from rfl] at this
      rw [this, sizeWords, List.getD_append_right _ _ _ _ (by simp [S.hrowsL])]
      simp [S.hrowsL]
    logMem := by
      have := hws 0 (by norm_num)
      rw [show vsWv 0 = 27 from rfl] at this
      rw [this]; rfl
    push := by
      have hp := vs_pushProd (rd := rd) (w := vsWo kw bs ra outs) hl 59 (by rw [nPush_eq]; norm_num)
      refine hp.trans ?_
      rw [show 59 + 1 = nPush by rw [nPush_eq], ChildSegs.pushT, ← vs_prod_gen, List.map_map]
      refine congrArg List.prod (List.map_congr_left ?_)
      intro b hb
      have hb := List.mem_range.1 hb
      have hsrc := blockKappaSrc_lt b hb
      have hk := pushKappa_lt (logMem := S.logMem) (hs := S.hs) (fun x hx ↦ by have := F.hs31 x hx; omega)
        (by have := S.h30; omega) hb
      rw [vs_p4 hl, ha4, vs_kbV D _ hsrc, hsW, D.h120, hlm, S.kb_pow F hsrc]
      refine Digest.rdAt_of_load ((loadHolds_mul_gen_pow _ _ _ _ _).2 ?_)
      exact hexpT.1 _ hk
    sqE4 := by rw [vs_p4 hl, ha4]
    depth := by rw [vs_w hl (show 319 ∈ vsWVars by decide), D.h316, hdd]
    stack := by rw [wr (j := 3) (k := 0) (n := 340) (by norm_num) (by decide) rfl, hcp0]
    spfSel := by rw [(vs_sel hl D.hm20 D.h339).1, hm]
    oodCh := Ch.oodCh
    gkrCur := by rw [(vs_callsV hl).1, h25, ← ptr_add]; rfl
    vtSt := by rw [wr (j := 7) (k := 0) (n := 568) (by norm_num) (by decide) rfl, hvt0]
    vtCur := by rw [wr (j := 7) (k := 1) (n := 569) (by norm_num) (by decide) rfl, hvt1]
    rWord := by rw [wr (j := 7) (k := 4) (n := 572) (by norm_num) (by decide) rfl, hvt4]
    tau := h571
    loopIf := by
      rw [(vs_callsV hl).2.2.1, ← (vs_callsV hl).2.1, h571]
      simp only [ne_eq, vs_one_add_eq_zero, not_iff_not]
      constructor
      · intro h; exact gen_pow_eq_iff hτ30 (by norm_num) (h.trans (pow_zero gen).symm)
      · intro h; rw [h, pow_zero]
    one577 := (vs_callsV hl).2.2.2.1
    kcCur := by
      rw [(vs_callsV hl).2.2.2.2, ← vs_w (rd := rd) (w := vsWo kw bs ra outs) (args := args) hl
          (show 573 ∈ vsWVars by decide),
        wr (j := 7) (k := 5) (n := 573) (by norm_num) (by decide) rfl, hvt5, ChildSegs.cL, ptr_add,
        show guest_const% KECCAK_OUT_POOL - Tables.nBusClaims = lit% Tables.virtEval by decide] }

end

end
end LeanVM.Guest.B1.VerifySub
