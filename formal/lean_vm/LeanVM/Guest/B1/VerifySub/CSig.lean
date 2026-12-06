/-
  LeanVM.Guest.B1.VerifySub.CSig

  `verify_sub`'s honest valuation on an honest child: what the body needs of the memory and the
  oracle (`VsSecData`), from the child's segments, the own buffers and the callees' results.
-/

module

public import LeanVM.Guest.B1.VerifySub.C.Body
public import LeanVM.Guest.B1.VerifySub.H.Lin
import LeanVM.Guest.B1.VerifySub.H.KFacts
import LeanVM.Guest.B1.VerifySub.H.KidsB
import LeanVM.Guest.B1.VerifySub.H.Sig
public import LeanVM.Guest.B1.VerifySub.H.Kids
import LeanVM.Guest.B1.VerifySub.H.Keccak
import LeanVM.Guest.B1.VerifySub.H.Vt
import LeanVM.Guest.B1.VerifySub.H.Runs
import LeanVM.Guest.B1.VerifySub.Mid

/-!
# The honest valuation's data

On an honest child (`S : ChildSegs`), with the own buffers `S.ownW` at the bump allocator's
bases `bs`, the caller's words `Lin` (the exponent tables at `sqE`, the deferred claim's cells
at `outE`) and the callees' results `outs` (`VsOuts`) in memory, the oracle `vsW S.gw bs outs`
(allocations at `bs`, returns from `outs`) gives `VsSecData` (`vs_sig`): the stream's words, the
buffers' honest words and the callees' powers of `g`.
-/

/-!
# The callees' results

`VsOuts S bs sqE outs`: the fourteen callees' results, read from `S.kids`' `Out`s; `verify_tables`'
at the GKR leaves `verify_bus_gkr` returned. `vs_outs`: callees whose results satisfy their `Out`s
(`OutsOk`) have these.
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Node LeanVM.Guest.Memory

@[expose] public section

/-- **The callees' results.** -/
structure VsOuts {bytecode : List K} {iv : Digest256} {c : Child} (S : ChildSegs bytecode iv c)
    (bs : List ℕ) (sqE : ℕ) (outs : List (List E × Main.Layout)) : Prop where
  len : outs.length = 14
  o0 : (outs.getD 0 ([], [])).1 = [gen ^ S.rate]
  o1 : (outs.getD 1 ([], [])).1 = [gen ^ S.logMem]
  o2 : (outs.getD 2 ([], [])).1 = [gen ^ max 0 (log2Ceil S.pushT)]
  o3 : Tables.cpOut S.logMem S.hs (outs.getD 3 ([], [])).1 (outs.getD 3 ([], [])).2
  o4 : (outs.getD 4 ([], [])).1 = [gen ^ max 16 (log2Ceil (Tables.stackTotal S.kappas))]
  o5 : (outs.getD 5 ([], [])).1 = S.sZ.cap
  o6 : (outs.getD 6 ([], [])).1 = [cellsOfState S.busSt false 0, cellsOfState S.busSt false 1] ++
    capOf S.busSt ++ [ptr (vb bs 1) * gen ^ 11 * gen ^ 2]
  o7 : (outs.getD 7 ([], [])).1 = [0]
  o8 : Tables.VbgOut S.s4.cap (ptr (ChildSegs.cG bs) * gen ^ S.xsG.length) S.rG.2.2
    (outs.getD 8 ([], [])).1 (outs.getD 8 ([], [])).2
  o9 : (outs.getD 9 ([], [])).1 = S.H.retsH (S.vtB bs sqE (S.leavesB (outs.take 9)))
  o10 : (outs.getD 10 ([], [])).1 =
    capOf S.s6.perm ++ [ptr (S.cK bs) * gen ^ S.xsK.length, S.kOut.value]
  o11 : (outs.getD 11 ([], [])).1 =
    [ringTarget S.kc.2.2 (S.rchs.take ringMapWidth) (S.rchs.drop ringMapWidth)]
  o12 : vsOsOut S.μs S.w (outs.getD 12 ([], [])).1 (outs.getD 12 ([], [])).2
  o13 : (outs.getD 13 ([], [])).1 = []
  term : S.termOk (outs.take 13)

theorem take_getD {α : Type} (l : List α) (d : α) {m n : ℕ} (h : m < n) :
    (l.take n).getD m d = l.getD m d := by
  simp [List.getD_eq_getElem?_getD, h]

theorem vs_outs {bytecode : List K} {iv : Digest256} {c : Child} (S : ChildSegs bytecode iv c)
    (bs : List ℕ) (sqE : ℕ) (outs : List (List E × Main.Layout)) (hl : outs.length = 14)
    (ho : OutsOk (kidsAt (S.kids bs sqE) [] outs) outs) : VsOuts S bs sqE outs := by
  have h := fun m (hm : m < 13) ↦ outsOk_at ho m (by rw [S.kids_length]; omega) (by omega)
  have r : ∀ {a b : List E} {L : Main.Layout}, Returns a b L → b = a := fun h ↦ h.1
  have h3 := h 3 (by norm_num) rfl
  have h12 := h 12 (by norm_num) rfl
  have hterm : S.termOk (outs.take 13) := by
    refine ⟨?_, ?_⟩
    · show Tables.cpOut S.logMem S.hs ((outs.take 13).getD 3 ([], [])).1
        ((outs.take 13).getD 3 ([], [])).2
      rw [take_getD _ _ (by norm_num)]; exact h3
    · show vsOsOut S.μs S.w ((outs.take 13).getD 12 ([], [])).1
        ((outs.take 13).getD 12 ([], [])).2
      rw [take_getD _ _ (by norm_num)]; exact h12
  have h13 := outsOk_at ho 13 (by rw [S.kids_length]; omega) (by omega)
    (@decide_eq_true _ (Classical.propDecidable _) hterm)
  refine ⟨hl, ?_, ?_, ?_, h3, ?_, ?_, ?_, ?_, h 8 (by norm_num) rfl, ?_, ?_, ?_, h12, ?_, hterm⟩
  · exact r (h 0 (by norm_num) rfl)
  · exact r (h 1 (by norm_num) rfl)
  · exact r (h 2 (by norm_num) rfl)
  · exact r (h 4 (by norm_num) rfl)
  · exact r (h 5 (by norm_num) rfl)
  · exact r (h 6 (by norm_num) rfl)
  · exact r (h 7 (by norm_num) rfl)
  · exact r (h 9 (by norm_num) rfl)
  · exact r (h 10 (by norm_num) rfl)
  · exact r (h 11 (by norm_num) rfl)
  · exact r h13

/-- `verify_sub`'s arguments: the statement's and the IV's digests, the exponent tables'
pointer, the deferred claim's. -/
noncomputable def vsArgs (iv : Digest256) (c : Child) (sqE outE : ℕ) : List E :=
  [(digestHalves (statementDigest iv c.statement)).1,
    (digestHalves (statementDigest iv c.statement)).2, (digestHalves iv).1,
    (digestHalves iv).2, ptr sqE, ptr outE]

theorem vsW_a {gw : E × E} {bs : List ℕ} {outs : List (List E × Main.Layout)} {i a : ℕ} (hi : i < 15)
    (ha : vsAllocVars.getD i 0 = a) : vsW gw bs outs a = ptr (bs.getD i 0) := by
  rw [← ha]; exact vsW_alloc gw bs outs hi

theorem vsW_r {gw : E × E} {bs : List ℕ} {outs : List (List E × Main.Layout)} {j k a : ℕ} (hj : j < 14)
    (hk : k < (vsRetVars.getD j []).length) (ha : (vsRetVars.getD j []).getD k 0 = a) :
    vsW gw bs outs a = (outs.getD j ([], [])).1.getD k 0 := by
  rw [← ha]; exact vsW_ret gw bs outs hj hk

theorem vs_ptr_add (a b : ℕ) : ptr (a + b) = ptr a * gen ^ b := by
  rw [ptr, ptr, gen_pow_eq_ofK, ← ofK_mul, Parameters.addressOfIndex, Parameters.addressOfIndex,
    Parameters.addressOfIndex, pow_add]

theorem vs_streamW_length (st : List E) : Coverage.childStreamCap ≤ (vsStreamW st).length := by
  simp only [vsStreamW, List.length_append, List.length_replicate]
  omega

theorem vs_rdgL {rd : Reader} {p : E} {xs : List E} {k : ℕ} (h : ReadsAt rd p xs)
    (hk : k < xs.length) : ∃ v, LoadHolds rd p k v := ⟨_, h k hk⟩

namespace ChildSegs

variable {bytecode : List K} {iv : Digest256} {c : Child} (S : ChildSegs bytecode iv c)

theorem hs_length : S.hs.length = 6 := heights_length6 S.rowsN S.hrowsL

/-- The stream buffer's first words: the sizes, the root's two, the out-of-domain nonce. -/
theorem stream_words (hbl : bytecode.length = 2 ^ 23) :
    (vsStreamW (Coverage.childStream bytecode iv c)).take 8 = sizeWords S.logMem S.rowsN S.rate ∧
      (vsStreamW (Coverage.childStream bytecode iv c)).getD 0 0 = eOfNat S.logMem ∧
      (vsStreamW (Coverage.childStream bytecode iv c)).getD 7 0 = eOfNat S.rate ∧
      (vsStreamW (Coverage.childStream bytecode iv c)).getD 8 0 = S.x0 ∧ (vsStreamW (Coverage.childStream bytecode iv c)).getD 9 0 = S.x1 ∧
      (vsStreamW (Coverage.childStream bytecode iv c)).getD 10 0 = S.oodN := by
  obtain ⟨a, b, c', d, e, f, hr⟩ : ∃ a b c d e f, S.rowsN = [a, b, c, d, e, f] := by
    have := S.hrowsL
    match h : S.rowsN, this with
    | [a, b, c, d, e, f], _ => exact ⟨a, b, c, d, e, f, rfl⟩
  rw [S.stream_eq hbl]
  simp [sizeWords, hr]

/-- The stream buffer's words at offsets `1 .. 6`: the row counts. -/
theorem stream_rows (hbl : bytecode.length = 2 ^ 23) {i : ℕ} (hi : i < 6) :
    (vsStreamW (Coverage.childStream bytecode iv c)).getD (i + 1) 0 = (S.rowsN.map eOfNat).getD i 0 := by
  rw [S.stream_eq hbl]
  simp only [sizeWords, List.append_assoc, List.cons_append, List.getD_cons_succ]
  rw [List.getD_append _ _ _ _ (by simp [S.hrowsL]; omega)]

/-- The stack's log, as `log2_ceil_in_the_exponent` returns it. -/
theorem μs_eq (hbl : bytecode.length = 2 ^ 23) :
    S.μs = max 16 (log2Ceil (Tables.stackTotal S.kappas)) := by
  show S.layout.stackLog = _
  rw [S.hlayout, stackLog_eq hbl]
  rfl

/-- The placed words fill more than half the stack, and no more than it. -/
theorem placed_bounds (hbl : bytecode.length = 2 ^ 23) :
    2 ^ (S.μs - 1) < Tables.stackTotal S.kappas ∧ Tables.stackTotal S.kappas ≤ 2 ^ S.μs := by
  have hμ := S.μs_eq hbl
  have h20 : 20 ≤ S.μs := S.hmu20
  have hlog : log2Ceil (Tables.stackTotal S.kappas) = S.μs := by
    rcases le_total 16 (log2Ceil (Tables.stackTotal S.kappas)) with h | h
    · rw [hμ, max_eq_right h]
    · rw [max_eq_left h] at hμ; omega
  refine ⟨?_, log2Ceil_le_iff.mp hlog.le⟩
  by_contra hn
  have := log2Ceil_le_iff.mpr (not_lt.mp hn)
  omega

/-- The stack's committed lanes: those its placed words fill. -/
theorem stackLanes_placed (hbl : bytecode.length = 2 ^ 23) :
    S.layout.stackLanes = committedLanes (Tables.stackTotal S.kappas) S.μs := by
  show _ = committedLanes _ S.layout.stackLog
  rw [S.hlayout]
  exact stackLanes_eq hbl _ _

/-- `kappa_base`'s words as powers of `g`. -/
theorem kb_pow (hbl : bytecode.length = 2 ^ 23) {s : ℕ} (hs : s < 8) :
    (1 :: gen ^ S.logMem :: S.hs.map Hints.count).getD s 0 =
      gen ^ ([0, S.logMem] ++ S.hs).getD s 0 := by
  rw [S.hs_count hbl]
  rcases s with _ | _ | s
  · simp
  · simp
  · have h6 : s < S.hs.length := by rw [S.hs_length]; omega
    simp only [List.getD_cons_succ, List.cons_append, List.nil_append]
    rw [List.getD_eq_getElem _ _ (by simpa using h6), List.getElem_map,
      List.getD_eq_getElem _ _ h6]

end ChildSegs

/-- **The honest valuation's data on an honest child.** -/
theorem vs_sig {bytecode : List K} (hbl : bytecode.length = 2 ^ 23) {iv : Digest256}
    {c : Child} (S : ChildSegs bytecode iv c) (b sqE outE : ℕ) {Lin : Main.Layout}
    (hexp : ∀ q ∈ vsExpLin sqE, q ∈ Lin) (hout : (outE, BytecodeClaim.toWords c.freshClaim) ∈ Lin)
    {outs : List (List E × Main.Layout)} (O : VsOuts S (bases b (vsSizes)) sqE outs)
    {rd : Reader} {κ : ℕ} (hκ : 14 ≤ κ) (hlow : LowDef κ rd)
    (hB : Main.MemL rd (bufL b (vsSizes) S.ownW)) (hL : Main.MemL rd Lin) :
    Nonempty (VsSecData rd (vsW S.gw (bases b (vsSizes)) outs) (vsArgs iv c sqE outE)) := by
  set bs := bases b (vsSizes) with hbs
  set w := vsW S.gw bs outs with hw
  have own : ∀ i < 15, ReadsAt rd (ptr (bs.getD i 0)) (S.ownW.getD i []) :=
    fun i hi ↦ hB (_, _) (vs_own_mem S b hi)
  have hd := S.d_bounds hbl
  have hhs := S.hs_lt33 hbl
  have wa : ∀ {i a : ℕ}, i < 15 → vsAllocVars.getD i 0 = a → w a = ptr (bs.getD i 0) :=
    fun hi ha ↦ vsW_a hi ha
  have wr : ∀ {j k a : ℕ}, j < 14 → k < (vsRetVars.getD j []).length →
      (vsRetVars.getD j []).getD k 0 = a → w a = (outs.getD j ([], [])).1.getD k 0 :=
    fun hj hk ha ↦ vsW_r hj hk ha
  -- the stream
  have hS : ReadsAt rd (w 25) (vsStreamW (Coverage.childStream bytecode iv c)) := by
    rw [wa (i := 1) (a := 25) (by norm_num) rfl]; exact own 1 (by norm_num)
  have hSl := vs_streamW_length (Coverage.childStream bytecode iv c)
  have hSl' : 8192 ≤ (vsStreamW (Coverage.childStream bytecode iv c)).length := hSl
  -- the sizes
  have h64 : w 64 = gen ^ S.rate := by
    rw [wr (j := 0) (k := 0) (a := 64) (by norm_num) (by decide) rfl, O.o0]; rfl
  have h72 : w 72 = gen ^ S.logMem := by
    rw [wr (j := 1) (k := 0) (a := 72) (by norm_num) (by decide) rfl, O.o1]; rfl
  have hdims : ReadsAt rd (w 71) (w 72 :: S.hs.map Hints.count) := by
    rw [wa (i := 3) (a := 71) (by norm_num) rfl, h72]; exact own 3 (by norm_num)
  have hkb : ReadsAt rd (w 83) (1 :: w 72 :: S.hs.map Hints.count) := by
    rw [wa (i := 4) (a := 83) (by norm_num) rfl, h72]; exact own 4 (by norm_num)
  -- the push blocks' squares
  have hsq0 := hL (sqE, expTabAllWords) (hexp _ (by unfold vsExpLin; exact List.mem_singleton_self _))
  have hsq : ReadsAt rd (ptr sqE) expTabAllWords := by dsimp only at hsq0; exact hsq0
  have hpush : ∀ bk < 54, ∃ v, LoadHolds rd
      ((vsArgs iv c sqE outE).getD 4 0 * (1 :: w 72 :: S.hs.map Hints.count).getD
        (Tables.blockKappaSrc.getD bk 0) 0) (Tables.blockKappaAdj bk) v := by
    intro bk hbk
    have hsrc : Tables.blockKappaSrc.getD bk 0 < 8 := blockKappaSrc_lt bk (by show bk < 153; omega)
    have he := kbase_le hhs (S.h30.trans (by norm_num)) (Tables.blockKappaSrc.getD bk 0)
    have hadj : Tables.blockKappaAdj bk ≤ 19 := by unfold Tables.blockKappaAdj; split <;> omega
    have h0 : Tables.blockKappaAdj bk ≠ 0 → Tables.blockKappaSrc.getD bk 0 = 0 := push_adj bk hbk
    rw [h72, S.kb_pow hbl hsrc, show (vsArgs iv c sqE outE).getD 4 0 = ptr sqE from rfl]
    simp only [loadHolds_mul_gen_pow]
    refine vs_rdgL hsq ?_
    rw [length_expTabAllWords]
    by_cases ha : Tables.blockKappaAdj bk = 0
    · omega
    · rw [h0 ha]; simp; omega
  -- the depths
  have h253 : w 253 = gen ^ S.d := by
    rw [wr (j := 2) (k := 0) (a := 253) (by norm_num) (by decide) rfl, O.o2, S.d_eq hbl]; simp
  have h276 : w 276 = gen ^ S.μs := by
    rw [wr (j := 4) (k := 0) (a := 276) (by norm_num) (by decide) rfl, O.o4, S.μs_eq hbl]; rfl
  -- `ood_value`
  have hood : ∃ v, LoadHolds rd (w 361) 0 v := by
    rw [wa (i := 7) (a := 361) (by norm_num) rfl]
    exact vs_rdgL (xs := [S.oodV]) (own 7 (by norm_num)) (by simp)
  -- `fp_w`
  have o7 := O.o6
  have hfpw : ReadsAt rd (w 386) (w 364 :: ((vsFpwFs w).squeezeN 15).1) := by
    have e313 : w 364 = challengeOf S.busSt := by
      rw [wr (j := 6) (k := 0) (a := 364) (by norm_num) (by decide) rfl, o7, Keccak.challengeOf_cells]; rfl
    have eF : vsFpwFs w = ⟨capOf S.busSt, []⟩ := by
      simp only [vsFpwFs]
      rw [wr (j := 6) (k := 2) (a := 366) (by norm_num) (by decide) rfl,
        wr (j := 6) (k := 3) (a := 367) (by norm_num) (by decide) rfl,
        wr (j := 6) (k := 4) (a := 368) (by norm_num) (by decide) rfl,
        wr (j := 6) (k := 5) (a := 369) (by norm_num) (by decide) rfl,
        wr (j := 6) (k := 6) (a := 370) (by norm_num) (by decide) rfl, o7]
      rfl
    rw [wa (i := 8) (a := 386) (by norm_num) rfl, e313, eF]
    have h8 : ReadsAt rd (ptr (bs.getD 8 0)) S.wb.1 := own 8 (by norm_num)
    rwa [(S.bus_inv hbl).2.2.1] at h8
  -- `col_eval_words`, in the stream
  obtain ⟨hOk, -, -, hxl⟩ := S.H_run hbl
  have hcol : ∀ k < 153, ∃ v, LoadHolds rd (w 617) k v := by
    intro k hk
    have hT := subOf_memL hB (S.sub_xsT b hbl)
    rw [wr (j := 9) (k := 9) (a := 617) (by norm_num) (by decide) rfl, O.o9]
    simp only [Tables.VtHonest.retsH, Fs.squeeze, capOf, List.cons_append, List.nil_append,
      List.getD_cons_succ, List.getD_cons_zero]
    rw [show ofK (addressOfIndex (S.vtB bs sqE (S.leavesB (outs.take 9))).cur) = ptr (S.cT bs) from rfl,
      mul_assoc, mul_assoc, ← pow_succ', ← pow_add]
    simp only [loadHolds_mul_gen_pow]
    exact vs_rdgL hT (by rw [hxl]; show 13 + (3 * S.nT + 1) + k < _; omega)
  -- `claim_pool`
  have hpool : ∀ k ∈ [0, 1, 2, 3, 157, 158], ∃ v, LoadHolds rd (w 6) k v := by
    intro k hk
    rw [wa (i := 0) (a := 6) (by norm_num) rfl]
    have hl : S.H.poolW.length = 159 := by
      simp only [Tables.VtHonest.poolW, Tables.VtHonest.pcW, List.length_append,
        List.length_replicate, List.length_map, hOk.hx4]
      rfl
    refine vs_rdgL (xs := S.H.poolW) (own 0 (by norm_num)) ?_
    rw [hl]; simp only [List.mem_cons, List.not_mem_nil, or_false] at hk; omega
  -- the ring map's nonce, challenges and `c_table`
  have o11 := O.o10
  have hnonce : LoadHolds rd (w 630) 0 S.ringN := by
    rw [wr (j := 10) (k := 5) (a := 630) (by norm_num) (by decide) rfl, o11]
    simp only [capOf, List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero]
    have h := S.sub_stream b (P := sizeWords S.logMem S.rowsN S.rate ++ [S.x0, S.x1] ++
      [S.oodN, S.oodV] ++ [S.busN] ++ S.xsG ++ S.xsT ++ S.xsK) (X := [S.ringN])
      (R := S.xsW ++ streamPad (Coverage.childStream bytecode iv c)) (by rw [S.stream_eq hbl, streamPad]; simp)
    have hr := subOf_memL hB h 0 (by simp)
    simp only [List.length_append, S.sizeWords_length, List.length_cons, List.length_nil] at hr
    rw [show vb bs 1 + (8 + 2 + 2 + 1 + S.xsG.length + S.xsT.length + S.xsK.length) =
      S.cK bs + S.xsK.length by simp only [ChildSegs.cK, ChildSegs.cT, ChildSegs.cG]; omega,
      show ofK (addressOfIndex (S.cK bs + S.xsK.length)) = ptr (S.cK bs) * gen ^ S.xsK.length
        from vs_ptr_add _ _] at hr
    exact hr
  have hK : vsKCap w = capOf S.s6.perm := by
    simp only [vsKCap]
    rw [wr (j := 10) (k := 0) (a := 625) (by norm_num) (by decide) rfl,
      wr (j := 10) (k := 1) (a := 626) (by norm_num) (by decide) rfl,
      wr (j := 10) (k := 2) (a := 627) (by norm_num) (by decide) rfl,
      wr (j := 10) (k := 3) (a := 628) (by norm_num) (by decide) rfl,
      wr (j := 10) (k := 4) (a := 629) (by norm_num) (by decide) rfl, o11]
    rfl
  have hR : vsRchs (vsKCap w) S.ringN = S.rchs := by
    rw [hK]
    show challengeOf _ :: _ = challengeOf S.ringSt :: _
    rw [S.ringSt_eq hbl]
    rfl
  -- the deferred claim
  have hfresh := S.fresh_eq hbl
  have h580 : w 615 = S.H.bv := by
    rw [wr (j := 9) (k := 7) (a := 615) (by norm_num) (by decide) rfl, O.o9]
    simp only [Tables.VtHonest.retsH, Fs.squeeze, capOf, List.cons_append, List.nil_append,
      List.getD_cons_succ, List.getD_cons_zero]
  obtain ⟨-, -, -, -, hzl, -⟩ := S.gkr_inv hbl
  -- the inlined grinds' words
  have hl : (vsArgs iv c sqE outE).length = 6 := rfl
  have hws : ∀ k < 11, LoadHolds rd (w 25) k ((vsStreamW (Coverage.childStream bytecode iv c)).getD k 0) :=
    fun k hk ↦ vs_rdg hS (by omega)
  obtain ⟨st8, -, -, st8', st9, st10⟩ := S.stream_words hbl
  have hroot := vs_rootFs (rd := rd) (w := w) hl (ws := vsStreamW (Coverage.childStream bytecode iv c)) (by omega)
    (fun k hk ↦ hws k (by omega))
  rw [vs_seedCap (rd := rd) (w := w) hl (iv := iv) (pi := statementDigest iv c.statement)
    rfl rfl rfl rfl, st8, st8', st9, show (⟨capOf (keccakF1600 (seedInput iv (statementDigest iv
    c.statement))), []⟩ : Fs) = seedFs iv (statementDigest iv c.statement) from rfl,
    ← S.sR_eq] at hroot
  have hOod : vsOodSt rd w (vsArgs iv c sqE outE) ((vsStreamW (Coverage.childStream bytecode iv c)).getD 10 0) =
      S.oodSt := by
    rw [vsOodSt, ← hroot, st10]; rfl
  have hMap : vsMapSt (vsKCap w) S.ringN = S.ringSt := by rw [hK, S.ringSt_eq hbl]; rfl
  exact ⟨{
    hl := rfl
    κ := κ
    hκ := hκ
    hlow := hlow
    ws := vsStreamW (Coverage.childStream bytecode iv c)
    hwl := by omega
    hws := fun k hk ↦ vs_rdg hS (by omega)
    hrows := fun i hi ↦ by
      rw [S.stream_rows hbl hi, wa (i := 2) (a := 26) (by norm_num) rfl]
      exact vs_rdg (xs := S.rowsN.map eOfNat) (own 2 (by norm_num)) (by simp [S.hrowsL]; omega)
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
    hdims := hdims
    hkb := hkb
    hpush := hpush
    d := S.d
    m := S.μs
    hd20 := by omega
    hd33 := by omega
    hm20 := S.hmu20
    hm30 := S.hmu30
    h253 := h253
    h276 := h276
    hood := hood
    hfpw := hfpw
    hcol := hcol
    hpool := hpool
    nonce := S.ringN
    hnonce := hnonce
    hmaps := by
      rw [hR, wa (i := 13) (a := 918) (by norm_num) rfl]; exact own 13 (by norm_num)
    hct := by
      rw [hR, wa (i := 14) (a := 919) (by norm_num) rfl]; exact own 14 (by norm_num)
    zs := S.rG.2.1
    hzl := by omega
    hz := by rw [wa (i := 5) (a := 254) (by norm_num) rfl]; exact own 5 (by norm_num)
    al := S.H.slots
    hall := S.slots_length
    hal := by rw [wa (i := 10) (a := 605) (by norm_num) rfl]; exact own 10 (by norm_num)
    hout := by
      have h := hL _ hout
      rw [hfresh] at h
      rw [h580]
      exact h
    hwt := winTabs_vsExp fun q hq ↦ hL q (hexp q hq)
    hgw1 := fun j hj ↦ by rw [hOod]; exact vsW_win1 _ _ _ j hj
    hpow1 := by rw [hOod]; exact S.oodPow
    hgw2 := fun j hj ↦ by rw [hMap]; exact vsW_win2 _ _ _ j hj
    hpow2 := by rw [hMap]; exact S.ringPow }⟩

/-! ## The allocations -/

/-- **The allocations' sizes**: the fifteen buffers. -/
theorem vs_alloc_sizes {rd : Reader} {w : ℕ → E} {args : List E} :
    (vsCPre.filterMap Main.Stmt.allocSz).map
        (fun x ↦ x.2.elim id fun s ↦ logG (vsσ rd w args s)) = vsSizes := by
  rw [vs_allocs]
  rfl

theorem vs_allocVars_w : ∀ a ∈ vsAllocVars, a ∈ vsWVars := by
  have h : vsAllocVars.all (fun a ↦ vsWVars.contains a) = true := by decide +kernel
  intro a ha
  simpa using List.all_eq_true.mp h a ha

theorem vs_allocFst : (vsCPre.filterMap Main.Stmt.allocSz).map Prod.fst = vsAllocVars.map V.n := by
  rw [vs_allocs]; rfl

/-- **The allocations' bases**: the oracle's pointers. -/
theorem vs_alloc_bases {rd : Reader} {args : List E} (hl : args.length = 6) (gw : E × E) (bs : List ℕ)
    (outs : List (List E × Main.Layout)) (hbs : bs.length = 15) :
    ((vsCPre.filterMap Main.Stmt.allocSz).map Prod.fst).map (vsσ rd (vsW gw bs outs) args) =
      bs.map (fun x ↦ ofK (addressOfIndex x)) := by
  rw [vs_allocFst, List.map_map]
  apply List.ext_getElem (by rw [List.length_map, List.length_map, hbs]; rfl)
  intro i h1 h2
  have hi : i < 15 := by rw [List.length_map] at h1; exact h1
  rw [List.getElem_map, List.getElem_map, Function.comp_apply,
    vs_w hl (by rw [← List.getD_eq_getElem _ 0]; exact vs_allocVars_w _ (vsAllocVars_idx i hi).1),
    ← List.getD_eq_getElem _ 0, vsW_alloc gw bs outs hi, List.getD_eq_getElem _ _ (by omega)]

end
end LeanVM.Guest.B1.VerifySub
