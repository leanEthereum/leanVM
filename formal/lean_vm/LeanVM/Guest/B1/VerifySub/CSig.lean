/-
  LeanVM.Guest.B1.VerifySub.CSig

  `verify_sub`'s honest valuation on an honest child: what the body needs of the memory and the
  oracle (`VsSecData`), from the child's segments, the own buffers and the callees' results.
-/

module

public import LeanVM.Guest.B1.VerifySub.C.Body
public import LeanVM.Guest.B1.VerifySub.H.Lin
import LeanVM.Guest.B1.VerifySub.H.KidsB
public import LeanVM.Guest.B1.VerifySub.H.Kids
import LeanVM.Guest.B1.VerifySub.H.Vt
import LeanVM.Guest.B1.VerifySub.H.Runs
import LeanVM.Guest.B1.VerifySub.Mid
import LeanVM.Guest.B1.VerifySub.Sizes

/-!
# The honest valuation's data

On an honest child (`S : ChildSegs`), with the own buffers `S.ownW` at the bump allocator's
bases `bs`, the caller's words `Lin` (the exponent tables at `sqE`, the deferred claim's cells
at `outE`) and the callees' results `outs` (`VsOuts`) in memory, the oracle `vsW S.kw bs outs`
gives `VsSecData` (`vs_sig`). `ChildSegs.kw`: the honest `KECCAK` outputs the body's checks and
callees read (the out-of-domain grind's challenge and cell, `fp_w`'s words and `β`, the ring map
grind's cell and challenges, `λ`); the cells nothing reads, the sponge's states' (`kw5`); tokens `0`.
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Node LeanVM.Guest.Memory

@[expose] public section

/-- `fp_w`'s sixteen `KECCAK` outputs, and the ring map's sixteen challenges. -/
def vsFpwL : List ℕ := (List.range 16).map vsFpwV
def vsChL : List ℕ := (List.range 16).map vsChW

/-- The second cells of `fp_w`'s fifteen squeezes, and of the ring map's. -/
def vsFpwDL : List ℕ := (List.range 15).map (292 + 3 * ·)
def vsChDL : List ℕ := (List.range 15).map (468 + 4 * ·)

namespace ChildSegs

variable {bytecode : List K} {iv : Digest256} {c : Child} (S : ChildSegs bytecode iv c)

/-- The state of the `k`-th of the squeezes from `St`. -/
def vsSq (St : KeccakState) (k : ℕ) : KeccakState := ((⟨St, []⟩ : Fs).squeezeN (k + 1)).2.state

/-- **The `KECCAK` outputs nothing reads**: the announced words' two permutations' challenge and second cells
(`27`, `28`, `194`, `195`), the second cells of `fp_w`'s squeezes (`292 + 3k`) and `β`'s (`337`), of the ring
map's squeezes (`468 + 4k`) and `λ`'s (`1043`): the cells of the sponge's states; any other `0`. -/
noncomputable def kw5 (n : ℕ) : E :=
  if n = 27 then challengeOf S.s1.state else if n = 28 then powCell S.s1.state
  else if n = 194 then challengeOf S.sR.state else if n = 195 then powCell S.sR.state
  else if n = 337 then powCell (vsSq S.busSt 15) else if n = 1043 then powCell (vsSq S.ringSt 15)
  else if n ∈ vsFpwDL then powCell (vsSq S.busSt (vsFpwDL.idxOf n))
  else if n ∈ vsChDL then powCell (vsSq S.ringSt (vsChDL.idxOf n)) else 0

/-- **The honest `KECCAK` outputs**: the out-of-domain grind's challenge (`215`) and cell (`216`),
`β` (`336`), the ring map grind's cell (`410`), `λ` (`1042`), `fp_w`'s words but the first (a
return), the ring map's challenges; the others the sponge's (`kw5`), tokens `0`. -/
noncomputable def kw (n : ℕ) : E :=
  if n = 215 then challengeOf S.oodSt else if n = 216 then powCell S.oodSt
  else if n = 336 then S.wb.2 else if n = 410 then powCell S.ringSt else if n = 1042 then S.lam
  else if n ∈ vsFpwL then S.wb.1.getD (vsFpwL.idxOf n) 0
  else if n ∈ vsChL then S.rchs.getD (vsChL.idxOf n) 0 else S.kw5 n

end ChildSegs

theorem vsFpw_idx : ∀ i < 15, vsFpwV (i + 1) ≠ 215 ∧ vsFpwV (i + 1) ≠ 216 ∧ vsFpwV (i + 1) ≠ 336 ∧
    vsFpwV (i + 1) ≠ 410 ∧ vsFpwV (i + 1) ≠ 1042 ∧ vsFpwV (i + 1) ∈ vsFpwL ∧
    vsFpwL.idxOf (vsFpwV (i + 1)) = i + 1 ∧ vsKeyB (vsFpwV (i + 1)) = true := by
  decide

theorem vsCh_idx : ∀ i < 16, vsChW i ≠ 215 ∧ vsChW i ≠ 216 ∧ vsChW i ≠ 336 ∧ vsChW i ≠ 410 ∧
    vsChW i ≠ 1042 ∧ vsChW i ∉ vsFpwL ∧ vsChW i ∈ vsChL ∧ vsChL.idxOf (vsChW i) = i ∧
    vsKeyB (vsChW i) = true := by
  decide

theorem vsKeys_ok : vsKeyB 215 = true ∧ vsKeyB 216 = true ∧ vsKeyB 336 = true ∧ vsKeyB 410 = true ∧
    vsKeyB 1042 = true := by decide

section
variable {bytecode : List K} {iv : Digest256} {c : Child} (S : ChildSegs bytecode iv c)
  (bs : List ℕ) (outs : List (List E × Main.Layout))

theorem vsW_fpw {i : ℕ} (hi : i < 16) (h0 : 0 < i) : vsW S.kw bs outs (vsFpwV i) = S.wb.1.getD i 0 := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := vsFpw_idx j (by omega)
  rw [vsW_key _ _ _ h8, ChildSegs.kw]
  simp only [h1, h2, h3, h4, h5, h6, h7, ↓reduceIte]

theorem vsW_ch {i : ℕ} (hi : i < 16) : vsW S.kw bs outs (vsChW i) = S.rchs.getD i 0 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := vsCh_idx i hi
  rw [vsW_key _ _ _ h9, ChildSegs.kw]
  simp only [h1, h2, h3, h4, h5, h6, h7, h8, ↓reduceIte]

theorem vsW_216 : vsW S.kw bs outs 216 = powCell S.oodSt := by
  rw [vsW_key _ _ _ vsKeys_ok.2.1, ChildSegs.kw]; simp

theorem vsW_410 : vsW S.kw bs outs 410 = powCell S.ringSt := by
  rw [vsW_key _ _ _ vsKeys_ok.2.2.2.1, ChildSegs.kw]; simp

end

/-!
# The callees' results

`VsOuts S bs outs`: what the body reads of the callees' results (`S.kids`' `Out`s; of
`verify_tables`' the slot's, `VtRetsOk`). `vs_outs`: callees whose results satisfy their `Out`s
(`OutsOk`) have these.
-/

namespace ChildSegs

variable {bytecode : List K} {iv : Digest256} {c : Child} (S : ChildSegs bytecode iv c)

/-- What `verify_sub` reads of `verify_tables`' results: the stream's cursor past the tables, the
bytecode value, the evaluations' cursor (`col_eval_words`). -/
def VtRetsOk (bs : List ℕ) (rets : List E) : Prop :=
  rets.getD 1 0 = ptr (S.cSh bs) ∧ rets.getD 3 0 = S.H.bv ∧ rets.getD 5 0 = ptr (S.cE bs)

end ChildSegs

/-- **The callees' results** `verify_sub` reads. -/
structure VsOuts {bytecode : List K} {iv : Digest256} {c : Child} (S : ChildSegs bytecode iv c)
    (bs : List ℕ) (outs : List (List E × Main.Layout)) : Prop where
  o0 : (outs.getD 0 ([], [])).1 = [gen ^ S.rate]
  o1 : (outs.getD 1 ([], [])).1 = [gen ^ S.logMem]
  o2 : (outs.getD 2 ([], [])).1 = [gen ^ max 0 (log2Ceil S.pushT)]
  o4 : (outs.getD 4 ([], [])).1 = [gen ^ max 16 (log2Ceil (Tables.stackTotal S.kappas))]
  o6 : (outs.getD 6 ([], [])).1.getD 0 0 = challengeOf S.busSt
  o9 : S.VtRetsOk bs (outs.getD 9 ([], [])).1
  o11 : (outs.getD 11 ([], [])).1.getD 1 0 = ptr (S.cK bs) * gen ^ S.xsKk.length

theorem vs_outs {bytecode : List K} {iv : Digest256} {c : Child} (S : ChildSegs bytecode iv c)
    (bs : List ℕ) (sqE : ℕ) (tk : ℕ → E) (Q : VsKidSlots) (outs : List (List E × Main.Layout))
    (hl : outs.length = 15)
    (hvt : ∀ pv, (Q.vt pv).taken = true ∧ ∀ rets L, (Q.vt pv).Out rets L → S.VtRetsOk bs rets)
    (ho : OutsOk (kidsAt (S.kids bs sqE tk Q) [] outs) outs) : VsOuts S bs outs := by
  have h := fun m (hm : m < 15) ↦ outsOk_at ho m (by rw [S.kids_length]; omega) (by omega)
  have r : ∀ {a b : List E} {L : Main.Layout}, Returns a b L → b = a := fun h ↦ h.1
  refine ⟨r (h 0 (by norm_num) rfl), r (h 1 (by norm_num) rfl), r (h 2 (by norm_num) rfl),
    r (h 4 (by norm_num) rfl), (h 6 (by norm_num) rfl).2.1, ?_, ?_⟩
  · exact (hvt _).2 _ _ (h 9 (by norm_num) (hvt _).1)
  · rw [r (h 11 (by norm_num) rfl)]; rfl

/-- `verify_sub`'s arguments: the statement's and the IV's digests, the exponent tables'
pointer, the deferred claim's. -/
noncomputable def vsArgs (iv : Digest256) (c : Child) (sqE outE : ℕ) : List E :=
  [(digestHalves (statementDigest iv c.statement)).1,
    (digestHalves (statementDigest iv c.statement)).2, (digestHalves iv).1,
    (digestHalves iv).2, ptr sqE, ptr outE]

theorem vs_ptr_add (a b : ℕ) : ptr (a + b) = ptr a * gen ^ b := by
  rw [ptr, ptr, gen_pow_eq_ofK, ← ofK_mul, Parameters.addressOfIndex, Parameters.addressOfIndex,
    Parameters.addressOfIndex, pow_add]

theorem vs_streamW_length (st : List E) : Coverage.childStreamCap ≤ (vsStreamW st).length := by
  simp only [vsStreamW, List.length_append, List.length_replicate]
  omega

theorem vs_rdgL {rd : Reader} {p : E} {xs : List E} {k : ℕ} (h : ReadsAt rd p xs)
    (hk : k < xs.length) : ∃ v, LoadHolds rd p k v := ⟨_, h k hk⟩

/-- `idx_tab`'s words: `1 + g^(2^t)`. -/
theorem vs_idx_words : (List.range 34).map (fun t ↦ word (vsIdxWords.getD t 0) 0) = Tables.vtIdxcW := by
  have h : ∀ t < 34, vsIdxWords.getD t 0 = Tables.tbGSquaresBits.getD t 0 ^^^ 1 := by decide
  apply List.ext_getElem (by simp [Tables.vtIdxcW])
  intro t h1 h2
  simp only [List.length_map, List.length_range] at h1
  simp only [Tables.vtIdxcW, List.getElem_map, List.getElem_range]
  rw [h t h1, Tables.vtIdxc_word h1]

/-- The claims the target batches sit in `claim_pool` or among the tables' evaluations. -/
theorem vsKept_lt : ∀ i < vsBatched, vsKept i < 225 ∧
    ((vsClaimAt (vsKept i)).1 = 6 ∧ (vsClaimAt (vsKept i)).2 = vsKept i ∨
      (vsClaimAt (vsKept i)).1 = 388 ∧ (vsClaimAt (vsKept i)).2 < Tables.nColEvals) := by
  decide +kernel

namespace ChildSegs

variable {bytecode : List K} {iv : Digest256} {c : Child} (S : ChildSegs bytecode iv c)

theorem hs_length : S.hs.length = 6 := heights_length6 S.rowsN S.hrowsL

/-- The stream buffer's first words: the sizes, the root's two, the out-of-domain nonce. -/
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

/-- **The deferred claim**: the bus point's first `logBytecode` coordinates, then the slot point,
and `verify_tables`' bytecode value. -/
theorem fresh_eq (hbl : bytecode.length = 2 ^ 23) :
    c.freshClaim = ⟨S.rG.2.1.take 19 ++ S.H.slots, S.H.bv⟩ := by
  obtain ⟨hok, -, -, -⟩ := S.H_run hbl
  have h := hok.hbv ⟨⟨default, [], none⟩, [], [], []⟩
  have hlb : S.H.L.logBytecode = 19 := logBytecode_eq hbl _ _
  rw [hlb] at h
  simp only [ChildSegs.H, ChildSegs.H0, claimedBytecodeValue, VerifierProgram.require] at h
  split at h
  · rename_i hc
    obtain ⟨h1, h2⟩ := hc
    have e1 : c.freshClaim.bytecodePoint = S.rG.2.1.take 19 ++ S.H.slots := h1.symm
    have e2 : c.freshClaim.bytecodeValue = S.H.bv := h2.symm
    rw [← e1, ← e2]
  · simp [Tables.tbRun, runTyped] at h

/-- The evaluations' cursor: the tables' last `N_COL_EVALS` words. -/
theorem cE_ptr (hbl : bytecode.length = 2 ^ 23) (bs : List ℕ) :
    ptr (S.cE bs) = ptr (S.cT bs) * gen ^ (S.xsT.length - Tables.nColEvals) := by
  have hxl : S.xsT.length = 15 + 3 * S.nT + 219 := (S.H_run hbl).2.2.2
  have h : S.cE bs = S.cT bs + (S.xsT.length - Tables.nColEvals) := by
    unfold ChildSegs.cE
    generalize S.cT bs = a
    generalize S.xsT.length = n at hxl ⊢
    have hcE : Tables.nColEvals = 219 := rfl
    omega
  rw [h]; exact vs_ptr_add _ _

end ChildSegs

/-- **The honest valuation's data on an honest child.** -/
theorem vs_sig {bytecode : List K} (hbl : bytecode.length = 2 ^ 23) {iv : Digest256}
    {c : Child} (S : ChildSegs bytecode iv c) (b sqE outE : ℕ) {Lin : Main.Layout}
    (hexp : ∀ q ∈ vsExpLin sqE, q ∈ Lin) (hout : (outE, BytecodeClaim.toWords c.freshClaim) ∈ Lin)
    {outs : List (List E × Main.Layout)} (O : VsOuts S (bases b (vsSizes)) outs)
    {rd : Reader} {κ : ℕ} (hκ : 14 ≤ κ) (hlow : LowDef κ rd)
    (hB : Main.MemL rd (bufL b (vsSizes) S.ownW)) (hL : Main.MemL rd Lin) :
    Nonempty (VsSecData rd (vsW S.kw (bases b (vsSizes)) outs) (vsArgs iv c sqE outE)) := by
  set bs := bases b (vsSizes) with hbs
  set w := vsW S.kw bs outs with hw
  have own : ∀ i < 18, ReadsAt rd (ptr (bs.getD i 0)) (S.ownW.getD i []) :=
    fun i hi ↦ hB (_, _) (vs_own_mem S b hi)
  have wa : ∀ {i a : ℕ}, i < 18 → vsAllocVars.getD i 0 = a → w a = ptr (bs.getD i 0) := by
    intro i a hi ha; rw [← ha]; exact vsW_alloc _ _ _ hi
  have wr : ∀ {j k a : ℕ}, j < 15 → k < (vsRetVars.getD j []).length →
      (vsRetVars.getD j []).getD k 0 = a → w a = (outs.getD j ([], [])).1.getD k 0 := by
    intro j k a hj hk ha; rw [← ha]; exact vsW_ret _ _ _ hj hk
  have hd := S.d_bounds hbl
  have hhs := S.hs_lt33 hbl
  -- the stream and the sizes
  have hS : ReadsAt rd (w 13) (vsStreamW (Coverage.childStream bytecode iv c)) := by
    rw [wa (i := 1) (a := 13) (by norm_num) rfl]; exact own 1 (by norm_num)
  have hSl' : 8192 ≤ (vsStreamW (Coverage.childStream bytecode iv c)).length :=
    vs_streamW_length (Coverage.childStream bytecode iv c)
  have h42 : w 42 = gen ^ S.rate := by
    rw [wr (j := 0) (k := 0) (a := 42) (by norm_num) (by decide) rfl, O.o0]; rfl
  have h50 : w 50 = gen ^ S.logMem := by
    rw [wr (j := 1) (k := 0) (a := 50) (by norm_num) (by decide) rfl, O.o1]; rfl
  have hdims : ReadsAt rd (w 49) (w 50 :: S.hs.map Hints.count) := by
    rw [wa (i := 3) (a := 49) (by norm_num) rfl, h50]; exact own 3 (by norm_num)
  have hkb : ReadsAt rd (w 61) (1 :: w 50 :: S.hs.map Hints.count) := by
    rw [wa (i := 4) (a := 61) (by norm_num) rfl, h50]; exact own 4 (by norm_num)
  -- the push blocks' squares
  have hsq0 := hL (sqE, expTabAllWords) (hexp _ (by unfold vsExpLin; exact List.mem_singleton_self _))
  have hsq : ReadsAt rd (ptr sqE) expTabAllWords := by dsimp only at hsq0; exact hsq0
  have hpush : ∀ bk < 41, ∃ v, LoadHolds rd
      ((vsArgs iv c sqE outE).getD 4 0 * (1 :: w 50 :: S.hs.map Hints.count).getD
        (Tables.blockKappaSrc.getD bk 0) 0) (Tables.blockKappaAdj bk) v := by
    intro bk hbk
    have hsrc : Tables.blockKappaSrc.getD bk 0 < 8 := blockKappaSrc_lt bk hbk
    have he := kbase_le hhs (S.h30.trans (by norm_num)) (Tables.blockKappaSrc.getD bk 0)
    have hadj : Tables.blockKappaAdj bk ≤ 19 := push_adj_le bk hbk
    have h0 : Tables.blockKappaAdj bk ≠ 0 → Tables.blockKappaSrc.getD bk 0 = 0 := push_adj bk hbk
    rw [h50, S.kb_pow hbl hsrc, show (vsArgs iv c sqE outE).getD 4 0 = ptr sqE from rfl]
    simp only [loadHolds_mul_gen_pow]
    refine vs_rdgL hsq ?_
    rw [length_expTabAllWords]
    by_cases ha : Tables.blockKappaAdj bk = 0
    · omega
    · rw [h0 ha]; simp; omega
  -- the depths
  have h192 : w 192 = gen ^ S.d := by
    rw [wr (j := 2) (k := 0) (a := 192) (by norm_num) (by decide) rfl, O.o2, S.d_eq hbl]; simp
  have h205 : w 205 = gen ^ S.μs := by
    rw [wr (j := 4) (k := 0) (a := 205) (by norm_num) (by decide) rfl, O.o4, S.μs_eq hbl]; rfl
  -- `ood_value`, `fp_w`, `idx_tab`
  have hood : ∃ v, LoadHolds rd (w 274) 0 v := by
    rw [wa (i := 7) (a := 274) (by norm_num) rfl]
    exact vs_rdgL (xs := [S.oodV]) (own 7 (by norm_num)) (by simp)
  have hwb := S.wb_length hbl
  have hfpw : ReadsAt rd (w 290) ((List.range 16).map fun i ↦ w (vsFpwV i)) := by
    have e : ((List.range 16).map fun i ↦ w (vsFpwV i)) = S.wb.1 := by
      apply List.ext_getElem (by simp [hwb])
      intro i h1 h2
      simp only [List.length_map, List.length_range] at h1
      rw [List.getElem_map, List.getElem_range, ← List.getD_eq_getElem _ 0 (by omega)]
      rcases Nat.eq_zero_or_pos i with rfl | h0
      · rw [show vsFpwV 0 = 277 from rfl, wr (j := 6) (k := 0) (a := 277) (by norm_num) (by decide) rfl, O.o6,
          (S.bus_inv hbl).2.2.1]
        rfl
      · rw [hw, vsW_fpw S bs outs h1 h0]
    rw [e, wa (i := 8) (a := 290) (by norm_num) rfl]; exact own 8 (by norm_num)
  have hidx : ReadsAt rd (w 345) ((List.range 34).map fun t ↦ word (vsIdxWords.getD t 0) 0) := by
    rw [vs_idx_words, wa (i := 10) (a := 345) (by norm_num) rfl]; exact own 10 (by norm_num)
  -- the ring map's nonce and challenges
  have hnonce : LoadHolds rd (w 405) 0 S.ringN := by
    rw [wr (j := 11) (k := 1) (a := 405) (by norm_num) (by decide) rfl, O.o11]
    have h := S.sub_seg b hbl (sizeWords S.logMem S.rowsN S.rate ++ [S.x0, S.x1] ++ [S.oodN, S.oodV] ++
      [S.busN] ++ S.xsG ++ S.xsT ++ S.xsSh ++ S.xsKk) [S.ringN]
      (S.xsW ++ streamPad (Coverage.childStream bytecode iv c)) (by simp)
    have hr := subOf_memL hB h 0 (by simp)
    simp only [List.length_append, S.sizeWords_length, List.length_cons, List.length_nil] at hr
    rw [show vb bs 1 + (8 + 2 + 2 + 1 + S.xsG.length + S.xsT.length + S.xsSh.length + S.xsKk.length) =
      S.cK bs + S.xsKk.length by simp only [ChildSegs.cK, ChildSegs.cSh, ChildSegs.cT, ChildSegs.cG]; omega,
      show ofK (addressOfIndex (S.cK bs + S.xsKk.length)) = ptr (S.cK bs) * gen ^ S.xsKk.length
        from vs_ptr_add _ _] at hr
    exact hr
  have hR : vsChs w = S.rchs := by
    apply List.ext_getElem (by simp [vsChs, S.rchs_length])
    intro i h1 h2
    simp only [vsChs, List.length_map, List.length_range] at h1
    simp only [vsChs, List.getElem_map, List.getElem_range]
    rw [hw, vsW_ch S bs outs h1, List.getD_eq_getElem _ _ (by rw [S.rchs_length]; omega)]
  -- the batched claims
  obtain ⟨hOk, -, -, hxl⟩ := S.H_run hbl
  have hcE : Tables.nColEvals = 219 := rfl
  have hpl : S.H.poolW.length = 225 := by
    simp only [Tables.VtHonest.poolW, Tables.VtHonest.pcW, List.length_append,
      List.length_replicate, List.length_map, hOk.hx4]; rfl
  have hcl : ∀ i < vsBatched, ∃ v, LoadHolds rd (w (vsClaimAt (vsKept i)).1) (vsClaimAt (vsKept i)).2 v := by
    intro i hi
    obtain ⟨hlt, h6 | h388⟩ := vsKept_lt i hi
    · rw [h6.1, h6.2, wa (i := 0) (a := 6) (by norm_num) rfl]
      exact vs_rdgL (xs := S.H.poolW) (own 0 (by norm_num)) (by rw [hpl]; exact hlt)
    · rw [h388.1, wr (j := 9) (k := 5) (a := 388) (by norm_num) (by decide) rfl, O.o9.2.2]
      have hT : ReadsAt rd (ptr (S.cT bs)) S.xsT := subOf_memL hB (S.sub_xsT b hbl)
      have e := S.cE_ptr hbl bs
      have h2 := h388.2
      rw [e]
      simp only [loadHolds_mul_gen_pow]
      exact vs_rdgL hT (by rw [hxl, hcE] at *; omega)
  -- the deferred claim
  obtain ⟨-, -, hzl, -⟩ := S.gkr_inv hbl
  have hfresh := S.fresh_eq hbl
  have h386 : w 386 = S.H.bv := by
    rw [wr (j := 9) (k := 3) (a := 386) (by norm_num) (by decide) rfl, O.o9.2.1]
  have hsl : S.H.slots.length = 4 := by simp [Tables.VtHonest.slots, Tables.bcSlots, busBits]
  have k216 : S.kw 216 = powCell S.oodSt := by simp [ChildSegs.kw]
  have k410 : S.kw 410 = powCell S.ringSt := by simp [ChildSegs.kw]
  exact ⟨{
    hl := rfl
    hfree := hlow.free_eq
    κ := κ
    hκ := hκ
    hlow := hlow
    ws := vsStreamW (Coverage.childStream bytecode iv c)
    hwl := by omega
    hws := fun k hk ↦ vs_rdg hS (by omega)
    hrows := fun i hi ↦ by
      rw [S.stream_rows hbl hi, wa (i := 2) (a := 14) (by norm_num) rfl]
      exact vs_rdg (xs := S.rowsN.map eOfNat) (own 2 (by norm_num)) (by simp [S.hrowsL, Tables.nTables]; omega)
    rate := S.rate
    logMem := S.logMem
    hr1 := S.hr1
    hr4 := S.hr4
    hlm1 := S.hlm1
    hlm30 := S.h30
    h42 := h42
    h50 := h50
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
    h192 := h192
    h205 := h205
    hfpw := hfpw
    hidx := hidx
    nonce := S.ringN
    hnonce := hnonce
    hmaps := by rw [hR, wa (i := 16) (a := 527) (by norm_num) rfl]; exact own 16 (by norm_num)
    hct := by rw [hR, wa (i := 17) (a := 528) (by norm_num) rfl]; exact own 17 (by norm_num)
    hcl := hcl
    hood := hood
    zs := S.rG.2.1
    hzl := by omega
    hz := by rw [wa (i := 5) (a := 193) (by norm_num) rfl]; exact own 5 (by norm_num)
    al := S.H.slots
    hall := hsl
    hal := by rw [wa (i := 11) (a := 380) (by norm_num) rfl]; exact own 11 (by norm_num)
    hout := by
      have h := hL _ hout
      rw [hfresh] at h
      rw [h386]
      exact h
    hwt := winTabs_vsExp fun q hq ↦ hL q (hexp q hq)
    hgw1 := fun j hj ↦ by
      show vsW S.kw bs outs (vsWin1 + j) = gcWin 15 (vsW S.kw bs outs 216) j
      rw [vsW_win1 _ _ _ j hj, vsW_216, k216]
    hpow1 := by show ((vsW S.kw bs outs 216).limb 0).lane.toNat % 2 ^ 15 = 0; rw [vsW_216]; exact S.oodPow
    hgw2 := fun j hj ↦ by
      show vsW S.kw bs outs (vsWin2 + j) = gcWin 13 (vsW S.kw bs outs 410) j
      rw [vsW_win2 _ _ _ j hj, vsW_410, k410]
    hpow2 := by show ((vsW S.kw bs outs 410).limb 0).lane.toNat % 2 ^ 13 = 0; rw [vsW_410]; exact S.ringPow }⟩

/-! ## The allocations -/

/-- **The allocations' sizes**: the eighteen buffers. -/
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
theorem vs_alloc_bases {rd : Reader} {args : List E} (hl : args.length = 6) (kw : ℕ → E) (bs : List ℕ)
    (outs : List (List E × Main.Layout)) (hbs : bs.length = 18) :
    ((vsCPre.filterMap Main.Stmt.allocSz).map Prod.fst).map (vsσ rd (vsW kw bs outs) args) =
      bs.map (fun x ↦ ofK (addressOfIndex x)) := by
  rw [vs_allocFst, List.map_map]
  apply List.ext_getElem (by rw [List.length_map, List.length_map, hbs]; rfl)
  intro i h1 h2
  have hi : i < 18 := by rw [List.length_map] at h1; exact h1
  rw [List.getElem_map, List.getElem_map, Function.comp_apply,
    vs_w hl (by rw [← List.getD_eq_getElem _ 0]; exact vs_allocVars_w _ (vsAllocVars_idx i hi).1),
    ← List.getD_eq_getElem _ 0, vsW_alloc kw bs outs hi, List.getD_eq_getElem _ _ (by omega)]

end
end LeanVM.Guest.B1.VerifySub
