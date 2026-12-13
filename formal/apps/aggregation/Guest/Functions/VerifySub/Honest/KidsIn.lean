/-
  Guest.Functions.VerifySub.Honest.KidsIn

  `verify_sub`'s callees on an honest child read slices of the caller's words, of its own buffers and frame
  runs, or of an earlier entered callee's result: their words are in memory (`hkm`) and in the regions the
  callee may read (`hkr`).
-/

module

public import Guest.Functions.VerifySub.Honest.Lin
public import Guest.Functions.VerifySub.Honest.Slots
public import Guest.Functions.VerifySub.Completeness.Calls
public import Guest.Functions.VerifySub.Completeness.Obl
import Guest.Functions.VerifySub.Honest.Vt
import Guest.Functions.VerifySub.Honest.Claims
import Guest.Functions.VerifySub.Lanes

/-!
# The callees' words

`KidIn ks LR outs j`: callee `j`'s words are slices of the layout `LR` or of an earlier entered callee's
result. `regionsOk_of_kidIn`, `memL_lins_of_kidIn`: on every callee, `RegionsOk` and the callees' words in
memory. `ChildSegs.kPt_take`, `ChildSegs.kWords_in`: what the callees read of `verify_tables`' honest claims
(the `KECCAK` table's point a prefix of `chi`, its claims' values among the tables' words at `cL`'s offset,
from the claims' columns, points and values). `vs_kidIn`: every honest callee
(`honQ`) reads slices of `Lin`, the frame runs and the own buffers' honest words (`ownW`), or of the results
before it.
-/

namespace LeanVM.Guest.Functions.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Functions
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Node LeanVM.Guest.Memory
open LeanVM.Guest.Functions.Main (MemL RegionL)
open Common.Parameters
open Common

@[expose] public section

/-- Callee `j`'s words are slices of `LR` or of an earlier entered callee's result. -/
def KidIn (ks : List KidD) (LR : Main.Layout) (outs : List (List E × Main.Layout)) (j : ℕ) : Prop :=
  ∀ q ∈ (kidAt ks [] outs j).Lin, SubOf LR q ∨
    ∃ m < j, (kidAt ks [] outs m).taken = true ∧ SubOf (outs.getD m ([], [])).2 q

theorem subOf_mono {L L' : Main.Layout} (hL : ∀ q ∈ L, q ∈ L') {q : ℕ × List E} (h : SubOf L q) : SubOf L' q := by
  obtain ⟨q', hq', h'⟩ := h
  exact ⟨q', hL q' hq', h'⟩

/-- **The callees' regions**, from their words' slices. -/
theorem regionsOk_of_kidIn {R : ℕ → Prop} {ks : List KidD} {LR : Main.Layout} {outs : List (List E × Main.Layout)}
    (hR : ∀ i, RegionL LR i → R i) (h : ∀ j < ks.length, j < outs.length → KidIn ks LR outs j) :
    RegionsOk R (fun _ ↦ False) (kidsAt ks [] outs) outs :=
  regionsOk_kidsAt ks [] outs _ fun j hj hjo _ i ⟨q, hq, h1, h2⟩ ↦ by
    rcases h j hj hjo q hq with hs | ⟨m, hm, hmt, hs⟩
    · exact Or.inl (hR i (subOf_region hs h1 h2))
    · exact Or.inr (Or.inr ⟨m, hm, hmt, subOf_region hs h1 h2⟩)

/-- **The callees' words are in memory**, from their slices. -/
theorem memL_lins_of_kidIn {rd : Reader} {ks : List KidD} {LR : Main.Layout} {outs : List (List E × Main.Layout)}
    (hLR : MemL rd LR) (hO : MemL rd (outsL (kidsAt ks [] outs) outs))
    (h : ∀ j < ks.length, j < outs.length → KidIn ks LR outs j) : MemL rd (Kid.lins (kidsAt ks [] outs)) :=
  memL_lins_kidsAt ks [] outs fun j hj hjo q hq ↦ by
    rcases h j hj hjo q hq with hs | ⟨m, hm, hmt, hs⟩
    · exact subOf_memL hLR hs
    · exact subOf_memL (memL_outsL_at hO m (by omega) (by omega) hmt) hs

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

/-- A prefix of a slice. -/
theorem subOf_prefix {L : Main.Layout} {b : ℕ} {P X : List E} (h : SubOf L (b, P ++ X)) : SubOf L (b, P) := by
  have := subOf_sub h 0 P (by simp) (by simp)
  rwa [Nat.add_zero] at this

namespace ChildSegs

variable {bytecode : List K} {iv : Digest256} {c : Child} (S : ChildSegs bytecode iv c)

/-- `dims_g`'s honest words are `verify_tables`'. -/
theorem dimsW_eq (hbl : bytecode.length = 2 ^ 23) : S.H.dimsW = vsDimsW S.logMem S.hs := by
  rw [vsDimsW, S.hs_pow hbl]
  show gen ^ S.logMem :: (Tables.vtTauList (Tables.vtHt S.rowsN)).map (gen ^ ·) = _
  congr 2
  have hh := heights_length6 S.rowsN S.hrowsL
  unfold Tables.vtTauList Tables.vtHt
  show (List.range 6).map (fun t ↦ (Tables.tableHeightsOf S.rowsN).getD t 0) = Tables.tableHeightsOf S.rowsN
  generalize Tables.tableHeightsOf S.rowsN = l at hh ⊢
  match l, hh with
  | [_, _, _, _, _, _], _ => rfl

theorem claims_columns (hbl : bytecode.length = 2 ^ 23) : S.claims.map (·.column) = Tables.claimColumns :=
  Tables.VtHonest.vtH_columns (S.H_run (congrArg Fs.pend (S.gkr_inv hbl).2.1)).1 S.hrowsL

theorem claims_length (hbl : bytecode.length = 2 ^ 23) : S.claims.length = 195 := by
  rw [← List.length_map (f := (·.column)), S.claims_columns hbl, claimColumns_length]

/-- **The `KECCAK` virtual claims** are claims `106 .. 161`. -/
theorem virt_eq (hbl : bytecode.length = 2 ^ 23) : keccakVirt S.claims = (S.claims.drop 106).take 56 :=
  filter_lanes_eq (S.claims_columns hbl)

/-- The `KECCAK` table's height. -/
theorem τ_eq : S.τ = Tables.vtHt S.rowsN 5 := by
  show S.layout.tableLogHeights.getD opKeccak 0 = _
  rw [S.hlayout]; rfl

/-- **The `KECCAK` claims' point is a prefix of `chi`**: claim `106`'s, `chi` cut to the table's height. -/
theorem kPt_eq (hbl : bytecode.length = 2 ^ 23) : S.kPt = S.H.chiW.take S.τ := by
  have hl := S.claims_length hbl
  have h106 : S.claims[106].point = S.H.chiW.take (Tables.vtHt S.H.rows (Tables.vsEvTab 102)) := by
    have e : (S.claims.map (·.point))[106]? = _ := congrArg (·[106]?)
      (Tables.VtHonest.vtH_points (S.H_run (congrArg Fs.pend (S.gkr_inv hbl).2.1)).1 S.hrowsL hbl)
    rw [List.getElem?_map, List.getElem?_eq_getElem (show 106 < S.claims.length by omega), Option.map_some,
      List.getElem?_append_left (by simp), List.getElem?_append_right (by simp)] at e
    simpa using e
  have h5 : Tables.vtHt S.H.rows (Tables.vsEvTab 102) = S.τ := by
    rw [S.τ_eq, show Tables.vsEvTab 102 = 5 by decide +kernel]; rfl
  rw [h5] at h106
  show ((keccakVirt S.claims).headD default).point = _
  rw [S.virt_eq hbl, List.drop_eq_getElem_cons (by omega), List.take_succ_cons, List.headD_cons, h106]

theorem kPt_take (hbl : bytecode.length = 2 ^ 23) : S.kPt.take S.τ = S.H.chiW.take S.τ := by
  rw [S.kPt_eq hbl, List.take_take, Nat.min_self]

/-- **The `KECCAK` claims' values are the tables' words at `cL`'s offset**: the evaluations from `102`. -/
theorem kWords_in (hbl : bytecode.length = 2 ^ 23) : ∃ P R, S.xsT = P ++ (S.kOuts ++ S.kIns) ++ R ∧
    P.length = S.xsT.length - Tables.nColEvals + (guest_const% KECCAK_OUT_POOL - Tables.nBusClaims) := by
  obtain ⟨h, hw, -, hxl⟩ := S.H_run (congrArg Fs.pend (S.gkr_inv hbl).2.1)
  have hn : S.H.n = S.nT := rfl
  have hNW : Tables.vtNW = 189 := by decide +kernel
  have hsl : S.H.sentW.length = 189 := by
    have e : S.xsT.length = S.H.xs4.length + S.H.bcW.length + S.H.xsR.length + S.H.sentW.length := by
      rw [hw]; simp only [Tables.VtHonest.words, List.length_append]
    rw [h.hx4, h.hbcW, h.hxR] at e
    omega
  have hv : S.claims.map (·.value) = S.H.xs4 ++ S.H.sentW ++ S.H.pcW := by
    rw [show S.H.sentW = S.H.evsT.flatten from Tables.flatMap_snd_zip _ _ h.hevl.symm]
    exact Tables.VtHonest.vtH_values h
  have hkv : S.kVals = (S.H.sentW.drop 102).take 56 := by
    have e : S.H.xs4 ++ S.H.sentW ++ S.H.pcW = S.H.xs4 ++ S.H.sentW.take 102 ++
        ((S.H.sentW.drop 102).take 56 ++ (S.H.sentW.drop 158 ++ S.H.pcW)) := by
      conv_lhs => rw [← List.take_append_drop 102 S.H.sentW, ← List.take_append_drop 56 (S.H.sentW.drop 102)]
      simp [List.drop_drop]
    show (keccakVirt S.claims).map (·.value) = _
    rw [S.virt_eq hbl, List.map_take, List.map_drop, hv, e,
      List.drop_left' (by simp [h.hx4]; omega), List.take_left' (by simp; omega)]
  have hk : S.kOuts ++ S.kIns = S.kVals := by
    obtain ⟨c1, c3⟩ := keccakWord_counts
    obtain ⟨k1, k3⟩ := LeanVM.Protocol.Verifier.Claims.keccakVirtual_cols
    have hkl : S.kVals.length = 56 := by rw [hkv]; simp; omega
    have e : S.kOuts ++ S.kIns = (List.range 56).map (S.kVals.getD · 0) := by
      rw [show (56 : ℕ) = 35 + 21 from rfl, List.range_add, List.map_append, List.map_map]
      unfold ChildSegs.kOuts ChildSegs.kIns
      rw [c1, c3, k1, k3]
      rfl
    rw [e]
    apply List.ext_getElem (by simp [hkl])
    intro i h1 h2
    rw [List.getElem_map, List.getElem_range, List.getD_eq_getElem _ _ h2]
  refine ⟨S.H.xs4 ++ S.H.bcW ++ S.H.xsR ++ S.H.sentW.take 102, S.H.sentW.drop 158, ?_, ?_⟩
  · rw [hk, hkv, hw]
    show S.H.xs4 ++ S.H.bcW ++ S.H.xsR ++ S.H.sentW = _
    conv_lhs => rw [← List.take_append_drop 102 S.H.sentW, ← List.take_append_drop 56 (S.H.sentW.drop 102)]
    simp [List.drop_drop]
  · rw [show Tables.nColEvals = 189 by decide +kernel,
      show (guest_const% KECCAK_OUT_POOL : ℕ) - Tables.nBusClaims = 102 by decide +kernel]
    simp only [List.length_append, List.length_take, h.hx4, h.hbcW, h.hxR, hsl]
    omega

end ChildSegs

/-- A returned run at a callee's result `0`: the run is a slice of that result. -/
theorem vs_runIn {o : List E × Main.Layout} {q : ℕ} {ws : List E} (h1 : o.1.getD 0 0 = ptr q) (h2 : o.2 = [(q, ws)]) :
    SubOf o.2 (stAt o 0, ws) := by
  rw [stAt_eq h1 h2]; exact subOf_self (by rw [h2]; exact List.mem_singleton_self _)

/-- **Every honest callee reads slices of the caller's words, the frame runs, the own buffers' honest words or
the results before it.** -/
theorem vs_kidIn {bytecode : List K} {iv : Digest256} {c : Child} (S : ChildSegs bytecode iv c)
    (hbl : bytecode.length = 2 ^ 23) {b sqE : ℕ}
    {a : ℕ × ℕ × ℕ} {LR : Main.Layout} (hexp : ∀ q ∈ vsExpLin sqE, q ∈ LR)
    (hown : ∀ q ∈ bufL b vsSizes S.ownW, q ∈ LR) (hr1 : (a.1, cellsList S.oodSt) ∈ LR)
    (hr2 : (a.2.1, cellsList S.s3.state) ∈ LR) (hr3 : (a.2.2, cellsList S.s7.perm) ∈ LR)
    {outs : List (List E × Main.Layout)}
    (ho : OutsOk (kidsAt (S.kids (bases b vsSizes) sqE a (S.honQ (bases b vsSizes) sqE a)) [] outs) outs) :
    ∀ j < 16, j < outs.length →
      KidIn (S.kids (bases b vsSizes) sqE a (S.honQ (bases b vsSizes) sqE a)) LR outs j := by
  have hxsT : Tables.nColEvals ≤ S.xsT.length := by
    rw [(S.H_run (congrArg Fs.pend (S.gkr_inv hbl).2.1)).2.2.2]
    have : Tables.nColEvals ≤ Tables.vtNW := by decide +kernel
    omega
  have own : ∀ i < 18, SubOf LR (vb (bases b vsSizes) i, S.ownW.getD i []) :=
    fun i hi ↦ subOf_mono hown (S.sub_own b hi)
  have st : ∀ {X : ℕ × List E}, SubOf (bufL b vsSizes S.ownW) X → SubOf LR X := subOf_mono hown
  have hE : SubOf LR (sqE, expTabAllWords) := subOf_self (hexp _ List.mem_cons_self)
  have out : ∀ j < 16, j < outs.length → (kidAt (S.kids (bases b vsSizes) sqE a (S.honQ (bases b vsSizes) sqE a)) [] outs j).taken =
      true → (kidAt (S.kids (bases b vsSizes) sqE a (S.honQ (bases b vsSizes) sqE a)) [] outs j).Out
        (outs.getD j ([], [])).1 (outs.getD j ([], [])).2 := fun j hj hjo ht ↦
    outsOk_at ho j (by rw [ChildSegs.kids_length]; exact hj) hjo ht
  intro j hj hjo q hq
  rw [vs_kidAt_take] at hq
  interval_cases j
  · exact absurd hq (by simp [ChildSegs.kids])
  · exact absurd hq (by simp [ChildSegs.kids])
  · replace hq : q = (sqE, expTableWords) := by simpa [ChildSegs.kids] using hq
    subst hq; exact Or.inl (subOf_expTableWords hexp)
  · change q ∈ Tables.cpLin S.logMem S.hs (vb (bases b vsSizes) 4) sqE at hq
    simp only [Tables.cpLin, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · have := own 4 (by norm_num)
      rw [show S.ownW.getD 4 [] = vsKbW S.logMem S.hs from rfl, S.kbW_eq hbl] at this
      exact Or.inl this
    · have := subOf_exp hexp 0 Tables.gSquaresList (by simp [Tables.gSquaresList, winTabAt_eq, winTabBits])
        (by rw [show Tables.gSquaresList.length = 34 by simp [Tables.gSquaresList], expTableWords_sq])
      rw [Nat.add_zero] at this
      exact Or.inl this
    · exact Or.inl (subOf_exp hexp 178 Tables.rankKeysList
        (by simp [Tables.rankKeysList, winTabAt_eq, winTabBits, Tables.placeSizeBits])
        (by rw [show Tables.rankKeysList.length = 34 by simp [Tables.rankKeysList, Tables.placeSizeBits],
          expTableWords_rank]))
  · replace hq : q = (sqE, expTableWords) := by simpa [ChildSegs.kids] using hq
    subst hq; exact Or.inl (subOf_expTableWords hexp)
  · change q ∈ [(a.1, cellsList S.oodSt), (vb (bases b vsSizes) 6, S.oodZ)] at hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact Or.inl (subOf_self hr1)
    · exact Or.inl (own 6 (by norm_num))
  · change q ∈ [(stAt ((outs.take 6).getD 5 ([], [])) 0, cellsList S.spfFs.state),
      (vb (bases b vsSizes) 1 + 11, [S.oodV, S.busN]), (vb (bases b vsSizes) 7, [S.oodV])] at hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · have e5 : (kidAt (S.kids (bases b vsSizes) sqE a (S.honQ (bases b vsSizes) sqE a)) [] outs 5).taken = true := by
        rw [vs_kidAt_take]; rfl
      have hO : RunOut S.spfFs.state [] [] (outs.getD 5 ([], [])).1 (outs.getD 5 ([], [])).2 := by
        have h := out 5 (by norm_num) (by omega) e5; rw [vs_kidAt_take] at h; exact h
      obtain ⟨q5, h1, h2⟩ := hO
      rw [vs_take_getDV outs (show 5 < 6 by norm_num)]
      exact Or.inr ⟨5, by norm_num, e5, vs_runIn (by rw [h1]; rfl) h2⟩
    · exact Or.inl (st (S.sub_omWords b hbl))
    · exact Or.inl (own 7 (by norm_num))
  · replace hq : q = (sqE, expTabAllWords) := by simpa [ChildSegs.kids, vsExpLin] using hq
    subst hq; exact Or.inl hE
  · change q ∈ [(a.2.1, cellsList S.s3.state), (ChildSegs.cG (bases b vsSizes), S.xsG),
      (vb (bases b vsSizes) 5, S.rG.2.1)] at hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact Or.inl (subOf_self hr2)
    · exact Or.inl (st (S.sub_xsG b hbl))
    · exact Or.inl (own 5 (by norm_num))
  · change q ∈ ((S.gkRun (outs.take 9)).1, cellsList (S.gkSt (outs.take 9))) ::
      [(S.cT (bases b vsSizes), S.H.curW), (vb (bases b vsSizes) 5, S.H.point), (vb (bases b vsSizes) 3, S.H.dimsW),
        (vb (bases b vsSizes) 2, S.H.rows.map eOfNat), (sqE, Tables.expTableWordsW), (vb (bases b vsSizes) 8, S.H.weights),
        (vb (bases b vsSizes) 0, S.H.poolW), (vb (bases b vsSizes) 9, S.H.chiW), (vb (bases b vsSizes) 10, Tables.vtIdxcW),
        (S.leavesB (outs.take 9), S.H.values), (vb (bases b vsSizes) 11, S.H.slots)] at hq
    have e8 : (kidAt (S.kids (bases b vsSizes) sqE a (S.honQ (bases b vsSizes) sqE a)) [] outs 8).taken = true := by rw [vs_kidAt_take]; rfl
    have hG : Tables.VbgOutP S.s4.state (ptr (ChildSegs.cG (bases b vsSizes)) * gen ^ S.xsG.length) S.rG.2.2
        (outs.getD 8 ([], [])).1 (outs.getD 8 ([], [])).2 := by
      have h := out 8 (by norm_num) (by omega) e8; rw [vs_kidAt_take] at h; exact h
    obtain ⟨q8, b8, S8, hc, h1, hm, hbm⟩ := hG
    have hg : ChildSegs.gkRes (outs.take 9) = outs.getD 8 ([], []) := vs_take_getDV outs (by norm_num)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have h := (S.gkRun_spec hc (by rw [hg, h1]; rfl) (by rw [hg]; exact hm)).2
      rw [hg] at h
      exact Or.inr ⟨8, by norm_num, e8, subOf_self h⟩
    · have h := st (S.sub_xsT b hbl)
      rw [(S.H_run (congrArg Fs.pend (S.gkr_inv hbl).2.1)).2.1] at h
      exact Or.inl h
    · exact Or.inl (own 5 (by norm_num))
    · have := own 3 (by norm_num)
      rw [show S.ownW.getD 3 [] = vsDimsW S.logMem S.hs from rfl, ← S.dimsW_eq hbl] at this
      exact Or.inl this
    · exact Or.inl (own 2 (by norm_num))
    · exact Or.inl (subOf_expTableWordsW hexp)
    · exact Or.inl (own 8 (by norm_num))
    · exact Or.inl (own 0 (by norm_num))
    · exact Or.inl (own 9 (by norm_num))
    · exact Or.inl (own 10 (by norm_num))
    · have hex : ∃ b', (ChildSegs.gkRes (outs.take 9)).1.getD 2 0 = ptr b' ∧
          (b', S.rG.2.2) ∈ (ChildSegs.gkRes (outs.take 9)).2 := ⟨b8, by rw [hg, h1]; rfl, by rw [hg]; exact hbm⟩
      have h : (S.leavesB (outs.take 9), S.rG.2.2) ∈ (outs.getD 8 ([], [])).2 := by
        unfold ChildSegs.leavesB
        split
        · next h' => rw [← hg]; exact (Classical.choose_spec h').2
        · next h' => exact absurd hex h'
      exact Or.inr ⟨8, by norm_num, e8, subOf_self h⟩
    · exact Or.inl (own 11 (by norm_num))
  · change q ∈ [(vb (bases b vsSizes) 9, S.kPt.take S.τ), (vb (bases b vsSizes) 14, S.kPt.take S.τ)] at hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · have := subOf_take (own 9 (by norm_num)) S.τ
      rw [show S.ownW.getD 9 [] = S.H.chiW from rfl, ← S.kPt_take hbl] at this
      exact Or.inl this
    · exact Or.inl (subOf_prefix (X := ((⟨S.kcSt, []⟩ : Fs).squeezeN 1).1) (own 14 (by norm_num)))
  · change q ∈ [(stAt ((outs.take 11).getD 9 ([], [])) 0, cellsList S.vtSt),
      (S.cL (bases b vsSizes), S.kOuts ++ S.kIns), (vb (bases b vsSizes) 15, S.kcWs)] at hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · have e9 : (kidAt (S.kids (bases b vsSizes) sqE a (S.honQ (bases b vsSizes) sqE a)) [] outs 9).taken = true := by
        rw [vs_kidAt_take]; rfl
      have hO := out 9 (by norm_num) (by omega) e9
      rw [vs_kidAt_take] at hO
      obtain ⟨q9, h1, h2⟩ := hO
      rw [vs_take_getDV outs (show 9 < 11 by norm_num)]
      exact Or.inr ⟨9, by norm_num, e9, vs_runIn (by rw [h1]; rfl) h2⟩
    · obtain ⟨P, R, hx, hP⟩ := S.kWords_in hbl
      have h := subOf_sub (st (S.sub_xsT b hbl)) P.length (S.kOuts ++ S.kIns)
        (by rw [hx]; simp) (by rw [hx, List.append_assoc, List.drop_left, List.take_left])
      rw [show S.cT (bases b vsSizes) + P.length = S.cL (bases b vsSizes) by
        unfold ChildSegs.cL ChildSegs.cE; omega] at h
      exact Or.inl h
    · exact Or.inl (own 15 (by norm_num))
  · change q ∈ [(stAt ((outs.take 12).getD 11 ([], [])) 0, cellsList S.kcSt),
      (S.cK (bases b vsSizes), S.xsKk), (vb (bases b vsSizes) 14, S.kPt.take S.τ ++ ((⟨S.kcSt, []⟩ : Fs).squeezeN 1).1),
      (vb (bases b vsSizes) 15, S.kcWs), (vb (bases b vsSizes) 12, S.kc.2.1), (vb (bases b vsSizes) 13, S.kc.2.2),
      (sqE + winTabAt, winTabWords)] at hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have e11 : (kidAt (S.kids (bases b vsSizes) sqE a (S.honQ (bases b vsSizes) sqE a)) [] outs 11).taken = true := by
        rw [vs_kidAt_take]; rfl
      have hO := out 11 (by norm_num) (by omega) e11
      rw [vs_kidAt_take] at hO
      obtain ⟨q11, h1, h2⟩ := hO
      rw [vs_take_getDV outs (show 11 < 12 by norm_num)]
      exact Or.inr ⟨11, by norm_num, e11, vs_runIn (by rw [h1]; rfl) h2⟩
    · exact Or.inl (st (S.sub_xsKk b hbl))
    · exact Or.inl (own 14 (by norm_num))
    · exact Or.inl (own 15 (by norm_num))
    · exact Or.inl (own 12 (by norm_num))
    · exact Or.inl (own 13 (by norm_num))
    · exact Or.inl (subOf_winTab hexp)
  · change q ∈ [(vb (bases b vsSizes) 13, S.kc.2.2), (vb (bases b vsSizes) 16, S.rchs)] at hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact Or.inl (own 13 (by norm_num))
    · exact Or.inl (own 16 (by norm_num))
  · change q ∈ [(a.2.2, cellsList S.s7.perm), (S.cW (bases b vsSizes), S.xsW), (sqE, expTabAllWords)] at hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact Or.inl (subOf_self hr3)
    · exact Or.inl (st (S.sub_xsW b hbl))
    · exact Or.inl hE
  · classical
    change q ∈ (if S.termOk (outs.take 15) then (ChildSegs.cpRes (outs.take 15)).2 ++
      (ChildSegs.osRes (outs.take 15)).2 ++ S.termLin (bases b vsSizes) sqE else []) at hq
    split at hq
    · have e3 : (kidAt (S.kids (bases b vsSizes) sqE a (S.honQ (bases b vsSizes) sqE a)) [] outs 3).taken = true := by rw [vs_kidAt_take]; rfl
      have e14 : (kidAt (S.kids (bases b vsSizes) sqE a (S.honQ (bases b vsSizes) sqE a)) [] outs 14).taken = true := by rw [vs_kidAt_take]; rfl
      simp only [List.mem_append] at hq
      rcases hq with (hq | hq) | hq
      · rw [ChildSegs.cpRes, vs_take_getDV outs (show 3 < 15 by norm_num)] at hq
        exact Or.inr ⟨3, by norm_num, e3, subOf_self hq⟩
      · rw [ChildSegs.osRes, vs_take_getDV outs (show 14 < 15 by norm_num)] at hq
        exact Or.inr ⟨14, by norm_num, e14, subOf_self hq⟩
      · change q ∈ [(vb (bases b vsSizes) 5, S.rG.2.1), (vb (bases b vsSizes) 9, S.H.chiW),
          (vb (bases b vsSizes) 4, 1 :: gen ^ S.logMem :: S.hs.map (gen ^ ·)), (sqE, expTabAllWords),
          (vb (bases b vsSizes) 12, S.kc.2.1), (vb (bases b vsSizes) 17, S.ctab), (vb (bases b vsSizes) 6, S.oodZ)] at hq
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact Or.inl (own 5 (by norm_num))
        · exact Or.inl (own 9 (by norm_num))
        · have := own 4 (by norm_num)
          rw [show S.ownW.getD 4 [] = vsKbW S.logMem S.hs from rfl, S.kbW_eq hbl] at this
          exact Or.inl this
        · exact Or.inl hE
        · exact Or.inl (own 12 (by norm_num))
        · exact Or.inl (own 17 (by norm_num))
        · exact Or.inl (own 6 (by norm_num))
    · exact absurd hq List.not_mem_nil


/-- **`hkr` on an honest child**: every callee reads within `Lin`, the frame runs and the own buffers, or the
results before it. -/
theorem vs_hkr {bytecode : List K} {iv : Digest256} {c : Child} (S : ChildSegs bytecode iv c)
    (hbl : bytecode.length = 2 ^ 23) {fs : FnId → ℕ}
    {cert : FnId → V → ℕ} {sqE : ℕ} {Lin : Main.Layout} (hexp : ∀ q ∈ vsExpLin sqE, q ∈ Lin) (fp : ℕ)
    (outs : List (List E × Main.Layout))
    (ho : OutsOk (kidsAt (vsKidsAt S fs cert sqE (fun fp ↦ S.honQ (vsBases fs fp) sqE (vsRunsAt cert fp)) fp)
      [] outs) outs) :
    RegionsOk (fun i ↦ RegionL Lin i ∨
        RegionL (S.lfr cert fp ++ bufL (fp + fs fn_idx% «verify_sub») vsSizes S.ownW) i)
      (fun _ ↦ False) (kidsAt (vsKidsAt S fs cert sqE (fun fp ↦ S.honQ (vsBases fs fp) sqE (vsRunsAt cert fp)) fp)
        [] outs) outs := by
  refine regionsOk_of_kidIn (LR := Lin ++ (S.lfr cert fp ++ bufL (fp + fs fn_idx% «verify_sub») vsSizes S.ownW))
    (fun i ⟨q, hq, h1, h2⟩ ↦ ?_) fun j hj hjo ↦ vs_kidIn S hbl
      (fun q hq ↦ List.mem_append_left _ (hexp q hq))
      (fun _ hq ↦ List.mem_append_right _ (List.mem_append_right _ hq))
      (List.mem_append_right _ (List.mem_append_left _ List.mem_cons_self))
      (List.mem_append_right _ (List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self)))
      (List.mem_append_right _ (List.mem_append_left _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))) ho j hj hjo
  rcases List.mem_append.mp hq with hq | hq
  · exact Or.inl ⟨q, hq, h1, h2⟩
  · exact Or.inr ⟨q, hq, h1, h2⟩

/-- **`hkm` on an honest child**: the callees' words are in memory. -/
theorem vs_hkm {bytecode : List K} {iv : Digest256} {c : Child} (S : ChildSegs bytecode iv c)
    (hbl : bytecode.length = 2 ^ 23) {fs : FnId → ℕ}
    {cert : FnId → V → ℕ} {sqE : ℕ} {Lin : Main.Layout} (hexp : ∀ q ∈ vsExpLin sqE, q ∈ Lin) (fp : ℕ)
    (outs : List (List E × Main.Layout))
    (ho : OutsOk (kidsAt (vsKidsAt S fs cert sqE (fun fp ↦ S.honQ (vsBases fs fp) sqE (vsRunsAt cert fp)) fp)
      [] outs) outs) {rd : Reader}
    (hB : MemL rd (S.lfr cert fp ++ bufL (fp + fs fn_idx% «verify_sub») vsSizes S.ownW)) (hLin : MemL rd Lin)
    (hO : MemL rd (outsL (kidsAt (vsKidsAt S fs cert sqE (fun fp ↦ S.honQ (vsBases fs fp) sqE (vsRunsAt cert fp)) fp)
      [] outs) outs)) :
    MemL rd (Kid.lins (kidsAt (vsKidsAt S fs cert sqE (fun fp ↦ S.honQ (vsBases fs fp) sqE (vsRunsAt cert fp)) fp)
      [] outs)) :=
  memL_lins_of_kidIn (LR := Lin ++ (S.lfr cert fp ++ bufL (fp + fs fn_idx% «verify_sub») vsSizes S.ownW))
    (Main.memL_append.mpr ⟨hLin, hB⟩) hO fun j hj hjo ↦ vs_kidIn S hbl
      (fun q hq ↦ List.mem_append_left _ (hexp q hq))
      (fun _ hq ↦ List.mem_append_right _ (List.mem_append_right _ hq))
      (List.mem_append_right _ (List.mem_append_left _ List.mem_cons_self))
      (List.mem_append_right _ (List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self)))
      (List.mem_append_right _ (List.mem_append_left _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))) ho j hj hjo

end
end LeanVM.Guest.Functions.VerifySub
