/-
  LeanVM.Guest.B1.Exact.VtOwn

  `verify_tables`' own computed hints exact at its honest valuation, on a memory holding its caller's buffers and its
  own: the heap digits and bits are its offsets' at their tables' heights, the limbs its evaluation's.
-/

module

public import LeanVM.Guest.B1.Tables.VtC.AWeight
import LeanVM.Guest.Exact.Ok
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.verify_tables
public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.Exact.Atoms
public import LeanVM.Guest.Exact.Every
import LeanVM.Guest.B1.Tables.VtC.BStack
import LeanVM.Guest.B1.Tables.VtC.SSortAll
import LeanVM.Guest.B1.Tables.VtC.AMain
import LeanVM.Guest.B1.Tables.Vt.SelsAll
import LeanVM.Guest.B1.Bits.GrindWin
import LeanVM.Guest.B1.Bits.GrindData
import LeanVM.Guest.B1.Tables.VtC.AOracle

/-!
# `verify_tables`' own computed hints, exact

`vtSites`: its computed hints not pinned by the next atom, its three framework blocks' offset bits (`vtBitA`), its 70
table blocks' offset digits (`vtDigA`), the start shift of a block of table `t` its `kappa_base` word `kb[2] + t`, its
`ξ` grind's two window hints (`vtWinA`) and its two limbs; every other is an `inverse` followed by its `assertNe` (`vt_sites_ok`, by the kernel). On the honest
valuation `vtσ` of a memory holding the caller's buffers and the own buffers, the offsets are `g^offP`, `g^offC` and
the start words `g^τ_t` (`vtS_sort`), the buffers hold `offBits`, `offDigits off τ_t` (`ownW`), which are the executor's
formula of them (`digits_exact`, `bitsExp_exact`), the evaluation writes the limbs (`vt_limbs_exact`), and the windows are the grind's honest ones of the permutation's
cell (`gcWin_exact`, `vt_wins_exact`).
`vt_own_exact`: so every valid node of `verify_tables` at its honest valuation is exact.
-/

namespace LeanVM.Guest.B1.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
open LeanVM.Guest.B1.Fwd
open LeanVM.Protocol.Verifier (gen kToNat)
open LeanVM.Guest.B1.Main (MemL)

@[expose] public section

attribute [local instance high] LeanVM.Guest.Core.instDecidableEqAtom

/-- A table block's digits hint: block `b`, buffer `w`, table `t`. -/
def vtDigA (b w t : ℕ) : Atom :=
  .hint (.digitsExp (.n (vtBoffV b)) 34 9 4 0 (some (.n ((val% «verify_tables» "kb[2]") + t))) (.heap (.n w) 0 9))

/-- A framework block's bits hint. -/
def vtBitA (b : ℕ) : Atom := .hint (.bitsExp (.n (vtBoffV b)) 34 (.heap (.n (vtFwW b + 6)) 0 34))

/-- The two limbs hints. -/
def vtLimbA : List Atom := [.hint (.limbs (.n (val% «verify_tables» "pi_0")) [.n (val% «verify_tables» "lo[0]@1")]), .hint (.limbs (.n (val% «verify_tables» "pi_1")) [.n (val% «verify_tables» "lo[0]@2")])]

/-- The `ξ` grind's window hints: the low windows, then the top one. -/
def vtWinA : List Atom :=
  [.hint (.windowsExp (.n (val% «verify_tables» "nxt[1]@3")) vtXiBits 11 (gcW vtXiBits)
      (.stack ((List.range (gcW vtXiBits)).map fun j ↦ .n ((val% «verify_tables» "wins[0]") + j)))),
    .hint (.windowsExp (.n (val% «verify_tables» "nxt[1]@3")) (vtXiBits + 11 * gcW vtXiBits) (gcTop vtXiBits) 1
      (.stack [.n ((val% «verify_tables» "wins[0]") + gcW vtXiBits)]))]

/-- `verify_tables`' computed hints not pinned by the next atom. -/
def vtSites : List Atom :=
  (List.range 3).map vtBitA ++
    (List.range 38).map (fun i ↦ vtDigA (vtPushSel.getD i default).1 (vtPushSel.getD i default).2.2.1
      (vtPushSel.getD i default).2.2.2.1) ++
    (List.range 32).map (fun i ↦ vtDigA (vtCountSel.getD i default).1 (vtCountSel.getD i default).2.2.1
      (vtCountSel.getD i default).2.2.2.1) ++ vtWinA ++ vtLimbA

theorem vt_sites_ok : Stmt.blockNextOk (fun a => isComputed a && !decide (a ∈ vtSites)) pinsInverse
    (core% «verify_tables» body) = true := by
  decide +kernel

theorem vt_sel_data : (∀ i < 38, (vtPushSel.getD i default).1 = 3 + i ∧ (vtPushSel.getD i default).2.2.2.1 < 6 ∧
      (vtPushSel.getD i default).2.2.1 ∈ vtAllocVars) ∧
    (∀ i < 32, (vtCountSel.getD i default).1 = 82 + i ∧ (vtCountSel.getD i default).2.2.2.1 < 6 ∧
      (vtCountSel.getD i default).2.2.1 ∈ vtAllocVars) ∧ ∀ b < 3, vtFwW b + 6 ∈ vtAllocVars := by
  decide

/-- A heap hint's words where the memory holds them. -/
theorem words_heap_reads {rd : Reader} {σ : Val} {p : V} {P : E} {ws : List E} (hp : σ p = P)
    (hr : ReadsAt rd P ws) : Dest.words rd σ (.heap p 0 ws.length) = ws :=
  List.ext_getElem (by simp [Dest.words]) fun k _ h2 => by simp [Dest.words, hp, (hr k h2).2]

/-- `offDigits` is the executor's digits of an offset from a shift below `96`. -/
theorem offDigits_eq {off τ : ℕ} (hτ : τ < 96) :
    offDigits off τ = (List.range 9).map fun j ↦ ofK (g ^
      (if 128 ≤ τ + 4 * j then 0 else (off >>> (τ + 4 * j)) % 2 ^ 4)) := by
  apply List.ext_getElem (by rw [offDigits_length]; simp)
  intro j h1 _
  rw [offDigits_length] at h1
  simp only [offDigits, nibDigits, selBitsOf_length, List.getElem_map, List.getElem_range]
  simp only [show ¬ 128 ≤ τ + 4 * j by omega, ↓reduceIte]
  rw [gen_pow_eq_ofK]
  congr 2
  rw [← bitsVal_testBit (Nat.mod_lt _ (by norm_num : 0 < 2 ^ 4))]
  refine bitsVal_congr fun t ht ↦ ?_
  rw [Nat.testBit_mod_two_pow, decide_eq_true ht, Bool.true_and, Nat.testBit_shiftRight, selBitsOf,
    List.getD_eq_getElem _ _ (by simp; omega)]
  simp only [List.getElem_map, List.getElem_range]
  congr 1
  omega

/-- **A table block's digits hint is exact** where its offset is `g^off`, its shift word `g^τ` and its buffer holds
`offDigits off τ`. -/
theorem digits_exact {rd : Reader} {σ : Val} {v c p : V} {off τ : ℕ} {P : E} (hoff : off < 2 ^ 34) (hτ : τ < 96)
    (hv : σ v = gen ^ off) (hc : σ c = gen ^ τ) (hp : σ p = P) (hr : ReadsAt rd P (offDigits off τ)) :
    (Hint.digitsExp v 34 9 4 0 (some c) (.heap p 0 9)).Exact rd σ := by
  refine ⟨off, τ, hoff, by rw [hv, gen_pow_eq_ofK], ⟨by omega, by rw [hc, gen_pow_eq_ofK]⟩, ?_⟩
  have e := words_heap_reads hp hr
  rw [offDigits_length] at e
  rw [e, offDigits_eq hτ]

/-- **A framework block's bits hint is exact** where its offset is `g^off` and its buffer holds `offBits off`. -/
theorem bitsExp_exact {rd : Reader} {σ : Val} {v p : V} {off : ℕ} {P : E} (hoff : off < 2 ^ 34)
    (hv : σ v = gen ^ off) (hp : σ p = P) (hr : ReadsAt rd P (offBits off)) :
    (Hint.bitsExp v 34 (.heap p 0 34)).Exact rd σ := by
  refine ⟨off, hoff, by rw [hv, gen_pow_eq_ofK], ?_⟩
  have e := words_heap_reads hp hr
  rw [offBits_length] at e
  rw [e, offBits]
  exact List.map_congr_left fun j _ ↦ bitE_eq_bitWord _

/-- **A grind's two window hints are exact** where their cells hold the honest windows (`gcWin`) of the word. -/
theorem gcWin_exact {rd : Reader} {σ : Val} {b o : ℕ} (hb : b ∈ grindBitsDeployed) {v : V}
    (hw : ∀ j ≤ gcW b, σ (.n (o + j)) = gcWin b (σ v) j) :
    (Hint.windowsExp v b 11 (gcW b) (.stack ((List.range (gcW b)).map fun j ↦ .n (o + j)))).Exact rd σ ∧
      (Hint.windowsExp v (b + 11 * gcW b) (gcTop b) 1 (.stack [.n (o + gcW b)])).Exact rd σ := by
  obtain ⟨-, -, hsum⟩ := gc_shape b hb
  have hv : ∀ j ≤ gcW b, σ (.n (o + j)) = gcVals (Reader.freeOf fun _ => none) b (σ v) 0 (2 + j) :=
    fun j hj ↦ by rw [hw j hj]; rfl
  refine ⟨?_, ?_⟩
  · show ((List.range (gcW b)).map fun j ↦ V.n (o + j)).map σ = (List.range (gcW b)).map fun i ↦
      ofK (g ^ ((LeanVM.Prover.Exec.wordNat (σ v) >>> (b + i * 11)) % 2 ^ 11))
    rw [List.map_map]
    refine List.map_congr_left fun j hj ↦ ?_
    have hj : j < gcW b := List.mem_range.mp hj
    show σ (.n (o + j)) = _
    rw [hv j hj.le, show 2 + j = gcW b + 2 - (gcW b - j) by omega, gv_win (by omega) (by omega),
      wordNat_window _ (by omega), gen_pow_eq_ofK, gcV, show gcW b - (gcW b - j) = j by omega, Nat.mul_comm 11 j]
  · show [σ (.n (o + gcW b))] = (List.range 1).map fun i ↦ ofK (g ^ ((LeanVM.Prover.Exec.wordNat (σ v) >>>
      (b + 11 * gcW b + i * gcTop b)) % 2 ^ gcTop b))
    have hlt : kToNat ((σ v).limb 0) / 2 ^ (b + 11 * gcW b) < 2 ^ gcTop b := gcV_zero_lt hsum (σ v)
    simp only [List.range_one, List.map_cons, List.map_nil, Nat.zero_mul, Nat.add_zero]
    rw [hv _ le_rfl, Nat.add_comm 2, gv_top, wordNat_window _ (by omega), Nat.mod_eq_of_lt hlt, gen_pow_eq_ofK, gcV,
      Nat.sub_zero]

section
variable {rd : Reader} {w : ℕ → E} {args : List E}

/-- **The limbs hints are exact** on the honest valuation: it evaluates them. -/
theorem vt_limbs_exact (hl : args.length = 18) : ∀ a ∈ vtLimbA, a.Exact rd (vtσ rd w args) := by
  have g1 := vt_goodL (rd := rd) (w := w) hl (pos% «verify_tables» "lo[0]@1") [.atom (.hint (.limbs (.n (val% «verify_tables» "pi_0")) [.n (val% «verify_tables» "lo[0]@1")]))] (by decide +kernel)
  have g2 := vt_goodL (rd := rd) (w := w) hl (pos% «verify_tables» "lo[0]@2") [.atom (.hint (.limbs (.n (val% «verify_tables» "pi_1")) [.n (val% «verify_tables» "lo[0]@2")]))] (by decide +kernel)
  generalize vtσ rd w args = σ at g1 g2 ⊢
  simp only [GoodL, GoodS, fixNe, Good, and_true] at g1 g2
  intro a ha
  simp only [vtLimbA, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl
  · have := g1 0 (by simp)
    simp only [List.getElem_cons_zero, limbAt] at this
    simp [Atom.Exact, Hint.Exact, this]
  · have := g2 0 (by simp)
    simp only [List.getElem_cons_zero, limbAt] at this
    simp [Atom.Exact, Hint.Exact, this]

/-- `ξ`'s permutation and its grind's window hints. -/
def vtGrindBlk : List Stmt :=
  .atom (.keccak [.n (val% «verify_tables» "rate[0]@3"), .n (val% «verify_tables» "rate[1]@3"),
    .n (val% «verify_tables» "rate[2]@3"), .n (val% «verify_tables» "rate[3]@3"),
    .n (val% «verify_tables» "s30.u0.s0.t.s0.i0:fs_perm.s5.t.s0#0[1]"),
    .n (val% «verify_tables» "s30.u0.s0.t.s0.i0:fs_perm.s5.t.s0#0[1]"),
    .n (val% «verify_tables» "s30.u0.s0.t.s0.i0:fs_perm.s5.t.s0#0[1]"),
    .n (val% «verify_tables» "s30.u0.s0.t.s0.i0:fs_perm.s5.t.s0#0[2]"),
    .n (val% «verify_tables» "s30.u0.s0.t.s0.i0:fs_perm.s5.t.s0#0[1]")] (.n (val% «verify_tables» "bfs0@3"))
    [.n (val% «verify_tables» "nxt[0]@3"), .n (val% «verify_tables» "nxt[1]@3"), .n (val% «verify_tables» "nxt[2]@3")] 0
    (.ofBits { w0 := true, w1 := true, more := true, cont := true })) :: vtWinA.map .atom

theorem vtGrindBlk_at :
    stmtsEqb vtGrindBlk ((vtPre.drop (pos% «verify_tables» "nxt[0]@3")).take vtGrindBlk.length) = true := by
  rw [vtPre_drop]; decide +kernel

/-- **The window hints are exact** on the honest valuation: they hold the oracle's windows of the permutation's
cell, which it reads from the oracle. -/
theorem vt_wins_exact (hl : args.length = 18)
    (hwin : ∀ j ≤ gcW vtXiBits, w ((val% «verify_tables» "wins[0]") + j) =
      gcWin vtXiBits (w (val% «verify_tables» "nxt[1]@3")) j) :
    ∀ a ∈ vtWinA, a.Exact rd (vtσ rd w args) := by
  have g := vt_goodL (rd := rd) (w := w) hl _ vtGrindBlk vtGrindBlk_at
  generalize vtσ rd w args = σ at g ⊢
  simp only [vtGrindBlk, vtWinA, List.map_cons, List.map_nil, GoodL, GoodS, fixNe, Good, List.mem_cons,
    List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, and_true] at g
  obtain ⟨⟨-, -, -, h1, -⟩, g1, g2⟩ := g
  have hw : ∀ j ≤ gcW vtXiBits, σ (.n ((val% «verify_tables» "wins[0]") + j)) =
      gcWin vtXiBits (σ (.n (val% «verify_tables» "nxt[1]@3"))) j := fun j hj ↦ by
    rw [h1, ← hwin j hj]
    rcases Nat.lt_or_ge j (gcW vtXiBits) with h | h
    · exact g1 _ (List.mem_map.mpr ⟨j, List.mem_range.mpr h, rfl⟩)
    · obtain rfl : j = gcW vtXiBits := by omega
      exact g2
  obtain ⟨e1, e2⟩ := gcWin_exact (rd := rd) (by decide) hw
  intro a ha
  simp only [vtWinA, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl
  exacts [e1, e2]

end

/-- **Every site is exact** on the honest valuation of a memory holding the caller's buffers and the own buffers at
`o`. -/
theorem vt_sites_exact {H : VtHonest} (hs : VtShape H) (B : VtBases) {o : ℕ} {rd : Reader} (hlow : LowDef 14 rd)
    (hlin : MemL rd (H.linL B)) (hown : MemL rd (bufL o H.sizes (H.ownW B))) :
    ∀ a ∈ vtSites, a.Exact rd (vtσ rd (vtW H (B.at o)) (H.args B)) := by
  set B' := B.at o
  have hm : MemLay rd (H.linL B' ++ H.ownL B') := fun q hq ↦ by
    rcases List.mem_append.mp hq with hq | hq
    · exact hlin q hq
    · exact hown q hq
  have hl : (H.args B').length = 18 := rfl
  have p : ∀ i < 18, (vtσ rd (vtW H B') (H.args B')) (.n i) = (H.args B').getD i 0 := fun i hi ↦ vt_param hl hi
  have mDims : ReadsAt rd (ofK (addressOfIndex B'.dims)) H.dimsW :=
    vt_lin_reads (q := (B'.dims, H.dimsW)) hm (by simp [VtHonest.linL])
  have mSq : ReadsAt rd (ofK (addressOfIndex B'.sq)) expTableWordsW :=
    vt_lin_reads (q := (B'.sq, expTableWordsW)) hm (by simp [VtHonest.linL])
  have hd := fun j (hj : j < 4) ↦ ownW_getD_head H B' hj
  obtain ⟨a0, a1, a2, a3, -, -⟩ := vtAllocVars_head
  have hτ33 : ∀ t < 6, H.τ t < 33 := fun t ht ↦ by have := hs.hτ31 t ht; simp only [VtHonest.τ]; omega
  obtain ⟨-, hkb, -, hP, hC⟩ :=
    vtS_sort (rd := rd) (w := vtW H B') (args := H.args B') hl hlow.low hs.hlm hτ33
      (by rw [p _ (by decide)]; exact mDims) (by rw [p _ (by decide)]; exact vt_expTablesAt mSq)
      (vt_own_reads' hm (j := 0) (by norm_num) a0 (hd 0 (by norm_num)))
      (vt_own_reads' hm (j := 1) (by norm_num) a1 (hd 1 (by norm_num)))
      (vt_own_reads' hm (j := 2) (by norm_num) a2 (hd 2 (by norm_num)))
      (vt_own_reads' hm (j := 3) (by norm_num) a3 (hd 3 (by norm_num)))
  rw [vt_sizesP_eq] at hP
  rw [vt_sizesC_eq] at hC
  have hμ := hs.hμ33
  have hfP : ∀ x < 41, H.offP.getD x 0 < 2 ^ 34 := fun x hx ↦
    lt_of_lt_of_le (vtB_stack_lt _ (by rw [vtSizesP_length]; exact hx) hs.hfitP)
      (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hfC : ∀ x < 32, H.offC.getD x 0 < 2 ^ 34 := fun x hx ↦
    lt_of_lt_of_le (vtB_stack_lt _ (by rw [vtSizesC_length]; exact hx) hs.hfitC)
      (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hP' : ∀ x < 41, vtσ rd (vtW H B') (H.args B') (.n (vtBoffV x)) = gen ^ H.offP.getD x 0 := hP
  have hC' : ∀ x < 32, vtσ rd (vtW H B') (H.args B') (.n (vtBoffV (82 + x))) = gen ^ H.offC.getD x 0 := hC
  have hkbt : ∀ t < 6, vtσ rd (vtW H B') (H.args B') (.n ((val% «verify_tables» "kb[2]") + t)) = gen ^ H.τ t :=
    fun t ht ↦ by
      have := hkb (2 + t) (by omega)
      rw [show val% «verify_tables» "kb[0]" + (2 + t) = val% «verify_tables» "kb[2]" + t by omega,
        Nat.add_comm 2 t, vt_tau_getD H.lm H.τ ht] at this
      exact this
  have hτ : ∀ t < 6, H.τ t < 96 := fun t ht ↦ by have := hτ33 t ht; omega
  obtain ⟨dP, dC, dF⟩ := vt_sel_data
  intro a ha
  simp only [vtSites, List.mem_append, List.mem_map, List.mem_range] at ha
  rcases ha with (((⟨b, hb, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩) | ha) | ha
  · have hr := vt_own_reads' hm (j := 18 + b) (by omega) (vtAllocVars_F b hb) (ownW_getD_F H B' hb)
    exact bitsExp_exact (hfP b (by omega)) (hP' b (by omega)) (vt_alloc_var hl (dF b hb)) hr
  · obtain ⟨e1, ht, hav⟩ := dP i hi
    have hr := vt_own_reads' hm (j := 21 + i) (by omega) (vtAllocVars_P i hi) (ownW_getD_P H B' hi)
    have hv : vtσ rd (vtW H B') (H.args B') (.n (vtBoffV (vtPushSel.getD i default).1)) =
        gen ^ H.offP.getD (3 + i) 0 := by rw [e1]; exact hP' _ (by omega)
    exact digits_exact (hfP (3 + i) (by omega)) (hτ _ ht) hv (hkbt _ ht) (vt_alloc_var hl hav) hr
  · obtain ⟨e1, ht, hav⟩ := dC i hi
    have hr := vt_own_reads' hm (j := 59 + i) (by omega) (vtAllocVars_C i hi) (ownW_getD_C H B' hi)
    have hv : vtσ rd (vtW H B') (H.args B') (.n (vtBoffV (vtCountSel.getD i default).1)) =
        gen ^ H.offC.getD i 0 := by rw [e1]; exact hC' _ hi
    exact digits_exact (hfC i hi) (hτ _ ht) hv (hkbt _ ht) (vt_alloc_var hl hav) hr
  · obtain ⟨g1, -, g3⟩ := vtW_grind H B'
    exact vt_wins_exact hl (by rw [g1]; exact g3) a ha
  · exact vt_limbs_exact hl a ha

/-- **`verify_tables`' own computed hints are exact at its honest valuation**, on a memory holding its caller's
buffers. -/
theorem vt_own_exact {H : VtHonest} (hs : VtShape H) (B : VtBases) {rd : Reader} {σ : Val} {bufs : List ℕ}
    {ks : List Tree} {args rets : List E} (hq : vtQn H B rd σ) (hlow : LowDef 14 rd) (hlin : MemL rd (H.linL B))
    (hv : (Memory.Tree.node fn_idx% «verify_tables» σ bufs ks).Valid coreProgram rd args rets) :
    ExactAt coreProgram rd fn_idx% «verify_tables» σ := by
  obtain ⟨o, rfl, hown, -, -⟩ := hq
  obtain ⟨fn, hf, -, es, vs, hw, -, hes, -⟩ := hv
  obtain ⟨fn', hf', -, hb⟩ := vtFound
  have e : fn = fn' := Option.some.inj (hf.symm.trans hf')
  subst e
  have hpin : Stmt.blockNextOk (fun a => isComputed a && !decide (a ∈ vtSites)) pinsInverse fn.body = true := by
    rw [hb, ← verify_tables_body]; exact vt_sites_ok
  exact exactAt_of_walk hf hw (exact_of_sites hpin hw hes fun a ha _ ↦ vt_sites_exact hs B hlow hlin hown a ha)

end
end LeanVM.Guest.B1.Tables
