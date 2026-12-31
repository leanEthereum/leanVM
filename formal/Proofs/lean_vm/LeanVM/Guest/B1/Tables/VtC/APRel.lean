/-
  LeanVM.Guest.B1.Tables.VtC.APRel

  `verify_tables`' prefix's calls load from what the prefix reads (`VtHonest.linP`).
-/

module

public import LeanVM.Guest.B1.Tables.VtC.APreLoads
public import LeanVM.Guest.B1.Tables.Kids.Families
public import LeanVM.Guest.B1.Tables.Kids.Shared
public import LeanVM.Guest.B1.Tables.Kids.BlockSelTab
import LeanVM.Guest.LitRef
import LeanVM.Guest.B1.Tables.Vt.SharedT
import LeanVM.Guest.B1.Tables.Vt.SelFw
import LeanVM.Guest.B1.Tables.Vt.SelsAll
import LeanVM.Guest.B1.Tables.VtC.BStack
import LeanVM.Guest.B1.Selectors.BlockSelectorTabComplete
import Mathlib.Data.List.GetD
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«verify_tables»

/-!
# The prefix's calls, placed

`vtCallsA`: the prefix's `vtNPre` calls (`vt_callsA`, by the kernel): the padding weights (`pwCall`),
`plus_one_run` (`porCall`), the shared selector tables (`shCall`), the framework blocks' selectors and
`index_mle` (`fwCall`, `imCall`), the table blocks' selectors on their digits (`selCall`). A call's
pointers are buffers of `linP` times powers of `g` (`ptr_lin`, `ptr_own`), so the callees' `RelIn` lemmas
(`Tables/Kids`) apply: `vtP_relIn`, every call statement of the prefix holds with its call by a relation
loading from `linP`, on a memory holding `linP` and an oracle agreeing with `vtWb` below `x@6`.
-/

namespace LeanVM.Guest.B1.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Memory LeanVM.Guest.Memory LeanVM.Core.Value LeanVM.Guest.Value
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Fwd
open LeanVM.Guest.B1.Main (MemL RegionL)
open LeanVM.Guest.B1.VerifySub (ptr)

@[expose] public section

/-! ## The calls -/

/-- Table `t`'s `padding_weight` dispatch. -/
def pwCall (t : ℕ) : Stmt :=
  .dispatch (.n ((val% «verify_tables» "kb[2]") + t)) vtPadNames [.n (vtPadV t - 1),
      .n (val% «verify_tables» "zeta")] [.n (vtPadV t), .n (vtPadV t + 1), .n (vtPadV t + 2)]

/-- The `plus_one_run` dispatch. -/
def porCall : Stmt := .dispatch (.n (val% «verify_tables» "g_bus_mu")) plusOneRunNames [.n
    (val% «verify_tables» "zeta1"), .n (val% «verify_tables» "zeta")] [.n (val% «verify_tables» "zeta1_done")]

/-- Table `t`'s `shared_selector_tables` call. -/
def shCall (t : ℕ) : Stmt :=
  .call fn_idx% «shared_selector_tables» [.n (vtEqV t), .n (vtGV t), .n (vtShZ t), .n (vtShZ t + 1),
    .n (vtShZ t + 2), .n (vtShLen t)] []

/-- Framework block `b`'s `block_selector` dispatch. -/
def fwCall (b : ℕ) : Stmt :=
  .dispatch (.n (vtFwW b)) vtBsNames [.n (vtFwW b + 7), .n (vtFwW b + 8), .n (vtFwW b + 9)]
    [.n (vtFwW b + 10), .n (vtFwW b + 11)]

/-- An `index_mle` dispatch on `g^κ` at `kv`. -/
def imCall (kv r : ℕ) : Stmt := .dispatch (.n kv) vtImNames [.n (val% «verify_tables» "zeta")] [.n r]

/-- A table block's `block_selector_tab` dispatch (`vtSelT`). -/
def selCall (x : ℕ × ℕ × ℕ × ℕ × Option ℕ) : Stmt :=
  .dispatch (.n (vtShLen x.2.2.2.1)) vtBstNames [.n x.2.2.1, .n (vtEqV x.2.2.2.1), .n (vtGV x.2.2.2.1)]
    [.n (vtSelE x.2.2.1 x.2.2.2.1), .n (vtSelE x.2.2.1 x.2.2.2.1 + 1)]

/-- The prefix's calls, in order. -/
def vtCallsA : List Stmt :=
  (List.range 6).map pwCall ++ [porCall] ++ (List.range 6).map shCall ++
    [fwCall 0, fwCall 1, imCall (val% «verify_tables» "kappa_g@1") (val% «verify_tables» "coord_val@1"), fwCall 2,
      imCall (val% «verify_tables» "kb[1]") (val% «verify_tables» "coord_val@6"), fwCall 3, imCall (val% «verify_tables» "kappa_g@2") (val% «verify_tables» "coord_val@2")] ++
    (List.range lit% nTableBlocks).map (fun i ↦ selCall (vtPushSel.getD i default)) ++
    (List.range lit% nCountBlocks).map (fun i ↦ selCall (vtCountSel.getD i default))

/-- **The prefix's calls, by the kernel.** -/
theorem vt_callsA : stmtsEqb (vtPreA.filter callB) vtCallsA = true := by unfold vtPreA; decide +kernel

/-- The prefix's calls are its statements before `selector_sums[2]`. -/
theorem vt_callsA_lt : ((vtPre.drop (pos% «verify_tables» "selector_sums[2]")).take
    (span% «verify_tables» "selector_sums[2]" "x@6")).all (fun s ↦ !callB s) = true := by
  simp only [vtPre_drop]; decide +kernel

theorem vt_fw_shape : ∀ b < 4, [(val% «verify_tables» "kb[1]"), (val% «verify_tables» "kappa_g@1"), (val% «verify_tables» "kb[2]"), (val% «verify_tables» "kappa_g@2")].getD b 0 < vtFwW b ∧
    (val% «verify_tables» "zeta1_done") < vtFwW b ∧ 13 < vtFwW b ∧
    5 < vtFwW b := by decide

theorem vt_sel_shapes : (∀ i < lit% nTableBlocks, (vtPushSel.getD i default).2.2.2.1 < 6 ∧ (val% «verify_tables» "sel_len_g@1") < (vtPushSel.getD i default).2.2.1) ∧
    ∀ i < lit% nCountBlocks, (vtCountSel.getD i default).2.2.2.1 < 6 ∧ (val% «verify_tables» "sel_len_g@1") < (vtCountSel.getD i default).2.2.1 := by
  decide +kernel

/-! ## Statements without calls, dispatches -/

/-- A dispatch on `g^m` by `C` is one by `C'` when arm `m`'s call is. -/
theorem vsh_disp {C C' : CallRel} {rd : Reader} {σ : Val} {x : V} {fs : List FnId}
    {a r : List V} {m : ℕ} (hx : σ x = gen ^ m) (hm : m < fs.length) (hfs : fs.length ≤ 64)
    (hup : C fs[m] (a.map σ) (r.map σ) → C' fs[m] (a.map σ) (r.map σ))
    (h : VSH C rd σ (.dispatch x fs a r)) : VSH C' rd σ (.dispatch x fs a r) := by
  rw [vsh_dispatch] at h ⊢
  obtain ⟨j, hj, e, hc⟩ := h
  obtain rfl : m = j := by
    rw [hx, gen_pow_eq_ofK] at e
    have := congrArg LeanVM.Core.Memory.logG e
    rwa [LeanVM.Core.Memory.logG_spec (e := m) (by omega),
      LeanVM.Core.Memory.logG_spec (e := j) (by omega)] at this
  exact ⟨m, hm, by rw [hx, gen_pow_eq_ofK], hup hc⟩

/-! ## Sizes -/

theorem ownW0_length_sizes (H : VtHonest) (B : VtBases) (j : ℕ) : (H.ownW0 B j).length = H.sizes.getD j 0 := by
  rw [VtHonest.ownW0, ← H.ownW_lengths B (fun _ ↦ 0), List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_map]
  cases (H.ownW B (fun _ ↦ 0))[j]? <;> rfl

theorem sizes_digits (H : VtHonest) (B : VtBases) {j : ℕ} (h1 : 22 ≤ j) (h2 : j < lit% vtOwnZ) : H.sizes.getD j 0 = 9 := by
  rw [← ownW0_length_sizes H B]
  rcases Nat.lt_or_ge j lit% vtOwnC with h | h
  · obtain ⟨i, rfl⟩ : ∃ i, j = 22 + i := ⟨j - 22, by omega⟩
    rw [VtHonest.ownW0_P H B (by omega), offDigits_length]
  · obtain ⟨i, rfl⟩ : ∃ i, j = lit% vtOwnC + i := ⟨j - lit% vtOwnC, by omega⟩
    rw [VtHonest.ownW0_C H B (by omega), offDigits_length]

theorem sizes_sh (H : VtHonest) (B : VtBases) {t : ℕ} (ht : t < 6) :
    H.sizes.getD (4 + 2 * t) 0 = 8 * (H.point.length - H.τ t + 1) ∧
      H.sizes.getD (5 + 2 * t) 0 = 4 * (H.point.length - H.τ t + 1) := by
  rw [← ownW0_length_sizes H B, ← ownW0_length_sizes H B, (VtHonest.ownW0_sh H B ht).1,
    (VtHonest.ownW0_sh H B ht).2, vtShEqW_length, vtShGW_length]
  exact ⟨rfl, rfl⟩

theorem sizes_mid (H : VtHonest) (B : VtBases) : H.sizes.getD 16 0 = H.point.length := by
  rw [← ownW0_length_sizes H B, VtHonest.ownW0_mid H B (k := 0) (by norm_num)]
  simp

theorem sizes_bits (H : VtHonest) (B : VtBases) {b : ℕ} (hb : b < 4) : H.sizes.getD (18 + b) 0 = 34 := by
  rw [← ownW0_length_sizes H B, VtHonest.ownW0_F H B hb, offBits_length]

/-! ## Pointers -/

section
variable {H : VtHonest} {B : VtBases} {cert : FnId → V → ℕ} {fs : FnId → ℕ} {S₀ : KeccakState} {fp : ℕ}

theorem ptr_lin {q : ℕ × List E} (hq : q ∈ (H.linL B).tail) {j n : ℕ} (h : j + n ≤ q.2.length) :
    PtrIn (RegionL (H.linP B fs S₀ fp)) (ptr q.1 * gen ^ j) n :=
  ptrIn_mul (ptrIn_ofK fun i hi ↦ ⟨q, List.mem_append_left _ (vt_linL_mem hq), by omega, by omega⟩)

theorem ptr_lin0 {q : ℕ × List E} (hq : q ∈ (H.linL B).tail) {n : ℕ} (h : n ≤ q.2.length) :
    PtrIn (RegionL (H.linP B fs S₀ fp)) (ptr q.1) n := by
  simpa using ptr_lin (fs := fs) (S₀ := S₀) (fp := fp) hq (j := 0) (n := n) (by omega)

theorem ptr_own {w : ℕ → E} (hw : ∀ i < (val% «verify_tables» "x@6"), w i = vtWb H cert fs fp i) {j v : ℕ} (hj : j < lit% vtOwnZ)
    (hv : vtAllocVars.getD j 0 = v) {a n : ℕ} (h : a + n ≤ H.sizes.getD j 0) :
    PtrIn (RegionL (H.linP B fs S₀ fp)) (w v * gen ^ a) n := by
  rw [← hv, hw _ (vtAllocVars_lt j hj), vtWb_alloc H cert fs fp (by omega)]
  have hl := ownW0_length_sizes H B j
  exact ptrIn_mul (ptrIn_ofK fun i hi ↦ ⟨_, vt_linP_ownMem (j := j) (by omega) (by omega), Nat.le_add_right _ _,
    by simp only; omega⟩)

theorem ptr_own0 {w : ℕ → E} (hw : ∀ i < (val% «verify_tables» "x@6"), w i = vtWb H cert fs fp i) {j v : ℕ} (hj : j < lit% vtOwnZ)
    (hv : vtAllocVars.getD j 0 = v) {n : ℕ} (h : n ≤ H.sizes.getD j 0) :
    PtrIn (RegionL (H.linP B fs S₀ fp)) (w v) n := by
  simpa using ptr_own (B := B) (S₀ := S₀) hw hj hv (a := 0) (n := n) (by omega)

end

/-! ## Each family -/

section
variable {H : VtHonest} {B : VtBases} {cert : FnId → V → ℕ} {fs : FnId → ℕ} {S₀ : KeccakState} {fp : ℕ}
variable {rd : Reader} {w : ℕ → E}

local notation "σv" => vtσ rd w (H.args B)
local notation "Rg" => RegionL (H.linP B fs S₀ fp)

/-- **What the prefix's calls need**: the shapes, the oracle, and the valuation's `kappa_base` words
and shared lengths. -/
structure VtInP (H : VtHonest) (B : VtBases) (cert : FnId → V → ℕ) (fs : FnId → ℕ) (fp : ℕ) (w : ℕ → E)
    (rd : Reader) : Prop where
  hs : VtShape H
  hw : ∀ i < (val% «verify_tables» "x@6"), w i = vtWb H cert fs fp i
  kb : ∀ i < 8, vtσ rd w (H.args B) (.n ((val% «verify_tables» "kb[0]") + i)) =
    gen ^ ([0, H.lm] ++ vtTauList H.τ).getD i 0
  sh : ∀ t < 6, vtσ rd w (H.args B) (.n (vtShLen t)) = gen ^ (H.point.length - H.τ t)

theorem vt_p {i : ℕ} (hi : i < 16) : σv (.n i) = (H.args B).getD i 0 := vt_param rfl hi

theorem vt_alloc_varR {v : ℕ} (hv : v ∈ vtAllocVars) : σv (.n v) = w v := by
  have : V.n v ∈ (vtPre.filterMap LeanVM.Core.Memory.Stmt.allocSz).map (fun x ↦ x.1) := by
    rw [vt_allocs]; exact List.mem_map.mpr ⟨v, hv, rfl⟩
  obtain ⟨x, hx, e⟩ := List.mem_map.mp this
  obtain ⟨s, hs, hsx⟩ := List.mem_filterMap.mp hx
  have hg := vt_goodS (rd := rd) (w := w) (args := H.args B) rfl hs
  rw [← e]
  cases s with
  | atom a =>
    cases a with
    | hint hk =>
      cases hk with
      | alloc d n =>
        simp only [LeanVM.Core.Memory.Stmt.allocSz, Option.some.injEq] at hsx
        subst hsx
        simp only at e
        subst e
        exact hg
      | allocDyn d n =>
        simp only [LeanVM.Core.Memory.Stmt.allocSz, Option.some.injEq] at hsx
        subst hsx
        simp only at e
        subst e
        exact hg
      | _ => simp [LeanVM.Core.Memory.Stmt.allocSz] at hsx
    | _ => simp [LeanVM.Core.Memory.Stmt.allocSz] at hsx
  | _ => simp [LeanVM.Core.Memory.Stmt.allocSz] at hsx

theorem vt_allocJ {j : ℕ} (hj : j < lit% vtNOwn) : σv (.n (vtAllocVars.getD j 0)) = w (vtAllocVars.getD j 0) :=
  vt_alloc_varR (by rw [List.getD_eq_getElem _ _ (by rw [vtAllocVars_length]; exact hj)]; exact List.getElem_mem _)

theorem vt_kbt (I : VtInP H B cert fs fp w rd) {t : ℕ} (ht : t < 6) : σv (.n
    ((val% «verify_tables» "kb[2]") + t)) = gen ^ H.τ t := by
  have := I.kb (2 + t) (by omega)
  rw [show val% «verify_tables» "kb[0]" + (2 + t) = val% «verify_tables» "kb[2]" + t by omega,
    show 2 + t = t + 1 + 1 by omega] at this
  rw [this]
  simp only [List.cons_append, List.nil_append, List.getD_cons_succ]
  rw [vtTauList_getD ht]

theorem vt_zeta1v : σv (.n (val% «verify_tables» "zeta1")) = w (val% «verify_tables» "zeta1") := vt_alloc_varR (by decide)

theorem vt_zeta1_ptr (I : VtInP H B cert fs fp w rd) {a n : ℕ} (h : a + n ≤ H.point.length) :
    PtrIn Rg (w (val% «verify_tables» "zeta1") * gen ^ a) n :=
  ptr_own I.hw (j := 16) (by norm_num) (by decide) (by rw [sizes_mid H B]; exact h)

theorem vt_pw_up (I : VtInP H B cert fs fp w rd) {t : ℕ} (ht : t < 6)
    (h : VSH (coreProgram.Rel rd) rd σv (pwCall t)) : VSH (coreProgram.RelIn rd Rg) rd σv (pwCall t) := by
  have h31 : H.τ t < 31 := I.hs.hτ31 t ht
  have hl : vtPadNames.length = 31 := by simp [vtPadNames]
  refine vsh_disp (vt_kbt I ht) (by rw [hl]; exact h31) (by rw [hl]; norm_num) (fun hc ↦ ?_) h
  simp only [vtPadNames, List.getElem_map, List.getElem_range, List.map_cons, List.map_nil] at hc ⊢
  refine padding_weight_relIn h31 ?_ hc
  rw [vt_p (by norm_num)]
  exact ptr_lin0 (q := (B.zeta, H.point)) (by simp [VtHonest.linL]) (I.hs.hτμ t ht)

theorem vt_por_up (I : VtInP H B cert fs fp w rd) (h : VSH (coreProgram.Rel rd) rd σv porCall) :
    VSH (coreProgram.RelIn rd Rg) rd σv porCall := by
  have hμ : H.μ < 33 := I.hs.hμ33
  have hl : plusOneRunNames.length = 34 := rfl
  have hm' : H.μ < plusOneRunNames.length := by rw [hl]; omega
  refine vsh_disp (vt_p (i := 5) (by norm_num)) hm' (by rw [hl]; norm_num) (fun hc ↦ ?_) h
  simp only [List.map_cons, List.map_nil] at hc ⊢
  rw [← List.getD_eq_getElem _ 0 hm'] at hc ⊢
  refine plus_one_run_relIn (by omega) ?_ ?_ hc
  · rw [vt_zeta1v]
    have := vt_zeta1_ptr (S₀ := S₀) I (a := 0) (n := H.point.length) (by omega)
    rw [pow_zero, mul_one] at this
    exact this
  · rw [vt_p (by norm_num)]
    exact ptr_lin0 (q := (B.zeta, H.point)) (by simp [VtHonest.linL]) le_rfl

theorem vt_mulF {d x y : ℕ} (hs : Stmt.atom (.mul (.n d) (.n x) (.n y)) ∈ vtPre) (h1 : x < d)
    (h2 : y < d) : σv (.n d) = σv (.n x) * σv (.n y) := by
  have g : GoodS rd vtSL w σv (fixNe (.atom (.mul (.n d) (.n x) (.n y)))) := vt_goodS rfl hs
  simp only [fixNe, GoodS, Good] at g
  rwa [ite_pos' (show (V.n x).idx < (V.n d).idx ∧ (V.n y).idx < (V.n d).idx from ⟨h1, h2⟩)] at g

theorem vt_mulB {d x y : ℕ} (hs : Stmt.atom (.mul (.n d) (.n x) (.n y)) ∈ vtPre) (h : d < x) :
    σv (.n x) = σv (.n d) * (σv (.n y))⁻¹ := by
  have g : GoodS rd vtSL w σv (fixNe (.atom (.mul (.n d) (.n x) (.n y)))) := vt_goodS rfl hs
  simp only [fixNe, GoodS, Good] at g
  rwa [ite_neg' (show ¬((V.n x).idx < (V.n d).idx ∧ (V.n y).idx < (V.n d).idx) from
    fun h' ↦ absurd h'.1 (by show ¬x < d; omega))] at g

theorem gen_div {a b : ℕ} (h : b ≤ a) : gen ^ a * (gen ^ b)⁻¹ = gen ^ (a - b) :=
  (pow_sub₀ _ gen_ne_zero h).symm

/-- Table `t`'s shared tables' pointers: the oracle's allocations. -/
theorem vt_shptr {t : ℕ} (ht : t < 6) :
    σv (.n (vtEqV t)) = w (vtShV t + 11) ∧ σv (.n (vtGV t)) = w (vtShV t + 15) := by
  obtain ⟨-, eE, eG⟩ := vtSh_vals t ht
  have hm : ∀ s ∈ vtShAT t, s ∈ vtPre := fun s hs ↦
    vt_mem_slice (n := vtShA t) (by rw [vtPre_drop]; exact vtShAT_check t ht) hs
  have c1 : σv (.n (vtShV t + 12)) = σv (.n (vtShV t + 11)) :=
    vt_goodS rfl (hm (.atom (.copy (.n (vtShV t + 12)) (.n (vtShV t + 11)))) (by simp [vtShAT]))
  have c2 : σv (.n (vtShV t + 16)) = σv (.n (vtShV t + 15)) :=
    vt_goodS rfl (hm (.atom (.copy (.n (vtShV t + 16)) (.n (vtShV t + 15)))) (by simp [vtShAT]))
  obtain ⟨-, aSh, -⟩ := vtAllocVars_at
  rw [eE, eG, c1, c2, ← (aSh t ht).1, ← (aSh t ht).2, vt_allocJ (by omega), vt_allocJ (by omega)]
  exact ⟨rfl, rfl⟩

theorem vt_sh_up (I : VtInP H B cert fs fp w rd) {t : ℕ} (ht : t < 6)
    (h : VSH (coreProgram.Rel rd) rd σv (shCall t)) : VSH (coreProgram.RelIn rd Rg) rd σv (shCall t) := by
  have hτ : H.τ t ≤ H.point.length := I.hs.hτμ t ht
  have hμ : H.point.length < 33 := I.hs.hμ33
  have hlen := I.sh t ht
  obtain ⟨ep, eg⟩ := vt_shptr (H := H) (B := B) (w := w) (rd := rd) ht
  have hz0 : (val% «verify_tables» "zeta1_done") + 1 ≤ vtShZ t := by unfold vtShZ; omega
  have mem : ∀ s ∈ vtShCT t, s ∈ vtPre := fun s hs ↦
    vt_mem_slice (n := vtShC t) (by rw [vtPre_drop]; exact vtShCT_check t ht) hs
  have ez := vt_mulF (H := H) (B := B) (w := w) (rd := rd)
    (mem (.atom (.mul (.n (vtShZ t)) (.n (val% «verify_tables» "zeta")) (.n ((val% «verify_tables» "kb[2]") + t))))
    (by simp [vtShCT])) (by omega) (by omega)
  have ez1 := vt_mulF (H := H) (B := B) (w := w) (rd := rd)
    (mem (.atom (.mul (.n (vtShZ t + 1)) (.n (val% «verify_tables» "zeta1")) (.n ((val% «verify_tables» "kb[2]") + t))))
    (by simp [vtShCT])) (by omega) (by omega)
  have egs := vt_mulF (H := H) (B := B) (w := w) (rd := rd)
    (mem (.atom (.mul (.n (vtShZ t + 2)) (.n (val% «verify_tables» "g_squares")) (.n
    ((val% «verify_tables» "kb[2]") + t)))) (by simp [vtShCT])) (by omega) (by omega)
  have kb : σv (.n ((val% «verify_tables» "kb[2]") + t)) = gen ^ H.τ t := vt_kbt I ht
  obtain ⟨sE, sG⟩ := sizes_sh H B ht
  obtain ⟨-, aSh, -⟩ := vtAllocVars_at
  simp only [shCall, vsh_call, List.map_cons, List.map_nil] at h ⊢
  rw [hlen] at h ⊢
  refine shared_selector_tables_relIn (by omega) ?_ ?_ ?_ ?_ ?_ h
  · rw [ep]
    exact ptr_own0 I.hw (j := 4 + 2 * t) (by omega) (aSh t ht).1 (by rw [sE]; omega)
  · rw [eg]
    exact ptr_own0 I.hw (j := 5 + 2 * t) (by omega) (aSh t ht).2 (by rw [sG]; omega)
  · rw [ez, kb, vt_p (by norm_num)]
    exact ptr_lin (q := (B.zeta, H.point)) (by simp [VtHonest.linL]) (by
      show H.τ t + (H.point.length - H.τ t) ≤ H.point.length; omega)
  · rw [ez1, kb, vt_zeta1v]
    exact vt_zeta1_ptr I (by omega)
  · rw [egs, kb, vt_p (by norm_num)]
    exact ptr_lin (q := (B.sq, expTableWordsW)) (by simp [VtHonest.linL]) (by
      rw [length_expTableWordsW, show (2 : ℕ) ^ winTabBits = 256 from rfl]; omega)

/-- A framework block's `kappa_g` value and its position. -/
def vtFwKv (b : ℕ) : ℕ := [(val% «verify_tables» "kb[0]"), (val% «verify_tables» "kappa_g@1"), (val% «verify_tables» "kb[1]"), (val% «verify_tables» "kappa_g@2")].getD b 0
def vtFwPrev (b : ℕ) : Option ℕ :=
  [none, some (val% «verify_tables» "eq_hi@1"), some (val% «verify_tables» "selector_sum@1"), some (val% «verify_tables» "sel_len_g@4" + 12)].getD b none
def vtFwPos (b : ℕ) : ℕ := [(pos% «verify_tables» "sel_len_g@1"), (pos% «verify_tables» "sel_len_g@2"),
    (pos% «verify_tables» "sel_len_g@4"), (pos% «verify_tables» "sel_len_g@3")].getD b 0

theorem vt_fw_check : ∀ b < 4, stmtsEqb (vtFwSelT (vtFwW b) b (vtFwKv b) (vtFwPrev b))
    ((vtPre.drop (vtFwPos b)).take (vtFwSelT (vtFwW b) b (vtFwKv b) (vtFwPrev b)).length) = true := by
  intro b hb
  rw [vtPre_drop]
  interval_cases b
  · exact vtFw0_check
  · exact vtFw1_check
  · exact vtFw2_check
  · exact vtFw3_check

theorem vt_kb0 (I : VtInP H B cert fs fp w rd) : σv (.n (val% «verify_tables» "kb[0]")) = 1 := by simpa using I.kb 0 (by norm_num)

theorem vt_kb1 (I : VtInP H B cert fs fp w rd) : σv (.n (val% «verify_tables» "kb[1]")) = gen ^ H.lm := by simpa using I.kb 1 (by norm_num)

theorem vt_fw_kv (I : VtInP H B cert fs fp w rd) {b : ℕ} (hb : b < 4) :
    σv (.n (vtFwKv b)) = gen ^ ([0, 1, H.lm, 19].getD b 0) := by
  interval_cases b
  · show σv (.n (val% «verify_tables» "kb[0]")) = gen ^ 0
    rw [vt_kb0 I, pow_zero]
  · show σv (.n (val% «verify_tables» "kappa_g@1")) = gen ^ 1
    rw [vt_mulF (H := H) (B := B) (w := w) (rd := rd) (d := (val% «verify_tables» "kappa_g@1")) (x := val% «verify_tables» "kb[0]") (y := (val% «verify_tables» "kappa_g@1~0"))
        (vt_mem_at (pos% «verify_tables» "kappa_g@1") _ (by decide +kernel)) (by decide) (by decide),
      vt_goodAt (rd := rd) (w := w) (args := H.args B) rfl (pos% «verify_tables» "kappa_g@1~0") (.atom (.const (.n (val% «verify_tables» "kappa_g@1~0")) (word 2 0)))
        (by decide +kernel), show (2 : ℕ) = 2 ^ 1 by norm_num, word_two_pow (by norm_num), vt_kb0 I, one_mul]
  · exact vt_kb1 I
  · show σv (.n (val% «verify_tables» "kappa_g@2")) = gen ^ 19
    rw [vt_mulF (H := H) (B := B) (w := w) (rd := rd) (d := (val% «verify_tables» "kappa_g@2")) (x := val% «verify_tables» "kb[0]") (y := (val% «verify_tables» "kappa_g@2~0"))
        (vt_mem_at (pos% «verify_tables» "kappa_g@2") _ (by decide +kernel)) (by decide) (by decide),
      vt_goodAt (rd := rd) (w := w) (args := H.args B) rfl (pos% «verify_tables» "kappa_g@2~0") (.atom (.const (.n (val% «verify_tables» "kappa_g@2~0")) (word 524288 0)))
        (by decide +kernel), show (524288 : ℕ) = 2 ^ 19 by norm_num, word_two_pow (by norm_num), vt_kb0 I, one_mul]

theorem vt_fw_up (I : VtInP H B cert fs fp w rd) {b : ℕ} (hb : b < 4)
    (h : VSH (coreProgram.Rel rd) rd σv (fwCall b)) : VSH (coreProgram.RelIn rd Rg) rd σv (fwCall b) := by
  have hμ : H.point.length < 33 := I.hs.hμ33
  have hκ : [0, 1, H.lm, 19].getD b 0 ≤ H.point.length := by
    have h1 : H.lm ≤ H.point.length := I.hs.hlmμ
    have h2 : 19 ≤ H.point.length := I.hs.h19
    interval_cases b <;> simp <;> omega
  obtain ⟨hkvW, hz1, hidx, hgm⟩ := vt_fw_shape b hb
  have mem : ∀ s ∈ vtFwSelT (vtFwW b) b (vtFwKv b) (vtFwPrev b), s ∈ vtPre :=
    fun s hs ↦ vt_mem_slice (vt_fw_check b hb) hs
  have hjv : vtAllocVars.getD (18 + b) 0 = vtFwW b + 6 := vtAllocVars_at.2.2.2.2.1 b hb
  have e0 := vt_fw_kv I hb
  generalize hκd : [0, 1, H.lm, 19].getD b 0 = κ at hκ e0
  have hkvlt : vtFwKv b < vtFwW b := by interval_cases b <;> decide
  generalize vtFwKv b = kv at hkvlt e0 mem
  unfold fwCall at h ⊢
  generalize vtFwW b = v at hkvW hz1 hidx hgm mem hjv h hkvlt ⊢
  have ew : σv (.n v) = gen ^ (H.point.length - κ) := by
    rw [vt_mulB (mem (.atom (.mul (.n (val% «verify_tables» "g_bus_mu")) (.n v) (.n kv))) (by simp [vtFwSelT])) hgm,
      vt_p (by norm_num), e0, show (H.args B).getD 5 0 = gen ^ H.point.length from rfl, gen_div hκ]
  have e7 := vt_mulF (H := H) (B := B) (w := w) (rd := rd)
    (mem (.atom (.mul (.n (v + 7)) (.n (v + 6)) (.n kv))) (by simp [vtFwSelT])) (by omega) (by omega)
  have e8 := vt_mulF (H := H) (B := B) (w := w) (rd := rd)
    (mem (.atom (.mul (.n (v + 8)) (.n (val% «verify_tables» "zeta1")) (.n kv)))
    (by simp [vtFwSelT])) (by omega) (by omega)
  have e9 := vt_mulF (H := H) (B := B) (w := w) (rd := rd)
    (mem (.atom (.mul (.n (v + 9)) (.n (val% «verify_tables» "idxc_tab")) (.n kv)))
    (by simp [vtFwSelT])) (by omega) (by omega)
  have a6 : σv (.n (v + 6)) = w (v + 6) := by rw [← hjv]; exact vt_allocJ (by omega)
  have hl : vtBsNames.length = 34 := by simp [vtBsNames]
  refine vsh_disp ew (by rw [hl]; omega) (by rw [hl]; norm_num) (fun hc ↦ ?_) h
  simp only [vtBsNames, List.getElem_map, List.getElem_range, List.map_cons, List.map_nil] at hc ⊢
  refine block_selector_relIn (by omega) ?_ ?_ ?_ hc
  · rw [e7, a6, e0]
    exact ptr_own I.hw (j := 18 + b) (by omega) hjv (by rw [sizes_bits H B hb]; omega)
  · rw [e8, vt_zeta1v, e0]
    exact vt_zeta1_ptr (S₀ := S₀) I (by omega)
  · rw [e9, vt_p (by norm_num), e0]
    exact ptr_lin (q := (B.idxc, vtIdxcW)) (by simp [VtHonest.linL]) (by
      simp only [vtIdxcW, List.length_map, List.length_range]; omega)

theorem vt_im_up (I : VtInP H B cert fs fp w rd) {b r : ℕ} (hb : b = 1 ∨ b = 2 ∨ b = 3)
    (h : VSH (coreProgram.Rel rd) rd σv (imCall (vtFwKv b) r)) :
    VSH (coreProgram.RelIn rd Rg) rd σv (imCall (vtFwKv b) r) := by
  have hμ : H.point.length < 33 := I.hs.hμ33
  have hκ : [0, 1, H.lm, 19].getD b 0 ≤ H.point.length := by
    have h1 : H.lm ≤ H.point.length := I.hs.hlmμ
    have h2 : 19 ≤ H.point.length := I.hs.h19
    rcases hb with rfl | rfl | rfl <;> simp <;> omega
  have hκ34 : [0, 1, H.lm, 19].getD b 0 < 34 := by omega
  have hb3 : b < 4 := by omega
  have hl : vtImNames.length = 34 := by simp [vtImNames]
  refine vsh_disp (vt_fw_kv I hb3) (by rw [hl]; exact hκ34) (by rw [hl]; norm_num) (fun hc ↦ ?_) h
  simp only [vtImNames, List.getElem_map, List.getElem_range, List.map_cons, List.map_nil] at hc ⊢
  refine index_mle_relIn hκ34 ?_ hc
  rw [vt_p (by norm_num)]
  exact ptr_lin0 (q := (B.zeta, H.point)) (by simp [VtHonest.linL]) hκ

/-- **`block_selector_tab`'s digits**: nibbles of the offset above `τ`. -/
theorem vt_digits {sb : E} {off τ n : ℕ} (hob : off < 2 ^ (τ + n)) (hn : n ≤ 36)
    (h : ReadsAt rd sb (offDigits off τ)) :
    ∀ k < btN n, ∃ u < 2 ^ btW n k, LoadHolds rd sb k (gen ^ u) := by
  intro k hk
  have hr := offDigits_reads hn hob h
  have hbl : (selBitsOf off τ n).length = n := selBitsOf_length _ _ _
  have hlen : k < (nibDigits (selBitsOf off τ n)).length := by
    simp only [nibDigits, List.length_map, List.length_range, hbl]; exact hk
  refine ⟨btkU n (selBitsOf off τ n) k, btkU_lt _ _ _, ?_⟩
  have := hr k hlen
  rwa [← List.getD_eq_getElem _ 0 hlen, btk_digit hbl hk] at this

theorem vt_sel_up (I : VtInP H B cert fs fp w rd) {x : ℕ × ℕ × ℕ × ℕ × Option ℕ}
    (ht : x.2.2.2.1 < 6) (hw0 : (val% «verify_tables» "sel_len_g@1") < x.2.2.1)
    {j : ℕ} (hj1 : 22 ≤ j) (hj : j < lit% vtOwnZ) (hjv : vtAllocVars.getD j 0 = x.2.2.1) {off : ℕ}
    (hob : off < 2 ^ H.point.length)
    (hdig : ReadsAt rd (w x.2.2.1) (offDigits off (H.τ x.2.2.2.1)))
    (h : VSH (coreProgram.Rel rd) rd σv (selCall x)) : VSH (coreProgram.RelIn rd Rg) rd σv (selCall x) := by
  obtain ⟨b, pos, v, t, prev⟩ := x
  simp only at ht hw0 hjv hdig
  have hμ : H.point.length < 33 := I.hs.hμ33
  have hτ : H.τ t ≤ H.point.length := I.hs.hτμ t ht
  have av : σv (.n v) = w v := by rw [← hjv]; exact vt_allocJ (by omega)
  obtain ⟨ep, eg⟩ := vt_shptr (H := H) (B := B) (w := w) (rd := rd) ht
  obtain ⟨sE, sG⟩ := sizes_sh H B ht
  obtain ⟨-, aSh, -⟩ := vtAllocVars_at
  have hl : vtBstNames.length = 34 := by simp [vtBstNames]
  refine vsh_disp (I.sh t ht) (by rw [hl]; omega) (by rw [hl]; norm_num) (fun hc ↦ ?_) h
  simp only [vtBstNames, List.getElem_map, List.getElem_range, List.map_cons, List.map_nil] at hc ⊢
  refine block_selector_tab_relIn (by omega) ?_ ?_ ?_ ?_ hc
  · rw [av]
    exact ptr_own0 I.hw hj hjv (by rw [sizes_digits H B hj1 hj]; simp only [btN]; omega)
  · rw [av]
    exact vt_digits (by rw [show H.τ t + (H.point.length - H.τ t) = H.point.length by omega]; exact hob)
      (by omega) hdig
  · rw [ep]
    exact ptr_own0 I.hw (j := 4 + 2 * t) (by omega) (aSh t ht).1 (by rw [sE]; omega)
  · rw [eg]
    exact ptr_own0 I.hw (j := 5 + 2 * t) (by omega) (aSh t ht).2 (by rw [sG]; omega)

/-! ## The prefix's calls -/

/-- The prefix's dispatched callees. -/
def vtPCallees : List FnId := vtPadNames ++ plusOneRunNames ++ vtBsNames ++ vtImNames ++ vtBstNames

/-- The prefix's calls: the shared tables on a shared length, or a dispatch of at most `64` of `vtPCallees`. -/
theorem vtCallsA_kinds : vtCallsA.all (fun s ↦ match s with
    | .call f a _ => decide (f = fn_idx% «shared_selector_tables») && decide (a.length = 6) &&
        (List.range 6).any (fun t ↦ decide (a.getD 5 (.n 0) = .n (vtShLen t)))
    | .dispatch _ fs _ _ => fs.all (vtPCallees.contains ·) && decide (fs.length ≤ 64)
    | _ => false) = true := by decide +kernel

/-- `vtPCallees` place nothing and are none of the loops and the shared tables. -/
theorem vtPCallees_pure : vtPCallees.all (fun g ↦ vtPureKidS.contains g &&
    !decide (g = fn_idx% «shared_selector_tables») && !decide (g = fn_idx% «shared_selector_tables_loop0») &&
    !decide (g = fn_idx% «verify_tables_loop0»)) = true := by decide +kernel

theorem vtPreA_call_mem {s : Stmt} (hs : s ∈ vtPreA) (hc : callB s = true) : s ∈ vtCallsA ∧ s ∈ vtPre.take
    (pos% «verify_tables» "selector_sums[2]") := by
  refine ⟨stmtsEqb_sound vt_callsA ▸ List.mem_filter.mpr ⟨hs, hc⟩, ?_⟩
  rw [vtPreA, show pos% «verify_tables» "x@6" = (pos% «verify_tables» "selector_sums[2]") +
    (span% «verify_tables» "selector_sums[2]" "x@6") from rfl, List.take_add, List.mem_append] at hs
  rcases hs with hs | hs
  · exact hs
  · have := List.all_eq_true.mp vt_callsA_lt s hs
    simp [hc] at this

/-- A frame of a flat body: a call statement's under the valuation. -/
theorem flatCalls_mem {σ : Val} {pre : List Stmt} {c : Call} (h : c ∈ flatCalls pre σ) :
    ∃ s ∈ pre, ∃ tup, Stmt.callSF σ s = some tup ∧ c = Main.mkCall σ tup := by
  obtain ⟨tup, ht, rfl⟩ := List.mem_map.mp h
  obtain ⟨s, hs, hst⟩ := List.mem_filterMap.mp ht
  exact ⟨s, hs, tup, hst, rfl⟩

set_option maxRecDepth 20000 in
/-- **Every call statement of the prefix holds by a relation loading from `linP`.** -/
theorem vtP_relIn {κ : ℕ} (hκ : 14 ≤ κ) (h : H.Ok) (hs : VtShape H) (hlow : LowDef κ rd)
    (hm : MemL rd (H.linP B fs S₀ fp)) (hw : ∀ i < (val% «verify_tables» "x@6"), w i = vtWb H cert fs fp i) :
    ∀ s ∈ vtPreA, callB s = true → VSH (coreProgram.RelIn rd Rg) rd σv s := by
  obtain ⟨-, skb, -, -, sSh, -, -, -⟩ := vtP_secS H B cert fs S₀ fp hκ hs hlow hm hw
  have I : VtInP H B cert fs fp w rd := ⟨hs, hw, skb, sSh⟩
  have hV := vtP_holds H B cert fs S₀ fp hκ h hs hlow hm hw
  have hfitP := hs.hfitP
  have hfitC := hs.hfitC
  obtain ⟨-, -, -, -, -, aP, aC⟩ := vtAllocVars_at
  intro s hs' hc
  obtain ⟨hcA, hpre⟩ := vtPreA_call_mem hs' hc
  have hv := hV s hpre
  simp only [vtCallsA, List.mem_append, List.mem_map, List.mem_range, List.mem_cons,
    List.not_mem_nil, or_false] at hcA
  obtain ⟨hP, hC⟩ := vt_sel_shapes
  rcases hcA with ((((⟨t, ht, rfl⟩ | rfl) | ⟨t, ht, rfl⟩) | (rfl | rfl | rfl | rfl | rfl | rfl | rfl)) |
    ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩
  · exact vt_pw_up I ht hv
  · exact vt_por_up I hv
  · exact vt_sh_up I ht hv
  · exact vt_fw_up I (b := 0) (by norm_num) hv
  · exact vt_fw_up I (b := 1) (by norm_num) hv
  · exact vt_im_up I (b := 1) (Or.inl rfl) hv
  · exact vt_fw_up I (b := 2) (by norm_num) hv
  · exact vt_im_up I (b := 2) (Or.inr (Or.inl rfl)) hv
  · exact vt_fw_up I (b := 3) (by norm_num) hv
  · exact vt_im_up I (b := 3) (Or.inr (Or.inr rfl)) hv
  · refine vt_sel_up I (hP i hi).1 (hP i hi).2 (j := 22 + i) (by omega) (by omega) (aP i hi)
      (off := H.offP.getD (4 + i) 0)
      (vtB_stack_lt (vtSizesP H.lm (vtHt H.rows)) (b := 4 + i) (by rw [vtSizesP_length]; omega) hfitP) ?_ hv
    have := vt_ownRead H B cert fs S₀ fp (rd := rd) hm hw (j := 22 + i) (by omega) (aP i hi)
    rwa [VtHonest.ownW0_P H B hi] at this
  · refine vt_sel_up I (hC i hi).1 (hC i hi).2 (j := lit% vtOwnC + i) (by omega) (by omega) (aC i hi)
      (off := H.offC.getD i 0)
      (vtB_stack_lt (vtSizesC (vtHt H.rows)) (b := i) (by rw [vtSizesC_length]; omega) hfitC) ?_ hv
    have := vt_ownRead H B cert fs S₀ fp (rd := rd) hm hw (j := lit% vtOwnC + i) (by omega) (aC i hi)
    rwa [VtHonest.ownW0_C H B hi] at this

/-- **Every frame of the prefix is a callee placing nothing, entered, by a relation loading from `linP`.** -/
theorem vtP_callRelIn {κ : ℕ} (hκ : 14 ≤ κ) (h : H.Ok) (hs : VtShape H) (hlow : LowDef κ rd)
    (hm : MemL rd (H.linP B fs S₀ fp)) (hw : ∀ i < (val% «verify_tables» "x@6"), w i = vtWb H cert fs fp i) :
    ∀ c ∈ flatCalls vtPreA σv, c.taken = true ∧
      coreProgram.RelIn rd Rg c.f (c.args.map σv) (c.rets.map σv) := by
  intro c hc
  obtain ⟨s, hs', tup, hst, rfl⟩ := flatCalls_mem hc
  have hcb : callB s = true := by cases s <;> first | rfl | simp [Stmt.callSF, Main.Stmt.callS] at hst
  have hv := vtP_relIn (S₀ := S₀) hκ h hs hlow hm hw s hs' hcb
  have hk := List.all_eq_true.mp vtCallsA_kinds s (vtPreA_call_mem hs' hcb).1
  cases s with
  | call f a r =>
    simp only [Stmt.callSF, Main.Stmt.callS, Option.some.injEq] at hst
    subst hst
    exact ⟨rfl, hv⟩
  | dispatch x fs' a r =>
    simp only [Stmt.callSF, Option.some.injEq] at hst
    subst hst
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
    obtain ⟨j, hj, hx, hc'⟩ := (vsh_dispatch).mp hv
    have hlog : logG (σv x) = j := by rw [hx]; exact logG_spec (by omega)
    simp only [Main.mkCall, hlog, List.getD_eq_getElem _ _ hj]
    exact ⟨trivial, hc'⟩
  | _ => simp at hk

end

end
end LeanVM.Guest.B1.Tables
