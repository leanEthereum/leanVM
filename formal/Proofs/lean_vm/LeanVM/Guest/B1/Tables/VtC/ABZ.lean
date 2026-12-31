/-
  LeanVM.Guest.B1.Tables.VtC.ABZ

  `verify_tables`' statements `vtZLo ..< vtZHi` on a memory holding its words, at the oracle's
  valuation: the batching challenge, the target, the rounds loop and the equality prefix.
-/

module

public import LeanVM.Guest.B1.Tables.VtC.ABS
public import LeanVM.Guest.B1.Tables.VtC.ZSetup
import LeanVM.Guest.B1.Tables.Kids.Loop10R
import LeanVM.Guest.B1.Tables.Vt.AsmRun
import LeanVM.Guest.B1.KeccakGkr.LoopRuns
import LeanVM.ToMathlib.List
import LeanVM.Guest.B1.Tables.Vt.EvalsT
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.verify_tables
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import Mathlib.Data.List.GetD

/-!
# The table sumcheck's setup

On a memory holding `verify_tables`' words (`VtMem`), at the oracle's valuation:

`vtAB_n_ge`, `vtAB_n_ex`: the round count is the largest height. `VtMem.zR`, `zC`, `zK`, `zP`, `z1`: the
records, the running products, the challenges, the prefix weights and `zeta1` in the own buffers.
`vtAB_xi`: the batching challenge's permutation's run is the state the rounds start from
(`vt_freshR`), its challenge `ξ`. `vtAB_target`: the target is the honest one. `vtAB_zsetup`: statements
`vtZLo ..< vtZHi` hold (`vtZ_complete`, the rounds loop's relation by `vt_loopRel`).
-/

namespace LeanVM.Guest.B1.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Memory LeanVM.Guest.Memory LeanVM.Core.Value LeanVM.Guest.Value
open LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Fwd
open LeanVM.Guest.B1.Main (MemL RegionL)
open LeanVM.Guest.B1.VerifySub (ptr loopOut ptr_add cellsList_length)

@[expose] public section

theorem vtAB_n_ge {H : VtHonest} (hr : H.rows.length = 6) {t : ℕ} (ht : t < 6) : H.τ t ≤ H.n := by
  have := (List.foldl_max_ge (tableHeightsOf H.rows) 0).2 (H.τ t) (by
    rw [vt_tableHeights_eq hr]; exact List.mem_map.mpr ⟨t, List.mem_range.mpr ht, rfl⟩)
  exact this

theorem vtAB_n_ex {H : VtHonest} (hr : H.rows.length = 6) : ∃ t < 6, H.τ t = H.n := by
  rcases List.foldl_max_mem (tableHeightsOf H.rows) 0 with h | h
  · refine ⟨0, by norm_num, ?_⟩
    have := vtAB_n_ge (H := H) hr (t := 0) (by norm_num)
    unfold VtHonest.n at this ⊢; rw [h] at this ⊢; omega
  · rw [vt_tableHeights_eq hr] at h
    obtain ⟨t, ht, e⟩ := List.mem_map.mp h
    refine ⟨t, List.mem_range.mp ht, ?_⟩
    show vtHt H.rows t = (tableHeightsOf H.rows).foldl max 0
    rw [vt_tableHeights_eq hr]; exact e

namespace VtHonest

variable (H : VtHonest) (B : VtBases)

set_option maxRecDepth 100000 in
/-- The table sumcheck's own buffers' words. -/
theorem ownW_getD_Z (tr : ℕ → E) {k : ℕ} (_hk : k < 4) : (H.ownW B tr).getD (127 + k) [] =
    [(zcRoundsW tr H.Sz H.target (vtCurZ B) H.xsR H.n).take 105 ++
        List.replicate (105 - 3 * (H.n + 1)) 0,
      (zcCprodW H.Sz H.target H.xsR H.n).take 35 ++ List.replicate (35 - (H.n + 1)) 0,
      (zcRkW H.Sz H.target H.xsR H.n).take 34 ++ List.replicate (34 - H.n) 0,
      ((List.range (H.n + 1)).map (prefixProd 1 H.chiW ((H.point.map (1 + ·)).take H.n))).take 35 ++
        List.replicate (35 - (H.n + 1)) 0].getD k [] := by
  unfold VtHonest.ownW
  rw [List.getD_append_right _ _ _ _ (by simp [VtHonest.shW_length])]
  congr 1
  simp [VtHonest.shW_length]

end VtHonest

theorem vtAB_take3 {xs : List E} (h : xs.length = 5) :
    xs.take 3 = [xs.getD 0 0, xs.getD 1 0, xs.getD 2 0] := by
  match xs, h with
  | [a, b, c, d, e], _ => rfl

/-- The target: the totals weighted by `ξ`'s powers. -/
theorem vt_target_eq (H : VtHonest) (T0 T1 T2 : E) (h0 : T0 = H.busH.totals.getD 0 0)
    (h1 : T1 = H.busH.totals.getD 1 0) (h2 : T2 = H.busH.totals.getD 2 0) :
    H.ξ ^ 0 * T0 + H.ξ ^ 1 * T1 + H.ξ ^ 2 * T2 = H.target := by
  subst h0 h1 h2
  simp only [VtHonest.target, vt_powers, VtHonest.busH, vtBus, dot, List.zipWith_cons_cons, List.zipWith_nil_left, List.foldl_cons,
    List.foldl_nil, List.getD_cons_zero, List.getD_cons_succ]
  ring

/-- The bus totals, by the sides' accumulations. -/
theorem vtAB_busH_totals {H : VtHonest} (hx5 : H.xs5.length = 5) : H.busH.totals =
    [(vtAcc0 (layoutOf H.bc H.lm H.rows) H.weights H.beta H.point (vtInput H.pi H.point) [H.xs5.getD 0 0, H.xs5.getD 1 0, H.xs5.getD 2 0]
        H.bv (H.values.getD 0 0)).2,
      (vtAcc1 (layoutOf H.bc H.lm H.rows) H.weights H.beta H.point (vtInput H.pi H.point) [H.xs5.getD 0 0, H.xs5.getD 1 0, H.xs5.getD 2 0]
        (H.xs5.getD 3 0) (H.xs5.getD 4 0) H.bv (H.values.getD 0 0) (H.values.getD 1 0)).2,
      (vtAcc2 (layoutOf H.bc H.lm H.rows) H.weights H.beta H.point (vtInput H.pi H.point) [H.xs5.getD 0 0, H.xs5.getD 1 0, H.xs5.getD 2 0]
        (H.xs5.getD 3 0) (H.xs5.getD 4 0) H.bv (H.values.getD 0 0) (H.values.getD 1 0)
        (H.values.getD 2 0)).2] := by
  simp only [VtHonest.busH, vtBus, vtAB_take3 hx5]
  rfl

/-- Honest words padded to their allocation read their own prefix. -/
theorem vt_reads_unpad {rd : Reader} {p : E} {l pad : List E} {m : ℕ} (h : ReadsAt rd p (l.take m ++ pad))
    (hl : l.length ≤ m) : ReadsAt rd p l := by
  rw [List.take_of_length_le hl] at h; exact (readsAt_append.mp h).1

section
variable {H : VtHonest} {B : VtBases} {cert : FnId → V → ℕ} {fs : FnId → ℕ} {S₀ : KeccakState} {fp : ℕ}
  {fps : List ℕ} {rd : Reader}

local notation "σh" => vtσ rd (vtWb H cert fs fp) (H.args B)

theorem VtMem.ownZ (M : VtMem H B cert fs S₀ fp fps rd) {k : ℕ} (hk : k < 4) :
    ReadsAt rd (ptr (H.ownJ fs fp (127 + k))) ([(zcRoundsW (vtTr fs cert fp (fps.getD 125 0)) H.Sz H.target
        (vtCurZ B) H.xsR H.n).take 105 ++ List.replicate (105 - 3 * (H.n + 1)) 0,
      (zcCprodW H.Sz H.target H.xsR H.n).take 35 ++ List.replicate (35 - (H.n + 1)) 0,
      (zcRkW H.Sz H.target H.xsR H.n).take 34 ++ List.replicate (34 - H.n) 0,
      ((List.range (H.n + 1)).map (prefixProd 1 H.chiW ((H.point.map (1 + ·)).take H.n))).take 35 ++
        List.replicate (35 - (H.n + 1)) 0].getD k []) := by
  have := M.ownR (j := 127 + k) (by omega)
  rwa [VtHonest.ownF, H.ownW_getD_Z B _ hk] at this

theorem VtMem.zR (M : VtMem H B cert fs S₀ fp fps rd) (hn : H.n < 31) :
    ReadsAt rd (ptr (H.ownJ fs fp 127))
      (zcRoundsW (vtTr fs cert fp (fps.getD 125 0)) H.Sz H.target (vtCurZ B) H.xsR H.n) :=
  vt_reads_unpad (M.ownZ (k := 0) (by norm_num)) (by rw [zcRoundsW_len]; omega)

theorem VtMem.zC (M : VtMem H B cert fs S₀ fp fps rd) (hn : H.n < 31) :
    ReadsAt rd (ptr (H.ownJ fs fp 128)) (zcCprodW H.Sz H.target H.xsR H.n) :=
  vt_reads_unpad (M.ownZ (k := 1) (by norm_num)) (by simp [zcCprodW]; omega)

theorem VtMem.zK (M : VtMem H B cert fs S₀ fp fps rd) (hn : H.n < 31) :
    ReadsAt rd (ptr (H.ownJ fs fp 129)) (zcRkW H.Sz H.target H.xsR H.n) :=
  vt_reads_unpad (M.ownZ (k := 2) (by norm_num)) (by simp [zcRkW]; omega)

theorem VtMem.zP (M : VtMem H B cert fs S₀ fp fps rd) (hn : H.n < 31) :
    ReadsAt rd (ptr (H.ownJ fs fp 130))
      ((List.range (H.n + 1)).map (prefixProd 1 H.chiW ((H.point.map (1 + ·)).take H.n))) :=
  vt_reads_unpad (M.ownZ (k := 3) (by norm_num)) (by simp; omega)

theorem VtMem.z1 (M : VtMem H B cert fs S₀ fp fps rd) :
    ReadsAt rd (ptr (H.ownJ fs fp 16)) (H.point.map (1 + ·)) := by
  have := M.ownR (j := 16) (by norm_num)
  rwa [VtHonest.ownF, H.ownW_getD_ne B _ (fun _ ↦ 0) (by norm_num),
    show (H.ownW B fun _ ↦ 0).getD 16 [] = H.ownW0 B (16 + 0) from rfl, VtHonest.ownW0_mid H B (by norm_num)] at this

theorem VtMem.chi (M : VtMem H B cert fs S₀ fp fps rd) : ReadsAt rd (ptr B.chi) H.chiW :=
  M.linR (q := (B.chi, H.chiW)) (by simp [VtHonest.linLAt, VtHonest.linL])

theorem vtAllocVars_Z : vtAllocVars.getD 127 0 = (val% «verify_tables» "zc_rounds") ∧ vtAllocVars.getD 128 0 =
    (val% «verify_tables» "zc_cprod") ∧
    vtAllocVars.getD 129 0 = (val% «verify_tables» "zc_rk") ∧ vtAllocVars.getD 130 0 = (val% «verify_tables» "zc_peq") ∧
    vtAllocVars.getD 16 0 = (val% «verify_tables» "zeta1") := by
  decide +kernel

/-- **The table sumcheck's buffers' pointers.** -/
theorem vtAB_zPtrs :
    σh (.n (val% «verify_tables» "zc_rounds")) = ptr (H.ownJ fs fp 127) ∧ σh (.n
    (val% «verify_tables» "zc_cprod")) = ptr (H.ownJ fs fp 128) ∧
      σh (.n (val% «verify_tables» "zc_rk")) = ptr (H.ownJ fs fp 129) ∧ σh (.n
      (val% «verify_tables» "zc_peq")) = ptr (H.ownJ fs fp 130) := by
  have hl : (H.args B).length = 16 := rfl
  obtain ⟨a5, a6, a7, a8, -⟩ := vtAllocVars_Z
  have e : ∀ (p d j k : ℕ), stmtsEqb [.atom (.hint (.alloc (.n d) k))] ((vtAt p).take 1) = true →
      vtAllocVars.getD j 0 = d → j < 131 → σh (.n d) = ptr (H.ownJ fs fp j) := by
    intro p d j k heq hj hj'
    rw [vt_allocAt hl p heq, ← hj, vtWb_alloc H cert fs fp hj']
  exact ⟨e (pos% «verify_tables» "zc_rounds") _ 127 105 (by decide +kernel) a5 (by norm_num),
    e (pos% «verify_tables» "zc_cprod") _ 128 35 (by decide +kernel) a6 (by norm_num),
    e (pos% «verify_tables» "zc_rk") _ 129 34 (by decide +kernel) a7 (by norm_num),
    e (pos% «verify_tables» "zc_peq") _ 130 35 (by decide +kernel) a8 (by norm_num)⟩

/-- The batching challenge's statements evaluation does not settle: its permutation. -/
noncomputable def vtXiRest : List Stmt := [
    .atom (.keccak ([.n (val% «verify_tables» "rate[0]@2"), .n (val% «verify_tables» "rate[1]@2"),
        .n (val% «verify_tables» "rate[2]@2"), .n (val% «verify_tables» "rate[3]@2"), .n vtZ, .n (vtZ + 1),
        .n (vtZ + 2), .n (vtZ + 3)] ++ vRun (val% «verify_tables» "nxt[8]@1") 5 ++ zeroSlots vtZ)
      (vRun (val% «verify_tables» "nxt[0]@2") 13) fsFlags)]

theorem vtXiRest_eq : stmtsEqb (((vtAt vtXiLo).take (vtXiHi - vtXiLo)).filter (fun s ↦ !autoB s)) vtXiRest = true := by
  decide +kernel

/-- **The batching challenge**: its permutation's run is the state the rounds start from. -/
theorem vtAB_xi (h : H.Ok) (hs : VtShape H) (hS₀ : capOf S₀ = capOf H.S) (M : VtMem H B cert fs S₀ fp fps rd) :
    σh (.n (val% «verify_tables» "challenge@1")) = H.ξ ∧ RunOf σh (vRun (val% «verify_tables» "nxt[0]@2") 13) H.Sz := by
  have hl : (H.args B).length = 16 := rfl
  have hS : VtHS 0 (pos% «verify_tables» "g_zc_n") rd σh := VtHS.of_vsh (by simpa using vtAB_bus h hs M)
  have hst := (vtB_complete (vtAB_hyp h hs M)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have z := vt_zeros (rd := rd) (w := vtWb H cert fs fp) hl
  have p5 := vtc_packTop (rd := rd) (wo := vtWb H cert fs fp) hl (x := .n (val% «verify_tables» "x@5"))
    (b := (val% «verify_tables» "x@5") + 1) (t := dsObserve) (pos := (pos% «verify_tables» "x@5") + 1) (by simp)
    (by decide +kernel)
  have p6 := vtc_packTop (rd := rd) (wo := vtWb H cert fs fp) hl (x := .n (val% «verify_tables» "x@6"))
    (b := (val% «verify_tables» "x@6") + 1) (t := dsObserve) (pos := (pos% «verify_tables» "x@6") + 1) (by simp)
    (by decide +kernel)
  have hk : ∀ v ∈ [.n (val% «verify_tables» "rate[0]@2"), .n (val% «verify_tables» "rate[1]@2"),
      .n (val% «verify_tables» "rate[2]@2"), .n (val% «verify_tables» "rate[3]@2"), .n vtZ, .n (vtZ + 1),
      .n (vtZ + 2), .n (vtZ + 3)] ++ vRun (val% «verify_tables» "nxt[8]@1") 5, (σh v).limb 2 = 0 := by
    have z0 : ∀ i < 4, (σh (.n (vtZ + i))).limb 2 = 0 := fun i hi ↦ by rw [z i hi]; rfl
    intro v hv
    simp only [vRun, List.cons_append, List.nil_append, List.mem_cons, List.mem_map, List.mem_range] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨i, hi, rfl⟩
    · exact p5.1
    · exact p5.2
    · exact p6.1
    · exact p6.2
    · exact z0 0 (by norm_num)
    · exact z0 1 (by norm_num)
    · exact z0 2 (by norm_num)
    · exact z0 3 (by norm_num)
    · exact hst i hi
  have hX : VtHS vtXiLo vtXiHi rd σh := by
    refine VtHS.of_vsh (vt_blockR hl vtXiLo (vtXiHi - vtXiLo) vtXiRest vtXiRest_eq fun s hs _ ↦ ?_)
    simp only [vtXiRest, List.mem_cons, List.not_mem_nil, or_false] at hs
    subst hs
    exact vtB_keccakAt hl (pos% «verify_tables» "nxt[0]@2") (by decide +kernel) rfl rfl
      ⟨z 0 (by norm_num), z 1 (by norm_num)⟩ hk
  have p0 : σh (.n (val% «verify_tables» "sp@1")) = ptr B.fsE := vtAB_param (by norm_num)
  have p1 : σh (.n (val% «verify_tables» "cursor@1")) = ptr B.cur := vtAB_param (by norm_num)
  obtain ⟨hr, hc, hrun⟩ := vt_freshR hS hX (S0 := S₀) (by rw [p0]; exact (stateAt_of_readsAt M.fs0).ptrOf)
  have hcur : ReadsAt rd (ptr B.cur) (H.xs5 ++ [H.bv]) :=
    (readsAt_append.mp (readsAt_append.mp M.cur).1).1
  have hw : vtFreshWords σh = H.xs5 ++ [H.bv] := by
    have hl6 : (H.xs5 ++ [H.bv]).length = 6 := by simp [h.hx5]
    apply List.ext_getElem (by simp [vtFreshWords, hl6])
    intro i h1 h2
    have a := (hr i h1).2
    rw [p1] at a
    have b := (hcur i h2).2
    rw [b] at a
    exact (Option.some.inj a).symm
  have hsim : (vtFreshFs S₀ σh).Sim H.sB := by
    have e : H.sB = H.s0.absorbAll (H.xs5 ++ [H.bv]) dsObserve := by
      simp [VtHonest.sB, VtHonest.s1, Fs.absorbAll, List.foldl_append]
    rw [vtFreshFs, hw, e]
    exact Fs.Sim.absorbAll (s := ⟨S₀, []⟩) (t := H.s0) ⟨hS₀, rfl⟩ _ _
  rw [hsim.squeeze] at hc hrun
  exact ⟨hc, hrun⟩

/-- **The target**: the bus totals weighted by `ξ`'s powers. -/
theorem vtAB_target (h : H.Ok) (hs : VtShape H) (hS₀ : capOf S₀ = capOf H.S) (M : VtMem H B cert fs S₀ fp fps rd) :
    σh (.n (val% «verify_tables» "bus_target@3")) = H.target := by
  have hl : (H.args B).length = 16 := rfl
  have hx5 := h.hx5
  obtain ⟨ex, -⟩ := vtAB_xi h hs hS₀ M
  obtain ⟨-, -, -, -, T0, T1, T2, -⟩ := vtB_complete (vtAB_hyp h hs M)
  dsimp only at T0 T1 T2
  have p0 : σh (.n (val% «verify_tables» "zc_xi_pows[0]")) = σh (.n (val% «verify_tables» "challenge@1")) ^ 0 :=
    (zK hl (pos% «verify_tables» "zc_xi_pows[0]") (val% «verify_tables» "zc_xi_pows[0]") (word 1 0) (by decide +kernel)).trans (word_one.trans (pow_zero _).symm)
  have p1 : σh (.n (val% «verify_tables» "zc_xi_pows[1]")) = σh (.n (val% «verify_tables» "challenge@1")) ^ 1 := by
    rw [zM hl (pos% «verify_tables» "zc_xi_pows[1]") (val% «verify_tables» "zc_xi_pows[1]") (val% «verify_tables» "zc_xi_pows[0]") (val% «verify_tables» "challenge@1") (by omega) (by omega) (by decide +kernel), p0, pow_zero, one_mul, pow_one]
  have p2 : σh (.n (val% «verify_tables» "zc_xi_pows[2]")) = σh (.n (val% «verify_tables» "challenge@1")) ^ 2 := by
    rw [zM hl (pos% «verify_tables» "zc_xi_pows[2]") (val% «verify_tables» "zc_xi_pows[2]") (val% «verify_tables» "zc_xi_pows[1]") (val% «verify_tables» "challenge@1") (by omega) (by omega) (by decide +kernel), p1, ← pow_succ]
  rw [zA hl (pos% «verify_tables» "bus_target@3") (val% «verify_tables» "bus_target@3") (val% «verify_tables» "bus_target@2") (val% «verify_tables» "bus_target@3~0") (by decide +kernel), zA hl (pos% «verify_tables» "bus_target@2") (val% «verify_tables» "bus_target@2") (val% «verify_tables» "bus_target@1") (val% «verify_tables» "bus_target@2~0") (by decide +kernel),
    zM hl (pos% «verify_tables» "bus_target@1") (val% «verify_tables» "bus_target@1") (val% «verify_tables» "zc_xi_pows[0]") (val% «verify_tables» "bus_table_total[0]") (by omega) (by omega) (by decide +kernel),
    zM hl (pos% «verify_tables» "bus_target@2~0") (val% «verify_tables» "bus_target@2~0") (val% «verify_tables» "zc_xi_pows[1]") (val% «verify_tables» "bus_table_total[1]") (by omega) (by omega) (by decide +kernel),
    zM hl (pos% «verify_tables» "bus_target@3~0") (val% «verify_tables» "bus_target@3~0") (val% «verify_tables» "zc_xi_pows[2]") (val% «verify_tables» "bus_table_total[2]") (by omega) (by omega) (by decide +kernel), p0, p1, p2, ex]
  refine vt_target_eq H _ _ _ ?_ ?_ ?_
  · rw [T0, vtAB_busH_totals hx5]
    simp only [List.getD_cons_zero]
    rw [show (H.args B).getD 10 0 = H.beta from rfl]
  · rw [T1, vtAB_busH_totals hx5]
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    rw [show (H.args B).getD 10 0 = H.beta from rfl]
  · rw [T2, vtAB_busH_totals hx5]
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    rw [show (H.args B).getD 10 0 = H.beta from rfl]

/-- **The rounds loop's relation**, on the memory. -/
theorem vtAB_loop (h : H.Ok) (hn : H.n < 31) (M : VtMem H B cert fs S₀ fp fps rd) (hn0 : 0 < H.n) :
    coreProgram.Rel rd fn_idx% «verify_tables_loop0»
      [1, gen ^ H.n, σh (.n (val% «verify_tables» "zc_rounds")), σh (.n (val% «verify_tables» "zc_rk")), σh (.n (val% «verify_tables» "zc_cprod"))] [] := by
  obtain ⟨e53, e54, e59, -⟩ := vtAB_zPtrs (H := H) (B := B) (cert := cert) (fs := fs) (fp := fp)
    (rd := rd)
  rw [e53, e54, e59]
  refine vt_loopRel h.hxR hn0 _ (B.cur + 6) _ _ (vtRunAt cert (val% «verify_tables» "nxt[0]@2") fp) (fps.getD 125 0) ?_ fun j hj ↦ M.loopR hj
  intro q hq
  simp only [l10Lin, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · have e : recsW (l10Ptr fs cert 0 (vtRunAt cert (val% «verify_tables» "nxt[0]@2") fp) (fps.getD 125 0)) H.Sz H.target (ptr (B.cur + 6))
        H.xsR 0 H.n = zcRoundsW (vtTr fs cert fp (fps.getD 125 0)) H.Sz H.target (vtCurZ B) H.xsR H.n := by
      simp only [recsW, zcRoundsW, Nat.sub_zero, Nat.zero_add]
      rfl
    simp only [Nat.mul_zero, Nat.add_zero]
    rw [e]
    exact M.zR hn
  · exact M.runZc
  · have m := (readsAt_append.mp (readsAt_append.mp M.cur).1).2
    rwa [show (H.xs5 ++ [H.bv]).length = 6 by simp [h.hx5], ← ptr_add] at m
  · exact M.zK hn
  · exact M.zC hn

set_option maxRecDepth 100000 in
/-- **Statements `vtZLo ..< vtZHi`.** -/
theorem vtAB_zsetup (h : H.Ok) (hs : VtShape H) (hn : H.n < 31) (hS₀ : capOf S₀ = capOf H.S)
    (M : VtMem H B cert fs S₀ fp fps rd) :
    (∀ s ∈ (vtPre.drop vtZLo).take (vtZHi - vtZLo), VSH (coreProgram.Rel rd) rd σh s) ∧
      ZOut σh (vtWb H cert fs fp) H.Sz (vtTr fs cert fp (fps.getD 125 0)) H.xsR H.n := by
  have hl : (H.args B).length = 16 := rfl
  obtain ⟨-, skb, -, -, -, s699, -⟩ := vtP_secS H B cert fs S₀ fp le_rfl hs M.low M.linP fun _ _ ↦ rfl
  obtain ⟨-, hrun⟩ := vtAB_xi h hs hS₀ M
  have hst := (vtB_complete (vtAB_hyp h hs M)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have et := vtAB_target h hs hS₀ M
  obtain ⟨e53, e54, e59, e69⟩ := vtAB_zPtrs (H := H) (B := B) (cert := cert) (fs := fs) (fp := fp)
    (rd := rd)
  obtain ⟨-, -, -, -, a16⟩ := vtAllocVars_Z
  have g := vt_goodAt (rd := rd) (w := vtWb H cert fs fp) hl (pos% «verify_tables» "s47.i0:fs_store.s1#0")
    (.atom (.frameAddr (.n (val% «verify_tables» "s47.i0:fs_store.s1#0")) (vRun (val% «verify_tables» "nxt[0]@2") 13))) (by decide +kernel)
  simp only [GoodS, fixNe, Good] at g
  have e2355 : σh (.n (val% «verify_tables» "s47.i0:fs_store.s1#0")) = ptr (vtRunAt cert (val% «verify_tables» "nxt[0]@2") fp) := by
    rw [g]; exact (vtWb_frames H cert fs fp).1
  have e766 : σh (.n (val% «verify_tables» "zeta1")) = ptr (H.ownJ fs fp 16) := by
    rw [s699, ← a16, vtWb_alloc H cert fs fp (by norm_num)]
  refine vtZ_complete (rd := rd) (w := vtWb H cert fs fp) hl (m := H.point.length) (n := H.n) (τ := H.τ)
    (fun t ht ↦ vtAB_n_ge hs.hr ht) (vtAB_n_ex hs.hr) (vtAB_n_le hs) (by have := hs.hμ33; omega)
    (vtAB_param (by norm_num)) ?_ (fun i hi ↦ M.low i (by norm_num; omega))
    (vtWb_misc H cert fs fp).2.1 hst ?_ (S0 := H.Sz)
    (tr := vtTr fs cert fp (fps.getD 125 0)) ?_ h.hxR ?_ ?_ ?_ ?_ (zs1 := H.point.map (1 + ·)) ?_
    (by simpa using vtAB_n_le hs) ?_ ?_
  · intro t ht
    have := skb (2 + t) (by omega)
    rw [show val% «verify_tables» "kb[0]" + (2 + t) = val% «verify_tables» "kb[2]" + t by omega] at this
    rw [this, show 2 + t = t + 1 + 1 by omega]
    simp only [List.cons_append, List.nil_append, List.getD_cons_succ]
    rw [vtTauList_getD ht]
  · intro k hk
    rw [e2355]
    have l := M.runZc k (by rw [cellsList_length]; exact hk)
    have r := hrun k hk
    simp only [vRun, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk,
      Option.map_some, Option.getD_some] at r
    rw [r]
    convert l using 1
    interval_cases k <;> rfl
  · rw [e2355]; simp [vtTr, l10Ptr]
  · rw [e53, et, vtAB_param (i := 1) (by norm_num), show (H.args B).getD 1 0 = ptr B.cur from rfl, ← ptr_add]
    exact M.zR hn
  · rw [e54, et]; exact M.zC hn
  · rw [e59, et]; exact M.zK hn
  · rw [vtAB_param (by norm_num), et]; exact M.chi
  · rw [e766]; exact M.z1
  · rw [e69, et]; exact M.zP hn
  · intro hn0
    exact vtAB_loop h hn M hn0

end

end
end LeanVM.Guest.B1.Tables
