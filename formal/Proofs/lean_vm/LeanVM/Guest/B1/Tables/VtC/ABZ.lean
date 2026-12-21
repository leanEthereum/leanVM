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
(`vt_xiR`), its challenge `ξ`. `vtAB_target`: the target is the honest one. `vtAB_zsetup`: statements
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
theorem ownW_getD_Z (tr : ℕ → E) {k : ℕ} (_hk : k < 4) : (H.ownW B tr).getD (126 + k) [] =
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

theorem tailSC_succ_fst (D : VtKidsIn) (k : ℕ) : (D.tailSC (k + 1)).1 = (D.tailSq k).2.state := rfl

/-- Tail round `k`'s state after its squeeze: the slot sumcheck's before round `k + 2`. -/
theorem vt_tailSq_state (H : VtHonest) (B : VtBases) (fs : FnId → ℕ) (k : ℕ) :
    ((H.kidsIn0 B fs).tailSq k).2.state = (H.bcR (k + 2)).1.state := by
  rw [← tailSC_succ_fst]
  have e := congrArg Prod.fst (vt_tail_bcR H B fs (k + 1)).1
  exact e

/-- The batching challenge's sponge: the share's value absorbed after the slot sumcheck. -/
theorem vt_xiFs_eq {H : VtHonest} {σ : Val} (hx : σ (.n (val% «verify_tables» "x@9")) = H.bv) :
    vtXiFs (H.bcR (2 + 2)).1.state σ = H.sB := by
  have e5 : (H.bcR 4).1 = ⟨(H.bcR 4).1.state, []⟩ := bcR_fst H 3
  have e6 : H.sB = (H.bcR 4).1.absorb H.bv dsObserve := by
    simp only [VtHonest.sB, bcEnd, VtHonest.bcR, VtHonest.share, VtHonest.bv, busBits]
  rw [e6, vtXiFs, hx, ← e5]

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
    [(vtAcc0 (layoutOf H.bc H.lm H.rows) H.weights H.beta H.point [H.xs5.getD 0 0, H.xs5.getD 1 0, H.xs5.getD 2 0]
        (H.bcW.getD 0 0) (H.values.getD 0 0)).2,
      (vtAcc1 (layoutOf H.bc H.lm H.rows) H.weights H.beta H.point [H.xs5.getD 0 0, H.xs5.getD 1 0, H.xs5.getD 2 0]
        (H.xs5.getD 3 0) (H.xs5.getD 4 0) (H.bcW.getD 0 0) (H.values.getD 0 0) (H.values.getD 1 0)).2,
      (vtAcc2 (layoutOf H.bc H.lm H.rows) H.weights H.beta H.point [H.xs5.getD 0 0, H.xs5.getD 1 0, H.xs5.getD 2 0]
        (H.xs5.getD 3 0) (H.xs5.getD 4 0) (H.bcW.getD 0 0) (H.values.getD 0 0) (H.values.getD 1 0)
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

local notation "σh" => vtσ rd (vtWo H B cert fs fp fps) (H.args B)

theorem VtMem.ownZ (M : VtMem H B cert fs S₀ fp fps rd) {k : ℕ} (hk : k < 4) :
    ReadsAt rd (ptr (H.ownJ fs fp (126 + k))) ([(zcRoundsW (vtTr fs cert fp (fps.getD 126 0)) H.Sz H.target
        (vtCurZ B) H.xsR H.n).take 105 ++ List.replicate (105 - 3 * (H.n + 1)) 0,
      (zcCprodW H.Sz H.target H.xsR H.n).take 35 ++ List.replicate (35 - (H.n + 1)) 0,
      (zcRkW H.Sz H.target H.xsR H.n).take 34 ++ List.replicate (34 - H.n) 0,
      ((List.range (H.n + 1)).map (prefixProd 1 H.chiW ((H.point.map (1 + ·)).take H.n))).take 35 ++
        List.replicate (35 - (H.n + 1)) 0].getD k []) := by
  have := M.ownR (j := 126 + k) (by omega)
  rwa [VtHonest.ownF, H.ownW_getD_Z B _ hk] at this

theorem VtMem.zR (M : VtMem H B cert fs S₀ fp fps rd) (hn : H.n < 31) :
    ReadsAt rd (ptr (H.ownJ fs fp 126))
      (zcRoundsW (vtTr fs cert fp (fps.getD 126 0)) H.Sz H.target (vtCurZ B) H.xsR H.n) :=
  vt_reads_unpad (M.ownZ (k := 0) (by norm_num)) (by rw [zcRoundsW_len]; omega)

theorem VtMem.zC (M : VtMem H B cert fs S₀ fp fps rd) (hn : H.n < 31) :
    ReadsAt rd (ptr (H.ownJ fs fp 127)) (zcCprodW H.Sz H.target H.xsR H.n) :=
  vt_reads_unpad (M.ownZ (k := 1) (by norm_num)) (by simp [zcCprodW]; omega)

theorem VtMem.zK (M : VtMem H B cert fs S₀ fp fps rd) (hn : H.n < 31) :
    ReadsAt rd (ptr (H.ownJ fs fp 128)) (zcRkW H.Sz H.target H.xsR H.n) :=
  vt_reads_unpad (M.ownZ (k := 2) (by norm_num)) (by simp [zcRkW]; omega)

theorem VtMem.zP (M : VtMem H B cert fs S₀ fp fps rd) (hn : H.n < 31) :
    ReadsAt rd (ptr (H.ownJ fs fp 129))
      ((List.range (H.n + 1)).map (prefixProd 1 H.chiW ((H.point.map (1 + ·)).take H.n))) :=
  vt_reads_unpad (M.ownZ (k := 3) (by norm_num)) (by simp; omega)

theorem VtMem.z1 (M : VtMem H B cert fs S₀ fp fps rd) :
    ReadsAt rd (ptr (H.ownJ fs fp 16)) (H.point.map (1 + ·)) := by
  have := M.ownR (j := 16) (by norm_num)
  rwa [VtHonest.ownF, H.ownW_getD_ne B _ (fun _ ↦ 0) (by norm_num),
    show (H.ownW B fun _ ↦ 0).getD 16 [] = H.ownW0 B (16 + 0) from rfl, VtHonest.ownW0_mid H B (by norm_num)] at this

theorem VtMem.chi (M : VtMem H B cert fs S₀ fp fps rd) : ReadsAt rd (ptr B.chi) H.chiW :=
  M.linR (q := (B.chi, H.chiW)) (by simp [VtHonest.linLAt, VtHonest.linL])

theorem vtAllocVars_Z : vtAllocVars.getD 126 0 = (val% «verify_tables» "zc_rounds") ∧ vtAllocVars.getD 127 0 =
    (val% «verify_tables» "zc_cprod") ∧
    vtAllocVars.getD 128 0 = (val% «verify_tables» "zc_rk") ∧ vtAllocVars.getD 129 0 = (val% «verify_tables» "zc_peq") ∧
    vtAllocVars.getD 16 0 = (val% «verify_tables» "zeta1") := by
  decide +kernel

/-- **The table sumcheck's buffers' pointers.** -/
theorem vtAB_zPtrs :
    σh (.n (val% «verify_tables» "zc_rounds")) = ptr (H.ownJ fs fp 126) ∧ σh (.n
    (val% «verify_tables» "zc_cprod")) = ptr (H.ownJ fs fp 127) ∧
      σh (.n (val% «verify_tables» "zc_rk")) = ptr (H.ownJ fs fp 128) ∧ σh (.n
      (val% «verify_tables» "zc_peq")) = ptr (H.ownJ fs fp 129) := by
  have hl : (H.args B).length = 17 := rfl
  obtain ⟨a5, a6, a7, a8, -⟩ := vtAllocVars_Z
  have e : ∀ (p d j k : ℕ), stmtsEqb [.atom (.hint (.alloc (.n d) k))] ((vtAt p).take 1) = true →
      (val% «verify_tables» "x@9") ≤ d → vtAllocVars.getD j 0 = d → j < 130 → σh (.n d) = ptr (H.ownJ fs fp j) := by
    intro p d j k heq hd hj hj'
    rw [vt_allocAt hl p heq, vtWo_ge H B cert fs fp fps hd, ← hj, vtWo_alloc H cert fs fp hj']
  exact ⟨e (pos% «verify_tables» "zc_rounds") _ 126 105 (by decide +kernel) (by norm_num) a5 (by norm_num),
    e (pos% «verify_tables» "zc_cprod") _ 127 35 (by decide +kernel) (by norm_num) a6 (by norm_num),
    e (pos% «verify_tables» "zc_rk") _ 128 34 (by decide +kernel) (by norm_num) a7 (by norm_num),
    e (pos% «verify_tables» "zc_peq") _ 129 35 (by decide +kernel) (by norm_num) a8 (by norm_num)⟩

/-- The statements the batching challenge's permutation reads, and it. -/
noncomputable def vtXiRest : List Stmt := [
    .atom (.load (.n (val% «verify_tables» "s53.i0:squeeze.s0.i0:fs_perm.s2.t.s0#0")) (.n (val% «verify_tables» "bfs0@3")) 8),
        .atom (.load (.n (val% «verify_tables» "s53.i0:squeeze.s0.i0:fs_perm.s2.t.s0#0[1]")) (.n (val% «verify_tables» "bfs0@3")) 9),
    .atom (.load (.n (val% «verify_tables» "s53.i0:squeeze.s0.i0:fs_perm.s2.t.s0#0[2]")) (.n (val% «verify_tables» "bfs0@3")) 10),
        .atom (.load (.n (val% «verify_tables» "s53.i0:squeeze.s0.i0:fs_perm.s2.t.s0#0[3]")) (.n (val% «verify_tables» "bfs0@3")) 11),
    .atom (.load (.n (val% «verify_tables» "s53.i0:squeeze.s0.i0:fs_perm.s2.t.s0#0[4]")) (.n (val% «verify_tables» "bfs0@3")) 12),
    .atom (.keccak ([.n (val% «verify_tables» "rate[0]@3"), .n (val% «verify_tables» "rate[1]@3"), .n vtZ, .n vtZ, .n vtZ, .n (val% «verify_tables» "s27.u1.s2.u61.s6.t.s0.u2.s2.t.s0.t.s0.t.s0.t.s0.i0:fs_perm.s5.t.s0#1[2]"), .n (val% «verify_tables» "s27.u1.s2.u61.s6.t.s0.u2.s2.t.s0.t.s0.t.s0.t.s0.i0:fs_perm.s5.t.s0#1[3]"), .n (val% «verify_tables» "s27.u1.s2.u61.s6.t.s0.u2.s2.t.s0.t.s0.t.s0.t.s0.i0:fs_perm.s5.t.s0#1[4]"), .n (val% «verify_tables» "s53.i0:squeeze.s0.i0:fs_perm.s2.t.s0#0"), .n (val% «verify_tables» "s53.i0:squeeze.s0.i0:fs_perm.s2.t.s0#0[1]"),
      .n (val% «verify_tables» "s53.i0:squeeze.s0.i0:fs_perm.s2.t.s0#0[2]"), .n (val% «verify_tables» "s53.i0:squeeze.s0.i0:fs_perm.s2.t.s0#0[3]"), .n (val% «verify_tables» "s53.i0:squeeze.s0.i0:fs_perm.s2.t.s0#0[4]")] ++ zeroSlots vtZ) (vRun (val% «verify_tables» "nxt[0]@3") 13) fsFlags)]

theorem vtXiRest_eq : stmtsEqb (((vtAt vtXiLo).take (vtXiHi - vtXiLo)).filter (fun s ↦ !autoB s)) vtXiRest = true := by
  decide +kernel

/-- **The batching challenge**: its permutation's run is the state the rounds start from. -/
theorem vtAB_xi (h : H.Ok) (hs : VtShape H) (hS₀ : capOf S₀ = capOf H.S) (M : VtMem H B cert fs S₀ fp fps rd) :
    σh (.n (val% «verify_tables» "challenge@2")) = H.ξ ∧ RunOf σh (vRun (val% «verify_tables» "nxt[0]@3") 13) H.Sz := by
  have hl : (H.args B).length = 17 := rfl
  obtain ⟨-, hS, -, -⟩ := vtAB_share h hs hS₀ M
  obtain ⟨-, -, -, -, e1659, e1662⟩ := vtAB_shareVals h hs hS₀ M
  obtain ⟨t0, -, -, -⟩ := vtAB_otrVals (H := H) (B := B) (cert := cert) (fs := fs) (fp := fp) (fps := fps)
    (rd := rd) (k := 2) (by norm_num)
  have e1658 : σh (.n (val% «verify_tables» "bfs0@3")) = ptr (fps.getD 125 0 + cert fn_idx% «plain_round» (.n 31)) := t0
  have m := M.otr (k := 2) (by norm_num)
  set S4 := ((H.kidsIn0 B fs).tailSq 2).2.state with hS4
  have ld : ∀ i < 5, LoadHolds rd (σh (.n (val% «verify_tables» "bfs0@3"))) (8 + i) ((cellsList S4).getD (8 + i) 0) := fun i hi ↦ by
    rw [e1658]
    have := m (8 + i) (by rw [cellsList_length]; omega)
    rwa [← List.getD_eq_getElem _ 0] at this
  have rd' : ∀ i < 5, σh (.n ((val% «verify_tables» "s53.i0:squeeze.s0.i0:fs_perm.s2.t.s0#0") + i)) = (cellsList S4).getD (8 + i) 0 ∧
      VSH (coreProgram.Rel rd) rd σh (.atom (.load (.n ((val% «verify_tables» "s53.i0:squeeze.s0.i0:fs_perm.s2.t.s0#0") + i)) (.n (val% «verify_tables» "bfs0@3")) (8 + i))) := fun i hi ↦ by
    interval_cases i
    · exact vt_readAt hl (pos% «verify_tables» "s53.i0:squeeze.s0.i0:fs_perm.s2.t.s0#0") (by decide +kernel) (by decide +kernel) (ld 0 (by norm_num))
    · exact vt_readAt hl (pos% «verify_tables» "s53.i0:squeeze.s0.i0:fs_perm.s2.t.s0#0[1]") (by decide +kernel) (by decide +kernel) (ld 1 (by norm_num))
    · exact vt_readAt hl (pos% «verify_tables» "s53.i0:squeeze.s0.i0:fs_perm.s2.t.s0#0[2]") (by decide +kernel) (by decide +kernel) (ld 2 (by norm_num))
    · exact vt_readAt hl (pos% «verify_tables» "s53.i0:squeeze.s0.i0:fs_perm.s2.t.s0#0[3]") (by decide +kernel) (by decide +kernel) (ld 3 (by norm_num))
    · exact vt_readAt hl (pos% «verify_tables» "s53.i0:squeeze.s0.i0:fs_perm.s2.t.s0#0[4]") (by decide +kernel) (by decide +kernel) (ld 4 (by norm_num))
  have z := vt_zeros (rd := rd) (w := vtWo H B cert fs fp fps) hl
  have pk := vtc_packTop (rd := rd) (wo := vtWo H B cert fs fp fps) hl (x := .n (val% «verify_tables» "x@9")) (b := (val% «verify_tables» "s38.i0:fs_next.s1.i0:fs_pack.s0.i0:top_limb.s1#0")) (t := dsObserve)
    (pos := (pos% «verify_tables» "x@9" + 1)) (by simp) (by decide +kernel)
  have hk : ∀ v ∈ [.n (val% «verify_tables» "rate[0]@3"), .n (val% «verify_tables» "rate[1]@3"), .n vtZ, .n vtZ, .n vtZ, .n (val% «verify_tables» "s27.u1.s2.u61.s6.t.s0.u2.s2.t.s0.t.s0.t.s0.t.s0.i0:fs_perm.s5.t.s0#1[2]"), .n (val% «verify_tables» "s27.u1.s2.u61.s6.t.s0.u2.s2.t.s0.t.s0.t.s0.t.s0.i0:fs_perm.s5.t.s0#1[3]"), .n (val% «verify_tables» "s27.u1.s2.u61.s6.t.s0.u2.s2.t.s0.t.s0.t.s0.t.s0.i0:fs_perm.s5.t.s0#1[4]"), .n (val% «verify_tables» "s53.i0:squeeze.s0.i0:fs_perm.s2.t.s0#0"), .n (val% «verify_tables» "s53.i0:squeeze.s0.i0:fs_perm.s2.t.s0#0[1]"),
      .n (val% «verify_tables» "s53.i0:squeeze.s0.i0:fs_perm.s2.t.s0#0[2]"), .n (val% «verify_tables» "s53.i0:squeeze.s0.i0:fs_perm.s2.t.s0#0[3]"), .n (val% «verify_tables» "s53.i0:squeeze.s0.i0:fs_perm.s2.t.s0#0[4]")], (σh v).limb 2 = 0 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro v (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact pk.1
    · exact pk.2
    · rw [z 0 (by norm_num)]; exact limb_zero 2
    · rw [z 0 (by norm_num)]; exact limb_zero 2
    · rw [z 0 (by norm_num)]; exact limb_zero 2
    · rw [z 1 (by norm_num)]; exact limb_zero 2
    · rw [z 2 (by norm_num)]; exact limb_zero 2
    · rw [z 3 (by norm_num)]; exact limb_zero 2
    · rw [(rd' 0 (by norm_num)).1]; exact cellsOfState_limb2 S4 false 8
    · rw [(rd' 1 (by norm_num)).1]; exact cellsOfState_limb2 S4 false 9
    · rw [(rd' 2 (by norm_num)).1]; exact cellsOfState_limb2 S4 false 10
    · rw [(rd' 3 (by norm_num)).1]; exact cellsOfState_limb2 S4 false 11
    · rw [(rd' 4 (by norm_num)).1]; exact cellsOfState_limb2 S4 false 12
  have hX : VtHS vtXiLo vtXiHi rd σh := by
    refine VtHS.of_vsh (vt_blockR hl vtXiLo (vtXiHi - vtXiLo) vtXiRest vtXiRest_eq fun s hs _ ↦ ?_)
    simp only [vtXiRest, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (rd' 0 (by norm_num)).2
    · exact (rd' 1 (by norm_num)).2
    · exact (rd' 2 (by norm_num)).2
    · exact (rd' 3 (by norm_num)).2
    · exact (rd' 4 (by norm_num)).2
    · exact vtB_keccakAt hl (pos% «verify_tables» "nxt[0]@3") (by decide +kernel) rfl rfl ⟨z 0 (by norm_num), z 1 (by norm_num)⟩ hk
  have x9 := vtc_fsNext (rd := rd) (wo := vtWo H B cert fs fp fps) hl (cur := .n (val% «verify_tables» "cursor@4")) (off := 0) (b := (val% «verify_tables» "x@9"))
    (pos := (pos% «verify_tables» "x@9")) (by decide +kernel) (by decide +kernel)
    (by rw [e1659, loadHolds_mul_gen_pow]; exact M.bcWord h (i := 9) (by norm_num))
  have hpv : FsPackOk σh (.n (val% «verify_tables» "x@9")) ((val% «verify_tables» "x@9") + 1) dsObserve := fsPackOk_of_vals fun i hi ↦ by
    rw [x9.2.1]; exact x9.2.2 i hi
  obtain ⟨ex, hr⟩ := vt_xiR (vt_padRunS hS (by decide)) hX (S4 := S4)
    (by rw [e1658]; exact stateAt_of_readsAt m) hpv
  have hF : vtXiFs S4 σh = H.sB := by
    rw [hS4, vt_tailSq_state H B fs 2]
    exact vt_xiFs_eq e1662
  rw [hF] at ex hr
  exact ⟨ex, hr⟩

/-- **The target**: the bus totals weighted by `ξ`'s powers. -/
theorem vtAB_target (h : H.Ok) (hs : VtShape H) (hS₀ : capOf S₀ = capOf H.S) (M : VtMem H B cert fs S₀ fp fps rd) :
    σh (.n (val% «verify_tables» "bus_target@3")) = H.target := by
  have hl : (H.args B).length = 17 := rfl
  have hx5 := h.hx5
  obtain ⟨ex, -⟩ := vtAB_xi h hs hS₀ M
  obtain ⟨-, -, -, -, -, T0, T1, T2, -⟩ := vtB_complete (vtAB_hyp h hs hS₀ M)
  dsimp only at T0 T1 T2
  have p0 : σh (.n (val% «verify_tables» "zc_xi_pows[0]")) = σh (.n (val% «verify_tables» "challenge@2")) ^ 0 :=
    (zK hl (pos% «verify_tables» "zc_xi_pows[0]") (val% «verify_tables» "zc_xi_pows[0]") (word 1 0) (by decide +kernel)).trans (word_one.trans (pow_zero _).symm)
  have p1 : σh (.n (val% «verify_tables» "zc_xi_pows[1]")) = σh (.n (val% «verify_tables» "challenge@2")) ^ 1 := by
    rw [zM hl (pos% «verify_tables» "zc_xi_pows[1]") (val% «verify_tables» "zc_xi_pows[1]") (val% «verify_tables» "zc_xi_pows[0]") (val% «verify_tables» "challenge@2") (by omega) (by omega) (by decide +kernel), p0, pow_zero, one_mul, pow_one]
  have p2 : σh (.n (val% «verify_tables» "zc_xi_pows[2]")) = σh (.n (val% «verify_tables» "challenge@2")) ^ 2 := by
    rw [zM hl (pos% «verify_tables» "zc_xi_pows[2]") (val% «verify_tables» "zc_xi_pows[2]") (val% «verify_tables» "zc_xi_pows[1]") (val% «verify_tables» "challenge@2") (by omega) (by omega) (by decide +kernel), p1, ← pow_succ]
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

/-- The last tail round's returned run, through `bfs0@3`. -/
theorem vtAB_cap1606 (M : VtMem H B cert fs S₀ fp fps rd) :
    ReadsAt rd (σh (.n (val% «verify_tables» "bfs0@3"))) (cellsList ((H.kidsIn0 B fs).tailSq 2).2.state) := by
  obtain ⟨t0, -, -, -⟩ := vtAB_otrVals (H := H) (B := B) (cert := cert) (fs := fs) (fp := fp) (fps := fps)
    (rd := rd) (k := 2) (by norm_num)
  rw [show (val% «verify_tables» "bfs0@3") = (val% «verify_tables» "bfs0@1") + 4 * 2 from rfl, t0]
  exact M.otr (k := 2) (by norm_num)

/-- **The rounds loop's relation**, on the memory. -/
theorem vtAB_loop (h : H.Ok) (hn : H.n < 31) (M : VtMem H B cert fs S₀ fp fps rd) (hn0 : 0 < H.n) :
    coreProgram.Rel rd fn_idx% «verify_tables_loop0»
      [1, gen ^ H.n, σh (.n (val% «verify_tables» "zc_rounds")), σh (.n (val% «verify_tables» "zc_rk")), σh (.n (val% «verify_tables» "zc_cprod"))] [] := by
  obtain ⟨e53, e54, e59, -⟩ := vtAB_zPtrs (H := H) (B := B) (cert := cert) (fs := fs) (fp := fp) (fps := fps)
    (rd := rd)
  rw [e53, e54, e59]
  refine vt_loopRel h.hxR hn0 _ (B.cur + 15) _ _ (vtRunAt cert (val% «verify_tables» "nxt[0]@3") fp) (fps.getD 126 0) ?_ fun j hj ↦ M.loopR hj
  intro q hq
  simp only [l10Lin, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · have e : recsW (l10Ptr fs cert 0 (vtRunAt cert (val% «verify_tables» "nxt[0]@3") fp) (fps.getD 126 0)) H.Sz H.target (ptr (B.cur + 15))
        H.xsR 0 H.n = zcRoundsW (vtTr fs cert fp (fps.getD 126 0)) H.Sz H.target (vtCurZ B) H.xsR H.n := by
      simp only [recsW, zcRoundsW, Nat.sub_zero, Nat.zero_add]
      rfl
    simp only [Nat.mul_zero, Nat.add_zero]
    rw [e]
    exact M.zR hn
  · exact M.runZc
  · have m := (readsAt_append.mp (readsAt_append.mp M.cur).1).2
    rwa [List.length_append, h.hx5, h.hbcW, ← ptr_add] at m
  · exact M.zK hn
  · exact M.zC hn

set_option maxRecDepth 100000 in
/-- **Statements `vtZLo ..< vtZHi`.** -/
theorem vtAB_zsetup (h : H.Ok) (hs : VtShape H) (hn : H.n < 31) (hS₀ : capOf S₀ = capOf H.S)
    (M : VtMem H B cert fs S₀ fp fps rd) :
    (∀ s ∈ (vtPre.drop vtZLo).take (vtZHi - vtZLo), VSH (coreProgram.Rel rd) rd σh s) ∧
      ZOut σh (vtWo H B cert fs fp fps) H.Sz (vtTr fs cert fp (fps.getD 126 0)) H.xsR H.n := by
  have hl : (H.args B).length = 17 := rfl
  have hw : ∀ i < (val% «verify_tables» "bfs0@1"), vtWo H B cert fs fp fps i = vtWb H cert fs fp i := fun i hi ↦ vtWo_lt H B cert fs fp fps hi
  obtain ⟨-, skb, -, -, -, s699, -⟩ := vtP_secS H B cert fs S₀ fp le_rfl hs M.low M.linP hw
  obtain ⟨-, -, -, -, e1607, -⟩ := vtAB_shareVals h hs hS₀ M
  obtain ⟨-, hrun⟩ := vtAB_xi h hs hS₀ M
  have et := vtAB_target h hs hS₀ M
  obtain ⟨e53, e54, e59, e69⟩ := vtAB_zPtrs (H := H) (B := B) (cert := cert) (fs := fs) (fp := fp) (fps := fps)
    (rd := rd)
  obtain ⟨-, -, -, -, a16⟩ := vtAllocVars_Z
  have g := vt_goodAt (rd := rd) (w := vtWo H B cert fs fp fps) hl (pos% «verify_tables» "s61.i0:fs_store.s1#0")
    (.atom (.frameAddr (.n (val% «verify_tables» "s61.i0:fs_store.s1#0")) (vRun (val% «verify_tables» "nxt[0]@3") 13))) (by decide +kernel)
  simp only [GoodS, fixNe, Good] at g
  have e2355 : σh (.n (val% «verify_tables» "s61.i0:fs_store.s1#0")) = ptr (vtRunAt cert (val% «verify_tables» "nxt[0]@3") fp) := by
    rw [g, vtWo_ge H B cert fs fp fps (by norm_num)]; exact (vtWb_frames H cert fs fp).2.1
  have e766 : σh (.n (val% «verify_tables» "zeta1")) = ptr (H.ownJ fs fp 16) := by
    rw [s699, vtWo_lt H B cert fs fp fps (by norm_num), ← a16, vtWo_alloc H cert fs fp (by norm_num)]
  have hcap := vtAB_cap1606 (H := H) (B := B) (cert := cert) (fs := fs) (fp := fp) (fps := fps) (rd := rd) M
  refine vtZ_complete (rd := rd) (w := vtWo H B cert fs fp fps) hl (m := H.point.length) (n := H.n) (τ := H.τ)
    (fun t ht ↦ vtAB_n_ge hs.hr ht) (vtAB_n_ex hs.hr) (vtAB_n_le hs) (by have := hs.hμ33; omega)
    (vtAB_param (by norm_num)) ?_ (fun i hi ↦ M.low i (by norm_num; omega))
    ((vtWo_ge H B cert fs fp fps (by norm_num)).trans (vtWo_misc H cert fs fp).2.1)
    (fun i hi ↦ ⟨_, hcap (8 + i) (by rw [cellsList_length]; omega), by
      interval_cases i
      exacts [cellsOfState_limb2 _ false 8, cellsOfState_limb2 _ false 9, cellsOfState_limb2 _ false 10,
        cellsOfState_limb2 _ false 11, cellsOfState_limb2 _ false 12]⟩) ?_ (S0 := H.Sz)
    (tr := vtTr fs cert fp (fps.getD 126 0)) ?_ h.hxR ?_ ?_ ?_ ?_ (zs1 := H.point.map (1 + ·)) ?_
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
  · rw [e53, et, e1607, mul_assoc, ← pow_succ, ← ptr_add]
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
