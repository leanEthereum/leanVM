/-
  Guest.CompletenessBounds.VsCount

  `verify_sub`'s instructions on a child, per opcode, by its callees at the child's opening arm:
  the static callees' counts (`Count/VsCountData`), `verify_tables`', the terminal's and its opening
  arm's by their trees' shapes (`kcVtW`, `kcTermW`, `Count.osCnt`), and its three callees with no
  static bound within ratios of their words.
-/

module

public import Guest.CoreRef
import Guest.Count.VsCountChkX
import Guest.Count.VsCountChkM
import Guest.Count.VsCountChkS
import Guest.Count.VsCountChkD
import Guest.Count.VsCountChkJ
import Guest.Count.VsCountChkK
import Guest.Count.RatioV
public import Guest.CompletenessBounds.FlatShape
public import Guest.Functions.VerifySub.BoundsB
import Guest.Count.VsWB
public import Guest.Count.VsWordsOs
import Guest.Count.OsCntAll
public import Guest.Data.NameStrings

/-!
# `verify_sub`'s instructions per opening arm

`Functions.VerifySub.vsNames μ r d`: `verify_sub`'s sixteen callees in call order, the squeeze's arm at the
stack log `μ` sixth, the bus grind's at the depth `d` eighth, its opening arm `openName μ`
fifteenth. `vsWs op c Bs`: a bound on each callee's instructions of `op`, the static ones' from the
`V` certificates, the two dispatches' the largest of their arms'
(`vsSqMax`, `vsBgMax`), `verify_tables`' and the terminal's from the `W` certificates (`kcVtW`,
`kcTermW`: their trees within B1's `vtWB`, `termWB`), `verify_bus_gkr`'s, the point-copy loop
`verify_sub_loop0`'s and `verify_keccak`'s within their ratios of their words `Bs[8]`, `Bs[10]`, `Bs[12]`, the arm's (arm `c`,
stack log `20 + c`) callee by callee (`kcOsT`, which is `Count.osCnt`: `level_queries`, whose loops' counts are hinted, within
its ratio of its words). `vs_weight_le`: a `verify_sub` node of
Functions-d's shape (`vsTs` at `Count.vsWordsOs`) weighs at most its frame's weight and `vsWs`.
`vs_weight_le_vsTs`: with `verify_bus_gkr`, `verify_sub_loop0` and `verify_keccak` within their ratio words
`Count.vsRatioWords`, at most `vsCountT op c`.
-/

namespace LeanVM.Guest.Budget

open LeanVM.Parameters Common.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest
  Common.Parameters
open LeanVM.Guest.Count

@[expose] public section

/-- `squeeze_point_from`'s arms' instructions of `op`, the largest (`vsStNames` `7 .. 17`). -/
def vsSqMax (op : Opcode) : ℕ :=
  Functions.lmax ((List.range 11).map fun j ↦ (kcVsStT op).getD (7 + j) 0)

/-- `bus_grind_check`'s arms' instructions of `op`, the largest (`vsStNames` `18 .. 31`). -/
def vsBgMax (op : Opcode) : ℕ :=
  Functions.lmax ((List.range 14).map fun j ↦ (kcVsStT op).getD (18 + j) 0)

/-- **The callees' instructions of `op`** at the arm `c`, the three ratio-bounded ones within
the words `Bs`. -/
def vsWs (op : Opcode) (c : ℕ) (Bs : List ℕ) : List ℕ :=
  [(kcVsStT op).getD 0 0, (kcVsStT op).getD 0 0, (kcVsStT op).getD 1 0, (kcVsStT op).getD 2 0,
    (kcVsStT op).getD 3 0, vsSqMax op, (kcVsStT op).getD 4 0, vsBgMax op,
    krVbgA op * Bs.getD 8 0 / 1000, kcVtW op, krVlpA op * Bs.getD 10 0 / 1000, (kcVsStT op).getD 5 0,
    krVkA op * Bs.getD 12 0 / 1000,
    (kcVsStT op).getD 6 0, (kcOsT op).getD c 0, kcTermW op]

theorem vsTab_ok (op : Opcode) : vsTabOk op = true := by
  cases op
  · exact vsTab_ok_x
  · exact vsTab_ok_m
  · exact vsTab_ok_s
  · exact vsTab_ok_d
  · exact vsTab_ok_j
  · exact vsTab_ok_k

/-- A table's entry is a `WeightLe` bound. -/
theorem weightLe_tab {op : Opcode} {j n : ℕ} {f : FnId}
    (h : (kvOkB op j f && kvSBJ op j == n) = true) :
    WeightLe coreProgram (BytecodeLevel.ωArm BytecodeLevel.xmssArmC op) f fun _ => n := by
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨hok, hv⟩ := h
  have hw := kvSB_weightLe hok
  have hn : (coreProgram[j]?).map Fn.id = some f := by
    simp only [kvOkB, Bool.and_eq_true, decide_eq_true_eq] at hok; exact hok.1
  rw [kvSB_idx hn, hv] at hw
  exact hw

/-- A table's entry is a `LoopWeightLe` bound. -/
theorem loopWeightLe_tab {op : Opcode} {j n : ℕ} {f : FnId}
    (h : (kvOkK op j f && kvSKJ op j == n) = true) :
    LoopWeightLe (BytecodeLevel.ωArm BytecodeLevel.xmssArmC op) f n := by
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨hok, hv⟩ := h
  have hw := kvSK_loop hok
  have hn : (coreProgram[j]?).map Fn.id = some f := by
    simp only [kvOkK, Bool.and_eq_true, decide_eq_true_eq] at hok; exact hok.1
  rw [kvSK_idx hn, hv] at hw
  exact hw

theorem vsTab_parts (op : Opcode) :
    (∀ i < 32, (kvOkB op (vsStJ.getD i 0) (vsStNames.getD i 0) &&
      kvSBJ op (vsStJ.getD i 0) == (kcVsStT op).getD i 0) = true) ∧
    (∀ k < 17, (kvOkB op (cclJ.getD k 0) (Functions.Digest.cclNames.getD k 0) &&
      kvSBJ op (cclJ.getD k 0) == (kcCclT op).getD k 0) = true) ∧
    (∀ k < 17, (kvOkB op (ccmJ.getD k 0) (Functions.Digest.mlNames.getD k 0) &&
      kvSBJ op (ccmJ.getD k 0) == (kcCcmT op).getD k 0) = true) ∧
    (kvOkB op lsJ fn_idx% «list_split» && kvSBJ op lsJ == kcLs op) = true ∧
    (∀ i < 4, (kvOkK op (ccLpJ.getD i 0) (ccLpNames.getD i 0) &&
      kvSKJ op (ccLpJ.getD i 0) == (kcCcLpT op).getD i 0) = true) ∧
    (∀ i < 5, decide ((coreProgram[omJ.getD i 0]?).map Fn.id = some (omNames.getD i 0)) = true ∧
      (BytecodeLevel.plumbOf (omJ.getD i 0 + 1)).pmax.getD (BytecodeLevel.opIdx op) 0 = (omT op).getD i 0) := by
  have h := vsTab_ok op
  simp only [vsTabOk, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨h2, h3⟩, hm⟩, h4a⟩, h4b⟩, h5⟩, h6⟩ := h
  refine ⟨fun i hi => ?_, fun k hk => ?_, fun k hk => ?_, ?_, fun i hi => ?_, fun i hi => h6 i hi⟩
  · have := h2 i hi; simp only [Bool.and_eq_true, beq_iff_eq]; exact this
  · have := h3 k hk; simp only [Bool.and_eq_true, beq_iff_eq]; exact this
  · have := hm k hk; simp only [Bool.and_eq_true, beq_iff_eq]; exact this
  · simp only [Bool.and_eq_true, beq_iff_eq]; exact ⟨h4a, h4b⟩
  · have := h5 i hi; simp only [Bool.and_eq_true, beq_iff_eq]; exact this

/-- **`verify_sub`'s static callees.** -/
theorem vsSt_weightLe (op : Opcode) {i : ℕ} (hi : i < 32) :
    WeightLe coreProgram (BytecodeLevel.ωArm BytecodeLevel.xmssArmC op) (vsStNames.getD i 0)
      fun _ => (kcVsStT op).getD i 0 :=
  weightLe_tab ((vsTab_parts op).1 i hi)

/-- **`child_claim_list_last__L{k}`**, at `k`. -/
theorem ccl_weightLe (op : Opcode) {k : ℕ} (hk : k < 17) :
    WeightLe coreProgram (BytecodeLevel.ωArm BytecodeLevel.xmssArmC op) (Functions.Digest.cclNames.getD k 0)
      fun _ => (kcCclT op).getD k 0 :=
  weightLe_tab ((vsTab_parts op).2.1 k hk)

/-- **`child_claim_list_mono_last__L{k}`**, at `k`. -/
theorem ccm_weightLe (op : Opcode) {k : ℕ} (hk : k < 17) :
    WeightLe coreProgram (BytecodeLevel.ωArm BytecodeLevel.xmssArmC op) (Functions.Digest.mlNames.getD k 0)
      fun _ => (kcCcmT op).getD k 0 :=
  weightLe_tab ((vsTab_parts op).2.2.1 k hk)

/-- **`list_split`.** -/
theorem ls_weightLe (op : Opcode) :
    WeightLe coreProgram (BytecodeLevel.ωArm BytecodeLevel.xmssArmC op) fn_idx% «list_split» fun _ => kcLs op :=
  weightLe_tab (vsTab_parts op).2.2.2.1

/-- **The claim lists' loops, per iteration** (`ccLpNames`: `child_claim_list_any`'s and
`child_claim_list_mono`'s). -/
theorem ccLp_loop (op : Opcode) {i : ℕ} (hi : i < 4) :
    LoopWeightLe (BytecodeLevel.ωArm BytecodeLevel.xmssArmC op) (ccLpNames.getD i 0) ((kcCcLpT op).getD i 0) :=
  loopWeightLe_tab ((vsTab_parts op).2.2.2.2.1 i hi)

/-- **The frame weights** of `verify_sub`, `child_claim_list_digest`, `main_loop4`,
`child_claim_list_any`, `child_claim_list_mono`. -/
theorem om_eq (op : Opcode) {i : ℕ} (hi : i < 5) :
    BytecodeLevel.ωArm BytecodeLevel.xmssArmC op (omNames.getD i 0) = (omT op).getD i 0 := by
  obtain ⟨hn, hv⟩ := (vsTab_parts op).2.2.2.2.2 i hi
  rw [ωArm_idx (decide_eq_true_eq.mp hn) (by interval_cases i <;> decide), hv]

theorem squeezeName_eq {j : ℕ} (hj : j < 11) :
    Functions.VerifySub.squeezeNames.getD j 0 = vsStNames.getD (7 + j) 0 := by
  interval_cases j <;> rfl

theorem busGrindName_eq {j : ℕ} (hj : j < 14) :
    Functions.VerifySub.busGrindNames.getD j 0 = vsStNames.getD (18 + j) 0 := by
  interval_cases j <;> rfl

theorem le_vsSqMax (op : Opcode) {j : ℕ} (hj : j < 11) : (kcVsStT op).getD (7 + j) 0 ≤ vsSqMax op :=
  Functions.le_lmax (List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩)

theorem le_vsBgMax (op : Opcode) {j : ℕ} (hj : j < 14) :
    (kcVsStT op).getD (18 + j) 0 ≤ vsBgMax op :=
  Functions.le_lmax (List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩)

/-- **`verify_sub`'s instructions of `op`**: a node of the function level's shape at `Count.vsWordsOs` (`vsTs`)
weighs at most its frame's weight and `vsWs op (μ - 20) (vsBsAt vsWordsOs Bvk μ r)`. -/
theorem vs_weight_le (op : Opcode) {μ r d : ℕ} (hμ1 : 20 ≤ μ) (hμ2 : μ ≤ 30) (hd : d < 14) {Bvk : ℕ} {rd : Reader} {t : Tree} {args rets : List E}
    (h : FlatShape coreProgram fn_idx% «verify_sub» (Functions.VerifySub.vsTs BytecodeLevel.fs vsWordsOs Bvk μ r d) t)
    (hv : t.Valid coreProgram rd args rets) (hb : t.BufsOk coreProgram) :
    t.weight (BytecodeLevel.ωArm BytecodeLevel.xmssArmC op) ≤ BytecodeLevel.ωArm BytecodeLevel.xmssArmC op fn_idx% «verify_sub» +
      (vsWs op (μ - 20) (Functions.VerifySub.vsBsAt vsWordsOs Bvk μ r)).sum := by
  refine FlatShape.weight_le _ _ h hv hb
    (by simp [Functions.VerifySub.vsTs, Functions.namedP, Functions.VerifySub.vsNames, Functions.VerifySub.vsBsAt,
      Functions.VerifySub.vsBsWith, Functions.VerifySub.vsPs, vsWs]) ?_
  intro i hT hW rd' t' args' rets' hv' hb' hTi
  have hi : i < 16 := by simpa [vsWs] using hW
  have st := fun (k : ℕ) (hk : k < 32) (hnk : t'.name = vsStNames.getD k 0) =>
    vsSt_weightLe op hk rd' t' args' rets' hnk hv' hb'
  interval_cases i <;>
    simp only [Functions.VerifySub.vsTs, Functions.VerifySub.vsNames, Functions.VerifySub.vsBsAt,
      Functions.VerifySub.vsBsWith, Functions.VerifySub.vsPs, vsWs, List.getElem_cons_zero,
      List.getElem_cons_succ] at hTi ⊢
  · exact st 0 (by norm_num) hTi.1.1
  · exact st 0 (by norm_num) hTi.1.1
  · exact st 1 (by norm_num) hTi.1.1
  · exact st 2 (by norm_num) hTi.1.1
  · exact st 3 (by norm_num) hTi.1.1
  · exact (st (7 + (μ - 20)) (by omega) (hTi.1.1.trans (squeezeName_eq (by omega)))).trans
      (le_vsSqMax op (by omega))
  · exact st 4 (by norm_num) hTi.1.1
  · exact (st (18 + d) (by omega) (hTi.1.1.trans (busGrindName_eq hd))).trans (le_vsBgMax op hd)
  · exact ratio_le (krVbg_weight op rd' t' args' rets' hTi.1.1 hv' hb') hTi.1.2
  · exact (hTi.2 op rd' args' rets' hv' hb').trans (vtWB_eq op).le
  · exact ratio_le (krVlp_weight op rd' t' args' rets' hTi.1.1 hv' hb') hTi.1.2
  · exact st 5 (by norm_num) hTi.1.1
  · exact ratio_le (krVk_weight op rd' t' args' rets' hTi.1.1 hv' hb') hTi.1.2
  · exact st 6 (by norm_num) hTi.1.1
  · have harm : μ - 20 < Functions.osArms := by simp only [Functions.osArms, Functions.Whir.openArms]; omega
    obtain ⟨hcnt, hok⟩ := osCnt_ok harm op
    exact (os_weight_le op hok hTi.2 hv' hb').trans hcnt.le
  · exact (hTi.2 op rd' args' rets' hv' hb').trans (termWB_eq op).le

/-- The ratio-bounded callees' words at their deployed bounds (`Count.vsRatioWords`), at their callee
slots `8`, `10` and `12`. -/
def vsBs0 : List ℕ :=
  [0, 0, 0, 0, 0, 0, 0, 0, Count.vsRatioWords.getD 0 0, 0, Count.vsRatioWords.getD 1 0, 0,
    Count.vsRatioWords.getD 2 0, 0, 0, 0]

/-- `vsCountT` is the frame's weight and `vsWs` at the three ratio-bounded callees' words. -/
theorem vsCountT_eq (op : Opcode) : ∀ c < 11, (omT op).getD 0 0 +
    (vsWs op c vsBs0).sum = (vsCountT op).getD c 0 := by
  cases op <;> decide +kernel

theorem vsWs_mono (op : Opcode) (c : ℕ) {Bs Bs' : List ℕ} (h8 : Bs.getD 8 0 ≤ Bs'.getD 8 0)
    (h10 : Bs.getD 10 0 ≤ Bs'.getD 10 0) (h12 : Bs.getD 12 0 ≤ Bs'.getD 12 0) :
    (vsWs op c Bs).sum ≤ (vsWs op c Bs').sum := by
  have m := fun (A x y : ℕ) (h : x ≤ y) => Nat.div_le_div_right (c := 1000) (Nat.mul_le_mul_left A h)
  have := m (krVbgA op) _ _ h8; have := m (krVlpA op) _ _ h10; have := m (krVkA op) _ _ h12
  simp only [vsWs, List.sum_cons, List.sum_nil]
  omega

/-- `verify_bus_gkr`'s bound among `verify_sub`'s callees' (`Functions.VerifySub.vsBsWith`), for any frame sizes. -/
theorem vsBsAt_getD8 {fs : FnId → ℕ} (W : Functions.VerifySub.VsWordsOs fs) (Bvk μ r : ℕ) :
    (Functions.VerifySub.vsBsAt W Bvk μ r).getD 8 0 = Functions.Tables.vbgMax fs W.vbg := rfl

/-- `verify_sub_loop0`'s bound among `verify_sub`'s callees' (`Functions.VerifySub.vsBsWith`). -/
theorem vsBsAt_getD10 {fs : FnId → ℕ} (W : Functions.VerifySub.VsWordsOs fs) (Bvk μ r : ℕ) :
    (Functions.VerifySub.vsBsAt W Bvk μ r).getD 10 0 = 32 * W.Krho + fs fn_idx% «verify_sub_loop0» := rfl

/-- `verify_keccak`'s bound among `verify_sub`'s callees' (`Functions.VerifySub.vsBsWith`). -/
theorem vsBsAt_getD12 {fs : FnId → ℕ} (W : Functions.VerifySub.VsWordsOs fs) (Bvk μ r : ℕ) :
    (Functions.VerifySub.vsBsAt W Bvk μ r).getD 12 0 = Bvk := rfl

/-- **`verify_sub`'s instructions of `op` on a tree of Functions-d's shape** (`vsTs` at
`Count.vsWordsOs`), `verify_bus_gkr`'s, `verify_sub_loop0`'s and `verify_keccak`'s bounds within their ratio words
(`vsBs0`): at most `vsCountT op` at the arm `μ - 20`. -/
theorem vs_weight_le_vsTs (op : Opcode) {Bvk μ r d : ℕ} (hμ1 : 20 ≤ μ) (hμ2 : μ ≤ 30)
    (hd : d < 14)
    (h5 : Functions.Tables.vbgMax BytecodeLevel.fs vsWords.vbg ≤ vsBs0.getD 8 0)
    (h6 : 32 * vsWords.Krho + BytecodeLevel.fs fn_idx% «verify_sub_loop0» ≤ vsBs0.getD 10 0) (h7 : Bvk ≤ vsBs0.getD 12 0)
    {rd : Reader} {t : Tree} {args rets : List E}
    (h : FlatShape coreProgram fn_idx% «verify_sub» (Functions.VerifySub.vsTs BytecodeLevel.fs vsWordsOs Bvk μ r d) t)
    (hv : t.Valid coreProgram rd args rets) (hb : t.BufsOk coreProgram) :
    t.weight (BytecodeLevel.ωArm BytecodeLevel.xmssArmC op) ≤ (vsCountT op).getD (μ - 20) 0 := by
  have h1 := vs_weight_le op hμ1 hμ2 hd h hv hb
  have h2 := vsWs_mono op (μ - 20) (Bs := Functions.VerifySub.vsBsAt vsWordsOs Bvk μ r)
    (Bs' := vsBs0) (by rw [vsBsAt_getD8]; exact h5) (by rw [vsBsAt_getD10]; exact h6)
    (by rw [vsBsAt_getD12]; exact h7)
  have h3 := vsCountT_eq op _ (by omega : μ - 20 < 11)
  have h4 := om_eq op (i := 0) (by norm_num)
  simp only [omNames, List.getD_cons_zero] at h4
  omega

end
end LeanVM.Guest.Budget
