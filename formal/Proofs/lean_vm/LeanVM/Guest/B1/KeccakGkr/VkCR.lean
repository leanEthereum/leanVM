/-
  LeanVM.Guest.B1.KeccakGkr.VkCR

  `verify_keccak`'s loads and frame runs, on the layout.
-/

module

public import LeanVM.Guest.B1.KeccakGkr.VkCM
public import LeanVM.Guest.B1.KeccakGkr.VkCR1
public import LeanVM.Guest.B1.KeccakGkr.VkCCK
import LeanVM.Guest.B1.KeccakGkr.VkCRV
import LeanVM.Guest.B1.KeccakGkr.VkCA
import LeanVM.Guest.B1.KeccakGkr.LayerW
import LeanVM.Guest.B1.KeccakGkr.LayerCPlaced
import LeanVM.Guest.B1.KeccakGkr.VkBody
import LeanVM.Guest.B1.KeccakGkr.VkHoldsOf
import LeanVM.Guest.B1.KeccakGkr.VkCE
public import LeanVM.Core.Memory.Atoms
import LeanVM.Facts.LayoutNumbers
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«verify_keccak»

/-!
# The loads and the frame runs

`vk_loads`: every load of the body is through one of the pointers `vkGroups` lists, at an offset
in its range (a kernel check). `loads_in`: on the layout (`Ctx`), each lands in the caller's
words, the buffers or a callee's returned layout (the pointers the body computes from
`VkCRV`). `vk_runs`: the three frame runs lie in the frame, apart, each covered by its
`frameAddr` run of the body.
-/

namespace LeanVM.Guest.B1.VerifySub

set_option guest.valFn "verify_keccak"

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Guest.B1
open LeanVM.Core.Memory LeanVM.Guest.Memory
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

/-- Step `s ≥ 1`'s pointers: its point's, its flips'. -/
def stepGroups (s : ℕ) : List (V × ℕ × ℕ) :=
  (.n (stepB s + 1), 0, 1) :: (List.range (iotaUsed s).length).map fun j ↦ (.n (stepB s + 6 + 2 * j), 0, 7)

/-- The pointers the body loads through, with their offsets' ranges. -/
def vkGroups : List (V × ℕ × ℕ) :=
  [(.n v% "fs0", 8, 13), (.n v% "cursor@1", 0, 1), (.n v% "rho", 0, 4), (.n v% "weights", 0, lit% nVirtualCols),
    (.n v% "z_vals", 0, 4), (.n v% "slices", 0, 64),
    (.n v% "rounds", 0, 5), (.n v% "claims", 0, 286), (.n v% "inst_tree", 0, 30), (.n v% "segment", 0, 1),
        (.n v% "opened", 0, 5), (.n v% "slot_z", 0, 6),
    (.n v% "layers_fs", 8, 13), (.n v% "slot_fs", 8, 13), (.n v% "slot_cursor", 0, 64), (.n v% "last_seg", 0, 1),
        (.n v% "slice_point", 0, 6),
    (.n v% "kc_lanes", 0, 25)] ++ (List.range 11).flatMap fun k ↦ stepGroups (k + 1)

/-- A load through one of `vkGroups`. -/
def inGroups (q : V × ℕ) : Bool :=
  vkGroups.any fun g ↦ g.1 == q.1 && decide (g.2.1 ≤ q.2) && decide (q.2 < g.2.2)

theorem vk_loads : (vkPre.filterMap Stmt.loadS).all inGroups = true := by decide +kernel

/-- A load at `ptr a` and `off`, inside an entry of a layout. -/
theorem ld_at {L : Main.Layout} {b : ℕ} {ws : List E} (hq : (b, ws) ∈ L) {T : ℕ → Prop}
    (hT : ∀ i, Main.RegionL L i → T i) {p : E} {a off : ℕ} (hp : p = ptr a) (h1 : b ≤ a + off)
    (h2 : a + off < b + ws.length) :
    ∃ i, p.limb 0 * addressOfIndex off = addressOfIndex i ∧ T i :=
  ⟨a + off, by rw [hp]; exact Main.addr_ofK a off, hT _ ⟨(b, ws), hq, h1, h2⟩⟩

namespace VkData

variable {D : VkData} {fs : FnId → ℕ} {cert : FnId → V → ℕ} {κ : ℕ} {rd : Reader} {A : VkAt} {fp : ℕ}
  {fps : List ℕ} {outs : List (List E × Main.Layout)} {dems : List Main.Layout}

/-- Where a load may land: the caller's words, the frame runs, the buffers, a callee's returned
layout. -/
def LdIn (D : VkData) (fs : FnId → ℕ) (cert : FnId → V → ℕ) (A : VkAt) (fp : ℕ) (fps : List ℕ)
    (outs : List (List E × Main.Layout)) (dems : List Main.Layout) (i : ℕ) : Prop :=
  Main.RegionL (D.linA A) i ∨ Main.RegionL ([] : Main.Layout) i ∨
    Main.RegionL (D.Lret cert fp ++ D.Lfr cert fp) i ∨ Main.RegionL (D.bufA fs A fp fps outs dems) i ∨
    outRegion (D.kidsAt fs cert A fp fps outs dems) outs i

/-- **The loads land in the layout.** -/
theorem loads_in (h : D.Ok) (hc : D.Ctx fs cert κ rd A fp fps outs dems) :
    ∀ q ∈ vkPre.filterMap Stmt.loadS, ∃ i,
      (D.σA fs cert rd A fp outs q.1).limb 0 * addressOfIndex q.2 = addressOfIndex i ∧
      (Main.RegionL (D.linA A) i ∨ Main.RegionL ([] : Main.Layout) i ∨
        Main.RegionL (D.Lret cert fp ++ D.Lfr cert fp) i ∨ Main.RegionL (D.bufA fs A fp fps outs dems) i ∨
        outRegion (D.kidsAt fs cert A fp fps outs dems) outs i) := by
  have hτ1 := h.1
  have hτ2 := h.2.1
  have hchis := h.2.2.1
  have hcsL := h.2.2.2.1
  have hesL := h.2.2.2.2.1
  have hslL : D.slices.length = 64 := h.2.2.2.2.2.2.2.1
  have hxL := xs_len h
  have hpL := point_len h
  have hwL : lit% nVirtualCols ≤ keccakOutputWords + keccakInputWords := by decide +kernel
  have hrL : D.rounds.length = D.nm := by simp [rounds, nm, ms_len h]; omega
  have hny : D.ny = D.τ - 3 := rfl
  have hnm : D.nm = D.τ - 4 := rfl
  have hrhoL : (D.chis.take D.τ ++ ((⟨D.S, []⟩ : Fs).squeezeN 1).1).length = D.τ + 1 := by
    simp [Fs.squeezeN]; omega
  -- where the loads land
  have mLin : ∀ {b ws}, (b, ws) ∈ D.linA A → ∀ {p : E} {a off : ℕ}, p = ptr a → b ≤ a + off →
      a + off < b + ws.length →
      ∃ i, p.limb 0 * addressOfIndex off = addressOfIndex i ∧ D.LdIn fs cert A fp fps outs dems i :=
    fun hq _ _ _ hp h1 h2 ↦ ld_at hq (fun _ hi ↦ Or.inl hi) hp h1 h2
  have mBuf : ∀ {b ws}, (b, ws) ∈ D.bufA fs A fp fps outs dems → ∀ {p : E} {a off : ℕ}, p = ptr a →
      b ≤ a + off → a + off < b + ws.length →
      ∃ i, p.limb 0 * addressOfIndex off = addressOfIndex i ∧ D.LdIn fs cert A fp fps outs dems i :=
    fun hq _ _ _ hp h1 h2 ↦ ld_at hq (fun _ hi ↦ Or.inr (Or.inr (Or.inr (Or.inl hi)))) hp h1 h2
  have mOut : ∀ k < 15, ∀ {b ws}, (b, ws) ∈ (outs.getD k ([], [])).2 → ∀ {p : E} {a off : ℕ}, p = ptr a →
      b ≤ a + off → a + off < b + ws.length →
      ∃ i, p.limb 0 * addressOfIndex off = addressOfIndex i ∧ D.LdIn fs cert A fp fps outs dems i :=
    fun k hk _ _ hq _ _ _ hp h1 h2 ↦
      ld_at hq (fun _ hi ↦ Or.inr (Or.inr (Or.inr (Or.inr (ctx_outRegion hc hk hi))))) hp h1 h2
  -- the values
  have e0 : D.σA fs cert rd A fp outs (.n v% "fs0") = ptr A.fsE := by rw [σA_param (by decide)]; rfl
  have e1 : D.σA fs cert rd A fp outs (.n v% "cursor@1") = ptr A.curE := by rw [σA_param (by decide)]; rfl
  have e2 : D.σA fs cert rd A fp outs (.n v% "tau_g") = gen ^ D.τ := by rw [σA_param (by decide)]; rfl
  have e3 : D.σA fs cert rd A fp outs (.n v% "rho") = ptr A.rhoE := by rw [σA_param (by decide)]; rfl
  have e4 : D.σA fs cert rd A fp outs (.n v% "weights") = ptr A.wtsE := by rw [σA_param (by decide)]; rfl
  have e7 : D.σA fs cert rd A fp outs (.n v% "z_vals") = ptr A.zvE := by rw [σA_param (by decide)]; rfl
  have e8 : D.σA fs cert rd A fp outs (.n v% "slices") = ptr A.slE := by rw [σA_param (by decide)]; rfl
  have hm : [Stmt.atom (.hint (.allocDyn (.n v% "rounds") (.n v% "rounds~4"))),
      .atom (.hint (.alloc (.n v% "claims") 286)),
      .atom (.hint (.alloc (.n v% "inst_tree") 30)), .atom (.mul (.n v% "slot_z") (.n v% "z_vals") (.n v% "tau_g"))].all
        (fun t ↦ vkT.any fun s ↦ stmtEqb s t) = true := by decide +kernel
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hm
  have e53 : D.σA fs cert rd A fp outs (.n v% "rounds") = ptr (vkB53 fs fp) := by
    rw [σA_allocDyn (mem_of_any hm.1)]; simp (config := { decide := true }) [w]
  have e92 : D.σA fs cert rd A fp outs (.n v% "claims") = ptr (D.b92 fs fp) := by
    rw [σA_alloc (mem_of_any hm.2.1)]; simp (config := { decide := true }) [w]
  have e96 : D.σA fs cert rd A fp outs (.n v% "inst_tree") = ptr (D.b96 fs fp) := by
    rw [σA_alloc (mem_of_any hm.2.2.1)]; simp (config := { decide := true }) [w]
  have e719 : D.σA fs cert rd A fp outs (.n v% "slot_z") = ptr (A.zvE + D.τ) := by
    have g := vk_good (rd := rd) (w := D.w fs cert fp outs) (args := D.argsA A) rfl (mem_of_any hm.2.2.2) rfl
    have e : D.σA fs cert rd A fp outs (.n v% "slot_z") =
        D.σA fs cert rd A fp outs (.n v% "z_vals") * D.σA fs cert rd A fp outs (.n v% "tau_g") :=
      Fwd.good_mulN (rd := rd) (S := vkSt) (w := D.w fs cert fp outs) (σ := D.σA fs cert rd A fp outs)
        (by norm_num) (by norm_num) g
    rw [e, e7, e2, ptr_mul_gen_pow]
  have e651 : D.σA fs cert rd A fp outs (.n v% "layers_fs") = ptr (layRunAt cert (firstOf 11) (fps.getD 11 0)) := by
    rw [σA_oracle_ret (i := v% "layers_fs") (by decide +kernel),
      w_ret (i := v% "layers_fs") (k := 11) (j := 0) (by decide +kernel) (by decide +kernel),
      (ctx_layer hc (k := 11) (by norm_num)).1]
    rfl
  obtain ⟨q6, hr6, hl6⟩ := ctx_kid6 hc
  have e723 : D.σA fs cert rd A fp outs (.n v% "slot_fs") = ptr q6 := by
    rw [σA_oracle_ret (i := v% "slot_fs") (by decide +kernel),
      w_ret (i := v% "slot_fs") (k := 14) (j := 0) (by decide +kernel) (by decide +kernel), hr6]
    rfl
  have e724 : D.σA fs cert rd A fp outs (.n v% "slot_cursor") = ptr (A.curE + D.lcur 12 + 8 + 2 * D.nm + 2 * 6) := by
    rw [σA_oracle_ret (i := v% "slot_cursor") (by decide +kernel),
      w_ret (i := v% "slot_cursor") (k := 14) (j := 1) (by decide +kernel) (by decide +kernel), hr6]
    exact ptr_mul_gen_pow _ _
  obtain ⟨ws13, hd13, hws13⟩ := ctx_kidL hc
  -- the layers' buffers
  have lay : ∀ k < 12, ∃ rp : ℕ → E, (outs.getD k ([], [])).2 =
      layerBufs (D.layer k) (firstOf k) (ptr (A.curE + D.lcur k)) rp (layBase fs fps k) ++
        [(layRunAt cert (firstOf k) (fps.getD k 0), cellsList ((D.layer k).betaSt (firstOf k)))] :=
    fun k hk ↦ (ctx_layer hc hk).2
  have hy : ∀ k < 12, (D.layer k).y = D.τ - 3 := fun k hk ↦ D.layer_y h (by omega)
  have hchs : ∀ k < 12, ((D.layer k).chs (firstOf k)).length = D.τ - 3 := fun k hk ↦ by
    rw [LayerData.chs_length (D.layer_ok h hk).pack_len, hy k hk]
  intro q hq
  have hg := List.all_eq_true.mp vk_loads q hq
  simp only [inGroups, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hg
  obtain ⟨⟨gp, lo, hi⟩, hgm, ⟨hp, hlo⟩, hhi⟩ := hg
  obtain ⟨p, off⟩ := q
  simp only at hp hlo hhi ⊢
  subst hp
  change ∃ i, _ ∧ D.LdIn fs cert A fp fps outs dems i
  simp only [vkGroups, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_flatMap, List.mem_range, Prod.mk.injEq] at hgm
  rcases hgm with (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) | ⟨k, hk, hsg⟩
  · exact mLin (b := A.fsE) (ws := cellsList D.S) (by simp [linA, vkLin]) e0 (by omega)
      (by rw [cellsList_length]; omega)
  · exact mLin (b := A.curE) (ws := D.xs) (by simp [linA, vkLin]) e1 (by omega) (by omega)
  · exact mLin (b := A.rhoE) (ws := D.chis.take D.τ ++ ((⟨D.S, []⟩ : Fs).squeezeN 1).1)
      (by simp [linA, vkLin]) e3 (by omega) (by omega)
  · exact mLin (b := A.wtsE) (ws := D.cs ++ D.es) (by simp [linA, vkLin]) e4 (by omega)
      (by rw [List.length_append]; omega)
  · exact mLin (b := A.zvE) (ws := D.point) (by simp [linA, vkLin]) e7 (by omega) (by omega)
  · exact mLin (b := A.slE) (ws := D.slices) (by simp [linA, vkLin]) e8 (by omega) (by omega)
  · exact mBuf (b := vkB53 fs fp) (ws := (D.rec0 A.curE outs ++ ((dems.getD 13 []).headD (0, [])).2).take (5 * D.ny))
      (by rw [bufA_eq]; simp) e53 (by omega) (by simp [rec0]; omega)
  · exact mBuf (b := D.b92 fs fp) (ws := (D.claims fs A.rhoE A.wtsE fps).take 286) (by rw [bufA_eq]; simp)
      e92 (by omega) (by simp [claims_len h]; omega)
  · exact mBuf (b := D.b96 fs fp) (ws := (vkEqTab (D.inst.take 4) 4).take 30) (by rw [bufA_eq]; simp)
      e96 (by omega) (by simp [vkEqTab_len h]; omega)
  · exact mLin (b := A.rhoE) (ws := D.chis.take D.τ ++ ((⟨D.S, []⟩ : Fs).squeezeN 1).1)
      (by simp [linA, vkLin]) (valSeg h hc) (by omega) (by omega)
  · exact mBuf (b := vkB53 fs fp) (ws := (D.rec0 A.curE outs ++ ((dems.getD 13 []).headD (0, [])).2).take (5 * D.ny))
      (by rw [bufA_eq]; simp) (valOpened h hc) (by omega)
      (by rw [hd13]; simp [rec0, hws13, hrL]; omega)
  · exact mLin (b := A.zvE) (ws := D.point) (by simp [linA, vkLin]) e719 (by omega) (by omega)
  · obtain ⟨rp, hL⟩ := lay 11 (by norm_num)
    exact mOut 11 (by norm_num) (b := layRunAt cert (firstOf 11) (fps.getD 11 0))
      (ws := cellsList ((D.layer 11).betaSt (firstOf 11))) (by rw [hL]; simp) e651 (by omega)
      (by rw [cellsList_length]; omega)
  · exact mOut 14 (by norm_num) (b := q6) (ws := cellsList D.P6.2.2.state) (by rw [hl6]; simp) e723 (by omega)
        (by rw [cellsList_length]; omega)
  · exact mLin (b := A.curE) (ws := D.xs) (by simp [linA, vkLin]) e724 (by omega) (by omega)
  · obtain ⟨rp, hL⟩ := lay 11 (by norm_num)
    have := hchs 11 (by norm_num)
    exact mOut 11 (by norm_num) (b := layBase fs fps 11) (ws := (D.layer 11).chs (firstOf 11))
      (by rw [hL]; simp [layerBufs_eq]) (valLastPt h hc) (by omega) (by omega)
  · obtain ⟨rp, hL⟩ := lay 11 (by norm_num)
    have := hy 11 (by norm_num)
    have := locPt_length h (k := 11) (by norm_num)
    exact mOut 11 (by norm_num) (b := layBase fs fps 11 + (D.layer 11).y + 33)
      (ws := (D.layer 11).locPt (firstOf 11)) (by rw [hL]; simp [layerBufs_eq]) (valLastLocal h hc)
      (by omega) (by omega)
  · obtain ⟨rp, hL⟩ := lay 11 (by norm_num)
    have := hy 11 (by norm_num)
    exact mOut 11 (by norm_num) (b := layBase fs fps 11 + (D.layer 11).y + 44)
      (ws := lanesOut ((D.layer 11).locPt (firstOf 11)) ((D.layer 11).beta (firstOf 11)).1)
      (by rw [hL]; simp [layerBufs_eq]) (valLastLanes h hc) (by omega) (by rw [lanesOut_length]; omega)
  · -- a step's
    have hk12 : k < 12 := by omega
    obtain ⟨rp, hL⟩ := lay k hk12
    have := hy k hk12
    simp only [stepGroups, List.mem_cons, List.mem_map, List.mem_range, Prod.mk.injEq] at hsg
    rcases hsg with ⟨rfl, rfl, rfl⟩ | ⟨j, hj, rfl, rfl, rfl⟩
    · have := hchs k hk12
      have e := valStepPt h hc (s := k + 1) (by omega) (by omega)
      rw [Nat.add_sub_cancel] at e
      rw [e]
      exact mOut k (by omega) (b := layBase fs fps k) (ws := (D.layer k).chs (firstOf k))
        (by rw [hL]; simp [layerBufs_eq]) rfl (by omega) (by omega)
    · have e := valStepFl h hc (s := k + 1) (by omega) (by omega) hj
      rw [Nat.add_sub_cancel] at e
      rw [e]
      exact mOut k (by omega) (b := layBase fs fps k + (D.layer k).y + 69)
        (ws := flipsOf (laterWeights (lanesOut ((D.layer k).locPt (firstOf k)) ((D.layer k).beta (firstOf k)).1)
          (eqKernel (((D.layer k).locPt (firstOf k)).take 6))))
        (by rw [hL]; simp [layerBufs_eq]) rfl (by omega) (by simp [flipsOf]; omega)

/-- The three frame runs' atoms are the body's. -/
theorem vk_addr_mem :
    Stmt.atom (.frameAddr (.n step0I) (vRun v% "seg_run" 13)) ∈ (fn% «verify_keccak»).body ∧
    Stmt.atom (.frameAddr (.n v% "fs0@13~4") (vRun v% "gamma_run" 13)) ∈ (fn% «verify_keccak»).body ∧
    Stmt.atom (.frameAddr (.n (vkE + 6)) (vRun (slP v% "slice" 15) 13)) ∈ (fn% «verify_keccak»).body := by
  have h : [Stmt.atom (.frameAddr (.n step0I) (vRun v% "seg_run" 13)),
      .atom (.frameAddr (.n v% "fs0@13~4") (vRun v% "gamma_run" 13)),
      .atom (.frameAddr (.n (vkE + 6)) (vRun (slP v% "slice" 15) 13))].all
        (fun t ↦ vkPre.any fun s ↦ stmtEqb s t) = true := by
    decide +kernel
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at h
  rw [vk_body, vkT_pre]
  exact ⟨List.mem_append_left _ (mem_of_any h.1), List.mem_append_left _ (mem_of_any h.2.1),
    List.mem_append_left _ (mem_of_any h.2.2)⟩

/-- Two of the body's frame runs of disjoint values lie apart in the frame. -/
theorem vk_runs_apart
    (hri : ∀ f fn, coreProgram.find? f = some fn → ∀ p r rs p' r' rs',
      Atom.frameAddr p (r :: rs) ∈ blockAtoms fn.body →
      Atom.frameAddr p' (r' :: rs') ∈ blockAtoms fn.body →
      ∀ (k : ℕ) (hk : k < (r :: rs).length) (k' : ℕ) (hk' : k' < (r' :: rs').length),
        cert f r + k = cert f r' + k' → (r :: rs)[k] = (r' :: rs')[k'])
    {p p' r r' : ℕ} (hm : Stmt.atom (.frameAddr (.n p) (vRun r 13)) ∈ (fn% «verify_keccak»).body)
    (hm' : Stmt.atom (.frameAddr (.n p') (vRun r' 13)) ∈ (fn% «verify_keccak»).body)
    (hne : r + 13 ≤ r' ∨ r' + 13 ≤ r) :
    cert fn_idx% «verify_keccak» (.n r) + 13 ≤ cert fn_idx% «verify_keccak» (.n r') ∨
      cert fn_idx% «verify_keccak» (.n r') + 13 ≤ cert fn_idx% «verify_keccak» (.n r) := by
  rw [vRun_13] at hm hm'
  by_contra hc
  rcases le_total (cert fn_idx% «verify_keccak» (.n r)) (cert fn_idx% «verify_keccak» (.n r')) with h | h
  · have e := hri _ _ find_vk _ _ _ _ _ _ (mem_blockAtoms hm) (mem_blockAtoms hm')
      (cert fn_idx% «verify_keccak» (.n r') - cert fn_idx% «verify_keccak» (.n r)) (by simp; omega) 0
      (by simp) (by omega)
    rw [vRun13_get _ _ (by omega), vRun13_get _ _ (by omega)] at e
    have := congrArg V.idx e
    simp only at this
    omega
  · have e := hri _ _ find_vk _ _ _ _ _ _ (mem_blockAtoms hm') (mem_blockAtoms hm)
      (cert fn_idx% «verify_keccak» (.n r) - cert fn_idx% «verify_keccak» (.n r')) (by simp; omega) 0
      (by simp) (by omega)
    rw [vRun13_get _ _ (by omega), vRun13_get _ _ (by omega)] at e
    have := congrArg V.idx e
    simp only at this
    omega

/-- **The frame runs**: in the frame, apart, each covered by a `frameAddr` run of the body. -/
theorem vk_runs (hfit : Lift.RunsFit fs cert)
    (hri : ∀ f fn, coreProgram.find? f = some fn → ∀ p r rs p' r' rs',
      Atom.frameAddr p (r :: rs) ∈ blockAtoms fn.body →
      Atom.frameAddr p' (r' :: rs') ∈ blockAtoms fn.body →
      ∀ (k : ℕ) (hk : k < (r :: rs).length) (k' : ℕ) (hk' : k' < (r' :: rs').length),
        cert f r + k = cert f r' + k' → (r :: rs)[k] = (r' :: rs')[k']) :
    (∀ fp, Within (D.Lret cert fp ++ D.Lfr cert fp) fp (fs fn_idx% «verify_keccak»)) ∧
    (∀ fp, DisjL (D.Lret cert fp ++ D.Lfr cert fp)) ∧
    ∀ (σ : Val) fp i, Main.RegionL (D.Lret cert fp ++ D.Lfr cert fp) i →
      ∃ q ∈ runs (vkPre.flatMap (flEvs σ)), fp + cert fn_idx% «verify_keccak» q.1 ≤ i ∧
        i < fp + cert fn_idx% «verify_keccak» q.1 + q.2 := by
  obtain ⟨m67, m658, mL⟩ := vk_addr_mem
  have f68 := runFit hfit find_vk m67
  have f650 := runFit hfit find_vk m658
  have fL := runFit hfit find_vk mL
  have a1 := vk_runs_apart hri m67 m658 (by omega)
  have a2 := vk_runs_apart hri m67 mL (by decide)
  have a3 := vk_runs_apart hri m658 mL (by decide)
  have hb : ∀ {p r : ℕ}, Stmt.atom (.frameAddr (.n p) (vRun r 13)) ∈ (fn% «verify_keccak»).body →
      Stmt.atom (.frameAddr (.n p) (vRun r 13)) ∈ vkPre := fun {p r} h ↦ by
    rw [vk_body, vkT_pre] at h
    rcases List.mem_append.mp h with h | h
    · exact h
    · simp at h
  simp only [Lret, Lfr]
  refine ⟨fun fp q hq ↦ ?_, fun fp ↦ ?_, fun σ fp i ⟨q, hq, h1, h2⟩ ↦ ?_⟩
  · simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> simp only [cellsList_length] <;> omega
  · simp only [List.cons_append, List.nil_append, DisjL, List.pairwise_cons, List.mem_cons,
      List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, List.Pairwise.nil, cellsList_length,
      IsEmpty.forall_iff, implies_true, and_true]
    omega
  · simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> simp only [cellsList_length] at h2
    · exact ⟨_, runs_mem (hb mL), h1, h2⟩
    · exact ⟨_, runs_mem (hb m67), h1, h2⟩
    · exact ⟨_, runs_mem (hb m658), h1, h2⟩

end VkData

end
end LeanVM.Guest.B1.VerifySub
