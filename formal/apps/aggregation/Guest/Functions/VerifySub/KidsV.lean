/-
  Guest.Functions.VerifySub.KidsV

  `verify_sub`'s sixteen callees within their bounds by exact trees on an honest child: the plain ones
  and `verify_bus_gkr` from their completeness, the slots and `verify_keccak` from theirs as hypotheses.
-/

module

public import Guest.Functions.VerifySub.KidsA
public import Guest.Functions.VerifySub.Honest.KidsB
public import Guest.Functions.VerifySub.CompleteB
public import Guest.CompletenessBounds.BoundedE
public import Guest.Exact.Ok
public import Guest.Functions.Bits.Log2PlacedAll
public import Guest.Functions.Bits.BusGrindPlacedE
public import Guest.Functions.Ring.CompleteB
public import Guest.Functions.Opening.QueriesPlacedD1
import Guest.Functions.Exact.GPower
import Guest.Functions.Exact.FlatShape
import Mathlib.Tactic.IntervalCases

/-!
# The callees, exact

`VsRunFacts S`: the honest child's facts the plain callees' completeness asks (the bus depth, the stack's
total, the bus grind's proof of work, the ring map's target), which `H/Runs` derives from the bytecode's
length. On them, every callee but the slots and `verify_keccak` is complete within its bound by a tree
exact at every node (`ChildSegs.*_kidE`), and `vs_kidsDepBPRE` gives all sixteen within `vsBsE` by trees
of `vsPsE P`, from the slots' and `verify_keccak`'s `KidOk` at bounds `b j` and predicates `P j`.
-/

namespace LeanVM.Guest.Functions.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Functions
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Node LeanVM.Guest.Memory
open Pcs.Verifier
open Iop
open Common Common.Parameters

@[expose] public section

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ}

/-- A tree exact at every node on the memory. -/
def ExE (rd : Reader) (t : Tree) : Prop := t.Every (ExactAt coreProgram rd)

theorem KidOk.mono {κ : ℕ} {k : KidD} {b b' : ℕ} {P P' : Reader → Tree → Prop}
    (h : KidOk fs cert κ k b P) (hb : b ≤ b') (hP : ∀ rd t, P rd t → P' rd t) : KidOk fs cert κ k b' P' :=
  fun pv ↦ ⟨fun ht ↦ ((h pv).1 ht).mono hb hP, fun hf ↦ ((h pv).2 hf).trans hb⟩

/-- **A callee whose function is exact on every valid tree is `KidOk` by exact trees.** -/
theorem KidOk.exact {κ : ℕ} {k : KidD} {b : ℕ} {P : Reader → Tree → Prop} (h : KidOk fs cert κ k b P)
    (hg : ∀ pv, ExactOk (k pv).f) : KidOk fs cert κ k b fun rd t ↦ ExE rd t :=
  fun pv ↦ ⟨fun ht ↦ (((h pv).1 ht).andEvery (everyOn_exactOk (hg pv))).mono le_rfl fun _ _ h ↦ h.2, (h pv).2⟩

/-! ## The callees exact on every valid tree -/

theorem om_exactFree : ExactFreeG fn_idx% «opening_message__L1_L1» :=
  exactFreeG_of (j := idx% «opening_message__L1_L1») (by decide +kernel)

theorem vbg_exactFree : ExactFreeG fn_idx% «verify_bus_gkr» :=
  exactFreeG_of (j := idx% «verify_bus_gkr») (by decide +kernel)

theorem rst_exactFree : ExactFreeG fn_idx% «ring_switch_target» :=
  exactFreeG_of (j := idx% «ring_switch_target») (by decide +kernel)

theorem kc_exactFree : ExactFreeG fn_idx% «keccak_claims» :=
  exactFreeG_of (j := idx% «keccak_claims») (by decide +kernel)

theorem loop0_exactFree : ExactFreeG fn_idx% «verify_sub_loop0» :=
  exactFreeG_of (j := idx% «verify_sub_loop0») (by decide +kernel)

theorem spf_exactFree {μ : ℕ} (h1 : 20 ≤ μ) (h2 : μ ≤ 30) : ExactFreeG (spfName μ) := by
  interval_cases μ
  · exact exactFreeG_of (j := idx% «squeeze_point_from__L20») (by decide +kernel)
  · exact exactFreeG_of (j := idx% «squeeze_point_from__L21») (by decide +kernel)
  · exact exactFreeG_of (j := idx% «squeeze_point_from__L22») (by decide +kernel)
  · exact exactFreeG_of (j := idx% «squeeze_point_from__L23») (by decide +kernel)
  · exact exactFreeG_of (j := idx% «squeeze_point_from__L24») (by decide +kernel)
  · exact exactFreeG_of (j := idx% «squeeze_point_from__L25») (by decide +kernel)
  · exact exactFreeG_of (j := idx% «squeeze_point_from__L26») (by decide +kernel)
  · exact exactFreeG_of (j := idx% «squeeze_point_from__L27») (by decide +kernel)
  · exact exactFreeG_of (j := idx% «squeeze_point_from__L28») (by decide +kernel)
  · exact exactFreeG_of (j := idx% «squeeze_point_from__L29») (by decide +kernel)
  · exact exactFreeG_of (j := idx% «squeeze_point_from__L30») (by decide +kernel)

/-! ## The honest child's facts -/

/-- **The honest child's facts the plain callees ask**, which `H/Runs` derives from the bytecode's length:
the bus depth's range and its value, the stack's total, the bus grind's proof of work, the bus challenges'
state with nothing pending, the ring map's target and its two inputs' lengths. -/
structure VsRunFacts {bytecode : List K} {iv : Digest256} {c : Child} (S : ChildSegs bytecode iv c) : Prop where
  hd : 20 ≤ S.d ∧ S.d ≤ 31
  hdE : S.d = log2Ceil S.pushT
  hst : Tables.stackTotal S.kappas ≤ 2 ^ 30
  hbp : ((powCell S.busSt).limb 0).lane.toNat % 2 ^ busGrindBits (S.d - 20) = 0
  hs3 : S.s3.pend = []
  hring : S.rs.1 = ringTarget S.kc.2.2 (S.rchs.take ringMapWidth) (S.rchs.drop ringMapWidth)
  hsl : S.kc.2.2.length = 64
  hrchs : S.rchs.length = 16

namespace ChildSegs

variable {bytecode : List K} {iv : Digest256} {c : Child} (S : ChildSegs bytecode iv c)

variable (κ : ℕ) (bs : List ℕ) (sqE : ℕ) (a : ℕ × ℕ × ℕ) (Q : VsKidSlots)

/-- **0, `g_power_of_word`** on the rate's word. -/
theorem gpwRate_kidE {Bg : ℕ} (hg : TotalLe coreProgram fs fn_idx% «g_power_of_word» fun _ ↦ Bg) :
    KidOk fs cert κ ((S.kids bs sqE a Q).getD 0 noKid) Bg ExE := fun _ ↦
  ⟨fun _ ↦ ((vs_gpw_completeAtB κ [] (by have := S.hr4; omega) hg).toDTB.toR.andEvery
    (everyOn_exactOk gpw_exactOk)).mono le_rfl fun _ _ h ↦ h.2, fun h ↦ nomatch h⟩

/-- **1, `g_power_of_word`** on the memory's log. -/
theorem gpwMem_kidE {Bg : ℕ} (hg : TotalLe coreProgram fs fn_idx% «g_power_of_word» fun _ ↦ Bg) :
    KidOk fs cert κ ((S.kids bs sqE a Q).getD 1 noKid) Bg ExE := fun _ ↦
  ⟨fun _ ↦ ((vs_gpw_completeAtB κ [] (by have := S.h30; omega) hg).toDTB.toR.andEvery
    (everyOn_exactOk gpw_exactOk)).mono le_rfl fun _ _ h ↦ h.2, fun h ↦ nomatch h⟩

variable {S} (H : VsRunFacts S)
include H

/-- **2, `log2_ceil_in_the_exponent__L0_L34`** on the push blocks' total. -/
theorem lceL0_kidE (hκ : 6 ≤ κ) :
    KidOk fs cert κ ((S.kids bs sqE a Q).getD 2 noKid)
      (fs fn_idx% «log2_ceil_in_the_exponent__L0_L34» + 2 * fs fn_idx% «assert_small_g_power») ExE := by
  have hd := H.hd
  have hdE := H.hdE
  have hP : S.pushT ≤ 2 ^ 31 := log2Ceil_le_iff.mp (show log2Ceil S.pushT ≤ 31 by omega)
  exact fun _ ↦ ⟨fun _ ↦ log2_L0_completeAtBE κ hκ S.pushT sqE (lt_of_le_of_lt hP (by norm_num))
    (show max 0 (log2Ceil S.pushT) < 34 by omega), fun h ↦ nomatch h⟩

/-- **4, `log2_ceil_in_the_exponent__L16_L34`** on the stack's total. -/
theorem lceL16_kidE (hκ : 6 ≤ κ) :
    KidOk fs cert κ ((S.kids bs sqE a Q).getD 4 noKid)
      (fs fn_idx% «log2_ceil_in_the_exponent__L16_L34» + 2 * fs fn_idx% «assert_small_g_power») ExE := by
  have hst := H.hst
  have hl : log2Ceil (Tables.stackTotal S.kappas) ≤ 30 := log2Ceil_le_iff.mpr hst
  exact fun _ ↦ ⟨fun _ ↦ log2_L16_completeAtBE κ hκ _ sqE (lt_of_le_of_lt hst (by norm_num)) (by omega),
    fun h ↦ nomatch h⟩

/-- **7, `bus_grind_check__L{d - 20}`** on the bus grind's permutation. -/
theorem busGrind_kidE (hκ : 11 ≤ κ) :
    KidOk fs cert κ ((S.kids bs sqE a Q).getD 7 noKid) (fs (busGrindName (S.d - 20))) ExE := by
  have hd := H.hd
  exact fun _ ↦ ⟨fun _ ↦ (bus_grind_check_completeDTBR (d := S.d - 20) (List.mem_range.2 (by omega)) hκ
    fun _ _ hL ↦ ⟨rfl, _, _, rfl, winTabs_vsExp hL, H.hbp⟩).mono le_rfl fun _ _ h ↦ h.2, fun h ↦ nomatch h⟩

/-- **8, `verify_bus_gkr`** from the bus challenges' state at `a.2.1`. -/
theorem vbg_kidE (hfit : Lift.RunsFit fs cert) (hinj : RunsInj cert) (hκ : 6 ≤ κ) (W : Tables.VbgWords fs) :
    KidOk fs cert κ ((S.kids bs sqE a Q).getD 8 noKid) (Tables.vbgMax fs W) ExE := by
  have hd := H.hd
  have hrun : RunsTo (Tables.gkrPhase S.d) ⟨S.s3.state, []⟩ S.xsG S.rG S.s4 := by
    have e : S.s3 = ⟨S.s3.state, []⟩ := by have := H.hs3; cases h : S.s3; simp_all
    rw [← e]; exact S.runG
  have h := Tables.verify_bus_gkr_completeAtP (fs := fs) (cert := cert) hfit hinj (by omega) (by omega) hκ hrun a.2.1
    (cG bs) (vb bs 5) (ptr sqE * gen ^ winTabAt) (ptr (vb bs 1)) W
  exact KidOk.exact (P := fun _ ↦ Tables.vbgHonest S.d)
    (fun _ ↦ ⟨fun _ ↦ h.toR, fun h ↦ nomatch h⟩) fun _ ↦ .free vbg_exactFree

/-- **13, `ring_switch_target`** on the slices and the ring map's challenges. -/
theorem rst_kidE {B14 : ℕ}
    (hl14 : TotalLeOn coreProgram fs fn_idx% «ring_switch_target_loop0» (fun a => a.getD 0 0 = 1) fun _ => B14) :
    KidOk fs cert κ ((S.kids bs sqE a Q).getD 13 noKid) (fs fn_idx% «ring_switch_target» + 72 + B14) ExE :=
  fun _ ↦ ⟨fun _ ↦ (((rst_completeAtB κ H.hsl H.hrchs hl14).monoOut fun r L h ↦ by
    show r = [S.rs.1]; rw [h.1, H.hring]).toDTB.toR.andEvery (everyOn_exactOk (.free rst_exactFree))).mono le_rfl
      fun _ _ h ↦ h.2, fun h ↦ nomatch h⟩

omit H in
/-- **5, 6, 10, 11**: `KidsA`'s callees by exact trees. -/
theorem spf_kidE (hfit : Lift.RunsFit fs cert) :
    KidOk fs cert κ ((S.kids bs sqE a Q).getD 5 noKid) (fs (spfName S.μs)) ExE :=
  (S.spf_kidOk hfit κ bs sqE a Q).exact fun _ ↦ .free (spf_exactFree S.hmu20 S.hmu30)

omit H in
theorem om_kidE (hfit : Lift.RunsFit fs cert) :
    KidOk fs cert κ ((S.kids bs sqE a Q).getD 6 noKid) (fs fn_idx% «opening_message__L1_L1») ExE :=
  (S.om_kidOk hfit κ bs sqE a Q).exact fun _ ↦ .free om_exactFree

omit H in
theorem rho_kidE {Krho : ℕ}
    (hT : TotalLeOn coreProgram fs fn_idx% «verify_sub_loop0» LoopPre
      fun a ↦ logG (a.getD 1 0) * Krho + fs fn_idx% «verify_sub_loop0»)
    (htk : fs (tailKey fn_idx% «verify_sub_loop0») ≤ fs fn_idx% «verify_sub_loop0»)
    (hτ : S.τ ≤ S.kPt.length) (hτ64 : S.τ < 2 ^ 64 - 1) :
    KidOk fs cert κ ((S.kids bs sqE a Q).getD 10 noKid) (S.τ * Krho + fs fn_idx% «verify_sub_loop0») ExE :=
  (S.rho_kidOk κ bs sqE a Q hT htk hτ hτ64).exact fun _ ↦ .free loop0_exactFree

omit H in
theorem kc_kidE (hfit : Lift.RunsFit fs cert) :
    KidOk fs cert κ ((S.kids bs sqE a Q).getD 11 noKid) (fs fn_idx% «keccak_claims» + 7) ExE :=
  (S.kc_kidOk hfit κ bs sqE a Q).exact fun _ ↦ .free kc_exactFree

end ChildSegs

/-- **The callees' bounds**: `b j` for the slots and `verify_keccak`, the others' own. -/
noncomputable def vsBsE (fs : FnId → ℕ) (μ d τ Krho Bg B14 : ℕ) (W : Tables.VbgWords fs) (b : ℕ → ℕ) : List ℕ :=
  [Bg, Bg, fs fn_idx% «log2_ceil_in_the_exponent__L0_L34» + 2 * fs fn_idx% «assert_small_g_power», b 3,
    fs fn_idx% «log2_ceil_in_the_exponent__L16_L34» + 2 * fs fn_idx% «assert_small_g_power», fs (spfName μ),
    fs fn_idx% «opening_message__L1_L1», fs (busGrindName (d - 20)), Tables.vbgMax fs W, b 9,
    τ * Krho + fs fn_idx% «verify_sub_loop0», fs fn_idx% «keccak_claims» + 7, b 12,
    fs fn_idx% «ring_switch_target» + 72 + B14, b 14, b 15]

/-- **The callees' predicates**: `P j` for the slots and `verify_keccak`, exactness for the others. -/
def vsPsE (P : ℕ → Reader → Tree → Prop) : List (Reader → Tree → Prop) :=
  [ExE, ExE, ExE, P 3, ExE, ExE, ExE, ExE, ExE, P 9, ExE, ExE, P 12, ExE, P 14, P 15]

/-- The callees `vs_kidsDepBPRE` assumes: the four slots and `verify_keccak`. -/
def vsSlotKids : List ℕ := [3, 9, 12, 14, 15]

/-- **`verify_sub`'s callees within their bounds by trees of their predicates** on an honest child, from
its facts `VsRunFacts`, the slots' and `verify_keccak`'s `KidOk`. -/
theorem vs_kidsDepBPRE {bytecode : List K} {iv : Digest256} {c : Child} {S : ChildSegs bytecode iv c}
    (H : VsRunFacts S) (hfit : Lift.RunsFit fs cert) (hinj : RunsInj cert) {κ : ℕ} (hκ : 11 ≤ κ) (bs : List ℕ)
    (sqE : ℕ) (a : ℕ × ℕ × ℕ) (Q : VsKidSlots) {Krho Bg B14 : ℕ} (W : Tables.VbgWords fs)
    (hg : TotalLe coreProgram fs fn_idx% «g_power_of_word» fun _ ↦ Bg)
    (hl14 : TotalLeOn coreProgram fs fn_idx% «ring_switch_target_loop0» (fun a => a.getD 0 0 = 1) fun _ => B14)
    (hT : TotalLeOn coreProgram fs fn_idx% «verify_sub_loop0» LoopPre
      fun a ↦ logG (a.getD 1 0) * Krho + fs fn_idx% «verify_sub_loop0»)
    (htk : fs (tailKey fn_idx% «verify_sub_loop0») ≤ fs fn_idx% «verify_sub_loop0»)
    (hτ : S.τ ≤ S.kPt.length) (hτ64 : S.τ < 2 ^ 64 - 1) (b : ℕ → ℕ) (P : ℕ → Reader → Tree → Prop)
    (hk : ∀ j ∈ vsSlotKids, KidOk fs cert κ ((S.kids bs sqE a Q).getD j noKid) (b j) (P j)) :
    KidsDepBPR fs cert κ (S.kids bs sqE a Q) (vsBsE fs S.μs S.d S.τ Krho Bg B14 W b) (vsPsE P) :=
  ⟨S.gpwRate_kidE κ bs sqE a Q hg, S.gpwMem_kidE κ bs sqE a Q hg, ChildSegs.lceL0_kidE κ bs sqE a Q H (by omega),
    hk 3 (by decide), ChildSegs.lceL16_kidE κ bs sqE a Q H (by omega), S.spf_kidE κ bs sqE a Q hfit,
    S.om_kidE κ bs sqE a Q hfit, ChildSegs.busGrind_kidE κ bs sqE a Q H hκ,
    ChildSegs.vbg_kidE κ bs sqE a Q H hfit hinj (by omega) W,
    hk 9 (by decide), S.rho_kidE κ bs sqE a Q hT htk hτ hτ64, S.kc_kidE κ bs sqE a Q hfit, hk 12 (by decide),
    ChildSegs.rst_kidE κ bs sqE a Q H hl14, hk 14 (by decide), hk 15 (by decide), trivial⟩

end
end LeanVM.Guest.Functions.VerifySub
