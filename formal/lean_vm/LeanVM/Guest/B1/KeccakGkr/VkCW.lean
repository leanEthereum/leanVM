/-
  LeanVM.Guest.B1.KeccakGkr.VkCW

  `verify_keccak` complete, placed, within a bound.
-/

module

public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.B1.KeccakGkr.VkKidsB
public import LeanVM.Guest.B1.KeccakGkr.VkCLoop
public import LeanVM.Guest.B1.KeccakGkr.VkCI
import LeanVM.Guest.B1.KeccakGkr.PackComplete
import Mathlib.Data.List.GetD
public import LeanVM.Guest.Count.Words
import Mathlib.Tactic.IntervalCases
import Mathlib.Algebra.Order.BigOperators.Group.List

/-!
# `verify_keccak` within its words

`VkCompleteAtBK fs cert κ Bvk`: `verify_keccak`'s completeness by trees of at most `Bvk` words: for
every accepting run of `verifyKeccak` from a carried capacity `f` (the instance coordinates `chis`,
the output words `outs`, the words read `xs`, the inputs' point and the slices, the sponge `s'` after
them), `verify_keccak` is complete at every frame pointer, the caller's words the stream, the
coordinates, the output words, the point's buffer, the slices' buffer and the window table at `tbE`,
and returns the capacity after the slices' full queue is permuted and the cursor past `xs`.

At the deployed frame sizes `B2C.fs` the bound is `vkBound = B2C.fs fn_idx% «verify_keccak» + 742 +
77582`: the frame, the five buffers (`742` words) and the callees.
-/

/-!
# The callees within their words at `B2C.fs`

The words certificates (`Count.Words`) give, at the deployed frame sizes: the copy loop
`verify_keccak_loop0` at most `15` words per iteration and its run's one phantom frame (`15`);
`keccak_plain_rounds__L4` at most `116`, `keccak_plain_rounds__L5` at most `138`; the layers'
eight-round pack loops `234` per iteration and their frames as many, the remainder loops `56` and
their frames as many, the layers' frames at most `1914`. Thus `layerWords B2C.fs first y 234 56` is at
most `1914 + (y + 120) + (234 + ⌊y/8⌋ * 234) + (56 + (y % 8) * 56)` (`layerWords_fs_le_y`).
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Guest.Memory LeanVM.Guest.Count
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakGkr

@[expose] public section

/-- A loop's run's words at `B2C.fs`, from its certificate: `K` per iteration and its one phantom
frame. -/
theorem loop_totalLeOn_at {j K : ℕ} {f : FnId} (h : wOkK j f = true) (he : wSKtJ j ≤ K)
    (hj : (coreProgram[j]?).map Fn.id = some f) :
    TotalLeOn coreProgram LeanVM.Guest.B2C.fs f LoopPre fun a ↦
      logG (a.getD 1 0) * K + LeanVM.Guest.B2C.fs f := by
  have h1 := wSKt_totalLeOn h
  rw [wSKt_idx hj] at h1
  intro rd t args rets hn hp hv hb
  exact (h1 rd t args rets hn hp hv hb).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ he) _)

/-- **The eight-round pack loops' runs' words at `B2C.fs`**: at most `234` per iteration and
their frame. -/
theorem packLoop_totalLeOn_fs {first : ℕ} (hf : first < 2) :
    TotalLeOn coreProgram LeanVM.Guest.B2C.fs (packLoopName first) LoopPre
      fun a ↦ logG (a.getD 1 0) * 234 + LeanVM.Guest.B2C.fs (packLoopName first) := by
  interval_cases first
  · exact loop_totalLeOn_at (j := idx% «keccak_layer__L0_loop0») (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  · exact loop_totalLeOn_at (j := idx% «keccak_layer__L1_loop0») (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

/-- **The remainder loops' runs' words at `B2C.fs`**: at most `56` per iteration and their
frame. -/
theorem remLoop_totalLeOn_fs {first : ℕ} (hf : first < 2) :
    TotalLeOn coreProgram LeanVM.Guest.B2C.fs (remLoopName first) LoopPre
      fun a ↦ logG (a.getD 1 0) * 56 + LeanVM.Guest.B2C.fs (remLoopName first) := by
  interval_cases first
  · exact loop_totalLeOn_at (j := idx% «keccak_layer__L0_loop1») (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  · exact loop_totalLeOn_at (j := idx% «keccak_layer__L1_loop1») (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

/-- The pack loops' frame at `B2C.fs`: at most their words per iteration. -/
theorem packLoopName_fs {first : ℕ} (hf : first < 2) :
    LeanVM.Guest.B2C.fs (packLoopName first) ≤ 234 := by
  interval_cases first
  · rw [show packLoopName 0 = fn_idx% «keccak_layer__L0_loop0» from rfl,
      fs_idx (j := idx% «keccak_layer__L0_loop0») (f := fn_idx% «keccak_layer__L0_loop0»)
          (by decide +kernel)]
    decide +kernel
  · rw [show packLoopName 1 = fn_idx% «keccak_layer__L1_loop0» from rfl,
      fs_idx (j := idx% «keccak_layer__L1_loop0») (f := fn_idx% «keccak_layer__L1_loop0»)
          (by decide +kernel)]
    decide +kernel

/-- The remainder loops' frame at `B2C.fs`: at most their words per iteration. -/
theorem remLoopName_fs {first : ℕ} (hf : first < 2) :
    LeanVM.Guest.B2C.fs (remLoopName first) ≤ 56 := by
  interval_cases first
  · rw [show remLoopName 0 = fn_idx% «keccak_layer__L0_loop1» from rfl,
      fs_idx (j := idx% «keccak_layer__L0_loop1») (f := fn_idx% «keccak_layer__L0_loop1»)
          (by decide +kernel)]
    decide +kernel
  · rw [show remLoopName 1 = fn_idx% «keccak_layer__L1_loop1» from rfl,
      fs_idx (j := idx% «keccak_layer__L1_loop1») (f := fn_idx% «keccak_layer__L1_loop1»)
          (by decide +kernel)]
    decide +kernel

/-- The layers' frames at `B2C.fs`: at most `1914`. -/
theorem layerName_fs {first : ℕ} (hf : first < 2) :
    LeanVM.Guest.B2C.fs (layerName first) ≤ 1914 := by
  interval_cases first
  · rw [show layerName 0 = fn_idx% «keccak_layer__L0» from rfl,
      fs_idx (j := idx% «keccak_layer__L0») (f := fn_idx% «keccak_layer__L0») (by decide +kernel)]
    decide +kernel
  · rw [show layerName 1 = fn_idx% «keccak_layer__L1» from rfl,
      fs_idx (j := idx% «keccak_layer__L1») (f := fn_idx% «keccak_layer__L1») (by decide +kernel)]
    decide +kernel

/-- **A layer's words at `B2C.fs`**, its frame at most `1914`. -/
theorem layerWords_fs_le_y {first : ℕ} (hf : first < 2) (y : ℕ) :
    layerWords LeanVM.Guest.B2C.fs first y 234 56 ≤
      1914 + (y + 120) + (234 + y / 8 * 234) + (56 + y % 8 * 56) := by
  have := layerName_fs hf
  have := packLoopName_fs hf
  have := remLoopName_fs hf
  simp only [layerWords]
  omega

/-- **The copy loop's run's words at `B2C.fs`**: at most `15` per iteration and its frame. -/
theorem copyLoop_totalLeOn_fs :
    TotalLeOn coreProgram LeanVM.Guest.B2C.fs fn_idx% «verify_keccak_loop0» LoopPre
      fun a ↦ logG (a.getD 1 0) * 15 + LeanVM.Guest.B2C.fs fn_idx% «verify_keccak_loop0» :=
  loop_totalLeOn_at (j := idx% «verify_keccak_loop0») (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

/-- The copy loop's frame at `B2C.fs`: `15`. -/
theorem copyLoop_fs : LeanVM.Guest.B2C.fs fn_idx% «verify_keccak_loop0» ≤ 15 := by
  rw [fs_idx (j := idx% «verify_keccak_loop0») (f := fn_idx% «verify_keccak_loop0») (by decide +kernel)]
  decide +kernel

/-- **`keccak_plain_rounds__L4`'s words at `B2C.fs`**: at most `116`. -/
theorem plain4_totalLe_fs :
    TotalLe coreProgram LeanVM.Guest.B2C.fs (plainName 4) fun _ ↦ 116 := by
  have h1 := wSB_totalLe (j := idx% «keccak_plain_rounds__L4») (f :=
      fn_idx% «keccak_plain_rounds__L4») (by decide +kernel)
  rw [wSB_idx (j := idx% «keccak_plain_rounds__L4») (f := fn_idx% «keccak_plain_rounds__L4»)
      (by decide +kernel)] at h1
  exact fun rd t args rets hn hv hb ↦ (h1 rd t args rets hn hv hb).trans
    (show wSBJ (idx% «keccak_plain_rounds__L4») ≤ 116 by decide +kernel)

/-- **`keccak_plain_rounds__L5`'s words at `B2C.fs`**: at most `138`. -/
theorem plain5_totalLe_fs :
    TotalLe coreProgram LeanVM.Guest.B2C.fs (plainName 5) fun _ ↦ 138 := by
  have h1 := wSB_totalLe (j := idx% «keccak_plain_rounds__L5») (f :=
      fn_idx% «keccak_plain_rounds__L5») (by decide +kernel)
  rw [wSB_idx (j := idx% «keccak_plain_rounds__L5») (f := fn_idx% «keccak_plain_rounds__L5»)
      (by decide +kernel)] at h1
  exact fun rd t args rets hn hv hb ↦ (h1 rd t args rets hn hv hb).trans
    (show wSBJ (idx% «keccak_plain_rounds__L5») ≤ 138 by decide +kernel)

/-- **`verify_keccak`, placed, within `Bvk` words.** -/
def VkCompleteAtBK (fs : FnId → ℕ) (cert : FnId → V → ℕ) (κ Bvk : ℕ) : Prop :=
  ∀ (τ : ℕ) (f chis outs xs point slices : List E) (s' : Fs)
    (curE chiE owE ipE slE tbE stE : ℕ), 9 ≤ τ → τ ≤ 28 → τ ≤ chis.length →
    outs.length = keccakOutputWords → f.length = 5 → (∃ sp, (⟨f, []⟩ : Fs).Carries sp) →
    RunsTo (verifyKeccak (chis.take τ) outs) ⟨f, []⟩ xs (point, slices) s' →
    CompleteAtB fs cert κ fn_idx% «verify_keccak»
      [(curE, xs), (chiE, chis), (owE, outs), (ipE, point), (slE, slices), (tbE, winTabWords)]
      (f ++ [ofK (Parameters.addressOfIndex curE), gen ^ τ, ofK (Parameters.addressOfIndex chiE),
        ofK (Parameters.addressOfIndex owE), ofK (Parameters.addressOfIndex ipE),
        ofK (Parameters.addressOfIndex slE), ofK (Parameters.addressOfIndex tbE),
        ofK (Parameters.addressOfIndex stE)])
      (Returns (capOf s'.perm ++ [ofK (Parameters.addressOfIndex curE) * gen ^ xs.length]))
      Bvk

/-- `verify_keccak`'s words at `B2C.fs`. -/
noncomputable def vkBound : ℕ := LeanVM.Guest.B2C.fs fn_idx% «verify_keccak» + 742 + 77582

end
end LeanVM.Guest.B1.VerifySub

/-!
# `verify_keccak`'s callees within their bounds

`kids_completeB`: each call of `D.kids` is complete within its bound in `D.kidsB` (in order): the
twenty-four layers `layerWords fs (firstOf s) (D.layer s).y KP KR` (`layer_completeAtFB`), the plain
rounds over the pack `K4` and over the slot `K5` (`TotalLe`), the copy loop `(τ - 4) * KC` and its
frame (its run's words, `TotalLeOn … LoopPre`). Every call is entered, so the callees' words
(`kidsGBound`) are at most `(D.kidsB …).sum` (`kids_boundB`).
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Guest.Memory LeanVM.Guest.Count
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakGkr
open LeanVM.Guest.B1.Main (MemL RegionL)

@[expose] public noncomputable section

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ}

namespace VkData

/-- **The calls' bounds**, in order: the twenty-four layers, the two plain rounds, the copy loop. -/
def kidsB (D : VkData) (fs : FnId → ℕ) (KP KR K4 K5 KC : ℕ) : List ℕ :=
  (List.range 24).map (fun s ↦ layerWords fs (firstOf s) (D.layer s).y KP KR) ++
    [K4, K5, (D.τ - 4) * KC + fs fn_idx% «verify_keccak_loop0»]

variable {D : VkData}

/-- The bounds' sum. -/
theorem kidsB_sum (D : VkData) (fs : FnId → ℕ) (KP KR K4 K5 KC : ℕ) :
    (D.kidsB fs KP KR K4 K5 KC).sum =
      ((List.range 24).map (fun s ↦ layerWords fs (firstOf s) (D.layer s).y KP KR)).sum + K4 + K5 +
        ((D.τ - 4) * KC + fs fn_idx% «verify_keccak_loop0») := by
  simp only [kidsB, List.sum_append, List.sum_cons, List.sum_nil]
  omega

/-- **Every call is entered: the callees' words are at most the bounds' sum.** -/
theorem kids_boundB (B curE chiE owE ipE slE tbE stE KP KR K4 K5 KC : ℕ) :
    kidsGBound fs (D.kids fs B curE chiE owE ipE slE tbE stE) (D.kidsB fs KP KR K4 K5 KC) ≤
      (D.kidsB fs KP KR K4 K5 KC).sum := by
  refine kidsGBound_le_sum _ _ fun k hk ↦ ?_
  simp only [kids, List.mem_append, List.mem_cons, List.mem_map, List.mem_range,
    List.not_mem_nil, or_false] at hk
  rcases hk with ⟨s, -, rfl⟩ | rfl | rfl | rfl <;> rfl

theorem CL_bclaim (B chiE : ℕ) (ls : ℕ → ℕ) (s : ℕ) : (D.CL B chiE ls s).bclaim = B + 6 + 22 * s := by
  cases s <;> rfl

/-- **The calls, complete where `verify_keccak` places them, within `D.kidsB`**: the layers'
eight-round loops at most `KP` words per iteration and remainder loops `KR` (each loop's run and its
one phantom frame), the plain rounds `K4` and `K5`, the copy loop `KC` per iteration. -/
theorem kids_completeB (h : D.Ok) {κ : ℕ} (hκ : 11 ≤ κ) (B curE chiE owE ipE slE tbE stE : ℕ)
    {KP KR K4 K5 KC : ℕ}
    (hP : ∀ first < 2, TotalLeOn coreProgram fs (packLoopName first) LoopPre
      fun a ↦ logG (a.getD 1 0) * KP + fs (packLoopName first))
    (hR : ∀ first < 2, TotalLeOn coreProgram fs (remLoopName first) LoopPre
      fun a ↦ logG (a.getD 1 0) * KR + fs (remLoopName first))
    (h4 : TotalLe coreProgram fs (plainName 4) fun _ ↦ K4)
    (h5 : TotalLe coreProgram fs (plainName 5) fun _ ↦ K5)
    (hC : TotalLeOn coreProgram fs fn_idx% «verify_keccak_loop0» LoopPre
      fun a ↦ logG (a.getD 1 0) * KC + fs fn_idx% «verify_keccak_loop0»)
    (htk : ∀ f, fs (tailKey f) ≤ fs f) :
    KidsGB fs cert κ (D.kids fs B curE chiE owE ipE slE tbE stE) (D.kidsB fs KP KR K4 K5 KC) := by
  have hτ1 := h.τ_ge
  have hτ2 := h.τ_le
  have hord : D.τ - 4 < ordG := by unfold ordG; omega
  have hxl := xs_length h
  have hpl := point_length h
  refine kidsGB_of_zip (by simp [kids, kidsB]) fun kb hkb _ ps ↦ ?_
  rw [kids, kidsB, List.zip_append (by simp), List.zip_map'] at hkb
  simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_append, List.mem_cons,
    List.mem_map, List.mem_range, List.not_mem_nil, or_false] at hkb
  rcases hkb with ⟨s, hs, rfl⟩ | rfl | rfl | rfl
  · -- the layers
    have H := layer_completeAtFB (fs := fs) (cert := cert) (first := firstOf s) (firstOf_lt s) hκ
      (D.layer s) (D.CL B chiE (D.lsOf fs ps) s) (curE + D.lcur s) (B + 6 + 22 * (s + 1)) tbE
      (st := ptr stE) (hP _ (firstOf_lt s)) (hR _ (firstOf_lt s)) (D.layer_ok h hs)
      (D.CL_ok h B chiE _ (by omega)) htk
    rw [CL_bclaim] at H
    simp only [layKid, List.dropLast_concat, List.getLast?_concat, Option.getD_some]
    exact H
  · -- the pack's plain rounds
    obtain ⟨a, b, c, d, e, hc⟩ := five_of_length (L_ok h).2
    refine (plain_completeB (n := 4) (by simp) h4 κ (L := D.lin curE chiE owE ipE slE tbE)
      (fun rd hm ↦ iMeaning h hm) (fun j hj ↦ ?_) (fun j hj ↦ ?_)).toFB
    · have e : (D.iArgs curE ipE tbE).getD 5 0 = ptr curE * gen ^ D.lcur 24 := by
        rw [iArgs, hc, ← cL_eq]; rfl
      rw [e]
      exact inR_entry (ws := D.xs) (by simp [lin]) (by omega)
    · have e : (D.iArgs curE ipE tbE).getD 7 0 = ptr ipE * gen ^ 0 := by
        rw [iArgs, hc, pow_zero, mul_one]; rfl
      rw [e]
      exact inR_entry (ws := D.point) (by simp [lin]) (by omega)
  · -- the slot's plain rounds
    obtain ⟨a, b, c, d, e, hc⟩ := five_of_length (I_ok h).2
    refine (plain_completeB (n := 5) (by simp) h5 κ (L := D.lin curE chiE owE ipE slE tbE)
      (fun rd hm ↦ sMeaning h hm) (fun j hj ↦ ?_) (fun j hj ↦ ?_)).toFB
    · have e : (D.sArgs curE ipE tbE).getD 5 0 = ptr curE * gen ^ (D.lcur 24 + 8) := by
        rw [sArgs, hc]
        show D.cL curE * gen ^ (2 * 4) = _
        rw [cL, ptr_mul_gen, ptr_mul_gen, Nat.add_assoc]
      rw [e]
      exact inR_entry (ws := D.xs) (by simp [lin]) (by omega)
    · have e : (D.sArgs curE ipE tbE).getD 7 0 = ptr ipE * gen ^ D.τ := by rw [sArgs, hc]; rfl
      rw [e]
      exact inR_entry (ws := D.point) (by simp [lin]) (by omega)
  · -- the copy loop
    have hL : (fun p ↦ [(ipE, D.point), (D.lsOf fs (ps ++ [p]).dropLast 23, (D.layer 23).chs)]) =
        fun _ ↦ [(ipE, D.point), (D.lsOf fs ps 23, (D.layer 23).chs)] :=
      funext fun p ↦ by rw [List.dropLast_concat]
    simp only
    rw [hL]
    have hc23 : (D.layer 23).chs.length = D.τ - 4 := by rw [← L1_point h, L_point h]
    refine (loop_completeB hC κ (L := [(ipE, D.point), (D.lsOf fs ps 23, (D.layer 23).chs)])
      (dw := D.point) (sw := (D.layer 23).chs) (m := D.τ - 4) (by omega) hord
      (db := ipE) (dj := 4) (sb := D.lsOf fs ps 23) (sj := 0) (by simp) (by simp)
      (by omega) (by omega) (fun j hj ↦ ?_) rfl (by simp)).toFB
    rw [zero_add, ← L1_point h, point_eq,
      List.getD_append _ _ _ _ (by simp [I1_length h, L_point h]; omega),
      List.getD_append_right _ _ _ _ (by rw [I1_length h]; omega), I1_length h,
      show 4 + j - 4 = j by omega]

/-- **`verify_keccak`'s calls, complete where it places them, within their words at `B2C.fs`.** -/
theorem kids_completeB_fs (h : D.Ok) {κ : ℕ} (hκ : 11 ≤ κ) (B curE chiE owE ipE slE tbE stE : ℕ) :
    KidsGB LeanVM.Guest.B2C.fs cert κ (D.kids LeanVM.Guest.B2C.fs B curE chiE owE ipE slE tbE stE)
      (D.kidsB LeanVM.Guest.B2C.fs 234 56 116 138 15) :=
  kids_completeB h hκ B curE chiE owE ipE slE tbE stE (fun _ hf ↦ packLoop_totalLeOn_fs hf)
    (fun _ hf ↦ remLoop_totalLeOn_fs hf) plain4_totalLe_fs plain5_totalLe_fs copyLoop_totalLeOn_fs
    B2C.fs_tailKey_le

/-- **The callees' words at `B2C.fs`, in numbers**: each layer (`y = τ - 4`) at most
`1914 + (y + 120) + (234 + y / 8 * 234) + (56 + y % 8 * 56)`, the plain rounds `116 + 138`, the copy loop
`(τ - 4) * 15 + 15`; at most `77582` for `τ ≤ 28`. -/
theorem kidsB_fs_le (h : D.Ok) :
    (D.kidsB LeanVM.Guest.B2C.fs 234 56 116 138 15).sum ≤ 77582 := by
  have hτ := h.τ_le
  have hτ1 := h.τ_ge
  have hL : ((List.range 24).map (fun s ↦ layerWords LeanVM.Guest.B2C.fs (firstOf s)
      (D.layer s).y 234 56)).sum ≤
      24 * (1914 + (D.τ - 4 + 120) + (234 + (D.τ - 4) / 8 * 234) + (56 + (D.τ - 4) % 8 * 56)) := by
    have := List.sum_le_length_nsmul ((List.range 24).map (fun s ↦ layerWords
      LeanVM.Guest.B2C.fs (firstOf s) (D.layer s).y 234 56))
      (1914 + (D.τ - 4 + 120) + (234 + (D.τ - 4) / 8 * 234) + (56 + (D.τ - 4) % 8 * 56))
      (fun x hx ↦ ?_)
    · simpa using this
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hx
    rw [D.layer_y h (by have := List.mem_range.mp hs; omega)]
    exact layerWords_fs_le_y (firstOf_lt s) _
  have hF := copyLoop_fs
  rw [kidsB_sum]
  refine le_trans (by omega : _ ≤ 24 * (1914 + (D.τ - 4 + 120) + (234 + (D.τ - 4) / 8 * 234) +
    (56 + (D.τ - 4) % 8 * 56)) + 116 + 138 + ((D.τ - 4) * 15 + 15)) ?_
  generalize D.τ = t at hτ hτ1
  interval_cases t <;> norm_num

end VkData

end
end LeanVM.Guest.B1.VerifySub
