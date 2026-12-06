/-
  LeanVM.Guest.B1.KeccakGkr.VkCH

  `verify_keccak`'s honest data: where each part of the stream is, the openings' sponges, the
  claims' records.
-/

module

import LeanVM.ToMathlib.List
public import LeanVM.Guest.B1.KeccakGkr.LayerCLift
public import LeanVM.Guest.B1.KeccakGkr.VkCHon
import LeanVM.Guest.B1.KeccakGkr.VkCE
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.verify_keccak
public import LeanVM.Guest.B1.KeccakGkr.VkCSpec
public import LeanVM.Guest.B1.KeccakGkr.KFormMath
import LeanVM.Guest.B1.KeccakGkr.LayerCG
import LeanVM.Guest.B1.KeccakGkr.VkCA
import LeanVM.Guest.B1.KeccakGkr.VkChecks
import LeanVM.Guest.B1.KeccakGkr.LayerWeight0
import LeanVM.Guest.B1.KeccakGkr.VkIn
import LeanVM.Guest.B1.KeccakGkr.VkFirst
import LeanVM.Guest.B1.KeccakGkr.FormT
import LeanVM.Guest.B1.KeccakGkr.LayerW
import LeanVM.Guest.B1.KeccakGkr.PackChain
import LeanVM.Protocol.Verifier.EqKernel
import Mathlib.Data.List.GetD
import Mathlib.Logic.Equiv.PartialEquiv

/-!
# The inputs' check and the return, completely

`vkFin_complete`: on `verify_keccak`'s evaluated valuation, the last claim's point, local point
and lanes, the slot point at `1324` and the slices in memory, and the guest's check holding at
them, the section holds and returns its words.
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakGkr LeanVM.Guest.B1.Fwd Finset

@[expose] public section

variable {rd : Reader} {w : ℕ → E} {σ : Val}

/-- **The inputs' check and the return, completely.** -/
theorem vkFin_complete (hσ : ∀ v, σ v = σ (.n v.idx)) (hg : ∀ st ∈ vkFinT, GoodS rd vkSt w σ st)
    {τ : ℕ} (hτ : 4 ≤ τ) (h17 : σ (.n (val% «verify_keccak» "pack_g")) = gen ^ (τ - 4)) {pp lc lp : E}
    {point loc lanes slotI slices : List E}
    (hpp : LoadHolds rd (σ (.n (val% «verify_keccak» "claims"))) 266 pp) (hpt : ReadsAt rd pp point)
    (hptL : point.length = τ - 3)
    (hlc : LoadHolds rd (σ (.n (val% «verify_keccak» "claims"))) 268 lc) (hloc : ReadsAt rd lc loc) (hlocL : loc.length = 11)
    (hlp : LoadHolds rd (σ (.n (val% «verify_keccak» "claims"))) 267 lp) (hlanes : ReadsAt rd lp lanes)
    (hlen : lanes.length = 25) (hslot : ReadsAt rd (σ (.n (val% «verify_keccak» "in_slot"))) slotI) (hslotL : slotI.length = 6)
    (hsl : ReadsAt rd (σ (.n (val% «verify_keccak» "slices"))) slices) (hslL : slices.length = 64)
    (hchk : σ (.n (val% «verify_keccak» "mu_at_low@16")) * formVal (fun l ↦ ∑ m ∈ range 2,
        eqAt [point.getD (τ - 4) 0] m * eqAt slotI (25 * (0 + m) + l)) (kLane lanes)
        (fun r ↦ ∑ z ∈ range 64, slices.getD z 0 * eqAt (loc.take 6) ((z + r) % 64)) =
      σ (.n (val% «verify_keccak» "in_value"))) (h1251 : σ (.n (val% «verify_keccak» "fs0@15~11")) = σ (.n (val% «verify_keccak» "z_vals")) * gen ^ 39) :
    σ (.n (val% «verify_keccak» "last_point")) = pp ∧ σ (.n (val% «verify_keccak» "s81#1")) = 1 + σ (.n (val% «verify_keccak» "pack_g")) ∧ σ (.n (val% «verify_keccak» "s81#2")) = 1 ∧
      σ (.n (val% «verify_keccak» "s81#4")) = σ (.n (val% «verify_keccak» "z_vals")) * gen ^ 43 ∧
      ∀ {kret : List E → Prop}, kret [σ (.n (val% «verify_keccak» "nxt[8]@22")), σ (.n (val% «verify_keccak» "nxt[9]@22")), σ (.n (val% «verify_keccak» "nxt[10]@22")), σ (.n (val% «verify_keccak» "nxt[11]@22")),
        σ (.n (val% «verify_keccak» "nxt[12]@22")), σ (.n (val% «verify_keccak» "cursor@16")) * gen ^ 64, σ (.n (val% «verify_keccak» "x@2"))] →
        Stmt.HoldsList (fun _ _ _ ↦ True) rd σ vkFinT False kret := by
  obtain ⟨k1, k2, k4, k5, k6, k8, k9, k10, k12, k13, k14⟩ := vk_ker.2.2.2
  have mSL : ∀ st ∈ vkFinSL, st ∈ vkFinT := fun st h ↦ by
    rw [vkFinT]
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h))))))))
  have mLD : ∀ st ∈ (List.range 64).map (fun z ↦ Stmt.atom (.load (.n (1976 + z)) (.n (val% «verify_keccak» "slices")) z)),
      st ∈ vkFinT := fun st h ↦ by
    rw [vkFinT]
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ h))))))
  have mFT : ∀ st ∈ vkFinFT, st ∈ vkFinT := fun st h ↦ by
    rw [vkFinT]
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h)))))
  have mFA : ∀ st ∈ vkFinFA, st ∈ vkFinT := fun st h ↦ by
    rw [vkFinT]
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ h)))
  have mCP : ∀ st ∈ (List.range 5).map (fun j ↦ Stmt.atom (.copy (.n (3359 + j)) (.n (1735 + j)))),
      st ∈ vkFinT := fun st h ↦ by
    rw [vkFinT]; exact List.mem_append_left _ (List.mem_append_right _ h)
  have gA : ∀ a, Stmt.atom a ∈ vkFinT → Good rd vkSt w σ a := fun a h ↦ hg _ h
  -- the pointers
  have e4977 : σ (.n (val% «verify_keccak» "last_point")) = pp :=
    load_val (gA (.load (.n (val% «verify_keccak» "last_point")) (.n (val% «verify_keccak» "claims")) 266) (by simp [vkFinT])) (not_mem_of_noneIn k1 _ (by simp)) hpp
  have e5212 : σ (.n (val% «verify_keccak» "last_local")) = lc :=
    load_val (gA (.load (.n (val% «verify_keccak» "last_local")) (.n (val% «verify_keccak» "claims")) 268) (by simp [vkFinT])) (not_mem_of_noneIn k1 _ (by simp)) hlc
  have e6363 : σ (.n (val% «verify_keccak» "last_lanes")) = lp :=
    load_val (gA (.load (.n (val% «verify_keccak» "last_lanes")) (.n (val% «verify_keccak» "claims")) 267) (by simp [vkFinT])) (not_mem_of_noneIn k1 _ (by simp)) hlp
  have m4978 := mulG (by norm_num) (by norm_num)
    (gA (.mul (.n (val% «verify_keccak» "s72#0")) (.n (val% «verify_keccak» "last_point")) (.n (val% «verify_keccak» "pack_g"))) (by simp [vkFinT]))
  have hseg : LoadHolds rd (σ (.n (val% «verify_keccak» "s72#0"))) 0 (point.getD (τ - 4) 0) := by
    rw [m4978, e4977, h17, loadHolds_mul_gen_pow, List.getD_eq_getElem _ _ (by omega)]
    exact hpt _ (by omega)
  -- the slot's lane weights
  have SL : ∀ {next : Prop} {kret : List E → Prop}, next →
      Stmt.HoldsList (fun _ _ _ ↦ True) rd σ vkFinSL next kret :=
    fun hn ↦ loads_complete k2 hσ (fun st h ↦ hg st (mSL st h)) k4 k5 (fun q hq off h1 h2 ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · simp only at h2 ⊢; exact ⟨_, hslot off (by omega)⟩
      · simp only at h2 ⊢
        obtain rfl : off = 0 := by omega
        exact ⟨_, hseg⟩) hn
  obtain ⟨rs, hrsL, hrs, r, hr, hlw, -⟩ := slotLanesT_holds (Or.inr rfl) (by norm_num)
    (SL (next := True) (kret := fun _ ↦ True) trivial)
  have hrs' : rs = slotI := by
    apply List.ext_getElem (by rw [hrsL, hslotL])
    intro k h1 h2
    exact loadHolds_unique (hrs k h1) (hslot k h2)
  have hr' : r = point.getD (τ - 4) 0 := loadHolds_unique hr hseg
  -- the slices read
  have eLD : ∀ z < 64, σ (.n ((val% «verify_keccak» "level[0]") + z)) = slices.getD z 0 := fun z hz ↦
    load_val (gA _ (mLD _ (List.mem_map.mpr ⟨z, List.mem_range.mpr hz, rfl⟩)))
      (not_mem_of_noneIn k1 _ (List.mem_append_right _ (List.mem_map.mpr ⟨z, List.mem_range.mpr hz, rfl⟩)))
      (by rw [List.getD_eq_getElem _ _ (by omega)]; exact hsl z (by omega))
  -- the shifts
  have FT : ∀ {next : Prop} {kret : List E → Prop}, next →
      Stmt.HoldsList (fun _ _ _ ↦ True) rd σ vkFinFT next kret :=
    fun hn ↦ loads_complete k6 hσ (fun st h ↦ hg st (mFT st h)) k8 k9 (fun q hq off h1 h2 ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      subst hq
      simp only at h2 ⊢
      rw [e5212]; exact ⟨_, hloc off (by omega)⟩) hn
  obtain ⟨hsh, -⟩ := foldT_holds (A := loc.take 6) (S := fun z ↦ slices.getD z 0)
    (by simp [hlocL]) (fun t ht v hv ↦ by
      rw [e5212] at hv
      rw [List.getD_eq_getElem _ _ (by simp [hlocL]; omega), List.getElem_take]
      exact loadHolds_unique hv (hloc t (by omega)))
    eLD (FT (next := True) (kret := fun _ ↦ True) trivial)
  -- `keccak_form`
  have FA : ∀ {next : Prop} {kret : List E → Prop}, next →
      Stmt.HoldsList (fun _ _ _ ↦ True) rd σ vkFinFA next kret :=
    fun hn ↦ loads_complete k10 hσ (fun st h ↦ hg st (mFA st h)) k12 k13 (fun q hq off h1 h2 ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      subst hq
      simp only at h2 ⊢
      rw [e6363]; exact ⟨_, hlanes off (by omega)⟩) hn
  obtain ⟨hform, -⟩ := formAll_holds (by rw [e6363]; exact hlanes) hlen
    (FA (next := True) (kret := fun _ ↦ True) trivial)
  rw [k14] at hform
  have hform' : σ (.n (val% «verify_keccak» "total@30")) = formVal (fun l ↦ ∑ m ∈ range 2,
        eqAt [point.getD (τ - 4) 0] m * eqAt slotI (25 * (0 + m) + l)) (kLane lanes)
        (fun r ↦ ∑ z ∈ range 64, slices.getD z 0 * eqAt (loc.take 6) ((z + r) % 64)) := by
    rw [hform]
    refine formVal_congr (fun l hl ↦ ?_) (fun l hl ↦ ⟨hsh _ (rho_used l hl).1, hsh _ (rho_used l hl).2⟩)
    rw [hlw l hl, hrs', hr']
  -- the check, the copy loop, the return
  have m6578 := mulG (by norm_num) (by norm_num)
    (gA (.mul (.n (val% «verify_keccak» "s79#1")) (.n (val% «verify_keccak» "mu_at_low@16")) (.n (val% «verify_keccak» "total@30"))) (by rw [← k14]; simp [vkFinT]))
  have e6578 : σ (.n (val% «verify_keccak» "s79#1")) = σ (.n (val% «verify_keccak» "in_value")) := by rw [m6578, hform', hchk]
  have c6579 : σ (.n (val% «verify_keccak» "s81#0")) = word 1 0 := gA (.const (.n (val% «verify_keccak» "s81#0")) (word 1 0)) (by simp [vkFinT])
  have a6580 : σ (.n (val% «verify_keccak» "s81#1")) = σ (.n (val% «verify_keccak» "s81#0")) + σ (.n (val% «verify_keccak» "pack_g")) :=
    gA (.add (.n (val% «verify_keccak» "s81#1")) (.n (val% «verify_keccak» "s81#0")) (.n (val% «verify_keccak» "pack_g"))) (by simp [vkFinT])
  have c6581 : σ (.n (val% «verify_keccak» "s81#2")) = word 1 0 := gA (.const (.n (val% «verify_keccak» "s81#2")) (word 1 0)) (by simp [vkFinT])
  have c6582 : σ (.n (val% «verify_keccak» "s81#3")) = word 16 0 :=
    gA (.const (.n (val% «verify_keccak» "s81#3")) (word 16 0)) (by simp [vkFinT])
  have m6583 := mulG (by norm_num) (by norm_num)
    (gA (.mul (.n (val% «verify_keccak» "s81#4")) (.n (val% «verify_keccak» "fs0@15~11")) (.n (val% «verify_keccak» "s81#3"))) (by simp [vkFinT]))
  have ecp : ∀ j < 5, σ (.n ((val% «verify_keccak» "s82#0") + j)) = σ (.n ((val% «verify_keccak» "nxt[8]@22") + j)) := fun j hj ↦
    hg _ (mCP _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩))
  have c6589 : σ (.n (val% «verify_keccak» "s82#1")) = word 27 0 := gA (.const (.n (val% «verify_keccak» "s82#1")) (word 27 0)) (by simp [vkFinT])
  have m6590 := mulG (by norm_num) (by norm_num)
    (gA (.mul (.n (val% «verify_keccak» "s82#2")) (.n (val% «verify_keccak» "cursor@16")) (.n (val% «verify_keccak» "s82#1"))) (by simp [vkFinT]))
  have e6591 : σ (.n (val% «verify_keccak» "s82#0[5]")) = σ (.n (val% «verify_keccak» "s82#2")) := gA (.copy (.n (val% «verify_keccak» "s82#0[5]")) (.n (val% «verify_keccak» "s82#2"))) (by simp [vkFinT])
  have e6592 : σ (.n (val% «verify_keccak» "s82#0[6]")) = σ (.n (val% «verify_keccak» "x@2")) := gA (.copy (.n (val% «verify_keccak» "s82#0[6]")) (.n (val% «verify_keccak» "x@2"))) (by simp [vkFinT])
  have e6580 : σ (.n (val% «verify_keccak» "s81#1")) = 1 + σ (.n (val% «verify_keccak» "pack_g")) := by rw [a6580, c6579, word_one]
  refine ⟨e4977, e6580, by rw [c6581, word_one], by rw [m6583, c6582, word_16, h1251, mul_assoc, ← pow_add],
    fun {kret} hk ↦ ?_⟩
  rw [vkFinT]
  simp only [holdsList_append]
  simp only [Stmt.HoldsList, Stmt.Holds, Atom.Holds]
  refine ⟨by rw [e4977]; exact hpp, m4978, SL ⟨by rw [e5212]; exact hlc, ?_⟩⟩
  rw [holdsList_map_atoms]
  refine ⟨fun z hz ↦ ?_, FT ⟨by rw [e6363]; exact hlp, FA ?_⟩⟩
  · show LoadHolds rd (σ (.n (val% «verify_keccak» "slices"))) z (σ (.n (1976 + z)))
    rw [eLD z hz, List.getD_eq_getElem _ _ (by omega)]; exact hsl z (by omega)
  rw [k14]
  refine ⟨m6578, by rw [e6578]; exact e_add_self _, c6579, a6580, c6581, c6582, m6583,
    by rw [e6580, h17]; exact one_add_gen_pow_inK _, fun _ ↦ trivial, ?_⟩
  rw [holdsList_map_atoms]
  refine ⟨fun j hj ↦ ecp j hj, ?_⟩
  simp only [List.map_cons, List.map_nil]
  refine ⟨c6589, m6590, e6591, e6592, ?_⟩
  convert hk using 1
  rw [ecp 0 (by omega), ecp 1 (by omega), ecp 2 (by omega), ecp 3 (by omega), ecp 4 (by omega),
    e6591, m6590, c6589, word_g64, e6592]

end
end LeanVM.Guest.B1.VerifySub

/-!
# The layers' chain

From `ChainOk`, layer `k`'s words have their lengths and its two checks hold (`chainOk_at`), and
the claim and sponge after layer `k` are its `layerClaim` and `layerBeta` (`layer_succ`). For a
`VkData` with its run's facts: every claim's point has `τ - 3` coordinates (`chain_point`), the
sponge before layer `k` is `(layer k).s0` (`chain_s0`), and layer `k` has the facts
`layer_completeAtFBE` takes (`layer_facts`).
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakGkr

@[expose] public section

theorem chainOk_length {L : ℕ} : ∀ {steps : List ℕ} {c : KeccakClaim} {s : Fs} {Ts : List LT},
    ChainOk L steps c s Ts → Ts.length = steps.length
  | _ :: _, _, _, _ :: _, h => by simp [chainOk_length h.2.2.2.2.2.2]
  | [], _, _, [], _ => rfl
  | [], _, _, _ :: _, h => h.elim
  | _ :: _, _, _, [], h => h.elim

/-- **Layer `k` of a chain**: its lengths and its two checks, at the claim and the sponge before
it; and the claim and sponge after it. -/
theorem chainOk_at {L : ℕ} : ∀ {steps : List ℕ} {c : KeccakClaim} {s : Fs} {Ts : List LT},
    ChainOk L steps c s Ts → ∀ k < steps.length,
      let ck := (chainEnd (steps.take k) c s (Ts.take k)).1
      let sk := (chainEnd (steps.take k) c s (Ts.take k)).2
      let T := Ts.getD k default
      T.1.length = productBits ∧ (sk.absorbAll T.1 dsObserve).GrindOk sGrindBits T.2.1 ∧
        T.2.2.1.length = ck.point.length ∧ T.2.2.2.1.length = keccakLocalBits ∧
        projectedOf ck T.1 + keccakIota L (steps.getD k 0) ck * sumE ck.mu = ck.value ∧
        LayerFinal ck sk T.1 T.2.1 T.2.2.1 T.2.2.2.1 T.2.2.2.2 ∧
        chainEnd (steps.take (k + 1)) c s (Ts.take (k + 1)) =
          (layerClaim ck sk T.1 T.2.1 T.2.2.1 T.2.2.2.1 T.2.2.2.2,
            (layerBeta ck sk T.1 T.2.1 T.2.2.1 T.2.2.2.1 T.2.2.2.2).2)
  | a :: steps, c, s, T :: Ts, h, 0, _ => by
    obtain ⟨h1, hg, h2, h3, h4, h5, -⟩ := h
    exact ⟨h1, hg, h2, h3, h4, h5, rfl⟩
  | a :: steps, c, s, T :: Ts, h, k + 1, hk => by
    have := chainOk_at h.2.2.2.2.2.2 k (by simpa using hk)
    simpa [chainEnd] using this
  | [], _, _, _, _, _, hk => absurd hk (by simp)
  | _ :: _, _, _, [], h, _, _ => h.elim

theorem chainOk_point {L : ℕ} : ∀ {steps : List ℕ} {c : KeccakClaim} {s : Fs} {Ts : List LT},
    ChainOk L steps c s Ts → ∀ k ≤ steps.length,
      (chainEnd (steps.take k) c s (Ts.take k)).1.point.length = c.point.length
  | _, _, _, _, _, 0, _ => by simp [chainEnd]
  | a :: steps, c, s, T :: Ts, h, k + 1, hk => by
    have ih := chainOk_point h.2.2.2.2.2.2 k (by simpa using hk)
    simp only [List.take_succ_cons, chainEnd]
    rw [ih]
    exact packRunF_chs_length _ _ _ _ h.2.2.1
  | [], _, _, _, _, k + 1, hk => absurd hk (by simp)
  | _ :: _, _, _, [], h, _ + 1, _ => h.elim

theorem squeeze_snd_eq (s : Fs) : s.squeeze.2 = ⟨s.squeeze.2.cap, []⟩ := by
  have hp : s.squeeze.2.pend = [] := rfl
  generalize s.squeeze.2 = t at hp ⊢
  cases t; simp_all

theorem squeezeN_snd_succ (n : ℕ) (s : Fs) :
    (s.squeezeN (n + 1)).2 = (s.squeeze.2.squeezeN n).2 := by
  simp only [Fs.squeezeN]

theorem squeezeN_ok (n : ℕ) : ∀ (s : Fs),
    (s.squeezeN (n + 1)).2 = ⟨(s.squeezeN (n + 1)).2.cap, []⟩ ∧
      (s.squeezeN (n + 1)).2.cap.length = 5 := by
  induction n with
  | zero =>
    intro s
    rw [squeezeN_snd_succ]
    simp only [Fs.squeezeN]
    exact ⟨squeeze_snd_eq s, by simp [Fs.squeeze, capOf]⟩
  | succ n ih =>
    intro s
    rw [squeezeN_snd_succ]
    exact ih _

theorem squeezeN_fst_length : ∀ (n : ℕ) (s : Fs), (s.squeezeN n).1.length = n
  | 0, _ => rfl
  | n + 1, s => by
    show ((s.squeeze.1 :: (s.squeeze.2.squeezeN n).1)).length = n + 1
    rw [List.length_cons, squeezeN_fst_length n]

namespace VkData

variable {D : VkData}

theorem ok_Ts (h : D.Ok) : D.Ts.length = 12 := chainOk_length h.2.2.2.2.2.1

theorem chain_at (h : D.Ok) {k : ℕ} (hk : k < 12) :
    let T := D.T k
    T.1.length = productBits ∧ ((D.chain k).2.absorbAll T.1 dsObserve).GrindOk sGrindBits T.2.1 ∧
      T.2.2.1.length = (D.chain k).1.point.length ∧ T.2.2.2.1.length = keccakLocalBits ∧
      projectedOf (D.chain k).1 T.1 + keccakIota D.τ k (D.chain k).1 * sumE (D.chain k).1.mu =
        (D.chain k).1.value ∧
      LayerFinal (D.chain k).1 (D.chain k).2 T.1 T.2.1 T.2.2.1 T.2.2.2.1 T.2.2.2.2 ∧
      D.chain (k + 1) = (layerClaim (D.chain k).1 (D.chain k).2 T.1 T.2.1 T.2.2.1 T.2.2.2.1 T.2.2.2.2,
        (layerBeta (D.chain k).1 (D.chain k).2 T.1 T.2.1 T.2.2.1 T.2.2.2.1 T.2.2.2.2).2) := by
  have := chainOk_at h.2.2.2.2.2.1 k (by simpa [keccakDepth] using hk)
  have hg : (List.range keccakDepth).getD k 0 = k := by
    rw [List.getD_eq_getElem _ _ (by simpa [keccakDepth] using hk), List.getElem_range]
  rw [hg] at this
  exact this

theorem c0_point (h : D.Ok) : D.c0.point.length = D.τ - 3 := by
  simp only [c0, vkFirst, inst, seg, sq1, List.length_append, List.length_drop, List.length_take,
    squeezeN_fst_length]
  have h1 := h.1
  have h2 := h.2.2.1
  rw [keccakSegmentBits_eq]
  omega

/-- The specialization layer `k` runs: the first, or a later one. -/
def firstOf (k : ℕ) : ℕ := if k = 0 then 1 else 0

theorem chain_s0 (h : D.Ok) {k : ℕ} (hk : k < 12) :
    (D.chain k).2 = (D.layer k).s0 (firstOf k) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · have hs := (squeezeN_ok 4 D.sq1.2).1
    simp only [chain, List.take_zero, chainEnd, LayerData.s0, layer, firstOf, ↓reduceIte,
      plainStart, S0]
    rw [show D.sq2 = D.sq1.2.squeezeN 5 from rfl, hs]
    simp [Fs.absorb, rateScalars]
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    obtain ⟨-, -, -, -, -, -, he⟩ := D.chain_at h (k := j) (by omega)
    have hne : j + 1 ≠ 0 := by omega
    simp only [LayerData.s0, layer, firstOf, hne, ↓reduceIte, plainStart]
    rw [he]
    simp only [layerBeta]
    exact squeeze_snd_eq _

theorem chain_point (h : D.Ok) {k : ℕ} (hk : k ≤ 12) : (D.chain k).1.point.length = D.τ - 3 := by
  have := chainOk_point h.2.2.2.2.2.1 k (by simpa [keccakDepth] using hk)
  rw [chain, this, c0_point h]

theorem layer_y (h : D.Ok) {k : ℕ} (hk : k ≤ 12) : (D.layer k).y = D.τ - 3 :=
  D.chain_point h hk

theorem layer_cap (h : D.Ok) {k : ℕ} (hk : k < 12) : (D.layer k).cap.length = 5 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · have hs := squeezeN_ok 4 D.sq1.2
    simp only [layer, chain, List.take_zero, chainEnd, S0]
    rw [show D.sq2 = D.sq1.2.squeezeN 5 from rfl, hs.1]
    simp only [Fs.absorb, rateScalars, List.length_nil, OfNat.zero_ne_ofNat, ↓reduceIte]
    exact hs.2
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    obtain ⟨-, -, -, -, -, -, he⟩ := D.chain_at h (k := j) (by omega)
    simp only [layer, he, layerBeta]
    simp [Fs.squeeze, capOf]

/-- **Layer `k`'s facts**: what `layer_completeAtFBE` takes of its data. -/
theorem layer_facts (h : D.Ok) {k : ℕ} (hk : k < 12) :
    (D.layer k).product.length = 47 ∧
      (((D.layer k).s0 (firstOf k)).absorbAll (D.layer k).product dsObserve).GrindOk sGrindBits
        (D.layer k).nonce ∧
      (D.layer k).packMsgs.length = (D.layer k).y ∧ (D.layer k).localMsgs.length = 11 ∧
      projectedOf (D.layer k).c (D.layer k).product +
        keccakIota D.τ k (D.layer k).c * sumE (D.layer k).c.mu = (D.layer k).c.value ∧
      LayerFinal (D.layer k).c ((D.layer k).s0 (firstOf k)) (D.layer k).product (D.layer k).nonce
        (D.layer k).packMsgs (D.layer k).localMsgs (D.layer k).t := by
  obtain ⟨h1, hg, h2, h3, h4, h5, -⟩ := D.chain_at h hk
  rw [← D.chain_s0 h hk]
  exact ⟨h1, hg, h2, h3, h4, h5⟩

/-- **The next layer starts where layer `k` ends.** -/
theorem layer_succ (h : D.Ok) {k : ℕ} (hk : k < 12) :
    D.chain (k + 1) = ((D.layer k).next (firstOf k), ((D.layer k).beta (firstOf k)).2) := by
  obtain ⟨-, -, -, -, -, -, he⟩ := D.chain_at h hk
  rw [he, D.chain_s0 h hk]
  rfl

end VkData

end
end LeanVM.Guest.B1.VerifySub

/-!
# The honest layout

* `eqLevels rs n`: an equality tree's levels, `eqKernel` of the first `t` coordinates for
  `t = 1 … n`, as `eqtree` stores them (`eqLevels_getD`).
* For a `VkData` `D`, from the buffers' base `B` and the layers' buffers' bases `ls`: `D.sizes` and
  `D.own B ls`, the seven buffers' sizes and words (the first claim's point, the lane
  coordinates, the claim records, the instance, lane and segment trees, the low tree);
  `D.CL B ls s`, where claim `s`'s record and buffers are (`ClaimLay`); `D.lcur s`, where layer
  `s` reads past the cursor.
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Guest.Memory
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakGkr

@[expose] public noncomputable section

/-- An equality tree's levels: `eqKernel` of the first `t` coordinates, `t = 1 … n`. -/
def eqLevels (rs : List E) (n : ℕ) : List E :=
  ((List.range n).map fun t ↦ eqKernel (rs.take (t + 1))).flatten

theorem eqLevels_succ (rs : List E) (n : ℕ) :
    eqLevels rs (n + 1) = eqLevels rs n ++ eqKernel (rs.take (n + 1)) := by
  simp [eqLevels, List.range_succ]

theorem eqLevels_length {rs : List E} : ∀ {n : ℕ}, n ≤ rs.length →
    (eqLevels rs n).length = 2 ^ (n + 1) - 2
  | 0, _ => rfl
  | n + 1, h => by
    rw [eqLevels_succ, List.length_append, eqLevels_length (by omega), eqKernel_length,
      List.length_take, Nat.min_eq_left h, pow_succ 2 (n + 1)]
    have : 2 ≤ 2 ^ (n + 1) := by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega

/-- **An equality tree's levels**: level `t` from `2^t - 2`. -/
theorem eqLevels_getD {rs : List E} : ∀ {n : ℕ}, n ≤ rs.length → ∀ t, 1 ≤ t → t ≤ n →
    ∀ i < 2 ^ t, (eqLevels rs n).getD (2 ^ t - 2 + i) 0 = (eqKernel (rs.take t)).getD i 0
  | 0, _, t, h1, h2, _, _ => by omega
  | n + 1, h, t, h1, h2, i, hi => by
    rw [eqLevels_succ]
    have hl := eqLevels_length (rs := rs) (n := n) (by omega)
    rcases Nat.lt_or_ge t (n + 1) with ht | ht
    · have hlt : 2 ^ t - 2 + i < (eqLevels rs n).length := by
        have h2 : 2 ≤ 2 ^ t := by
          calc 2 = 2 ^ 1 := rfl
            _ ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) h1
        rw [hl]
        have : 2 ^ (t + 1) ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        rw [pow_succ] at this
        omega
      rw [List.getD_append _ _ _ _ hlt]
      exact eqLevels_getD (by omega) t h1 (by omega) i hi
    · obtain rfl : t = n + 1 := by omega
      have h2 : 2 ≤ 2 ^ (n + 1) := by
        calc 2 = 2 ^ 1 := rfl
          _ ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [List.getD_append_right _ _ _ _ (by omega), hl]
      congr 1
      omega

/-- `ptr b · g^j` is `ptr (b + j)`. -/
theorem ptr_mul_gen (b j : ℕ) : ptr b * gen ^ j = ptr (b + j) := by
  rw [gen_pow_eq_ofK, ← ofK_mul]
  unfold Parameters.addressOfIndex
  rw [← pow_add]

namespace VkData

variable (D : VkData)

/-- Layer `s`'s specialization. -/
def lname (_D : VkData) (s : ℕ) : FnId := layerName (firstOf s)

/-- Where layer `s` reads, past the cursor. -/
def lcur (s : ℕ) : ℕ := 1 + s * (48 + 2 * (D.τ - 3) + 36)

/-- The buffers' sizes. -/
def sizes : List ℕ := [D.τ - 3, 5, 286, 30, 62, 2, 30]

/-- The claim records' buffer, past the buffers' base. -/
def o201 : ℕ := D.τ + 2

/-- The lane coordinates' tree, past the buffers' base. -/
def o274 : ℕ := D.τ + 318

/-- Layer `s`'s next claim's record, pointing into its buffers at `ls s`. -/
def outWs (ls : ℕ → ℕ) (s : ℕ) : List E :=
  (D.layer s).outW (firstOf s) (ptr (ls s)) (ptr (ls s + (D.layer s).y + 88))
    (ptr (ls s + (D.layer s).y + 77)) (ptr (ls s + (D.layer s).y + 113))

/-- The first claim's record. -/
def cw0 (B : ℕ) : List E :=
  [D.c0.value, 1, ptr B, ptr (B + D.o274 + 30), 0, 0] ++ D.c0.mu

/-- The claim records. -/
def claims (B : ℕ) (ls : ℕ → ℕ) : List E := D.cw0 B ++ (List.range 12).flatMap (D.outWs ls)

/-- **Where claim `s`'s record and buffers are.** -/
def CL (B : ℕ) (ls : ℕ → ℕ) : ℕ → ClaimLay
  | 0 => ⟨B + D.o201 + 22 * 0, D.cw0 B, B, B + D.o274 + 30, (eqKernel D.rl).take 25, 0, [], 0⟩
  | k + 1 => ⟨B + D.o201 + 22 * (k + 1), D.outWs ls k, ls k, ls k + (D.layer k).y + 88,
      lanesOut ((D.layer k).locPt (firstOf k)) ((D.layer k).beta (firstOf k)).1,
      ls k + (D.layer k).y + 77, (D.layer k).locPt (firstOf k), ls k + (D.layer k).y + 113⟩

/-- **The buffers' words.** -/
def own (B : ℕ) (ls : ℕ → ℕ) : List (List E) :=
  [D.c0.point, D.rl, D.claims B ls, eqLevels (D.chis.take 4) 4, eqLevels D.rl 5, eqKernel D.seg,
    eqLevels D.I.1 4]

theorem bases_eq (B : ℕ) (h : 3 ≤ D.τ) :
    bases B D.sizes = [B, B + (D.τ - 3), B + D.o201, B + D.τ + 288, B + D.o274, B + D.τ + 380,
      B + D.τ + 382] := by
  simp only [sizes, o201, o274, bases]
  simp only [List.cons.injEq, and_true, true_and]
  repeat' apply And.intro
  all_goals omega

end VkData

end
end LeanVM.Guest.B1.VerifySub

/-!
# The honest data, read

For a `VkData` `D` with `D.Ok`:

* `D.xs` split (`xs_reads`): the committed word, layer `s`'s words at `lcur s`, the openings'
  rounds, the word and the slices after them.
* The sponges: after the layers, after each opening, empty (`L_ok`, `O_ok`, …).
* `CL_ok`: claim `s`'s record and buffers (`CL`) hold what `ClaimLay.Ok` asks, wherever the
  layers' buffers are.
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Guest.Memory
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakGkr

@[expose] public section

theorem readsAt_mid {rd : Reader} {p : E} {A B C : List E} (h : ReadsAt rd p (A ++ B ++ C)) :
    ReadsAt rd (p * gen ^ A.length) B :=
  (readsAt_append.1 (readsAt_append.1 h).1).2

theorem flatMap_range_split (f : ℕ → List E) {s n : ℕ} (hs : s < n) :
    (List.range n).flatMap f =
      (List.range s).flatMap f ++ f s ++ (List.range' (s + 1) (n - s - 1)).flatMap f := by
  rw [List.range_eq_range', List.range_eq_range',
    show n = s + (1 + (n - s - 1)) by omega, ← List.range'_append, ← List.range'_append]
  simp [List.flatMap_append]

theorem flatMap_range_length (f : ℕ → List E) {c : ℕ} : ∀ {s : ℕ}, (∀ k < s, (f k).length = c) →
    ((List.range s).flatMap f).length = s * c
  | 0, _ => by simp
  | s + 1, h => by
    rw [List.range_succ, List.flatMap_append, List.length_append, flatMap_range_length f
      (fun k hk ↦ h k (by omega))]
    simp [h s (by omega)]
    ring

namespace VkData

variable {D : VkData}

theorem layer_xs (s : ℕ) : (D.layer s).xs = ltXs (D.T s) := rfl

theorem ltXs_length (h : D.Ok) {s : ℕ} (hs : s < 12) :
    (ltXs (D.T s)).length = 48 + 2 * (D.τ - 3) + 36 := by
  rw [← layer_xs]
  obtain ⟨hpl, -, hpm, hlm, -, -⟩ := D.layer_facts h hs
  rw [LayerData.xs_length hpl hpm hlm, D.layer_y h (by omega)]

theorem xs_eq (h : D.Ok) : D.xs = [D.committed] ++ (List.range 12).flatMap (fun s ↦ ltXs (D.T s)) ++
    (D.mO.flatMap (fun m ↦ [m.1, m.2]) ++ [D.word] ++ D.mI.flatMap (fun m ↦ [m.1, m.2]) ++
      D.mS.flatMap (fun m ↦ [m.1, m.2]) ++ D.slices) := by
  rw [xs, ← List.flatMap_range_getD ltXs default D.Ts, ok_Ts h]
  simp only [List.append_assoc]
  rfl

/-- **The stream, split.** -/
theorem xs_reads (h : D.Ok) {rd : Reader} {curE : ℕ} (hr : ReadsAt rd (ptr curE) D.xs) :
    LoadHolds rd (ptr curE) 0 D.committed ∧
      (∀ s < 12, ReadsAt rd (ptr (curE + D.lcur s)) (ltXs (D.T s))) ∧
      ReadsAt rd (ptr (curE + D.lcur 12)) (D.mO.flatMap fun m ↦ [m.1, m.2]) ∧
      LoadHolds rd (ptr (curE + D.lcur 12 + 12)) 0 D.word ∧
      ReadsAt rd (ptr (curE + D.lcur 12 + 13)) (D.mI.flatMap fun m ↦ [m.1, m.2]) ∧
      ReadsAt rd (ptr (curE + D.lcur 12 + 21)) (D.mS.flatMap fun m ↦ [m.1, m.2]) ∧
      ReadsAt rd (ptr (curE + D.lcur 12 + 33)) D.slices := by
  obtain ⟨-, -, -, -, -, -, hmO, hmI, hmS, -, -, -⟩ := id h
  have hc : ∀ k < 12, (ltXs (D.T k)).length = 48 + 2 * (D.τ - 3) + 36 :=
    fun k hk ↦ ltXs_length h hk
  rw [xs_eq h] at hr
  refine ⟨?_, fun s hs ↦ ?_, ?_⟩
  · have := (readsAt_append.1 (readsAt_append.1 hr).1).1 0 (by simp)
    simpa using this
  · rw [flatMap_range_split _ hs] at hr
    have := readsAt_mid (A := [D.committed] ++ (List.range s).flatMap fun s ↦ ltXs (D.T s))
      (by simpa only [List.append_assoc] using hr)
    rw [ptr_mul_gen, List.length_append, flatMap_range_length _ (fun k hk ↦ hc k (by omega))] at this
    simpa [lcur, Nat.add_assoc, Nat.add_comm] using this
  · have h1 := (readsAt_append.1 hr).2
    rw [ptr_mul_gen, List.length_append, flatMap_range_length _ hc] at h1
    simp only [List.length_singleton] at h1
    rw [show curE + (1 + 12 * (48 + 2 * (D.τ - 3) + 36)) = curE + D.lcur 12 by simp [lcur]]
      at h1
    simp only [readsAt_append, flatMap_pairs_length, hmO, hmI, List.length_append,
      List.length_singleton, ptr_mul_gen] at h1
    obtain ⟨⟨⟨⟨r1, r2⟩, r3⟩, r4⟩, r5⟩ := h1
    refine ⟨r1, by simpa using r2 0 (by simp), by simpa using r3, ?_, ?_⟩
    · simpa [Nat.add_assoc] using r4
    · simpa [Nat.add_assoc, hmS] using r5

theorem chain_zero : D.chain 0 = (D.c0, D.S0) := rfl

theorem layer_zero_c : (D.layer 0).c = D.c0 := rfl

theorem rl_length : D.rl.length = 5 := squeezeN_fst_length _ _

theorem seg_length : D.seg.length = 1 := squeezeN_fst_length _ _

theorem inst4 (h : D.Ok) : (D.inst.take 4).length = 4 := by
  have := h.2.2.1; have := h.1
  simp [inst]; omega

theorem c0_mu (h : D.Ok) : D.c0.mu.length = 16 := by
  simp only [c0, vkFirst, eqKernel_length, inst4 h]; rfl

theorem locPt_length (h : D.Ok) {s : ℕ} (hs : s < 12) :
    ((D.layer s).locPt (firstOf s)).length = 11 := by
  obtain ⟨-, -, -, hlm, -, -⟩ := D.layer_facts h hs
  rw [LayerData.locPt, LayerData.loc, layerLocal, localRunF_length, hlm]

/-- **Claim `s`'s record and buffers hold what `ClaimLay.Ok` asks.** -/
theorem CL_ok (h : D.Ok) (B : ℕ) (ls : ℕ → ℕ) {s : ℕ} (hs : s ≤ 12) :
    (D.CL B ls s).Ok (firstOf s) (D.layer s).c (D.layer s).y := by
  rcases s with _ | k
  · have hmu := c0_mu h
    simp only [CL, ClaimLay.Ok, layer_zero_c, firstOf, ↓reduceIte, cw0]
    refine ⟨by simp [hmu], hmu, rfl, rfl, by simp [c0, vkFirst, sumE_eqKernel], rfl, rfl,
      fun i hi ↦ by simp [show 6 + i = i + 1 + 1 + 1 + 1 + 1 + 1 by omega], ?_, ?_⟩
    · simp [eqKernel_length, rl_length]
    · simp only [c0, vkFirst, firstWeights]
      refine List.map_congr_left fun j hj ↦ ?_
      have : j / 64 < 25 := by
        have := List.mem_range.1 hj; simp only [keccakBits] at this; omega
      simp [List.getD_eq_getElem?_getD, this]
  · have hk : k < 12 := by omega
    have hsucc := D.layer_succ h hk
    have hc : (D.layer (k + 1)).c = (D.layer k).next (firstOf k) := by
      show (D.chain (k + 1)).1 = _
      rw [hsucc]
    have hlocL := locPt_length h hk
    have hmu : ((D.layer k).next (firstOf k)).mu.length = 16 := keccakInstanceWeights_length _
    have hf : firstOf (k + 1) = 0 := rfl
    simp only [CL, ClaimLay.Ok, hf, hc, outWs, LayerData.outW]
    refine ⟨by simp [hmu], hmu, ?_, by simp, by simp, by simp, by simp,
      fun i hi ↦ by simp [show 6 + i = i + 1 + 1 + 1 + 1 + 1 + 1 by omega], lanesOut_length _ _, ?_⟩
    · simp only [LayerData.y, hc]
    · simp only [show (0 : ℕ) = 1 ↔ False by decide, ↓reduceIte]
      refine ⟨by simp, by simp, hlocL, ?_⟩
      simp only [LayerData.next, layerClaim]
      rw [laterWeights]
      exact congrArg keccakLinearTranspose (batch_factor _ hlocL _)

/-- A squeezed sponge: nothing waiting, five capacity cells. -/
theorem sq_ok (t : Fs) : t.squeeze.2 = ⟨t.squeeze.2.cap, []⟩ ∧ t.squeeze.2.cap.length = 5 :=
  ⟨squeeze_snd_eq t, by simp [Fs.squeeze, capOf]⟩

theorem plainRun_sq : ∀ (ms : List (E × E)) (v : E) (s : Fs), ms ≠ [] →
    ∃ t : Fs, (plainRun ms v s).2.2 = t.squeeze.2
  | [], _, _, h => absurd rfl h
  | [(c0, c2)], _, s, _ => ⟨(s.absorb c0 dsObserve).absorb c2 dsObserve, by simp only [plainRun]⟩
  | m :: m' :: ms, v, s, _ => by
    obtain ⟨c0, c2⟩ := m
    rw [plainRun_cons_snd]
    exact plainRun_sq (m' :: ms) _ _ (by simp)

theorem plainRun_ok (ms : List (E × E)) (v : E) (s : Fs) (h : ms ≠ []) :
    (plainRun ms v s).2.2 = ⟨(plainRun ms v s).2.2.cap, []⟩ ∧
      (plainRun ms v s).2.2.cap.length = 5 := by
  obtain ⟨t, ht⟩ := plainRun_sq ms v s h
  rw [ht]; exact sq_ok t

theorem L_eq (h : D.Ok) : D.L = D.chain 12 := by
  simp only [chain, L, keccakDepth]
  rw [List.take_of_length_le (by simp), List.take_of_length_le (by rw [ok_Ts h])]

theorem L_ok (h : D.Ok) : D.L.2 = ⟨D.L.2.cap, []⟩ ∧ D.L.2.cap.length = 5 := by
  rw [L_eq h, D.layer_succ h (by norm_num : 11 < 12)]
  exact sq_ok _

theorem O_ok (h : D.Ok) : D.O.2.2 = ⟨D.O.2.2.cap, []⟩ ∧ D.O.2.2.cap.length = 5 :=
  plainRun_ok _ _ _ (by rw [← List.length_pos_iff_ne_nil, h.2.2.2.2.2.2.1]; norm_num)

theorem I_ok (h : D.Ok) : D.I.2.2 = ⟨D.I.2.2.cap, []⟩ ∧ D.I.2.2.cap.length = 5 :=
  plainRun_ok _ _ _ (by rw [← List.length_pos_iff_ne_nil, h.2.2.2.2.2.2.2.1]; norm_num)

theorem S_ok (h : D.Ok) : D.S.2.2 = ⟨D.S.2.2.cap, []⟩ ∧ D.S.2.2.cap.length = 5 :=
  plainRun_ok _ _ _ (by rw [← List.length_pos_iff_ne_nil, h.2.2.2.2.2.2.2.2.1]; norm_num)

theorem O_run (h : D.Ok) (w : E) : plainRun D.mO D.committed (plainStart 0 D.L.2.cap w) = D.O := by
  simp only [plainStart, show ¬ ((0 : ℕ) = 1) by decide, ↓reduceIte, O]
  rw [← (L_ok h).1]

theorem I_run (h : D.Ok) : plainRun D.mI D.L.1.value (plainStart 1 D.O.2.2.cap D.word) = D.I := by
  simp only [plainStart, ↓reduceIte, I]
  congr 1
  conv_rhs => rw [(O_ok h).1]
  simp [Fs.absorb, rateScalars]

theorem S_run (h : D.Ok) (w : E) : plainRun D.mS D.I.2.1 (plainStart 0 D.I.2.2.cap w) = D.S := by
  simp only [plainStart, show ¬ ((0 : ℕ) = 1) by decide, ↓reduceIte, S]
  rw [← (I_ok h).1]

end VkData

end
end LeanVM.Guest.B1.VerifySub
