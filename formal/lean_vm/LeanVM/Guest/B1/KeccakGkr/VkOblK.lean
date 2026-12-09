/-
  LeanVM.Guest.B1.KeccakGkr.VkOblK

  `verify_keccak`'s node writes its permutations' Spec words, and its completeness by trees whose nodes do.
-/

module

public import LeanVM.Guest.B1.KeccakGkr.VkObl
public import LeanVM.Guest.B1.KeccakGkr.VkCWK
public import LeanVM.Guest.B1.KeccakGkr.FlatGBEK
import LeanVM.Guest.B1.KeccakGkr.VkPSlices
import LeanVM.Guest.B1.KeccakGkr.VkBody
import LeanVM.Guest.B1.KeccakGkr.VkIn
import Mathlib.Tactic.Ring
import LeanVM.Guest.B1.Common.Find
import LeanVM.Guest.StmtsAppend
import Mathlib.Data.List.GetD
import Mathlib.Tactic.IntervalCases

/-!
# `verify_keccak`'s permutations' words

`verify_keccak` permutes in three chains (`vkChains`): the input value waiting, from the Spec's state before the run
(`D.S`); a squeeze, from the state after the layers (`D.L.2`, nothing waiting); the slices, four a permutation,
from the state after the opening's rounds (`D.P.2.2`). `vkStart D` names these states.

* `chainData_of_keys`: a chain writes its sponges' words from states `st`, each the permutation of the one before
  with the chain's scalars waiting, when its challenge and second cells hold their outputs' cells; a chain is read
  through its permutations' keys (`pkey`: scalars, tags, challenge cell, second cell), which `vkChains_keys`
  checks against the template's values.
* `slSt_sF`: the slices' chain ends at `D.sF.perm`, the permutation of the Spec's sponge after the slices.
* `vk_kd`: on an honest run, a memory holding the placed words and the head's and the opening's facts, the honest
  valuation is `KD` (the oracle writes the Spec's words).
* `verify_keccak_completeAtBKD_of`: `VkCompleteAtBKD` at `B2C.fs` and `vkBound`, given the sections' facts on every
  honest run and the callees complete by trees of `exKT` (`completeAt_flatGBEQ`).
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Guest.Memory LeanVM.Guest.B1.Fwd LeanVM.Protocol.KeccakGkr
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Main (MemL RegionL)

@[expose] public section

/-! ## Chains by their keys -/

/-- A permutation's key: its scalars with their tags, its challenge cell, its second cell. -/
def pkey (p : PermSpec) : List (V × ℕ) × V × V := (p.cells.map fun q ↦ (q.1, q.2.2), p.c, p.d)

theorem pend_key (σ : Val) (p : PermSpec) : p.pend σ = (pkey p).1.map fun q ↦ (σ q.1, q.2) := by
  simp only [PermSpec.pend, pkey, List.map_map]
  rfl

/-- **A chain writes its sponges' words from `st 0`**: each state the permutation of the one before with the
key's scalars waiting, the key's challenge and second cells holding its cells. -/
theorem chainData_of_keys {σ : Val} : ∀ {ps : List PermSpec} {ks : List (List (V × ℕ) × V × V)}
    {st : ℕ → KeccakState}, ps.map pkey = ks →
    (∀ j (hj : j < ks.length), st (j + 1) = (⟨st j, ks[j].1.map fun q ↦ (σ q.1, q.2)⟩ : Fs).perm ∧
      σ ks[j].2.1 = challengeOf (st (j + 1)) ∧ σ ks[j].2.2 = powCell (st (j + 1))) →
    ChainData σ (st 0) ps
  | [], _, _, _, _ => trivial
  | p :: ps, ks, st, hk, h => by
    rw [List.map_cons] at hk
    subst hk
    obtain ⟨h0, h1, h2⟩ := h 0 (by simp)
    simp only [List.getElem_cons_zero] at h0 h1 h2
    have hout : p.out σ (st 0) = st 1 := by rw [h0, PermSpec.out, pend_key]
    refine ⟨?_, ?_, ?_⟩
    · rw [hout]; exact h1
    · rw [hout]; exact h2
    · rw [hout]
      exact chainData_of_keys (st := fun j ↦ st (j + 1)) rfl fun j hj ↦ by
        have := h (j + 1) (by simp only [List.length_cons]; omega)
        simpa only [List.getElem_cons_succ] using this

/-! ## `verify_keccak`'s chains -/

/-- The key of the slices' group `g`'s permutation: the value cells of its four slices, its challenge and second
cell (`slicesT`). -/
def slKey (g : ℕ) : List (V × ℕ) × V × V :=
  ((List.range 4).map fun j ↦ (.n (slB 690 (4 * g + j) + 1), dsObserve), .n (slP 690 g), .n (slP 690 g + 1))

/-- **The chains' keys**: `in_value` (`55`) to the segment's challenge `63`; none to `γ` (`636`); the slices. -/
theorem vkChains_keys : vkChains.map (·.map pkey) =
    [[([(.n 55, dsObserve)], .n 63, .n 64)], [([], .n 636, .n 637)], (List.range 16).map slKey] := by
  decide +kernel

theorem vkChains_split : ∃ c0 c1 c2, vkChains = [c0, c1, c2] ∧
    c0.map pkey = [([(.n 55, dsObserve)], .n 63, .n 64)] ∧ c1.map pkey = [([], .n 636, .n 637)] ∧
    c2.map pkey = (List.range 16).map slKey := by
  have hk := vkChains_keys
  generalize vkChains = cs at hk ⊢
  rcases cs with _ | ⟨c0, _ | ⟨c1, _ | ⟨c2, _ | ⟨c3, cs⟩⟩⟩⟩ <;>
    simp only [List.map_cons, List.map_nil, List.cons.injEq, reduceCtorEq, and_false] at hk
  exact ⟨c0, c1, c2, rfl, hk.1, hk.2.1, hk.2.2.1⟩

namespace VkData

/-- **Where `verify_keccak`'s chains start**: the Spec's state before the run, after the layers, after the
opening's rounds. -/
def vkStart (D : VkData) : ℕ → KeccakState
  | 0 => D.S
  | 1 => D.L.2.state
  | _ => D.P.2.2.state

variable {D : VkData} {P : VkPlace} {rd : Reader}

/-- After the layers nothing waits. -/
theorem L_pend (h : D.Ok) : D.L.2.pend = [] := by
  rw [L_eq h, D.layer_succ h (k := 11) (by norm_num)]
  rfl

/-- The slices' permutations' words: the challenges and the second cells. -/
theorem orc_sl {g : ℕ} (hg : g < 16) : D.orc P (slP 690 g) = challengeOf (D.slSt (g + 1)) ∧
    D.orc P (slP 690 g + 1) = powCell (D.slSt (g + 1)) := by
  interval_cases g <;> simp [orc, curRets, slP]

/-- **A slice read** is the run's slice. -/
theorem val_slice (h : D.Ok) (hm : MemL rd (D.VL P)) {z : ℕ} (hz : z < 64) :
    D.val P rd (.n (slB 690 z)) = D.slices.getD z 0 := by
  have hτ1 := h.1
  have hS := vkSt_read
  have hxl := xs_length h
  have hsl : D.slices.length = 64 := h.2.2.2.2.2.2.2.1
  have e688 : D.val P rd (.n 688) = ptr (P.curE + D.lcur 12 + 2 * (D.τ + 6)) := by
    rw [(val_call (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_self ..)))) (v := .n 688) (by simp)).trans (orc_688 D P), ptr_gen_pow,
      show P.curE + D.lcur 12 + 8 + 2 * (D.τ - 4) + 12 = P.curE + D.lcur 12 + 2 * (D.τ + 6) by omega]
  have hp : D.val P rd (.n 688) = ptr P.curE * gen ^ (D.lcur 12 + 2 * (D.τ + 6)) := by
    rw [e688, ptr_gen_pow, Nat.add_assoc]
  have hl : D.lcur 12 + 2 * (D.τ + 6) + z < D.xs.length := by rw [hxl]; omega
  have hsR := (xs_ms h (memL_entry hm mem_xs)).2
  have hmem := ldsOf_mem (q := (.n (slB 690 z), .n 688, z)) (by
    rw [ldsOf_slices]
    exact List.mem_flatMap.mpr ⟨z, List.mem_range.mpr hz, List.mem_cons_self ..⟩)
  have hg : Good rd vkSt (D.orc P) (D.val P rd) (.load (.n (slB 690 z)) (.n 688) z) :=
    val_good (mem_vkT_slices hmem) rfl
  rw [val_read hm hg (not_st hS rfl) mem_xs hp hl]
  have h1 := ldAt_load hm (ldAt_of (σ := D.val P rd) mem_xs hp hl)
  have h2 : LoadHolds rd (D.val P rd (.n 688)) z (D.slices.getD z 0) := by
    rw [e688, List.getD_eq_getElem _ _ (by omega)]
    exact hsR z (by omega)
  exact loadHolds_unique h1 h2

/-- A slice's value cell is its read. -/
theorem val_slice_cell (h : D.Ok) (hm : MemL rd (D.VL P)) {z : ℕ} (hz : z < 64) :
    D.val P rd (.n (slB 690 z + 1)) = D.slices.getD z 0 := by
  have hz' : 4 * (z / 4) + z % 4 = z := Nat.div_add_mod z 4
  have hmem : Stmt.atom (.copy (.n (slB 690 z + 1)) (.n (slB 690 z))) ∈ slicesT (.n 688) (.n 8) 61 687 690 := by
    refine List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨z / 4, List.mem_range.mpr (by omega), rfl⟩, ?_⟩
    refine List.mem_append_left _ (List.mem_flatten.mpr
      ⟨_, List.mem_map.mpr ⟨z % 4, List.mem_range.mpr (by omega), rfl⟩, ?_⟩)
    rw [hz']
    exact List.mem_append_left _ (by simp [fsNextT, fsPackT])
  have hg : Good rd vkSt (D.orc P) (D.val P rd) (.copy (.n (slB 690 z + 1)) (.n (slB 690 z))) :=
    val_good (mem_vkT_slices hmem) rfl
  exact hg.trans (val_slice h hm hz)

/-- **The slices' chain writes its sponges' words** from the state after the opening's rounds. -/
theorem slices_chainData (h : D.Ok) (hm : MemL rd (D.VL P)) {c : List PermSpec}
    (hc : c.map pkey = (List.range 16).map slKey) : ChainData (D.val P rd) (D.slSt 0) c := by
  refine chainData_of_keys hc fun g hg ↦ ?_
  simp only [List.length_map, List.length_range] at hg
  simp only [List.getElem_map, List.getElem_range]
  have hmem : permA (permIns 4 (slCells 690 g) 61) (.n (slTok 687 690 g))
      [.n (slP 690 g), .n (slP 690 g + 1), .n (slP 690 g + 2)] ∈ slicesT (.n 688) (.n 8) 61 687 690 :=
    List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨g, List.mem_range.mpr hg, rfl⟩,
      List.mem_append_right _ (List.mem_singleton_self _)⟩
  obtain ⟨-, -, k⟩ := val_good (D := D) (P := P) (rd := rd) (mem_vkT_slices hmem) rfl
  obtain ⟨hc', hd'⟩ := orc_sl (D := D) (P := P) hg
  refine ⟨?_, (k (.n (slP 690 g)) (by simp)).trans hc', (k (.n (slP 690 g + 1)) (by simp)).trans hd'⟩
  have hgrp : D.slGrp g = (slKey g).1.map fun q ↦ (D.val P rd q.1, q.2) := by
    simp only [slGrp, slKey, List.map_map]
    refine List.map_congr_left fun j hj ↦ ?_
    have hj := List.mem_range.mp hj
    simp only [Function.comp_apply, Prod.mk.injEq, and_true]
    exact (val_slice_cell h hm (by omega)).symm
  show (⟨D.slSt g, D.slGrp g⟩ : Fs).perm = _
  rw [hgrp]

/-- **`verify_keccak`'s node writes its permutations' Spec words**: on an honest run, a memory holding the placed
words and the head's and the opening's facts, its chains write their sponges' words from `vkStart`. -/
theorem vk_chainsData (h : D.Ok) (hm : MemL rd (D.VL P)) (hd : D.HeadOk P rd) (op : D.OpenOk P rd) :
    ChainsData (D.val P rd) D.vkStart vkChains := by
  obtain ⟨c0, c1, c2, hv, k0, k1, k2⟩ := vkChains_split
  rw [hv]
  intro k hk
  match k, hk with
  | 0, _ =>
    show ChainData _ D.S c0
    -- the segment's permutation: `in_value` waiting
    have hmem : Stmt.atom (.keccak (permIns 1 [.n 55, .n 56] 61) (.n 0) [.n 63, .n 64, .n 65] 0 fsFlags) ∈ vkT :=
      mem_vkT_head (by simp only [vkHeadT, List.mem_append]; exact Or.inr (by simp [vkSegT, permA]))
    obtain ⟨-, -, kk⟩ := val_good (D := D) (P := P) (rd := rd) hmem rfl
    have g55 : Good rd vkSt (D.orc P) (D.val P rd) (.copy (.n 55) (.n 5)) :=
      val_good (s := .atom (.copy (.n 55) (.n 5)))
        (mem_vkT_head (by simp only [vkHeadT, List.mem_append]; exact Or.inr (by simp [vkSegT, fsPackT]))) rfl
    have e55 : D.val P rd (.n 55) = D.inv := g55.trans val_5
    refine chainData_of_keys (st := fun | 0 => D.S | _ + 1 => D.s0.perm) k0 fun j hj ↦ ?_
    obtain rfl : j = 0 := by simpa using hj
    simp only [List.getElem_cons_zero, List.map_cons, List.map_nil]
    refine ⟨?_, ?_, ?_⟩
    · show D.s0.perm = (⟨D.S, [(D.val P rd (.n 55), dsObserve)]⟩ : Fs).perm
      rw [e55]
      rfl
    · rw [hd.v63]
      simp [q, Fs.squeezeN, Fs.squeeze]
    · rw [kk (.n 64) (by simp)]
      simp [orc, curRets, q, Fs.squeezeN, Fs.squeeze]
  | 1, _ =>
    show ChainData _ D.L.2.state c1
    -- the batch's challenge: nothing waiting
    have hmem : Stmt.atom (.keccak (permIns 0 [] 61) (.n 634) [.n 636, .n 637, .n 638] 0 fsFlags) ∈ vkT :=
      mem_vkT_open (by simp [vkOpenT, permA])
    obtain ⟨-, -, kk⟩ := val_good (D := D) (P := P) (rd := rd) hmem rfl
    have hL : (⟨D.L.2.state, []⟩ : Fs) = D.L.2 := by rw [← L_pend h]
    refine chainData_of_keys (st := fun | 0 => D.L.2.state | _ + 1 => D.L.2.perm) k1 fun j hj ↦ ?_
    obtain rfl : j = 0 := by simpa using hj
    simp only [List.getElem_cons_zero, List.map_nil]
    refine ⟨?_, ?_, ?_⟩
    · show D.L.2.perm = (⟨D.L.2.state, []⟩ : Fs).perm
      rw [hL]
    · rw [op.v636]; rfl
    · rw [kk (.n 637) (by simp)]
      simp [orc, curRets, g, Fs.squeeze]
  | 2, _ => exact slices_chainData h hm k2
  | _ + 3, hk => exact absurd hk (by simp)

/-! ## The slices' states are the Spec's -/

/-- After plain rounds from a sponge with nothing waiting, nothing waits. -/
theorem plainRun_pend : ∀ (ms : List (E × E)) (v : E) {s : Fs}, s.pend = [] → (plainRun ms v s).2.2.pend = []
  | [], _, _, h => h
  | (_, _) :: ms, _, _, _ => by simp only [plainRun]; exact plainRun_pend ms _ rfl

/-- Four scalars absorbed from an empty queue: all four waiting. -/
theorem absorbAll_four0 (S : KeccakState) (a b c d : E) (t : ℕ) :
    (⟨S, []⟩ : Fs).absorbAll [a, b, c, d] t = ⟨S, [(a, t), (b, t), (c, t), (d, t)]⟩ := by
  simp [Fs.absorbAll, Fs.absorb, rateScalars]

/-- Four scalars absorbed onto a full queue: its permutation, the four waiting. -/
theorem absorbAll_four1 (S : KeccakState) (ps : List (E × ℕ)) (hp : ps.length = 4) (a b c d : E) (t : ℕ) :
    (⟨S, ps⟩ : Fs).absorbAll [a, b, c, d] t = ⟨(⟨S, ps⟩ : Fs).perm, [(a, t), (b, t), (c, t), (d, t)]⟩ := by
  have h1 : (⟨S, ps⟩ : Fs).pend.length = rateScalars := hp
  simp [Fs.absorbAll, Fs.absorb, h1, rateScalars]

theorem range_four (f : ℕ → E) (m : ℕ) :
    (List.range 4).map (fun j ↦ f (m + j)) = [f m, f (m + 1), f (m + 2), f (m + 3)] := by
  simp [List.range_succ]

/-- **The slices absorbed group by group**: after `g + 1` groups, the state before group `g`, its four slices
waiting. -/
theorem absorb_slices : ∀ g, D.P.2.2.absorbAll
    ((List.range (4 * (g + 1))).map fun z ↦ D.slices.getD z 0) dsObserve = ⟨D.slSt g, D.slGrp g⟩
  | 0 => by
    have he : D.P.2.2 = ⟨D.slSt 0, []⟩ := by
      rw [← plainRun_pend (s := D.g.2) D.ms _ rfl]
      rfl
    rw [he, show 4 * (0 + 1) = 4 from rfl]
    simp [List.range_succ, absorbAll_four0, slGrp]
  | g + 1 => by
    rw [show 4 * (g + 1 + 1) = 4 * (g + 1) + 4 by ring, List.range_add, List.map_append, List.map_map,
      VerifySub.absorbAll_append, absorb_slices g]
    simp only [Function.comp_def]
    rw [range_four (fun z ↦ D.slices.getD z 0), absorbAll_four1 _ _ (by simp [slGrp])]
    simp [slSt, slGrp, List.range_succ]

/-- **The slices' chain ends at the Spec's**: the permutation of the sponge after the slices. -/
theorem slSt_sF (h : D.Ok) : D.slSt 16 = D.sF.perm := by
  have hsl : D.slices.length = 64 := h.2.2.2.2.2.2.2.1
  have hs : D.slices = (List.range (4 * (15 + 1))).map fun z ↦ D.slices.getD z 0 := by
    refine List.ext_getElem (by simp [hsl]) fun i h1 h2 ↦ ?_
    simp only [List.getElem_map, List.getElem_range]
    exact (List.getD_eq_getElem _ _ h1).symm
  rw [sF, hs, absorb_slices 15]
  rfl

/-- **`verify_keccak`'s honest valuation is `KD`.** -/
theorem vk_kd (h : D.Ok) (hm : MemL rd (D.VL P)) (hd : D.HeadOk P rd) (op : D.OpenOk P rd) :
    KD fn_idx% «verify_keccak» (D.val P rd) := by
  have hq := kChains_of_mem ⟨fn_idx% «verify_keccak», fn% «verify_keccak», [], vkChains, vkNeed⟩
    (by rw [vkChainFns]; exact List.mem_cons_self ..)
  have hc : kChains fn_idx% «verify_keccak» = vkChains := hq.1
  have he : kExt fn_idx% «verify_keccak» = [] := hq.2
  refine ⟨⟨D.vkStart, hc ▸ vk_chainsData h hm hd op⟩, fun _ a ha ↦ ?_⟩
  rw [he] at ha
  exact absurd ha List.not_mem_nil

end VkData

/-! ## `verify_keccak`, its permutations' words the Spec's -/

variable {cert : FnId → V → ℕ}

open VkData in
/-- **`verify_keccak` is complete, placed, within `vkBound` words at `B2C.fs`, by a tree exact at every node whose
permutations write their sponges' words**, given its sections' facts on every honest run and its callees complete
by such trees. -/
theorem verify_keccak_completeAtBKD_of {κ : ℕ}
    (hS : ∀ D : VkData, D.Ok → ∀ (P : VkPlace) (rd : Reader), rd.free = true →
      MemL rd (D.VL P) → D.SecsOk P rd)
    (hK : ∀ D : VkData, D.Ok → ∀ (OB curE rhoE wtsE zvE slE tbE : ℕ) (stream : E),
      KidsGBT LeanVM.Guest.B2C.fs cert κ exKT (D.kids LeanVM.Guest.B2C.fs OB curE rhoE wtsE zvE slE tbE stream)
        (vkKidsB LeanVM.Guest.B2C.fs D.τ 148 40 50 62 86)) :
    VkCompleteAtBKD LeanVM.Guest.B2C.fs cert κ vkBound := by
  intro τ S chis cs es xs pt slices outv inv fs0 tok stream s' curE rhoE wtsE zvE slE tbE hτ1 hτ2
    hchis hcs hes hc hrun
  obtain ⟨D, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, h, rfl, rfl, rfl⟩ :=
    vkData_of_run hτ1 hτ2 hchis hcs hes hc hrun
  refine (completeAt_flatGBEQ (fs := LeanVM.Guest.B2C.fs) (cert := cert) find_vkO vk_loopF
    vk_pathExact κ (D.lin curE rhoE wtsE zvE slE tbE) (D.args fs0 stream curE rhoE wtsE zvE slE tbE)
    [tok, ptr curE * gen ^ D.xs.length] (vk_body.trans vkT_pre) vkPre_flat.1 vkPre_addrs
    vkPre_noLoadIte D.sizes (fun _ fps ↦ D.own LeanVM.Guest.B2C.fs curE rhoE wtsE fps)
    (fun _ fps ↦ own_fit D h _ _ _ _ fps)
    (fun fp ↦ D.kids LeanVM.Guest.B2C.fs (fp + LeanVM.Guest.B2C.fs fn_idx% «verify_keccak») curE rhoE
      wtsE zvE slE tbE stream)
    (vkKidsB LeanVM.Guest.B2C.fs D.τ 148 40 50 62 86)
    (vkKidsB LeanVM.Guest.B2C.fs D.τ 148 40 50 62 86).sum (Tk := exKT) (fun _ _ ht ↦ ht.1) (Qe := KD)
    (fun _ _ ht ↦ ht.2) (fun _ σ ↦ KD fn_idx% «verify_keccak» σ)
    (fun _ ↦ hK D h _ curE rhoE wtsE zvE slE tbE stream)
    (fun _ ↦ kids_bound _ _ curE rhoE wtsE zvE slE tbE stream 148 40 50 62 86)
    (fun fp fps outs hlen _ hout rd hlow hB hLin hto ↦
      vk_obl h LeanVM.Guest.B2C.fs curE rhoE wtsE zvE slE tbE fs0 stream tok (hS D h)
        (Q := KD fn_idx% «verify_keccak») (fun _ _ hm hs ↦ vk_kd h hm hs.hd hs.op) fp fps outs hlen
        hout rd hlow hB hLin hto)).mono ?_ fun _ t ⟨hx, σ, bufs, ks, ht, hq, hk⟩ ↦
    ⟨hx, ht ▸ Tree.every_node.mpr ⟨hq, hk⟩⟩
  have h1 := vkKidsB_le D.τ
  have h2 := vkWords_le h.1 h.2.1
  rw [sizes_sum D]
  unfold vkBound
  unfold vkBufW at h2
  omega

end
end LeanVM.Guest.B1.VerifySub
