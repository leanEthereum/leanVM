/-
  LeanVM.Guest.CoreMode.Fn.keccak_layer.ResStL

  `keccak_layer`'s cursor in the proof stream (`LayQ`), carried down from `verify_keccak`.
-/

module

import LeanVM.Guest.CoreMode.Fn.verify_keccak.ResSt
import LeanVM.Guest.B1.KeccakGkr.LayerHolds
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.keccak_layer__L
import LeanVM.Guest.Data.ValNames.verify_keccak
import LeanVM.Guest.StmtsAppend
import LeanVM.Guest.B1.KeccakGkr.LayerCLift1
public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.CoreMode.Fam.Down
public import LeanVM.Guest.CoreMode.Fam.RefDefs
public import LeanVM.Guest.B1.KeccakGkr.VkT
import LeanVM.Guest.CoreMode.Gen.TermCallers
import LeanVM.Guest.CoreMode.Fam.MonoChain
import LeanVM.Guest.EndExecW
import LeanVM.Guest.CoreMode.Fam.RefAll
import LeanVM.Guest.B1.KeccakGkr.VkHolds
import LeanVM.Guest.B1.KeccakGkr.VkBody
import LeanVM.Guest.B1.KeccakGkr.LayerProof
import LeanVM.Guest.B1.KeccakGkr.LayerSecB
import LeanVM.Guest.B1.KeccakGkr.VkHead
import LeanVM.Guest.B1.KeccakGkr.PackChain
public import LeanVM.Guest.B1.KeccakGkr.VkCQ
import Clean.Circuit.Explicit

/-!
# `keccak_layer`'s cursor

`LayQ J`: at an instance of `keccak_layer__L{first}`, its cursor is `stream·g^p`, its pack rounds
`y < 32` (`step_g = g^(y/8)`, `rem_g = g^(y % 8)`), and `p + 84 + 2y ≤ 8192`: room for its words.

* `pack_cur`, `rem_cur`: the two loops' records, by their iterations (`B1.VerifySub.pack8_step`,
  `packRem_step`), hold the cursor sixteen, then two words on per iteration;
* `layer_cur`: on `y`'s facts alone, a layer's body puts its last record's cursor (value
  `layOff first + 806`) `48 + 2y` words past its cursor and returns the cursor `84 + 2y` words past it;
* `vk_curs`: `verify_keccak`'s step `s` hands its layer the cursor `s·(84 + 2(τ - 4))` words past
  its own (`vkCurV`), each layer's returned cursor the next one's, the last one's `cursor@25`;
* `layQ_all`: at every honest instance of a layer, by `Res.insts_down`: its only caller is
  `verify_keccak` (`Res.termCallers_all`), whose calls of it are its steps' (`vk_lay_sites`), with
  `VkQ` there (`vkQ_all`).
-/

namespace LeanVM.Guest.EndExec

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.B1
open LeanVM.Guest.B1.VerifySub
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

/-- **A layer's cursor in its stream**: `cursor = stream·g^p`, `y < 32` pack rounds, room for its
`84 + 2y` words. -/
def LayQ (J : Inst) : Prop :=
  ∀ f σ bufs kids, J.t = .node f σ bufs kids → ∀ first < 2, f = layerName first →
    ∃ p y, σ (.n (valf% «keccak_layer» "cursor@1")) = σ (.n (valf% «keccak_layer» "stream")) * gen ^ p ∧ y < 32 ∧ σ (.n (valf% «keccak_layer» "step_g")) = gen ^ (y / krStep) ∧
      σ (.n (valf% «keccak_layer» "rem_g")) = gen ^ (y % krStep) ∧ p + 84 + 2 * y ≤ 8192

/-- A layer's statements before its pack rounds' setup. -/
def layA (first : ℕ) : List Stmt :=
  headT first ⧺ prodT (.n (valf% «keccak_layer» "cursor@1")) (muB first) (prodTab first) ⧺ checkT (accL first) ⧺
    sqT first ⧺ rmfeBlockT (layOff first) ⧺
    hornerT (fun k ↦ ((prodTab first).getD k default).a) (layOff first + 530) (layOff first + 688)

/-- A layer's statements between its last record and its tail. -/
def layB (first : ℕ) : List Stmt :=
  localRoundsT (.n (layOff first + 806)) (.n (layOff first + 808)) (.n (layOff first + 807))
      (cap5 (layOff first + 801)) (layOff first + 809) 11 ⧺
    tReadsT (layOff first) ⧺ eqfT (.n (layOff first + 808)) 6 5 25 (layOff first + 1170) ⧺
    weightT first (layOff first)

/-- A layer's tail. -/
def layTail (first : ℕ) : List Stmt :=
  tailT (layOff first) (weightEnd first (layOff first)) (weightVal first (layOff first))

/-- The last statements of a layer's tail: the returned cursor, `g^36` past the last record's. -/
def layEnd (first : ℕ) : List Stmt :=
  let W := weightEnd first (layOff first)
  [.atom (.const (.n (topV W + 310)) (word 68719476736 0)),
    .atom (.mul (.n (topV W + 311)) (.n (layOff first + 806)) (.n (topV W + 310))),
    .atom (.copy (.n (topV W + 312)) (.n (topV W + 311))),
    .ret [.n (topV W + 305), .n (topV W + 306), .n (topV W + 307), .n (topV W + 308),
      .n (topV W + 309), .n (topV W + 312)]]

/-- A layer's tail before `layEnd`. -/
def layTailPre (first : ℕ) : List Stmt := (layTail first).take ((layTail first).length - 4)

end

public section

variable {rd : Reader}

/-! ## Blocks without a return -/

/-- **The atoms and calls of a block without a return hold.** -/
theorem holdsList_mem {C : CallRel} {σ : Val} : ∀ {ss : List Stmt}, Stmt.noRetList ss = true →
    ∀ {next : Prop} {kret : List E → Prop}, Stmt.HoldsList C rd σ ss next kret →
      (∀ a, Stmt.atom a ∈ ss → a.Holds rd σ) ∧
        (∀ f args rets, Stmt.call f args rets ∈ ss → C f (args.map σ) (rets.map σ))
  | [], _, _, _, _ => ⟨fun _ h ↦ absurd h List.not_mem_nil, fun _ _ _ h ↦ absurd h List.not_mem_nil⟩
  | s :: ss, hn, next, kret, h => by
    simp only [Stmt.noRetList, Bool.and_eq_true] at hn
    simp only [Stmt.HoldsList] at h
    rw [holds_noRet s hn.1] at h
    obtain ⟨hs, hr⟩ := h
    obtain ⟨ia, ic⟩ := holdsList_mem hn.2 hr
    refine ⟨fun a ha ↦ ?_, fun f args rets hc ↦ ?_⟩
    · rcases List.mem_cons.mp ha with rfl | ha
      · exact hs.1
      · exact ia a ha
    · rcases List.mem_cons.mp hc with rfl | hc
      · exact hs.1
      · exact ic f args rets hc

/-! ## The loops' records -/

/-- **The eight-round loop's records**: record `j` holds the cursor `16 j` words on, `j ≤ n`. -/
theorem pack_cur {first : ℕ} (hf : first < 2) {sg rec pp pt tb cur : E} {n : ℕ} (hn : n < 32)
    (hsg : sg = gen ^ n) (hloop : 1 + sg ≠ 0 → coreProgram.Rel rd (packLoopName first) [1, sg, rec, pp, pt, tb] [])
    (h0 : LoadHolds rd rec (5 * krCap) cur) :
    ∀ j ≤ n, LoadHolds rd (rec * gen ^ j) (5 * krCap) (cur * gen ^ (16 * j)) := by
  have hlt : n < ordG := by unfold ordG; omega
  intro j hj
  induction j with
  | zero => simpa using h0
  | succ j ih =>
    have hne := gen_pow_ne_one (h := n) (by omega) hlt
    obtain ⟨fn, hfn, hb, hp⟩ := find_pack8 hf
    have hs := loop_sound (P := coreProgram) (f := packLoopName first) (ps := [sg, rec, pp, pt, tb])
      (N := sg) (m := n) (B := Pack8Step rd rec pp pt)
      (fun d x h' => pack8_step hfn hb hp d x sg rec pp pt tb h') hsg hlt
      0 (by rw [pow_zero]; exact hloop (by rw [hsg]; exact hne)) j (Nat.zero_le _) (by omega)
    obtain ⟨cap, cur', cl, rs, ms, chs, cl', cap', h0', -, -, -, -, -, h1'⟩ := hs
    have e : cur' = cur * gen ^ (16 * j) := loadHolds_unique h0'.2.1 (by simpa using ih (by omega))
    have h1 := h1'.2.1
    rw [loadHolds_rec_succ, e] at h1
    have e2 : cur * gen ^ (16 * (j + 1)) = cur * gen ^ (16 * j) * gen ^ 16 := by
      rw [mul_assoc, ← pow_add]; ring_nf
    rw [e2]
    exact h1

/-- **The remainder loop's records**: record `j` holds the cursor `2 j` words on, `j ≤ m`. -/
theorem rem_cur {first : ℕ} (hf : first < 2) {rg rec pp pt tb cur : E} {m : ℕ} (hm : m < 32)
    (hrg : rg = gen ^ m) (hrem : 1 + rg ≠ 0 → coreProgram.Rel rd (remLoopName first) [1, rg, rec, pp, tb, pt] [])
    (h0 : LoadHolds rd rec (5 * krCap) cur) :
    ∀ j ≤ m, LoadHolds rd (rec * gen ^ j) (5 * krCap) (cur * gen ^ (2 * j)) := by
  have hlt : m < ordG := by unfold ordG; omega
  intro j hj
  induction j with
  | zero => simpa using h0
  | succ j ih =>
    have hne := gen_pow_ne_one (h := m) (by omega) hlt
    obtain ⟨fn, hfn, hb, hp⟩ := find_packRem hf
    have hs := loop_sound (P := coreProgram) (f := remLoopName first) (ps := [rg, rec, pp, tb, pt])
      (N := rg) (m := m) (B := PackRemStep rd rec pp pt)
      (fun d x h' => packRem_step hfn hb hp d x rg rec pp tb pt h') hrg hlt
      0 (by rw [pow_zero]; exact hrem (by rw [hrg]; exact hne)) j (Nat.zero_le _) (by omega)
    obtain ⟨cap, cur', cl, r, g1, g2, h0', -, -, -, h1'⟩ := hs
    have e : cur' = cur * gen ^ (2 * j) := loadHolds_unique h0'.2.1 (by simpa using ih (by omega))
    have h1 := h1'.2.1
    rw [loadHolds_rec_succ, e] at h1
    have e2 : cur * gen ^ (2 * (j + 1)) = cur * gen ^ (2 * j) * gen ^ 2 := by
      rw [mul_assoc, ← pow_add]; ring_nf
    rw [e2]
    exact h1

/-! ## A layer's cursors -/

theorem layerT_split {first : ℕ} : layerT first = layA first ++ (packSetupT (layOff first) first ++
    (lastT (layOff first) ++ (layB first ++ layTail first))) := by
  simp only [layerT, layA, layB, layTail, List.append_assoc]

theorem layA_noRet {first : ℕ} (hf : first < 2) : Stmt.noRetList (layA first) = true := by
  interval_cases first <;> decide +kernel

theorem layB_noRet {first : ℕ} (hf : first < 2) : Stmt.noRetList (layB first) = true := by
  interval_cases first <;> decide +kernel

theorem layTailPre_noRet {first : ℕ} (hf : first < 2) : Stmt.noRetList (layTailPre first) = true := by
  interval_cases first <;> decide +kernel

theorem layTail_split {first : ℕ} (hf : first < 2) : layTail first = layTailPre first ++ layEnd first := by
  interval_cases first <;> exact (stmtsEqb_sound (by decide +kernel)).symm

/-- **A layer's cursors**, on `y`'s facts alone: the last record's cursor `48 + 2y` words on, the
returned cursor `84 + 2y`. -/
theorem layer_cur {first : ℕ} (hf : first < 2) {C : CallRel} (hC : CallRel.Le C (coreProgram.Rel rd))
    {σ : Val} {kret : List E → Prop} {y : ℕ} (hy : y < 32) (h9 : σ (.n (valf% «keccak_layer» "step_g")) = gen ^ (y / krStep))
    (h10 : σ (.n (valf% «keccak_layer» "rem_g")) = gen ^ (y % krStep)) {body : List Stmt} (hbd : body = layerT first)
    (h : Stmt.HoldsList C rd σ body False kret) :
    σ (.n (layOff first + 806)) = σ (.n (valf% «keccak_layer» "cursor@1")) * gen ^ (48 + 2 * y) ∧
      ∃ ws, kret (ws ++ [σ (.n (valf% «keccak_layer» "cursor@1")) * gen ^ (84 + 2 * y)]) := by
  rw [hbd, layerT_split, holdsList_append, holdsList_noRet _ (layA_noRet hf)] at h
  replace h := h.2
  rw [holdsList_append] at h
  obtain ⟨-, hrec0, -, hloopC, e788, -, hremC, h⟩ := packSetupT_holds h
  rw [holdsList_append] at h
  obtain ⟨e800, hlast, h⟩ := lastT_holds h
  rw [holdsList_append, holdsList_noRet _ (layB_noRet hf)] at h
  replace h := h.2
  rw [layTail_split hf, holdsList_append, holdsList_noRet _ (layTailPre_noRet hf)] at h
  replace h := h.2
  simp only [layEnd, Stmt.HoldsList, Stmt.Holds, Atom.Holds, List.map_cons, List.map_nil] at h
  obtain ⟨c310, m311, c312, hk⟩ := h
  have hn : y / krStep < 32 := by simp only [krStep]; omega
  have hm : y % krStep < 32 := by simp only [krStep]; omega
  have hP := pack_cur hf hn h9 (fun hne ↦ hC _ _ _ (hloopC hne)) hrec0.2.1 _ le_rfl
  rw [← h9] at hP
  have hR := rem_cur hf hm h10 (fun hne ↦ hC _ _ _ (hremC hne)) hP _ le_rfl
  rw [← h10, ← e788, ← e800] at hR
  have e806 := loadHolds_unique hlast.2.1 hR
  have hy' : 16 * (y / krStep) + 2 * (y % krStep) = 2 * y := by simp only [krStep]; omega
  have hcur : σ (.n (layOff first + 806)) = σ (.n (valf% «keccak_layer» "cursor@1")) * gen ^ (48 + 2 * y) := by
    rw [e806, mul_assoc, mul_assoc, ← pow_add, ← pow_add, hy']
  rw [c312, m311, c310, word_2p36, hcur, mul_assoc, ← pow_add,
    show 48 + 2 * y + 36 = 84 + 2 * y by ring] at hk
  exact ⟨hcur, [σ (.n (topV (weightEnd first (layOff first)) + 305)),
    σ (.n (topV (weightEnd first (layOff first)) + 306)), σ (.n (topV (weightEnd first (layOff first)) + 307)),
    σ (.n (topV (weightEnd first (layOff first)) + 308)), σ (.n (topV (weightEnd first (layOff first)) + 309))], hk⟩

/-- **A layer's returned cursor**, from its relation: `84 + 2y` words past its cursor. -/
theorem layer_ret {first : ℕ} (hf : first < 2) {args rets : List E} {y : ℕ} (hy : y < 32)
    (h : coreProgram.Rel rd (layerName first) args rets) (h7 : args.getD 7 0 = gen ^ (y / krStep))
    (h8 : args.getD 8 0 = gen ^ (y % krStep)) :
    ∃ ws, rets = ws ++ [args.getD 5 0 * gen ^ (84 + 2 * y)] := by
  obtain ⟨fn, hfn, hb, hp⟩ := layer_fn hf
  obtain ⟨σ, hpar, hbody⟩ := (rel_iff_sem hfn args rets).mp h
  rw [hp] at hpar
  have hg : ∀ k < 14, args.getD k 0 = σ (.n k) := fun k hk ↦ by
    rw [← hpar]; interval_cases k <;> rfl
  rw [hg 7 (by decide)] at h7
  rw [hg 8 (by decide)] at h8
  obtain ⟨-, ws, hk⟩ := layer_cur hf (fun _ _ _ h ↦ h) hy h7 h8 hb hbody
  exact ⟨ws, by rw [hg 5 (by decide)]; exact hk.symm⟩

/-! ## `verify_keccak`'s steps -/

theorem getD_map_V {σ : Val} {l : List V} {k : ℕ} (hk : k < l.length) :
    (l.map σ).getD k 0 = σ (l.getD k (.n 0)) := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hk]

theorem getD_snoc {ws : List E} {x : E} : (ws ++ [x]).getD ws.length 0 = x := by
  simp [List.getD_eq_getElem?_getD]

/-- The value of the cursor step `s` hands its layer, `s ≤ 24`: `cursor@1`, then the returned
cursor of the step before (`vkRetB`). -/
@[expose] def vkCurV (s : ℕ) : ℕ := if s = 0 then val% «verify_keccak» "cursor@1" else vkRetB (s - 1) + 5

/-- Step `s`'s call is a statement of the steps (`layerCall`). -/
theorem layerCall_mem_steps {s : ℕ} (hs : s < 24) :
    Stmt.call (layerCall s).2.1 (layerCall s).2.2.1 (layerCall s).2.2.2 ∈ vkStepsT := by
  rw [vkStepsT_eq]
  unfold layerCall
  split_ifs with h0
  · subst h0
    exact List.mem_append_left _ (by simp [step0T, step0Call])
  · refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨s - 1, List.mem_range.mpr (by omega), ?_⟩)
    rw [show 1 + (s - 1) = s by omega]
    simp [stepLT, stepLCall]

/-- The calls' cursors, pack rounds' words and streams at their places. -/
theorem layerCall_facts : (List.range 24).all (fun s ↦ (layerCall s).2.2.1.length == 14 &&
    (layerCall s).2.2.1.getD 5 (.n 0) == .n (vkCurV s) &&
    (layerCall s).2.2.1.getD 7 (.n 0) == .n (val% «verify_keccak» "step_g@2") &&
    (layerCall s).2.2.1.getD 8 (.n 0) == .n (val% «verify_keccak» "rem_g@3") &&
    (layerCall s).2.2.1.getD 13 (.n 0) == .n (val% «verify_keccak» "stream") &&
    ((layerCall s).2.1 == layerName (if s = 0 then 1 else 0))) = true := by
  decide +kernel

theorem vkWordT_noRet : Stmt.noRetList vkWordT = true := by decide +kernel

theorem vkFirstT_noRet : Stmt.noRetList vkFirstT = true := by decide +kernel

theorem vkStepsT_noRet : Stmt.noRetList vkStepsT = true := by decide +kernel

/-- **`verify_keccak`'s cursors**: step `s` hands its layer the cursor `s·(84 + 2(τ - 4))` words
past its own, `s ≤ 24` (the last, `cursor@25`, what the layers return); and the pack rounds' step and
remainder are `τ - 4`'s. -/
theorem vk_curs {C : CallRel} (hC : CallRel.Le C (coreProgram.Rel rd)) {σ : Val}
    {kret : List E → Prop} {τ : ℕ} (hτ1 : 9 ≤ τ) (hτ2 : τ ≤ 28) (htg : σ (.n (val% «verify_keccak» "tau_g")) = gen ^ τ)
    {body : List Stmt} (hbd : body = vkT) (hb : Stmt.HoldsList C rd σ body False kret) :
    σ (.n (val% «verify_keccak» "step_g@2")) = gen ^ ((τ - 4) / krStep) ∧
      σ (.n (val% «verify_keccak» "rem_g@3")) = gen ^ ((τ - 4) % krStep) ∧
      ∀ s ≤ 24, σ (.n (vkCurV s)) = σ (.n (val% «verify_keccak» "cursor@1")) * gen ^ (s * (84 + 2 * (τ - 4))) := by
  rw [hbd, vkT, holdsList_append, holdsList_append, holdsList_append, holdsList_append, holdsList_append] at hb
  obtain ⟨-, -, h7, h8, hb⟩ := vkHeadT_holds hτ1 hτ2 htg hb
  rw [holdsList_noRet _ vkWordT_noRet] at hb
  replace hb := hb.2
  rw [holdsList_noRet _ vkFirstT_noRet] at hb
  replace hb := hb.2
  rw [holdsList_noRet _ vkStepsT_noRet] at hb
  obtain ⟨-, hc⟩ := holdsList_mem vkStepsT_noRet hb.1
  have hF := fun s (hs : s < 24) ↦ List.all_eq_true.mp layerCall_facts s (List.mem_range.mpr hs)
  refine ⟨h7, h8, fun s hs ↦ ?_⟩
  induction s with
  | zero => simp [vkCurV]
  | succ s ih =>
    have ih := ih (by omega)
    have hcl := hc _ _ _ (layerCall_mem_steps (s := s) (by omega))
    have hf := hF s (by omega)
    simp only [Bool.and_eq_true, beq_iff_eq] at hf
    obtain ⟨⟨⟨⟨⟨hl14, h5⟩, h7'⟩, h8'⟩, -⟩, hname⟩ := hf
    rw [hname] at hcl
    have hfirst : (if s = 0 then 1 else 0) < 2 := by split <;> omega
    obtain ⟨ws, hws⟩ := layer_ret hfirst (y := τ - 4) (by omega) (hC _ _ _ hcl)
      (by rw [getD_map_V (by omega), h7']; exact h7) (by rw [getD_map_V (by omega), h8']; exact h8)
    have hrl := layerCall_rets (s := s) (by omega)
    rw [hrl] at hws
    have hlw : ws.length = 5 := by
      have := congrArg List.length hws
      simp only [List.length_map, List.length_range, List.length_append, List.length_singleton] at this
      omega
    have e := congrArg (·.getD 5 0) hws
    have hl : (((List.range 6).map fun j ↦ V.n (vkRetB s + j)).map σ).getD 5 0 = σ (.n (vkRetB s + 5)) := by
      simp
    have hsn : ∀ x : E, (ws ++ [x]).getD 5 0 = x := fun x ↦ by rw [← hlw]; exact getD_snoc
    rw [hl, hsn, getD_map_V (by omega), h5, ih, mul_assoc, ← pow_add] at e
    have hv : vkCurV (s + 1) = vkRetB s + 5 := by simp [vkCurV]
    rw [hv, e]
    congr 2
    ring

/-! ## Down from `verify_keccak` -/

/-- **`verify_keccak` calls a layer only at its steps' calls.** -/
theorem vk_lay_sites : Res.sitesB (fun f args _ ↦ (f != fn_idx% «keccak_layer__L0» && f != fn_idx% «keccak_layer__L1») ||
    (List.range 24).any fun s ↦ args == (layerCall s).2.2.1) vkT = true := by
  decide +kernel

theorem layer_not_loop : (fn% «keccak_layer__L0»).loop = false ∧ (fn% «keccak_layer__L1»).loop = false := by
  decide +kernel

/-- A callee's fourteen parameters, matched to a call's arguments. -/
theorem params14 {σ σ' : Val} {l : List V} (hl : l.length = 14)
    (h : ([.n 0, .n 1, .n 2, .n 3, .n 4, .n 5, .n 6, .n 7, .n 8, .n 9, .n 10, .n 11, .n 12, .n 13] : List V).map σ =
      l.map σ') : ∀ k < 14, σ (.n k) = σ' (l.getD k (.n 0)) := by
  intro k hk
  have e := congrArg (·.getD k 0) h
  rw [getD_map_V (by simp; omega), getD_map_V (by omega)] at e
  rw [← e]
  congr 1
  interval_cases k <;> rfl

variable {r : Ref}

/-- **A layer's cursor passes down from `verify_keccak`.** -/
theorem layQ_step (hr : r.Ok) :
    Res.KidStep coreProgram r.img.read B2C.H (honestInsts coreProgram B2C.fs B2C.H r.hdr r.T) LayQ := by
  intro I hI fI σI bufsI kidsI hIt fnI hfI es vs hw hh i c J hci hJS hk _ _ hname hval hph _
    f σ bufs kids hJt first hf hfL
  have hct : c.taken = true := by
    cases h : c.taken
    · obtain ⟨g', σ', h'⟩ := hph h
      rw [hJt] at h'; cases h'
    · rfl
  have hJv := hval hct
  rw [hJt] at hJv
  obtain ⟨fn, hfn, hpar, -⟩ := hJv
  have hcf : c.f = f := by rw [← hname, hJt]; rfl
  have hc : c ∈ calls es := List.mem_of_getElem? hci
  obtain ⟨fn', hfn', -, hp'⟩ := layer_fn hf
  rw [hfL] at hfn
  obtain rfl : fn = fn' := Option.some.inj (hfn.symm.trans hfn')
  -- the caller is `verify_keccak`
  have hmem : (layerName first, fn_idx% «verify_keccak») ∈ Res.termCallers := by
    interval_cases first <;> decide
  have hcal := List.all_eq_true.mp (Res.calls_sites (Res.termCallers_all fnI (List.mem_of_find?_eq_some hfI))
    hw c hc) _ hmem
  have hnI := Program.id_of_find? hfI
  rw [hcf, hfL] at hcal
  simp only [bne_self_eq_false, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hcal
  have hvk : fI = fn_idx% «verify_keccak» := by
    rcases hcal with h | ⟨h, hl⟩
    · rw [← hnI, h]
    · exfalso
      rw [hnI] at h
      subst h
      obtain ⟨fl, hfl, -, -⟩ := layer_fn hf
      obtain rfl : fnI = fl := Option.some.inj (hfI.symm.trans hfl)
      interval_cases first
      · rw [Option.some.inj (hfl.symm.trans find_layer265), layer_not_loop.1] at hl; cases hl
      · rw [Option.some.inj (hfl.symm.trans find_layer264), layer_not_loop.2] at hl; cases hl
  subst hvk
  obtain rfl : fnI = fn% «verify_keccak» := Option.some.inj (hfI.symm.trans find_vk)
  -- the step
  have hs := Res.calls_sites (show Res.sitesB _ (fn% «verify_keccak»).body = true by
    rw [vk_body]; exact vk_lay_sites) hw c hc
  rw [hcf, hfL] at hs
  have hs' : ∃ s < 24, c.args = (layerCall s).2.2.1 := by
    interval_cases first <;>
    · simp only [layerName, bne_self_eq_false, Bool.false_and, Bool.and_false, Bool.false_or,
        List.any_eq_true, List.mem_range, beq_iff_eq] at hs
      exact hs
  obtain ⟨s, hs24, hargs⟩ := hs'
  have hF := List.all_eq_true.mp layerCall_facts s (List.mem_range.mpr hs24)
  simp only [Bool.and_eq_true, beq_iff_eq] at hF
  obtain ⟨⟨⟨⟨⟨hl14, h5⟩, h7⟩, h8⟩, h13⟩, -⟩ := hF
  rw [hargs, hp'] at hpar
  have hk := params14 hl14 hpar
  -- `verify_keccak`'s cursors
  obtain ⟨p, τ, e5, e6, hτ9, hτ28, hroom⟩ := vkQ_all hr I hI σI bufsI kidsI hIt
  obtain ⟨args, rets, hv⟩ := inst_valid' hr hI hIt
  have hfs : ∀ f', 1 ≤ B2C.fs f' := Res.fs_pos
  obtain ⟨-, hb⟩ := Res.holds_of_valid hfs hv hfI
  obtain ⟨hsg, hrg, hcur⟩ := vk_curs (fun _ _ _ h ↦ Res.KidRel.rel h) hτ9 hτ28 e6 vk_body hb
  have hL : (s + 1) * (84 + 2 * (τ - 4)) ≤ 24 * (84 + 2 * (τ - 4)) := Nat.mul_le_mul_right _ (by omega)
  rw [Nat.succ_mul] at hL
  refine ⟨p + s * (84 + 2 * (τ - 4)), τ - 4, ?_, by omega, ?_, ?_, ?_⟩
  · rw [hk 5 (by decide), hk 13 (by decide), h5, h13, hcur s (by omega), e5, mul_assoc, ← pow_add]
  · rw [hk 7 (by decide), h7, hsg]
  · rw [hk 8 (by decide), h8, hrg]
  · unfold vkNeed at hroom
    omega

/-- **A layer's cursor at every honest instance.** -/
theorem layQ_all (hr : r.Ok) : ∀ J ∈ honestInsts coreProgram B2C.fs B2C.H r.hdr r.T, LayQ J := by
  refine insts_all hr (layQ_step hr) fun J hm ↦ ?_
  intro f σ bufs kids hJt first hf hfL
  have hn := hm _ _ _ _ hJt
  subst hn
  interval_cases first <;> exact absurd hfL (by decide)

end

end LeanVM.Guest.EndExec
