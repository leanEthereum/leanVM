/-
  Rv64mcFaithful.ProofF.Whir.StackedOpening.PA2

  **Part A2 of `verify_stacked_opening`** (labels 147 to 177): from the level's C2 cut, the allocation of `rounds`
  (`32 f` bytes, `f` the level's fold, at least `1`), its header at `0x290`, the rounds' frame words, and the jump to
  round 0's head (label 304, cut C3 at `j = 0`). On the allocation's failure the code halts, and the stop's disjunct
  `¬ Room` comes from the allocator's `none` (`a2_stop`), apart from the `Ok` path.

  ## Main results

  * `a2_budget`: the prefix's budget plus the allocation stays within `vsoP`.
  * `a2_stop`: an allocator failure at this site means `¬ Room` for the whole function.
  * `c3_of`: C3 at round 0 from the state after the stores.
  * `a2_proof`: `A2Goal`.
-/

import Rv64mcFaithful.ProofF.Whir.StackedOpening.Lemmas

namespace Rv64mc.ProofF.Whir.StackedOpening

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Heap Rv64mc.ProofF.Whir
open Rv64mc.ProofF.Alloc.AllocateFirstFit (AffSpecT)
open Rv64mc.ProofF.Auto (AllocAtS AllocNew AffNew AffErr allocFacts keepA_out)
open Rv64mc.GenF.Verifier.VerifyStackedOpening (Link tmpl)

/-- Every fold of a derived config is in `1 .. 6` (`Model.ladder_facts`). -/
theorem foldOf_mem {X : Ctx} {cfg : Model.WhirConfigRust} {ℓ : Nat} (h : LvOk X cfg ℓ) :
    1 ≤ foldOf cfg ℓ ∧ foldOf cfg ℓ ≤ 6 := by
  obtain ⟨hd, -, -, hl⟩ := h
  rw [Model.deriveConfigRust_eq] at hd
  obtain ⟨ls, hls, rfl⟩ := Option.map_eq_some_iff.1 hd
  obtain ⟨-, -, -, hall, -⟩ := Model.ladder_facts hls
  simp only [Model.configOf, List.length_map] at hl
  have := hall _ (List.getElem_mem hl)
  simp only [foldOf, Model.configOf, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hl,
    Option.map_some, Option.getD_some]
  exact ⟨this.2.2.1, this.2.2.2⟩

/-- The levels of a derived config are at most its folds' sum, which is at most `logN`, at most `30`
(`Model.ladder_facts`): every count of alphas or glued claims is small, so `collectCap`'s side conditions and the
word-to-`Nat` readings of `|alphas|` and `|glued|` hold. -/
theorem foldsSum_le {X : Ctx} {cfg : Model.WhirConfigRust} {ℓ : Nat} (h : LvOk X cfg ℓ) :
    cfg.folds.length ≤ cfg.folds.sum ∧ cfg.folds.sum ≤ X.logN ∧ X.logN ≤ 30 := by
  obtain ⟨hd, -⟩ := h
  rw [Model.deriveConfigRust_eq] at hd
  obtain ⟨ls, hls, rfl⟩ := Option.map_eq_some_iff.1 hd
  obtain ⟨h30, -, -, hall, hs⟩ := Model.ladder_facts hls
  refine ⟨List.length_le_sum_of_one_le _ fun i hi => ?_, hs, h30⟩
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hi
  exact (hall l hl).2.2.1

/-- The ladder's pairs from level `ℓ`: level `ℓ`'s, then the rest. -/
theorem drop_pairs {cfg : Model.WhirConfigRust} {ℓ : Nat} (hr : cfg.logInvRates.length = cfg.folds.length)
    (hl : ℓ < cfg.folds.length) :
    (pairsOf cfg).drop ℓ = (foldOf cfg ℓ, rateOf cfg ℓ) :: (pairsOf cfg).drop (ℓ + 1) := by
  unfold pairsOf
  rw [List.drop_eq_getElem_cons (by simp [hr, hl])]
  simp [foldOf, rateOf, List.getD_eq_getElem?_getD, hl, hr]

/-- **The level's rest is its round 0's** (`whirLevels_cons`). -/
theorem rest_round0 {X : Ctx} {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat} {s : Model.WhirLocals}
    {t' : Model.TState} (hOk : LvOk X cfg ℓ) (h : Rest X (levelRest X cfg sc ℓ s) t') :
    Rest X (roundsRestOf X cfg sc ℓ s 0 s.claim s.alphas []) t' := by
  obtain ⟨-, hr, -, hl⟩ := hOk
  unfold Rest levelRest at h
  unfold roundsRestOf
  rw [drop_pairs hr hl, whirLevels_cons] at h
  simpa [Rest] using h

/-- `levelFail` at the level's head is its rounds' panic from round `0` (`BoolVerdict` only). -/
theorem prest_round0 {X : Ctx} {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat} {s : Model.WhirLocals}
    {t' : Model.TState} (hOk : LvOk X cfg ℓ) (h : PRest X (levelFail X cfg sc ℓ s) t') :
    PRest X (roundsFailOf X cfg sc ℓ s 0 s.claim s.alphas []) t' := by
  obtain ⟨-, hr, -, hl⟩ := hOk
  unfold PRest levelFail at h
  rw [drop_pairs hr hl] at h
  unfold PRest roundsFailOf nextOf levelFail
  rw [Nat.sub_zero]
  exact h

/-! ## The budget at the allocation (`BoolVerdict` only) -/

theorem aBefore_succ {cfg : Model.WhirConfigRust} {k : Nat} (hk : k < cfg.folds.length) :
    aBefore cfg (k + 1) = aBefore cfg k + foldOf cfg k := by
  unfold aBefore foldOf
  rw [List.take_add_one, List.sum_append, List.getElem?_eq_getElem hk, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hk]
  simp

theorem prevOf_succ (logN : Nat) (cfg : Model.WhirConfigRust) (k : Nat) :
    prevOf logN cfg (k + 1) = prevOf logN cfg k ++ [(muOf logN cfg k, cfg.queries.getD k 0)] := by
  simp [prevOf, List.range_succ]

/-- A non-final level's step of `levelsP`: its term, then the next level's. -/
theorem levelsP_step {logN : Nat} {cfg : Model.WhirConfigRust} {cs : List (Model.StackWeightRust × E)} {k : Nat}
    (hr : cfg.logInvRates.length = cfg.folds.length) (hk : k + 1 < cfg.folds.length) :
    levelsP logN cfg cs ((pairsOf cfg).drop k) k (aBefore cfg k) (prevOf logN cfg k) =
      levelP logN cfg cs k +
        levelsP logN cfg cs ((pairsOf cfg).drop (k + 1)) (k + 1) (aBefore cfg (k + 1)) (prevOf logN cfg (k + 1)) := by
  rw [drop_pairs hr (by omega), aBefore_succ (by omega), prevOf_succ]
  simp only [levelsP, levelP, show k ≠ cfg.folds.length - 1 by omega, ↓reduceIte]
  rfl

/-- The earlier levels' terms and the levels' peak from level `k` make the whole levels' peak. -/
theorem prefix_levels {logN : Nat} {cfg : Model.WhirConfigRust} {cs : List (Model.StackWeightRust × E)}
    (hr : cfg.logInvRates.length = cfg.folds.length) :
    ∀ k, k < cfg.folds.length →
      ((List.range k).map (levelP logN cfg cs)).sum +
          levelsP logN cfg cs ((pairsOf cfg).drop k) k (aBefore cfg k) (prevOf logN cfg k) =
        levelsP logN cfg cs (pairsOf cfg) 0 0 []
  | 0, _ => by simp [aBefore, prevOf]
  | k + 1, hk => by
    rw [← prefix_levels hr k (by omega), levelsP_step hr hk, List.range_succ, List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    omega

/-- The capacities of a shorter growth are a sublist of a longer one's. -/
theorem collectCaps_sublist {n m : Nat} (h : n ≤ m) : (collectCaps n).Sublist (collectCaps m) := by
  unfold collectCaps
  by_cases hn : n = 0
  · simp [hn]
  · simp only [hn, show m ≠ 0 by omega, ↓reduceIte]
    exact (List.monotone_filter_right _ fun j hj => by
      simp only [decide_eq_true_eq] at hj ⊢; exact hj.imp_right fun h' => lt_of_lt_of_le h' h).map _

theorem collectP_mono {n m : Nat} (h : n ≤ m) : collectP n ≤ collectP m :=
  ((collectCaps_sublist h).map _).sum_le_sum fun _ _ => Nat.zero_le _

theorem growGluedP_mono {n m : Nat} (h : n ≤ m) : growGluedP n ≤ growGluedP m :=
  ((collectCaps_sublist h).map _).sum_le_sum fun _ _ => Nat.zero_le _

theorem aBefore_le_sum (cfg : Model.WhirConfigRust) (ℓ : Nat) : aBefore cfg ℓ ≤ cfg.folds.sum :=
  (List.take_sublist _ _).sum_le_sum fun _ _ => Nat.zero_le _

/-- **The growth spent so far is within `vsoP`'s growth constants.** -/
theorem grownP_le {cfg : Model.WhirConfigRust} {na ng : Nat} (hna : na ≤ cfg.folds.sum)
    (hng : ng ≤ 2 * (cfg.folds.length - 1)) :
    grownP na ng ≤ collectP cfg.folds.sum + growGluedP (2 * (cfg.folds.length - 1)) :=
  Nat.add_le_add (collectP_mono hna) (growGluedP_mono hng)

/-- **The budget covers the allocation**: `prefixP`, the growth so far and `rounds`' buffer are within `vsoP`. -/
theorem a2_budget {X : Ctx} {cfg : Model.WhirConfigRust} {ℓ na ng : Nat} (hOk : LvOk X cfg ℓ)
    (hna : na ≤ cfg.folds.sum) (hng : ng ≤ 2 * (cfg.folds.length - 1)) :
    prefixP X.logN cfg X.cs ℓ + grownP na ng + allocP (GenF.Layouts.FoldRound.byteSize * foldOf cfg ℓ) ≤
      vsoP X.logN X.rate X.cs := by
  have hgr := grownP_le hna hng
  obtain ⟨hd, hr, -, hl⟩ := hOk
  have hp := prefix_levels (logN := X.logN) (cs := X.cs) hr ℓ hl
  have hge : allocP (GenF.Layouts.FoldRound.byteSize * foldOf cfg ℓ) ≤
      levelsP X.logN cfg X.cs ((pairsOf cfg).drop ℓ) ℓ (aBefore cfg ℓ) (prevOf X.logN cfg ℓ) := by
    rw [drop_pairs hr hl]
    simp only [levelsP]
    split_ifs
    · simp only [finalP, commonP]; omega
    · simp only [nonFinalP, commonP]; omega
  simp only [vsoP, prefixP, baseP, hd, pairsOf] at hp hge ⊢
  linarith

/-- **`rounds`' allocation failed: no room for `vsoP`** (the stop's disjunct, `BoolVerdict` only). -/
theorem a2_stop {X : Ctx} {cfg : Model.WhirConfigRust} {ℓ na ng : Nat} {g : LHeap} {lv : List Hole}
    (hOk : LvOk X cfg ℓ) (hna : na ≤ cfg.folds.sum) (hng : ng ≤ 2 * (cfg.folds.length - 1))
    (hg : GhostOk X.env.alloc g lv) (hhi : g.list.hi ≤ X.τ + (prefixP X.logN cfg X.cs ℓ + grownP na ng))
    (hn : galloc g (GenF.Layouts.FoldRound.byteSize * foldOf cfg ℓ) 8 = none) :
    ¬ Room X.env.alloc X.τ (vsoP X.logN X.rate X.cs) := by
  intro hR
  refine galloc_none_not_room hg hhi ⟨1, rfl⟩ hn ?_
  have hb := a2_budget hOk hna hng
  have hf := foldOf_mem hOk
  unfold Room at hR ⊢
  simp only [allocP, GenF.Layouts.FoldRound.byteSize, show 32 * foldOf cfg ℓ ≠ 0 by omega, ↓reduceIte] at hb
  simp only [GenF.Layouts.FoldRound.byteSize]
  omega

/-! ## Round 0's head -/

/-- The frame slots the part writes: the rounds' frame, the allocation's result, `rounds`' header, `0x178`. -/
def a2Slots : List Nat := [0x78, 0x80, 0xa8, 0xc0, 0xc8, 0x178, 0x220, 0x228, 0x230, 0x290, 0x298, 0x2a0]

theorem ofNat_ne {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : a ≠ b) :
    BitVec.ofNat 64 a ≠ BitVec.ofNat 64 b := fun e => h (by
  have := congrArg BitVec.toNat e
  rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this)

theorem sm_off {M : MachineState} {t v : Word} {c d : Nat} (hc : c < 2 ^ 64) (hd : d < 2 ^ 64) (h : c ≠ d) :
    (M.setMem (t + BitVec.ofNat 64 d) v).getMem (t + BitVec.ofNat 64 c) = M.getMem (t + BitVec.ofNat 64 c) :=
  MachineState.getMem_setMem_ne fun he => ofNat_ne hc hd h ((BitVec.add_right_inj t).1 he)

/-- **What the allocator's call kept of the frame**: every slot but the result's three words. -/
theorem m1_slot {env : EnvH} {lv : List Hole} {sp : Word} {m1 Mp : MachineState}
    (hlim : env.stackLimit.toNat ≤ sp.toNat) (hs : sp.toNat + 0x380 < 2 ^ 64)
    (h1 : env.alloc.heap + env.alloc.statSize ≤ env.stackLimit.toNat) (h3 : env.alloc.top ≤ env.stackLimit.toNat)
    (h : ∀ a, ¬(StepW env lv sp a ∨ a = sp + 544#64 ∨ a = sp + 544#64 + 8 ∨ a = sp + 544#64 + 16) →
      m1.getMem a = Mp.getMem a)
    {o : Nat} (ho : o + 8 ≤ 0x380) (h544 : o ≠ 544) (h552 : o ≠ 552) (h560 : o ≠ 560) :
    m1.getMem (sp + BitVec.ofNat 64 o) = Mp.getMem (sp + BitVec.ofNat 64 o) := by
  have e : ∀ k, k < 0x380 → (sp + BitVec.ofNat 64 k).toNat = sp.toNat + k := fun k hk => toNat_add_ofNat (by omega)
  have eo := e o (by omega)
  have e5 := e 544 (by omega)
  refine h _ fun hw => ?_
  rcases hw with hw | hw | hw | hw
  · unfold StepW MayWriteH at hw
    rcases hw with h | h | h | ⟨h, h', -⟩ <;> omega
  · have := congrArg BitVec.toNat hw; omega
  · rw [BitVec.add_assoc, show (544#64 + 8 : Word) = BitVec.ofNat 64 552 by decide] at hw
    have := congrArg BitVec.toNat hw; rw [eo, e 552 (by omega)] at this; omega
  · rw [BitVec.add_assoc, show (544#64 + 16 : Word) = BitVec.ofNat 64 560 by decide] at hw
    have := congrArg BitVec.toNat hw; rw [eo, e 560 (by omega)] at this; omega

/-- **C3 at round 0 from the state after the stores**: the level's frame, locals and transcript kept
(`lvParts_keep`), `rounds`' block added to the function's own (`hp_alloc`), its header, the rounds' frame, the
registers, the rest (`rest_round0`). -/
theorem c3_of {X : Ctx} {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat} {s : Model.WhirLocals}
    {t' : Model.TState} {r r' : Reg → Word} {M M2 : MachineState} {bV bS bR bF bA bG lv : List Hole} {g g' : LHeap}
    {q : Nat} (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat) (hae : X.env.alloc = AllocEnv.image)
    (hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m) (hOk : LvOk X cfg ℓ)
    (hG : ∀ g ∈ s.glued, GluedFits X cfg ℓ s.alphas g) (hV : VFr X cfg sc r M bV bS bR bF)
    (hLc : LcAt X M ℓ s.alphas s.glued s.currentRoot bA bG) (hTr : Tr X M t')
    (hAt : AllocAt X.env.alloc M g lv) (hperm : lv.Perm (bV ++ bS ++ bR ++ bF ++ bA ++ bG ++ [] ++ X.live))
    (hfr : ∀ b ∈ bV ++ bS ++ bR ++ bF ++ bA ++ bG ++ [], b ∉ X.live)
    (hN : AllocNew X.env g lv (X.τ + (prefixP X.logN cfg X.cs ℓ + grownP s.alphas.length s.glued.length))
      (32 * foldOf cfg ℓ) 8 q g' M2)
    (hk : FrameW (StepW X.env lv (X.regs .x2)) M M2)
    (hslot : ∀ o, o + 8 ≤ 0x380 → o ∉ a2Slots → M2.getMem (X.at_ o) = M.getMem (X.at_ o)) (hc : M2.code = M.code)
    (w78 : M2.getMem (X.at_ 0x78) = 0x7ffffffffffffff8#64)
    (w80 : M2.getMem (X.at_ 0x80) = BitVec.ofNat 64 cfg.folds.length)
    (wc0 : M2.getMem (X.at_ 0xc0) = BitVec.ofNat 64 (ℓ + 1))
    (wa8 : M2.getMem (X.at_ 0xa8) = BitVec.ofNat 64 (rateOf cfg ℓ))
    (wc8 : M2.getMem (X.at_ 0xc8) = BitVec.ofNat 64 (foldOf cfg ℓ))
    (w290 : M2.getMem (X.at_ 0x290) = BitVec.ofNat 64 (foldOf cfg ℓ))
    (w298 : M2.getMem (X.at_ 0x298) = BitVec.ofNat 64 q) (w178 : M2.getMem (X.at_ 0x178) = BitVec.ofNat 64 q)
    (w2a0 : M2.getMem (X.at_ 0x2a0) = 0#64) (r2 : r' .x2 = X.sp) (hKp : Kp X r') (hER : EReg r' .x22 .x20 s.claim)
    (r27 : r' .x27 = BitVec.ofNat 64 (foldOf cfg ℓ)) (hAl : s.alphas.length = aBefore cfg ℓ)
    (hGl : s.glued.length = 2 * ℓ) (hRest : Rest X (levelRest X cfg sc ℓ s) t' ∧ PRest X (levelFail X cfg sc ℓ s) t') :
    C3At X cfg sc ℓ s 0 s.claim s.alphas [] t' r' M2 := by
  have hf := foldOf_mem hOk
  have hkey : ∀ o ∈ lvSlots, o + 8 ≤ 0x380 ∧ o ∉ a2Slots := by decide
  have hsl : ∀ o ∈ lvSlots, M2.getMem (X.at_ o) = M.getMem (X.at_ o) := fun o ho =>
    hslot o (hkey o ho).1 (hkey o ho).2
  have hsub : ∀ b ∈ bV ++ bS ++ bR ++ bF ++ bA ++ bG ++ X.live, b ∈ lv := fun b hb =>
    hperm.symm.subset (by simpa using hb)
  obtain ⟨hV', hLc', hTr'⟩ := lvParts_keep hlo hae hP hAt hsub hV hLc hTr hk hsl r2 hc
  have hHp := hp_alloc hperm hfr hN
  have hq := hN.hi
  have h8 := le_alignSize (32 * foldOf cfg ℓ)
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, i12⟩ := imgFacts hae
  have hq64 : q < 2 ^ 64 := by omega
  refine ⟨by omega, ⟨[⟨q, alignSize (32 * foldOf cfg ℓ)⟩],
    ⟨hOk, hG, bV, bS, bR, bF, bA, bG, hV', hLc', ?_, hTr'⟩,
    ⟨⟨foldOf cfg ℓ, BitVec.ofNat 64 q, [⟨q, alignSize (32 * foldOf cfg ℓ)⟩], [], ?_, ?_, ?_, by simp, by omega,
      ?_, ?_, rfl, fun k hk => absurd hk (by simp), by simp⟩, w290⟩⟩, rfl,
    ⟨⟨w78, by rw [w80, hOk.2.2.1], wc0⟩, wa8, wc8⟩, hKp, hER, by simpa using r27, w178.trans w298.symm,
    by simpa using hAl, hGl,
    ⟨rest_round0 hOk hRest.1, prest_round0 hOk hRest.2⟩⟩
  · have e : roundP X cfg ℓ 0 + grownP s.alphas.length s.glued.length =
        prefixP X.logN cfg X.cs ℓ + grownP s.alphas.length s.glued.length + alignSize (32 * foldOf cfg ℓ) := by
      simp only [roundP, allocP, GenF.Layouts.FoldRound.byteSize, show 32 * foldOf cfg ℓ ≠ 0 by omega, ↓reduceIte,
        Nat.zero_mul, Nat.add_zero]
      omega
    rw [Nat.add_zero, e]
    simpa using hHp
  · rw [X.at_add]; simpa using w290
  · rw [X.at_add]; exact w298
  · rw [X.at_add]; exact w2a0
  · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hq64]; simp only [GenF.Layouts.FoldRound.byteSize]; omega
  · refine .inr ⟨by simp only [GenF.Layouts.FoldRound.byteSize]; omega, _, rfl, ?_, rfl⟩
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hq64]

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {n need : Nat}

set_option rv_sym.heap true in
theorem a2_proof : A2Goal env p i L n need := by
  intro X Q ret top rest cfg sc ℓ s ⟨hXe, F, hE, hS⟩ k3 t' r M hC
  obtain ⟨⟨hOk, hG, bV, bS, bR, bF, bA, bG, hV, hLc, ⟨g, lv, hAt, hperm, hfr, hhi⟩, hTr⟩, hCf1, ⟨k23, k24, k25⟩,
    ⟨e22, e20⟩, e27, e16, e10, e13, e14, e9, hAl, hGl, hRest⟩ := hC
  have hFr := hV.1
  have hp := F.hp
  have hL := F.hL
  have hae := F.hae
  have hW := F.win
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  have hroom := F.room
  have hal := F.al
  have hx2 : X.regs .x2 = top := hE.1.1.2
  rw [hXe] at hAt k23
  have hcode : M.code = X.m.code := hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hSt : env.Static M := hXe ▸ hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hWM : WindowsH env top M := hW.after hcode
  have hsp : X.sp.toNat = top.toNat - 896 := by
    unfold Ctx.sp; rw [hx2]; exact toNat_neg (k := 896) rfl (by omega)
  have h2 : r .x2 = X.sp := hFr.1
  have hA8 : (BitVec.ofNat 64 env.alloc.heap).toNat = env.alloc.heap := by
    rw [hae]; rfl
  have ha := F.hA.site hae (g := g) (lv := lv) hhi hA8
  have hH := F.hH
  have hAS := AllocAtS.intro hAt
  have hS' : ∀ fr st r' m', r' .x10 = 2 ∧ (¬ Room X.env.alloc X.τ (vsoP X.logN X.rate X.cs) ∨
      vsoFail X.t X.d X.cs X.regs) → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩ := hS
  obtain ⟨af1, af2, af3, af4⟩ := allocFacts env hWM
  have hR := And.intro h2 (And.intro k23 (And.intro k24 (And.intro k25 (And.intro e22 (And.intro e20
    (And.intro e27 (And.intro e16 (And.intro e10 (And.intro e13 (And.intro e14 e9))))))))))
  unfold AtV
  rv_introT hR
  have hf := foldOf_mem hOk
  have h32 : (BitVec.ofNat 64 (GenF.Layouts.FoldRound.byteSize * foldOf cfg ℓ)).toNat = 32 * foldOf cfg ℓ := by
    simp only [GenF.Layouts.FoldRound.byteSize]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have h8 : (8#64 : Word).toNat = 8 := rfl
  have hsp' : X.sp.toNat + 0x380 = top.toNat := by omega
  have e : ∀ k, k < 0x380 → (X.sp + BitVec.ofNat 64 k).toNat = X.sp.toNat + k := fun k hk =>
    toNat_add_ofNat (by omega)
  have hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m := hE.1.2.2.2.1.1.2
  have m1s := fun {m1 : MachineState} {Mp : MachineState} h {o : Nat} (ho : o + 8 ≤ 0x380) h544 h552 h560 =>
    m1_slot (m1 := m1) (Mp := Mp) (lv := lv) (o := o) (sp := X.sp) (env := env) (by omega) (by omega) af1 af3 h ho
      h544 h552 h560
  rv_symTH hp stop [608] with [hL] using [ha, hH]
  · exact absurd (congrArg BitVec.toNat hc_1) (by rw [h32]; simp; omega)
  · exact absurd (congrArg BitVec.toNat hc_1) (by rw [h32]; simp; omega)
  · -- the allocation returned
    rw [h32, h8] at hret1_16
    have e544 := e 544 (by omega)
    have e552 : (X.sp + 552#64).toNat = (X.sp + 544#64).toNat + 8 := by rw [e 552 (by omega), e544]
    have e560 : (X.sp + 560#64).toNat = (X.sp + 544#64).toNat + 16 := by rw [e 560 (by omega), e544]
    obtain ⟨q, g', hN⟩ := AffNew.of_ne hret1_16 e552 hc_2
    have hD := hN.done (X.sp + 560#64) e560
    have hq := hD.hi
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, i12⟩ := imgFacts hae
    have hq64 : q < 2 ^ 64 := by have := le_alignSize (32 * foldOf cfg ℓ); omega
    have hQ : m1.getMem (X.sp + 544#64) = BitVec.ofNat 64 q :=
      BitVec.eq_of_toNat_eq (by rw [hN.ptr _ rfl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hq64])
    have hm1 : ∀ o, o + 8 ≤ 0x380 → o ≠ 544 → o ≠ 552 → o ≠ 560 →
        m1.getMem (X.sp + BitVec.ofNat 64 o) = (((M.setMem (X.sp + 192#64) (BitVec.ofNat 64 (ℓ + 1))).setMem
          (X.sp + 200#64) (BitVec.ofNat 64 (foldOf cfg ℓ))).setMem (X.sp + 168#64)
            (BitVec.ofNat 64 (rateOf cfg ℓ))).getMem (X.sp + BitVec.ofNat 64 o) :=
      fun o ho a b c => m1s hret1_14 ho a b c
    have w200 : m1.getMem (X.sp + 200#64) = BitVec.ofNat 64 (foldOf cfg ℓ) := by
      rw [hm1 200 (by omega) (by omega) (by omega) (by omega), sm_off (by omega) (by omega) (by omega),
        MachineState.getMem_setMem_eq]
    have nA : ∀ o, o < 0x380 → X.sp + BitVec.ofNat 64 o ≠ BitVec.ofNat 64 env.alloc.heap := fun o ho h => by
      have := congrArg BitVec.toNat h; rw [e o ho, hA8] at this; omega
    have hAk : ∀ o v (M' : MachineState), o < 0x380 →
        (M'.setMem (BitVec.ofNat 64 env.alloc.heap) v).getMem (X.sp + BitVec.ofNat 64 o) =
          M'.getMem (X.sp + BitVec.ofNat 64 o) := fun o _ _ ho => MachineState.getMem_setMem_ne (nA o ho)
    have hst : ∀ o, o < 0x380 → StepW env lv top (X.sp + BitVec.ofNat 64 o) := fun o ho =>
      StepW.stack (by rw [e o ho]; omega) (by rw [e o ho]; omega)
    have hk : FrameW (StepW env lv top) M m1 := by
      refine FrameW.trans ((((FrameW.refl _ M).setMem (hst 192 (by omega))).setMem (hst 200 (by omega))).setMem
        (hst 168 (by omega))) hret1_14 fun a h => ?_
      rcases h with h | rfl | rfl | rfl
      · exact h.mono (fun b hb => hb) (by omega)
      · exact hst 544 (by omega)
      · rw [BitVec.add_assoc]; exact hst 552 (by omega)
      · rw [BitVec.add_assoc]; exact hst 560 (by omega)
    refine k3 t' _ _ (c3_of (q := q) (g' := g') (by rw [hXe, hx2]; omega) (by rw [hXe]; exact hae) hP hOk hG hV hLc
      hTr (by rw [hXe]; exact hAt) hperm hfr ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      hAl hGl hRest)
    · rw [hXe]
      refine hD.keep (W := fun a => env.stackLimit.toNat ≤ a.toNat) ?_ fun a ha => keepA_out hD.mem.1 ?_
      · refine (((((((FrameW.refl _ _).setMem ?_).setMem ?_).setMem ?_).setMem ?_).setMem ?_).setMem ?_) <;>
          simp only [e 120 (by omega), e 656 (by omega), e 376 (by omega), e 664 (by omega), e 672 (by omega),
            e 128 (by omega)] <;> omega
      · exact ⟨.inr (by omega), .inr (by omega)⟩
    · rw [hXe, hx2]
      refine ((((((((hk.setMem (StepW.static (by omega) (by omega))).setMem (hst 120 (by omega))).setMem
        (hst 656 (by omega))).setMem (hst 376 (by omega))).setMem (hst 664 (by omega))).setMem
        (hst 672 (by omega))).setMem (hst 128 (by omega))))
    · intro o ho hno
      simp only [a2Slots, List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      obtain ⟨n78, n80, na8, nc0, nc8, n178, n220, n228, n230, n290, n298, n2a0⟩ := hno
      simp only [Ctx.at_]
      rw [sm_off (by omega) (by omega) (by omega), sm_off (by omega) (by omega) (by omega),
        sm_off (by omega) (by omega) (by omega), sm_off (by omega) (by omega) (by omega),
        sm_off (by omega) (by omega) (by omega), sm_off (by omega) (by omega) (by omega),
        MachineState.getMem_setMem_ne (nA o (by omega)), hm1 o ho n220 n228 n230,
        sm_off (by omega) (by omega) (by omega), sm_off (by omega) (by omega) (by omega),
        sm_off (by omega) (by omega) (by omega)]
    · simp only [MachineState.code_setMem]; rw [hret1_17]; simp only [MachineState.code_setMem]
    · simp only [Ctx.at_]
      rw [sm_off (by omega) (by omega) (by omega), sm_off (by omega) (by omega) (by omega),
        sm_off (by omega) (by omega) (by omega), sm_off (by omega) (by omega) (by omega),
        sm_off (by omega) (by omega) (by omega), MachineState.getMem_setMem_eq]
    · simp only [Ctx.at_]; rw [MachineState.getMem_setMem_eq]
    rotate_left 7
    · rfl
    · rw [Kp, hXe]; exact ⟨rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
    · exact w200
    all_goals
      simp only [Ctx.at_]
      simp (disch := omega) only [sm_off, hAk, hm1, MachineState.getMem_setMem_eq, hQ]
  · have w200 := m1s hret1_14 (o := 200) (by omega) (by omega) (by omega) (by omega)
    rw [sm_off (by omega) (by omega) (by omega), MachineState.getMem_setMem_eq, hc] at w200
    exact absurd (congrArg BitVec.toNat w200) (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; simp; omega)
  · -- the allocation failed: `halt`
    rw [h32, h8] at hret1_16
    have e544 := e 544 (by omega)
    have hn := AffErr.of_eq hret1_16 (w := X.sp + 552#64) (by rw [e 552 (by omega), e544]) hc
    exact .inl (a2_stop hOk (hAl ▸ aBefore_le_sum cfg ℓ) (by have := hOk.2.2.2; omega) (by rw [hXe]; exact hAt.1)
      hhi hn)

end Rv64mc.ProofF.Whir.StackedOpening

/-- info: 'Rv64mc.ProofF.Whir.StackedOpening.a2_proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Whir.StackedOpening.a2_proof
