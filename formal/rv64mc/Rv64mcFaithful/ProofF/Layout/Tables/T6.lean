/-
  Rv64mcFaithful.ProofF.Layout.Tables.T6

  **T6 of `tables`** (`GT6`, labels 369 to 409): cell `c` of side `s`'s two limbs. The cell's lane pairs are read
  from the lane tables, the `limb` closure's environment (`&&lanes`, `&flag`, `&missing`) is stored at `sp + 0x90`,
  closure 3 is called on the even lanes into `sp + 0xf0` and on the odd lanes into `sp + 0x538` (`closure3_call`),
  the two results are moved into the cell's `values` at `sp + 0x508` and `sp + 0x520`, and the count is set in
  `s10`, from `HC` to `CV`.

  ## Main definitions

  * `T6.CK`: the cell's facts every state keeps from `HC`; `T6.Env`: the closure's environment; `T6.RK`: the
    registers kept
  * `T6.ch0`, `T6.ch1`: the two calls' charges
  * `T6.S1`, `T6.S2`: the states after each call

  ## Main results

  * in `T6`: `lane_addr`, `optReg_of`, `limbEnv`, `kpO_sw`, `CK.keep`, `Env.keep`, `RK.abi`, `tail1`, `tail2`,
    `seg1`, `seg2`, `seg3`
  * `gT6`
-/

import Rv64mcFaithful.ProofF.Layout.Tables.CallCl
import Rv64mcFaithful.ProofF.Shared.Lemmas.Exec
import Rv64mc.TacticH.SymTH

namespace Rv64mc.ProofF.Layout.Tables

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier Rv64mc.Model
open Rv64mc.GenF.Verifier.Layout.Tables (Link tmpl)

namespace T6

/-- **The cell's facts kept from `HC`**: the cell's `Flushes`, the side's slots, the lane tables, the later sides'
tuples. -/
def CK (V : Ent) (s c : Nat) (bF : List Hole) (M : MachineState) : Prop :=
  s < 2 ∧ c < keccakCellsRust ∧ FlushesAtH M (sl V.sp 0x4c0) (kfCell s c) bF ∧ SideSlots V.sp M s ∧
    LaneTabs V.sp M ∧ ∀ t, s < t → t < 2 → SideTup V.sp M t

/-- **The `limb` closure's environment** at `sp + 0x90`: pointers to `&lanes` (`sp + 0x30`), `flag`, `missing`. -/
def Env (V : Ent) (M : MachineState) : Prop :=
  M.getMem (sl V.sp 0x90) = sl V.sp 0x30 ∧ M.getMem (sl V.sp 0x98) = sl V.sp 0x580 ∧
    M.getMem (sl V.sp 0xa0) = sl V.sp 0x60

/-- **The registers kept**: the loop's, the cell in `s3`, its lane pairs' addresses in `s4`, `s5`. -/
def RK (V : Ent) (c : Nat) (r : Reg → Word) : Prop :=
  LoopRegs V.sp r ∧ r .x19 = BitVec.ofNat 64 c ∧ r .x20 = sl V.sp (0x120 + 32 * c) ∧
    r .x21 = sl V.sp (0x2c0 + 32 * c)

/-- The first call's charge, closure 3 on the even lanes. -/
def ch0 (s c : Nat) : Nat := closure3P (limbLane s c 0 false) (limbLane s c 0 true)

/-- The second call's charge, closure 3 on the odd lanes. -/
def ch1 (s c : Nat) : Nat := closure3P (limbLane s c 1 false) (limbLane s c 1 true)

/-- **After the first call** (label 388): the first limb at `sp + 0xf0`. -/
def S1 (V : Ent) (D s c : Nat) (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  ∃ bF b0, Base V.env V.sp V.R0 V.m0 V.live V.τ (D + ch0 s c) (bF ++ b0) r M g lv ∧ CK V s c bF M ∧ Env V M ∧
    RK V c r ∧ FormAtH M (sl V.sp 0xf0) ((kLimbs s c).getD 0 {}) b0

/-- **After the second call** (label 396): the second limb at `sp + 0x538`. -/
def S2 (V : Ent) (D s c : Nat) (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  ∃ bF b0 b1, Base V.env V.sp V.R0 V.m0 V.live V.τ (D + ch0 s c + ch1 s c) (bF ++ b0 ++ b1) r M g lv ∧
    CK V s c bF M ∧ RK V c r ∧ FormAtH M (sl V.sp 0xf0) ((kLimbs s c).getD 0 {}) b0 ∧
    FormAtH M (sl V.sp 0x538) ((kLimbs s c).getD 1 {}) b1

variable {V : Ent} {L : Link} {need : Nat}

/-- **A lane pair's address**: `s3 << 5` past a table's base. -/
theorem lane_addr {c : Nat} (hc : c < keccakCellsRust) (sp : Word) (o : Nat) :
    sp + BitVec.ofNat 64 o + BitVec.ofNat 64 c <<< 5 = sl sp (o + 32 * c) := by
  have h : BitVec.ofNat 64 c <<< 5 = BitVec.ofNat 64 (32 * c) := by
    simp only [keccakCellsRust] at hc; interval_cases c <;> rfl
  rw [h]; exact addN _ _ _

/-- **An `Option<usize>` loaded into two registers.** -/
theorem optReg_of {M : MachineState} {a : Word} {v : Option Nat} (h : OptUsizeAtH M a v) :
    OptRegH (M.getMem a) (M.getMem (a + 8#64)) v := by
  cases v <;> exact h

theorem cl1_le {b : Bool} {c x : Nat} (h : (keccakCellLanesRust b c).1 = some x) : x ≤ 2 * c + 16 := by
  unfold keccakCellLanesRust at h; split_ifs at h <;> simp at h <;> omega

theorem cl2_le {b : Bool} {c x : Nat} (h : (keccakCellLanesRust b c).2 = some x) : x ≤ 2 * c + 16 := by
  unfold keccakCellLanesRust at h; split_ifs at h <;> simp at h <;> omega

/-- **Side `s`'s tuple's bounds.** -/
theorem kSide_lt {s : Nat} (hs : s < 2) :
    (kSide s).2.1 ≤ 40 ∧ (kSide s).2.2.1 < 2 ^ 64 ∧ ∀ x, (kSide s).2.2.2 = some x → x < 2 ^ 64 := by
  obtain rfl | rfl : s = 0 ∨ s = 1 := by omega
  · refine ⟨by decide, by decide, fun x hx => ?_⟩
    simp [kSide] at hx; rw [← hx]; decide
  · refine ⟨by decide, by decide, fun x hx => ?_⟩
    simp [kSide] at hx

/-- **The closure's environment** from `Env` and the side's slots. -/
theorem limbEnv (hO : Ok V L need) {M : MachineState} {lv : List Hole} {s : Nat} (hE : Env V M)
    (hSS : SideSlots V.sp M s) :
    LimbEnvH lv [] V.sp M (sl V.sp 0x90) (kSide s).2.1 (kSide s).2.2.1 (kSide s).2.2.2 := by
  obtain ⟨e0, e8, e16⟩ := hE
  obtain ⟨-, -, -, a30, a568, a580, a60⟩ := hSS
  have hfr := hO.fr
  have hal := hO.fx.al
  rw [sp_add] at hal
  have hH : ∀ o n, o + n ≤ 0x600 → o % 8 = 0 → 0 < n → HdrH lv [] V.sp (sl V.sp o).toNat n :=
    fun o n h1 h2 h3 => by rw [sl_toNat hO (by omega)]; exact ⟨by omega, .inl ⟨by omega, by omega⟩⟩
  have q8 : sl V.sp 0x90 + 8#64 = sl V.sp 0x98 := sl_add8 _ _
  have q16 : sl V.sp 0x90 + 16#64 = sl V.sp 0xa0 := addN _ _ _
  refine ⟨hH _ _ (by decide) (by decide) (by decide), by rw [e0]; exact hH _ _ (by decide) (by decide) (by decide),
    by rw [e0, a30]; exact hH _ _ (by decide) (by decide) (by decide), by rw [e0, a30, a568],
    by rw [q8, e8]; exact hH _ _ (by decide) (by decide) (by decide), by rw [q8, e8, a580],
    by rw [q16, e16]; exact hH _ _ (by decide) (by decide) (by decide), by rw [q16, e16, optMemH_eq]; exact a60⟩

/-- **Stores into the frame slots `os` within `[lo, lo + n)`** keep the other slots and every block in use. -/
theorem kpO_sw (hO : Ok V L need) {lv : List Hole} {os : List Nat} {lo n : Nat} {M M' : MachineState}
    {g : LHeap} (hA : AllocAt V.env.alloc M g lv) (hf : FrameW (SW V os) M M')
    (hos : ∀ o ∈ os, lo ≤ o ∧ o < lo + n) : KpO V lv lo n M M' := by
  have hfr := hO.fr
  refine ⟨fun o' h1 h2 => sw_out hO hf h1 fun hm => by have := hos o' hm; omega, fun b hb a ha => hf a ?_⟩
  rintro ⟨o, -, h6, rfl⟩
  have := blk_heap hO hA hb
  have := sl_toNat hO h6
  simp only [Hole.Mem, Hole.stop, sl] at ha this
  omega

/-- **`CK` kept** by a call or stores writing only the slots `[o, o + n)`, which miss the cell's facts. -/
theorem CK.keep {s c : Nat} {bF lk : List Hole} {o n : Nat} {Ms M : MachineState} (h : CK V s c bF Ms)
    (hK : KpO V lk o n Ms M) (ho : (0x70 ≤ o ∧ o + n ≤ 0x120) ∨ (0x4f0 ≤ o ∧ o + n ≤ 0x568))
    (hbs : ∀ b ∈ bF, b ∈ lk) : CK V s c bF M := by
  obtain ⟨hs, hc, hF, ⟨a1, a2, a3, a4, a5, a6, a7⟩, hLT, hT⟩ := h
  have k : ∀ o', o' < 0x600 → (o' < o ∨ o + n ≤ o') → M.getMem (sl V.sp o') = Ms.getMem (sl V.sp o') := hK.1
  refine ⟨hs, hc, hK.flushes (by decide) (by omega) hF hbs,
    ⟨(k _ (by decide) (by omega)).trans a1, (k _ (by decide) (by omega)).trans a2,
      (k _ (by decide) (by omega)).trans a3, (k _ (by decide) (by omega)).trans a4,
      (k _ (by decide) (by omega)).trans a5, (k _ (by decide) (by omega)).trans a6,
      optU_keep (k _ (by decide) (by omega)) (by rw [sl_add8]; exact k _ (by decide) (by omega)) a7⟩,
    laneTabs_keep (fun o' h1 h2 => k o' (by omega) (by omega)) hLT,
    fun t h1 h2 => sideTup_keep (fun o' h3 h4 => k o' (by omega) (by omega)) (hT t h1 h2)⟩

/-- **`Env` kept** by a call writing only the slots `[o, o + n)` above it. -/
theorem Env.keep {lk : List Hole} {o n : Nat} {Ms M : MachineState} (h : Env V Ms) (hK : KpO V lk o n Ms M)
    (ho : 0xa8 ≤ o) : Env V M :=
  ⟨(hK.1 _ (by decide) (by omega)).trans h.1, (hK.1 _ (by decide) (by omega)).trans h.2.1,
    (hK.1 _ (by decide) (by omega)).trans h.2.2⟩

/-- **`RK` kept** by a call. -/
theorem RK.abi {c : Nat} {r r' : Reg → Word} (h : RK V c r) (ha : AbiRegs V.sp r r') : RK V c r' := by
  obtain ⟨⟨⟨h9, h8⟩, h18, h24, h25, h27⟩, h19, h20, h21⟩ := h
  obtain ⟨-, a8, a9, a18, a19, a20, a21, -, -, a24, a25, -, a27⟩ := ha
  exact ⟨⟨⟨a9.trans h9, a8.trans h8⟩, a18.trans h18, a24.trans h24, a25.trans h25, a27.trans h27⟩,
    a19.trans h19,
    a20.trans h20, a21.trans h21⟩

theorem cT6_eq (s c : Nat) : cT6 s c = ch0 s c + ch1 s c := rfl

/-- **Label 387**: closure 3 on the even lanes into `sp + 0xf0`, to `S1`. -/
theorem tail1 (hO : OkP V L need) {D s c : Nat} (hS : Stops V (D + cT6 s c)) {bF : List Hole} {r : Reg → Word}
    {M : MachineState} {g : LHeap} {lv : List Hole} (hB : Base V.env V.sp V.R0 V.m0 V.live V.τ D bF r M g lv)
    (hK : CK V s c bF M) (hE : Env V M) (hR : RK V c r) (h10 : r .x10 = sl V.sp 0xf0)
    (h11 : r .x11 = sl V.sp 0x90) (hEo : OptRegH (r .x12) (r .x13) (keccakCellLanesRust false c).1)
    (hOo : OptRegH (r .x14) (r .x15) (keccakCellLanesRust true c).1) {pc pc' : Nat} {rv : Word}
    {tgt : Target Reg} (hi : (tmpl L).body[pc]? = some (.Lcall rv tgt))
    (hc : rvIsa.callee V.p r tgt = some L.closure3.idx) (hpc : pc + 1 = pc')
    (k : ∀ r M g lv, S1 V D s c r M g lv → At V pc' r M) : At V pc r M := by
  subst hpc
  have hO' := hO.toOk
  have hs := hK.1
  have hc13 : c < 13 := hK.2.1
  obtain ⟨hl, hfl, hm⟩ := kSide_lt hs
  have hin : ∀ b ∈ bF, b ∈ lv := fun b hb => hB.heap.2.1.symm.subset (List.mem_append_left _ hb)
  refine closure3_call hO (lanes := (kSide s).2.1) (flag := (kSide s).2.2.1) (missing := (kSide s).2.2.2)
    (e := (keccakCellLanesRust false c).1) (o := (keccakCellLanesRust true c).1)
    (Nat.add_le_add_left (Nat.le_add_right (ch0 s c) (ch1 s c)) D) hS hB hi hc (os := 0xf0) (by decide) (by decide)
    (by decide) h10 (by rw [h11]; exact limbEnv hO' hE hK.2.2.2.1) hEo hOo hfl hm
    (fun x hx => by have := cl1_le hx; omega) (fun x hx => by have := cl1_le hx; omega)
    fun r' M' g' lv' bc hB' hF' habi hKO => k r' M' g' lv' ⟨bF, bc, hB',
      hK.keep hKO (.inl ⟨by decide, by decide⟩) hin,
      hE.keep hKO (by decide), hR.abi habi, hF'⟩

/-- **Label 395**: closure 3 on the odd lanes into `sp + 0x538`, to `S2`. -/
theorem tail2 (hO : OkP V L need) {D s c : Nat} (hS : Stops V (D + cT6 s c)) {bF b0 : List Hole}
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hB : Base V.env V.sp V.R0 V.m0 V.live V.τ (D + ch0 s c) (bF ++ b0) r M g lv)
    (hK : CK V s c bF M) (hE : Env V M) (hR : RK V c r) (hF0 : FormAtH M (sl V.sp 0xf0) ((kLimbs s c).getD 0 {}) b0)
    (h10 : r .x10 = sl V.sp 0x538) (h11 : r .x11 = sl V.sp 0x90)
    (hEo : OptRegH (r .x12) (r .x13) (keccakCellLanesRust false c).2)
    (hOo : OptRegH (r .x14) (r .x15) (keccakCellLanesRust true c).2) {pc pc' : Nat} {rv : Word}
    {tgt : Target Reg} (hi : (tmpl L).body[pc]? = some (.Lcall rv tgt))
    (hc : rvIsa.callee V.p r tgt = some L.closure3.idx) (hpc : pc + 1 = pc')
    (k : ∀ r M g lv, S2 V D s c r M g lv → At V pc' r M) : At V pc r M := by
  subst hpc
  have hO' := hO.toOk
  have hs := hK.1
  have hc13 : c < 13 := hK.2.1
  obtain ⟨hl, hfl, hm⟩ := kSide_lt hs
  have hin : ∀ b ∈ bF ++ b0, b ∈ lv := fun b hb => hB.heap.2.1.symm.subset (List.mem_append_left _ hb)
  refine closure3_call hO (lanes := (kSide s).2.1) (flag := (kSide s).2.2.1) (missing := (kSide s).2.2.2)
    (e := (keccakCellLanesRust false c).2) (o := (keccakCellLanesRust true c).2)
    (P := D + cT6 s c) (by rw [cT6_eq, ← Nat.add_assoc]; exact le_refl _) hS hB hi hc (os := 0x538)
    (by decide) (by decide) (by decide) h10 (by rw [h11]; exact limbEnv hO' hE hK.2.2.2.1) hEo hOo hfl hm
    (fun x hx => by have := cl2_le hx; omega) (fun x hx => by have := cl2_le hx; omega)
    fun r' M' g' lv' bc hB' hF' habi hKO => k r' M' g' lv' ⟨bF, b0, bc, hB',
      hK.keep hKO (.inr ⟨by decide, by decide⟩) fun b hb => hin b (List.mem_append_left _ hb), hR.abi habi,
      hKO.form (by decide) (by decide) hF0 (fun b hb => hin b (List.mem_append_right _ hb)), hF'⟩

/-- The slots labels 379 to 383 store into. -/
abbrev os1 : List Nat := [0x90, 0x98, 0xa0]

set_option rv_sym.heap true in
/-- **Labels 369 to 386**: the even lanes read, the closure's environment stored, the first call's arguments. -/
theorem seg1 (hO : OkP V L need) {D s c : Nat} (hS : Stops V (D + cT6 s c)) {r : Reg → Word} {M : MachineState}
    {g : LHeap} {lv : List Hole} (hC : V.on HC D s c r M g lv)
    (k : ∀ r M g lv, S1 V D s c r M g lv → At V 776 r M) : At V 738 r M := by
  obtain ⟨hs, hc, bF, hB, hLR, h19, hF, hSS, hLT, hT⟩ := hC
  have hO' := hO.toOk
  have hp := hO'.fx.hp
  have hL := hO'.fx.hL
  have hfr := hO'.fr
  have h2 := hB.hsp
  have hc' : c < 13 := hc
  have hbF : ∀ b ∈ bF, b ∈ lv := fun b hb => hB.heap.2.1.symm.subset (List.mem_append_left _ hb)
  unfold At
  have hR := And.intro h2 h19
  rv_introT hR
  rv_symTH hp stop [775]
  all_goals try
    guard_target =~ (inWindow _ _ = true)
    simp only [lane_addr hc, sl_add8]
    exact sl_win hO' (by omega)
  all_goals try
    guard_target =~ (_ % 8 = 0)
    simp only [lane_addr hc, sl_add8]
    exact sl_al hO' (by omega) (by omega)
  all_goals try
    guard_target =~ (noCodeAt _ _ _ = true)
    exact sl_nc hO' (by simp only [MachineState.code_setMem, hB.code]) (by decide)
  have hf : ∀ v1 v2 v3, FrameW (SW V os1) M
      (((M.setMem (V.sp + 144#64) v1).setMem (V.sp + 152#64) v2).setMem (V.sp + 160#64) v3) := fun _ _ _ => by
    fw_tac
  refine tail1 hO hS (bF := bF) (g := g) (lv := lv) ?_ ?_ ?_ ?_ (Tactic.rf_get_x10 ..) (Tactic.rf_get_x11 ..) ?_ ?_
    (by body_at)
    (callee_site hL.closure3 hL.s17 (Tactic.rf_get_x1 ..)) rfl k
  · exact base_keepW hO' hB (hf _ _ _) (fun x hx => (sw_within (a := 0) (n := 0) hO' (by decide) x
      hx).imp_right And.left) (by simp only [MachineState.code_setMem]) rfl
  · exact CK.keep ⟨hs, hc, hF, hSS, hLT, hT⟩ (kpO_sw (lo := 0x90) (n := 24) hO' hB.heap.1 (hf _ _ _) (by decide))
      (.inl ⟨by decide, by decide⟩) hbF
  · refine ⟨?_, ?_, ?_⟩ <;>
      simp (config := { decide := true }) (disch := decide) only [sl, getMem_sl_ne, MachineState.getMem_setMem_eq]
  · exact ⟨⟨hLR.1, (Tactic.rf_get_x18 ..).trans hLR.2.1, (Tactic.rf_get_x24 ..).trans hLR.2.2.1,
      (Tactic.rf_get_x25 ..).trans hLR.2.2.2.1, (Tactic.rf_get_x27 ..).trans hLR.2.2.2.2⟩, Tactic.rf_get_x19 ..,
      by rw [Tactic.rf_get_x20, lane_addr hc], by rw [Tactic.rf_get_x21, lane_addr hc]⟩
  · rw [Tactic.rf_get_x12, Tactic.rf_get_x13, lane_addr hc]; exact optReg_of (hLT c hc).1
  · rw [Tactic.rf_get_x14, Tactic.rf_get_x15, lane_addr hc]; exact optReg_of (hLT c hc).2.2.1

set_option rv_sym.heap true in
/-- **Labels 388 to 394**: the odd lanes read, the second call's arguments. -/
theorem seg2 (hO : OkP V L need) {D s c : Nat} (hS : Stops V (D + cT6 s c)) {r : Reg → Word} {M : MachineState}
    {g : LHeap} {lv : List Hole} (hC : S1 V D s c r M g lv)
    (k : ∀ r M g lv, S2 V D s c r M g lv → At V 792 r M) : At V 776 r M := by
  obtain ⟨bF, b0, hB, hK, hE, hR, hF0⟩ := hC
  have hO' := hO.toOk
  have hp := hO'.fx.hp
  have hL := hO'.fx.hL
  have hfr := hO'.fr
  have h2 := hB.hsp
  have hc : c < keccakCellsRust := hK.2.1
  have hc' : c < 13 := hc
  obtain ⟨hLR, h19, h20, h21⟩ := hR
  have hRR := And.intro h2 (And.intro h20 h21)
  unfold At
  rv_introT hRR
  rv_symTH hp stop [791]
  all_goals try
    guard_target =~ (inWindow _ _ = true)
    simp only [addN]
    exact sl_win hO' (by omega)
  all_goals try
    guard_target =~ (_ % 8 = 0)
    simp only [addN]
    exact sl_al hO' (by omega) (by omega)
  have q1 : sl V.sp (288 + 32 * c) + 16#64 = sl V.sp (0x130 + 32 * c) := by
    rw [show 0x130 + 32 * c = 288 + 32 * c + 16 by omega]; exact addN _ _ _
  have q2 : sl V.sp (288 + 32 * c) + 24#64 = sl V.sp (0x130 + 32 * c) + 8#64 := by
    rw [sl_add8, show 0x130 + 32 * c + 8 = 288 + 32 * c + 24 by omega]; exact addN _ _ _
  have q3 : sl V.sp (704 + 32 * c) + 16#64 = sl V.sp (0x2d0 + 32 * c) := by
    rw [show 0x2d0 + 32 * c = 704 + 32 * c + 16 by omega]; exact addN _ _ _
  have q4 : sl V.sp (704 + 32 * c) + 24#64 = sl V.sp (0x2d0 + 32 * c) + 8#64 := by
    rw [sl_add8, show 0x2d0 + 32 * c + 8 = 704 + 32 * c + 24 by omega]; exact addN _ _ _
  refine tail2 hO hS (g := g) (lv := lv) { hB with hsp := Tactic.rf_get_x2 .. } hK hE
    ⟨⟨⟨(Tactic.rf_get_x9 ..).trans hLR.1.1, (Tactic.rf_get_x8 ..).trans hLR.1.2⟩,
      (Tactic.rf_get_x18 ..).trans hLR.2.1, (Tactic.rf_get_x24 ..).trans hLR.2.2.1,
      (Tactic.rf_get_x25 ..).trans hLR.2.2.2.1, (Tactic.rf_get_x27 ..).trans hLR.2.2.2.2⟩,
      (Tactic.rf_get_x19 ..).trans h19, Tactic.rf_get_x20 .., Tactic.rf_get_x21 ..⟩ hF0
    (Tactic.rf_get_x10 ..) (Tactic.rf_get_x11 ..) ?_ ?_ (by body_at)
    (callee_site hL.closure3 hL.s18 (Tactic.rf_get_x1 ..)) rfl k
  · rw [Tactic.rf_get_x12, Tactic.rf_get_x13, q1, q2]; exact optReg_of (hK.2.2.2.2.1 c hc).2.1
  · rw [Tactic.rf_get_x14, Tactic.rf_get_x15, q3, q4]; exact optReg_of (hK.2.2.2.2.1 c hc).2.2.2

/-- The slots labels 402 to 407 store into. -/
abbrev os3 : List Nat := [0x510, 0x518, 0x520, 0x528, 0x530, 0x508]

set_option rv_sym.heap true in
/-- **Labels 396 to 409**: the two limbs moved into the cell's `values`, the count in `s10`, to `CV`. -/
theorem seg3 (hO : OkP V L need) {D s c : Nat} {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hC : S2 V D s c r M g lv) (k : From V (V.on CV (D + cT6 s c) s c) 820) : At V 792 r M := by
  obtain ⟨bF, b0, b1, hB, hK, hR, hF0, hF1⟩ := hC
  have hO' := hO.toOk
  have hp := hO'.fx.hp
  have hfr := hO'.fr
  have h2 := hB.hsp
  have hc : c < keccakCellsRust := hK.2.1
  obtain ⟨hLR, h19, h20, h21⟩ := hR
  have h27 : r .x27 = V.sp + 1312#64 := hLR.2.2.2.2
  have hRR := And.intro h2 (And.intro h19 h27)
  unfold At
  rv_introT hRR
  rv_symTH hp stop [820]
  all_goals try
    guard_target =~ (noCodeAt _ _ _ = true)
    exact sl_nc hO' (by simp only [MachineState.code_setMem, hB.code]) (by decide)
  have hf : ∀ v1 v2 v3 v4 v5 v6, FrameW (SW V os3) M ((((((M.setMem (V.sp + 1296#64) v1).setMem (V.sp + 1304#64)
      v2).setMem (V.sp + 1312#64) v3).setMem (V.sp + 1320#64) v4).setMem (V.sp + 1328#64) v5).setMem
      (V.sp + 1288#64) v6) := fun _ _ _ _ _ _ => by fw_tac
  have hKO := fun v1 v2 v3 v4 v5 v6 =>
    kpO_sw (lo := 0x508) (n := 0x30) hO' hB.heap.1 (hf v1 v2 v3 v4 v5 v6) (by decide)
  have hin : ∀ b ∈ bF ++ b0 ++ b1, b ∈ lv := fun b hb => hB.heap.2.1.symm.subset (List.mem_append_left _ hb)
  rw [Nat.add_assoc, ← cT6_eq, List.append_assoc] at hB
  obtain ⟨hs, -, hF, hSS, hLT, hT⟩ := hK.keep (hKO _ _ _ _ _ _) (.inr ⟨by decide, by decide⟩)
    fun b hb => hin b (by simp [hb])
  have hA : Alc (Tactic.rf (r .x0) (r .x1) V.sp (r .x3) (r .x4) (r .x5) (r .x6) (r .x7) (r .x8) (r .x9)
      (M.getMem (V.sp + 248#64)) (M.getMem (V.sp + 256#64)) (M.getMem (V.sp + 1336#64)) (M.getMem (V.sp + 1344#64))
      (M.getMem (V.sp + 1352#64)) (M.getMem (V.sp + 240#64)) (r .x16) (r .x17) (r .x18) (BitVec.ofNat 64 c) (r .x20)
      (r .x21) (r .x22) (r .x23) (r .x24) (r .x25) (M.getMem (V.sp + 32#64) + BitVec.ofNat 64 c) (V.sp + 1312#64)
      (r .x28) (r .x29) (r .x30) (r .x31)) :=
    ⟨(Tactic.rf_get_x9 ..).trans hLR.1.1, (Tactic.rf_get_x8 ..).trans hLR.1.2⟩
  refine k _ _ g lv ⟨b0 ++ b1, ⟨hs, hc, bF, base_keepW hO' hB (hf _ _ _ _ _ _) (fun x hx => (sw_within (a := 0)
      (n := 0) hO' (by decide) x hx).imp_right And.left) (by simp only [MachineState.code_setMem]) rfl,
    hA, (Tactic.rf_get_x18 ..).trans hLR.2.1, Tactic.rf_get_x19 .., hF, hSS, hLT, hT⟩,
    ⟨hA, (Tactic.rf_get_x18 ..).trans hLR.2.1, (Tactic.rf_get_x24 ..).trans hLR.2.2.1,
      (Tactic.rf_get_x25 ..).trans hLR.2.2.2.1, Tactic.rf_get_x27 ..⟩, ?_, b0, b1, ?_, ?_, rfl⟩
  · rw [Tactic.rf_get_x26, hK.2.2.2.1.2.1, BitVec.ofNat_add_ofNat]; rfl
  · refine formAtH_move hF0 ?_ ?_ ?_ fun y ⟨x, hx, hm⟩ => (hKO _ _ _ _ _ _).2 x (hin x (by simp [hx])) y hm <;>
      simp (config := { decide := true }) (disch := decide) only [sl, BitVec.add_assoc, BitVec.reduceAdd,
        getMem_sl_ne, MachineState.getMem_setMem_eq]
  · refine formAtH_move hF1 ?_ ?_ ?_ fun y ⟨x, hx, hm⟩ => (hKO _ _ _ _ _ _).2 x (hin x (by simp [hx])) y hm <;>
      simp (config := { decide := true }) (disch := decide) only [sl, BitVec.add_assoc, BitVec.reduceAdd,
        getMem_sl_ne, MachineState.getMem_setMem_eq]

end T6

open T6 in
theorem gT6 : GT6 cT6 := by
  intro V L need hO D s c hS hk r M g lv hC
  refine seg1 hO hS hC fun r M g lv h => ?_
  refine seg2 hO hS h fun r M g lv h => ?_
  exact seg3 hO h hk

end Rv64mc.ProofF.Layout.Tables

/-- info: 'Rv64mc.ProofF.Layout.Tables.gT6' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Layout.Tables.gT6
