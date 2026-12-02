/-
  Rv64mcFaithful.ProofF.Hash.KeccakF.Cut

  The cut points of `keccak_f`'s proof on the faithful image (`Rv64mc.GenF.Verifier.Hash.KeccakF`, 390 instructions
  at `0x8001d4c8`, a frame of `0x280` bytes). Label `N` is the instruction at `0x8001d4c8 + 4N`, the executor's
  program counter `2N`. `top` is the entry's stack pointer, `sp = top - 0x280` the function's, `a` the state's
  pointer (the entry's `a0`, kept in `s0`).

  **The frame.** The prologue saves `ra`, `s0` to `s11` at `top - 8` to `top - 0x68` (`Kept`'s `Saved`). `memcpy`
  copies the round constants to `sp + 0x90` (`RCAt`, the legacy proof's, at the same `top - 0x1f0`); the round
  loop keeps its counter in `a5` at its head and in `sp + 0x50` within a round, this round's constant in
  `sp + 0x70`, the `ρ` table's address in `sp + 8`, the `π` table's in `s3` and the array `b` at `sp + 0x150` in
  `s5` (`Fix`).

  **The cuts**: the round loop's head (label 58, `Head`: twenty lanes in registers and five in frame slots,
  `Lanes`); after θ and `memset` (label 193, `ThetaOut`: θ's lanes in the state); the `π` loop's head (label 196,
  `PiInv`); χ's entry (label 211, `ChiIn`: the array `ρ` and `π` made); the epilogue (label 375, `ExitIn`: the
  permutation's lanes in the state). With `k` rounds left the lanes are the legacy `stAt ws k`.

  ## Main definitions

  * `Kept`, `Ctx`, `Fix`, `Lanes`, `Head`, `DOut`, `TMid`, `ThetaOut`, `PiInv`, `ChiIn`, `ExitIn`

  ## Main results

  * `data_static`, `table_range`: the tables' ranges
-/

import Rv64mcFaithful.ProofF.Hash.KeccakF.Defs
import Rv64mcFaithful.ProofF.Hash.KeccakF.Tables
import Rv64mcFaithful.ProofF.Mem.Defs
import Rv64mcFaithful.ProofF.RingSwitch.Help
import Rv64mc.Proof.Hash.KeccakF.Entry
import Rv64mc.TacticH.SymTH

namespace Rv64mc.ProofF.Hash.KeccakF

open RiscvZkvm.Rv64 Lprog Lprog.RiscV
open Rv64mc.GenF.Verifier.Hash.KeccakF (Link tmpl d_c192_f8e6964a_words d_c200_f4afdee4_words
  d_c100_179d68cc_words)
open Rv64mc.Proof.Hash.KeccakF (stAt RCAt thetaR piR dR)
open Rv64mc.Proof.Runtime.SavedT (Saved)
open Rv64mc.ProofF.RingSwitch (slotOffs slotVals)

/-- **What every cut keeps since the entry**: the saved registers' slots, the frame over the contract's write set,
the static data and the code map. -/
def Kept (env : EnvH) (ret top : Word) (regs : Reg → Word) (m M : MachineState) : Prop :=
  Saved top slotOffs (slotVals ret regs) M ∧ FrameW (StackW env top (stateW regs)) m M ∧ env.Static M ∧
    M.code = m.code

/-- **The entry's facts every part reads**: the windows, the frame's room, the state's place, the `π` and `ρ`
tables. -/
structure Ctx (env : EnvH) (L : Link) (top : Word) (regs : Reg → Word) (m : MachineState) : Prop where
  win : WindowsH env top m
  room : env.stackLimit.toNat + 640 ≤ top.toNat
  al : top.toNat % 16 = 0
  sal : (regs .x10).toNat % 8 = 0
  dst : (top.toNat ≤ (regs .x10).toNat ∧ (regs .x10).toNat + 200 ≤ 0xc0000000) ∨
    (env.alloc.bottom ≤ (regs .x10).toNat ∧ (regs .x10).toNat + 200 ≤ env.alloc.top)
  stat : env.Static m
  pi : DataWords env (L.d_c200_f4afdee4.hi + L.d_c200_f4afdee4.lo) d_c200_f4afdee4_words
  rho : DataWords env (L.d_c100_179d68cc.hi + L.d_c100_179d68cc.lo) d_c100_179d68cc_words

/-- The registers and frame words every round keeps: `sp`, the state in `s0`, the `π` table in `s3`, the array's
base in `s5`, the `ρ` table at `sp + 8`, the round constants' copy. -/
def Fix (L : Link) (top a : Word) (R : Reg → Word) (M : MachineState) : Prop :=
  R .x2 = top + 0xfffffffffffffd80#64 ∧ R .x8 = a ∧ R .x19 = L.d_c200_f4afdee4.hi + L.d_c200_f4afdee4.lo ∧
    R .x21 = top + 0xfffffffffffffed0#64 ∧
    M.getMem (top + 0xfffffffffffffd88#64) = L.d_c100_179d68cc.hi + L.d_c100_179d68cc.lo ∧
    RCAt top M

/-- **The lanes `st` at the round loop's head**: twenty in registers, five in frame slots (`sp + 0x58` to
`sp + 0x78`). -/
def Lanes (top : Word) (st : List Word) (R : Reg → Word) (M : MachineState) : Prop :=
  R .x18 = st.getD 0 0 ∧ R .x12 = st.getD 1 0 ∧ R .x14 = st.getD 2 0 ∧ R .x22 = st.getD 3 0 ∧
    R .x7 = st.getD 4 0 ∧ R .x30 = st.getD 5 0 ∧ R .x25 = st.getD 6 0 ∧ R .x6 = st.getD 7 0 ∧
    R .x16 = st.getD 8 0 ∧ R .x13 = st.getD 10 0 ∧ R .x17 = st.getD 11 0 ∧ R .x9 = st.getD 15 0 ∧
    R .x27 = st.getD 16 0 ∧ R .x1 = st.getD 17 0 ∧ R .x23 = st.getD 18 0 ∧ R .x29 = st.getD 20 0 ∧
    R .x28 = st.getD 21 0 ∧ R .x20 = st.getD 22 0 ∧ R .x26 = st.getD 23 0 ∧ R .x5 = st.getD 24 0 ∧
    M.getMem (top + 0xfffffffffffffdf8#64) = st.getD 9 0 ∧ M.getMem (top + 0xfffffffffffffde0#64) = st.getD 12 0 ∧
    M.getMem (top + 0xfffffffffffffde8#64) = st.getD 13 0 ∧ M.getMem (top + 0xfffffffffffffdf0#64) = st.getD 14 0 ∧
    M.getMem (top + 0xfffffffffffffdd8#64) = st.getD 19 0

/-- **The round loop's head** (label 58), `k` rounds left: the counter `24 - k` in `a5`, the lanes `stAt ws k`. -/
def Head (env : EnvH) (L : Link) (ret top : Word) (regs : Reg → Word) (m : MachineState) (ws : List Word) (k : Nat)
    (R : Reg → Word) (M : MachineState) : Prop :=
  Kept env ret top regs m M ∧ Fix L top (regs .x10) R M ∧ 0 < k ∧ k ≤ 24 ∧ R .x15 = BitVec.ofNat 64 (24 - k) ∧
    Lanes top (stAt ws k) R M

/-- **θ's `d` computed** (label 122), `k` rounds left: `d` of the five columns in `a2`, `a4`, `a0`, `a3`, `a1`, the
counter in `s7`, the lanes in registers and in frame slots (`sp + 0x10` to `sp + 0x50`, `sp + 0x78`). -/
def DOut (env : EnvH) (L : Link) (ret top : Word) (regs : Reg → Word) (m : MachineState) (ws : List Word) (k : Nat)
    (R : Reg → Word) (M : MachineState) : Prop :=
  Kept env ret top regs m M ∧ Fix L top (regs .x10) R M ∧ 0 < k ∧ k ≤ 24 ∧ R .x23 = BitVec.ofNat 64 (24 - k) ∧
    R .x12 = dR (stAt ws k) 0 ∧ R .x14 = dR (stAt ws k) 1 ∧ R .x10 = dR (stAt ws k) 2 ∧
    R .x13 = dR (stAt ws k) 3 ∧ R .x11 = dR (stAt ws k) 4 ∧
    R .x18 = (stAt ws k).getD 0 0 ∧ R .x29 = (stAt ws k).getD 1 0 ∧ R .x28 = (stAt ws k).getD 2 0 ∧
    R .x31 = (stAt ws k).getD 3 0 ∧ R .x7 = (stAt ws k).getD 4 0 ∧ R .x30 = (stAt ws k).getD 5 0 ∧
    R .x25 = (stAt ws k).getD 6 0 ∧ R .x9 = (stAt ws k).getD 7 0 ∧ R .x24 = (stAt ws k).getD 8 0 ∧
    R .x26 = (stAt ws k).getD 12 0 ∧ R .x1 = (stAt ws k).getD 13 0 ∧ R .x5 = (stAt ws k).getD 14 0 ∧
    R .x20 = (stAt ws k).getD 17 0 ∧ R .x22 = (stAt ws k).getD 19 0 ∧ R .x27 = (stAt ws k).getD 24 0 ∧
    M.getMem (top + 0xfffffffffffffdf8#64) = (stAt ws k).getD 9 0 ∧
    M.getMem (top + 0xfffffffffffffd98#64) = (stAt ws k).getD 10 0 ∧
    M.getMem (top + 0xfffffffffffffd90#64) = (stAt ws k).getD 11 0 ∧
    M.getMem (top + 0xfffffffffffffda0#64) = (stAt ws k).getD 15 0 ∧
    M.getMem (top + 0xfffffffffffffda8#64) = (stAt ws k).getD 16 0 ∧
    M.getMem (top + 0xfffffffffffffdb8#64) = (stAt ws k).getD 18 0 ∧
    M.getMem (top + 0xfffffffffffffdd0#64) = (stAt ws k).getD 20 0 ∧
    M.getMem (top + 0xfffffffffffffdc8#64) = (stAt ws k).getD 21 0 ∧
    M.getMem (top + 0xfffffffffffffdb0#64) = (stAt ws k).getD 22 0 ∧
    M.getMem (top + 0xfffffffffffffdc0#64) = (stAt ws k).getD 23 0

/-- **θ's first twenty lanes stored** (label 168), `k` rounds left: `d` still in `a2`, `a4`, `a0`, `a3`, `a1`, the
counter in `s7`, lanes `20` to `24` in `s11` and frame slots, θ's lanes `0` to `19` in the state. -/
def TMid (env : EnvH) (L : Link) (ret top : Word) (regs : Reg → Word) (m : MachineState) (ws : List Word) (k : Nat)
    (R : Reg → Word) (M : MachineState) : Prop :=
  Kept env ret top regs m M ∧ Fix L top (regs .x10) R M ∧ 0 < k ∧ k ≤ 24 ∧ R .x23 = BitVec.ofNat 64 (24 - k) ∧
    R .x12 = dR (stAt ws k) 0 ∧ R .x14 = dR (stAt ws k) 1 ∧ R .x10 = dR (stAt ws k) 2 ∧
    R .x13 = dR (stAt ws k) 3 ∧ R .x11 = dR (stAt ws k) 4 ∧ R .x27 = (stAt ws k).getD 24 0 ∧
    M.getMem (top + 0xfffffffffffffdd0#64) = (stAt ws k).getD 20 0 ∧
    M.getMem (top + 0xfffffffffffffdc8#64) = (stAt ws k).getD 21 0 ∧
    M.getMem (top + 0xfffffffffffffdb0#64) = (stAt ws k).getD 22 0 ∧
    M.getMem (top + 0xfffffffffffffdc0#64) = (stAt ws k).getD 23 0 ∧
    ∀ j < 20, M.getMem (regs .x10 + BitVec.ofNat 64 (8 * j)) = (thetaR (stAt ws k)).getD j 0

/-- What a round keeps in its frame slots: the counter at `sp + 0x50`, the round's constant at `sp + 0x70`. -/
def Slots (top : Word) (k : Nat) (M : MachineState) : Prop :=
  M.getMem (top + 0xfffffffffffffdd0#64) = BitVec.ofNat 64 (24 - k) ∧
    M.getMem (top + 0xfffffffffffffdf0#64) = Model.keccakRCRust.getD (24 - k) 0

/-- **After θ and `memset`** (label 193): θ's lanes in the state. -/
def ThetaOut (env : EnvH) (L : Link) (ret top : Word) (regs : Reg → Word) (m : MachineState) (ws : List Word)
    (k : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  Kept env ret top regs m M ∧ Fix L top (regs .x10) R M ∧ 0 < k ∧ k ≤ 24 ∧ Slots top k M ∧
    ∀ j < 25, M.getMem (regs .x10 + BitVec.ofNat 64 (8 * j)) = (thetaR (stAt ws k)).getD j 0

/-- **The `π` loop's head** (label 196), `n` lanes left: lane `j = 25 - n` next, at `a0` (the state), `a1` (the `ρ`
table) and `a2` (the `π` table); the array's entries of the lanes before it written. -/
def PiInv (env : EnvH) (L : Link) (ret top : Word) (regs : Reg → Word) (m : MachineState) (ws : List Word)
    (k n : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  ThetaOut env L ret top regs m ws k R M ∧ 0 < n ∧ n ≤ 25 ∧
    R .x10 = regs .x10 + BitVec.ofNat 64 (8 * (25 - n)) ∧
    R .x11 = L.d_c100_179d68cc.hi + L.d_c100_179d68cc.lo + BitVec.ofNat 64 (4 * (25 - n)) ∧
    R .x12 = L.d_c200_f4afdee4.hi + L.d_c200_f4afdee4.lo + BitVec.ofNat 64 (8 * (25 - n)) ∧
    ∀ j < 25 - n, M.getMem (top + 0xfffffffffffffed0#64 + BitVec.ofNat 64 (8 * Model.keccakPiRust.getD j 0)) =
      ((thetaR (stAt ws k)).getD j 0).rotateLeft (Model.keccakRhoRust.getD j 0)

/-- **χ's entry** (label 211): the array `piR` of θ's lanes at `sp + 0x150`. -/
def ChiIn (env : EnvH) (L : Link) (ret top : Word) (regs : Reg → Word) (m : MachineState) (ws : List Word) (k : Nat)
    (R : Reg → Word) (M : MachineState) : Prop :=
  Kept env ret top regs m M ∧ Fix L top (regs .x10) R M ∧ 0 < k ∧ k ≤ 24 ∧ Slots top k M ∧
    ∀ q < 25, M.getMem (top + 0xfffffffffffffed0#64 + BitVec.ofNat 64 (8 * q)) = (piR (thetaR (stAt ws k))).getD q 0

/-- **The epilogue's entry** (label 375): the permutation's lanes in the state. -/
def ExitIn (env : EnvH) (ret top : Word) (regs : Reg → Word) (m : MachineState) (ws : List Word)
    (R : Reg → Word) (M : MachineState) : Prop :=
  Kept env ret top regs m M ∧ R .x2 = top + 0xfffffffffffffd80#64 ∧
    ∀ j < 25, M.getMem (regs .x10 + BitVec.ofNat 64 (8 * j)) = (Model.keccakFRust ws).getD j 0

/-- A negative offset's number. -/
theorem toNat_neg {t c : Word} {k : Nat} (hc : c.toNat + k = 2 ^ 64) (hk : k ≤ t.toNat) :
    (t + c).toNat = t.toNat - k := by
  rw [BitVec.toNat_add]; have := t.isLt; omega

/-- A nonnegative offset's number. -/
theorem toNat_pos {t c : Word} (h : t.toNat + c.toNat < 2 ^ 64) : (t + c).toNat = t.toNat + c.toNat := by
  rw [BitVec.toNat_add]; omega

/-- **The state apart from the frame**, as numbers: at or above `top`, or below the stack limit. -/
theorem Ctx.sep {env : EnvH} {L : Link} {top : Word} {regs : Reg → Word} {m : MachineState}
    (C : Ctx env L top regs m) :
    (top.toNat ≤ (regs .x10).toNat ∨ (regs .x10).toNat + 200 ≤ env.stackLimit.toNat) ∧
      (regs .x10).toNat + 200 ≤ 0xc0000000 ∧ 0xa0000000 + 640 ≤ top.toNat := by
  have hW := C.win.winFacts
  have := C.room
  have := C.dst
  have := env.layout
  unfold WinFacts at hW
  omega

/-! ## Frame words kept by a store -/

/-- A store at a base, read at another offset of it. -/
theorem getMem_setMem_base_off {M : MachineState} {t c v : Word} (h : c ≠ 0#64) :
    (M.setMem t v).getMem (t + c) = M.getMem (t + c) :=
  MachineState.getMem_setMem_ne fun he => h (by
    have := (BitVec.add_right_inj t (x := c) (y := 0#64)).1 (by rw [BitVec.add_zero]; exact he)
    exact this)

/-- A store at an offset of a base, read at the base. -/
theorem getMem_setMem_off_base {M : MachineState} {t d v : Word} (h : d ≠ 0#64) :
    (M.setMem (t + d) v).getMem t = M.getMem t :=
  MachineState.getMem_setMem_ne fun he => h (by
    have := (BitVec.add_right_inj t (x := d) (y := 0#64)).1 (by rw [BitVec.add_zero]; exact he.symm)
    exact this)

/-- **What the round loop writes**: the frame below the round constants' copy (`memcpy`'s and `memset`'s stacks
included), the frame from the array `b` up to the saved slots, and the state. -/
def RoundW (env : EnvH) (top : Word) (regs : Reg → Word) (a : Word) : Prop :=
  (env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < top.toNat - 0x1f0) ∨
    (top.toNat - 0x130 ≤ a.toNat ∧ a.toNat < top.toNat - 104) ∨ stateW regs a

/-- **What a round writes**: `RoundW` but the `ρ` table's address at `sp + 8`, which only the entry writes. -/
def LoopW (env : EnvH) (top : Word) (regs : Reg → Word) (a : Word) : Prop :=
  (env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < top.toNat - 0x278) ∨
    (top.toNat - 0x270 ≤ a.toNat ∧ a.toNat < top.toNat - 0x1f0) ∨
    (top.toNat - 0x130 ≤ a.toNat ∧ a.toNat < top.toNat - 104) ∨ stateW regs a

theorem loopW_roundW {env : EnvH} {top : Word} {regs : Reg → Word} {M M' : MachineState}
    (hr : env.stackLimit.toNat + 640 ≤ top.toNat) (h : FrameW (LoopW env top regs) M M') :
    FrameW (RoundW env top regs) M M' :=
  h.mono fun a ha => by
    rcases ha with ha | ha | ha | ha
    · exact .inl ⟨ha.1, by omega⟩
    · exact .inl ⟨by omega, ha.2⟩
    · exact .inr (.inl ha)
    · exact .inr (.inr ha)

/-- The `ρ` table's address at `sp + 8` through a frame over `LoopW`. -/
theorem rho_loopW {env : EnvH} {L : Link} {top : Word} {regs : Reg → Word} {m M M' : MachineState}
    (C : Ctx env L top regs m) (hf : FrameW (LoopW env top regs) M M') :
    M'.getMem (top + 0xfffffffffffffd88#64) = M.getMem (top + 0xfffffffffffffd88#64) := by
  obtain ⟨hsep, -, htop⟩ := C.sep
  have hroom := C.room
  have e : (top + 0xfffffffffffffd88#64).toNat = top.toNat - 0x278 := toNat_neg rfl (by omega)
  exact hf _ fun hw => by unfold LoopW stateW at hw; rw [e] at hw; omega

/-- A lane of the state is in `LoopW`. -/
theorem loopW_state {env : EnvH} {L : Link} {top : Word} {regs : Reg → Word} {m : MachineState}
    (C : Ctx env L top regs m) {c : Word} (hc : c.toNat + 8 ≤ 200) : LoopW env top regs (regs .x10 + c) := by
  obtain ⟨-, hfit, -⟩ := C.sep
  refine .inr (.inr (.inr ?_))
  unfold stateW; rw [toNat_pos (by omega)]; omega

/-- The state's first lane is in `LoopW`. -/
theorem loopW_state0 {env : EnvH} {L : Link} {top : Word} {regs : Reg → Word} {m : MachineState}
    (C : Ctx env L top regs m) : LoopW env top regs (regs .x10) := by
  have := loopW_state C (c := 0#64) (by decide)
  rwa [BitVec.add_zero] at this

/-- A frame slot `top - k` of a round, `0x1f0 < k ≤ 0x270`, is in `LoopW`. -/
theorem loopW_slot {env : EnvH} {L : Link} {top : Word} {regs : Reg → Word} {m : MachineState}
    (C : Ctx env L top regs m) {c : Word}
    (hc : decide (0x1f0 < 2 ^ 64 - c.toNat ∧ 2 ^ 64 - c.toNat ≤ 0x270 ∧ 0 < c.toNat) = true) :
    LoopW env top regs (top + c) := by
  obtain ⟨-, -, htop⟩ := C.sep
  simp only [decide_eq_true_eq] at hc
  have := c.isLt
  refine .inr (.inl ?_)
  rw [toNat_neg (k := 2 ^ 64 - c.toNat) (by omega) (by omega)]; omega

/-- A word of `LoopW` is outside the static data. -/
theorem loopW_static {env : EnvH} {L : Link} {top : Word} {regs : Reg → Word} {m : MachineState}
    (C : Ctx env L top regs m) {a : Word} (h : LoopW env top regs a) :
    a.toNat < env.staticLo.toNat ∨ env.staticHi.toNat ≤ a.toNat := by
  obtain ⟨hsep, -, -⟩ := C.sep
  have := env.layout
  have := C.room
  have := C.dst
  rcases h with h | h | h | h
  · omega
  · omega
  · omega
  · unfold stateW at h; omega

/-- A frame slot `top - k`, `0 < k ≤ 0x280`, as a number. -/
theorem slot_toNat' {env : EnvH} {L : Link} {top : Word} {regs : Reg → Word} {m : MachineState}
    (C : Ctx env L top regs m) {c : Word}
    (hc : decide (2 ^ 64 - c.toNat ≤ 0x280 ∧ 0 < c.toNat) = true) :
    (top + c).toNat = top.toNat - (2 ^ 64 - c.toNat) ∧ 2 ^ 64 - c.toNat ≤ 0x280 := by
  obtain ⟨-, -, htop⟩ := C.sep
  simp only [decide_eq_true_eq] at hc
  have := c.isLt
  exact ⟨toNat_neg (by omega) (by omega), hc.1⟩

/-- A store into the state, read at a frame slot. -/
theorem getMem_setMem_state_slot {env : EnvH} {L : Link} {top : Word} {regs : Reg → Word} {m : MachineState}
    (C : Ctx env L top regs m) {M : MachineState} {c d v : Word}
    (hc : decide (2 ^ 64 - c.toNat ≤ 0x280 ∧ 0 < c.toNat) = true) (hd : decide (d.toNat + 8 ≤ 200) = true) :
    (M.setMem (regs .x10 + d) v).getMem (top + c) = M.getMem (top + c) := by
  obtain ⟨hsep, hfit, -⟩ := C.sep
  have := C.room
  have e := slot_toNat' C hc
  simp only [decide_eq_true_eq] at hd
  refine MachineState.getMem_setMem_ne fun he => ?_
  have := congrArg BitVec.toNat he
  rw [e.1, toNat_pos (by omega)] at this; omega

/-- A store into the state's first lane, read at a frame slot. -/
theorem getMem_setMem_state0_slot {env : EnvH} {L : Link} {top : Word} {regs : Reg → Word} {m : MachineState}
    (C : Ctx env L top regs m) {M : MachineState} {c v : Word}
    (hc : decide (2 ^ 64 - c.toNat ≤ 0x280 ∧ 0 < c.toNat) = true) :
    (M.setMem (regs .x10) v).getMem (top + c) = M.getMem (top + c) := by
  have := getMem_setMem_state_slot C (M := M) (d := 0#64) (v := v) hc (by decide)
  rwa [BitVec.add_zero] at this

/-- A store into a frame slot, read at a lane of the state. -/
theorem getMem_setMem_slot_state {env : EnvH} {L : Link} {top : Word} {regs : Reg → Word} {m : MachineState}
    (C : Ctx env L top regs m) {M : MachineState} {c d v : Word}
    (hc : decide (2 ^ 64 - c.toNat ≤ 0x280 ∧ 0 < c.toNat) = true) (hd : decide (d.toNat + 8 ≤ 200) = true) :
    (M.setMem (top + c) v).getMem (regs .x10 + d) = M.getMem (regs .x10 + d) := by
  obtain ⟨hsep, hfit, -⟩ := C.sep
  have := C.room
  have e := slot_toNat' C hc
  simp only [decide_eq_true_eq] at hd
  refine MachineState.getMem_setMem_ne fun he => ?_
  have := congrArg BitVec.toNat he
  rw [e.1, toNat_pos (by omega)] at this; omega

/-- A store into a frame slot, read at the state's first lane. -/
theorem getMem_setMem_slot_state0 {env : EnvH} {L : Link} {top : Word} {regs : Reg → Word} {m : MachineState}
    (C : Ctx env L top regs m) {M : MachineState} {c v : Word}
    (hc : decide (2 ^ 64 - c.toNat ≤ 0x280 ∧ 0 < c.toNat) = true) :
    (M.setMem (top + c) v).getMem (regs .x10) = M.getMem (regs .x10) := by
  have := getMem_setMem_slot_state C (M := M) (d := 0#64) (v := v) hc (by decide)
  rwa [BitVec.add_zero] at this

/-- `RoundW` within the contract's write set. -/
theorem roundW_stackW {env : EnvH} {top : Word} {regs : Reg → Word} {a : Word}
    (hr : env.stackLimit.toNat + 640 ≤ top.toNat) (h : RoundW env top regs a) : StackW env top (stateW regs) a := by
  rcases h with h | h | h
  · exact .inl ⟨h.1, by omega⟩
  · exact .inl ⟨by omega, by omega⟩
  · exact .inr h

/-- **`Kept` through a frame over `RoundW`**, and the round constants' copy with it. -/
theorem Kept.roundW {env : EnvH} {L : Link} {ret top : Word} {regs : Reg → Word} {m M M' : MachineState}
    (C : Ctx env L top regs m) (hK : Kept env ret top regs m M) (hf : FrameW (RoundW env top regs) M M')
    (hs : env.Static M') (hc : M'.code = m.code) : Kept env ret top regs m M' := by
  obtain ⟨hsep, -, htop⟩ := C.sep
  have hroom := C.room
  refine ⟨Rv64mc.ProofF.RingSwitch.saved_frame hK.1 hf fun c hc' hw => ?_, hK.2.1.trans hf
    fun _ => roundW_stackW C.room, hs, hc⟩
  have := Rv64mc.ProofF.RingSwitch.slot_toNat (top := top) (by omega) hc'
  unfold RoundW stateW at hw; omega

/-- The round constants' copy through a frame over `RoundW`. -/
theorem rcAt_roundW {env : EnvH} {L : Link} {top : Word} {regs : Reg → Word} {m M M' : MachineState}
    (C : Ctx env L top regs m) (h : RCAt top M) (hf : FrameW (RoundW env top regs) M M') : RCAt top M' := by
  obtain ⟨hsep, -, htop⟩ := C.sep
  have hroom := C.room
  intro c hc
  have e : (top + 0xfffffffffffffe10#64 + BitVec.ofNat 64 (8 * c)).toNat = top.toNat - 0x1f0 + 8 * c := by
    rw [toNat_add_ofNat (by rw [toNat_neg (k := 0x1f0) rfl (by omega)]; omega), toNat_neg (k := 0x1f0) rfl (by omega)]
  rw [hf _ fun hw => by unfold RoundW stateW at hw; rw [e] at hw; omega]
  exact h c hc

/-- The round constants' copy kept by a store outside it. -/
theorem rcAt_setMem {top x v : Word} {M : MachineState} (h : RCAt top M) (htop : 0x1f0 ≤ top.toNat)
    (hx : x.toNat < top.toNat - 0x1f0 ∨ top.toNat - 0x130 ≤ x.toNat) : RCAt top (M.setMem x v) := by
  intro c hc
  rw [MachineState.getMem_setMem_ne fun he => ?_]
  · exact h c hc
  · have e : (top + 0xfffffffffffffe10#64 + BitVec.ofNat 64 (8 * c)).toNat = top.toNat - 0x1f0 + 8 * c := by
      rw [toNat_add_ofNat (by rw [toNat_neg rfl htop]; omega), toNat_neg rfl htop]
    have := congrArg BitVec.toNat he; rw [e] at this; omega

/-- The saved registers' slots kept by a store outside them. -/
theorem saved_setMem {top x v : Word} {vs : List Word} {M : MachineState} (h : Saved top slotOffs vs M)
    (htop : 104 ≤ top.toNat) (hx : x.toNat < top.toNat - 104 ∨ top.toNat ≤ x.toNat) :
    Saved top slotOffs vs (M.setMem x v) :=
  Rv64mc.ProofF.RingSwitch.saved_frame h ((FrameW.refl (· = x) M).setMem rfl) fun c hc he => by
    have := Rv64mc.ProofF.RingSwitch.slot_toNat (top := top) htop hc; rw [he] at this; omega

/-- **What `memset(sp + 0x150, 0, 200)` keeps**: a word of the frame above its stack and below the array, or of the
state. -/
theorem memset_keep {env : EnvH} {L : Link} {top : Word} {regs : Reg → Word} {m M1 m1 : MachineState}
    (C : Ctx env L top regs m)
    (hf : ∀ a, ¬ StackW env (top + 0xfffffffffffffd80#64) (fun a => (top + 0xfffffffffffffed0#64).toNat / 8 * 8 ≤
      a.toNat ∧ a.toNat < (top + 0xfffffffffffffed0#64).toNat + (200#64).toNat) a → m1.getMem a = M1.getMem a)
    {x : Word} (hx : (top.toNat - 0x280 ≤ x.toNat ∧ x.toNat < top.toNat - 0x130) ∨ stateW regs x) :
    m1.getMem x = M1.getMem x := by
  obtain ⟨hsep, -, htop⟩ := C.sep
  have hroom := C.room
  have e1 : (top + 0xfffffffffffffd80#64).toNat = top.toNat - 0x280 := toNat_neg rfl (by omega)
  have e2 : (top + 0xfffffffffffffed0#64).toNat = top.toNat - 0x130 := toNat_neg rfl (by omega)
  refine hf x fun h => ?_
  simp only [StackW, e1, e2, show (200#64 : Word).toNat = 200 from rfl] at h
  have := C.al
  unfold stateW at hx
  omega

/-- `memset`'s write set within `LoopW`. -/
theorem memset_loopW {env : EnvH} {L : Link} {top : Word} {regs : Reg → Word} {m : MachineState}
    (C : Ctx env L top regs m) :
    ∀ a, StackW env (top + 0xfffffffffffffd80#64) (fun a => (top + 0xfffffffffffffed0#64).toNat / 8 * 8 ≤
      a.toNat ∧ a.toNat < (top + 0xfffffffffffffed0#64).toNat + (200#64).toNat) a → LoopW env top regs a := by
  obtain ⟨-, -, htop⟩ := C.sep
  have hroom := C.room
  have := C.al
  have e1 : (top + 0xfffffffffffffd80#64).toNat = top.toNat - 0x280 := toNat_neg rfl (by omega)
  have e2 : (top + 0xfffffffffffffed0#64).toNat = top.toNat - 0x130 := toNat_neg rfl (by omega)
  intro a h
  simp only [StackW, e1, e2, show (200#64 : Word).toNat = 200 from rfl] at h
  rcases h with h | h
  · exact .inl ⟨h.1, by omega⟩
  · exact .inr (.inr (.inl ⟨by omega, by omega⟩))

/-- `memset_keep` at a frame slot `top + c`, `0x130 < 2^64 - c ≤ 0x280`. -/
theorem memset_keep_slot {env : EnvH} {L : Link} {top : Word} {regs : Reg → Word} {m M1 m1 : MachineState}
    (C : Ctx env L top regs m)
    (hf : ∀ a, ¬ StackW env (top + 0xfffffffffffffd80#64) (fun a => (top + 0xfffffffffffffed0#64).toNat / 8 * 8 ≤
      a.toNat ∧ a.toNat < (top + 0xfffffffffffffed0#64).toNat + (200#64).toNat) a → m1.getMem a = M1.getMem a)
    {c : Word} {k : Nat} (hc : c.toNat + k = 2 ^ 64) (hk : 0x130 < k ∧ k ≤ 0x280) :
    m1.getMem (top + c) = M1.getMem (top + c) := by
  obtain ⟨-, -, htop⟩ := C.sep
  refine memset_keep C hf (.inl ?_)
  rw [toNat_neg hc (by omega)]; omega

/-- `memset_keep` at a lane of the state. -/
theorem memset_keep_lane {env : EnvH} {L : Link} {top : Word} {regs : Reg → Word} {m M1 m1 : MachineState}
    (C : Ctx env L top regs m)
    (hf : ∀ a, ¬ StackW env (top + 0xfffffffffffffd80#64) (fun a => (top + 0xfffffffffffffed0#64).toNat / 8 * 8 ≤
      a.toNat ∧ a.toNat < (top + 0xfffffffffffffed0#64).toNat + (200#64).toNat) a → m1.getMem a = M1.getMem a)
    {j : Nat} (hj : j < 25) :
    m1.getMem (regs .x10 + BitVec.ofNat 64 (8 * j)) = M1.getMem (regs .x10 + BitVec.ofNat 64 (8 * j)) := by
  obtain ⟨-, hfit, -⟩ := C.sep
  refine memset_keep C hf (.inr ?_)
  unfold stateW; rw [toNat_add_ofNat (by omega)]; omega

/-- The round constant's index, shifted to a byte offset. -/
theorem shl3 (n : Nat) : BitVec.ofNat 64 n <<< 3 = BitVec.ofNat 64 (8 * n) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega

/-- The round constant's address in the copy, as a number. -/
theorem rcA_toNat {top : Word} {c : Nat} (htop : 0x1f0 ≤ top.toNat) (hc : c < 24) :
    (top + 0xfffffffffffffe10#64 + BitVec.ofNat 64 (8 * c)).toNat = top.toNat - 0x1f0 + 8 * c := by
  rw [toNat_add_ofNat (by rw [toNat_neg (k := 0x1f0) rfl htop]; omega), toNat_neg (k := 0x1f0) rfl htop]

/-- The round counter's step. -/
theorem cnt_succ {k : Nat} (h0 : 0 < k) (h24 : k ≤ 24) :
    BitVec.ofNat 64 (24 - k) + 1#64 = BitVec.ofNat 64 (24 - (k - 1)) := by
  rw [show 24 - (k - 1) = 24 - k + 1 by omega, BitVec.ofNat_add]

/-- The round counter reaches `24` after the last round. -/
theorem cnt_last {k : Nat} (h0 : 0 < k) (h24 : k ≤ 24) (h : BitVec.ofNat 64 (24 - k) + 1#64 = 24#64) : k = 1 := by
  rw [cnt_succ h0 h24] at h
  have := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this
  omega

/-! ## The tables' ranges -/

/-- **A word of `env.data` lies in the static data's range**: one outside it could be changed keeping `Static`,
against `static_data` (the legacy `KeccakFT.data_static` over `EnvH`). -/
theorem data_static {env : EnvH} {m : MachineState} (hs : env.Static m) {q : Word × Word} (hq : q ∈ env.data) :
    env.staticLo.toNat ≤ q.1.toNat ∧ q.1.toNat < env.staticHi.toNat := by
  by_contra h
  have hs' := EnvH.static_setMem (a := q.1) (v := q.2 + 1) hs (by omega)
  have := env.static_data _ hs' q hq
  rw [MachineState.getMem_setMem_eq] at this
  exact absurd this (by bv_omega)

/-- **A table of `n` words in `env.data`**: 8-aligned and in a window. -/
theorem table_win {env : EnvH} {top : Word} {m : MachineState} (hW : WindowsH env top m) {d : Word}
    {ws : List Word} (hd : DataWords env d ws) (hn : 0 < ws.length) (hn' : ws.length ≤ 64) :
    d.toNat % 8 = 0 ∧ inWindow d (8 * ws.length) = true := by
  have h0 := hd 0 hn
  have h1 := hd (ws.length - 1) (by omega)
  simp only [Nat.mul_zero, BitVec.add_zero] at h0
  have w0 := hW.data_ok _ h0
  have w1 := hW.data_ok _ h1
  simp only [inWindow_iff] at w0 w1 ⊢
  have e : (d + BitVec.ofNat 64 (8 * (ws.length - 1))).toNat = d.toNat + 8 * (ws.length - 1) :=
    toNat_add_ofNat (by omega)
  simp only [e] at w1
  exact ⟨w0.2, by omega⟩

/-- **A table of `n` words in `env.data`**: 8-aligned, in a window, its last word below the static data's end, so
below an 8-aligned stack limit. -/
theorem table_range {env : EnvH} {top : Word} {m : MachineState} (hW : WindowsH env top m) (hs : env.Static m)
    (hsl : env.stackLimit.toNat % 8 = 0) {d : Word} {ws : List Word} (hd : DataWords env d ws) (hn : 0 < ws.length)
    (hn' : ws.length ≤ 64) :
    d.toNat % 8 = 0 ∧ inWindow d (8 * ws.length) = true ∧ d.toNat + 8 * ws.length ≤ env.stackLimit.toNat := by
  have h0 := hd 0 hn
  have h1 := hd (ws.length - 1) (by omega)
  simp only [Nat.mul_zero, BitVec.add_zero] at h0
  have w0 := hW.data_ok _ h0
  have w1 := hW.data_ok _ h1
  have s1 := data_static hs h1
  simp only [inWindow_iff] at w0 w1 ⊢
  have e : (d + BitVec.ofNat 64 (8 * (ws.length - 1))).toNat = d.toNat + 8 * (ws.length - 1) :=
    toNat_add_ofNat (by omega)
  simp only [e] at w1 s1
  have := env.layout
  exact ⟨w0.2, by omega, by omega⟩

/-- The `π` table: 8-aligned, in a window. -/
theorem Ctx.piWin {env : EnvH} {L : Link} {top : Word} {regs : Reg → Word} {m : MachineState}
    (C : Ctx env L top regs m) :
    (L.d_c200_f4afdee4.hi + L.d_c200_f4afdee4.lo).toNat % 8 = 0 ∧
      inWindow (L.d_c200_f4afdee4.hi + L.d_c200_f4afdee4.lo) 200 = true :=
  table_win C.win C.pi (by decide) (by decide)

/-- The `ρ` table: 8-aligned, in a window. -/
theorem Ctx.rhoWin {env : EnvH} {L : Link} {top : Word} {regs : Reg → Word} {m : MachineState}
    (C : Ctx env L top regs m) :
    (L.d_c100_179d68cc.hi + L.d_c100_179d68cc.lo).toNat % 8 = 0 ∧
      inWindow (L.d_c100_179d68cc.hi + L.d_c100_179d68cc.lo) 104 = true :=
  table_win C.win C.rho (by decide) (by decide)

/-- **`kf_frame C`**: `FrameW (LoopW …) M X` through the stores of `X` into the frame's slots and the state, each
store's place by `loopW_state0`, `loopW_state`, `loopW_slot` (no `omega`). -/
scoped macro "kf_frame " C:term : tactic => `(tactic| (
  repeat' (first | with_reducible refine Rv64mc.FrameW.setMem ?_ ?_ | with_reducible exact Rv64mc.FrameW.refl _ _)
  all_goals first
    | with_reducible exact Rv64mc.ProofF.Hash.KeccakF.loopW_state0 $C
    | with_reducible exact Rv64mc.ProofF.Hash.KeccakF.loopW_state $C (by decide)
    | with_reducible exact Rv64mc.ProofF.Hash.KeccakF.loopW_slot $C (by decide)))

/-- **`kf_static C`**: `env.Static X` through the stores of `X` into the frame's slots and the state. -/
scoped macro "kf_static " C:term : tactic => `(tactic| (
  repeat' (first
    | with_reducible refine Rv64mc.EnvH.static_setMem ?_ (Rv64mc.ProofF.Hash.KeccakF.loopW_static $C ?_)
    | with_reducible assumption)
  all_goals first
    | with_reducible exact Rv64mc.ProofF.Hash.KeccakF.loopW_state0 $C
    | with_reducible exact Rv64mc.ProofF.Hash.KeccakF.loopW_state $C (by decide)
    | with_reducible exact Rv64mc.ProofF.Hash.KeccakF.loopW_slot $C (by decide)))

/-- **`kf_read C`**: a read of a frame slot or of a lane of the state through the stores of a part, each passed by
its offset or by the frame's place apart from the state. -/
scoped macro "kf_read " C:term : tactic => `(tactic| (
  simp (disch := decide) only [Rv64mc.ProofF.RingSwitch.getMem_setMem_off,
    Rv64mc.ProofF.Hash.KeccakF.getMem_setMem_base_off, Rv64mc.ProofF.Hash.KeccakF.getMem_setMem_off_base,
    Rv64mc.ProofF.Hash.KeccakF.getMem_setMem_state_slot $C, Rv64mc.ProofF.Hash.KeccakF.getMem_setMem_state0_slot $C,
    Rv64mc.ProofF.Hash.KeccakF.getMem_setMem_slot_state $C, Rv64mc.ProofF.Hash.KeccakF.getMem_setMem_slot_state0 $C,
    RiscvZkvm.Rv64.MachineState.getMem_setMem_eq]))

end Rv64mc.ProofF.Hash.KeccakF
