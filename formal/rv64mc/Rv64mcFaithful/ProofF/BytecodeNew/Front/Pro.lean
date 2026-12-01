/-
  Rv64mcFaithful.ProofF.BytecodeNew.Front.Pro

  **The prologue and the validation's entry** of `Bytecode::new` (labels 0 to 86): the thirteen callee-saved
  registers stored (`saves`, `Saved`), then `is_valid_encoding_of_a_leanisa_program`'s checks of the length:
  `n.is_power_of_two()` (labels 14 to 17, the legacy `pow2_iff`) and `len == n << 4 && n <= 2^30` (18 to 25,
  `shape_iff`), either failing to `Err` (label 236, `VErr`), then the sixteen slots' bases and bounds into registers
  and frame slots, to the loop's head with nothing checked (`VI` at `j = 0`). `valid_ok` composes it with
  `Valid.loop_ok`: from the entry to `Err` or to the IV (label 255, `VOk`).

  The computed values are normalized to `BitVec.ofNat` of a number (`shl`, `mulc`, `subn`, `subadd`) and compared
  with the invariant's by `omega`.

  ## Main definitions

  * `saves`, `PFrame`

  ## Main results

  * `pro_ok`, `valid_ok`
-/

import Rv64mcFaithful.ProofF.BytecodeNew.Front.Valid

namespace Rv64mc.ProofF.BytecodeNew.Front

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.BytecodeNew
open Rv64mc.Model
open Rv64mc.Proof.Bytecode.IsValidEncoding (pow2_iff shape_iff shr4)
open Rv64mc.Proof.Bytecode.StartsB (add_ofNat)
open Rv64mc.GenF.Verifier.Bytecode.Bytecode.New (Link tmpl)

/-- The prologue's memory: the thirteen callee-saved registers at `sp + 0xc8` to `sp + 0x128` (labels 1 to 13). -/
def saves (sp : Word) (regs : Reg → Word) (m : MachineState) : MachineState :=
  ((((((((((((m.setMem (sp + 296#64) (regs .x1)).setMem (sp + 288#64) (regs .x8)).setMem (sp + 280#64)
    (regs .x9)).setMem (sp + 272#64) (regs .x18)).setMem (sp + 264#64) (regs .x19)).setMem (sp + 256#64)
    (regs .x20)).setMem (sp + 248#64) (regs .x21)).setMem (sp + 240#64) (regs .x22)).setMem (sp + 232#64)
    (regs .x23)).setMem (sp + 224#64) (regs .x24)).setMem (sp + 216#64) (regs .x25)).setMem (sp + 208#64)
    (regs .x26)).setMem (sp + 200#64) (regs .x27)

/-- **The prologue's effect** from the entry memory `m` to `M0`: only the frame `[stackLimit, sp + 0x130)` written,
the callee-saved registers `Saved`, the static data and the code kept. -/
def PFrame (env : EnvH) (sp : Word) (regs : Reg → Word) (m M0 : MachineState) : Prop :=
  FrameW (fun a => env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < sp.toNat + 0x130) m M0 ∧ Saved sp regs M0 ∧
    env.Static M0 ∧ M0.code = m.code

theorem getMem_setMem_off {M : MachineState} {t c d v : Word} (h : c ≠ d) :
    (M.setMem (t + d) v).getMem (t + c) = M.getMem (t + c) :=
  MachineState.getMem_setMem_ne fun he => h ((BitVec.add_right_inj t).1 he)

theorem shl {x k : Nat} (h : x * 2 ^ k < 2 ^ 64) : BitVec.ofNat 64 x <<< k = BitVec.ofNat 64 (x * 2 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  have : x ≤ x * 2 ^ k := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos k)
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, toNat_ofNat_lt (by omega), toNat_ofNat_lt h, Nat.mod_eq_of_lt h]

theorem mulc (x y : Nat) : BitVec.ofNat 64 x * BitVec.ofNat 64 y = BitVec.ofNat 64 (x * y) :=
  (BitVec.ofNat_mul x y).symm

theorem subn {x y : Nat} (hx : x < 2 ^ 64) (h : y ≤ x) :
    BitVec.ofNat 64 x - BitVec.ofNat 64 y = BitVec.ofNat 64 (x - y) :=
  BitVec.ofNat_sub_ofNat_of_le x y (by omega) h

theorem subadd {b : Word} {x y : Nat} (h : x ≤ y) :
    b - BitVec.ofNat 64 x + BitVec.ofNat 64 y = b + BitVec.ofNat 64 (y - x) := by
  rw [show y = x + (y - x) by omega, ← add_ofNat, ← BitVec.add_assoc, BitVec.sub_add_cancel,
    show x + (y - x) - x = y - x by omega]

theorem addb {b : Word} (x y : Nat) : b + (BitVec.ofNat 64 x + BitVec.ofNat 64 y) = b + BitVec.ofNat 64 (x + y) := by
  rw [add_ofNat]

/-- **The length's checks failing make the words invalid.** -/
theorem valid_false_len {ws : List Word} (h : ¬ ((ws.length / 16).isPowerOfTwo ∧ ws.length % 16 = 0 ∧
    ws.length < 17179869200)) : validEncodingRust ws = false := by
  rw [Rv64mc.Proof.Bytecode.IsValidEncoding.valid_eq, Bool.and_eq_false_iff]
  exact Or.inl (decide_eq_false h)

/-- The words kept by the prologue (they lie outside the frame). -/
theorem WordsIn.keep {env : EnvH} {sp base : Word} {ws : List Word} {m M : MachineState} (h : WordsIn env sp m base ws)
    (hf : FrameW (fun a => env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < sp.toNat + 0x130) m M) :
    WordsIn env sp M base ws := by
  have hfit := h.fit
  refine ⟨h.al, h.fit, h.win, fun k hk => ?_, h.prot⟩
  rw [hf _ (h.prot _ (by rw [toNat_off (by omega)]; omega) (by rw [toNat_off (by omega)]; omega))]
  exact h.val k hk

set_option hygiene false in
/-- A computed register or slot value, normalized and compared with the invariant's. -/
local macro "nval" : tactic => `(tactic| (
  simp (disch := omega) only [shr4, shl, mulc, subn, subadd, BitVec.add_assoc, addb, add_ofNat, BitVec.add_zero]
  first | rfl | (congr 1; omega) | (congr 2; omega)))

set_option linter.unusedSimpArgs false in
set_option rv_sym.heap true in
/-- **The prologue and the length's checks** (labels 0 to 86): to `Err` (label 236) where the length is not `16 n`
with `n` a power of two at most `2^30`, else to the validation loop's head with nothing checked. -/
theorem pro_ok {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (_hL : L.WF p) {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame}
    {sp res base : Word} {ws : List Word} {regs : Reg → Word} {m : MachineState}
    (h2 : regs .x2 = sp + 0x130#64) (h10 : regs .x10 = res) (h11 : regs .x11 = base)
    (h12 : regs .x12 = BitVec.ofNat 64 ws.length) (hW : WordsIn env sp m base ws) (hw : WindowsH env sp m)
    (hsl : env.stackLimit.toNat ≤ sp.toNat) (hsp : sp.toNat + 0x130 ≤ 0xc0000000) (hsp16 : sp.toNat % 16 = 0)
    (hst : env.Static m)
    (herr : ∀ M0 R M, PFrame env sp regs m M0 → VErr env sp res ws M0 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 472, ret, top⟩ :: rest, R, M⟩)
    (hloop : ∀ M0 R M, PFrame env sp regs m M0 → VI env sp res base ws (ws.length / 16) M0 0 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 174, ret, top⟩ :: rest, R, M⟩) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 0, ret, top⟩ :: rest, regs, m⟩ := by
  have hfit := hW.fit
  have hL64 : ws.length < 2 ^ 64 := by omega
  have hR : regs .x2 = sp + 0x130#64 ∧ regs .x10 = res ∧ regs .x11 = base ∧
    regs .x12 = BitVec.ofNat 64 ws.length := ⟨h2, h10, h11, h12⟩
  have e : ∀ c : Nat, c < 0x130 → (sp + BitVec.ofNat 64 c).toNat = sp.toNat + c := fun c hc =>
    toNat_off (by omega)
  have pf : PFrame env sp regs m (saves sp regs m) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold saves
      repeat' refine FrameW.setMem ?_ ⟨by rw [e _ (by norm_num)]; omega, by rw [e _ (by norm_num)]; omega⟩
      exact FrameW.refl _ _
    · unfold saves
      simp (disch := decide) only [Saved, getMem_setMem_off, MachineState.getMem_setMem_eq, and_true]
    · unfold saves
      repeat' refine EnvH.static_setMem_stack ?_ (by rw [e _ (by norm_num)]; omega)
      exact hst
    · unfold saves; simp only [MachineState.code_setMem]
  rv_introT hR
  rv_symTH hp stop [174, 472] with []
  all_goals simp only [shr4 hL64] at *
  -- not a power of two
  · refine herr _ _ _ pf ⟨?_, rfl, rfl, FrameW.refl _ _, pf.2.2.1, rfl⟩
    exact valid_false_len fun h => absurd ((pow2_iff (by omega)).2 h.1) (BitVec.not_lt.2 hc)
  -- not `16 n` words, or too many
  · refine herr _ _ _ pf ⟨?_, rfl, rfl, FrameW.refl _ _, pf.2.2.1, rfl⟩
    exact valid_false_len fun h => (shape_iff (by omega)).2 ⟨h.2.1, h.2.2⟩ hc
  all_goals have hpow := (pow2_iff (by omega)).1 hc_1
  all_goals obtain ⟨h16, hb⟩ := (shape_iff (by omega)).1 hc_2
  all_goals have hN0 : 0 < ws.length / 16 := hpow.elim fun k hk => hk ▸ Nat.two_pow_pos k
  -- the impossible orders of `len`, `2 n` and `3 n`
  all_goals try (
    exfalso
    revert hc
    simp (disch := omega) only [shl, add_ofNat, BitVec.le_def, BitVec.lt_def, toNat_ofNat_lt]
    omega)
  all_goals try (
    exfalso
    revert hc_3
    simp (disch := omega) only [shl, add_ofNat, BitVec.le_def, BitVec.lt_def, toNat_ofNat_lt]
    omega)
  -- the loop's head with nothing checked
  have hlen : ws.length = 16 * (ws.length / 16) := by omega
  refine hloop _ _ _ pf ⟨hlen, hN0, ?_, ?_, fun pc hpc => absurd hpc (by omega), ⟨?_, ?_, ?_⟩, hW.keep pf.1, hb,
    hsp, hsp16, hpow, hw.after pf.2.2.2, hsl⟩
  · simp only [VRegs, Tactic.rf, true_and, and_true]
    repeat' apply And.intro
    all_goals nval
  · simp only [VSlots]
    simp (disch := decide) only [getMem_setMem_off, MachineState.getMem_setMem_eq, true_and, and_true]
    repeat' apply And.intro
    all_goals nval
  · iterate 9 refine FrameW.setMem ?_ ⟨by rw [e _ (by norm_num)]; omega, by rw [e _ (by norm_num)]; omega⟩
    exact FrameW.refl _ _
  · rv_staticTH
  · simp only [saves, MachineState.code_setMem]

/-- **The prologue and the validation** (labels 0 to 235): from the entry to `Err` (label 236) exactly where the
Model's `validEncodingRust` is false, else to the IV (label 255). -/
theorem valid_ok {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame}
    {sp res base : Word} {ws : List Word} {regs : Reg → Word} {m : MachineState}
    (h2 : regs .x2 = sp + 0x130#64) (h10 : regs .x10 = res) (h11 : regs .x11 = base)
    (h12 : regs .x12 = BitVec.ofNat 64 ws.length) (hW : WordsIn env sp m base ws) (hw : WindowsH env sp m)
    (hsl : env.stackLimit.toNat ≤ sp.toNat) (hsp : sp.toNat + 0x130 ≤ 0xc0000000) (hsp16 : sp.toNat % 16 = 0)
    (hst : env.Static m)
    (herr : ∀ M0 R M, PFrame env sp regs m M0 → VErr env sp res ws M0 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 472, ret, top⟩ :: rest, R, M⟩)
    (hok : ∀ M0 R M, PFrame env sp regs m M0 → VOk env sp res base ws M0 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 510, ret, top⟩ :: rest, R, M⟩) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 0, ret, top⟩ :: rest, regs, m⟩ :=
  pro_ok hp hL h2 h10 h11 h12 hW hw hsl hsp hsp16 hst herr fun M0 R M hP hI =>
    loop_ok hp hL (herr M0 · · hP) (hok M0 · · hP) (ws.length / 16 - 1) 0 R M (by have := hI.2.1; omega) hI

end Rv64mc.ProofF.BytecodeNew.Front

/-- info: 'Rv64mc.ProofF.BytecodeNew.Front.valid_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.BytecodeNew.Front.valid_ok
