/-
  Rv64mcFaithful.ProofF.BytecodeNew.Prefix

  **The prefix sums** of a `counting_sort` pass in `Bytecode::new` (labels 430 to 439): from the count loop's exit,
  `starts` turned into each key's first position (`plcG` with nothing placed), the pass counter `s10` (`x26`)
  incremented, the run reaches label 440. The loop's head is label 435, by `Total.loop` with the words left; the
  running sum rides in `a0`.

  ## Main definitions

  * `PreInv`, `PreOut`

  ## Main results

  * `pre_loop`, `pre_ok`
-/

import Rv64mcFaithful.ProofF.BytecodeNew.Count

namespace Rv64mc.ProofF.BytecodeNew

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.Proof.Bytecode.StartsB Rv64mc.Proof.Bytecode.CountingSortW
open Rv64mc.GenF.Verifier.Bytecode.Bytecode.New (Link tmpl)

/-- The registers a pass keeps from its head to its frees: the stack pointer, the allocator, the length and sizes,
the current copy, the pass counter (`c` its value), `s11`. -/
def Keep (R0 : Reg → Word) (c : Word) (R : Reg → Word) : Prop :=
  R .x2 = R0 .x2 ∧ R .x8 = R0 .x8 ∧ R .x9 = R0 .x9 ∧ R .x18 = R0 .x18 ∧ R .x19 = R0 .x19 ∧ R .x21 = R0 .x21 ∧
    R .x23 = R0 .x23 ∧ R .x26 = c ∧ R .x27 = R0 .x27

/-- The prefix sums' head (label 435) with `k + 1` words left. -/
def PreInv (env : EnvH) (P S : Word) (ps : List (Word × BitVec 16)) (j : Nat) (R0 : Reg → Word)
    (Me : MachineState) (k : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  Keep R0 (R0 .x26 + 1#64) R ∧ R .x22 = P ∧ R .x24 = S ∧ R .x25 = BitVec.ofNat 64 j <<< 3 ∧
    (R .x20).toNat = P.toNat + 16 * ps.length ∧ (R .x12).toNat = S.toNat + 2056 ∧
    ∃ b, b + k + 1 = 256 ∧ (R .x11).toNat = S.toNat + 8 + 8 * b ∧
      R .x10 = BitVec.ofNat 64 (preG (keyF j ps) ps.length b b) ∧
      StartsAt 256 M S (preG (keyF j ps) ps.length b) ∧ FrameW (blkW S.toNat 2056) Me M ∧ env.Static M ∧
      M.code = Me.code

/-- The prefix sums' exit (label 440): each word of `starts` its key's first position. -/
def PreOut (env : EnvH) (P S : Word) (ps : List (Word × BitVec 16)) (j : Nat) (R0 : Reg → Word)
    (Me : MachineState) (R : Reg → Word) (M : MachineState) : Prop :=
  Keep R0 (R0 .x26 + 1#64) R ∧ R .x22 = P ∧ R .x24 = S ∧ R .x25 = BitVec.ofNat 64 j <<< 3 ∧
    (R .x20).toNat = P.toNat + 16 * ps.length ∧
    StartsAt 256 M S (plcG (keyF j ps) ps.length 0) ∧ FrameW (blkW S.toNat 2056) Me M ∧ env.Static M ∧
    M.code = Me.code

set_option rv_sym.heap true in
/-- **The prefix sums' loop**, from its head (label 435) to label 440. -/
theorem pre_loop {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (_hL : L.WF p) {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame}
    {P S : Word} {ps : List (Word × BitVec 16)} {j : Nat} {R0 : Reg → Word} {Me : MachineState}
    (hS : InHeap env S.toNat 2056) {tw : Word} (hw : WindowsH env tw Me)
    (hx : ∀ R M, PreOut env P S ps j R0 Me R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 880, ret, top⟩ :: rest, R, M⟩) :
    ∀ k R M, PreInv env P S ps j R0 Me k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 870, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) (PreInv env P S ps j R0 Me) fun k R M hI ih => ?_
  have hlay := env.layout
  have hge := hw.heap_ge
  have hle := hw.heapEnd_le
  obtain ⟨-, -, -, -, h20, h12, b, hb, h11, h10, hst, hF, hSt, hcode⟩ := id hI
  have hS' := hS
  obtain ⟨hSb, hSt2, hS8⟩ := hS
  have hS64 : S.toNat + 8 * (256 + 1) < 2 ^ 64 := by omega
  have eA : R .x11 = S + BitVec.ofNat 64 (8 * (b + 1)) :=
    BitVec.eq_of_toNat_eq (by rw [h11, toNat_add_ofNat (by omega)]; omega)
  have hst' : StartsAt 256 (M.setMem (R .x11) (M.getMem (R .x11) + R .x10)) S
      (preG (keyF j ps) ps.length (b + 1)) := by
    rw [eA, hst _ (by omega), h10, add_ofNat]
    exact (hst.store hS64 (by omega)).congr fun c _ => preG_step _ _ b c
  have hv : M.getMem (R .x11) + R .x10 = BitVec.ofNat 64 (preG (keyF j ps) ps.length (b + 1) (b + 1)) := by
    rw [eA, hst _ (by omega), h10, add_ofNat, ← preG_step _ _ b (b + 1)]; simp
  have hF' := hF.setMem (a := R .x11) (v := M.getMem (R .x11) + R .x10) (by unfold blkW; omega)
  have hSt' := static_heap (env := env) hSt (a := R .x11) (v := M.getMem (R .x11) + R .x10) (by omega)
  have e8 : (R .x11 + 8#64).toNat = (R .x11).toNat + 8 := toNat_add_ofNat (by omega)
  rv_introT hI
  rv_symT hp stop [870, 880] with [_hL]
  all_goals try first
    | exact win_blk hw hS' (o := 8 + 8 * b) (by omega) (by omega)
    | exact noCode_blk hw hcode hS' (o := 8 + 8 * b) (by omega) (by omega) (by omega)
  · have hk0 : k ≠ 0 := fun h0 => hc (BitVec.eq_of_toNat_eq (by rw [e8, h12]; omega))
    exact ih (k - 1) _ _ (by omega) ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, h20,
      h12, b + 1, by omega, by simp only [Tactic.rf]; rw [e8]; omega, hv, hst', hF', hSt', by simp [hcode]⟩
  · have hb255 : b = 255 := by
      have := congrArg BitVec.toNat hc
      rw [e8, h12] at this
      omega
    subst hb255
    exact hx _ _ ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, h20,
      hst'.congr fun c hc => plcG_zero _ hc, hF', hSt', by simp [hcode]⟩

set_option rv_sym.heap true in
/-- **The prefix sums** (labels 430 to 439), from the count loop's exit to label 440. -/
theorem pre_ok {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (_hL : L.WF p) {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame}
    {P S : Word} {ps : List (Word × BitVec 16)} {j : Nat} {R0 : Reg → Word} {Me : MachineState}
    (hS : InHeap env S.toNat 2056) {tw : Word} (hw : WindowsH env tw Me)
    (hx : ∀ R M, PreOut env P S ps j R0 Me R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 880, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, CntOut env P S ps j R0 Me R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 860, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hI
  have hlay := env.layout
  have hge := hw.heap_ge
  have hle := hw.heapEnd_le
  obtain ⟨-, -, -, -, -, -, -, -, h24, -, -, -, h20, hst, hF, hSt, hcode⟩ := id hI
  have hS' := hS
  obtain ⟨hSb, hSt2, hS8⟩ := hS
  have h0 : M.getMem S = BitVec.ofNat 64 (preG (keyF j ps) ps.length 0 0) := by
    have := hst 0 (by omega)
    simp only [Nat.mul_zero, BitVec.add_zero] at this
    rw [this, preG_zero]
  rv_introT hI
  rv_symT hp stop [870] with [_hL]
  all_goals try exact win_blk hw hS' (o := 0) rfl (by omega)
  refine pre_loop hp _hL hS' hw hx 255 _ _ ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, h20, ?_, 0,
    rfl, ?_, h0, hst.congr fun c _ => preG_zero _ _ c, hF, hSt, hcode⟩
  · simp only [Tactic.rf]; rw [toNat_add_ofNat (by omega)]
  · simp only [Tactic.rf]; rw [toNat_add_ofNat (by omega)]

end Rv64mc.ProofF.BytecodeNew

/-- info: 'Rv64mc.ProofF.BytecodeNew.pre_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.BytecodeNew.pre_ok
