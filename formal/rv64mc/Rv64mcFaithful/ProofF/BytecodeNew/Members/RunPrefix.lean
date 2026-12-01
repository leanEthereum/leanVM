/-
  Rv64mcFaithful.ProofF.BytecodeNew.Members.RunPrefix

  The second `counting_sort`'s prefix sums in `Bytecode::new`'s `block_members` (labels 641 to 651): over `starts`
  (`n + 2` words at `S`, `K = n + 1` keys), each word from the second on raised by the running sum, from the count
  loop's exit (or, with no group, from `starts`' allocation) to label 652 with each word its key's first position
  (`StartsB.plcG` with nothing placed), writing only `starts`.

  ## Main definitions

  * `PreI`, `PreO`

  ## Main results

  * `pre2_ok`
-/

import Rv64mcFaithful.ProofF.BytecodeNew.Members.RunCount

namespace Rv64mc.ProofF.BytecodeNew.Members

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.Heap.BlockMembers Rv64mc.ProofF.Heap
open Rv64mc.Proof.Bytecode.StartsB Rv64mc.Proof.Bytecode.CountingSortW
open Rv64mc.GenF.Verifier.Bytecode.Bytecode.New (Link tmpl)

/-- **The prefix sums' head** (label 647), `k + 1` of the `n + 1` words left, `b` done. -/
def PreI (env : EnvH) (n N : Nat) (f : Nat → Nat) (R0 : Reg → Word) (Me : MachineState) (k : Nat) (R : Reg → Word)
    (M : MachineState) : Prop :=
  KeepS R0 R ∧ R .x18 = BitVec.ofNat 64 (n + 1) ∧ (R .x12).toNat = (R0 .x27).toNat + 8 * (n + 2) ∧
    ∃ b, b + k + 1 = n + 1 ∧ (R .x11).toNat = (R0 .x27).toNat + 8 + 8 * b ∧
      R .x10 = BitVec.ofNat 64 (preG f N b b) ∧ StartsAt (n + 1) M (R0 .x27) (preG f N b) ∧
      FrameW (blkW (R0 .x27).toNat (8 * (n + 2))) Me M ∧ env.Static M ∧ M.code = Me.code

/-- **The prefix sums' exit** (label 652). -/
def PreO (env : EnvH) (n N : Nat) (f : Nat → Nat) (R0 : Reg → Word) (Me : MachineState) (R : Reg → Word)
    (M : MachineState) : Prop :=
  KeepS R0 R ∧ R .x18 = BitVec.ofNat 64 (n + 1) ∧ StartsAt (n + 1) M (R0 .x27) (plcG f N 0) ∧
    FrameW (blkW (R0 .x27).toNat (8 * (n + 2))) Me M ∧ env.Static M ∧ M.code = Me.code

set_option rv_sym.heap true in
/-- **The prefix sums' loop**, from its head (label 647) to label 652. -/
theorem pre2_loop {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (_hL : L.WF p) {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame}
    {n N : Nat} {f : Nat → Nat} {R0 : Reg → Word} {Me : MachineState} (hn : n ≤ 16384)
    (hS : InHeap env (R0 .x27).toNat (8 * (n + 2))) {tw : Word} (hw : WindowsH env tw Me)
    (hx : ∀ R M, PreO env n N f R0 Me R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1304, ret, top⟩ :: rest, R, M⟩) :
    ∀ k R M, PreI env n N f R0 Me k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1294, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) (PreI env n N f R0 Me) fun k R M hI ih => ?_
  have hlay := env.layout
  have hle := hw.heapEnd_le
  obtain ⟨-, r18, h12, b, hb, h11, h10, hst, hF, hSt, hcode⟩ := id hI
  obtain ⟨hSb, hSt2, hS8⟩ := hS
  have hS64 : (R0 .x27).toNat + 8 * (n + 1 + 1) < 2 ^ 64 := by omega
  have eA : R .x11 = R0 .x27 + BitVec.ofNat 64 (8 * (b + 1)) :=
    BitVec.eq_of_toNat_eq (by rw [h11, toNat_add_ofNat (by omega)]; omega)
  have hst' : StartsAt (n + 1) (M.setMem (R .x11) (M.getMem (R .x11) + R .x10)) (R0 .x27) (preG f N (b + 1)) := by
    rw [eA, hst _ (by omega), h10, add_ofNat]
    exact (hst.store hS64 (by omega)).congr fun c _ => preG_step _ _ b c
  have hv : M.getMem (R .x11) + R .x10 = BitVec.ofNat 64 (preG f N (b + 1) (b + 1)) := by
    rw [eA, hst _ (by omega), h10, add_ofNat, ← preG_step _ _ b (b + 1)]; simp
  have hF' := hF.setMem (a := R .x11) (v := M.getMem (R .x11) + R .x10) (by unfold blkW; omega)
  have hSt' := static_heap (env := env) hSt (a := R .x11) (v := M.getMem (R .x11) + R .x10) (by omega)
  have e8 : (R .x11 + 8#64).toNat = (R .x11).toNat + 8 := toNat_add_ofNat (by omega)
  rv_introT hI
  rv_symTH hp stop [1294, 1304] with [_hL]
  · have hk0 : k ≠ 0 := fun h0 => hc (BitVec.eq_of_toNat_eq (by rw [e8, h12]; omega))
    exact ih (k - 1) _ _ (by omega) ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl,
      h12, b + 1, by omega, by simp only [Tactic.rf]; rw [e8]; omega, hv, hst', hF', hSt', by simp [hcode]⟩
  · have hbn : b = n := by
      have := congrArg BitVec.toNat hc
      rw [e8, h12] at this
      omega
    subst hbn
    exact hx _ _ ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl,
      hst'.congr fun c hc => plcG_zero _ hc, hF', hSt', by simp [hcode]⟩

set_option rv_sym.heap true in
/-- **The prefix sums** (labels 641 to 651), from the counts of all `N` items (`cntG f N`) to label 652. -/
theorem pre2_ok {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (_hL : L.WF p) {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame}
    {n N : Nat} {f : Nat → Nat} {R0 : Reg → Word} {Me : MachineState} {sp : Word} (hn : n ≤ 16384)
    (hsl : env.stackLimit.toNat ≤ sp.toNat) (htop : sp.toNat + 0xc8 ≤ 0xc0000000) (hal : sp.toNat % 16 = 0)
    (hS : InHeap env (R0 .x27).toNat (8 * (n + 2))) {tw : Word} (hw : WindowsH env tw Me)
    (hx : ∀ R M, PreO env n N f R0 Me R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1304, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, KeepS R0 R → R .x2 = sp → R .x18 = BitVec.ofNat 64 n →
      M.getMem (sp + 80#64) = BitVec.ofNat 64 (8 * n) → StartsAt (n + 1) M (R0 .x27) (cntG f N) →
      FrameW (blkW (R0 .x27).toNat (8 * (n + 2))) Me M → env.Static M → M.code = Me.code →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1282, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hK r2 r18 h50 hst hF hSt hcode
  have hlay := env.layout
  have hle := hw.heapEnd_le
  obtain ⟨k2, k8, k9, k19, k20, k21, k22, k23, k24, k25, k26, k27⟩ := hK
  have hS' := hS
  obtain ⟨hSb, hSt2, hS8⟩ := hS
  have e80 : (sp + 80#64).toNat = sp.toNat + 80 := toNat_add_ofNat (by omega)
  rv_introT r2
  rv_symTH hp stop [1294] with [_hL]
  refine pre2_loop hp _hL hn hS' hw hx n _ _ ?_
  refine ⟨?_, ?_, ?_, 0, by omega, ?_, ?_, hst.congr fun c _ => preG_zero _ _ c, hF, hSt, hcode⟩
  · exact ⟨by rw [← k2]; exact (by assumption : R .x2 = sp).symm, k8, k9, k19, k20, k21, k22, k23, k24, k25, k26, k27⟩
  · show R .x18 + 1#64 = _; rw [r18]; exact (BitVec.ofNat_add n 1).symm
  · show (R .x27 + M.getMem (sp + 80#64) + 16#64).toNat = _
    rw [h50, k27, toNat_add_ofNat (by rw [toNat_add_ofNat (by omega)]; omega), toNat_add_ofNat (by omega)]
    omega
  · show (R .x27 + 8#64).toNat = _; rw [k27, toNat_add_ofNat (by omega)]
  · show (0#64 : Word) = _
    rw [← preG_zero]; simp [cntG]

end Rv64mc.ProofF.BytecodeNew.Members

/-! ## Axioms -/

/-- info: 'Rv64mc.ProofF.BytecodeNew.Members.pre2_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.BytecodeNew.Members.pre2_ok
