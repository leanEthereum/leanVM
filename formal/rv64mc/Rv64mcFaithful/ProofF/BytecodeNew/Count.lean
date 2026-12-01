/-
  Rv64mcFaithful.ProofF.BytecodeNew.Count

  **The count loop** of a `counting_sort` pass in `Bytecode::new` (labels 420 to 429, `starts[key(item) + 1] += 1`
  over the current copy's `m` pairs): from its head with the first `i` items counted, the run reaches the prefix sums
  (label 430) with every item counted (`StartsB.cntG`), writing only `starts`. The loop is `Total.loop` with the items
  left; the key is the Model's `byteKey j` (`key_eq`), read from the copy, which the stores into `starts` keep.

  ## Main definitions

  * `CntInv`, `CntOut`

  ## Main results

  * `cnt_ok`
-/

import Rv64mcFaithful.ProofF.BytecodeNew.Defs

namespace Rv64mc.ProofF.BytecodeNew

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.Proof.Bytecode.StartsB Rv64mc.Proof.Bytecode.CountingSortW
open Rv64mc.Spec.Transcript (ArrayAt)
open Rv64mc.Proof.Bytecode.CountingSortPairsW (PairAt)
open Rv64mc.GenF.Verifier.Bytecode.Bytecode.New (Link tmpl)

/-- The count loop's head (label 420) with `k + 1` items left. -/
def CntInv (env : EnvH) (P S : Word) (ps : List (Word × BitVec 16)) (j : Nat) (R0 : Reg → Word)
    (Me : MachineState) (k : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  R .x2 = R0 .x2 ∧ R .x8 = R0 .x8 ∧ R .x9 = R0 .x9 ∧ R .x18 = R0 .x18 ∧ R .x19 = R0 .x19 ∧ R .x21 = R0 .x21 ∧
    R .x22 = P ∧ R .x23 = R0 .x23 ∧ R .x24 = S ∧ R .x25 = BitVec.ofNat 64 j <<< 3 ∧ R .x26 = R0 .x26 ∧
    R .x27 = R0 .x27 ∧ (R .x20).toNat = P.toNat + 16 * ps.length ∧
    ∃ i, i + k + 1 = ps.length ∧ (R .x10).toNat = P.toNat + 16 * i ∧
      StartsAt 256 M S (cntG (keyF j ps) i) ∧ FrameW (blkW S.toNat 2056) Me M ∧ env.Static M ∧ M.code = Me.code

/-- The count loop's exit (label 430): every item counted. -/
def CntOut (env : EnvH) (P S : Word) (ps : List (Word × BitVec 16)) (j : Nat) (R0 : Reg → Word)
    (Me : MachineState) (R : Reg → Word) (M : MachineState) : Prop :=
  R .x2 = R0 .x2 ∧ R .x8 = R0 .x8 ∧ R .x9 = R0 .x9 ∧ R .x18 = R0 .x18 ∧ R .x19 = R0 .x19 ∧ R .x21 = R0 .x21 ∧
    R .x22 = P ∧ R .x23 = R0 .x23 ∧ R .x24 = S ∧ R .x25 = BitVec.ofNat 64 j <<< 3 ∧ R .x26 = R0 .x26 ∧
    R .x27 = R0 .x27 ∧ (R .x20).toNat = P.toNat + 16 * ps.length ∧
    StartsAt 256 M S (cntG (keyF j ps) ps.length) ∧ FrameW (blkW S.toNat 2056) Me M ∧ env.Static M ∧
    M.code = Me.code

set_option rv_sym.heap true in
/-- **The count loop** (labels 420 to 429): from its head to the prefix sums (label 430), `starts` counting every
item's key. -/
theorem cnt_ok {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (_hL : L.WF p) {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame}
    {P S : Word} {ps : List (Word × BitVec 16)} {j : Nat} {R0 : Reg → Word} {Me : MachineState}
    (hA : ArrayAt 16 PairAt Me P ps) (hP : InHeap env P.toNat (16 * ps.length))
    (hS : InHeap env S.toNat 2056) (hd : P.toNat + 16 * ps.length ≤ S.toNat ∨ S.toNat + 2056 ≤ P.toNat)
    {tw : Word} (hw : WindowsH env tw Me)
    (hx : ∀ R M, CntOut env P S ps j R0 Me R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 860, ret, top⟩ :: rest, R, M⟩) :
    ∀ k R M, CntInv env P S ps j R0 Me k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 840, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) (CntInv env P S ps j R0 Me) fun k R M hI ih => ?_
  have hlay := env.layout
  have hge := hw.heap_ge
  have hle := hw.heapEnd_le
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, h20, i', hi, h10, hst, hF, hSt, hcode⟩ := id hI
  have hP' := hP
  have hS' := hS
  obtain ⟨hPb, hPt, hP8⟩ := hP
  obtain ⟨hSb, hSt2, hS8⟩ := hS
  have hS64 : S.toNat + 8 * (256 + 1) < 2 ^ 64 := by omega
  have hil : i' < ps.length := by omega
  have hx10 : R .x10 = P + BitVec.ofNat 64 (16 * i') :=
    BitVec.eq_of_toNat_eq (by rw [h10, toNat_add_ofNat (by omega)])
  have hw0 : M.getMem (R .x10) = ps[i'].1 := by
    rw [getMem_blk hF (by rw [h10]; omega), hx10]; exact (hA i' hil).1
  have hkey : (M.getMem (R .x10) >>> ((BitVec.ofNat 64 j <<< 3) &&& 63#64).toNat &&& 255#64).toNat =
      keyF j ps i' := by
    rw [key_eq j _ ps[i'].2, hw0, keyF, fk_of_lt _ hil]
  have hK := byte_le (M.getMem (R .x10) >>> ((BitVec.ofNat 64 j <<< 3) &&& 63#64).toNat)
  have eA := start1_toNat (S := S) (by omega) hK
  have hst' : StartsAt 256 (M.setMem (S + (M.getMem (R .x10) >>> ((BitVec.ofNat 64 j <<< 3) &&& 63#64).toNat &&&
      255#64) <<< 3 + 8#64) (M.getMem (S + (M.getMem (R .x10) >>> ((BitVec.ofNat 64 j <<< 3) &&& 63#64).toNat &&&
      255#64) <<< 3 + 8#64) + 1#64)) S (cntG (keyF j ps) (i' + 1)) := by
    rw [Rv64mc.Proof.Bytecode.CountingSortPairsB.addrK1, hst _ (by omega), add_ofNat]
    refine (hst.store hS64 (by omega)).congr fun c _ => ?_
    rw [hkey]
    exact cntG_step _ i' c
  have hF' := hF.setMem (a := S + (M.getMem (R .x10) >>> ((BitVec.ofNat 64 j <<< 3) &&& 63#64).toNat &&&
      255#64) <<< 3 + 8#64) (v := M.getMem (S + (M.getMem (R .x10) >>> ((BitVec.ofNat 64 j <<< 3) &&& 63#64).toNat
      &&& 255#64) <<< 3 + 8#64) + 1#64) (by unfold blkW; rw [eA]; omega)
  have hSt' := static_heap (env := env) hSt (a := S + (M.getMem (R .x10) >>> ((BitVec.ofNat 64 j <<< 3) &&&
      63#64).toNat &&& 255#64) <<< 3 + 8#64) (v := M.getMem (S + (M.getMem (R .x10) >>> ((BitVec.ofNat 64 j <<< 3)
      &&& 63#64).toNat &&& 255#64) <<< 3 + 8#64) + 1#64) (by rw [eA]; omega)
  have e16 : (R .x10 + 16#64).toNat = (R .x10).toNat + 16 := toNat_add_ofNat (by omega)
  rv_introT hI
  rv_symT hp stop [840, 860] with [_hL]
  all_goals try first
    | exact win_blk hw hP' h10 (by omega)
    | exact win_blk hw hS' eA (by omega)
    | exact noCode_blk hw hcode hS' eA (by omega) (by omega)
  · have hk0 : k ≠ 0 := fun h0 => hc (BitVec.eq_of_toNat_eq (by rw [e16, h20]; omega))
    exact ih (k - 1) _ _ (by omega) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, h20, i' + 1,
      by omega, by simp only [Tactic.rf]; rw [e16]; omega, hst', hF', hSt', by simp [hcode]⟩
  · have hjn : i' + 1 = ps.length := by
      have := congrArg BitVec.toNat hc
      rw [e16, h20] at this
      omega
    exact hx _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, h20, hjn ▸ hst', hF', hSt',
      by simp [hcode]⟩

end Rv64mc.ProofF.BytecodeNew

/-- info: 'Rv64mc.ProofF.BytecodeNew.cnt_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.BytecodeNew.cnt_ok
