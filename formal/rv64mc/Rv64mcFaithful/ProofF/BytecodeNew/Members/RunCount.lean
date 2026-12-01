/-
  Rv64mcFaithful.ProofF.BytecodeNew.Members.RunCount

  The second `counting_sort`'s count loop in `Bytecode::new`'s `block_members` (labels 626 to 640): over the order
  `0 .. d - 1` (at `O`), `starts[len(members[index].1) + 1] += 1`, each key read at `q + 32 index + 24` and at most
  `n`, so neither bounds check fails; from the head with `j` counted to the prefix sums (label 641) with every index
  counted (`StartsB.cntG`), writing only `starts`.

  ## Main definitions

  * `CntI`, `CntO`

  ## Main results

  * `cnt2_ok`
-/

import Rv64mcFaithful.ProofF.BytecodeNew.Members.RunStarts

namespace Rv64mc.ProofF.BytecodeNew.Members

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.Heap.BlockMembers Rv64mc.ProofF.Heap
open Rv64mc.Proof.Bytecode.StartsB Rv64mc.Proof.Bytecode.CountingSortW
open Rv64mc.GenF.Verifier.Bytecode.Bytecode.New (Link tmpl)

/-- The registers the second sort keeps from `starts`' allocation to its placement. -/
def KeepS (R0 R : Reg → Word) : Prop :=
  R .x2 = R0 .x2 ∧ R .x8 = R0 .x8 ∧ R .x9 = R0 .x9 ∧ R .x19 = R0 .x19 ∧ R .x20 = R0 .x20 ∧ R .x21 = R0 .x21 ∧
    R .x22 = R0 .x22 ∧ R .x23 = R0 .x23 ∧ R .x24 = R0 .x24 ∧ R .x25 = R0 .x25 ∧ R .x26 = R0 .x26 ∧ R .x27 = R0 .x27

/-- **The count loop's head** (label 626), `k + 1` of the `d` indices left, `j` counted. -/
def CntI (env : EnvH) (O : Word) (d n : Nat) (ky : Nat → Nat) (R0 : Reg → Word) (Me : MachineState) (k : Nat)
    (R : Reg → Word) (M : MachineState) : Prop :=
  KeepS R0 R ∧ R .x18 = R0 .x18 ∧
    ∃ j, j + k + 1 = d ∧ R .x11 = BitVec.ofNat 64 (8 * (k + 1)) ∧ (R .x12).toNat = O.toNat + 8 * j ∧
      StartsAt (n + 1) M (R0 .x27) (cntG (fk ky (List.range d)) j) ∧
      FrameW (blkW (R0 .x27).toNat (8 * (n + 2))) Me M ∧ env.Static M ∧ M.code = Me.code

/-- **The count loop's exit** (label 641): every index counted. -/
def CntO (env : EnvH) (d n : Nat) (ky : Nat → Nat) (R0 : Reg → Word) (Me : MachineState) (R : Reg → Word)
    (M : MachineState) : Prop :=
  KeepS R0 R ∧ R .x18 = R0 .x18 ∧ StartsAt (n + 1) M (R0 .x27) (cntG (fk ky (List.range d)) d) ∧
    FrameW (blkW (R0 .x27).toNat (8 * (n + 2))) Me M ∧ env.Static M ∧ M.code = Me.code

theorem addr5 (x : Word) {a : Nat} (_ha : 32 * a < 2 ^ 64) :
    x + BitVec.ofNat 64 a <<< 5 + 24#64 = x + BitVec.ofNat 64 (32 * a) + 24#64 := by
  congr 2
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

theorem addr3 (s : Word) {a : Nat} (_ha : 8 * (a + 1) < 2 ^ 64) :
    s + (BitVec.ofNat 64 a + 1#64) <<< 3 = s + BitVec.ofNat 64 (8 * (a + 1)) := by
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  simp only [BitVec.toNat_ofNat]
  omega

theorem ofNat_le {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BitVec.ofNat 64 a ≤ BitVec.ofNat 64 b ↔ a ≤ b := by
  rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

theorem ofNat_lt {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BitVec.ofNat 64 a < BitVec.ofNat 64 b ↔ a < b := by
  rw [BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

/-- `x - 8` on a word holding a multiple of 8 at least 8. -/
theorem sub8 {k : Nat} (_hk : 8 * (k + 2) < 2 ^ 64) :
    BitVec.ofNat 64 (8 * (k + 2)) + 18446744073709551608#64 = BitVec.ofNat 64 (8 * (k + 1)) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  simp only [BitVec.toNat_ofNat]
  omega

set_option rv_sym.heap true in
/-- **The count loop** (labels 626 to 640), to label 641. -/
theorem cnt2_ok {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (_hL : L.WF p) {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame}
    {O q : Word} {d n : Nat} {ky : Nat → Nat} {R0 : Reg → Word} {Me : MachineState}
    (r18 : R0 .x18 = BitVec.ofNat 64 n) (r20 : R0 .x20 = q) (r21 : R0 .x21 = BitVec.ofNat 64 d)
    (hn : n ≤ 16384) (hd : d ≤ 16384)
    (hO : InHeap env O.toNat (8 * d)) (hq : InHeap env q.toNat (32 * d))
    (hS : InHeap env (R0 .x27).toNat (8 * (n + 2)))
    (hOS : O.toNat + 8 * d ≤ (R0 .x27).toNat ∨ (R0 .x27).toNat + 8 * (n + 2) ≤ O.toNat)
    (hqS : q.toNat + 32 * d ≤ (R0 .x27).toNat ∨ (R0 .x27).toNat + 8 * (n + 2) ≤ q.toNat)
    (hwd : ∀ t, t < d → Me.getMem (O + BitVec.ofNat 64 (8 * t)) = BitVec.ofNat 64 t)
    (hky : ∀ x, x < d → Me.getMem (q + BitVec.ofNat 64 (32 * x) + 24#64) = BitVec.ofNat 64 (ky x) ∧ ky x ≤ n)
    {tw : Word} (hw : WindowsH env tw Me)
    (hx : ∀ R M, CntO env d n ky R0 Me R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1282, ret, top⟩ :: rest, R, M⟩) :
    ∀ k R M, CntI env O d n ky R0 Me k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1252, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) (CntI env O d n ky R0 Me) fun k R M hI ih => ?_
  obtain ⟨⟨k2, k8, k9, k19, k20, k21, k22, k23, k24, k25, k26, k27⟩, k18, j, hj, r11, r12, hst, hF, hSt, hcode⟩ := id hI
  have hlay := env.layout
  have hle := hw.heapEnd_le
  obtain ⟨hOb, hOt, hO8⟩ := hO
  obtain ⟨hqb, hqt, hq8⟩ := hq
  obtain ⟨hSb, hSt2, hS8⟩ := hS
  have hjd : j < d := by omega
  have eO : R .x12 = O + BitVec.ofNat 64 (8 * j) :=
    BitVec.eq_of_toNat_eq (by rw [r12, toNat_add_ofNat (by omega)])
  have hidx : M.getMem (R .x12) = BitVec.ofNat 64 j := by
    rw [getMem_blk hF (by rw [r12]; omega), eO, hwd j hjd]
  have hjk : fk ky (List.range d) j = ky j := by rw [fk_of_lt ky (by simpa using hjd), List.getElem_range]
  obtain ⟨hkj, hkn⟩ := hky j hjd
  have eL : R0 .x20 + M.getMem (R .x12) <<< 5 + 24#64 = q + BitVec.ofNat 64 (32 * j) + 24#64 := by
    rw [hidx, r20, addr5 _ (by omega)]
  have eLn : (R0 .x20 + M.getMem (R .x12) <<< 5 + 24#64).toNat = q.toNat + 32 * j + 24 := by
    rw [eL, toNat_add_ofNat (by rw [toNat_add_ofNat (by omega)]; omega), toNat_add_ofNat (by omega)]
  have hlen : M.getMem (R0 .x20 + M.getMem (R .x12) <<< 5 + 24#64) = BitVec.ofNat 64 (ky j) := by
    rw [getMem_blk hF (by rw [eLn]; omega), eL, hkj]
  have eS : R0 .x27 + (M.getMem (R0 .x20 + M.getMem (R .x12) <<< 5 + 24#64) + 1#64) <<< 3 =
      R0 .x27 + BitVec.ofNat 64 (8 * (ky j + 1)) := by rw [hlen, addr3 _ (by omega)]
  have eSn : (R0 .x27 + (M.getMem (R0 .x20 + M.getMem (R .x12) <<< 5 + 24#64) + 1#64) <<< 3).toNat =
      (R0 .x27).toNat + 8 * (ky j + 1) := by rw [eS, toNat_add_ofNat (by omega)]
  have hS64 : (R0 .x27).toNat + 8 * (n + 1 + 1) < 2 ^ 64 := by omega
  have hst' : StartsAt (n + 1) (M.setMem (R0 .x27 + (M.getMem (R0 .x20 + M.getMem (R .x12) <<< 5 + 24#64) +
      1#64) <<< 3) (M.getMem (R0 .x27 + (M.getMem (R0 .x20 + M.getMem (R .x12) <<< 5 + 24#64) + 1#64) <<< 3) +
      1#64)) (R0 .x27) (cntG (fk ky (List.range d)) (j + 1)) := by
    rw [eS, hst _ (by omega), add_ofNat]
    refine (hst.store hS64 (by omega)).congr fun c _ => ?_
    rw [← cntG_step, hjk]
  have hF' := hF.setMem (a := R0 .x27 + (M.getMem (R0 .x20 + M.getMem (R .x12) <<< 5 + 24#64) + 1#64) <<< 3)
    (v := M.getMem (R0 .x27 + (M.getMem (R0 .x20 + M.getMem (R .x12) <<< 5 + 24#64) + 1#64) <<< 3) + 1#64)
    (by unfold blkW; rw [eSn]; omega)
  have hSt' := static_heap (env := env) hSt
    (a := R0 .x27 + (M.getMem (R0 .x20 + M.getMem (R .x12) <<< 5 + 24#64) + 1#64) <<< 3)
    (v := M.getMem (R0 .x27 + (M.getMem (R0 .x20 + M.getMem (R .x12) <<< 5 + 24#64) + 1#64) <<< 3) + 1#64)
    (by rw [eSn]; omega)
  have e8 : (R .x12 + 8#64).toNat = O.toNat + 8 * (j + 1) := by rw [toNat_add_ofNat (by omega), r12]; omega
  rv_introT hI
  rv_symTH hp stop [1252, 1282] with [_hL]
  · exfalso; rw [hidx, r21, ofNat_le (by omega) (by omega)] at hc; omega
  · exfalso; rw [hlen, r18, ofNat_lt (by omega) (by omega)] at hc; omega
  · have hk0 : k ≠ 0 := fun h0 => hc (by subst h0; rw [r11]; decide)
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    exact ih k' _ _ (by omega) ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, j + 1,
      by omega, by simp only [Tactic.rf]; rw [r11, sub8 (by omega)], e8, hst', hF', hSt', by simp [hcode]⟩
  · have hk0 : k = 0 := by
      rcases Nat.eq_zero_or_pos k with h | h
      · exact h
      · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        rw [r11, sub8 (by omega)] at hc
        exact absurd hc (ofNat_ne_zero (by omega) (by omega))
    subst hk0
    have hjd' : j + 1 = d := by omega
    exact hx _ _ ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, hjd' ▸ hst', hF', hSt',
      by simp [hcode]⟩

end Rv64mc.ProofF.BytecodeNew.Members

/-! ## Axioms -/

/-- info: 'Rv64mc.ProofF.BytecodeNew.Members.cnt2_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.BytecodeNew.Members.cnt2_ok
