/-
  Rv64mcFaithful.ProofF.BytecodeNew.Members.RunPlace

  The second `counting_sort`'s placing loop in `Bytecode::new`'s `block_members` (labels 668 to 686): over the order
  `0 .. d - 1`, each index `j` set in `sorted` (at `D`) at its key's next position `starts[key]` (`StartsB.plcG`, below
  `d`, so no bounds check fails), and that position raised. After `j` placements `sorted` holds the model's
  `CountingSortW.place` and `starts` `plcG`; after all `d`, `Model.countingSortRust` (`place_all`). Writes only
  `sorted` and `starts`.

  ## Main definitions

  * `PlcI`, `PlcO`

  ## Main results

  * `plc2_ok`
-/

import Rv64mcFaithful.ProofF.BytecodeNew.Members.RunSorted

namespace Rv64mc.ProofF.BytecodeNew.Members

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.Heap.BlockMembers Rv64mc.ProofF.Heap
open Rv64mc.Proof.Bytecode.StartsB Rv64mc.Proof.Bytecode.CountingSortW
open Rv64mc.GenF.Verifier.Bytecode.Bytecode.New (Link tmpl)

/-- Words `xs` (numbers) from `a`. -/
def NumsAt (M : MachineState) (a : Word) (xs : List Nat) : Prop :=
  ∀ t (h : t < xs.length), M.getMem (a + BitVec.ofNat 64 (8 * t)) = BitVec.ofNat 64 xs[t]

/-- The two blocks the placing loop writes. -/
def plcW (D S : Nat) (d n : Nat) (a : Word) : Prop := blkW D (8 * d) a ∨ blkW S (8 * (n + 2)) a

/-- **The placing loop's head** (label 668), `k + 1` of the `d` indices left, `j` placed. -/
def PlcI (env : EnvH) (O : Word) (d n : Nat) (ky : Nat → Nat) (R0 : Reg → Word) (Me : MachineState) (k : Nat)
    (R : Reg → Word) (M : MachineState) : Prop :=
  KeepS R0 R ∧ R .x18 = R0 .x18 ∧
    ∃ j, j + k + 1 = d ∧ R .x12 = BitVec.ofNat 64 (8 * (k + 1)) ∧ (R .x13).toNat = O.toNat + 8 * j ∧
      StartsAt (n + 1) M (R0 .x27) (plcG (fk ky (List.range d)) d j) ∧
      NumsAt M (R0 .x26) (place ky (List.range d) (n + 1) j) ∧
      FrameW (plcW (R0 .x26).toNat (R0 .x27).toNat d n) Me M ∧ env.Static M ∧ M.code = Me.code

/-- **The placing loop's exit** (label 687): `sorted` the model's counting sort, `s9 = d`. -/
def PlcO (env : EnvH) (d n : Nat) (ky : Nat → Nat) (R0 : Reg → Word) (Me : MachineState) (R : Reg → Word)
    (M : MachineState) : Prop :=
  R .x2 = R0 .x2 ∧ R .x8 = R0 .x8 ∧ R .x9 = R0 .x9 ∧ R .x19 = R0 .x19 ∧ R .x20 = R0 .x20 ∧ R .x21 = R0 .x21 ∧
    R .x22 = R0 .x22 ∧ R .x23 = R0 .x23 ∧ R .x24 = R0 .x24 ∧ R .x25 = R0 .x21 ∧ R .x26 = R0 .x26 ∧
    R .x27 = R0 .x27 ∧ R .x18 = R0 .x18 ∧
    NumsAt M (R0 .x26) (Model.countingSortRust (List.range d) (n + 1) ky) ∧
    FrameW (plcW (R0 .x26).toNat (R0 .x27).toNat d n) Me M ∧ env.Static M ∧ M.code = Me.code

theorem addr3' (s : Word) {a : Nat} (_ha : 8 * a < 2 ^ 64) :
    s + BitVec.ofNat 64 a <<< 3 = s + BitVec.ofNat 64 (8 * a) := by
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

set_option rv_sym.heap true in
/-- **The placing loop** (labels 668 to 686), to label 687. -/
theorem plc2_ok {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (_hL : L.WF p) {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame}
    {O q : Word} {d n : Nat} {ky : Nat → Nat} {R0 : Reg → Word} {Me : MachineState}
    (r18 : R0 .x18 = BitVec.ofNat 64 (n + 1)) (r20 : R0 .x20 = q) (r21 : R0 .x21 = BitVec.ofNat 64 d)
    (hn : n ≤ 16384) (hd : d ≤ 16384)
    (hO : InHeap env O.toNat (8 * d)) (hq : InHeap env q.toNat (32 * d))
    (hD : InHeap env (R0 .x26).toNat (8 * d)) (hS : InHeap env (R0 .x27).toNat (8 * (n + 2)))
    (hOS : O.toNat + 8 * d ≤ (R0 .x27).toNat ∨ (R0 .x27).toNat + 8 * (n + 2) ≤ O.toNat)
    (hqS : q.toNat + 32 * d ≤ (R0 .x27).toNat ∨ (R0 .x27).toNat + 8 * (n + 2) ≤ q.toNat)
    (hOD : O.toNat + 8 * d ≤ (R0 .x26).toNat ∨ (R0 .x26).toNat + 8 * d ≤ O.toNat)
    (hqD : q.toNat + 32 * d ≤ (R0 .x26).toNat ∨ (R0 .x26).toNat + 8 * d ≤ q.toNat)
    (hSD : (R0 .x26).toNat + 8 * d ≤ (R0 .x27).toNat ∨ (R0 .x27).toNat + 8 * (n + 2) ≤ (R0 .x26).toNat)
    (hwd : ∀ t, t < d → Me.getMem (O + BitVec.ofNat 64 (8 * t)) = BitVec.ofNat 64 t)
    (hky : ∀ x, x < d → Me.getMem (q + BitVec.ofNat 64 (32 * x) + 24#64) = BitVec.ofNat 64 (ky x) ∧ ky x ≤ n)
    {tw : Word} (hw : WindowsH env tw Me)
    (hx : ∀ R M, PlcO env d n ky R0 Me R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1374, ret, top⟩ :: rest, R, M⟩) :
    ∀ k R M, PlcI env O d n ky R0 Me k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1336, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) (PlcI env O d n ky R0 Me) fun k R M hI ih => ?_
  obtain ⟨⟨k2, k8, k9, k19, k20, k21, k22, k23, k24, k25, k26, k27⟩, k18, j, hj, r12, r13, hst, hsd, hF, hSt,
    hcode⟩ := id hI
  have hlay := env.layout
  have hle := hw.heapEnd_le
  obtain ⟨hOb, hOt, hO8⟩ := hO
  obtain ⟨hqb, hqt, hq8⟩ := hq
  obtain ⟨hDb, hDt, hD8⟩ := hD
  obtain ⟨hSb, hSt2, hS8⟩ := hS
  have hjd : j < d := by omega
  have hkey : ∀ x ∈ List.range d, ky x < n + 1 := fun x hx => by
    have := (hky x (List.mem_range.1 hx)).2; omega
  have hpl := place_length hkey (show j ≤ (List.range d).length by simp; omega)
  simp only [List.length_range] at hpl
  have hkM : ∀ y : Word, (y.toNat + 8 ≤ (R0 .x26).toNat ∨ (R0 .x26).toNat + 8 * d ≤ y.toNat) →
      (y.toNat + 8 ≤ (R0 .x27).toNat ∨ (R0 .x27).toNat + 8 * (n + 2) ≤ y.toNat) → M.getMem y = Me.getMem y :=
    fun y h1 h2 => hF y fun hw' => by rcases hw' with h | h <;> unfold blkW at h <;> omega
  have eO : R .x13 = O + BitVec.ofNat 64 (8 * j) :=
    BitVec.eq_of_toNat_eq (by rw [r13, toNat_add_ofNat (by omega)])
  have hidx : M.getMem (R .x13) = BitVec.ofNat 64 j := by
    rw [hkM _ (by rw [r13]; omega) (by rw [r13]; omega), eO, hwd j hjd]
  have hjk : fk ky (List.range d) j = ky j := by rw [fk_of_lt ky (by simpa using hjd), List.getElem_range]
  obtain ⟨hkj, hkn⟩ := hky j hjd
  have eL : R0 .x20 + M.getMem (R .x13) <<< 5 + 24#64 = q + BitVec.ofNat 64 (32 * j) + 24#64 := by
    rw [hidx, r20, addr5 _ (by omega)]
  have eLn : (R0 .x20 + M.getMem (R .x13) <<< 5 + 24#64).toNat = q.toNat + 32 * j + 24 := by
    rw [eL, toNat_add_ofNat (by rw [toNat_add_ofNat (by omega)]; omega), toNat_add_ofNat (by omega)]
  have hlen : M.getMem (R0 .x20 + M.getMem (R .x13) <<< 5 + 24#64) = BitVec.ofNat 64 (ky j) := by
    rw [hkM _ (by rw [eLn]; omega) (by rw [eLn]; omega), eL, hkj]
  have eS : R0 .x27 + M.getMem (R0 .x20 + M.getMem (R .x13) <<< 5 + 24#64) <<< 3 =
      R0 .x27 + BitVec.ofNat 64 (8 * ky j) := by rw [hlen, addr3' _ (by omega)]
  have eSn : (R0 .x27 + M.getMem (R0 .x20 + M.getMem (R .x13) <<< 5 + 24#64) <<< 3).toNat =
      (R0 .x27).toNat + 8 * ky j := by rw [eS, toNat_add_ofNat (by omega)]
  have hS64 : (R0 .x27).toNat + 8 * (n + 1 + 1) < 2 ^ 64 := by omega
  have hpos : M.getMem (R0 .x27 + M.getMem (R0 .x20 + M.getMem (R .x13) <<< 5 + 24#64) <<< 3) =
      BitVec.ofNat 64 (plcG (fk ky (List.range d)) d j (ky j)) := by
    rw [eS, hst (ky j) (by omega)]
  have hplt : plcG (fk ky (List.range d)) d j (ky j) < d := by
    have := place_lt (fk ky (List.range d)) hjd
    unfold plcG; rw [← hjk]; exact this
  obtain ⟨P, hP⟩ : ∃ P, P = plcG (fk ky (List.range d)) d j (ky j) := ⟨_, rfl⟩
  rw [← hP] at hpos hplt
  have eD : R0 .x26 + M.getMem (R0 .x27 + M.getMem (R0 .x20 + M.getMem (R .x13) <<< 5 + 24#64) <<< 3) <<< 3 =
      R0 .x26 + BitVec.ofNat 64 (8 * P) := by rw [hpos, addr3' _ (by omega)]
  have eDn : (R0 .x26 + M.getMem (R0 .x27 + M.getMem (R0 .x20 + M.getMem (R .x13) <<< 5 + 24#64) <<< 3) <<<
      3).toNat = (R0 .x26).toNat + 8 * P := by rw [eD, toNat_add_ofNat (by omega)]
  have e8 : (R .x13 + 8#64).toNat = O.toNat + 8 * (j + 1) := by rw [toNat_add_ofNat (by omega), r13]; omega
  have hP8 : 8 * P < 8 * d := by omega
  -- the two stores
  have hst1 := hst.store_ne (a := R0 .x26 + M.getMem (R0 .x27 + M.getMem (R0 .x20 + M.getMem (R .x13) <<< 5 +
    24#64) <<< 3) <<< 3) (v := M.getMem (R .x13)) hS64 (by rw [eDn]; omega)
  have hst' : StartsAt (n + 1) ((M.setMem (R0 .x26 + M.getMem (R0 .x27 + M.getMem (R0 .x20 + M.getMem (R .x13) <<<
      5 + 24#64) <<< 3) <<< 3) (M.getMem (R .x13))).setMem (R0 .x27 + M.getMem (R0 .x20 + M.getMem (R .x13) <<< 5 +
      24#64) <<< 3) (M.getMem (R0 .x27 + M.getMem (R0 .x20 + M.getMem (R .x13) <<< 5 + 24#64) <<< 3) + 1#64))
      (R0 .x27) (plcG (fk ky (List.range d)) d (j + 1)) := by
    rw [hpos] at hst1 ⊢
    rw [add_ofNat, eS]
    refine (hst1.store hS64 (show ky j ≤ n + 1 by omega)).congr fun c _ => ?_
    rw [← plcG_step, hjk, hP]
  have hsd' : NumsAt ((M.setMem (R0 .x26 + M.getMem (R0 .x27 + M.getMem (R0 .x20 + M.getMem (R .x13) <<<
      5 + 24#64) <<< 3) <<< 3) (M.getMem (R .x13))).setMem (R0 .x27 + M.getMem (R0 .x20 + M.getMem (R .x13) <<< 5 +
      24#64) <<< 3) (M.getMem (R0 .x27 + M.getMem (R0 .x20 + M.getMem (R .x13) <<< 5 + 24#64) <<< 3) + 1#64))
      (R0 .x26) (place ky (List.range d) (n + 1) (j + 1)) := by
    intro t ht
    have hpl1 := place_length hkey (show j + 1 ≤ (List.range d).length by simp; omega)
    simp only [List.length_range] at hpl1
    have et : (R0 .x26 + BitVec.ofNat 64 (8 * t)).toNat = (R0 .x26).toNat + 8 * t := toNat_add_ofNat (by omega)
    rw [MachineState.getMem_setMem_ne (fun h => by have := congrArg BitVec.toNat h; rw [et, eSn] at this; omega)]
    have hps := place_succ hkey (show j < (List.range d).length by simp; omega)
    simp only [hps, List.getElem_set, List.getElem_range, List.length_range, hjk, ← hP]
    split_ifs with htP
    · rw [show R0 .x26 + BitVec.ofNat 64 (8 * t) = R0 .x26 +
        M.getMem (R0 .x27 + M.getMem (R0 .x20 + M.getMem (R .x13) <<< 5 + 24#64) <<< 3) <<< 3 by
          rw [eD, htP], MachineState.getMem_setMem_eq, hidx]
    · rw [MachineState.getMem_setMem_ne (fun h => by
        have := congrArg BitVec.toNat h; rw [et, eDn] at this; omega), hsd t (by omega)]
  have hF' : FrameW (plcW (R0 .x26).toNat (R0 .x27).toNat d n) Me ((M.setMem (R0 .x26 + M.getMem (R0 .x27 +
      M.getMem (R0 .x20 + M.getMem (R .x13) <<< 5 + 24#64) <<< 3) <<< 3) (M.getMem (R .x13))).setMem (R0 .x27 +
      M.getMem (R0 .x20 + M.getMem (R .x13) <<< 5 + 24#64) <<< 3) (M.getMem (R0 .x27 + M.getMem (R0 .x20 +
      M.getMem (R .x13) <<< 5 + 24#64) <<< 3) + 1#64)) :=
    (hF.setMem (.inl (by unfold blkW; rw [eDn]; omega))).setMem (.inr (by unfold blkW; rw [eSn]; omega))
  have hSt' := static_heap (v := M.getMem (R0 .x27 + M.getMem (R0 .x20 + M.getMem (R .x13) <<< 5 + 24#64) <<< 3) +
    1#64) (static_heap (v := M.getMem (R .x13)) hSt (by rw [eDn]; omega)) (by rw [eSn]; omega)
  clear hkM
  rv_introT hI
  rv_symTH hp stop [1336, 1374] with [_hL]
  · exfalso; rw [hidx, r21, ofNat_le (by omega) (by omega)] at hc; omega
  · exfalso; rw [hlen, r18, ofNat_lt (by omega) (by omega)] at hc; omega
  · exfalso; rw [hpos, r21, ofNat_le (by omega) (by omega)] at hc; omega
  · have hk0 : k ≠ 0 := fun h0 => hc (by subst h0; rw [r12]; decide)
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    exact ih k' _ _ (by omega) ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, j + 1,
      by omega, by simp only [Tactic.rf]; rw [r12, sub8 (by omega)], e8, hst', hsd', hF', hSt', by simp [hcode]⟩
  · have hk0 : k = 0 := by
      rcases Nat.eq_zero_or_pos k with h | h
      · exact h
      · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        rw [r12, sub8 (by omega)] at hc
        exact absurd hc (ofNat_ne_zero (by omega) (by omega))
    subst hk0
    have hjd' : j + 1 = d := by omega
    refine hx _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, hF', hSt', by simp [hcode]⟩
    have e : Model.countingSortRust (List.range d) (n + 1) ky = place ky (List.range d) (n + 1) (j + 1) := by
      rw [← place_all, List.length_range, hjd']
    rw [e]; exact hsd'

end Rv64mc.ProofF.BytecodeNew.Members

/-! ## Axioms -/

/-- info: 'Rv64mc.ProofF.BytecodeNew.Members.plc2_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.BytecodeNew.Members.plc2_ok
