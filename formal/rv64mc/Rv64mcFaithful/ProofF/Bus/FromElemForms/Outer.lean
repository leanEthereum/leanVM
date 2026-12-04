/-
  Rv64mcFaithful.ProofF.Bus.FromElemForms.Outer

  **`from_elem::<Vec<Form>>`'s outer loop's head** (wave B2), labels 67 to 101: row `r`'s buffer, `24 k` bytes by the
  inlined `allocate_first_fit` into `sp + 0x70` (`halt` on `Err`, ruled out where there is `Room`), `used` raised,
  then to the inner loop's head with no form written (`C101 r C 0`).

  ## Main results

  * `outer`
-/

import Rv64mcFaithful.ProofF.Bus.FromElemForms.Cuts
import Rv64mcFaithful.ProofF.Layout.FormLemmas

namespace Rv64mc.ProofF.Bus.FromElemForms

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Bus.Pending
open LeanVM.Protocol.Verifier
open Rv64mc.ProofF.Alloc.AllocateFirstFit (AffSpecT)
open Rv64mc.ProofF.Auto (AllocAtS AllocNew AffNew AffErr allocFacts)
open Rv64mc.GenF.Alloc.Vec.SpecFromElem.VecForm.AsSpecFromElem.FromElemGlobal (Link tmpl)

set_option maxHeartbeats 155000 in -- one executor run over the allocation, its branches and their closing
set_option linter.unusedVariables false in -- context facts the executor's closers read by scanning
set_option rv_sym.heap true in
/-- **Labels 67 to 101.** -/
theorem outer {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {need : Nat} {Q : State rvIsa → Prop}
    {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState} {live : List Hole} {τ : Nat}
    {fs : List Form} {be : List Hole}
    (F : Fx env p i L need Q ret top rest regs m live τ fs be) {B : Word} {cs : List Nat} {r : Nat}
    {R : Reg → Word} {M : MachineState} (hC : C67 env live τ top ret regs m fs.length B cs r R M)
    (h101 : ∀ C R M, C101 env live τ top ret regs m fs.length B cs r C 0 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 202, ret, top⟩ :: rest, R, M⟩) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 134, ret, top⟩ :: rest, R, M⟩ := by
  have hp := F.hp
  have hL := F.hL
  have hae := F.hae
  have hx2 := F.x2
  have hlim := F.lim
  obtain ⟨-, -, h10a, h10b, h10c, h11a, h11b, h11c, -, hfa, -, hn24, hk24⟩ := F.pre
  simp only [GenF.Layouts.Vec.byteSize, GenF.Layouts.Form.byteSize] at hn24 hk24
  obtain ⟨hR, hr, hk0, hcs, hS, hMm, hRows⟩ := hC
  obtain ⟨⟨g, hAg, hτg⟩, -, -, -, hw, -⟩ := id hMm
  have hsl := hw.stackLimit_ge
  obtain ⟨i1, i2, -, -, -, -, -, -, -, -, i11, i12⟩ := imgFacts hae
  have eA : (0xa0002008#64 : Word).toNat = env.alloc.heap := by rw [i1]; rfl
  have ha := F.hF.site hae (g := g) (lv := (cs.map (cblk fs.length)).reverse ++
    ⟨B.toNat, alignSize (24 * (regs .x12).toNat)⟩ :: live) hτg eA
  have hA' := AllocAtS.intro hAg
  have hH := F.hH
  obtain ⟨f1, f2, f3, f4⟩ := allocFacts env hw
  have e128 : (top + 18446744073709551488#64).toNat = top.toNat - 128 := toNat_neg rfl (by omega)
  have e496 : (top + 18446744073709551496#64).toNat = (top + 18446744073709551488#64).toNat + 8 := by
    rw [toNat_neg (k := 120) rfl (by omega), e128]; omega
  have e504 : (top + 18446744073709551504#64).toNat = (top + 18446744073709551488#64).toNat + 16 := by
    rw [toNat_neg (k := 112) rfl (by omega), e128]; omega
  have nw := fun a => nwA (lv := (cs.map (cblk fs.length)).reverse ++
    ⟨B.toNat, alignSize (24 * (regs .x12).toNat)⟩ :: live) hw hlim a
  have hst := hMm.2.2.2.1
  have h432 : (M.getMem (top + 18446744073709551432#64)).toNat = 24 * fs.length := by
    rw [hS.2.2.2.2.1, BitVec.toNat_ofNat]; omega
  have hlo : ∀ b ∈ (cs.map (cblk fs.length)).reverse ++ ⟨B.toNat, alignSize (24 * (regs .x12).toNat)⟩ :: live,
      b.addr + b.size < 2 ^ 64 := fun b hb => by have := hMm.blk hb; have := env.stackLimit.isLt; omega
  rv_introT hR
  rv_symTH hp stop [202] with [hL] using [ha, hH]
  -- `allocate_first_fit`'s size
  · rw [h432]; show _ + 8 ≤ _; omega
  -- `Err`: no room
  · intro fr st r' m' h2 hacc
    rw [h432] at hret1_16
    refine F.hstop fr st r' m' ⟨h2, BusLayout.stop_le (galloc_none_not_room hAg.1 hτg ⟨1, rfl⟩
      (AffErr.of_eq hret1_16 (w := top + 18446744073709551496#64) e496
        ‹MachineState.getMem m1 (top + 18446744073709551496#64) = 0#64›)) ?_⟩ hacc
    unfold fromElemFormsP
    have hn0 : (regs .x12).toNat ≠ 0 := by omega
    simp only [hn0, hk0, ite_false, GenF.Layouts.Vec.byteSize, GenF.Layouts.Form.byteSize]
    have : (r + 1) * alignSize (24 * fs.length) ≤ ((regs .x12).toNat - 1) * alignSize (24 * fs.length) :=
      Nat.mul_le_mul_right _ (by omega)
    rw [Nat.succ_mul] at this
    omega
  -- `Ok`: to the inner loop
  · rw [h432] at hret1_16
    obtain ⟨q, g', hNw⟩ := AffNew.of_ne hret1_16 (w := top + 18446744073709551496#64) e496 hc
    have hN := hNw.done (top + 18446744073709551504#64) e504
    have hq := hNw.ptr (top + 18446744073709551488#64) rfl
    have hqh := hN.hi
    have hq' : m1.getMem (top + 18446744073709551488#64) = BitVec.ofNat 64 q := by
      apply BitVec.eq_of_toNat_eq; rw [hq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have kc : ∀ (c : Word) (k : Nat), c.toNat + k = 2 ^ 64 → 128 < k → k ≤ 240 → m1.getMem (top + c) =
        (M.setMem (top + 18446744073709551448#64) (B + BitVec.ofNat 64 (24 * r))).getMem (top + c) :=
      fun c k hc h1 h2 => hret1_14 _ (nw _ (by rw [toNat_neg hc (by omega)]; omega)
        (.inl (by rw [toNat_neg hc (by omega)]; omega)))
    have hMa := Mm.alloc (hMm.stkc (v := B + BitVec.ofNat 64 (24 * r)) hx2 hlim 168 rfl (by omega) (by omega)) hx2
      (by omega) (fun b hb => by simp [hb]) hret1_14 hret1_15 hret1_17 eA hN
    have hnA : ∀ c : Word, 2 ^ 64 - 240 ≤ c.toNat → top + c ≠ 2684362760#64 := fun c hc =>
      Tactic.ne_of_toNat (by rw [eA, toNat_neg (k := 2 ^ 64 - c.toNat) (by omega) (by omega)]; omega)
    have rd : ∀ (c : Word) (k : Nat) (v1 v2 v3 : Word), c.toNat + k = 2 ^ 64 →
        128 < k ∧ k ≤ 240 ∧ k ≠ 152 ∧ k ≠ 176 ∧ k ≠ 168 →
        (((m1.setMem (top + 18446744073709551464#64) v1).setMem (top + 18446744073709551440#64) v2).setMem
          2684362760#64 v3).getMem (top + c) = M.getMem (top + c) := fun c k v1 v2 v3 hc hk => by
      have ec := toNat_neg (t := top) hc (by omega)
      rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [ec, eA]; omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [ec, toNat_neg (k := 176) rfl (by omega)]; omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [ec, toNat_neg (k := 152) rfl (by omega)]; omega)),
        kc c k hc (by omega) (by omega),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [ec, toNat_neg (k := 168) rfl (by omega)]; omega))]
    have e464 : (top + 18446744073709551464#64).toNat = top.toNat - 152 := toNat_neg (k := 152) rfl (by omega)
    have e440 : (top + 18446744073709551440#64).toNat = top.toNat - 176 := toNat_neg (k := 176) rfl (by omega)
    have e448 : (top + 18446744073709551448#64).toNat = top.toNat - 168 := toNat_neg (k := 168) rfl (by omega)
    refine h101 q _ _ ⟨⟨Tactic.rf_get_x2 .., by rw [Tactic.rf_get_x8, Nat.sub_zero], by rw [Tactic.rf_get_x13],
      ?_, Tactic.rf_get_x26 ..⟩, Nat.pos_of_ne_zero hk0, hr, hcs, ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_,
      ?_, fun u hu => absurd hu (by omega)⟩
    · rw [Tactic.rf_get_x25, kc _ 192 rfl (by omega) (by omega),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e448, toNat_neg (k := 192) rfl (by omega)]; omega)),
        hS.2.2.2.1]
      simp
    · exact (rd _ 232 _ _ _ rfl (by omega)).trans hS.1.1
    · exact (rd _ 224 _ _ _ rfl (by omega)).trans hS.1.2.1
    · exact (rd _ 216 _ _ _ rfl (by omega)).trans hS.1.2.2
    · exact (rd _ 208 _ _ _ rfl (by omega)).trans hS.2.1
    · exact (rd _ 200 _ _ _ rfl (by omega)).trans hS.2.2.1
    · exact (rd _ 192 _ _ _ rfl (by omega)).trans hS.2.2.2.1
    · exact (rd _ 184 _ _ _ rfl (by omega)).trans hS.2.2.2.2.1
    · exact (rd _ 160 _ _ _ rfl (by omega)).trans hS.2.2.2.2.2
    · rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e440, eA]; omega)),
        MachineState.getMem_setMem_eq]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    · rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e448, eA]; omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e448, e440]; omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e448, e464]; omega)),
        kc _ 168 rfl (by omega) (by omega), MachineState.getMem_setMem_eq]
    · rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e464, eA]; omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e464, e440]; omega)),
        MachineState.getMem_setMem_eq, hq']
    · rw [Layout.setMem_comm (a := top + 18446744073709551440#64) (b := 2684362760#64) (hnA _ (by decide)),
        Layout.setMem_comm (a := top + 18446744073709551464#64) (b := 2684362760#64) (hnA _ (by decide))]
      have := (hMa.stkc (c := 18446744073709551464#64) (v := m1.getMem (top + 18446744073709551488#64)) hx2 hlim
        152 rfl (by omega) (by omega)).stkc (c := 18446744073709551440#64) (v := BitVec.ofNat 64 (r + 1) + 1#64) hx2
        hlim 176 rfl (by omega) (by omega)
      simpa only [cblk, GenF.Layouts.Form.byteSize, Nat.add_mul, Nat.one_mul, Nat.add_assoc, List.cons_append] using
        this
    · refine hRows.keep (n := (regs .x12).toNat) (by omega) (List.mem_append_right _ (List.mem_cons_self ..))
        (fun _ j hj => cblk_mem (by omega)) hlo fun b hb y hy => ?_
      have hbb := hMm.blk hb
      have hy' := hy
      simp only [Hole.Mem, Hole.stop] at hy'
      rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [eA]; omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e440]; omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e464]; omega)),
        hret1_14 y (nwB hlim (fun h => stepW_blk h hb hy hbb) (by omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e448]; omega))]

end Rv64mc.ProofF.Bus.FromElemForms
