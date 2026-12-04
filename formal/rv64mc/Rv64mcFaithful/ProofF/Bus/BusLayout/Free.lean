/-
  Rv64mcFaithful.ProofF.Bus.BusLayout.Free

  **`bus_layout`'s free of the offsets** (wave B2), labels 100 to 111: the inlined `deallocate(O, 8 oc)`
  (`DeallocSpecTC.site`), `used` lowered, the offsets' block out of the live set; the placements kept.

  ## Main results

  * `stepW_keep`: a write set over the blocks in use keeps their words.
  * `free`
-/

import Rv64mcFaithful.ProofF.Bus.BusLayout.Loop2

namespace Rv64mc.ProofF.Bus.BusLayout

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Bus.Pending Rv64mc.ProofF.Shared.Contracts
open LeanVM.Protocol.Verifier
open Rv64mc.ProofF.Alloc.Deallocate (DeallocSpecTC)
open Rv64mc.ProofF.Auto (AllocAtS allocFacts free_hi)
open Rv64mc.GenF.Verifier.Bus.BusLayout (Link tmpl)

/-- **A write set over the blocks in use keeps their words**, below a stack top above the heap. -/
theorem stepW_keep {env : EnvH} {rest : List Hole} {sp a : Word} {M M' : MachineState} {top : Word}
    (hf : FrameW (StepW env rest sp) M M') (hw : WindowsH env top M) {b : Hole} (hb : b ∈ rest)
    (hm : b.Mem a.toNat) (hlo : env.alloc.bottom ≤ b.addr) (hbb : b.addr + b.size ≤ env.alloc.top) :
    M'.getMem a = M.getMem a := by
  obtain ⟨f1, f2, f3, f4⟩ := allocFacts env hw
  have hm' := hm
  simp only [Hole.Mem, Hole.stop] at hm'
  refine hf a ?_
  rintro (⟨h1, -⟩ | h | ⟨h1, h2⟩ | ⟨-, -, hp⟩)
  · omega
  · exact h
  · rcases f2 with h | h <;> omega
  · exact hp ⟨b, hb, by simp, hm⟩

set_option maxHeartbeats 20000 in -- one executor run over the free, its branches and their closing
set_option linter.unusedVariables false in -- context facts the executor's closers read by scanning
set_option rv_sym.heap true in
/-- **Labels 100 to 111**: the offsets' buffer freed. -/
theorem free {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {need : Nat} {Q : State rvIsa → Prop}
    {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState} {live : List Hole} {τ : Nat}
    {fl : List Nat} {bl : List BusBlock}
    (F : Fx env p i L need Q ret top rest regs m live τ fl bl) {S : Word} {bS : List Hole} {O : Word} {oc : Nat}
    {bO : List Hole} {P : Word} {bP : List Hole} {R : Reg → Word} {M : MachineState}
    (hC : C100 env live τ top ret regs m fl bl S bS O oc bO P bP R M)
    (h111 : ∀ R M, C111 env live τ top ret regs m fl bl S bS P bP R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 222, ret, top⟩ :: rest, R, M⟩) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 200, ret, top⟩ :: rest, R, M⟩ := by
  have hp := F.hp
  have hL := F.hL
  have hae := F.hae
  have hstk := F.stk
  have hx2 := F.x2
  have hlim := F.lim
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hb⟩ := F.pre
  simp only [GenF.Layouts.Placement.byteSize] at hb
  obtain ⟨nD, hDe, hnD⟩ := F.hDe
  obtain ⟨hR, hoc0, hoc, hMm, hBS, hBO, hBP, hPl⟩ := hC
  obtain ⟨bo, rfl, hbo1, hbo2, hbo3, hbol, hbo4, hbo5, hbo6⟩ := hBO.one (by omega)
  obtain ⟨⟨g, hA, hτ⟩, -, -, hSt, hWn, -⟩ := id hMm
  obtain ⟨i1, i2, -⟩ := imgFacts hae
  have hA8 : L.d_ALLOCATOR_2.hi + L.d_ALLOCATOR_2.lo = 0xa0002008#64 := hL.d_ALLOCATOR_2.trans F.hD.2.2.1
  have eA : (L.d_ALLOCATOR_2.hi + L.d_ALLOCATOR_2.lo).toNat = env.alloc.heap := by rw [hA8, i1]; rfl
  have hnd := hMm.nodup
  have hbP : bo ∉ bP := fun h => by
    rw [List.append_assoc, List.append_assoc] at hnd
    exact (List.nodup_append.1 hnd).2.2 _ h _ (List.mem_cons_self ..) rfl
  have hbm : bo ∈ bP ++ [bo] ++ bS ++ live := by simp
  have hr : (bP ++ [bo] ++ bS ++ live).erase bo = bP ++ bS ++ live := by
    rw [List.append_assoc, List.append_assoc, List.erase_append_right _ hbP, List.singleton_append,
      List.erase_cons_head, List.append_assoc]
  obtain ⟨l', hd, -⟩ := deallocate_canon _ _ bo hA.1.2.2.1 hbm
  have ha := hDe.site hae hbm hr hd eA
  have hA' := AllocAtS.intro hA
  obtain ⟨f1, f2, f3, f4⟩ := allocFacts env hWn
  have hsl := env.stackLimit.isLt
  have hO8 : (BitVec.ofNat 64 oc <<< 3).toNat = 8 * oc := by
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; simp; omega
  have hal8 : alignSize (BitVec.ofNat 64 oc <<< 3).toNat = bo.size := by rw [hO8, hbo2]
  rv_introT hR
  rv_symTH hp stop [222] with [hL, hnD, hstk] using [ha]
  have hMm2 := Mm.free hMm hx2 hlim (fun b hb => by simp [hb]) hret1_14 eA hret1_18.get
    ((free_hi hA.1 hbm hd).trans hτ) hret1_15 hret1_19
  have hPend : P.toNat + 16 * (fl.length + bl.length) < 2 ^ 64 := by
    by_cases h0 : fl.length + bl.length = 0
    · rw [h0]; have := P.isLt; omega
    · obtain ⟨bp, -, -, -, h3, -, -, h5, -⟩ := hBP.one (by omega); omega
  refine h111 _ _ ⟨⟨Tactic.rf_get_x2 .., Tactic.rf_get_x8 .., Tactic.rf_get_x9 .., Tactic.rf_get_x18 ..,
    Tactic.rf_get_x19 .., Tactic.rf_get_x22 .., Tactic.rf_get_x23 .., Tactic.rf_get_x24 .., Tactic.rf_get_x27 ..⟩,
    hMm2, hBS, hBP, PlAt_keep hPl le_rfl hPend fun a h1 h2 => ?_⟩
  obtain ⟨bp, rfl, hbp1, -, hbp3, -, hbp4, hbp5, -⟩ := hBP.one (by omega)
  rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rcases f2 with h | h <;> omega))]
  exact stepW_keep hret1_14 hWn (b := bp) (by simp) (by simp only [Hole.Mem, Hole.stop]; omega) (by omega)
    (by omega)

end Rv64mc.ProofF.Bus.BusLayout
