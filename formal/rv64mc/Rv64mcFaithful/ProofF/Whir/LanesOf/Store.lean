/-
  Rv64mcFaithful.ProofF.Whir.LanesOf.Store

  **One lane stored into the new buffer**, as both copy loops of `lanes_of` store it: the two words of lane `k` at
  `P + 16 k` and `P + 16 k + 8`, inside the buffer's block, which is in use, new and apart from every other block in
  use and every hole. The stores keep what every part keeps (`Kp`), the allocator in memory, and the lanes before.

  ## Main results

  * `store_lane`
-/

import Rv64mcFaithful.ProofF.Whir.LanesOf.Defs
import Rv64mcFaithful.ProofF.BytecodeNew.Head

namespace Rv64mc.ProofF.Whir.LanesOf

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open Rv64mc.ProofF.BytecodeNew (canon_apart)

/-- **Lane `k` stored**: its two words at `a0 = P + 16 k` and `a1 = a0 + 8`, inside the buffer's block. -/
theorem store_lane {env : EnvH} {live : List Hole} {top ret : Word} {regs : Reg → Word} {m M : MachineState}
    {h' : LHeap} {P : Word} {sz k : Nat} {a0 a1 v0 v1 : Word} (hw : WindowsH env top m)
    (hstk : env.stackLimit.toNat + 80 ≤ top.toNat) (hK : Kp env live top ret regs m M)
    (hA : AllocAt env.alloc M h' (⟨P.toNat, sz⟩ :: live)) (hk : 16 * k + 16 ≤ sz)
    (ha0 : a0.toNat = P.toNat + 16 * k) (ha1 : a1.toNat = P.toNat + 16 * k + 8) :
    Kp env live top ret regs m ((M.setMem a0 v0).setMem a1 v1) ∧
      AllocAt env.alloc ((M.setMem a0 v0).setMem a1 v1) h' (⟨P.toNat, sz⟩ :: live) ∧
      EAtH ((M.setMem a0 v0).setMem a1 v1) (P + BitVec.ofNat 64 (16 * k)) (v0, v1) ∧
      ∀ j e, j < k → EAtH M (P + BitVec.ofNat 64 (16 * j)) e →
        EAtH ((M.setMem a0 v0).setMem a1 v1) (P + BitVec.ofNat 64 (16 * j)) e := by
  have wf := hw.winFacts
  unfold WinFacts at wf
  have hc := hA.1.2.2.1
  have hb := hc.block _ (List.mem_cons_self ..)
  have hbot := hA.1.1
  have htp := hA.1.2.1
  simp only [Hole.stop] at hb
  obtain ⟨hsv, hfr, hst, hcd⟩ := hK
  -- the stores' footprint, inside the block
  have hin : ∀ a : Word, P.toNat + 16 * k ≤ a.toNat → a.toNat < P.toNat + 16 * k + 16 →
      env.alloc.bottom ≤ a.toNat ∧ a.toNat < env.alloc.top ∧ (∀ g ∈ h'.list.holes, ¬ g.Mem a.toNat) ∧
        ∀ e ∈ live, ¬ e.Mem a.toNat := fun a h1 h2 => by
    have := canon_apart hc (x := a.toNat) (by simp only [Hole.Mem, Hole.stop]; omega)
    exact ⟨by omega, by omega, this.1, this.2⟩
  have hF : FrameW (fun a => P.toNat + 16 * k ≤ a.toNat ∧ a.toNat < P.toNat + 16 * k + 16) M
      ((M.setMem a0 v0).setMem a1 v1) :=
    ((FrameW.refl _ _).setMem ⟨by omega, by omega⟩).setMem ⟨by omega, by omega⟩
  -- the lanes' addresses as numbers
  have ea : ∀ j c, 16 * j + c < sz → (P + BitVec.ofNat 64 (16 * j) + BitVec.ofNat 64 c).toNat = P.toNat + 16 * j + c :=
    fun j c h => by rw [toNat_add_ofNat (by rw [toNat_add_ofNat (by omega)]; omega), toNat_add_ofNat (by omega)]
  have hne : a1 ≠ a0 := Tactic.ne_of_toNat (by omega)
  refine ⟨⟨?_, hfr.trans hF fun a ha => ?_, ?_, by simp only [MachineState.code_setMem, hcd]⟩,
    allocAt_keep' hA hF fun a ha => ⟨by have := hin a ha.1 ha.2; omega, (hin a ha.1 ha.2).2.2.1⟩, ?_, ?_⟩
  · obtain ⟨s1, s2, s3, s4, s5, s6⟩ := hsv
    have e : ∀ c q : Nat, c + q = 2 ^ 64 → q ≤ 48 → 0 < q →
        (top + BitVec.ofNat 64 c).toNat = top.toNat - q := fun c q h1 h2 h3 => by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have kp : ∀ c q : Nat, c + q = 2 ^ 64 → q ≤ 48 → 0 < q →
        MachineState.getMem ((M.setMem a0 v0).setMem a1 v1) (top + BitVec.ofNat 64 c) =
          M.getMem (top + BitVec.ofNat 64 c) := fun c q h1 h2 h3 => hF _ fun h => by
      have := e c q h1 h2 h3
      simp only at h; omega
    exact ⟨(kp _ 8 rfl (by omega) (by omega)).trans s1, (kp _ 16 rfl (by omega) (by omega)).trans s2,
      (kp _ 24 rfl (by omega) (by omega)).trans s3, (kp _ 32 rfl (by omega) (by omega)).trans s4,
      (kp _ 40 rfl (by omega) (by omega)).trans s5, (kp _ 48 rfl (by omega) (by omega)).trans s6⟩
  · obtain ⟨h1, h2, -, h4⟩ := hin a ha.1 ha.2
    exact HeapW.free h1 h2 h4
  · exact EnvH.static_setMem (EnvH.static_setMem hst (.inl (by omega))) (.inl (by omega))
  · have q0 : P + BitVec.ofNat 64 (16 * k) + BitVec.ofNat 64 GenF.Layouts.E.c0 = a0 :=
      BitVec.eq_of_toNat_eq (by rw [ea k 0 (by omega)]; omega)
    have q1 : P + BitVec.ofNat 64 (16 * k) + BitVec.ofNat 64 GenF.Layouts.E.c1 = a1 :=
      BitVec.eq_of_toNat_eq (by rw [ea k 8 (by omega)]; omega)
    refine ⟨?_, ?_⟩
    · rw [q0, MachineState.getMem_setMem_ne hne.symm, MachineState.getMem_setMem_eq]
    · rw [q1, MachineState.getMem_setMem_eq]
  · intro j e hj ⟨he0, he1⟩
    have e0 := ea j 0 (by omega)
    have e8 := ea j 8 (by omega)
    exact ⟨by rw [hF _ fun h => by simp only [GenF.Layouts.E.c0] at h; omega]; exact he0,
      by rw [hF _ fun h => by simp only [GenF.Layouts.E.c1] at h; omega]; exact he1⟩

end Rv64mc.ProofF.Whir.LanesOf
