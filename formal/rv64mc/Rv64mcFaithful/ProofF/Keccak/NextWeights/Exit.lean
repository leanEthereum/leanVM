/-
  Rv64mcFaithful.ProofF.Keccak.NextWeights.Exit

  **The exit** (labels 148 to 168): the result's header copied to the slot, the saved registers restored; the
  contract's post from `XI` (`exit`): the slot holds a `Vec<E>` of the products owning the buffer's block, and the
  heap's summary is kept under the slot's stores.

  ## Main results

  * `exit`
-/

import Rv64mcFaithful.ProofF.Keccak.NextWeights.State

namespace Rv64mc.ProofF.Keccak.NextWeights

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.Spec.Field
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Heap
open Rv64mc.Spec.Keccak.NextWeights (products)
open Rv64mc.GenF.Alloc.Vec.SpecFromIterNested.VecE.AsSpecFromIterNestedEMapH4a41f075.FromIter (Link tmpl)

set_option rv_sym.heap true in
/-- **The exit**, from `XI` to the contract's continuation. -/
theorem exit {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} {live : List Hole} {τ D : Nat} {bs : List Hole} {q : Word} {cap : Nat}
    {ws zs : List E} {s e n : Nat} (hroom : env.stackLimit.toNat + 176 ≤ top.toNat) (h16 : top.toNat % 16 = 0)
    (hW : WindowsH env top m) (hsp : regs .x2 = top)
    (hslot : top.toNat ≤ (regs .x10).toNat ∧ (regs .x10).toNat + 24 ≤ 0xc0000000 ∧
      (regs .x10).toNat % 8 = 0) (hne : n = e - s)
    (hk : ∀ r' m', HoldsTH.post env (fun regs m _ m' => HeapPost env.alloc live [] τ D
        (NwPost ws zs s e live [] τ regs m r' m') m') (fun regs m => HeapW env live [] NwOut regs m) ret top regs m
        r' m' → rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (R : Reg → Word) (M : MachineState) (hX : XI env top ret regs m live τ D bs q cap ws zs s n R M) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 296, ret, top⟩ :: rest, R, M⟩ := by
  obtain ⟨h2, h27, hSl, hcap, hcap64, hq64, hbuf, hqt, hH, hF, hS, hcode, hel⟩ := hX
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16⟩ := hSl
  have hsl := hW.stackLimit_ge
  have hR := And.intro h2 h27
  rv_introT hR
  rv_symTH hp
  all_goals rw [s14, s15, s16]
  all_goals have hx := hslot
  all_goals have hsS := env.stat_le_stack
  all_goals have hly := env.layout
  · intro a ha
    have hno : (a.toNat < (regs .x10).toNat ∨ (regs .x10).toNat + 24 ≤ a.toNat) :=
      by_contra fun h => ha (HeapW.out (by unfold NwOut; simp only [GenF.Layouts.Vec.byteSize]; omega))
    rw [st3 (by omega) hno]
    exact hF a fun hw => ha (by
      rcases hw with h | h | h | h
      · exact .inl (by rw [hsp]; exact h)
      · exact absurd h id
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr h)))
  · obtain ⟨h', lv, hA, hPR, hlv, hfr⟩ := hH
    have hlay := hW.heapEnd_le
    have hst := hW.stackLimit_ge
    refine ⟨h', lv, allocAt_keep hA (W := fun a => (regs .x10).toNat ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + 24)
      (fun a ha => st3 (by omega) (by omega)) (fun a ha => ⟨by omega, by omega⟩), hPR, bs, hlv, hfr, ?_⟩
    have ehdr0 : regs .x10 + BitVec.ofNat 64 GenF.Layouts.Vec.cap = regs .x10 := by
      simp [GenF.Layouts.Vec.cap]
    have e8 : (regs .x10 + 8#64).toNat = (regs .x10).toNat + 8 := toNat_add_ofNat (by omega)
    have e16 : (regs .x10 + 16#64).toNat = (regs .x10).toNat + 16 := toNat_add_ofNat (by omega)
    have n8 : regs .x10 + 8#64 ≠ regs .x10 := fun h => by rw [h] at e8; omega
    have n16 : regs .x10 + 16#64 ≠ regs .x10 := fun h => by rw [h] at e16; omega
    have n816 : regs .x10 + 16#64 ≠ regs .x10 + 8#64 := fun h => by rw [h] at e16; omega
    refine ⟨cap, q, bs, List.replicate n [], ?_, ?_, ?_, ?_, hcap64, hq64, hbuf, ?_, ?_, ?_⟩
    · rw [ehdr0, MachineState.getMem_setMem_ne n16.symm, MachineState.getMem_setMem_ne n8.symm,
        MachineState.getMem_setMem_eq]
    · show MachineState.getMem _ (regs .x10 + 8#64) = q
      rw [MachineState.getMem_setMem_ne n816.symm, MachineState.getMem_setMem_eq]
    · show MachineState.getMem _ (regs .x10 + 16#64) = _
      rw [MachineState.getMem_setMem_eq, List.length_map, products_length, hne]
    · rw [List.length_map, products_length, ← hne]; exact hcap
    · simp [products_length, hne]
    · intro k hk _
      rw [List.length_map, products_length, ← hne] at hk
      refine ⟨?_, by simp⟩
      rw [List.getElem_map, products_getElem]
      obtain ⟨h0, h1⟩ := hel k hk
      have hq := hqt.resolve_left (by omega)
      constructor
      · rw [st3 (by omega) (by
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat, GenF.Layouts.E.c0, GenF.Layouts.E.byteSize]; omega)]
        exact h0
      · rw [st3 (by omega) (by
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat, GenF.Layouts.E.c1, GenF.Layouts.E.byteSize]; omega)]
        exact h1
    · simp

end Rv64mc.ProofF.Keccak.NextWeights
