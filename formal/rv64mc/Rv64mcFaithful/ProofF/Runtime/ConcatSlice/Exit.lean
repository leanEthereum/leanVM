/-
  Rv64mcFaithful.ProofF.Runtime.ConcatSlice.Exit

  **`[&[E]]::concat`'s exit** (labels 79 to 94, pc 158 to the return): from the copy loop's state after every slice
  (`Stg … ss.length`), the vector's header copied from the frame's slots to the result's slot `a0`, the registers
  restored, the return; `ConcatSliceEC`'s postcondition (`FreshEVec` of the buffer's block, its capacity).

  ## Main definitions

  * `Out`, `cD`, `Cont`

  ## Main results

  * `Fx.sret_where`, `exit_post`, `exit_ok`
-/

import Rv64mcFaithful.ProofF.Runtime.ConcatSlice.Defs
import Rv64mc.TacticH.SymTH

namespace Rv64mc.ProofF.Runtime.ConcatSlice

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Alloc.Hyps
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Parameters
open Rv64mc.ProofF.Layout.Concat (vOf memX abiRegs_rf')
open Rv64mc.ProofF.Shared.Concat (Saved)
open Rv64mc.GenF.Alloc.Slice.SliceRefSliceE.AsConcatE.Concat (Link tmpl)

/-- `ConcatSliceEC`'s write set besides the heap's: the result's slot. -/
abbrev Out : (Reg → Word) → MachineState → Word → Prop :=
  fun regs _ a => (regs .x10).toNat ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + vecB

/-- `ConcatSliceEC`'s peak and drift. -/
abbrev cD (regs : Reg → Word) (m : MachineState) : Nat :=
  allocP (eB * (((List.range (regs .x12).toNat).map fun k =>
      (m.getMem (regs .x11 + BitVec.ofNat 64 (sliceB * k + sliceLen))).toNat).sum))

/-- **The caller's continuation** at `ConcatSliceEC`'s post. -/
abbrev Cont (env : EnvH) (p : Lprog (Op Reg) Reg) (live : List Hole) (τ : Nat) (ss : List (List E))
    (Q : State rvIsa → Prop) (ret top : Word) (rest : List Frame) (R0 : Reg → Word) (m0 : MachineState) : Prop :=
  ∀ r' m', HoldsTH.post env (fun regs m _ m' => HeapPost env.alloc live [] τ (cD regs m)
      (fun live' => FreshEVec live regs m' live' (ss.flatten.map Model.limbs) ∧
        m'.getMem (regs .x10 + BitVec.ofNat 64 GenF.Layouts.Vec.cap) = BitVec.ofNat 64 ss.flatten.length) m')
      (HeapW env live [] Out) ret top
      R0 m0 r' m' →
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {needC : Nat} {top ret : Word}
  {m0 : MachineState} {R0 : Reg → Word} {live : List Hole} {τ : Nat} {ss : List (List E)}

/-- **The drift is the buffer's block**: the code's sum of the lengths is the total. -/
theorem Fx.cD_eq (F : Fx env p i L needC top m0 R0 live τ ss) : cD R0 m0 = allocP (eB * ss.flatten.length) := by
  obtain ⟨-, -, h12, -⟩ := F.pre
  have hl := F.arr_lt
  have e : (R0 .x12).toNat = ss.length := by rw [h12, BitVec.toNat_ofNat]; omega
  have := F.lenSum_eq ss.length le_rfl
  rw [preLen_all] at this
  unfold cD
  rw [e]
  exact congrArg (fun x => allocP (eB * x)) this

/-- **Where the result's slot lies**: at and above the entry `sp`, or inside a block in use at entry. -/
theorem Fx.sret_where (F : Fx env p i L needC top m0 R0 live τ ss) :
    (R0 .x10).toNat % 8 = 0 ∧ ((top.toNat ≤ (R0 .x10).toNat ∧ (R0 .x10).toNat + 24 ≤ 0xc0000000) ∨
      (∃ b0 ∈ live, b0.addr ≤ (R0 .x10).toNat ∧ (R0 .x10).toNat + 24 ≤ b0.stop)) :=
  Runtime.sret_where F.pre.2.2.2.2.2.2.1 F.hsp

/-- **The exit's memory and heap**: the header copied to the result's slot; the contract's frame, the static data,
the saved registers, and `HeapPost` with `FreshEVec` and the capacity. -/
theorem exit_post (F : Fx env p i L needC top m0 R0 live τ ss) {q : Word} {M : MachineState} {g : LHeap}
    {lv : List Hole} (hS : Stg env top ret R0 m0 live τ ss ss.length q M g lv) :
    FrameW (HeapW env live [] Out R0 m0) m0 (memX M (R0 .x10) top) ∧ env.Static (memX M (R0 .x10) top) ∧
    Saved top ret R0 (memX M (R0 .x10) top) ∧
    HeapPost env.alloc live [] τ (cD R0 m0)
      (fun live' => FreshEVec live R0 (memX M (R0 .x10) top) live' (ss.flatten.map Model.limbs) ∧
        (memX M (R0 .x10) top).getMem (R0 .x10 + BitVec.ofNat 64 GenF.Layouts.Vec.cap) =
          BitVec.ofNat 64 ss.flatten.length)
      (memX M (R0 .x10) top) := by
  obtain ⟨⟨hcap, hptr, ⟨B, hB, hperm, hBl⟩, hqlt, -, -, hels, hA, -, hfr, hsv, hst, -⟩, hlen⟩ := hS
  rw [List.take_of_length_le (le_refl _)] at hels
  rw [preLen_all] at hlen
  subst hptr
  have hlm : (ss.flatten.map Model.limbs).length = ss.flatten.length := List.length_map ..
  rw [F.cD_eq]
  rw [← hlm] at hB hBl hqlt hcap hlen ⊢
  exact Runtime.vec_post (by have := F.stk; omega) F.win F.hsp F.pre.2.2.2.2.2.2.1 hcap hlen hB hperm hBl hqlt
    hels hA hfr hsv hst

set_option rv_sym.heap true in
/-- **The exit**: the header copied to `a0`, the registers restored, `ConcatSliceEC`'s postcondition. -/
theorem exit_ok (F : Fx env p i L needC top m0 R0 live τ ss) {Q : State rvIsa → Prop} {rest : List Frame}
    (hk : Cont env p live τ ss Q ret top rest R0 m0) {q : Word} {R : Reg → Word} {M : MachineState} {g : LHeap}
    {lv : List Hole} (hS : Stg env top ret R0 m0 live τ ss ss.length q M g lv)
    (h2 : R .x2 = top + 18446744073709551520#64) (h8 : R .x8 = R0 .x10) (h23 : R .x23 = R0 .x23)
    (h24 : R .x24 = R0 .x24) (h25 : R .x25 = R0 .x25) (h26 : R .x26 = R0 .x26) (h27 : R .x27 = R0 .x27) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 158, ret, top⟩ :: rest, R, M⟩ := by
  have hp := F.hp
  have hL := F.hL
  have hstk := F.stk
  have hcode := hS.code
  have hw := F.win
  have htp := hw.top_le
  have hhe := hw.heapEnd_le
  have hpost := exit_post F hS
  obtain ⟨-, hd⟩ := F.sret_where
  have hwin : ∀ j, j ≤ 16 → inWindow (R0 .x10 + BitVec.ofNat 64 j) 8 = true := fun j hj => by
    rcases hd with ⟨h1, h3⟩ | ⟨b, hb, h1, h3⟩
    · have e : (R0 .x10 + BitVec.ofNat 64 j).toNat = (R0 .x10).toNat + j := toNat_add_ofNat (by omega)
      exact hw.stackObj (by rw [e]; have := hw.stackLimit_ge; omega) (by rw [e]; omega)
    · obtain ⟨_, hA0, hτ0⟩ := F.hheap
      have := Concat.live_bound hA0 hτ0 hb
      have e : (R0 .x10 + BitVec.ofNat 64 j).toNat = (R0 .x10).toNat + j := toNat_add_ofNat (by omega)
      exact hw.heap (by rw [e]; omega) (by rw [e]; omega)
  have hw0 : inWindow (R0 .x10) 8 = true := by simpa using hwin 0 (by omega)
  have hw8 : inWindow (R0 .x10 + 8#64) 8 = true := hwin 8 (by omega)
  have hw16 : inWindow (R0 .x10 + 16#64) 8 = true := hwin 16 (by omega)
  clear hwin hd
  have hR := And.intro h2 h8
  rv_introT hR
  rv_symTH hp stop [170] with [hL]
  obtain ⟨hfr2, hst2, hsv2, hpo2⟩ := hpost
  have hcd2 : (memX M (R0 .x10) top).code = m0.code := by simp only [memX, MachineState.code_setMem, hcode]
  simp only [memX] at hfr2 hst2 hsv2 hpo2 hcd2
  generalize ((M.setMem (R0 .x10) (M.getMem (top + 18446744073709551528#64))).setMem (R0 .x10 + 8#64)
    (M.getMem (top + 18446744073709551536#64))).setMem (R0 .x10 + 16#64)
      (M.getMem (top + 18446744073709551544#64)) = M' at *
  obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8⟩ := hsv2
  rv_symTH hp with [hL]
  exact hk _ _ ⟨⟨abiRegs_rf' w2 w3 w4 w5 w6 w7 w8 h23 h24 h25 h26 h27, hfr2, hst2, hpo2⟩, hcd2⟩

end Rv64mc.ProofF.Runtime.ConcatSlice
