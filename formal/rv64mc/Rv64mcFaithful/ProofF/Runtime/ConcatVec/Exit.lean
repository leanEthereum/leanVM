/-
  Rv64mcFaithful.ProofF.Runtime.ConcatVec.Exit

  **`[Vec<E>; 2]::concat`'s exit** (labels 64 to 79, pc 128 to the return): from the state with both vectors' elements
  copied (`Stg … (xs ++ ys)`), the capacity and buffer loaded from the frame's slots and the length summed, the
  header stored at `a0`, the registers restored, the return; `ConcatVecEC`'s postcondition (`Runtime.vec_post`).

  ## Main definitions

  * `Cont`

  ## Main results

  * `Fx.cD_eq`, `exit_ok`
-/

import Rv64mcFaithful.ProofF.Runtime.ConcatVec.Defs
import Rv64mc.TacticH.SymTH

namespace Rv64mc.ProofF.Runtime.ConcatVec

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Alloc.Hyps
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts
open Rv64mc.ProofF.Layout.Concat (vOf abiRegs_rf')
open Rv64mc.ProofF.Runtime (VecOut memV VecStg)
open Rv64mc.GenF.Alloc.Slice.SliceVecE.AsConcatE.Concat (Link tmpl)

/-- **The caller's continuation** at `ConcatVecEC`'s post. -/
abbrev Cont (env : EnvH) (p : Lprog (Op Reg) Reg) (live : List Hole) (τ : Nat) (xs ys : List (Word × Word))
    (Q : State rvIsa → Prop) (ret top : Word) (rest : List Frame) (R0 : Reg → Word) (m0 : MachineState) : Prop :=
  ∀ r' m', HoldsTH.post env (fun regs m _ m' => HeapPost env.alloc live [] τ (allocP (concatBytes regs m))
      (fun live' => FreshEVec live regs m' live' (xs ++ ys) ∧
        m'.getMem (regs .x10 + BitVec.ofNat 64 GenF.Layouts.Vec.cap) = BitVec.ofNat 64 (xs ++ ys).length) m')
      (HeapW env live [] VecOut) ret top
      R0 m0 r' m' →
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {needC : Nat} {top ret : Word}
  {m0 : MachineState} {R0 : Reg → Word} {live : List Hole} {τ : Nat} {xs ys : List (Word × Word)}
  {bx by' : List Hole}

/-- **The drift is the buffer's block**: the two headers' lengths are the vectors'. -/
theorem Fx.cD_eq (F : Fx env p i L needC top m0 R0 live τ xs ys bx by') :
    allocP (concatBytes R0 m0) = allocP (eB * (xs.length + ys.length)) := by
  obtain ⟨-, -, hlx, hx64, -⟩ := F.xs_at
  obtain ⟨-, -, hly, hy64, -⟩ := F.ys_at
  unfold concatBytes
  simp only [GenF.Layouts.Vec.len, GenF.Layouts.Vec.byteSize]
  rw [hlx, show (24 + 16 : Nat) = 40 from rfl, hly, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hx64, Nat.mod_eq_of_lt hy64]

set_option rv_sym.heap true in
/-- **The exit**: the header stored at `a0`, the registers restored, `ConcatVecEC`'s postcondition. -/
theorem exit_ok (F : Fx env p i L needC top m0 R0 live τ xs ys bx by') {Q : State rvIsa → Prop} {rest : List Frame}
    (hk : Cont env p live τ xs ys Q ret top rest R0 m0) {q : Word} {R : Reg → Word} {M : MachineState} {g : LHeap}
    {lv : List Hole} (hS : VecStg env top ret R0 m0 live τ (xs.length + ys.length) (xs ++ ys) q M g lv)
    (h2 : R .x2 = top + 18446744073709551520#64) (h9 : R .x9 = R0 .x10) (h19 : R .x19 = BitVec.ofNat 64 xs.length)
    (h8 : R .x8 = BitVec.ofNat 64 ys.length) (h23 : R .x23 = R0 .x23)
    (h24 : R .x24 = R0 .x24) (h25 : R .x25 = R0 .x25) (h26 : R .x26 = R0 .x26) (h27 : R .x27 = R0 .x27) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 128, ret, top⟩ :: rest, R, M⟩ := by
  have hp := F.hp
  have hL := F.hL
  have hstk := F.stk
  have hcode := hS.code
  have hw := F.win
  have htp := hw.top_le
  have hhe := hw.heapEnd_le
  have hsr : SretOk env live R0 := F.pre.2.2.2.2.2.2.1
  obtain ⟨-, hd⟩ := Runtime.sret_where hsr F.hsp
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
  have hlen : BitVec.ofNat 64 xs.length + BitVec.ofNat 64 ys.length = BitVec.ofNat 64 (xs ++ ys).length := by
    rw [List.length_append, BitVec.ofNat_add]
  obtain ⟨hcap, hptr, ⟨B, hB, hperm, hBl⟩, hqlt, -, -, hels, hA, -, hfr, hsv, hst, -⟩ := hS
  have hlm : (xs ++ ys).length = xs.length + ys.length := List.length_append ..
  rw [← hlm] at hcap hB hBl hqlt
  have hpost := Runtime.vec_post (by omega) hw F.hsp hsr hcap hlen hB hperm hBl hqlt hels hA hfr hsv hst
  subst hptr
  have hR := And.intro h2 (And.intro h9 (And.intro h19 h8))
  rv_introT hR
  rv_symTH hp stop [140] with [hL]
  obtain ⟨hfr2, hst2, hsv2, hpo2⟩ := hpost
  have hcd2 : (memV M (R0 .x10) (M.getMem (vOf top)) (M.getMem (top + 18446744073709551536#64))
      (BitVec.ofNat 64 xs.length + BitVec.ofNat 64 ys.length)).code = m0.code := by
    simp only [memV, MachineState.code_setMem, hcode]
  simp only [memV] at hfr2 hst2 hsv2 hpo2 hcd2
  generalize ((M.setMem (R0 .x10) (M.getMem (vOf top))).setMem (R0 .x10 + 8#64)
    (M.getMem (top + 18446744073709551536#64))).setMem (R0 .x10 + 16#64)
      (BitVec.ofNat 64 xs.length + BitVec.ofNat 64 ys.length) = M' at *
  obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8⟩ := hsv2
  rv_symTH hp with [hL]
  have hcD := F.cD_eq
  rw [← hlm] at hcD
  exact hk _ _ ⟨⟨abiRegs_rf' w2 w3 w4 w5 w6 w7 w8 h23 h24 h25 h26 h27, hfr2, hst2,
    by beta_reduce; rw [hcD]; exact hpo2⟩, hcd2⟩

end Rv64mc.ProofF.Runtime.ConcatVec
