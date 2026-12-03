/-
  Rv64mcFaithful.ProofF.Layout.Tables.CallCl

  **Calls of `flushes_keccak`'s closure 3 and of `flushes_arith` inside `tables`** (`Closure3C` and
  `FlushesArithC`, waves L2's and L3's contracts in `OkP`'s `l2`): each owns nothing and returns a fresh value into a
  frame slot, the closure a `Form` (24 bytes), `flushes_arith` a `Flushes` (48 bytes). As in `fresh_call`, the
  continuation gets `Base` at the bound raised by the callee's peak with the value's blocks added, the value at its
  slot, the callee-saved registers and `KpO`; the callee's `HeapStop` is the part's `Stops`.

  ## Main results

  * `closure3_call`: `limb(e, o)` through closure 3, its environment `LimbEnvH` in `a1`, `e` and `o` in `a2`..`a5`
  * `flushesArith_call`: `flushes_arith(opcode, multiply)`
-/

import Rv64mcFaithful.ProofF.Layout.Tables.Call
import Rv64mcFaithful.ProofF.Layout.Tables.Parts

namespace Rv64mc.ProofF.Layout.Tables

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier Rv64mc.Model
open Rv64mc.GenF.Verifier.Layout.Tables (Link tmpl)

variable {V : Ent} {L : Link} {need : Nat}

/-- **A closure 3 call** `limb(e, o)` into the slot `sp + os`: the closure's environment at `a1` (`LimbEnvH`, its
headers on the frame or in blocks in use), `e` in `a2`, `a3` and `o` in `a4`, `a5`. The continuation at `pc + 1`
gets `Base` at `D + closure3P …` with the result's blocks added, `layoutLimbRust` of the lanes at the slot, the
callee-saved registers and `KpO`; the callee's `HeapStop` is the part's `Stops` at any `P ≥ D + closure3P …`. -/
theorem closure3_call (hO : OkP V L need) {lanes flag : Nat} {missing e o : Option Nat} {D P : Nat}
    (hP : D + closure3P ((e.map (lanes + ·)).or missing) ((o.map (lanes + ·)).or missing) ≤ P) (hS : Stops V P)
    {B : List Hole} {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hB : Base V.env V.sp V.R0 V.m0 V.live V.τ D B r M g lv) {pc : Nat} {rv : Word} {tgt : Target Reg}
    (hi : (tmpl L).body[pc]? = some (.Lcall rv tgt)) (hc : rvIsa.callee V.p r tgt = some L.closure3.idx)
    {os : Nat} (ho1 : 0x18 ≤ os) (ho2 : os + 24 ≤ 0x598) (ho8 : os % 8 = 0) (h10 : r .x10 = sl V.sp os)
    (hE : LimbEnvH lv [] V.sp M (r .x11) lanes flag missing) (hEo : OptRegH (r .x12) (r .x13) e)
    (hOo : OptRegH (r .x14) (r .x15) o) (hfl : flag < 2 ^ 64) (hm : ∀ x, missing = some x → x < 2 ^ 64)
    (he : ∀ x, e = some x → lanes + x < 2 ^ 64) (hob : ∀ x, o = some x → lanes + x < 2 ^ 64)
    (hk : ∀ r' M' g' lv' bc, Base V.env V.sp V.R0 V.m0 V.live V.τ
        (D + closure3P ((e.map (lanes + ·)).or missing) ((o.map (lanes + ·)).or missing)) (B ++ bc) r' M' g' lv' →
      FormAtH M' (sl V.sp os) (layoutLimbRust (e.map (lanes + ·)) (o.map (lanes + ·)) flag missing) bc →
      AbiRegs V.sp r r' → KpO V lv os 24 M M' → At V (pc + 1) r' M') :
    At V pc r M := by
  obtain ⟨nC, hC, hn⟩ := hO.l2.closure3
  have hO' := hO.toOk
  have hfr := hO'.fr
  have hal := hO'.fx.al
  have hstk := hO'.fx.stk
  rw [sp_add] at hal hstk
  have h2 := hB.hsp
  have u2 : updReg r .x1 rv .x2 = V.sp := (Concat.upd_ne (by decide)).trans h2
  have u10 : updReg r .x1 rv .x10 = sl V.sp os := (Concat.upd_ne (by decide)).trans h10
  have e10 := sl_toNat hO' (o := os) (by omega)
  have hOut : ∀ a, Layout.FormOut (updReg r .x1 rv) M a → V.sp.toNat + os ≤ a.toNat ∧
      a.toNat < V.sp.toNat + os + 24 := fun a ha => by
    unfold Layout.FormOut at ha; rw [u10, e10] at ha; simp only [GenF.Layouts.Form.byteSize] at ha; omega
  unfold At
  refine ContractTH.call (hC lanes flag missing e o) (live := lv) (own := []) (τ := V.τ + D) hO'.fx.hp hi hc
    (by rw [h2]; omega) hB.static (by rw [h2]; omega) (by rw [h2]; exact (hO'.pre.2.after hB.code).callee (by omega))
    hB.heap.1 (by simp) hB.heap.2.2.2
    ⟨rfl, ?_, by rw [u2, Concat.upd_ne (by decide)]; exact hE,
      by rw [Concat.upd_ne (by decide), Concat.upd_ne (by decide)]; exact hEo,
      by rw [Concat.upd_ne (by decide), Concat.upd_ne (by decide)]; exact hOo, hfl, hm, he, hob⟩ ?_ ?_
  · rw [u2, u10, e10]
    exact ⟨by omega, .inl ⟨by omega, by simp only [GenF.Layouts.Form.byteSize]; omega⟩⟩
  · intro fr st r' m' ⟨h10', hr⟩
    exact hS fr st r' m' ⟨h10', fun hroom => hr (by unfold Room at *; omega)⟩
  · intro r' m' g' live' hA' hrel ⟨bufs, hF, hperm, hfresh⟩ habi hfr' hst' hcode'
    rw [u10] at hF
    rw [h2] at habi
    obtain ⟨hB', hK⟩ := base_call hO' hB u2 hOut ho1 ho2 hA' hrel hperm hfresh hfr' hst' hcode' habi.1
    exact hk r' m' g' live' bufs hB' hF (Concat.abiRegs_upd habi) hK

/-- **A `flushes_arith(op, mul)` call** into the slot `sp + os` (48 bytes): the continuation at `pc + 1` gets `Base`
at `D + flushesArithP op mul` with the result's blocks added, `flushesArithRust op mul` at the slot, the
callee-saved registers and `KpO`; the callee's `HeapStop` is the part's `Stops` at any
`P ≥ D + flushesArithP op mul`. -/
theorem flushesArith_call (hO : OkP V L need) {op : Nat} {mul : Bool} {D P : Nat}
    (hP : D + flushesArithP op mul ≤ P) (hS : Stops V P)
    {B : List Hole} {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hB : Base V.env V.sp V.R0 V.m0 V.live V.τ D B r M g lv) {pc : Nat} {rv : Word} {tgt : Target Reg}
    (hi : (tmpl L).body[pc]? = some (.Lcall rv tgt)) (hc : rvIsa.callee V.p r tgt = some L.flushesArith.idx)
    {os : Nat} (ho1 : 0x18 ≤ os) (ho2 : os + 48 ≤ 0x598) (ho8 : os % 8 = 0) (h10 : r .x10 = sl V.sp os)
    (h11 : (r .x11).toNat = op) (h12 : decide (r .x12 ≠ 0#64) = mul)
    (hk : ∀ r' M' g' lv' bs,
      Base V.env V.sp V.R0 V.m0 V.live V.τ (D + flushesArithP op mul) (B ++ bs) r' M' g' lv' →
      FlushesAtH M' (sl V.sp os) (flushesArithRust op mul) bs → AbiRegs V.sp r r' → KpO V lv os 48 M M' →
      At V (pc + 1) r' M') :
    At V pc r M := by
  obtain ⟨nC, hC, hn⟩ := hO.l2.flushesArith
  have hO' := hO.toOk
  have hfr := hO'.fr
  have hal := hO'.fx.al
  have hstk := hO'.fx.stk
  rw [sp_add] at hal hstk
  have h2 := hB.hsp
  have u2 : updReg r .x1 rv .x2 = V.sp := (Concat.upd_ne (by decide)).trans h2
  have u10 : updReg r .x1 rv .x10 = sl V.sp os := (Concat.upd_ne (by decide)).trans h10
  have u11 : (updReg r .x1 rv .x11).toNat = op := by rw [Concat.upd_ne (by decide)]; exact h11
  have u12 : decide (updReg r .x1 rv .x12 ≠ 0#64) = mul := by rw [Concat.upd_ne (by decide)]; exact h12
  have e10 := sl_toNat hO' (o := os) (by omega)
  have hOut : ∀ a, FlushesOut (updReg r .x1 rv) M a → V.sp.toNat + os ≤ a.toNat ∧
      a.toNat < V.sp.toNat + os + 48 := fun a ha => by
    unfold FlushesOut at ha; rw [u10, e10] at ha; simp only [GenF.Layouts.Flushes.byteSize] at ha; omega
  unfold At
  refine ContractTH.call hC (live := lv) (own := []) (τ := V.τ + D) hO'.fx.hp hi hc
    (by rw [h2]; omega) hB.static (by rw [h2]; omega) (by rw [h2]; exact (hO'.pre.2.after hB.code).callee (by omega))
    hB.heap.1 (by simp) hB.heap.2.2.2 ⟨rfl, ?_⟩ ?_ ?_
  · rw [u2, u10, e10]
    exact ⟨by omega, .inl ⟨by omega, by simp only [GenF.Layouts.Flushes.byteSize]; omega⟩⟩
  · intro fr st r' m' ⟨h10', hr⟩
    exact hS fr st r' m' ⟨h10', fun hroom => hr (by unfold Room at *; rw [u11, u12]; omega)⟩
  · intro r' m' g' live' hA' hrel ⟨bufs, hF, hperm, hfresh⟩ habi hfr' hst' hcode'
    rw [u10, u11, u12] at hF
    rw [h2] at habi
    have hrel' : PostRel lv [] (V.τ + D) (flushesArithP op mul) live' :=
      ⟨hrel.1, fun b hb hn' => by have := hrel.2 b hb hn'; rw [u11, u12] at this; omega⟩
    obtain ⟨hB', hK⟩ := base_call hO' hB u2 hOut ho1 ho2 hA' hrel' hperm hfresh hfr' hst' hcode' habi.1
    exact hk r' m' g' live' bufs hB' hF (Concat.abiRegs_upd habi) hK

end Rv64mc.ProofF.Layout.Tables

/-- info: 'Rv64mc.ProofF.Layout.Tables.closure3_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Layout.Tables.closure3_call

/-- info: 'Rv64mc.ProofF.Layout.Tables.flushesArith_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Layout.Tables.flushesArith_call
