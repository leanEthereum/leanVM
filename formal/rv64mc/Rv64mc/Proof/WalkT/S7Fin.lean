/-
  Rv64mc.Proof.WalkT.S7Fin

  The last pieces of `S7a` (template labels 632 to 661): `Box::new_uninit` (`J634`, the box fresh after every frame
  object), the placed ring claim's ten words stored into the box, the stack claims' vector (capacity and length `1`,
  its pointer the box) and the iterator over the column claims stored into the frame (`I661`).

  ## Main definitions

  * `J634`

  ## Main results

  * `box_w`, `pb3a`
-/

import Rv64mc.Proof.WalkT.S7A
import Rv64mc.Proof.WalkT.S7B
import Rv64mc.Proof.Runtime.BoxNewUninitT

namespace Rv64mc.Proof.WalkT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT BufT)
open Rv64mc.Proof.Bus.GkrT (VecOk vecOk_of)
open Rv64mc.Proof.Transcript.MerkleT (OpeningsT)
open Rv64mc.Gen.Verifier.Walk (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- Label 634 (pc 1268), the box (`a0`) allocated: `K`, the count not `0`, the box aligned and fresh after a memory
    `M0` (at or after the entry) with the frame objects, the openings and the ring weight's words, the memory agreeing
    with `M0` below `NEXT` at `M0` and on the frame. -/
def J634 : Inv := fun env ret top regs m R M =>
  K env ret top regs m R M ∧ R .x22 ≠ 0#64 ∧ (R .x10).toNat % 8 = 0 ∧
    ∃ M0 : MachineState, (env.next m).toNat ≤ (env.next M0).toNat ∧ (env.next M0).toNat ≤ (R .x10).toNat ∧
      (R .x10).toNat + 80 ≤ (env.next M).toNat ∧ R7 env top regs M0 (R .x22) ∧ OpeningsT env M0 (regs .x13) ∧
      VecOk env M0 (R .x24) (M0.getMem (top + 18446744073709551408#64)) (M0.getMem (top + 18446744073709551416#64)) ∧
      VecOk env M0 (R .x25) (M0.getMem (top + 18446744073709551392#64)) (M0.getMem (top + 18446744073709551400#64)) ∧
      ∀ b : Word, (b.toNat < (env.next M0).toNat ∨ top.toNat - 1264 ≤ b.toNat) → M.getMem b = M0.getMem b

/-- **The box's words** at `b + k` in a window and aligned. -/
theorem box_w {env : Env} {b : Word} {N : Nat} (h0 : 0x10000000 ≤ b.toNat) (h80 : b.toNat + 80 ≤ N)
    (hN : N ≤ env.heapEnd.toNat) (hend : env.heapEnd.toNat ≤ 0x78000000) (ha : b.toNat % 8 = 0) {k : Nat}
    (hk : k ≤ 72) (hk8 : k % 8 = 0) :
    inWindow (b + BitVec.ofNat 64 k) 8 = true ∧ (b + BitVec.ofNat 64 k).toNat % 8 = 0 := by
  have e : (b + BitVec.ofNat 64 k).toNat = b.toNat + k := toNat_add_ofNat (by omega)
  exact ⟨inWindow_iff.2 (.inl ⟨by omega, by omega⟩), by omega⟩

/-- **Labels 632 to 634**: `Box::new_uninit`, `J634`. -/
theorem pb3a (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needB : Nat} (hnB : 1264 + needB ≤ need)
    (hbox : Runtime.BoxNewUninitT.BoxNewUninitSpecT env 80 p L.boxNewUninit.idx needB) :
    Part env p i need 1264 J632 [(1268, J634)] := by
  intro Q ret top rest regs m hstop hstk hal hW h2 hC houts R M hI
  have g634 : Goes env p i Q ret top rest regs m 1268 J634 := houts (1268, J634) (by simp)
  clear houts
  have hlim : env.stackLimit.toNat + 1264 ≤ top.toNat := by omega
  obtain ⟨⟨hR, hR8, hB, hO⟩, hR7, h0, v1, v2⟩ := hI
  have hR' : R .x2 = top + 18446744073709550352#64 ∧ R .x8 = regs .x10 := ⟨hR, hR8⟩
  clear hR hR8
  have hlay := env.layout
  have htop := hW.top_le
  have esp : (top + 18446744073709550352#64).toNat = top.toNat - 1264 := by tn
  have hst : env.Static M := hB.1.2.2.1
  have hnx : (env.next M).toNat ≤ env.heapEnd.toNat := hB.1.1.2.1
  have hW' : Windows env (top + 18446744073709550352#64) M := (hW.after hB.1.2.1 hB.1.1.1).callee (by omega)
  have hX := PLift.up (And.intro hB (And.intro hO (And.intro hR7 (And.intro v1 v2))))
  clear hB hO hR7 v1 v2
  rv_introT hR'
  rv_symT hp stop [1268] with [hL, hlim] using [hbox]
  obtain ⟨hB, hO, hR7, v1, v2⟩ := hX.down
  have ha := hret1_16
  have hfr := hret1_17
  obtain ⟨hB', hO', rd, hb⟩ := base_call_k hB hO hC hlim hret1_14 hret1_18 hret1_15 (fun _ h => h.elim)
    (fun _ h => h.elim)
  exact g634 _ _ ⟨⟨rfl, rfl, hB', hO'⟩, h0, ha, M, hB.1.1.1, hfr.1, hfr.2, hR7, hO, v1, v2, fun b hb' =>
    hb'.elim (hb b) fun h => rd b h id⟩

end Rv64mc.Proof.WalkT
