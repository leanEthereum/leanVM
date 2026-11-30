/-
  Rv64mc.Proof.Bus.BusBalBC.CH1

  The side loop's head over a join parameter `J` reading only the claims' words, its start, and the lemmas that carry
  `J` through the side loop. Over `DMem` (`j_dmem`, `j_call`) the claims' buffer lies below `NEXT` at its snapshot
  (`clLow_snap`), so a step keeping the words below `NEXT` and the claims' header keeps `J`; over `BodyK`
  (`j_bodyK`) `J` at the iteration's start `M1` gives `J` now (the heap below `NEXT` at `M1` kept, `bodyK_low`, the
  header in `BKeep`'s ranges). `t1eG` is `BusBalB.PC.t1eB` (labels 477 to 482), the side's start `M1` the current
  memory, its continuation also given `J M1`.

  ## Main results

  * `j_dmem`, `j_call`, `j_bodyK`, `t1eG`
-/

import Rv64mc.Proof.Bus.BusBalBC.Defs
import Rv64mc.Proof.Bus.BusBalB.PCH7

namespace Rv64mc.Proof.Bus.BusBalBC

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Bus.BusBalB Rv64mc.Proof.Bus.BusBalB.PC
open Rv64mc.Proof.Bus.BusBalT (Ctx LInv BodyK EInv1 DMem FR rec_eq bodyK_slot bodyK_low)
open Rv64mc.Gen.Verifier.Bus.VerifyBusBalance (Link tmpl)

variable {env : Env} {ret top : Word} {regs : Reg → Word} {m : MachineState}

/-- **`J` kept** by a memory agreeing below `NEXT` and on the claims' header, over `DMem`. -/
theorem j_dmem {J : MachineState → Prop} {k : Nat} {M1 M X : MachineState} {t1 t2 t3 : Word} (hJ : KeepJ top J)
    (hj : J M) (ht : 1152 ≤ top.toNat) (hD : DMem env ret top regs m k M1 t1 t2 t3 M)
    (hk : ∀ a : Word, a.toNat < (env.next M).toNat → X.getMem a = M.getMem a)
    (hf : FR (top.toNat - 648) (top.toNat - 624) M X) : J X := by
  obtain ⟨M0, -, hS0, hCl, hFc, -⟩ := hD.2.2.2.2.2.2.2
  exact keepJ_low hJ hj ht ((clLow_snap hCl ht hFc).mono hS0.1) hk hf

/-- **`J` kept** by a memory agreeing below `NEXT` and at or above the frame's stack pointer, over `DMem`. -/
theorem j_call {J : MachineState → Prop} {k : Nat} {M1 M X : MachineState} {t1 t2 t3 : Word} (hJ : KeepJ top J)
    (hj : J M) (ht : 1152 ≤ top.toNat) (hD : DMem env ret top regs m k M1 t1 t2 t3 M)
    (hk : ∀ a : Word, (a.toNat < (env.next M).toNat ∨ top.toNat - 1152 ≤ a.toNat) → X.getMem a = M.getMem a) :
    J X :=
  j_dmem hJ hj ht hD (fun a ha => hk a (.inl ha))
    (fun a h1 _ => hk a (.inr (Nat.le_trans (Nat.sub_le_sub_left (by decide) _) h1)))

/-- **`J` at the iteration's start gives `J` now**, over `BodyK`. -/
theorem j_bodyK {J : MachineState → Prop} {k : Nat} {M1 M : MachineState} (hJ : KeepJ top J) (hj : J M1)
    (hC : Ctx env top regs m) (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat)
    (hK : BodyK env ret top regs m k M1 M) : J M := by
  obtain ⟨R1, hI⟩ := hK.2.1
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, M0, -, hS0, hCl, hFc, -⟩ := hI
  have ht : 1152 ≤ top.toNat := by omega
  exact keepJ_low hJ hj ht ((clLow_snap hCl ht hFc).mono hS0.1) (fun a ha => bodyK_low hC hlim hK ha)
    (fun a h1 h2 => hK.2.2.1.2.2.1 a (Nat.le_trans (Nat.sub_le_sub_left (by decide) _) h1)
      (Nat.lt_of_lt_of_le h2 (Nat.sub_le_sub_left (by decide) _)))

set_option rv_sym.heap true in
/-- **The record's address** (labels 477 to 482), `HX` from `LInvB k`, `J` at the side's start. -/
theorem t1eG (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 1152 ≤ need)
    (h16 : top.toNat % 16 = 0) (hW : Windows env top m) (hC : Ctx env top regs m) (k : Nat)
    {J : MachineState → Prop}
    (hnext : ∀ M1 R M, (EInv1 env ret top regs m k M1 R M ∧ HX env top regs m k M1 0 M) ∧ J M1 →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 964, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, LInvB env ret top regs m k R M ∧ J M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 954, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨hIB, hj⟩
  have hlim : env.stackLimit.toNat + 1152 ≤ top.toNat := by omega
  have hH : HX env top regs m k M 0 M := ⟨bxj_of_linvB hIB, rfl, by omega⟩
  have hI := hIB.1
  obtain ⟨h2, h8, h9, h23, h24, hk3, hB, -⟩ := id hI
  have hR : R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10 ∧ R .x9 = top + 18446744073709551192#64 ∧
    R .x23 = BitVec.ofNat 64 k ∧ R .x24 = 9223372036854775800#64 := ⟨h2, h8, h9, h23, h24⟩
  have hK : BodyK env ret top regs m k M M :=
    ⟨hB, ⟨R, hI⟩, BusBalT.BKeep.refl, BusBalT.FR.refl, BusBalT.FR.refl, fun _ _ _ => rfl, le_refl _⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hX := PLift.up (And.intro hK (And.intro hH hj))
  clear hB h2 h8 h9 h23 h24 hI hK hIB hH hj
  generalize hkw : BitVec.ofNat 64 k = kw at hR
  rv_introT hR
  rv_symT hp stop [964] with [hlim]
  subst hkw
  refine hnext M _ _ ⟨⟨⟨rfl, rfl, rfl, rfl, rec_eq top k, hk3,
    bodyK_slot (c := 18446744073709550712#64) hC.tO hlim (by decide) (by decide) (by decide) hX.down.1, by rdf⟩,
    hx_slot hC hlim (by decide) hX.down.2.1⟩, hX.down.2.2⟩

end Rv64mc.Proof.Bus.BusBalBC

/-- info: 'Rv64mc.Proof.Bus.BusBalBC.t1eG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.BusBalBC.t1eG
