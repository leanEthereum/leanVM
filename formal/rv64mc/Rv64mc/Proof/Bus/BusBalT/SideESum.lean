/-
  Rv64mc.Proof.Bus.BusBalT.SideESum

  A second total contract of `<E>::sum::<Chain<vec::IntoIter<E>, vec::IntoIter<E>>>` (`SumChainAnyT`), beside
  `SumChainT.SumChainSafeT`: each iterator may also be empty (its pointer equal to its end) with a pointer of any
  alignment (`IterAny`). `verify_bus_balance`'s side loop passes its first two tables (template label 811), and an
  empty table's pointer is not tracked there (`TabOk` says nothing of it), so `IterOk`'s alignment cannot be shown
  for it. An empty iterator is never read: the code compares its pointer with its end first.

  ## Main definitions

  * `IterAny`, `SumPreAny`, `SumChainAnyT`

  ## Main results

  * `sumChainAny`
-/

import Rv64mc.Proof.Field.SumChainT

namespace Rv64mc.Proof.Bus.BusBalT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV
open Rv64mc.Proof.Field.SumChainT (IterOk Win Cont ret_ok second_ok)
open Rv64mc.Gen.Verifier.Field.E.SumChainIntoIterEIntoIterE (Link tmpl)

/-- An optional `vec::IntoIter<E>`: empty (pointer `q` equal to its end `e`), or `IterOk`. -/
def IterAny (tag q e : Word) : Prop := e = q ∨ IterOk tag q e

/-- `SumChainT.SumPreT` with `IterAny` for each iterator. -/
def SumPreAny (regs : Reg → Word) (m : MachineState) : Prop :=
  (regs .x10).toNat % 8 = 0 ∧ Win (regs .x10) 64 ∧
    IterAny (m.getMem (regs .x10)) (m.getMem (regs .x10 + 8#64)) (m.getMem (regs .x10 + 24#64)) ∧
    IterAny (m.getMem (regs .x10 + 32#64)) (m.getMem (regs .x10 + 40#64)) (m.getMem (regs .x10 + 56#64))

/-- **The total contract with empty iterators of any pointer**: it returns, writing nothing. -/
def SumChainAnyT (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need SumPreAny (fun _ _ _ _ => True)

/-- `AbiRegs` through writes of registers it does not read. -/
local macro "abi_ok " h:term : tactic =>
  `(tactic| ((repeat rw [AbiRegs.updReg_iff (by decide)]) <;> exact $h))

variable {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame} {regs : Reg → Word} {m : MachineState}

/-- The second iterator, present and empty: its pointer and end compared, the return. -/
theorem second_eq (hp : p[i]? = some (tmpl L)) (hk : Cont env p Q ret top rest regs m) (hst : env.Static m)
    (hnx : (env.next m).toNat ≤ env.heapEnd.toNat) (hal : (regs .x10).toNat % 8 = 0) (hw : Win (regs .x10) 64)
    (he : m.getMem (regs .x10 + 56#64) = m.getMem (regs .x10 + 40#64))
    {r : Reg → Word} (h1 : r .x1 = ret) (ha : AbiRegs top regs r) (h12 : r .x12 = regs .x10) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 36, ret, top⟩ :: rest, r, m⟩ := by
  unfold Win at hw
  rv_symT hp stop [42, 54] with [h12]
  · exact ret_ok hp hk hst hnx (by tnorm; exact h1) (by abi_ok ha)
  · rw [h12] at hc
    exact absurd he.symm hc

/-- The second iterator, present: `second_ok`, or `second_eq` when empty. -/
theorem second_any (hp : p[i]? = some (tmpl L)) (hk : Cont env p Q ret top rest regs m) (hst : env.Static m)
    (hnx : (env.next m).toNat ≤ env.heapEnd.toNat) (hal : (regs .x10).toNat % 8 = 0) (hw : Win (regs .x10) 64)
    (hb : IterAny (m.getMem (regs .x10 + 32#64)) (m.getMem (regs .x10 + 40#64)) (m.getMem (regs .x10 + 56#64)))
    {r : Reg → Word} (h1 : r .x1 = ret) (ha : AbiRegs top regs r) (h12 : r .x12 = regs .x10)
    (htag : m.getMem (regs .x10 + 32#64) ≠ 0#64) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 36, ret, top⟩ :: rest, r, m⟩ := by
  rcases hb with he | hb
  · exact second_eq hp hk hst hnx hal hw he h1 ha h12
  · exact second_ok hp hk hst hnx hal hw hb h1 ha h12 htag

/-- `SumChainT.loopA_ok` with the second iterator `IterAny`. -/
theorem loopA_any (hp : p[i]? = some (tmpl L)) (hk : Cont env p Q ret top rest regs m) (hst : env.Static m)
    (hnx : (env.next m).toNat ≤ env.heapEnd.toNat) (hal : (regs .x10).toNat % 8 = 0) (hw : Win (regs .x10) 64)
    (hb : IterAny (m.getMem (regs .x10 + 32#64)) (m.getMem (regs .x10 + 40#64)) (m.getMem (regs .x10 + 56#64))) :
    ∀ k r M, (M = m ∧ r .x1 = ret ∧ AbiRegs top regs r ∧ r .x12 = regs .x10 ∧
      r .x13 = m.getMem (regs .x10 + 32#64) ∧ (r .x14).toNat + k = (r .x15).toNat ∧ k % 16 = 0 ∧
      0 < k ∧ (r .x14).toNat % 8 = 0 ∧ Win (r .x14) k) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 18, ret, top⟩ :: rest, r, M⟩ := by
  refine Total.loop (I := rvIsa) _ fun k r M ⟨hM, h1, ha, h12, h13, h14, hk16, hk0, ha14, hwk⟩ ih => ?_
  subst hM
  unfold Win at hwk
  have h' : (r .x14 + 16#64).toNat = (r .x14).toNat + 16 := toNat_add_ofNat (by omega)
  rv_symT hp stop [36, 54] with [h13]
  · refine ih (k - 16) _ _ (by omega) ⟨rfl, ?_, ?_, ?_, ?_, ?_, by omega, ?_, ?_, ?_⟩
    · tnorm; exact h1
    · abi_ok ha
    · tnorm; exact h12
    · tnorm; exact h13
    · tnorm; omega
    · have : (r .x14 + 16#64).toNat ≠ (r .x15).toNat := fun h => hc (BitVec.eq_of_toNat_eq h)
      omega
    · tnorm; omega
    · unfold Win; tnorm; omega
  · exact ret_ok hp hk hst hnx (by tnorm; exact h1) (by abi_ok ha)
  · exact second_any hp hk hst hnx hal hw hb (by tnorm; exact h1) (by abi_ok ha) (by tnorm; exact h12) (h13 ▸ hc)

set_option rv_sym.heap true in
/-- **`E::sum::<Chain<…>>` is total** under `SumPreAny`, with no stack. -/
theorem sumChainAny (hp : p[i]? = some (tmpl L)) : SumChainAnyT env p i 0 := by
  rv_autoT hp
  · exact ret_ok hp hk hpre_4 hpre_5 rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact second_any hp hk hpre_4 hpre_5 hpre_6 hpre_7 hpre_9 rfl
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl hc
  · exact second_any hp hk hpre_4 hpre_5 hpre_6 hpre_7 hpre_9 rfl
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl hc
  · exact ret_ok hp hk hpre_4 hpre_5 rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · rcases hpre_8 with he | hb
    · exact absurd he.symm hc
    obtain ⟨hle, h16, hq8, hwq⟩ := hb.resolve_left hc_1
    have hne : (m.getMem (regs .x10 + 8#64)).toNat ≠ (m.getMem (regs .x10 + 24#64)).toNat :=
      fun h => hc (BitVec.eq_of_toNat_eq h)
    exact loopA_any hp hk hpre_4 hpre_5 hpre_6 hpre_7 hpre_9
      ((m.getMem (regs .x10 + 24#64)).toNat - (m.getMem (regs .x10 + 8#64)).toNat) _ _
      ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl,
        by dsimp only [Tactic.rf]; omega, by omega, by omega, hq8, hwq.resolve_left (Ne.symm hne)⟩

end Rv64mc.Proof.Bus.BusBalT

/-- info: 'Rv64mc.Proof.Bus.BusBalT.sumChainAny' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.BusBalT.sumChainAny
