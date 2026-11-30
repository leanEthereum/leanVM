/-
  Rv64mc.Proof.Bus.BusBalW.Side.SumAny

  `<E>::sum::<Chain<vec::IntoIter<E>, vec::IntoIter<E>>>` (index 34) computes its sum also when an iterator is
  empty with a pointer of any alignment (`BusBalT.SumPreAny`): the side loop's tail passes its first two tables
  (template label 811), and an empty table's pointer is not tracked there. The proof is `SumChainW.total`'s, with
  `BusBalT.sumChainAny`'s empty second iterator (`second_eqF`), the first iterator's loop ending in either
  (`loopA_anyF`).

  ## Main definitions

  * `PreAnyF`, `SumAnyFT`

  ## Main results

  * `second_eqF`, `second_anyF`, `loopA_anyF`, `sumAnyF`
-/

import Rv64mc.Proof.Field.SumChainW
import Rv64mc.Proof.Bus.BusBalT.SideESum

namespace Rv64mc.Proof.Bus.BusBalW.Side

open RiscvZkvm.Rv64 Lprog Lprog.RiscV
open Rv64mc.Proof.Field.SumChainT (IterOk Win)
open Rv64mc.Proof.Field.SumChainW (ItAt PostF ContF accL accL_succ elem_val ret_ok nil_of_eq second_ok)
open Rv64mc.Proof.Bus.BusBalT (IterAny SumPreAny)
open Rv64mc.Gen.Verifier.Field.E.SumChainIntoIterEIntoIterE (Link tmpl)

/-- `SumPreAny`, the first iterator holding `xs`, the second `ys`. -/
def PreAnyF (xs ys : List Model.Limbs) (regs : Reg → Word) (m : MachineState) : Prop :=
  SumPreAny regs m ∧ ItAt m (m.getMem (regs .x10)) (m.getMem (regs .x10 + 8#64)) (m.getMem (regs .x10 + 24#64)) xs ∧
    ItAt m (m.getMem (regs .x10 + 32#64)) (m.getMem (regs .x10 + 40#64)) (m.getMem (regs .x10 + 56#64)) ys

/-- **The functional total contract with empty iterators of any pointer.** -/
def SumAnyFT (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ xs ys, HoldsT env p i need (PreAnyF xs ys) (PostF xs ys)

/-- `AbiRegs` through writes of registers it does not read. -/
local macro "abi_ok " h:term : tactic =>
  `(tactic| ((repeat rw [AbiRegs.updReg_iff (by decide)]) <;> exact $h))

variable {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame} {regs : Reg → Word} {m : MachineState}

/-- The second iterator, present and empty: the return with the first's sum. -/
theorem second_eqF (hp : p[i]? = some (tmpl L)) {xs ys : List Model.Limbs}
    (hk : ContF env p Q xs ys ret top rest regs m) (hst : env.Static m)
    (hnx : (env.next m).toNat ≤ env.heapEnd.toNat) (hal : (regs .x10).toNat % 8 = 0) (hw : Win (regs .x10) 64)
    (he : m.getMem (regs .x10 + 56#64) = m.getMem (regs .x10 + 40#64))
    (hy : ItAt m (m.getMem (regs .x10 + 32#64)) (m.getMem (regs .x10 + 40#64)) (m.getMem (regs .x10 + 56#64)) ys)
    {r : Reg → Word} (h1 : r .x1 = ret) (ha : AbiRegs top regs r) (h12 : r .x12 = regs .x10)
    (h10 : r .x10 = (Model.eSum xs).1) (h11 : r .x11 = (Model.eSum xs).2) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 36, ret, top⟩ :: rest, r, m⟩ := by
  have hys : ys = [] := by
    rcases hy with h | h
    · exact h.2
    · exact nil_of_eq (.inr h) h.1 he.symm
  subst hys
  unfold Win at hw
  rv_symT hp stop [42, 54] with [h12]
  · exact ret_ok hp hk hst hnx (by tnorm; exact h1) (by abi_ok ha) (by tnorm; rw [List.append_nil]; exact h10)
      (by tnorm; rw [List.append_nil]; exact h11)
  · rw [h12] at hc
    exact absurd he.symm hc

/-- The second iterator, present: `SumChainW.second_ok`, or `second_eqF` when empty. -/
theorem second_anyF (hp : p[i]? = some (tmpl L)) {xs ys : List Model.Limbs}
    (hk : ContF env p Q xs ys ret top rest regs m) (hst : env.Static m)
    (hnx : (env.next m).toNat ≤ env.heapEnd.toNat) (hal : (regs .x10).toNat % 8 = 0) (hw : Win (regs .x10) 64)
    (hb : IterAny (m.getMem (regs .x10 + 32#64)) (m.getMem (regs .x10 + 40#64)) (m.getMem (regs .x10 + 56#64)))
    (hy : ItAt m (m.getMem (regs .x10 + 32#64)) (m.getMem (regs .x10 + 40#64)) (m.getMem (regs .x10 + 56#64)) ys)
    {r : Reg → Word} (h1 : r .x1 = ret) (ha : AbiRegs top regs r) (h12 : r .x12 = regs .x10)
    (htag : m.getMem (regs .x10 + 32#64) ≠ 0#64) (h10 : r .x10 = (Model.eSum xs).1)
    (h11 : r .x11 = (Model.eSum xs).2) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 36, ret, top⟩ :: rest, r, m⟩ := by
  rcases hb with he | hb
  · exact second_eqF hp hk hst hnx hal hw he hy h1 ha h12 h10 h11
  · exact second_ok hp hk hst hnx hal hw hb hy h1 ha h12 htag h10 h11

/-- `SumChainW.loopA_ok` with the second iterator `IterAny`. -/
theorem loopA_anyF (hp : p[i]? = some (tmpl L)) {xs ys : List Model.Limbs}
    (hk : ContF env p Q xs ys ret top rest regs m) (hst : env.Static m)
    (hnx : (env.next m).toNat ≤ env.heapEnd.toNat) (hal : (regs .x10).toNat % 8 = 0) (hw : Win (regs .x10) 64)
    (hb : IterAny (m.getMem (regs .x10 + 32#64)) (m.getMem (regs .x10 + 40#64)) (m.getMem (regs .x10 + 56#64)))
    (hy : ItAt m (m.getMem (regs .x10 + 32#64)) (m.getMem (regs .x10 + 40#64)) (m.getMem (regs .x10 + 56#64)) ys)
    {q : Word} (he : EListAt m q xs) :
    ∀ k r M, (M = m ∧ r .x1 = ret ∧ AbiRegs top regs r ∧ r .x12 = regs .x10 ∧
      r .x13 = m.getMem (regs .x10 + 32#64) ∧ (r .x14).toNat + k = (r .x15).toNat ∧ k % 16 = 0 ∧
      0 < k ∧ (r .x14).toNat % 8 = 0 ∧ Win (r .x14) k ∧ k ≤ 16 * xs.length ∧
      r .x14 = q + BitVec.ofNat 64 (16 * (xs.length - k / 16)) ∧ (r .x15).toNat = q.toNat + 16 * xs.length ∧
      r .x10 = (accL Model.eZero xs (xs.length - k / 16)).1 ∧
      r .x11 = (accL Model.eZero xs (xs.length - k / 16)).2) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 18, ret, top⟩ :: rest, r, M⟩ := by
  refine Total.loop (I := rvIsa) _
    fun k r M ⟨hM, h1, ha, h12, h13, h14, hk16, hk0, ha14, hwk, hkb, hq, h15, h10, h11⟩ ih => ?_
  subst hM
  unfold Win at hwk
  have h' : (r .x14 + 16#64).toNat = (r .x14).toNat + 16 := toNat_add_ofNat (by omega)
  have hv := elem_val he (j := xs.length - k / 16) (by omega)
  rw [← hq] at hv
  have hs := accL_succ (a := Model.eZero) (es := xs) (j := xs.length - k / 16) (by omega)
  have hlast : r .x14 + 16#64 = r .x15 → xs.length - k / 16 + 1 = xs.length := fun hc => by
    have := congrArg BitVec.toNat hc; rw [h'] at this; omega
  have hsum : accL Model.eZero xs xs.length = Model.eSum xs := by rw [accL, List.take_length]; rfl
  rv_symT hp stop [36, 54] with [h13]
  · refine ih (k - 16) _ _ (by omega) ⟨rfl, ?_, ?_, ?_, ?_, ?_, by omega, ?_, ?_, ?_, by omega, ?_, ?_, ?_, ?_⟩
    · tnorm; exact h1
    · abi_ok ha
    · tnorm; exact h12
    · tnorm; exact h13
    · tnorm; omega
    · have : (r .x14 + 16#64).toNat ≠ (r .x15).toNat := fun h => hc (BitVec.eq_of_toNat_eq h)
      omega
    · tnorm; omega
    · unfold Win; tnorm; omega
    · tnorm; rw [hq, BitVec.add_assoc]; congr 1
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    · tnorm; exact h15
    · tnorm; rw [show xs.length - (k - 16) / 16 = xs.length - k / 16 + 1 by omega, hs, hv.1, h10]
      exact BitVec.xor_comm _ _
    · tnorm; rw [show xs.length - (k - 16) / 16 = xs.length - k / 16 + 1 by omega, hs, hv.2, h11]
      exact BitVec.xor_comm _ _
  · obtain rfl : ys = [] := (hy.resolve_right fun h => h.1 (h13 ▸ hc)).2
    refine ret_ok hp hk hst hnx (by tnorm; exact h1) (by abi_ok ha) ?_ ?_
    · tnorm; rw [List.append_nil, ← hsum, ← hlast hc_1, hs, hv.1, h10]; exact BitVec.xor_comm _ _
    · tnorm; rw [List.append_nil, ← hsum, ← hlast hc_1, hs, hv.2, h11]; exact BitVec.xor_comm _ _
  · refine second_anyF hp hk hst hnx hal hw hb hy (by tnorm; exact h1) (by abi_ok ha) (by tnorm; exact h12)
      (h13 ▸ hc) ?_ ?_
    · tnorm; rw [← hsum, ← hlast hc_1, hs, hv.1, h10]; exact BitVec.xor_comm _ _
    · tnorm; rw [← hsum, ← hlast hc_1, hs, hv.2, h11]; exact BitVec.xor_comm _ _

set_option rv_sym.heap true in
/-- **`E::sum::<Chain<…>>` computes its sum** under `SumPreAny`, with no stack. -/
theorem sumAnyF (hp : p[i]? = some (tmpl L)) : SumAnyFT env p i 0 := by
  intro xs ys
  rv_autoT hp
  · obtain rfl : xs = [] := (hpre_10.resolve_right fun h => h.1 hc_1).2
    obtain rfl : ys = [] := (hpre_11.resolve_right fun h => h.1 hc).2
    exact ret_ok hp hk hpre_4 hpre_5 rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hc_1 rfl
  · obtain rfl : xs = [] := (hpre_10.resolve_right fun h => h.1 hc_1).2
    exact second_anyF hp hk hpre_4 hpre_5 hpre_6 hpre_7 hpre_9 hpre_11 rfl
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl hc hc_1 rfl
  · obtain rfl := nil_of_eq hpre_10 hc_1 hc_2
    exact second_anyF hp hk hpre_4 hpre_5 hpre_6 hpre_7 hpre_9 hpre_11 rfl
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl hc rfl rfl
  · obtain rfl := nil_of_eq hpre_10 hc_1 hc_2
    obtain rfl : ys = [] := (hpre_11.resolve_right fun h => h.1 hc).2
    exact ret_ok hp hk hpre_4 hpre_5 rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl
  · rcases hpre_8 with he | hb
    · exact absurd he.symm hc
    obtain ⟨hle, h16, hq8, hwq⟩ := hb.resolve_left hc_1
    obtain ⟨-, hl, hq⟩ := hpre_10.resolve_left fun h => hc_1 h.1
    have hbd := hl.1
    simp only [Layouts.E.byteSize] at hbd
    have hqn := congrArg BitVec.toNat hq
    rw [toNat_add_ofNat (by omega)] at hqn
    have hne : (m.getMem (regs .x10 + 8#64)).toNat ≠ (m.getMem (regs .x10 + 24#64)).toNat :=
      fun h => hc (BitVec.eq_of_toNat_eq h)
    refine loopA_anyF hp hk hpre_4 hpre_5 hpre_6 hpre_7 hpre_9 hpre_11 hl
      ((m.getMem (regs .x10 + 24#64)).toNat - (m.getMem (regs .x10 + 8#64)).toNat) _ _
      ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, ?_, ?_, ?_, hq8,
        hwq.resolve_left (Ne.symm hne), ?_, ?_, ?_, ?_, ?_⟩
    all_goals try dsimp only [Tactic.rf]
    all_goals try omega
    all_goals rw [show xs.length - ((m.getMem (regs .x10 + 24#64)).toNat - (m.getMem (regs .x10 + 8#64)).toNat) / 16
      = 0 by omega]
    all_goals first | simp | rfl

end Rv64mc.Proof.Bus.BusBalW.Side

/-- info: 'Rv64mc.Proof.Bus.BusBalW.Side.sumAnyF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.BusBalW.Side.sumAnyF
