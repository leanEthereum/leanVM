/-
  Rv64mc.Proof.Multilinear.StackOffsetsW

  `stack_offsets(sizes)` returns `Model.stackOffsetsRust` of the sizes: the functional total contract (`SpecF`) and
  the windowed partial one it gives (`specW`). The precondition is `StackOffsetsT`'s with the sizes `ws` at `a1`
  (`SliceArgs WordsAt`) and apart from the result's slot; the postcondition `StackOffsetsT`'s (`ClonePostT`) and the
  class-C spec's (`StackOffsets.Post`: the offsets' vector and the log `Model.stackOffsetsRust` gives).

  The proof is `StackOffsetsT.total`'s, `try_allocate_in` by its contract with the zeroed bytes
  (`TryAllocSpecZT`), the parts `StackOffsetsW.Loops`'.

  ## Main definitions

  * `PreF`, `SpecF`, `specW`

  ## Main results

  * `total`, `ofT`
-/

import Rv64mc.Proof.Multilinear.StackOffsetsW.Loops
import Rv64mc.Proof.Runtime.TryAllocateInZT
import Rv64mc.Core.HoldsOfHoldsTStop

namespace Rv64mc.Proof.Multilinear.StackOffsetsW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (BufT)
open Rv64mc.Proof.Runtime.TryAllocateInZT (TryAllocSpecZT)
open Rv64mc.Proof.Multilinear.StackOffsetsT
open Rv64mc.Gen.Verifier.Multilinear.StackOffsets (Link tmpl)

/-- **The functional precondition**: the total one, the sizes `ws` at `a1` (`a2` their count), apart from the
    result's slot. -/
def PreF (env : Env) (ws : List Word) (regs : Reg → Word) (m : MachineState) : Prop :=
  PreT env regs m ∧ ws.length = (regs .x12).toNat ∧ WordsAt m (regs .x11) ws ∧
    (ws.length = 0 ∨ (regs .x11).toNat + 8 * ws.length ≤ (regs .x10).toNat ∨
      (regs .x10).toNat + 32 ≤ (regs .x11).toNat)

/-- **The functional total contract of `stack_offsets`.** -/
def SpecF (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ ws, HoldsT env p i need (PreF env ws) (PostF env ws) (Spec.Whir.SretOut 32) AbortStop

/-- **The windowed partial contract.** -/
def specW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ ws, HoldsW env p i need (PreF env ws) (PostF env ws) (Spec.Whir.SretOut 32)

theorem ofT {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : SpecF env p i need) : specW env p i need :=
  fun ws => (h ws).holds_abort_code

set_option rv_sym.heap true in
/-- **`stack_offsets` returns `Model.stackOffsetsRust`**, with 64 bytes of stack beyond its callees'. -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needT needP needH : Nat} (hnT : 64 + needT ≤ need) (hnP : 64 + needP ≤ need) (hnH : 64 + needH ≤ need)
    (hta : TryAllocSpecZT env p L.tryAllocateInInVerifier.idx needT)
    (hpb : Aborts env p L.panicBoundsCheck.idx needP)
    (hhe : Aborts env p L.handleError.idx needH) : SpecF env p i need := by
  intro ws
  rv_autoT hp stop [56, 66] with [hL] using [hta, hhe]
  all_goals
    have hlay := env.layout
    rw [hpre_2] at hpre_6
    have hlim : env.stackLimit.toNat + 64 ≤ top.toNat := by omega
    obtain ⟨hF0, hS0, hn0, hsl0, hc0⟩ := saved_ok (out := Spec.Whir.SretOut 32 regs m) (ret := ret) (regs := regs)
      hlim hpre_5 hpre_4
    simp only [saved] at hF0 hS0 hn0 hsl0 hc0
    have t64 : (top + 18446744073709551552#64).toNat = top.toNat - 64 :=
      Runtime.CloneT.toNat_add_neg (c := 18446744073709551552#64) (k := 64) rfl (by omega)
    have t56 : (top + 18446744073709551560#64).toNat = top.toNat - 56 :=
      Runtime.CloneT.toNat_add_neg (c := 18446744073709551560#64) (k := 56) rfl (by omega)
    have hF1 := hF0.trans hret1_14 (by rw [t64]; omega) fun b hb => Or.inl (by
      change InRange (top + 18446744073709551560#64) tryAllocBytes b at hb
      unfold InRange tryAllocBytes at hb; rw [t56] at hb; omega)
    have hsl1 : Slots m1 top ret regs := slots_keep (by omega)
      (fun a h1 h2 => keep1_1 a (BitVec.le_def.2 (by rw [t64]; omega)) fun hb => by
        change InRange (top + 18446744073709551560#64) tryAllocBytes a at hb
        unfold InRange tryAllocBytes at hb; rw [t56] at hb; omega) hsl0
    obtain ⟨hn8, hok⟩ := hret1_17 hc_1
    obtain ⟨-, hz⟩ := hret1_16 hc_1
    rw [show (8#64 : Word).toNat = 8 from rfl, cap_slot, ptr_slot] at hok hz
    rw [show (8#64 : Word).toNat = 8 from rfl] at hn8
    have hge := hpre_15.next_ge
    have hcap : m1.getMem (top + 18446744073709551568#64) = regs .x12 := by
      rcases hok with ⟨h0, h1⟩ | ⟨-, h1, -⟩
      · rw [h1]; exact (BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_ofNat]; omega) : (0#64 : Word) = regs .x12)
      · exact h1
    have hbuf : (regs .x12).toNat = 0 ∨ (0x10000000 ≤ (m1.getMem (top + 18446744073709551576#64)).toNat ∧
        (env.next m).toNat ≤ (m1.getMem (top + 18446744073709551576#64)).toNat ∧
        (m1.getMem (top + 18446744073709551576#64)).toNat + 8 * (regs .x12).toNat ≤ (env.next m1).toNat ∧
        (m1.getMem (top + 18446744073709551576#64)).toNat % 8 = 0) := by
      rcases hok with ⟨h0, -⟩ | ⟨-, -, hfr, h8⟩
      · exact .inl (by omega)
      · unfold Env.Fresh at hfr; rw [hn0] at hfr; exact .inr ⟨by omega, hfr.1, by omega, h8⟩
    have hZ : WordsAt m1 (m1.getMem (top + 18446744073709551576#64)) (init ws).1 := by
      simp only [init]
      rcases hbuf with h0 | ⟨h1, -, h3, h8⟩
      · rw [hpre_11, h0]
        exact ⟨by simp only [List.length_replicate, Nat.mul_zero, Nat.add_zero]; exact BitVec.isLt _,
          fun k hk => absurd hk (by simp)⟩
      · have hnx1 := hret1_14.2.1
        refine wordsAt_zero h8 (by omega) fun k hk => ?_
        rcases hz with ⟨h0, -⟩ | ⟨-, -, -, hz'⟩
        · omega
        · exact hz' (by decide) k (by rw [← hpre_11]; omega)
    have hSz : Sz m1 regs ws := fun j hj => by
      rcases hpre_10 with h0 | ⟨-, h2, -⟩
      · omega
      · unfold Env.Live at h2
        have e : (regs .x11 + BitVec.ofNat 64 (8 * j)).toNat = (regs .x11).toNat + 8 * j := toNat_add_ofNat (by omega)
        rw [hF1.getMem_below_next hpre_5 (by rw [e]; omega) fun hb => by
          change InRange (regs .x10) 32 _ at hb; unfold InRange at hb; rw [e] at hb; omega]
        exact hpre_12.2 j hj
    have hc1 := hret1_19.trans hc0
    have hO := outerF (P := m1.getMem (top + 18446744073709551576#64)) (ws := ws) hp hL hnP hpb hpre_11
      (finF hp hL (exitF hp hL hpre_11 (BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, hpre_11,
        Nat.mod_eq_of_lt (by omega)])) hk hlim hpre_15 hpre_14 ⟨hpre_6, hpre_7⟩ hpre_8 hpre_9 hn8)) hstop hpre_3
      hpre_5 hpre_15 hpre_14 hpre_10
    have hmid := midF hp hL hlim hpre_15 hpre_14 hO
    have hmax := maxLoopF hp hL hpre_11 hpre_5 hpre_15 hpre_10 hmid
    have hI66 : ∀ R, R .x2 = top + 18446744073709551552#64 → R .x19 = regs .x19 → R .x20 = regs .x20 →
        R .x21 = regs .x21 → R .x22 = regs .x22 → R .x23 = regs .x23 → R .x24 = regs .x24 → R .x25 = regs .x25 →
        R .x26 = regs .x26 → R .x27 = regs .x27 → R .x8 = regs .x12 → R .x9 = regs .x10 →
        R .x10 = regs .x12 → R .x18 = regs .x11 → R .x13 = regs .x12 <<< 3 →
        Inv66 env m top ret (m1.getMem (top + 18446744073709551576#64)) regs R m1 :=
      fun R h2 h19 h20 h21 h22 h23 h24 h25 h26 h27 h8 h9 h10 h18 h13 =>
        ⟨⟨⟨h2, h19, h20, h21, h22, h23, h24, h25, h26, h27, hsl1, hF1, hret1_15, hc1⟩, h8, h9, h10, h18, hbuf⟩, rfl,
          h13⟩
  · have hw0 : ws = [] := List.eq_nil_of_length_eq_zero (by rw [hpre_11, hc]; rfl)
    exact hmid _ _ ⟨hI66 _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hcap rfl rfl, hSz, hZ,
      by simp only [Tactic.rf]; rw [hw0]; rfl⟩
  all_goals
    have hn0 : (regs .x12).toNat ≠ 0 := by
      first | exact fun h => hc_2 (BitVec.eq_of_toNat_eq h) | exact fun h => hc (BitVec.eq_of_toNat_eq h)
    obtain ⟨a1, a2, a3⟩ : 0x10000000 ≤ (regs .x11).toNat ∧
        (regs .x11).toNat + 8 * (regs .x12).toNat ≤ (env.next m).toNat ∧ (regs .x11).toNat % 8 = 0 := by
      rcases hpre_10 with h | ⟨h1, h2, h3⟩
      · exact absurd h hn0
      · unfold Env.Live at h2; exact ⟨h1, by omega, h3⟩
    have hv0 : m1.getMem (regs .x11) = ws[0]'(by omega) := by
      have := hSz 0 (by omega); simpa using this
  · exact (elem_ok (j := 0) a1 a2 a3 hpre_5 hpre_15.heapEnd_le (by omega) (Nat.pos_of_ne_zero hn0)).1
  · exact (elem_ok (j := 0) a1 a2 a3 hpre_5 hpre_15.heapEnd_le (by omega) (Nat.pos_of_ne_zero hn0)).2
  · have hn1 : ws.length = 1 := by rw [hpre_11, hc]; rfl
    exact hmid _ _ ⟨hI66 _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hcap rfl rfl, hSz, hZ,
      by simp only [Tactic.rf]; rw [hv0, big_one ws hn1]⟩
  · have hn1 : (regs .x12).toNat ≠ 1 := fun h => hc (BitVec.eq_of_toNat_eq h)
    refine hmax ((regs .x12).toNat - 2) _ _ ⟨⟨hI66 _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hcap rfl rfl, rfl,
      0, by omega, ?_⟩, hSz, hZ, fun j hj => ?_⟩
    · simp only [Tactic.rf]; rw [toNat_add_ofNat (by omega)]
    · simp only [Tactic.rf]
      rw [hv0, show j = 0 by omega, max_one ws (by omega)]

end Rv64mc.Proof.Multilinear.StackOffsetsW

/-- info: 'Rv64mc.Proof.Multilinear.StackOffsetsW.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Multilinear.StackOffsetsW.total
