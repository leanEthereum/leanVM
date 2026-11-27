/-
  Rv64mc.Proof.Bus.BusBalT.Gk

  From the depth's check (instruction 52) of `verify_bus_balance` to the batched GKR's return (instruction 100):
  `bus_grinding_bits`, `grind_check` (its error to the result), the tuple weights (`samples(16)` into `sp + 0x1c8`),
  `beta` (`Sponge::sample`, stored at `sp + 0x100` and `sp + 0xf8`), `verify_gkr_grand_products` into `sp + 0x2c8`.

  ## Main definitions

  * `FR`, `GInv`

  ## Main results

  * `FR.fk`, `FR.set`, `FR.vecT`, `FR.len`, `bl3_keep`, `gk_ok`
-/

import Rv64mc.Proof.Bus.BusBalT.Tr

namespace Rv64mc.Proof.Bus.BusBalT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Bus.GkrT (HKeep)
open Rv64mc.Gen.Verifier.Bus.VerifyBusBalance (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| ((repeat rw [BitVec.toNat_add, BitVec.toNat_ofNat]); omega))

variable {env : Env} {ret top : Word} {regs : Reg → Word} {m M : MachineState}

/-- **The words in `[a, b)` (as numbers) agree** between `M` and `X`. -/
def FR (a b : Nat) (M X : MachineState) : Prop :=
  ∀ x : Word, a ≤ x.toNat → x.toNat < b → X.getMem x = M.getMem x

/-- `FR` is reflexive. -/
theorem FR.refl {a b : Nat} : FR a b M M := fun _ _ _ => rfl

/-- `FR` is transitive. -/
theorem FR.trans {a b : Nat} {X Y : MachineState} (h1 : FR a b M X) (h2 : FR a b X Y) : FR a b M Y :=
  fun x ha hb => (h2 x ha hb).trans (h1 x ha hb)

/-- `FR` across a call whose `FKeep` slot lies apart from the range. -/
theorem FR.fk {a b lo hi : Nat} {X Y : MachineState} (h1 : FR a b M X) (h2 : FKeep top lo hi X Y)
    (ha : top.toNat - 1152 ≤ a) (hb : b ≤ top.toNat) (hd : b + 7 ≤ lo ∨ hi ≤ a) : FR a b M Y :=
  h1.trans fun x h3 h4 => h2 x (by omega) (by omega) (by omega)

/-- `FR` across a store outside the range. -/
theorem FR.set {a b : Nat} {X : MachineState} {c v : Word} (h1 : FR a b M X)
    (hd : c.toNat + 8 ≤ a ∨ b ≤ c.toNat) :
    FR a b M (X.setMem c v) :=
  h1.trans fun x h3 h4 => MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))

/-- **A vector whose header lies in `[a, b)` is kept** by `FR`, `NEXT` no lower. -/
theorem FR.vecT {a b : Nat} {X : MachineState} {S : Word} {s : Nat} (h : FR a b M X) (hV : VecT env M S s)
    (hn : (env.next M).toNat ≤ (env.next X).toNat) (h1 : a ≤ S.toNat) (h2 : S.toNat + 24 ≤ b) :
    VecT env X S s := Layout.FormReprT.vecT_keep hV hn fun x h3 h4 => h x (by omega) (by omega)

/-- A header's length kept by `FR`. -/
theorem FR.len {a b : Nat} {X : MachineState} {S : Word} (h : FR a b M X) (hl : S.toNat + 24 < 2 ^ 64)
    (h1 : a ≤ S.toNat) (h2 : S.toNat + 24 ≤ b) : vecLen X S = vecLen M S := by
  rw [Runtime.VecHdrT.vecLen_eq, Runtime.VecHdrT.vecLen_eq]
  exact h _ (by rw [toNat_add_ofNat (by omega)]; omega) (by rw [toNat_add_ofNat (by omega)]; omega)

/-- **`BL3` kept** by `FR` over its headers (`sp + 0x120` to `sp + 0x1c0`), `NEXT` no lower. -/
theorem bl3_keep {X : MachineState} {a : Word} (h : BL3 env top m M a)
    (hk : FR (top.toNat - 1152 + 288) (top.toNat - 1152 + 448) M X) (hn : (env.next M).toNat ≤ (env.next X).toNat)
    (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat) : BL3 env top m X a := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨blOk_keep h1 hn fun x hx1 hx2 => hk x ?_ ?_, blOk_keep h2 hn fun x hx1 hx2 => hk x ?_ ?_,
    blOk_keep h3 hn fun x hx1 hx2 => hk x ?_ ?_⟩ <;>
  · revert hx1 hx2; tn

/-- After the batched GKR (instruction 100): `AInv`'s registers but the depth, the niche `-1` in `x9`, `BaseM`,
    `BL3`, the weights at `sp + 0x1c8` a vector of sixteen `E`s, the GKR's result at `sp + 0x2c8` `GkrT.ResOk`. -/
def GInv (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word) (M : MachineState) :
    Prop :=
  R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10 ∧ R .x22 = regs .x12 ∧ R .x23 = regs .x11 ∧
    R .x19 = m.getMem (regs .x11 + 152#64) ∧ R .x18 = m.getMem (regs .x11 + 160#64) ∧
    R .x24 = m.getMem (regs .x11 + 32#64) ∧ R .x26 = m.getMem (regs .x11 + 40#64) ∧
    R .x27 = m.getMem (regs .x11 + 56#64) ∧ R .x20 = m.getMem (regs .x11 + 64#64) ∧
    R .x21 = m.getMem (regs .x11 + 80#64) ∧ R .x25 = m.getMem (regs .x11 + 88#64) ∧
    R .x9 = 18446744073709551615#64 ∧ BaseM env ret top regs m M ∧ BL3 env top m M (regs .x11) ∧
    VecT env M (top + 18446744073709550920#64) 16 ∧ vecLen M (top + 18446744073709550920#64) = 16#64 ∧
    GkrT.ResOk env M (top + 18446744073709551176#64)

set_option rv_sym.heap true in
/-- **From the depth's check to the GKR's return**: `GInv`, or `grind_check`'s error. -/
theorem gk_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needB needG needS needM needK : Nat} (hnB : 1152 + needB ≤ need)
    (hnG : 1152 + needG ≤ need) (hnS : 1152 + needS ≤ need) (hnM : 1152 + needM ≤ need)
    (hnK : 1152 + needK ≤ need)
    (hgb : BusGrindingBitsT.specT env p L.busGrindingBits.idx needB)
    (hgc : Transcript.GrindCheckT.specT env p L.grindCheck.idx needG)
    (hsa : Transcript.SamplesT.specT env p L.samples.idx needS)
    (hsm : Transcript.SampleT.specT env p L.sample.idx needM)
    (hgk : GkrT.specT env p L.verifyGkrGrandProducts.idx needK)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m)
    (hfin : ∀ R M, FInv env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 138, ret, top⟩ :: rest, R, M⟩)
    (hnext : ∀ R M, GInv env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 200, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, AInv env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 104, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨h2, h8, h22, h23, h19, h18, h24, h26, h27, h20, h21, h25, h10, hB, hL3⟩
  have hlim : env.stackLimit.toNat + 1152 ≤ top.toNat := by omega
  have hgb' := gb_sealed (ret := ret) hgb hC.tO hlim
  have hgc' := gc_sealed (ret := ret) hgc hC.tO hlim
  have hsa' := sa_sealed (ret := ret) hsa hC.tO hlim hW.top_le
  have hsm' := smp_sealed (ret := ret) hsm hC.tO hlim
  have hgk' := gk_sealed (ret := ret) hgk hC.tO hlim hW.top_le
  have hR : R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10 ∧ R .x22 = regs .x12 ∧
      R .x23 = regs .x11 := ⟨h2, h8, h22, h23⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hX := PLift.up (And.intro hB hL3)
  have hCX := PLift.up hC
  have hY := PLift.up (And.intro h19 (And.intro h18 (And.intro h24 (And.intro h26 (And.intro h27
    (And.intro h20 (And.intro h21 h25)))))))
  clear hB h2 h8 h22 h23 hC hL3 h19 h18 h24 h26 h27 h20 h21 h25
  rv_introT hR
  rv_symT hp stop [122, 200] with [hL, hlim, h10] using [hgb', hgc', hsa', hsm', hgk']
  · unfold GbPre
    simp only [updReg, Tactic.rf_get_x2, Tactic.rf_get_x10, reduceCtorEq, ite_false]
    exact ⟨trivial, h10, hX.down.1⟩
  · unfold TrPost at hret1_16
    unfold GcPre
    simp only [updReg, Tactic.rf_get_x2, Tactic.rf_get_x10, reduceCtorEq, ite_false]
    exact ⟨trivial, trivial, hret1_16.1⟩
  · unfold TrPost at hret2_16
    unfold SlPre FSlot
    simp only [updReg, Tactic.rf_get_x2, Tactic.rf_get_x10, Tactic.rf_get_x11, reduceCtorEq, ite_false]
    exact ⟨trivial, ⟨by tn, by tn, slot_al h16 (by decide)⟩, trivial, hret2_16.1⟩
  · unfold SaPost at hret3_16
    unfold GcPre
    simp only [updReg, Tactic.rf_get_x2, Tactic.rf_get_x10, reduceCtorEq, ite_false]
    exact ⟨trivial, trivial, hret3_16.1⟩
  · unfold TrPost at hret4_16
    unfold GkPre FSlot
    simp only [updReg, Tactic.rf_get_x2, Tactic.rf_get_x10, Tactic.rf_get_x12, reduceCtorEq, ite_false]
    exact ⟨trivial, ⟨by tn, by tn, slot_al h16 (by decide)⟩, trivial,
      bs_slot hCX.down.tO hlim (by decide) (by decide) (bs_slot hCX.down.tO hlim (by decide) (by decide)
        hret4_16.1)⟩
  · unfold TrPost at hret1_16 hret2_16 hret4_16
    unfold SaPost GkPost at *
    simp only [updReg, Tactic.rf_get_x10, Tactic.rf_get_x12, reduceCtorEq, ite_false] at hret3_16 hret5_16
    obtain ⟨-, hF1, -⟩ := hret1_16
    obtain ⟨-, hF2, -⟩ := hret2_16
    obtain ⟨-, hF3, -, hW3, hl3⟩ := hret3_16
    obtain ⟨-, hF4, -⟩ := hret4_16
    obtain ⟨hB5, hF5, -, hR5⟩ := hret5_16
    have n1 := hret1_14.1
    have n2 := hret2_14.1
    have n3 := hret3_14.1
    have n4 := hret4_14.1
    have n5 := hret5_14.1
    have ns : env.next ((MachineState.setMem m4 (top + 18446744073709550720#64) (r4 .x10)).setMem
        (top + 18446744073709550712#64) (r4 .x11)) = env.next m4 := by nxf
    rw [ns] at n5
    obtain ⟨y1, y2, y3, y4, y5, y6, y7, y8⟩ := hY.down
    have k3 : FR (top.toNat - 1152 + 456) (top.toNat - 1152 + 480) m3 m5 :=
      ((((FR.refl.fk hF4 (by omega) (by omega) (.inr (Nat.zero_le _))).set (by tn)).set (by tn)).fk hF5 (by omega)
        (by omega) (.inl (by tn)))
    refine hnext _ _ ⟨rfl, rfl, rfl, rfl, y1, y2, y3, y4, y5, y6, y7, y8, rfl, hB5, ?_,
      k3.vecT hW3 (by omega) (by tn) (by tn), ?_, hR5⟩
    · refine bl3_keep hX.down.2 ?_ (by omega) hlim
      exact (((((FR.refl.fk hF1 (by omega) (by omega) (.inr (Nat.zero_le _))).fk hF2 (by omega) (by omega)
        (.inr (Nat.zero_le _))).fk hF3 (by omega) (by omega) (.inl (by tn))).fk hF4 (by omega) (by omega)
        (.inr (Nat.zero_le _))).set (by tn) |>.set (by tn)).fk hF5 (by omega) (by omega) (.inl (by tn))
    · rw [k3.len (Layout.FormReprT.vecT_lt hW3) (by tn) (by tn)]; exact hl3
  · unfold TrPost at hret2_16
    exact err_ok env p i L hp hstk (by omega) hW hCX.down hfin 122 (by decide) _ _
      ⟨rfl, rfl, hret2_16.1, fun _ => rfl, fun h => absurd h (by decide), fun h => absurd h (by decide),
        fun h => absurd h (by decide)⟩

end Rv64mc.Proof.Bus.BusBalT
