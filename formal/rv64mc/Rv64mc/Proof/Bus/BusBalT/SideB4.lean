/-
  Rv64mc.Proof.Bus.BusBalT.SideB4

  The block loop's `constant` call (template labels 692 to 701): `T2[j]`'s two words, the owner's `Form`s'
  pointer saved at `sp + 0x100`, `constant(sp + 0x3d0, beta)` (`ConstantAlT`: a `FormT` at `sp + 0x3d0` by
  `TermAlT.formT_of`, its heap at or above `NEXT` at the call by `foot_of_formIn`). From here to the call at label
  740 the memory is `CnMem`: `XMem` bounded by `Nc`, `NEXT` at the `constant` call, so that `add_scaled` into the
  constant form keeps it, the constant form a `FormT` with its heap at or above `Nc`, the owner's facts stated
  through its entry word.

  ## Main definitions

  * `CC`, `OWm`, `FFm`, `CnMem`, `BEInv`

  ## Main results

  * `ow_m`, `cmem_const`, `b1_3a`
-/

import Rv64mc.Proof.Bus.BusBalT.SideB3

namespace Rv64mc.Proof.Bus.BusBalT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Layout.FormReprT (FormT FormsT)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Gen.Verifier.Bus.VerifyBusBalance (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| ((repeat rw [BitVec.toNat_add, BitVec.toNat_ofNat]); omega))

set_option hygiene false in
/-- Reads at `top + c` through stores at `top + d` (`d ≠ c` by `decide`), the address kept as written. -/
local macro "rds" : tactic => `(tactic|
  simp (disch := decide) only [MachineState.getMem_setMem_eq, Transcript.getMem_setMem_off])

/-- The constant form's header in the frame (`sp + 0x3d0`). -/
abbrev CC (top : Word) : Word := top + 18446744073709551440#64

/-- Block `j`'s owner, by its entry word. -/
abbrev OWm (top : Word) (k : Nat) (M1 : MachineState) (j : Nat) (m : MachineState) : Word :=
  m.getMem (BB top k M1 j + 40#64)

/-- The owner's `Vec<Form>` header, by the owner's entry word. -/
abbrev FFm (top : Word) (k : Nat) (M1 : MachineState) (j : Nat) (m : MachineState) : Word :=
  vecPtr M1 (FH top) + BitVec.ofNat 64 (24 * (OWm top k M1 j m).toNat)

/-- **Block `j`'s memory from its `constant` call to label 740**: `XMem` bounded by `Nc` (`NEXT` at the call, at
    or above `NEXT` at the entry), the frame words, the constant form at `sp + 0x3d0` a `FormT` with its heap at or
    above `Nc`, the owner below the forms' count, `k` below its `Vec<Form>`'s length, its pointer at `sp + 0x100`. -/
def CnMem (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (k : Nat) (M1 : MachineState)
    (t1 t2 t3 cnt : Word) (j Nc : Nat) (M : MachineState) : Prop :=
  XMem env ret top regs m k M1 t1 t2 t3 Nc M ∧ SlT top k M1 M t1 t2 ∧ SlL top k M1 M cnt ∧ j < cnt.toNat ∧
    cnt.toNat ≤ (M1.getMem (BLA top k + 40#64)).toNat ∧ cnt.toNat ≤ (RW top k 32 M1).toNat ∧
    (env.next m).toNat ≤ Nc ∧ Nc ≤ (env.next M).toNat ∧ FormT env M (CC top) ∧
    (∀ b, FormFoot M (CC top) b → Nc ≤ b.toNat) ∧
    (OWm top k M1 j m).toNat < (vecLen M1 (FH top)).toNat ∧ k < (M.getMem (FFm top k M1 j m + 16#64)).toNat ∧
    M.getMem (top + 18446744073709550720#64) = M.getMem (FFm top k M1 j m + 8#64)

/-- At label 701, after `constant`: the stack pointer, the result `x8`, `k` in `x9` and `x23`, `j` in `x24`, block
    `j`'s address in `x20`; `CnMem`. -/
def BEInv (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (k : Nat) (M1 : MachineState)
    (t1 t2 t3 cnt : Word) (j : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10 ∧ R .x23 = BitVec.ofNat 64 k ∧ k < 3 ∧
    R .x24 = BitVec.ofNat 64 j ∧ R .x9 = BitVec.ofNat 64 k ∧ R .x20 = BB top k M1 j ∧
    ∃ Nc, CnMem env ret top regs m k M1 t1 t2 t3 cnt j Nc M

variable {env : Env} {ret top : Word} {regs : Reg → Word} {m : MachineState}

/-- **The owner read in `M` is its entry word**: the block lies below `NEXT` at the entry. -/
theorem ow_m {k j : Nat} {M1 M : MachineState} {t1 t2 t3 cnt : Word} (hC : Ctx env top regs m)
    (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat) (hk : k < 3)
    (h : BMem env ret top regs m k M1 t1 t2 t3 cnt j M) : OW top k M1 j M = OWm top k M1 j m := by
  obtain ⟨b1, b2, -, -, -⟩ := blk_at hC hk h
  exact base_m hC hlim h.1.1 (by simp only [BB]; rw [toNat_add_ofNat (by omega)]; omega)

/-- **`CnMem` after `constant`**, from `BDInv`'s memory, the store at `sp + 0x100` and `constant`'s post. -/
theorem cmem_const {out' : Word → Prop} {k j : Nat} {M1 M X : MachineState} {t1 t2 t3 cnt : Word}
    {f : LeanVM.Protocol.Verifier.Form} (hC : Ctx env top regs m) (hW : Windows env top m)
    (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hk3 : k < 3)
    (hM : BMem env ret top regs m k M1 t1 t2 t3 cnt j M) (hN : NLo env top m M)
    (ho : (OW top k M1 j M).toNat < (vecLen M1 (FH top)).toNat)
    (hkl : k < (M.getMem (FF top k M1 j M + 16#64)).toNat)
    (hf : env.Frame (top + 18446744073709550464#64) out'
      (M.setMem (top + 18446744073709550720#64) (M.getMem (FF top k M1 j M + 8#64))) X)
    (hc : X.code = (M.setMem (top + 18446744073709550720#64) (M.getMem (FF top k M1 j M + 8#64))).code)
    (hs : env.Static X)
    (hout : ∀ a, out' a → InRange (CC top) 24 a)
    (hk : ∀ a : Word, top + 18446744073709550464#64 ≤ a → ¬ out' a →
      X.getMem a = (M.setMem (top + 18446744073709550720#64) (M.getMem (FF top k M1 j M + 8#64))).getMem a)
    (hF : Spec.Layout.FormIn (env.next M) (env.next X) X (CC top) f) (hal : Layout.TermAlT.FormAl X (CC top)) :
    CnMem env ret top regs m k M1 t1 t2 t3 cnt j (env.next M).toNat X := by
  have hlay := env.layout
  have htop := hW.top_le
  obtain ⟨eF, f1, f2, f3⟩ := ff_at hW hlim hM hN ho
  have eo := ow_m hC hlim hk3 hM
  have hn0 := hM.1.1.1.1.1
  have hnM := hM.1.1.1.1.2.1
  have hf1 := hf.1
  have hsN := next_slot (X := M) (v := M.getMem (FF top k M1 j M + 8#64)) hlim (c := 18446744073709550720#64)
    (by decide)
  rw [hsN] at hf1
  have hX0 := xmem_slot (v := M.getMem (FF top k M1 j M + 8#64)) (c := 18446744073709550720#64) hC.tO hlim
    (by decide) (by decide) (by decide) (xmem_of hM.1 hN)
  have rS0 : (M.setMem (top + 18446744073709550720#64) (M.getMem (FF top k M1 j M + 8#64))).getMem
      (top + 18446744073709550720#64) = M.getMem (FF top k M1 j M + 8#64) := MachineState.getMem_setMem_eq
  have rS : ∀ a : Word, a ≠ top + 18446744073709550720#64 →
      (M.setMem (top + 18446744073709550720#64) (M.getMem (FF top k M1 j M + 8#64))).getMem a = M.getMem a :=
    fun a ha => MachineState.getMem_setMem_ne ha
  have fs : FRD top M (M.setMem (top + 18446744073709550720#64) (M.getMem (FF top k M1 j M + 8#64))) :=
    FRD.refl.slot (by omega) (by decide) (by decide)
  generalize (M.setMem (top + 18446744073709550720#64) (M.getMem (FF top k M1 j M + 8#64))) = Ms
    at hf hc hk hsN hX0 rS0 rS fs
  have eC : (CC top).toNat = top.toNat - 176 := by tn
  have hout' : ∀ a, out' a → (top.toNat - 176 ≤ a.toNat ∧ a.toNat < top.toNat - 152) ∨
      ((env.next M).toNat ≤ a.toNat ∧ a.toNat < (env.next X).toNat) := fun a h => by
    have := hout a h; unfold InRange at this; exact .inl ⟨by omega, by omega⟩
  obtain ⟨hX, kk⟩ := xmem_out hC hlim hX0 hn0 hf hc hs hout' hk
  rw [hsN] at kk
  have no : ∀ a : Word, (a.toNat < top.toNat - 176 ∨ top.toNat - 152 ≤ a.toNat) → ¬ out' a := fun a ha h => by
    have := hout a h; unfold InRange at this; omega
  have kx : ∀ x : Word, top.toNat - 1152 ≤ x.toNat → x.toNat < top.toNat - 176 → X.getMem x = Ms.getMem x :=
    fun x h1 h2 => kk x (.inr h1) (no x (.inl h2))
  have fx : FRD top Ms X := by
    constructor
    · intro x h1 h2
      exact kx x (Nat.le_trans (Nat.sub_le_sub_left (by norm_num) _) h1)
        (Nat.lt_of_lt_of_le h2 (Nat.sub_le_sub_left (by norm_num) _))
    · intro x h1 h2
      exact kx x (Nat.le_trans (Nat.sub_le_sub_left (by norm_num) _) h1)
        (Nat.lt_of_lt_of_le h2 (Nat.sub_le_sub_left (by norm_num) _))
  have frd : FRD top M X := fs.trans fx
  have rF : ∀ d : Nat, d < 24 → X.getMem (FF top k M1 j M + BitVec.ofNat 64 d) =
      M.getMem (FF top k M1 j M + BitVec.ofNat 64 d) := fun d hd => by
    have e : (FF top k M1 j M + BitVec.ofNat 64 d).toNat = (FF top k M1 j M).toNat + d :=
      toNat_add_ofNat (by omega)
    have hFt : (FF top k M1 j M).toNat + 24 ≤ (env.next M).toNat := f2
    have hFh : (env.next M).toNat + 1152 ≤ top.toNat := by omega
    rw [kk _ (.inl (by rw [e]; omega)) (no _ (.inl (by rw [e]; omega)))]
    have e9 : (top + 18446744073709550720#64).toNat = top.toNat - 896 := by tn
    exact rS _ (Tactic.ne_of_toNat (by rw [e, e9]; omega))
  have r8 := rF 8 (by omega)
  have r16 := rF 16 (by omega)
  have eF' : FF top k M1 j M = FFm top k M1 j m := by
    show vecPtr M1 (FH top) + BitVec.ofNat 64 (24 * (OW top k M1 j M).toNat) =
      vecPtr M1 (FH top) + BitVec.ofNat 64 (24 * (OWm top k M1 j m).toNat)
    rw [eo]
  rw [eo] at ho
  rw [eF'] at r8 r16 hkl
  obtain ⟨-, hS, hL, hj, hc1, hc2⟩ := hM
  refine ⟨hX, slT_keep (by omega) frd hS, slL_keep (by omega) frd hL, hj, hc1, hc2, hn0, hf1, ?_, ?_, ho,
    by rw [r16]; exact hkl, ?_⟩
  · exact Layout.TermAlT.formT_of hF hal (by have := hW.next_ge; omega) (Nat.le_refl _) hf.2.1
      hW.heapEnd_le (.inr ⟨by omega, by omega⟩) (by omega)
  · exact fun b hb => (foot_of_formIn hF b hb).1
  · rw [r8, kk _ (.inr (by tn)) (no _ (.inl (by tn))), rS0, eF']

set_option rv_sym.heap true in
/-- **`T2[j]` and `constant`** (labels 692 to 701). -/
theorem b1_3a (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need : Nat} (hnC : 1152 + Spec.Layout.Constant.need ≤ need)
    (hcon : Layout.ConstantAlT.specT env p L.constant.idx)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (k : Nat) (M1 : MachineState) (t1 t2 t3 cnt : Word) (j : Nat)
    (hnext : ∀ R M, BEInv env ret top regs m k M1 t1 t2 t3 cnt j R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1402, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, BDInv env ret top regs m k M1 t1 t2 t3 cnt j R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1384, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨h2, h8, h23, hk3, h24, h13, h9, h12, h20, ho, h10, hkl, hM, hN⟩
  have hlim : env.stackLimit.toNat + 1152 ≤ top.toNat := by omega
  have hhe := hW.heapEnd_le
  obtain ⟨-, f1, f2, f3⟩ := ff_at hW hlim hM hN ho
  have hT2 := hM.1.2.2.2.2.2.1
  have hcj := hM.2.2.2.1
  have hcn := hM.2.2.2.2.1
  have hge1 : 268435456 ≤ (env.next M1).toNat := by
    obtain ⟨R1, hI⟩ := hM.1.2.1; have := hW.next_ge; have := hI.2.2.2.2.2.2.1.1.1.1; omega
  have hB := hM.1.1
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have sC : M.getMem (top + 18446744073709550640#64) = RW top k 72 M1 := hM.2.2.1.2.2.1
  have hR : R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10 ∧ R .x23 = BitVec.ofNat 64 k ∧
      R .x24 = BitVec.ofNat 64 j ∧ R .x13 = RW top k 64 M1 ∧ R .x9 = BitVec.ofNat 64 k ∧
      R .x12 = t2 + BitVec.ofNat 64 (16 * j) ∧ R .x20 = BB top k M1 j ∧ R .x10 = FF top k M1 j M :=
    ⟨h2, h8, h23, h24, h13, h9, h12, h20, h10⟩
  have tw : 0x10000000 ≤ (t2 + BitVec.ofNat 64 (16 * j)).toNat ∧
      (t2 + BitVec.ofNat 64 (16 * j)).toNat + 16 ≤ 0x78000000 ∧ (t2 + BitVec.ofNat 64 (16 * j)).toNat % 8 = 0 := by
    rcases hT2 with h0 | ⟨a1, a2, a3⟩
    · omega
    · have := Nat.mul_le_mul_left 16 (show j + 1 ≤ (M1.getMem (BLA top k + 40#64)).toNat by omega)
      rw [toNat_add_ofNat (by omega)]; omega
  have hX := PLift.up (And.intro hM (And.intro hN (And.intro ho hkl)))
  clear hB h2 h8 h23 h24 h13 h9 h12 h20 h10 hM hN ho hkl hT2 hcj hcn hge1
  generalize hFd : FF top k M1 j M = F at hR f1 f2 f3
  have hfw : 0x10000000 ≤ F.toNat ∧ F.toNat + 24 ≤ 0x78000000 := ⟨f1, by omega⟩
  clear f1 f2
  generalize hTd : t2 + BitVec.ofNat 64 (16 * j) = T at hR tw
  generalize hBd : BB top k M1 j = B at hR
  rv_introT hR
  rv_symT hp stop [1402] with [hL, hlim, hnC]
    using [hcon (Model.ofLimbsW (RW top k 64 M1, RW top k 72 M1))]
  · rw [Rv64mc.Model.limbs_ofLimbsW]
  subst hFd hTd hBd
  refine hnext _ _ ?_
  refine ⟨rfl, rfl, rfl, hk3, rfl, rfl, rfl, (env.next M).toNat, cmem_const hC hW hlim h16 hk3
    hX.down.1 hX.down.2.1 hX.down.2.2.1 hX.down.2.2.2 hret1_14 hret1_19 hret1_15 (fun a h => ?_) keep1_1 hret1_16
    ⟨hret1_17, hret1_18⟩⟩
  exact h

end Rv64mc.Proof.Bus.BusBalT
