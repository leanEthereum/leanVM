/-
  Rv64mcFaithful.ProofF.Field.EPow

  **`E::pow(self, exponent)` meets `EPowC`** over any program holding its template, from `clmul`'s `ClmulC` and the
  mask `0xaaaa…` in `env.data`; and at the faithful image (`total_image`).

  The exponent zero returns `ONE`. Otherwise the entry multiplies by the first bit and enters the loop, whose head
  is where the base is squared (`Inv`, `LoopInv`, as the legacy `GEN.pow`'s): the square is inlined as two spreads
  and a reduction, named by its Model value at two executor stops (`total_upd`, `EPowBlocks`); the next bit's
  product is three `clmul` calls and an inlined reduction (`eMul_eq_halves'`, `field_norm`). The loop's measure is
  the bits left of the exponent (`Total.loop`). The product's spill slot changes each iteration, so the invariant
  names the stack's words from `sp` up with that slot a parameter `w` (`keep_spill`).

  ## Main definitions

  * `Inv`, `LoopInv`

  ## Main results

  * `keep_spill`, `getMem_setMem_self`, `loop`, `total`, `total_image`
-/

import Rv64mcFaithful.ProofF.Shared.Contracts.Field
import Rv64mcFaithful.ProofF.Shared.Lemmas.Exec
import Rv64mcFaithful.ProofF.Shared.Lemmas.FieldBlocks
import Rv64mcFaithful.ProofF.Field.EPowBlocks
import Rv64mcFaithful.ProofF.Field.Clmul
import Rv64mc.GenF.Link.Verifier.Field.E
import Rv64mc.TacticH.SymTH

namespace Rv64mc.ProofF.Field.EPow

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Field Rv64mc.ProofF.Shared Rv64mc.ProofF.Field.EPowBlocks
open Rv64mc.ProofF.Shared.Contracts (ClmulC EPowC EPowPost)
open Rv64mc.GenF.Verifier.Field.E.Pow (Link tmpl)
open Model (ePowLoop eSquare eMul)

/-- The loop's head (the base squared next): the base `b` (`s4`, `s2`), the product `o` (`t1`, `s7`), the exponent
`N` (`s0`), the masks, the frame and the static data, and the words from the stack pointer up: the prologue's,
and `w` in the product's spill slot. -/
def Inv (env : EnvH) (m : MachineState) (top ret : Word) (regs : Reg → Word) (b o : Model.Limbs) (N w : Word)
    (R : Reg → Word) (M : MachineState) : Prop :=
  R .x2 = top + 0xffffffffffffff80#64 ∧ R .x20 = b.1 ∧ R .x18 = b.2 ∧ R .x6 = o.1 ∧ R .x23 = o.2 ∧
    R .x8 = N ∧ R .x21 = 0xffffffff#64 ∧ R .x7 = 0x0000ffff0000ffff#64 ∧ R .x19 = 0x00ff00ff00ff00ff#64 ∧
    R .x26 = 0x0f0f0f0f0f0f0f0f#64 ∧ R .x25 = 0x3333333333333333#64 ∧ R .x5 = 0x5555555555555555#64 ∧
    R .x17 = 0xaaaaaaaaaaaaaaaa#64 ∧
    FrameW (fun a => StackW env top (fun _ => False) a) m M ∧ env.Static M ∧ M.code = m.code ∧
    ∀ a, top + 0xffffffffffffff80#64 ≤ a → M.getMem a =
      ((((((((((((((((m.setMem (top + 0xfffffffffffffff8#64) ret).setMem (top + 0xfffffffffffffff0#64)
        (regs .x8)).setMem (top + 0xffffffffffffffe8#64) (regs .x9)).setMem (top + 0xffffffffffffffe0#64)
        (regs .x18)).setMem (top + 0xffffffffffffffd8#64) (regs .x19)).setMem (top + 0xffffffffffffffd0#64)
        (regs .x20)).setMem (top + 0xffffffffffffffc8#64) (regs .x21)).setMem (top + 0xffffffffffffffc0#64)
        (regs .x22)).setMem (top + 0xffffffffffffffb8#64) (regs .x23)).setMem (top + 0xffffffffffffffb0#64)
        (regs .x24)).setMem (top + 0xffffffffffffffa8#64) (regs .x25)).setMem (top + 0xffffffffffffffa0#64)
        (regs .x26)).setMem (top + 0xffffffffffffff98#64) (regs .x27)).setMem (top + 0xffffffffffffff88#64)
        0xaaaaaaaaaaaaaaaa#64).setMem (top + 0xffffffffffffff80#64) 0x5555555555555555#64).setMem
        (top + 0xffffffffffffff90#64) w).getMem a

/-- The loop's head with the shifted exponent below `2 ^ k`, and what is left of the power. -/
def LoopInv (env : EnvH) (m : MachineState) (top ret : Word) (regs : Reg → Word) (k : Nat) (R : Reg → Word)
    (M : MachineState) : Prop :=
  ∃ (b o : Model.Limbs) (N w : Word), (N >>> 1).toNat < 2 ^ k ∧
    Model.ePow (regs .x10, regs .x11) (regs .x12) = ePowLoop (eSquare b) o (N >>> 1) ∧
    Inv env m top ret regs b o N w R M

/-- **A spill slot rewritten over memory kept from `lo` up**: the words from `lo` up are `C`'s with `w'` at `x`. -/
theorem keep_spill {M M1 C : MachineState} {x lo w w' : Word}
    (hM : ∀ a, lo ≤ a → M.getMem a = (C.setMem x w).getMem a)
    (h1 : ∀ a, lo ≤ a → M1.getMem a = M.getMem a) :
    ∀ a, lo ≤ a → (M1.setMem x w').getMem a = (C.setMem x w').getMem a := by
  intro a ha
  by_cases hx : a = x
  · subst hx; simp
  · rw [MachineState.getMem_setMem_ne hx, MachineState.getMem_setMem_ne hx, h1 a ha, hM a ha,
      MachineState.getMem_setMem_ne hx]

/-- A word written back where it was read. -/
theorem getMem_setMem_self (M : MachineState) (x a : Word) : (M.setMem x (M.getMem x)).getMem a = M.getMem a := by
  by_cases hx : a = x
  · subst hx; simp
  · rw [MachineState.getMem_setMem_ne hx]

set_option rv_sym.heap true in
/-- **The loop**, from its head (the base squared next) with the shifted exponent below `2 ^ k`: the square inlined
(`eSquare_fst`, `eSquare_snd`), then the return where the exponent is spent, or the next bit's product
(`eMul_eq_halves'`) and the head again. -/
theorem loop {env : EnvH} {p : Lprog (Op Reg) Reg} {i need needC : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p)
    (hC : HoldsTH env p L.clmul.idx needC (fun _ _ => True)
      (fun regs m r' m' => Clmul.Post regs m r' m' ∧ ∀ a : Word, regs .x2 ≤ a → m'.getMem a = m.getMem a)
      (fun regs _ a => StackW env (regs .x2) (fun _ => False) a))
    (hn : 128 + needC ≤ need) {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState}
    (hk : ∀ r' m', HoldsTH.post env EPowPost (fun regs _ a => StackW env (regs .x2) (fun _ => False) a) ret top
      regs m r' m' → rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hpre_2 : regs .x2 = top) (hpre_3 : env.stackLimit.toNat + need ≤ top.toNat) (hpre_5 : top.toNat % 16 = 0)
    (hpre_6 : WindowsH env top m) :
    ∀ k R M, LoopInv env m top ret regs k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 94, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) (LoopInv env m top ret regs) fun k R M hI ih => ?_
  obtain ⟨b, o, N, w, hb, ht, hinv⟩ := hI
  rv_introT hinv
  rv_symTH hp stop [226]
  have eH : ((sprU (b.1 >>> 32 &&& 0xffffffff#64) ^^^ sprU (b.2 >>> 32 &&& 0xffffffff#64)) &&&
      0x5555555555555555#64) = ((sprU (b.2 >>> 32 &&& 0xffffffff#64) ^^^ sprU (b.1 >>> 32 &&& 0xffffffff#64)) &&&
      0x5555555555555555#64) := by ac_rfl
  refine total_upd .x10 (v := (sprU (b.1 >>> 32 &&& 0xffffffff#64) ^^^ sprU (b.2 >>> 32 &&& 0xffffffff#64)) &&&
    0x5555555555555555#64) (by rv_mem; rw [eH]; rfl) ?_
  refine total_upd .x15 (v := ((sprU (b.1 >>> 32 &&& 0xffffffff#64) ^^^ sprU (b.2 >>> 32 &&& 0xffffffff#64)) &&&
    0x5555555555555555#64) >>> 61) (by rv_mem; rw [eH]; rfl) ?_
  refine total_upd .x16 (v := ((sprU (b.1 >>> 32 &&& 0xffffffff#64) ^^^ sprU (b.2 >>> 32 &&& 0xffffffff#64)) &&&
    0x5555555555555555#64) >>> 60) (by rv_mem; rw [eH]; rfl) ?_
  refine total_upd .x11 (v := sprU (b.1 &&& 0xffffffff#64)) (by rv_mem; rfl) ?_
  refine total_upd .x12 (v := sprU (b.2 >>> 32 &&& 0xffffffff#64)) (by rv_mem; rfl) ?_
  refine total_upd .x13 (v := sprU (b.2 &&& 0xffffffff#64)) (by rv_mem; rfl) ?_
  rv_symTH hp stop [284]
  refine total_upd .x20 (v := (eSquare b).1) ?_ ?_
  · rv_mem
    rw [eSquare_fst]
    simp only [BitVec.shiftLeft_xor_distrib, BitVec.shiftLeft_or_distrib]
    ac_rfl
  refine total_upd .x18 (v := (eSquare b).2) ?_ ?_
  · rv_mem
    rw [eSquare_snd]
    simp only [BitVec.shiftLeft_xor_distrib, BitVec.shiftLeft_or_distrib]
    ac_rfl
  rv_symTH hp with [hL] using [hC]
  -- the return, the exponent spent
  · exact fun a ha => hinv_14 a (hpre_2 ▸ ha)
  · rw [ht, hc, ePowLoop_zero]
  · rw [ht, hc, ePowLoop_zero]
  all_goals rcases k with _ | k
  all_goals try exact absurd (half_zero hb) hc_1
  -- the next bit clear: the base squared
  · refine ih k _ _ (by omega) ⟨eSquare b, o, N >>> 1, w, half_lt hb, ?_, ?_⟩
    · rw [ht, ePowLoop_step _ _ hc_1, ite_eq_right (bit_eq hc)]
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hinv_14, hinv_15, hinv_16, hinv_17⟩
      all_goals (rv_mem; rfl)
  -- the next bit set: the product multiplied, the base squared
  · refine ih k _ _ (by omega) ⟨eSquare b, eMul o (eSquare b), N >>> 1,
      lo128 (Model.clmul o.1 (eSquare b).1), half_lt hb, ?_, ?_⟩
    · rw [ht, ePowLoop_step _ _ hc_1, ite_eq_left (bit_ne hc)]
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hret3_15, ?_, ?_⟩
      any_goals (rv_mem; try rfl)
      · rw [eMul_eq_halves']
        field_norm
        ac_rfl
      · rw [eMul_eq_halves']
        field_norm
        ac_rfl
      · have f0 : FrameW _ _ _ := hinv_14
        have f1 : FrameW _ _ _ := hret1_14
        have f2 : FrameW _ _ _ := hret2_14
        have f3 : FrameW _ _ _ := hret3_14
        rv_frameTH
        · exact fun _ h => h
        all_goals exact stackW_sub 128 rfl (by omega)
      · rv_closeTH
      · intro a ha
        rw [hret3_18 a ha, hret2_18 a ha]
        exact keep_spill hinv_17 hret1_18 a ha

set_option rv_sym.heap true in
set_option maxHeartbeats 600000 in
-- one executor run from the entry to both loop entries, three calls, and the invariant shown twice
/-- **`E::pow` meets `EPowC`**, with its 128 bytes of frame above `clmul`'s need, from the mask `0xaaaa…` in
`env.data`. -/
theorem total {env : EnvH} {p : Lprog (Op Reg) Reg} {i need needC : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) (hC : ClmulC env p L.clmul.idx needC)
    (hd : (L.d_c8_6893a08c.addr, 0xaaaaaaaaaaaaaaaa#64) ∈ env.data) (hn : 128 + needC ≤ need) :
    EPowC env p i need := by
  rw [← hL.d_c8_6893a08c] at hd
  have hC' := keepAbove hC
  rv_autoTH hp stop [76] with [hL] using [hC']
  -- the exponent zero: `ONE`
  · show FrameW _ _ _
    rv_frameTH
  · rw [hc, Model.ePow, ePowLoop_zero]; rfl
  · rw [hc, Model.ePow, ePowLoop_zero]; rfl
  · exact (hpre_6.data_ok _ hd).1
  · exact (hpre_6.data_ok _ hd).2
  refine total_upd .x17 (v := 0xaaaaaaaaaaaaaaaa#64) ?_ ?_
  · rv_mem
    rw [getMem_data hd]
    rv_staticTH
  rv_symTH hp with [hL] using [hC']
  -- the first bit clear
  · refine loop hp hL hC' hn hk hpre_2 hpre_3 hpre_5 hpre_6 64 _ _
      ⟨(regs .x10, regs .x11), Model.eOne, regs .x12, _, BitVec.isLt _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
        ?_, ?_, ?_, ?_, ?_, ?_, fun a _ => (getMem_setMem_self _ _ a).symm⟩
    · rw [Model.ePow, ePowLoop_step _ _ hc_1, ite_eq_right (bit_eq hc)]
    any_goals (rv_mem; try rfl)
    · show FrameW _ _ _
      rv_frameTH
    · rv_staticTH
  -- the first bit set: `ONE * self`
  · refine loop hp hL hC' hn hk hpre_2 hpre_3 hpre_5 hpre_6 64 _ _
      ⟨(regs .x10, regs .x11), eMul Model.eOne (regs .x10, regs .x11), regs .x12, _, BitVec.isLt _, ?_, ?_, ?_,
        ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun a ha => by
          rw [hret3_18 a ha, hret2_18 a ha]
          exact keep_spill (fun a _ => (getMem_setMem_self _ _ a).symm) hret1_18 a ha⟩
    · rw [Model.ePow, ePowLoop_step _ _ hc_1, ite_eq_left (bit_ne hc)]
    any_goals (rv_mem; try rfl)
    · rw [eMul_eq_halves']
      simp only [Model.eOne]
      field_norm
      ac_rfl
    · rw [eMul_eq_halves']
      simp only [Model.eOne]
      field_norm
      ac_rfl
    · have f1 : FrameW _ _ _ := hret1_14
      have f2 : FrameW _ _ _ := hret2_14
      have f3 : FrameW _ _ _ := hret3_14
      show FrameW _ _ _
      rv_frameTH
      all_goals exact stackW_sub 128 rfl (by omega)
    · exact hret3_15
    · rv_closeTH

open MachineChecked.RiscV.Lift in
/-- **`E::pow` of the faithful image meets `EPowC`**, for every `need` at least its own (`GenF.Needs`' 288), given
`clmul`'s class mask and `pow`'s mask `0xaaaa…` in `env.data`. -/
theorem total_image (env : EnvH) (hd : (0xa0000348#64, 0x8888888888888888#64) ∈ env.data)
    (hd' : (0xa00003e0#64, 0xaaaaaaaaaaaaaaaa#64) ∈ env.data) {need : Nat} (hn : 288 ≤ need) :
    EPowC env (liftProg GenF.fns) GenF.Idx.Verifier.Field.E.Pow need :=
  total GenF.Verifier.Field.E.Pow.tmpl_eq GenF.Verifier.Field.E.Pow.wf (Clmul.total_image env hd le_rfl) hd' hn

end Rv64mc.ProofF.Field.EPow

/-- info: 'Rv64mc.ProofF.Field.EPow.total_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Field.EPow.total_image

/-- info: 'Rv64mc.ProofF.Field.EPow.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Field.EPow.total
