/-
  Rv64mcFaithful.ProofF.Keccak.Open.PErr

  **`keccak::open`'s `Err` exit** (labels 1851 to 1864, then the epilogue): `sumcheck`'s error written to the result
  slot, the equalities freed (inlined `__rust_dealloc`: `deallocate` and `used -=`), the return.

  `ErrGoal` as frozen is not provable: `ErrAt` keeps `sumcheck`'s `none` but not its `¬ sumcheckFail` (which
  `SumcheckC`'s `none` post gives), and `OpenPost`'s `none` branch asks `¬ openFail`. `err_of` proves `ErrGoal` from
  that missing conjunct, stated as a hypothesis on `ErrAt`; with `ErrAt` corrected it is the goal.

  ## Main results

  * `err_of`
-/

import Rv64mcFaithful.ProofF.Keccak.Open.Keep
import Rv64mcFaithful.ProofF.Keccak.Open.ModelA
import Rv64mcFaithful.ProofF.Keccak.Open.PRet
import Rv64mcFaithful.ProofF.Auto.Site

namespace Rv64mc.ProofF.Keccak.Open

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Keccak.Pending Rv64mc.ProofF.Heap
open Rv64mc.GenF.Verifier.Keccak.Open (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {nS nE nC need : Nat}

set_option rv_sym.heap true in
/-- **`ErrGoal`, from `¬ openFail` at `ErrAt`** (the conjunct `ErrAt` lacks). -/
theorem err_of (hnf : ∀ (X : Ctx) r M, ErrAt X r M → ¬ openFail X.t X.v X.regs) :
    ErrGoal env p i L nS nE nC need := by
  intro X Q ret rest r M he F hE hk hErr
  have hnf' := hnf X r M hErr
  have G := Geo.of he F hE
  have hae : X.env.alloc = AllocEnv.image := he ▸ F.hae
  obtain ⟨hFr, hAl, ⟨eqb, hEq⟩, hnone, -, h10⟩ := hErr
  obtain ⟨ha, hs, hnl, ⟨g, hat, hhi⟩, -, -, h26, h25, hb1, hb2⟩ := hEq
  subst he
  have hp := F.hp
  have hL := F.hL
  have hFree := Drop.VecVecForm.free_contract hae F.hD g (eqb :: X.live) eqb
  have hwin : WindowsH X.env X.top X.m := F.win
  have hcode : M.code = X.m.code := hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hwf := hwin.winFacts
  unfold WinFacts at hwf
  have hroom := F.roomD
  have hal16 : X.top.toNat % 16 = 0 := F.al
  have htop : 0x770 ≤ X.top.toNat := by omega
  have hres : M.getMem (X.sp + 48#64) = X.regs .x10 := hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h40 : M.getMem (X.sp + 64#64) = 0xa0002010#64 := hAl.2
  have h38 : M.getMem (X.sp + 56#64) = 0xa0002008#64 := hAl.1
  obtain ⟨-, ⟨-, -, -, -, -, hx10a, -⟩, hx10, hx10', -⟩ := G.pre
  rw [G.x2] at hx10
  simp only [GenF.Layouts.ResultLayerOut.byteSize] at hx10'
  have hsp := G.sp
  have e8 : (X.regs .x10 + 8#64).toNat = (X.regs .x10).toNat + 8 := Rv64mc.toNat_add_ofNat (by omega)
  have e16 : (X.regs .x10 + 16#64).toNat = (X.regs .x10).toNat + 16 := Rv64mc.toNat_add_ofNat (by omega)
  -- the slot's three stores
  have hM1k : ∀ (a v0 v1 v2 : Word), a.toNat < X.top.toNat →
      (((M.setMem (X.regs .x10) v0).setMem (X.regs .x10 + 8#64) v1).setMem (X.regs .x10 + 16#64) v2).getMem a =
        M.getMem a := fun a v0 v1 v2 ha => by
    rw [MachineState.getMem_setMem_ne (ne_toNat (by rw [e16]; omega)),
      MachineState.getMem_setMem_ne (ne_toNat (by rw [e8]; omega)),
      MachineState.getMem_setMem_ne (ne_toNat (by omega))]
  have hM1r : ∀ (v0 v1 v2 : Word),
      (((M.setMem (X.regs .x10) v0).setMem (X.regs .x10 + 8#64) v1).setMem (X.regs .x10 + 16#64) v2).getMem
        (X.regs .x10) = v0 := fun v0 v1 v2 => by
    rw [MachineState.getMem_setMem_ne (ne_toNat (by rw [e16]; omega)),
      MachineState.getMem_setMem_ne (ne_toNat (by rw [e8]; omega)), MachineState.getMem_setMem_eq]
  have hM1w : ∀ (v0 v1 v2 : Word), FrameW (fun a => (X.regs .x10).toNat ≤ a.toNat ∧ a.toNat < (X.regs .x10).toNat + 24)
      M (((M.setMem (X.regs .x10) v0).setMem (X.regs .x10 + 8#64) v1).setMem (X.regs .x10 + 16#64) v2) :=
    fun v0 v1 v2 => (((FrameW.refl _ M).setMem ⟨le_refl _, by omega⟩).setMem ⟨by rw [e8]; omega,
        by rw [e8]; omega⟩).setMem
      ⟨by rw [e16]; omega, by rw [e16]; omega⟩
  have hWo : ∀ a : Word, (X.regs .x10).toNat ≤ a.toNat ∧ a.toNat < (X.regs .x10).toNat + 24 →
      X.Wr a ∧ (a.toNat < X.sp.toNat ∨ X.top.toNat ≤ a.toNat) ∧
        (a.toNat < X.env.staticLo.toNat ∨ X.env.staticHi.toNat ≤ a.toNat) := fun a ha => by
    have := X.env.layout
    refine ⟨.inr (.inl (.inl ⟨ha.1, by simp only [GenF.Layouts.ResultLayerOut.byteSize]; omega⟩)), .inr (by omega),
      .inr (by omega)⟩
  have hsb0 := slotBits_le (shapeOf X.regs)
  have h13x : alignSize (r .x25).toNat = eqb.size := by
    rw [h25, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Ctx.sb; omega), hs]; rfl
  have hnd : ∀ (regs : Reg → Word) (mm : MachineState) (y : Word), (regs .x11).toNat = eqb.addr →
      alignSize (regs .x13).toNat = eqb.size → regs .x2 = X.sp → regs .x10 = 0xa0002010#64 →
      X.sp.toNat ≤ y.toNat → ¬ Alloc.Hyps.DeallocW X.env g.list regs mm y := by
    intro regs mm y h11 h13 h2 h10 hy hw
    obtain ⟨i1, -⟩ := imgFacts hae
    have hsl := X.env.stat_le_stack
    rcases deallocW_out hat.1 (List.mem_cons_self ..) h11 h13 hw with ⟨-, h2'⟩ | h | ⟨-, h2'⟩
    · rw [h2] at h2'; omega
    · rw [h10] at h; subst h
      rw [show (0xa0002010#64 + 8 : Word).toNat = 0xa0002018 from rfl] at hy
      rw [i1] at hsl; omega
    · have := X.env.layout; omega
  have hR := And.intro hFr.1 h10
  replace G : True → Geo X := fun _ => G
  replace hFr : True → Fr X r M := fun _ => hFr
  have hE' : True → Entry X need ret := fun _ => hE
  clear hE
  unfold AtO
  rv_introT hR
  rv_symTH hp stop [3730] with [hL] using [hFree]
  · rw [hres]
    exact X.env.static_frame _ _ (fun a h1 h2 => hM1k a _ _ _ (by have := X.env.layout; omega))
      (hFr trivial).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · rw [hres]
    have hsb := slotBits_le (shapeOf X.regs)
    refine Drop.VecVecForm.freePre_intro (Drop.VecVecForm.allocAt_above hat fun a ha =>
      hM1k a _ _ _ (by omega)) (List.mem_cons_self ..) ?_ ?_ ?_ ?_
    · rv_mem; exact h40
    · rv_mem; exact ha.symm
    · rv_mem; rfl
    · rv_mem
      rw [h25, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Ctx.sb; omega), hs]; rfl
  all_goals
    have hsb := slotBits_le (shapeOf X.regs)
    obtain ⟨i1, -, -, -, -, -, -, -, -, -, i11, i12⟩ := imgFacts hae
    have hsl := X.env.stat_le_stack
    have hm56 : MachineState.getMem m1 (X.sp + 56#64) = 0xa0002008#64 := by
      rw [hret1_14 _ (hnd _ _ _ (by rv_mem; exact ha.symm) (by rv_mem; exact h13x)
        (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]) (by rv_mem; exact h40)
        (by rw [fr_toNat htop (by norm_num), sp_toNat htop]; omega)), hres,
        hM1k _ _ _ _ (by rw [fr_toNat htop (by norm_num)]; omega)]
      exact h38
  · rw [hm56]; decide
  · rw [hm56]; decide
  · rw [hm56]; decide
  · rw [hm56]; decide
  · rw [hm56]
    exact (hwin.after (hret1_17.trans (by simp only [MachineState.code_setMem]; exact hcode))).noCodeAt
      (by decide) (by decide)
  · rw [hm56]
    have hat1 := Drop.VecVecForm.allocAt_above (m := M) (M := ((M.setMem (M.getMem (X.sp + 48#64))
      (BitVec.ofNat 64 GenF.Layouts.ResultLayerOut.Err.tag)).setMem (M.getMem (X.sp + 48#64) + 8#64) (r .x9)).setMem
      (M.getMem (X.sp + 48#64) + 16#64) (r .x8)) hat fun a ha => by rw [hres]; exact hM1k a _ _ _ (by omega)
    obtain ⟨l', hd, -, -, hA4, hF4⟩ := dealloc_site (offs_of_image hae) hat1 (b := eqb) (List.mem_cons_self ..)
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [h40, i1]; rfl)
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; exact ha.symm)
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; exact h13x)
      hret1_14 hret1_16 (a := 0xa0002008#64) (by rw [i1]; rfl) rfl
    simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf, List.erase_cons_head] at hA4 hF4
    simp only [hres] at hA4 hF4 hret1_14 hret1_17 ⊢
    refine ret_of rfl F (hE' trivial) hk (Fr.keep_gen (G trivial) (Fr.keep_gen (G trivial) (r' := fun _ => X.sp)
      (hFr trivial) (hM1w _ _ _) hWo (by simp only [MachineState.code_setMem]) rfl) hF4
      (fun a h => stepW_fr (G trivial) h) (by rw [MachineState.code_setMem, hret1_17]) (by simp only [Tactic.rf]))
      ⟨_, X.live, hA4, ⟨fun b hb _ => hb, fun b hb hbl => absurd hb hbl⟩,
      ?_⟩
    unfold OpenPost
    rw [openRust_none hnone]
    refine ⟨?_, List.Perm.refl _, hnf'⟩
    rw [MachineState.getMem_setMem_ne (ne_toNat (by
      rw [show (0xa0002008#64 : Word).toNat = 0xa0002008 from rfl]; rw [i1] at hsl; omega))]
    rw [hret1_14 _ (hnd _ _ _ (by rv_mem; exact ha.symm) (by rv_mem; exact h13x)
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]) (by rv_mem; exact h40)
      (by rw [sp_toNat htop]; omega)), hM1r]

/-- **`ErrGoal`**: `ErrAt` carries `¬ openFail` (`SumcheckC`'s `none` post). -/
theorem err_proof : ErrGoal env p i L nS nE nC need := err_of fun _ _ _ h => h.2.2.2.2.1

end Rv64mc.ProofF.Keccak.Open

/-- info: 'Rv64mc.ProofF.Keccak.Open.err_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Keccak.Open.err_of

/-- info: 'Rv64mc.ProofF.Keccak.Open.err_proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Keccak.Open.err_proof
