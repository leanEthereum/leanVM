/-
  Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.BsPartG

  **Part B26 of `verify_bus_balance`, `bytecode_value`'s `Err`** (wave B2), labels 2351 to 2354 and 3523 to 3537:
  from `Bn`, the `Err` written into the slot (`Bf` at 3523), then the bytecode sumcheck's point freed (its capacity
  four, so 3527 is not taken): to `E62` at 2362.

  ## Main definitions

  * `Bf`: the state at label 3523

  ## Main results

  * `s2c0`: labels 2351 to 2354
  * `s2c1`: labels 3523 to 3537
-/

import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.BsPartF

namespace Rv64mc.ProofF.Bus.VerifyBusBalance

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.GenF.Verifier.Bus.VerifyBusBalance (Link tmpl)
open Rv64mc.ProofF.Auto (AllocAtS free_hi)

variable {env : EnvH} {l : Model.LayoutRust} {bc : Model.BytecodeRust} {t : Model.TState} {bs live0 : List Hole}
  {τ0 : Nat} {R0 : Reg → Word} {m0 : MachineState} {live : List Hole} {regs : Reg → Word} {m : MachineState}
  {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {need : Nat} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame} {bl bbs : List Hole}

/-- **`Bf`, label 3523**: the `Err` in the slot, the bytecode sumcheck's point at `sp + 0xb0` to free. -/
structure Bf (env : EnvH) (l : Model.LayoutRust) (t : Model.TState) (live0 : List Hole) (R0 : Reg → Word)
    (m0 : MachineState) (τ0 : Nat) (live : List Hole) (regs : Reg → Word) (m : MachineState)
    (bc : Model.BytecodeRust) (bL wb bp bm bk : List Hole) (M : Mid) (pP cL : Word) : Prop where
  fr : FrE env live0 R0 m0 regs m
  k : Clk env l R0 m0 live m bL wb bp bm bk M pP cL
  model : (Model.verifyBusBalanceRust l bc).run t = none ∧ ¬ VerifyBusBalanceFail l bc t
  alloc : regs .x26 = allocW env
  written : m.getMem (R0 .x10 + BitVec.ofNat 64 GenF.Layouts.ResultBusResult.tagOffset) =
    BitVec.ofNat 64 GenF.Layouts.ResultBusResult.Err.tag
  word : ErrWordOk m (R0 .x10 + BitVec.ofNat 64 GenF.Layouts.ResultBusResult.Err.f0)
  cap : m.getMem (spOf R0 + 0xb0#64) = 4#64
  heap : HeapAt env live0 τ0 live m (clOwn bL wb bp bm bk R0 m ++ eBuf (m.getMem (spOf R0 + 0xb8#64)) 4)
    (spentTo l bc 11)

set_option linter.unusedTactic false in
set_option maxRecDepth 8000 in
/-- **Labels 2351 to 2354**: the `Err` written into the slot; from `Bn` to `Bf` at 3523. -/
theorem s2c0 (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0)
    {bL wb bp bm bk : List Hole} {M : Mid} {pP cL : Word}
    (h : Bn env l t live0 R0 m0 τ0 live regs m bc bL wb bp bm bk M pP cL)
    (hk : ∀ regs' m', Bf env l t live0 R0 m0 τ0 live regs' m' bc bL wb bp bm bk M pP cL →
      Run p i Q ret top rest m0 7046 regs' m') :
    Run p i Q ret top rest m0 4702 regs m := by
  intro hcd
  have hp := V.hp
  have hL := V.hL
  have hw : WindowsH env top m := V.win.after hcd
  have hs := V.sp_toNat
  have hsl := V.slot_lt
  simp only [GenF.Layouts.ResultBusResult.byteSize] at hsl
  have w0 := V.res_win (x := R0 .x10) (Nat.le_refl _) (by simp only [GenF.Layouts.ResultBusResult.byteSize]; omega)
  have w8 := V.res_win (x := R0 .x10 + 8#64) (by rw [toNat_add_ofNat (by omega)]; omega)
    (by rw [toNat_add_ofNat (by omega)]; simp only [GenF.Layouts.ResultBusResult.byteSize]; omega)
  have w16 := V.res_win (x := R0 .x10 + 16#64) (by rw [toNat_add_ofNat (by omega)]; omega)
    (by rw [toNat_add_ofNat (by omega)]; simp only [GenF.Layouts.ResultBusResult.byteSize]; omega)
  have hal : (R0 .x10).toNat % 8 = 0 := V.pre.2.1.2.2.2.2.2.1
  have hal8 : (R0 .x10 + 8#64).toNat % 8 = 0 := by rw [toNat_add_ofNat (by omega)]; omega
  have hal16 : (R0 .x10 + 16#64).toNat % 8 = 0 := by rw [toNat_add_ofNat (by omega)]; omega
  have hR : regs .x2 = top + 18446744073709550128#64 ∧ regs .x10 = 18446744073709551615#64 ∧
      regs .x11 = R0 .x10 := ⟨h.fr.sp.trans V.sp_eq, h.tag, h.slot⟩
  generalize hP : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0 = P at V
  generalize hsr : R0 .x10 = sr at hR
  rv_introT hR
  rv_symTH hp stop [7046] with [hL] using []
  all_goals subst hP hsr
  all_goals try first
    | with_reducible exact w0 | with_reducible exact w8
    | with_reducible exact w16 | with_reducible exact hal | with_reducible exact hal8 | with_reducible exact hal16
    | with_reducible exact hw.noCodeAt w0 (by decide)
    | with_reducible exact (hw.after (by simp only [MachineState.code_setMem])).noCodeAt w8 (by decide)
    | with_reducible exact (hw.after (by simp only [MachineState.code_setMem])).noCodeAt w16 (by decide)
  obtain ⟨τ, ⟨g, hA, -, -⟩, -⟩ := h.heap.budget
  obtain ⟨H2, ag2, F2, hw2, hwd2⟩ := V.err3 h.heap h.fr (regs := regs) (regs' := Tactic.rf (regs .x0) (regs .x1)
    (top + 18446744073709550128#64) (regs .x3) (regs .x4) (regs .x5) (regs .x6) (regs .x7) (regs .x8) (regs .x9)
    18446744073709551615#64 (R0 .x10) (regs .x12) (regs .x13) (regs .x14) (regs .x15) (regs .x16) (regs .x17)
    (regs .x18) (regs .x19) (regs .x20) (regs .x21) (regs .x22) (regs .x23) (regs .x24) (regs .x25) (regs .x26)
    (regs .x27) (regs .x28) (regs .x29) (regs .x30) (regs .x31)) ((Tactic.rf_get_x2 ..).trans V.sp_eq.symm)
    (v2 := regs .x25) h.word
  have hown : ∀ b ∈ clOwn bL wb bp bm bk R0 m, b ∈ live :=
    fun b hb => h.heap.perm.symm.subset (List.mem_append_left _ (List.mem_append_left _ hb))
  obtain ⟨K2, ecl⟩ := V.clk_move h.k hA ((ag2.mono (fun _ h => h.elim) fun b hb => List.mem_append_left _ hb))
    hown
  have kb0 : _ = m.getMem (spOf R0 + 0xb0#64) := ag2.word (c := 0xb0) (by decide) id
  have kb8 : _ = m.getMem (spOf R0 + 0xb8#64) := ag2.word (c := 0xb8) (by decide) id
  refine hk _ _ ⟨F2, K2, h.model, (Tactic.rf_get_x26 ..).trans h.alloc, hw2, hwd2, kb0.trans h.cap, ?_⟩
    (by simp only [MachineState.code_setMem]; exact hcd)
  rw [kb8, ecl]; exact H2

namespace Vx

variable (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0)
include V

/-- **`E62` from `Bf` across the point's free** (`deallocate`'s step over the rest, then `used` lowered), `x8` and
`x18` loaded before it. -/
theorem e62_free {bL wb bp bm bk : List Hole} {M : Mid} {pP cL : Word} {Mm : MachineState}
    (h : Bf env l t live0 R0 m0 τ0 live regs Mm bc bL wb bp bm bk M pP cL)
    {g : Rv64mc.Heap.Llff.LHeap} (hA : AllocAt env.alloc Mm g live) {τ : Nat} (hτg : g.list.hi ≤ τ)
    (hτ : τ ≤ τ0 + spentTo l bc 11) {l' : HoleList}
    (hdl : g.list.deallocate (Mm.getMem (spOf R0 + 0xb8#64)).toNat (alignSize (16 * 4)) = some l')
    {M1 : MachineState} {sp' A v : Word} {regs' : Reg → Word}
    (hf : FrameW (StepW env (live.erase ⟨(Mm.getMem (spOf R0 + 0xb8#64)).toNat, alignSize (16 * 4)⟩) sp') Mm M1)
    (hsp : sp'.toNat ≤ (spOf R0).toNat) (hAd : A = allocW env)
    (hA' : AllocAtS env (M1.setMem A v) ⟨l', g.used - alignSize (16 * 4)⟩
      (live.erase ⟨(Mm.getMem (spOf R0 + 0xb8#64)).toNat, alignSize (16 * 4)⟩))
    (hx2 : regs' .x2 = spOf R0) (hx26 : regs' .x26 = allocW env)
    (hx8 : regs' .x8 = Mm.getMem (spOf R0 + 0x150#64)) (hx18 : regs' .x18 = Mm.getMem (spOf R0 + 0xc0#64)) :
    E62 env l t live0 R0 m0 τ0 (live.erase ⟨(Mm.getMem (spOf R0 + 0xb8#64)).toNat, alignSize (16 * 4)⟩) regs'
      (M1.setMem A v) bc bL wb M.w := by
  have hst := env.stat_le_stack
  have hlay := env.layout
  set B : Hole := ⟨(Mm.getMem (spOf R0 + 0xb8#64)).toNat, alignSize (16 * 4)⟩ with hB
  have eB : eBuf (Mm.getMem (spOf R0 + 0xb8#64)) 4 = [B] := by simp [vBuf, hB]
  have hheap : HeapAt env live0 τ0 live Mm (B :: clOwn bL wb bp bm bk R0 Mm) (spentTo l bc 11) :=
    h.heap.perm_own (by rw [eB]; exact List.perm_append_comm)
  have hb : B ∈ live := hheap.perm.symm.subset (List.mem_cons_self ..)
  have hp' : (live.erase B).Perm (clOwn bL wb bp bm bk R0 Mm ++ live0) := by
    have e := hheap.perm.erase B
    simpa only [List.cons_append, List.erase_cons_head] using e
  have hl : ∀ c ∈ live0, c ∈ live.erase B := fun c hc => hp'.symm.subset (List.mem_append_right _ hc)
  have hs0 : 0 < env.alloc.statSize := by
    have := (env.alloc_fields.2.2.1 env.alloc.firstSizeOff (List.mem_cons_self ..)).2; omega
  obtain ⟨i1, -⟩ := imgFacts V.hae
  have hfA : FrameW (StepW env (live.erase B) sp') Mm (M1.setMem A v) :=
    hf.setMem (by rw [hAd]; exact StepW.static (by simp [allocW, i1]) (by simp [allocW, i1]; omega))
  have hs := V.sp_toNat
  have hlim := V.lim
  have ht := V.win.top_le
  have hkeep : ∀ x : Word, (spOf R0).toNat ≤ x.toNat → (M1.setMem A v).getMem x = Mm.getMem x := fun x hx =>
    hfA x (notStep_frame (by omega) hsp hx)
  have hsl := V.slot_lt
  simp only [GenF.Layouts.ResultBusResult.byteSize] at hsl
  have hres : ∀ x : Word, (R0 .x10).toNat ≤ x.toNat →
      x.toNat < (R0 .x10).toNat + GenF.Layouts.ResultBusResult.byteSize → (M1.setMem A v).getMem x = Mm.getMem x :=
    fun x h1 h2 => hfA x (V.notStep_res hl (by omega) h1 h2)
  have hag : Agr R0 (clOwn bL wb bp bm bk R0 Mm) ClW Mm (M1.setMem A v) :=
    ⟨fun c hc _ => hkeep _ (by rw [frame_ofNat hs ht hc]; omega), fun b hb y h1 h2 =>
      hfA y (notStep_block hA'.get (hp'.symm.subset (List.mem_append_left _ hb)) h1
        (by simpa only [Hole.stop] using h2))⟩
  obtain ⟨K, ecl⟩ := V.clk_move h.k hA hag fun b hb => hp'.symm.subset (List.mem_append_left _ hb)
  have HF : HeapAt env live0 τ0 (live.erase B) (M1.setMem A v) (clOwn bL wb bp bm bk R0 Mm) (spentTo l bc 11) :=
    HeapAt.free hheap rfl ⟨τ, ⟨_, hA'.get, by simp, (free_hi hA.1 hb hdl).trans hτg⟩, hτ⟩
  rw [← ecl] at HF
  have hw : (M1.setMem A v).getMem (R0 .x10 + BitVec.ofNat 64 GenF.Layouts.ResultBusResult.tagOffset) =
      BitVec.ofNat 64 GenF.Layouts.ResultBusResult.Err.tag := by
    rw [hres _ (by simp) (by simp)]; exact h.written
  have hwd : ErrWordOk (M1.setMem A v) (R0 .x10 + BitVec.ofNat 64 GenF.Layouts.ResultBusResult.Err.f0) := by
    unfold ErrWordOk
    have e : (R0 .x10 + BitVec.ofNat 64 GenF.Layouts.ResultBusResult.Err.f0).toNat =
        (R0 .x10).toNat + GenF.Layouts.ResultBusResult.Err.f0 :=
      toNat_add_ofNat (by simp only [GenF.Layouts.ResultBusResult.Err.f0]; omega)
    rw [hres _ (by rw [e]; omega)
      (by rw [e]; simp only [GenF.Layouts.ResultBusResult.byteSize, GenF.Layouts.ResultBusResult.Err.f0]; omega)]
    exact h.word
  exact (e60_mk (V.frE_step h.fr hfA hl hsp hx2) h.model hx26 hw hwd K HF (spentTo_le l bc (by decide))).to62 hx2 rfl
    (hx8.trans (hkeep _ (by rw [frame_ofNat hs ht (c := 0x150) (by decide)]; omega)).symm)
    (hx18.trans (hkeep _ (by rw [frame_ofNat hs ht (c := 0xc0) (by decide)]; omega)).symm)

open Rv64mc.ProofF.Alloc.Deallocate (DeallocSpecTC) in
set_option maxRecDepth 4000 in
set_option rv_sym.heap true in
/-- **Labels 3523 to 3537**: the bytecode sumcheck's point freed (capacity four, so never skipped), from `Bf` to
`E62` at 2362. -/
theorem s2c1 {nD : Nat} (hDe : DeallocSpecTC env p L.deallocate.idx nD) (hnD : 0x5d0 + nD ≤ need)
    {bL wb bp bm bk : List Hole} {M : Mid} {pP cL : Word}
    (h : Bf env l t live0 R0 m0 τ0 live regs m bc bL wb bp bm bk M pP cL)
    (hk : ∀ live' regs' m', E62 env l t live0 R0 m0 τ0 live' regs' m' bc bL wb M.w →
      Run p i Q ret top rest m0 4724 regs' m') :
    Run p i Q ret top rest m0 7046 regs m := by
  intro hcd
  have hp := V.hp
  have hL := V.hL
  have hw : WindowsH env top m := V.win.after hcd
  have hlim := V.lim
  have h16 := V.al
  have hs := V.sp_toNat
  have hae := V.hae
  have hlay := env.layout
  have hao := env.alloc_ok.2.2.1
  obtain ⟨i1, -⟩ := imgFacts hae
  have hAW : allocW env = 0xa0002008#64 := by simp [allocW, i1]
  have e150 : top + 18446744073709550464#64 = spOf R0 + 0x150#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have ec0 : top + 18446744073709550320#64 = spOf R0 + 0xc0#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have eb0 : top + 18446744073709550304#64 = spOf R0 + 0xb0#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have eb8 : top + 18446744073709550312#64 = spOf R0 + 0xb8#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have hR : regs .x2 = top + 18446744073709550128#64 ∧ regs .x26 = 0xa0002008#64 :=
    ⟨h.fr.sp.trans V.sp_eq, h.alloc.trans hAW⟩
  obtain ⟨τ, ⟨g, hA, -, hτg⟩, hτ⟩ := h.heap.budget
  have hb : (⟨(m.getMem (spOf R0 + 0xb8#64)).toNat, alignSize (16 * 4)⟩ : Hole) ∈ live :=
    h.heap.perm.symm.subset (List.mem_append_left _ (List.mem_append_right _ (by simp [vBuf])))
  obtain ⟨l', hd, -, -, -⟩ := deallocate_canon _ _ _ hA.1.2.2.1 hb
  have hgD := hDe.site hae hb rfl hd (A := 0xa0002008#64) (by rw [i1]; rfl)
  have hsh : (m.getMem (spOf R0 + 0xb0#64) <<< 4).toNat = 16 * 4 := by rw [h.cap]; rfl
  have hz' : ¬ m.getMem (top + 18446744073709550304#64) = 0#64 := by rw [eb0, h.cap]; decide
  generalize hP : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0 = P at V
  rv_introT hR
  rv_symTH hp stop [4724] with [hL, hnD, hz'] using [hgD]
  all_goals subst hP
  all_goals simp only [e150, ec0, eb0, eb8] at *
  · have hstk := V.stk
    rw [toNat_neg (k := 1488) rfl (by omega)]; omega
  · exact V.static h.fr.frame
  · exact AllocAtS.intro hA
  · rw [h.k.alloc8, hAW]; simp [i1]
  · rw [hsh]
  · exact hk _ _ _ (V.e62_free h hA hτg hτ hd hret1_14 (by rw [V.sp_eq]) hAW.symm hret1_18
      ((Tactic.rf_get_x2 ..).trans V.sp_eq.symm) ((Tactic.rf_get_x26 ..).trans hAW.symm) (Tactic.rf_get_x8 ..)
      (Tactic.rf_get_x18 ..)) (MachineState.code_setMem.trans (hret1_19.trans hcd))
  · exact absurd (by assumption) hz'

end Vx

end Rv64mc.ProofF.Bus.VerifyBusBalance

/-- info: 'Rv64mc.ProofF.Bus.VerifyBusBalance.s2c0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Bus.VerifyBusBalance.s2c0

/-- info: 'Rv64mc.ProofF.Bus.VerifyBusBalance.Vx.s2c1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Bus.VerifyBusBalance.Vx.s2c1

/-- info: 'Rv64mc.ProofF.Bus.VerifyBusBalance.Vx.e62_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Bus.VerifyBusBalance.Vx.e62_free
