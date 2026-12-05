/-
  Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.SOutOk

  **The start of part B38 of `verify_bus_balance`** (wave B2), labels 3395 to 3400: from `SOut`, the sides'
  iterator dropped (empty: `start = end = 3`), to the cut `So1` at 3401, where the `BusResult` is assembled.

  ## Main definitions

  * `So1`: the cut at label 3401, after the iterator's drop

  ## Main results

  * `sout_so1`: labels 3395 to 3400
-/

import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.SideKeep
import Rv64mcFaithful.ProofF.Drop.DropGlueBusDefs
import Rv64mcFaithful.ProofF.Shared.Contracts.Mem

namespace Rv64mc.ProofF.Bus.VerifyBusBalance

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.GenF.Verifier.Bus.VerifyBusBalance (Link tmpl)
open Rv64mc.ProofF.Drop.Bus (DropSidesC)

variable (env : EnvH) (l : Model.LayoutRust) (t : Model.TState) (bs live0 : List Hole) (R0 : Reg → Word)
  (m0 : MachineState) (τ0 : Nat) (live : List Hole) (regs : Reg → Word) (m : MachineState)

/-- **`So1`, label 3401**: `SOut` with the forms' terms' capacities dropped, after the sides' iterator's drop. -/
structure So1 (bc : Model.BytecodeRust) (bL wb bp bm bk bb : List Hole) (bfm bt : List Hole) (V : Bcv)
    (tb : Model.TState) (fp0 fp1 : List E) (fs : List (List Form)) (ts : List E) : Prop where
  fr : Fr env live0 R0 m0 regs m
  sd : SideHd env R0 m0 regs m l
  rest : Rest l R0 live m wb bp bm bk bb V
  forms : FormVecsAtH m (spOf R0 + 0x3a8#64) fs bfm ∧ ∀ h ∈ bfm, h ∈ live
  totals : TotalsAt R0 m ts bt ∧ m.getMem (spOf R0 + 0x390#64) = 4#64
  layouts : LayoutsAt l (spOf R0) m bL
  heap : HeapAt env live0 τ0 live m (sideOwn bL wb bp bm bk bb [] bfm bt R0 m) (spentTo l bc 20)
  transcript : TranscriptAtH env m (R0 .x12) tb bs
  model : SidesModel l bc t V tb fp0 fp1 3 fs ts

variable {env l t bs live0 R0 m0 τ0 live regs m}
variable {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {need : Nat} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame} {bc : Model.BytecodeRust} {bl bbs : List Hole}

set_option rv_sym.heap true in
/-- **Labels 3395 to 3400**: the iterator's start set to its end, the drop (nothing left to free). -/
theorem sout_so1 (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0) {nS : Nat}
    (hDS : DropSidesC env p L.dropGlueEnumerateIntoIteHf1b15719.idx nS) (hnS : 0x5d0 + nS ≤ need)
    {bL wb bp bm bk bb bfm bt : List Hole} {Vb : Bcv} {tb : Model.TState} {fp0 fp1 : List E}
    {fs : List (List Form)} {ts : List E} (htv : Vb.mid.tv.length ≤ 3) (hsl : Vb.slot.length ≤ 4)
    (h : SOut env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk bb bfm bt Vb tb fp0 fp1 fs ts)
    (hk : ∀ live' regs' m', So1 env l t bs live0 R0 m0 τ0 live' regs' m' bc bL wb bp bm bk bb bfm bt Vb tb fp0 fp1
      fs ts → Run p i Q ret top rest m0 6802 regs' m') :
    Run p i Q ret top rest m0 6790 regs m := by
  intro hcd
  have hp := V.hp
  have hL := V.hL
  have hw : WindowsH env top m := V.win.after hcd
  have hlim := V.lim
  have h16 := V.al
  have hstk := V.stk
  have hs := V.sp_toNat
  have hwt := V.win.top_le
  have hst := V.static h.fr.frame
  obtain ⟨τ, ⟨g, hA, -, hτg⟩, hτ⟩ := h.heap.budget
  have hR : regs .x2 = top + 18446744073709550128#64 := h.fr.sp.trans V.sp_eq
  have e0 : spOf R0 + 0x3c0#64 = top + 18446744073709551088#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e1 : spOf R0 + 0x4c0#64 = top + 18446744073709551344#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e2 : spOf R0 + 0x3c8#64 = top + 18446744073709551096#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have t0 : (top + 18446744073709551088#64).toNat = top.toNat - 0x210 := toNat_neg rfl (by omega)
  have hend : m.getMem (top + 18446744073709551096#64) = 3#64 := e2 ▸ h.iter_end
  -- the drop frees nothing: `start = end = 3`
  have a8 : BitVec.ofNat 64 ((top + 18446744073709551088#64).toNat + 8) = top + 18446744073709551096#64 := by
    apply BitVec.eq_of_toNat_eq; rw [t0, toNat_neg (k := 0x208) rfl (by omega), BitVec.toNat_ofNat]; omega
  have hS0 : ∀ M : MachineState, M.getMem (top + 18446744073709551088#64) = 3#64 →
      Drop.Bus.sideStart M (top + 18446744073709551088#64).toNat = 3 := fun M h0 => by
    simp only [Drop.Bus.sideStart, memNat, BitVec.ofNat_toNat, BitVec.setWidth_eq, h0]; rfl
  have hS8 : ∀ M : MachineState, M.getMem (top + 18446744073709551096#64) = 3#64 →
      Drop.Bus.sideEnd M (top + 18446744073709551088#64).toNat = 3 := fun M h8 => by
    simp only [Drop.Bus.sideEnd, memNat, a8, h8]; rfl
  have hB : ∀ M : MachineState, M.getMem (top + 18446744073709551088#64) = 3#64 →
      M.getMem (top + 18446744073709551096#64) = 3#64 →
      Drop.Bus.sidesB M (top + 18446744073709551088#64).toNat = [] := fun M h0 h8 => by
    simp only [Drop.Bus.sidesB, hS0 M h0, hS8 M h8, Nat.sub_self, Drop.VecVecForm.seqB]
  have hM0 : ((m.setMem (top + 18446744073709551088#64) 3#64).setMem (top + 18446744073709551344#64) 3#64).getMem
      (top + 18446744073709551088#64) = 3#64 := by
    rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [t0, toNat_neg (k := 0x110) rfl (by omega)]; omega)),
      MachineState.getMem_setMem_eq]
  have hM8 : ((m.setMem (top + 18446744073709551088#64) 3#64).setMem (top + 18446744073709551344#64) 3#64).getMem
      (top + 18446744073709551096#64) = 3#64 := by
    rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by
        rw [toNat_neg (k := 0x208) rfl (by omega), toNat_neg (k := 0x110) rfl (by omega)]; omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [t0, toNat_neg (k := 0x208) rfl (by omega)]; omega)),
      hend]
  have hBe := hB _ hM0 hM8
  -- the two stores
  have hA1 : AllocAt env.alloc ((m.setMem (spOf R0 + 0x3c0#64) 3#64).setMem (spOf R0 + 0x4c0#64) 3#64) g live :=
    allocAt_store (allocAt_store hA (notStep_frame (sp := spOf R0) (sp' := spOf R0) (by omega) (Nat.le_refl _)
      (by rw [V.frame_toNat (c := 0x3c0) (by decide)]; omega)))
      (notStep_frame (sp := spOf R0) (sp' := spOf R0) (by omega) (Nat.le_refl _)
        (by rw [V.frame_toNat (c := 0x4c0) (by decide)]; omega))
  rw [e0, e1] at hA1
  generalize hP : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0 = P at V
  rv_introT hR
  rv_symTH hp stop [6802] with [hL, hnS] using [hDS live [] τ]
  all_goals subst hP
  all_goals have hx10 : ∀ (f : Reg → Word) (v : Word), updReg f Reg.x1 v Reg.x10 = f Reg.x10 := fun _ _ => rfl
  all_goals simp only [hx10, Tactic.rf_get_x10] at *
  · left; rw [t0, toNat_neg (k := 0x5d0) rfl (by omega)]; simp only [Drop.Bus.sidesAt, Drop.Bus.sideBytes]; omega
  · rw [hS0 _ hM0, hS8 _ hM8]
  · rw [hS8 _ hM8]
  · rw [hBe]; exact List.Pairwise.nil
  · rw [hBe]; intro b hb; exact absurd hb (List.not_mem_nil)
  · exact ⟨g, hA1, fun _ hb => absurd hb (List.not_mem_nil), hτg⟩
  · obtain ⟨g', live', hA', hrel, hD⟩ := hret1_16
    rw [hBe, Drop.VecVecForm.DropPost, List.diff_nil] at hD
    rw [hD.1] at hA' hrel
    have hm' : (m.setMem (top + 18446744073709551088#64) 3#64).setMem (top + 18446744073709551344#64) 3#64 =
        (m.setMem (spOf R0 + 0x3c0#64) 3#64).setMem (spOf R0 + 0x4c0#64) 3#64 := by rw [e0, e1]
    rw [hm'] at hret1_14 hret1_17 hA1
    have hf : FrameW (StepW env live (top + 18446744073709550128#64))
        ((m.setMem (spOf R0 + 0x3c0#64) 3#64).setMem (spOf R0 + 0x4c0#64) 3#64) m1 := fun a ha => hret1_14 a ha
    have hl0 : ∀ b ∈ live0, b ∈ live := fun b hb => h.heap.perm.symm.subset (List.mem_append_right _ hb)
    have hsp : (top + 18446744073709550128#64).toNat ≤ (spOf R0).toNat := by rw [V.sp_eq]
    have hx2 : (Tactic.rf (r1 Reg.x0) (r1 Reg.x1) (top + 18446744073709550128#64) (r1 Reg.x3) (r1 Reg.x4)
        (r1 Reg.x5) (r1 Reg.x6) (r1 Reg.x7) (regs Reg.x8) (regs Reg.x9) (r1 Reg.x10) (r1 Reg.x11) (r1 Reg.x12)
        (r1 Reg.x13) (r1 Reg.x14) (r1 Reg.x15) (r1 Reg.x16) (r1 Reg.x17) (regs Reg.x18) (regs Reg.x19)
        (regs Reg.x20) (regs Reg.x21) (regs Reg.x22) (regs Reg.x23) (regs Reg.x24) (regs Reg.x25) (regs Reg.x26)
        (regs Reg.x27) (r1 Reg.x28) (r1 Reg.x29) (r1 Reg.x30) (r1 Reg.x31)) Reg.x2 = spOf R0 := by
      rw [Tactic.rf_get_x2, V.sp_eq]
    -- the agreement from `m` to `m1`
    have hA0' : AllocAt env.alloc (m.setMem (spOf R0 + 0x3c0#64) 3#64) g live :=
      allocAt_store hA (notStep_frame (sp := spOf R0) (sp' := spOf R0) (by omega) (Nat.le_refl _)
        (by rw [V.frame_toNat (c := 0x3c0) (by decide)]; omega))
    have hag : Agr R0 live (fun c => (c = 0x3c0 ∨ c = 0x4c0) ∨ False) m m1 :=
      ((V.agr_setMem hA (c := 0x3c0) (by decide) 3#64 (wr := fun c => c = 0x3c0 ∨ c = 0x4c0) (.inl rfl)).trans
        (V.agr_setMem hA0' (c := 0x4c0) (by decide) 3#64 (wr := fun c => c = 0x3c0 ∨ c = 0x4c0) (.inr rfl))
        (fun _ hb => hb) |>.mono (fun c h => by rcases h with h | h <;> exact h) (fun _ hb => hb)).trans
        (V.agr_step hA1 hf hsp) (fun _ hb => hb)
    have hwr : ∀ c, c < 0x3c0 → ¬ ((c = 0x3c0 ∨ c = 0x4c0) ∨ False) := fun c hc h => by
      simp only [or_false] at h; omega
    have hw : ∀ c, c < 0x3c0 → m1.getMem (spOf R0 + BitVec.ofNat 64 c) = m.getMem (spOf R0 + BitVec.ofNat 64 c) :=
      fun c hc => hag.word (by omega) (hwr c hc)
    have hown : ∀ b ∈ sideOwn bL wb bp bm bk bb [] bfm bt R0 m, b ∈ live := fun b hb =>
      h.heap.perm.symm.subset (List.mem_append_left _ hb)
    obtain ⟨hrest, -⟩ := Rest.keep h.rest hA htv hsl hag (fun c hc => hwr c (by simp [restOffs] at hc; omega))
      (fun b hb => hown b (restOwn_sub b hb))
    -- the heap
    have hh1 := V.heap_store (c := 0x4c0) (by decide) 3#64 (V.heap_store (c := 0x3c0) (by decide) 3#64 h.heap)
    have hh2 := HeapAt.call hh1 ⟨g, hA1, fun _ hb => absurd hb List.not_mem_nil, hτg⟩ hτ hA' hrel
      (List.nil_append _).symm
    rw [List.append_nil, Nat.add_zero] at hh2
    have hso : sideOwn bL wb bp bm bk bb [] bfm bt R0 m1 = sideOwn bL wb bp bm bk bb [] bfm bt R0 m :=
      sideOwn_congr fun c hc => hw c (by simp at hc; omega)
    rw [← hso] at hh2
    have hfr1 := V.fr_store (c := 0x4c0) (by decide) 3#64 (V.fr_store (c := 0x3c0) (by decide) 3#64 h.fr h.fr.sp)
      h.fr.sp
    have htr1 := V.tr_store (c := 0x4c0) (by decide) 3#64 (V.heap_store (c := 0x3c0) (by decide) 3#64 h.heap)
      (V.tr_store (c := 0x3c0) (by decide) 3#64 h.heap h.transcript h.fr.proof)
      (V.fr_store (c := 0x3c0) (by decide) 3#64 h.fr h.fr.sp).proof
    have hbL : ∀ b ∈ bL, b ∈ live := fun b hb => hown b (by simp [sideOwn, bpOwn, clOwn, hb])
    have hbt : ∀ b ∈ bt, b ∈ live := fun b hb => hown b (by simp [sideOwn, hb])
    have hs := V.sp_toNat
    have hwt := V.win.top_le
    refine hk _ _ _ ⟨V.fr_step hfr1 hf hl0 hsp hx2, ⟨(hw 0x10 (by decide)).trans h.sd.res, h.sd.alloc,
      ⟨(hw 0x128 (by decide)).trans h.sd.tables.1, (hw 0x130 (by decide)).trans h.sd.tables.2⟩,
      ⟨(hw 0x68 (by decide)).trans h.sd.alloc_slots.1, (hw 0x150 (by decide)).trans h.sd.alloc_slots.2⟩⟩,
      hrest, ⟨formVecs_keep h.forms.forms.1 (hag.hk (c := 0x3a8) (by decide) (by decide))
        (hag.blk h.forms.forms.2.1), h.forms.forms.2.1⟩,
      ⟨TotalsAt.keep h.totals.1 hag (by decide) hbt, (hw 0x390 (by decide)).trans h.totals.2⟩,
      LayoutsAt.keep h.layouts (by omega) fun x hx => ?_, hh2,
      V.tr_keep (sp' := top + 18446744073709550128#64) htr1 hfr1.proof hA1 hf (fun x hx => .inl hx) hl0 hsp,
      h.model⟩ (by rw [hret1_17]; simp only [MachineState.code_setMem]; exact hcd)
    rcases hx with ⟨h1, h2⟩ | ⟨b, hb, h1, h2⟩
    · have ex : x = spOf R0 + BitVec.ofNat 64 (x.toNat - (spOf R0).toNat) := by
        apply BitVec.eq_of_toNat_eq
        rw [V.frame_toNat (by omega)]; omega
      rw [ex]; exact hw _ (by omega)
    · exact hag.blk hbL b hb x h1 h2

/-- info: 'Rv64mc.ProofF.Bus.VerifyBusBalance.sout_so1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Bus.VerifyBusBalance.sout_so1

end Rv64mc.ProofF.Bus.VerifyBusBalance
