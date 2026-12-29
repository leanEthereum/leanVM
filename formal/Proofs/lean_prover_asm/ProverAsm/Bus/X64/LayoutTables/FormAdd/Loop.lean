module

public import ProverAsm.Bus.X64.LayoutTables.FormAdd.Frame
public import ProverAsm.Bus.X64.LayoutOf.DyingNext.Contract
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.LayoutTables.FormAdd.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Verifier.AddAdd

/-!
# `add`: `dying_next`

From `lp` the call `dying_next(&handle, &iter)` (`lp_step`): its precondition `dn_pre`, its effect on the frame
(the iterator and the handle, `clim`) and on `other`'s tree (the blocks it frees, `MemAt.call`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.FormAdd

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier ProverAsm.Bus.X64.LayoutTables.Term
open ProverAsm.Bus.X64.LayoutOf.DyingNext (Front IterAt HandleAt FrontAt count restBlocks kvAt inRange_nat
  inRange_off apart_symm DyingNextSpec DyingNextPost)
open ProverX64V3Clmul.Verifier.AddAdd

set_option Elab.async false

@[expose] public section

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {f g : FormRs} {tf tg : Option Node}
  {m0 : MachineData}

/-- A frame range's bytes, by their values. -/
theorem frame_in_range (hpre : FormAddPre rt S σ0 f g tf tg m0) (hS : 128 ≤ S) {o n : Nat} (hon : o + n ≤ 136)
    {p : BitVec 64} (h : InRange (rspOf m0 - BitVec.ofNat 64 128 + BitVec.ofNat 64 o) n p) :
    (rspOf m0).toNat - 128 + o ≤ p.toNat ∧ p.toNat < (rspOf m0).toNat - 128 + o + n := by
  have hC := ctx hpre hS
  obtain ⟨hS0, hS1⟩ := hC.stack
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · unfold InRange at h; omega
  have hft := frame_toNat hC (F := 128) (j := o) (by omega)
  rw [inRange_iff (by rw [hft]; omega), hft] at h
  exact h

/-- **A leaf's writes on the frame** `[lo, hi)`: every other byte kept. -/
theorem leaf_frame (hpre : FormAddPre rt S σ0 f g tf tg m0) (hS : 128 ≤ S) {c : Cut2} {gh : Nat → BitVec 64}
    {d : MachineData} {Sy : SState} {d' : MachineData} (hm : Match (c.envAt k gh d) Sy d')
    (hwf : (c.envAt k gh d).WFRo)
    (h0 : (c.envAt k gh d).regions[0]? = some (rspOf m0 - BitVec.ofNat 64 128, 136)) {lo hi : Nat}
    (hw : writesWithin Sy [(0, lo, hi)] = true) {a : BitVec 64}
    (ha : ¬((rspOf m0).toNat - 128 + lo ≤ a.toNat ∧ a.toNat < (rspOf m0).toNat - 128 + hi)) :
    d'.dmem.get? a = d.dmem.get? a := by
  have hC := ctx hpre hS
  obtain ⟨hS0, hS1⟩ := hC.stack
  refine hm.sameOutside_within hwf hw a fun ⟨q, hq, b, sz, hb, h1, h2⟩ => ha ?_
  rw [List.mem_singleton] at hq
  subst hq
  rw [h0, Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  rw [base_toNat hpre hS] at h1 h2
  exact ⟨h1, h2⟩

/-- A byte off the frame's `[lo, hi)` and off the stack. -/
theorem not_frame_of_off (hpre : FormAddPre rt S σ0 f g tf tg m0) (hS : 128 ≤ S) {lo hi : Nat} (hhi : hi ≤ 136)
    {a : BitVec 64} (ha : ¬scratchRet m0 S a) :
    ¬((rspOf m0).toNat - 128 + lo ≤ a.toNat ∧ a.toNat < (rspOf m0).toNat - 128 + hi) := fun h => by
  have hC := ctx hpre hS
  obtain ⟨hS0, hS1⟩ := hC.stack
  exact ha (frame_stack hC (by omega) (by omega))

/-- A frame range inside a larger one. -/
theorem frame_sub (hpre : FormAddPre rt S σ0 f g tf tg m0) (hS : 128 ≤ S) {o n o' n' : Nat} (hon : o + n ≤ 136)
    (ho : o' ≤ o) (hn : o + n ≤ o' + n') (hon' : o' + n' ≤ 136) {p : BitVec 64}
    (h : InRange (rspOf m0 - BitVec.ofNat 64 128 + BitVec.ofNat 64 o) n p) :
    InRange (rspOf m0 - BitVec.ofNat 64 128 + BitVec.ofNat 64 o') n' p := by
  have hC := ctx hpre hS
  obtain ⟨hS0, hS1⟩ := hC.stack
  have h1 := frame_in_range hpre hS hon h
  rcases Nat.eq_zero_or_pos n' with rfl | hn'
  · omega
  have hft := frame_toNat hC (F := 128) (j := o') (by omega)
  rw [inRange_iff (by rw [hft]; omega), hft]
  omega

/-- A frame byte is the stack's. -/
theorem frame_scratch (hpre : FormAddPre rt S σ0 f g tf tg m0) (hS : 128 ≤ S) {o n : Nat} (hon : o + n ≤ 136)
    {p : BitVec 64} (h : InRange (rspOf m0 - BitVec.ofNat 64 128 + BitVec.ofNat 64 o) n p) : scratchRet m0 S p := by
  have hC := ctx hpre hS
  obtain ⟨hS0, hS1⟩ := hC.stack
  have h1 := frame_in_range hpre hS hon h
  exact frame_stack hC (by omega) (by omega)

sym_walk wLp := run code (jumpTable code) cuts lp.i lp.S

/-- **From `lp`**: `dying_next(&handle, &iter)`, returning to `nx`. -/
theorem lp_step (hp : Placed code k) (hdn : DyingNextSpec rt (Sr + 64)) (hS : formAddStack Sr ≤ S)
    (hpre : FormAddPre rt S σ0 f g tf tg m0) {fr : Front} {j : Nat} {gh : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 128 (OutA σ0 S tf tg m0) (HpA σ0 tf tg m0) lp (PLp rt S σ0 f g tf tg m0 fr j) gh st
        (rtRel (σX σ0 (gone tf tg)).own)) :
    Eventually (step1 Host.exe) (fun st' => ∃ gh', At2 k m0 128 (OutA σ0 S tf tg m0) (HpA σ0 tf tg m0) nx
      (PNx rt S σ0 f g tf tg m0 fr j) gh' st' (rtRel (σX σ0 (gone tf tg)).own)) st := by
  have hS128 : 128 ≤ S := by unfold formAddStack at hS; omega
  have hSr : Sr + 64 + 128 ≤ S := by unfold formAddStack at hS; omega
  have hC := ctx hpre hS128
  obtain ⟨hS0, hS1⟩ := hC.stack
  have hb := base_toNat hpre hS128
  have hc : Std1 lp = true := by decide +kernel
  have hstd := std_cut1 hA hc
  have h0 : (lp.envAt k gh st.data).regions[0]? = some (rspOf m0 - BitVec.ofNat 64 128, 136) := hstd.frame
  obtain ⟨hdf, σ, L, hM, hit, hs, hL⟩ := hA.p
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wLp ⟨rfl, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  have hok : callOk2 [] [] [] lp nx 1 wLp.S0 [(0, 0, 8)] [(0, 8, 104)] [] = true := by decide +kernel
  have hw := callOk2_within hok
  have hkeep : ∀ a, ¬((rspOf m0).toNat - 128 + 0 ≤ a.toNat ∧ a.toNat < (rspOf m0).toNat - 128 + 8) →
      st1.data.dmem.get? a = st.data.dmem.get? a := fun a ha => leaf_frame hpre hS128 hm hA.wf h0 hw ha
  have hoff : ∀ p, ¬scratchRet m0 S p → st1.data.dmem.get? p = st.data.dmem.get? p := fun p hp' =>
    hkeep p (not_frame_of_off hpre hS128 (by decide) hp')
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hk0 : KeptRel (rtRel (σX σ0 (gone tf tg)).own) m0.dmem st1.data.dmem := hA.kept.trans hk1
  have hrsp : rspOf st1.data = rspOf m0 - BitVec.ofNat 64 128 := by
    rw [show rspOf st1.data = _ from hm.regs .rsp (.ptr 0 0) rfl]
    exact (hstd.ptr 0).trans (BitVec.add_zero _)
  have hrsi : reg st1.data .rsi = itA m0 := by
    rw [show reg st1.data .rsi = _ from hm.regs .rsi (.ptr 0 8) rfl]; exact hstd.ptr 8
  have hrdi : reg st1.data .rdi = outA m0 := by
    rw [show reg st1.data .rdi = _ from hm.regs .rdi (.ptr 0 80) rfl]; exact hstd.ptr 80
  have hrdi0 := objs_offStack hpre rdi_objs
  have hM1 : MemAt rt S σ0 f g tf tg m0 σ (reg m0 .rdi) L st1.data :=
    MemAt.frame hpre hS128 hM (.inl rfl) (R := scratchRet m0 S) (fun p hp' => hoff p hp') hk1 (fun x hx => .inl hx)
      fun i hi => hoff _ (not_scratchRet_of_apart hrdi0.1 hrdi0.2 hS0 hS1 hi)
  have hit1 : IterAt st1.data.dmem (itA m0) fr := iter_congr hpre hs hit (fun i hi => hkeep _ fun h => by
      have := frame_toNat hC (F := 128) (j := 8 + i) (by omega)
      rw [addr_add] at h
      omega) hoff
  have hdf1 : st1.data.df = false := (df_leaf hm).trans hdf
  refine Eventually.mono (At2.call hA hm hpc (hdn σ fr)
    (dn_pre hpre hS128 hSr hM1 hk0 hdf1 hrsp hrsi hrdi hit1 hs hL) rfl (σ := []) (res := []) (resM := [])
    (p := 1) (lim := [(0, 0, 8)]) (clim := [(0, 8, 104)]) (cp := [])
    (Rc := fun a => σ.own a ∨ scratch st1.data (Sr + 64) a ∨ InRegions fr.step.2.2 a ∨
      (st1.data.dmem.get? a).isNone) hok ?_) fun st2 h => ⟨_, h⟩
  rintro st2 ⟨σ', hpost, hno, hlive, hit2, hh2, hdf2, hhk⟩
  have hg : gC [] [] [] (lp.envAt k gh st.data) st2.data = gh := rfl
  rw [hg]
  rw [hrsi, hrdi] at hpost hno
  rw [hrsi] at hit2
  rw [hrdi] at hh2
  have hrt1 : RtOk rt (σX σ0 (gone tf tg)) m0 σ st1.data := hM1.choose_spec.choose_spec.choose_spec.1
  have hfb : ∀ b ∈ fr.step.2.2, b ∈ gone tf tg := fun b hb => tg_gone (sit_blocks hs b
    (List.mem_append_left _ ((sit_step hs).mem_iff.mpr (List.mem_append_left _ hb))))
  have hfrm : ∀ {o n : Nat}, 8 ≤ o → o + n ≤ 104 → ∀ p,
      InRange (rspOf m0 - BitVec.ofNat 64 128 + BitVec.ofNat 64 o) n p →
      InLim (lp.envAt k gh st.data) [(0, 8, 104)] p := fun ho hon p h => by
    have := frame_in_range hpre hS128 (by omega) h
    refine ⟨(0, 8, 104), List.mem_singleton_self _, _, _, h0, ?_, ?_⟩ <;> dsimp only <;> rw [hb] <;> omega
  have hoff64 : off (itA m0) 64 = rspOf m0 - BitVec.ofNat 64 128 + BitVec.ofNat 64 72 := by
    rw [off, addr_add]
  rw [hoff64] at hpost
  refine ⟨⟨hpost.2.2.2.1.mono fun a h => ?_, fun a h => ?_, fun r b n hr i hi h => ?_,
      hpost.keepGive.map_rt fun p h => h.elim (fun h => ⟨.inl h, hrt1.2 p h⟩) fun ⟨b, hb, hin⟩ =>
        ⟨.inr (.inr (.inl ⟨b, hb, hin⟩)), .inl (.inr ⟨b, hfb b hb, hin⟩)⟩, hpost.1.1⟩,
    nofun, fresh2_none (by decide), nofun, nofun, fun a h => h.elim (fun h => .inl
      (covered_all (σ := []) (ex := exOf [] []) (A := lp) (B := nx) (fun _ _ => rfl) (by decide +kernel) h))
          (fun h => .inr (.inl h)),
    hdf2, σ', _, MemAt.call hpre hSr (.inl rfl) hM1 (L' := fr.step.1.blocks ++ keysOf tg j)
      (by rw [← List.append_assoc]; exact hL.trans ((sit_step hs).append_right _)) hpost hhk
      (Fr := fun p => InRange (itA m0) 32 p ∨ InRange (rspOf m0 - BitVec.ofNat 64 128 + BitVec.ofNat 64 72) 8 p ∨
        InRange (outA m0) 24 p) (fun p h => ?_) (fun p h => ?_) (fun p h => ?_) hlive hrsp hk0,
    hit2, hh2, hs, List.Perm.refl _⟩
  · rcases h with h | h | (h | h | h | ⟨b, hb', hin⟩) | h
    · exact .inr (.inl (.inl h))
    · exact .inr (.inl (.inr (.inl h)))
    · exact .inl (hfrm (o := 8) (n := 32) (by decide) (by decide) a h)
    · exact .inl (hfrm (o := 72) (n := 8) (by decide) (by decide) a h)
    · exact .inl (hfrm (o := 80) (n := 24) (by decide) (by decide) a h)
    · exact .inr (.inl (.inr (.inr (.inl ⟨b, hb', hin⟩))))
    · exact .inr (.inl (.inr (.inr (.inr h))))
  · rcases h with h | h | ⟨b, hb', hin⟩ | h
    · rcases hrt1.2 a h with h | h
      · exact .inl (.inl h)
      · exact .inr h
    · exact .inl (callee_out hC hSr hrsp h).1
    · exact .inl (.inl (.inr ⟨b, hfb b hb', hin⟩))
    · exact (hk0.isNoneRt h).imp_left .inl
  · have hr0 : r = 0 := by have := regions_lt hr; simp [lp, mk] at this; omega
    subst hr0
    rw [h0, Option.some.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    have hi1 := (frame_in hC (F := 128) hi).1
    have hi2 := (frame_in hC (F := 128) hi).2
    rcases h with h | h | ⟨b, hb', hin⟩ | h
    · exact frame_not_own hC hrt1 hi1 hi2 h
    · have := (callee_out hC hSr hrsp h).2.1
      omega
    · obtain ⟨-, -, hnw, -⟩ := gone_facts hpre (hfb b hb')
      obtain ⟨i', hi', he⟩ := addr_of_range (inRange_nat hnw hin).1 (inRange_nat hnw hin).2
      exact gone_not_stack hpre (hfb b hb') hi' (he ▸ frame_stack hC hi1 hi2)
    · have := hk0.getRt (frame_ok hC hi1 hi2).2.1 (frame_ok hC hi1 hi2).1
      rw [Option.isNone_iff_eq_none.mp h] at this
      cases this
  · rcases h with h | h | h | h
    · exact .inl (.inl h)
    · exact .inl (.inr (.inl h))
    · exact .inl (.inr (.inr h))
    · exact .inr h
  · rcases h with h | h | h
    · exact frame_scratch hpre hS128 (o := 8) (n := 32) (by decide) h
    · exact frame_scratch hpre hS128 (o := 72) (n := 8) (by decide) h
    · exact frame_scratch hpre hS128 (o := 80) (n := 24) (by decide) h
  · rcases h with h | h | h
    · exact hno p (.inl (frame_sub hpre hS128 (o := 8) (n := 32) (by decide) (by decide) (by decide) (by decide) h))
    · exact hno p (.inl (frame_sub hpre hS128 (o := 72) (n := 8) (by decide) (by decide) (by decide) (by decide) h))
    · exact hno p (.inr h)

end

end

end ProverAsm.Bus.X64.LayoutTables.FormAdd
