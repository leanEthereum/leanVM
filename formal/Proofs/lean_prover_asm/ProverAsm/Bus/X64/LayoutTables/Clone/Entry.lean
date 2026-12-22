module

public import ProverAsm.Bus.X64.LayoutTables.Clone.Facts

/-!
# `clone_subtree`: the entry and a callee's stack

The entry cut (`Cut2.entryGot`: the frame, the result, the GOT slots of `malloc` and `memcpy`) from
`ClonePre` (`entry_at`), and a callee entered 192 bytes below the entry's RSP: its stack
(`callee_stackOk`), its scratch in the function's outer memory (`callee_out`), its runtime
precondition (`callee_rtPre`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.Clone

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Bus.X64.LayoutTables

set_option Elab.async false

@[expose] public section

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {h : Nat}
  {par : Option (BitVec 64 × Nat)} {n : Node} {m0 : MachineData}

/-- The entry's ghosts. -/
abbrev g0 (m0 : MachineData) : Nat → BitVec 64 := entryG m0 192 (gotLabs syms)

/-- The entry's regions. -/
theorem entry_regions {d : MachineData} :
    (entry.envAt k (g0 m0) d).regions =
      [(rspOf m0 - BitVec.ofNat 64 192, 200), (reg m0 .rdi, 24), (gotAddr "malloc", 8),
        (gotAddr "memcpy", 8)] := by
  show [(g0 m0 17, 200), (g0 m0 5, 24), (g0 m0 18, 8), (g0 m0 19, 8)] = _
  have h17 : g0 m0 17 = rspOf m0 - BitVec.ofNat 64 192 := by rw [g0, entryG_low (by decide)]; rfl
  have h5 : g0 m0 5 = reg m0 .rdi := by
    rw [g0, entryG_low (by decide)]; exact fixedG_reg m0 192 .rdi
  have h18 : g0 m0 18 = gotAddr "malloc" := by
    unfold g0 entryG; rw [dite_eq_left ⟨by decide, by simp [syms, gotLabs]⟩]; rfl
  have h19 : g0 m0 19 = gotAddr "memcpy" := by
    unfold g0 entryG; rw [dite_eq_left ⟨by decide, by simp [syms, gotLabs]⟩]; rfl
  rw [h17, h5, h18, h19]

/-- A range off the stack is apart from the frame. -/
theorem apart_frame (hpre : ClonePre rt S σ0 h par n m0) (hS : 192 ≤ S) {b : BitVec 64}
    {sz : Nat} (hb : Apart b sz (rspOf m0 - BitVec.ofNat 64 S) (S + 8)) :
    Apart b sz (rspOf m0 - BitVec.ofNat 64 192) 200 := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  unfold Apart at hb ⊢
  rw [rsp_sub hS0] at hb
  rw [rsp_sub (by omega)]
  omega

/-- A GOT slot of `syms`: a runtime slot, off the stack, apart from the result. -/
theorem got_facts (hpre : ClonePre rt S σ0 h par n m0) {l : Label} (hl : l ∈ syms) :
    l ∈ runtimeSyms ∧ NoWrap (gotAddr l) 8 ∧ Apart (gotAddr l) 8 (rspOf m0 - BitVec.ofNat 64 S) (S + 8) ∧
      Apart (gotAddr l) 8 (reg m0 .rdi) 24 := by
  obtain ⟨hrt, -, -, -, -, -, -, -, -, ⟨hall, -⟩⟩ := pre_parts hpre
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  have hm : l ∈ runtimeSyms := by
    simp only [syms, List.mem_cons, List.not_mem_nil] at hl; rcases hl with rfl | rfl | hl <;> simp_all [runtimeSyms]
  refine ⟨hm, (hrt.2.2.2.2.1.1 _ hm).2.1, apart_of_pt (by decide) (by omega) fun i hi j hj he =>
    hrt.2.2.2.2.2 _ hm i hi (by
      rw [he]; unfold scratchRet InRange; rw [add_ofNat_sub, Nat.mod_eq_of_lt (by omega)]; exact hj),
    apart_of_pt (by decide) (by decide) fun i hi j hj he =>
      blk_not_got (hall _ List.mem_cons_self).2.2 (by norm_num) hj hm hi he.symm⟩

/-- **The entry's environment is well formed.** -/
theorem entry_wf (hpre : ClonePre rt S σ0 h par n m0) (hS : 192 ≤ S) :
    (entry.envAt k (g0 m0) m0).WFRo := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  obtain ⟨⟨⟨-, -, hmapS⟩, -, -, -, hgs, -⟩, -, -, -, -, -, -, hmapR, -, ⟨hall, -⟩⟩ := pre_parts hpre
  obtain ⟨⟨hnwR, hapR⟩, -, -⟩ := hall _ List.mem_cons_self
  obtain ⟨hmM, hnwM, hapM, hRM⟩ := got_facts hpre (l := "malloc") (by simp [syms])
  obtain ⟨hmC, hnwC, hapC, hRC⟩ := got_facts hpre (l := "memcpy") (by simp [syms])
  have hlo := rsp_sub (x := rspOf m0) (n := 192) (by omega)
  have hfr : NoWrap (rspOf m0 - BitVec.ofNat 64 192) 200 := by unfold NoWrap; rw [hlo]; omega
  have hmapF : Mapped m0.dmem (rspOf m0 - BitVec.ofNat 64 192) 200 := fun i hi => by
    have := hmapS (S - 192 + i) (by omega)
    rwa [show rspOf m0 - BitVec.ofNat 64 S + BitVec.ofNat 64 (S - 192 + i) =
      rspOf m0 - BitVec.ofNat 64 192 + BitVec.ofNat 64 i by
        apply BitVec.eq_of_toNat_eq
        rw [toNat_add_ofNat _ _ (by rw [rsp_sub hS0]; omega), rsp_sub hS0,
          toNat_add_ofNat _ _ (by rw [hlo]; omega), hlo]
        omega] at this
  have hFR := apart_frame hpre hS hapR
  have hFM := apart_frame hpre hS hapM
  have hFC := apart_frame hpre hS hapC
  refine ⟨fun r b sz hb => ?_, fun r b sz hb => ?_, fun r r' b b' sz sz' hro hne hb hb' => ?_⟩
  · rw [entry_regions] at hb
    match r, hb with
    | 0, hb => cases hb; exact hfr
    | 1, hb => cases hb; exact hnwR
    | 2, hb => cases hb; exact hnwM
    | 3, hb => cases hb; exact hnwC
  · rw [entry_regions] at hb
    match r, hb with
    | 0, hb => cases hb; exact hmapF
    | 1, hb => cases hb; exact hmapR
    | 2, hb => cases hb; exact (hgs.1 _ hmM).1.1
    | 3, hb => cases hb; exact (hgs.1 _ hmC).1.1
  · have hro' : r ∉ [2, 3] := hro
    rw [entry_regions] at hb hb'
    unfold Apart at hFR hFM hFC hRM hRC
    dsimp only at hFR hFM hFC hRM hRC
    match r, r', hb, hb' with
    | 0, 1, hb, hb' => cases hb; cases hb'; rw [hlo]; omega
    | 0, 2, hb, hb' => cases hb; cases hb'; rw [hlo]; omega
    | 0, 3, hb, hb' => cases hb; cases hb'; rw [hlo]; omega
    | 1, 0, hb, hb' => cases hb; cases hb'; rw [hlo]; omega
    | 1, 2, hb, hb' => cases hb; cases hb'; omega
    | 1, 3, hb, hb' => cases hb; cases hb'; omega
    | 0, 0, _, _ => exact absurd rfl hne
    | 1, 1, _, _ => exact absurd rfl hne
    | 2, _, _, _ => simp at hro'
    | 3, _, _, _ => simp at hro'

/-- **At the entry.** -/
theorem entry_at (hpre : ClonePre rt S σ0 h par n m0) (hS : 192 ≤ S) :
    At2 k m0 192 (Out σ0 S m0) (Hp σ0 m0) entry (fun _ d => d.df = false) (g0 m0)
      ⟨m0, Host.addrOf k⟩ := by
  obtain ⟨hrt, hdf, -⟩ := pre_parts hpre
  refine At2.entry2 (entry_wf hpre hS) (entryGot_words fun l hl i hi =>
    GotSlots.byte hrt.2.2.2.2.1 (got_facts hpre hl).1 hi) (fun r b sz hr i hi => ?_) hdf
  have hr' : (entry.envAt k (g0 m0) m0).regions[r]? = some (b, sz) := hr
  rw [entry_regions] at hr'
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  have hlo := rsp_sub (x := rspOf m0) (n := 192) (by omega)
  match r, hr' with
  | 0, hr =>
    cases hr
    have hfr : (rspOf m0 - BitVec.ofNat 64 192 + BitVec.ofNat 64 i).toNat =
        (rspOf m0).toNat - 192 + i := by rw [toNat_add_ofNat _ _ (by omega), hlo]
    exact (frame_ok hpre hS (by rw [hfr]; omega) (by rw [hfr]; omega)).2.2
  | 1, hr => cases hr; exact (res_mine hpre hi).not_out hpre
  | 2, hr => cases hr; exact (got_mine hpre (by simp [syms]) hi).not_out hpre
  | 3, hr => cases hr; exact (got_mine hpre (by simp [syms]) hi).not_out hpre

/-! ## A callee's stack -/

/-- A callee's stack, entered 192 bytes below the entry's RSP with `Sr` bytes, is the function's
and below the frame. -/
theorem callee_stack (hpre : ClonePre rt S σ0 h par n m0) (hSr : Sr + 192 ≤ S) {d : MachineData}
    (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 192) {a : BitVec 64} (ha : scratchRet d Sr a) :
    scratchRet m0 S a ∧ a.toNat < (rspOf m0).toNat - 184 := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  have h192 := rsp_sub (x := rspOf m0) (n := 192) (by omega)
  unfold scratchRet at ha ⊢
  rw [hd] at ha
  have h3 : (rspOf m0 - BitVec.ofNat 64 192 - BitVec.ofNat 64 Sr).toNat =
      (rspOf m0).toNat - 192 - Sr := by rw [rsp_sub (by omega), h192]
  rw [inRange_iff (by omega), h3] at ha
  rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0]
  omega

/-- A callee's scratch stack: the function's outer memory, below the frame. -/
theorem callee_out (hpre : ClonePre rt S σ0 h par n m0) (hSr : Sr + 192 ≤ S) {d : MachineData}
    (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 192) {a : BitVec 64} (ha : scratch d Sr a) :
    Out σ0 S m0 a ∧ a.toNat < (rspOf m0).toNat - 192 ∧ scratchRet m0 S a := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  have h192 := rsp_sub (x := rspOf m0) (n := 192) (by omega)
  unfold scratch at ha
  rw [hd] at ha
  have h3 : (rspOf m0 - BitVec.ofNat 64 192 - BitVec.ofNat 64 Sr).toNat =
      (rspOf m0).toNat - 192 - Sr := by rw [rsp_sub (by omega), h192]
  rw [inRange_iff (by omega), h3] at ha
  refine ⟨.inr ?_, by omega, ?_⟩
  · rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0]
    omega
  · unfold scratchRet
    rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0]
    omega

/-- **A callee's stack is there**, entered 192 bytes below the entry's RSP. -/
theorem callee_stackOk (hpre : ClonePre rt S σ0 h par n m0) (hSr : Sr + 192 ≤ S) {d : MachineData}
    (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 192) (hk : Kept m0.dmem d.dmem) : StackOk d Sr := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  have h192 := rsp_sub (x := rspOf m0) (n := 192) (by omega)
  refine ⟨by rw [hd, h192]; omega, by rw [hd, h192]; omega, fun i hi => ?_⟩
  have := hk _ ((pre_rt hpre).1.2.2 (S - 192 - Sr + i) (by omega))
  have he : rspOf m0 - BitVec.ofNat 64 S + BitVec.ofNat 64 (S - 192 - Sr + i) =
      rspOf d - BitVec.ofNat 64 Sr + BitVec.ofNat 64 i := by
    apply BitVec.eq_of_toNat_eq
    rw [hd, toNat_add_ofNat _ _ (by rw [rsp_sub hS0]; omega), rsp_sub hS0,
      toNat_add_ofNat _ _ (by rw [rsp_sub (by omega), h192]; omega), rsp_sub (by omega), h192]
    omega
  rwa [he] at this

/-- **A callee's runtime precondition**, entered 192 bytes below the entry's RSP. -/
theorem callee_rtPre (hpre : ClonePre rt S σ0 h par n m0) (hSr : Sr + 192 ≤ S) {σ : RtState}
    {d : MachineData} (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 192) (hk : Kept m0.dmem d.dmem)
    (hrt : RtOk rt σ0 m0 σ d) : RtPre rt Sr σ d := by
  obtain ⟨hrt0, -⟩ := pre_parts hpre
  refine ⟨callee_stackOk hpre hSr hd hk, hrt.1.1, hrt.1.2.1, fun a ha ho => ?_, hrt.1.2.2,
    fun l hl i hi hs => hrt0.2.2.2.2.2 l hl i hi (callee_stack hpre hSr hd hs).1⟩
  obtain ⟨hs, -⟩ := callee_stack hpre hSr hd ha
  obtain ⟨hm, hn⟩ := stack_ok hpre hs
  rcases hrt.2 a ho with hh | hh
  · exact hn hh
  · unfold Unm at hh; rw [Option.isNone_iff_eq_none.mp hh] at hm; cases hm

/-- The runtime after an allocation: its invariant and live blocks, and what it owns, the entry's,
what was not data memory then. -/
theorem rtOk_of_alloc {σ σ' : RtState} {d d' : MachineData} (hk0 : Kept m0.dmem d.dmem)
    (hpost : RtPost rt Sr σ σ' (fun _ => False) d d') (hrt : RtOk rt σ0 m0 σ d) :
    RtOk rt σ0 m0 σ' d' := by
  refine ⟨⟨hpost.2.1, hpost.2.2.1, hpost.2.2.2.2.2⟩, fun a ha => ?_⟩
  rcases hpost.2.2.2.2.1 a ha with hh | hh | hh
  · exact hrt.2 a hh
  · exact .inr (unm_of_kept hk0 hh)
  · exact hh.elim

end

end

end ProverAsm.Bus.X64.LayoutTables.Clone
