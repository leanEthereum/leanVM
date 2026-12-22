module

public import ProverAsm.Bus.X64.LayoutOf.DyingNext.Facts

/-!
# `dying_next`: the entry

The entry cut (`Cut2.entryGot`: the frame, the result, the iterator, `free`'s GOT slot) from
`DyingNextPre` (`entry_at`), the memory as `Mem` has it with nothing freed, and a callee entered
64 bytes below the entry's RSP (`callee_rtPre`, `callee_out`).
-/

namespace ProverAsm.Bus.X64.LayoutOf.DyingNext

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutTables (rsp_sub apart_of_pt add_ofNat_sub GotSlots.byte)

set_option Elab.async false

@[expose] public section

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {fr : Front}
  {m0 : MachineData}

/-- The entry's ghosts. -/
abbrev g0 (m0 : MachineData) : Nat → BitVec 64 := entryG m0 64 (gotLabs ["free"])

/-- The entry's regions. -/
theorem entry_regions {d : MachineData} :
    (entry.envAt k (g0 m0) d).regions =
      [(rspOf m0 - BitVec.ofNat 64 64, 72), (reg m0 .rdi, 24), (reg m0 .rsi, 72),
        (gotAddr "free", 8)] := by
  show [(g0 m0 17, 72), (g0 m0 5, 24), (g0 m0 4, 72), (g0 m0 18, 8)] = _
  have h17 : g0 m0 17 = rspOf m0 - BitVec.ofNat 64 64 := by rw [g0, entryG_low (by decide)]; rfl
  have h5 : g0 m0 5 = reg m0 .rdi := by
    rw [g0, entryG_low (by decide)]; exact fixedG_reg m0 64 .rdi
  have h4 : g0 m0 4 = reg m0 .rsi := by
    rw [g0, entryG_low (by decide)]; exact fixedG_reg m0 64 .rsi
  have h18 : g0 m0 18 = gotAddr "free" := by
    unfold g0 entryG; rw [dite_eq_left ⟨by decide, by simp [gotLabs]⟩]; rfl
  rw [h17, h5, h4, h18]

/-- The GOT slot of `free` is apart from the stack. -/
theorem got_apart_stack (hpre : DyingNextPre rt S σ0 fr m0) :
    Apart (gotAddr "free") 8 (rspOf m0 - BitVec.ofNat 64 S) (S + 8) := by
  obtain ⟨hS0, hS1⟩ := stack_bounds hpre
  have hgo := (pre_parts hpre).1.2.2.2.2.2
  exact apart_of_pt (by decide) (by omega) fun i hi j hj he => hgo "free" (by simp [runtimeSyms]) i hi (by
    rw [he]; unfold scratchRet InRange; rw [add_ofNat_sub, Nat.mod_eq_of_lt (by omega)]; exact hj)

/-- **The entry's environment is well formed.** -/
theorem entry_wf (hpre : DyingNextPre rt S σ0 fr m0) (hS : 64 ≤ S) :
    (entry.envAt k (g0 m0) m0).WFRo := by
  obtain ⟨hS0, hS1⟩ := stack_bounds hpre
  obtain ⟨hrt, hmapI, hmapO, -, -, ⟨hall, hpw⟩, -, -⟩ := pre_parts hpre
  obtain ⟨⟨hnwI, hapI⟩, -, hgaI⟩ := hall (reg m0 .rsi, 72) (by simp)
  obtain ⟨⟨hnwO, hapO⟩, -, hgaO⟩ := hall (reg m0 .rdi, 24) (by simp)
  have hIO : Apart (reg m0 .rsi) 72 (reg m0 .rdi) 24 := by
    simp only [List.pairwise_cons, List.mem_cons, forall_eq_or_imp] at hpw
    exact hpw.1.1
  have hgs := hrt.2.2.2.2.1.1 "free" (by simp [runtimeSyms])
  have hGI := apart_got hpre hgaI hnwI (by simp)
  have hGO := apart_got hpre hgaO hnwO (by simp)
  have hGS := got_apart_stack hpre
  have hlo := rsp_sub (x := rspOf m0) (n := 64) (by omega)
  have hsub := rsp_sub (x := rspOf m0) hS0
  have hmapF : Mapped m0.dmem (rspOf m0 - BitVec.ofNat 64 64) 72 := fun i hi => by
    have := hrt.1.2.2 (S - 64 + i) (by omega)
    rwa [show rspOf m0 - BitVec.ofNat 64 S + BitVec.ofNat 64 (S - 64 + i) =
      rspOf m0 - BitVec.ofNat 64 64 + BitVec.ofNat 64 i by
        apply BitVec.eq_of_toNat_eq
        rw [toNat_add_ofNat _ _ (by rw [hsub]; omega), hsub,
          toNat_add_ofNat _ _ (by rw [hlo]; omega), hlo]
        omega] at this
  unfold NoWrap at hnwI hnwO
  unfold Apart at hapI hapO hIO hGI hGO hGS
  rw [hsub] at hapI hapO hGS
  simp only at hnwI hnwO hapI hapO hIO hGI hGO hGS
  refine ⟨fun r b n hb => ?_, fun r b n hb => ?_, fun r r' b b' n n' hro hne hb hb' => ?_⟩
  · rw [entry_regions] at hb
    match r, hb with
    | 0, hb => cases hb; rw [hlo]; omega
    | 1, hb => cases hb; exact hnwO
    | 2, hb => cases hb; exact hnwI
    | 3, hb => cases hb; exact hgs.2.1
  · rw [entry_regions] at hb
    match r, hb with
    | 0, hb => cases hb; exact hmapF
    | 1, hb => cases hb; exact hmapO
    | 2, hb => cases hb; exact hmapI
    | 3, hb => cases hb; exact hgs.1.1
  · rw [entry_regions] at hb hb'
    match r, r', hb, hb' with
    | 0, 1, hb, hb' => cases hb; cases hb'; rw [hlo]; omega
    | 0, 2, hb, hb' => cases hb; cases hb'; rw [hlo]; omega
    | 0, 3, hb, hb' => cases hb; cases hb'; rw [hlo]; omega
    | 1, 0, hb, hb' => cases hb; cases hb'; rw [hlo]; omega
    | 1, 2, hb, hb' => cases hb; cases hb'; omega
    | 1, 3, hb, hb' => cases hb; cases hb'; omega
    | 2, 0, hb, hb' => cases hb; cases hb'; rw [hlo]; omega
    | 2, 1, hb, hb' => cases hb; cases hb'; omega
    | 2, 3, hb, hb' => cases hb; cases hb'; omega
    | 3, 0, hb, hb' => cases hb; cases hb'; rw [hlo]; omega
    | 3, 1, hb, hb' => cases hb; cases hb'; omega
    | 3, 2, hb, hb' => cases hb; cases hb'; omega
    | 0, 0, _, _ => exact absurd rfl hne
    | 1, 1, _, _ => exact absurd rfl hne
    | 2, 2, _, _ => exact absurd rfl hne
    | 3, 3, _, _ => exact absurd rfl hne

/-- **The memory at the entry**: nothing freed. -/
theorem mem_entry (hpre : DyingNextPre rt S σ0 fr m0) : Mem rt σ0 m0 fr.blocks [] m0 := by
  obtain ⟨hrt, -, -, -, -, -, -, hdf⟩ := pre_parts hpre
  exact ⟨hdf, ⟨σ0, ⟨hrt.2.1, hrt.2.2.1, hrt.2.2.2.2.1⟩, fun a h => .inl h, rfl⟩,
    fun _ _ _ _ _ => rfl⟩

/-- **At the entry.** -/
theorem entry_at (hpre : DyingNextPre rt S σ0 fr m0) (hS : 64 ≤ S) :
    At2 k m0 64 (Out σ0 S m0 fr.blocks) Hn entry (fun _ d => Mem rt σ0 m0 fr.blocks [] d) (g0 m0)
      ⟨m0, Host.addrOf k⟩ := by
  obtain ⟨hS0, hS1⟩ := stack_bounds hpre
  obtain ⟨hrt, -, -, -, -, ⟨hall, -⟩, -, -⟩ := pre_parts hpre
  have hgs := hrt.2.2.2.2.1
  refine At2.entry2 (entry_wf hpre hS)
    (entryGot_words fun l hl i hi => GotSlots.byte hgs (by simp at hl; simp [hl, runtimeSyms]) hi)
    (fun r b n hr i hi => ?_) (mem_entry hpre)
  · have hr' : (entry.envAt k (g0 m0) m0).regions[r]? = some (b, n) := hr
    rw [entry_regions] at hr'
    have hlo := rsp_sub (x := rspOf m0) (n := 64) (by omega)
    have hsub := rsp_sub (x := rspOf m0) hS0
    match r, hr' with
    | 0, hr =>
      cases hr
      refine (stdW_facts hpre hS (.inl ?_)).2.2.2.2
      rw [toNat_add_ofNat _ _ (by omega), hlo]; omega
    | 1, hr =>
      cases hr
      have := (hall (reg m0 .rdi, 24) (by simp)).1.1
      unfold NoWrap at this
      refine (stdW_facts hpre hS (.inr (.inl ?_))).2.2.2.2
      rw [toNat_add_ofNat _ _ (by simp only at this; omega)]; omega
    | 2, hr =>
      cases hr
      have := (hall (reg m0 .rsi, 72) (by simp)).1.1
      unfold NoWrap at this
      refine (stdW_facts hpre hS (.inr (.inr ?_))).2.2.2.2
      rw [toNat_add_ofNat _ _ (by simp only at this; omega)]; omega
    | 3, hr =>
      cases hr
      intro ho
      have hgf := hgs.1 "free" (by simp [runtimeSyms])
      have hGS := got_apart_stack hpre
      have hnwg := hgf.2.1
      unfold NoWrap at hnwg
      unfold Apart at hGS
      rw [hsub] at hGS
      rcases ho with ho | ho | ⟨b, hb, hin⟩
      · exact hgf.2.2 i hi ho
      · rw [inRange_iff (by rw [hsub]; omega), hsub, toNat_add_ofNat _ _ (by omega)] at ho
        omega
      · obtain ⟨-, -, hga, -, hnw, -⟩ := blk_facts hpre hb
        exact hga "free" (by simp [runtimeSyms]) i hi hin


/-! ## A callee's stack -/

/-- A callee's stack, entered 64 bytes below the entry's RSP with `Sr` bytes, is the function's
and below the frame. -/
theorem callee_stack (hpre : DyingNextPre rt S σ0 fr m0) (hSr : Sr + 64 ≤ S) {d : MachineData}
    (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 64) {a : BitVec 64} (ha : scratchRet d Sr a) :
    scratchRet m0 S a ∧ a.toNat < (rspOf m0).toNat - 56 := by
  obtain ⟨hS0, hS1⟩ := stack_bounds hpre
  have h64 := rsp_sub (x := rspOf m0) (n := 64) (by omega)
  unfold scratchRet at ha ⊢
  rw [hd] at ha
  have h3 : (rspOf m0 - BitVec.ofNat 64 64 - BitVec.ofNat 64 Sr).toNat = (rspOf m0).toNat - 64 - Sr :=
    by rw [rsp_sub (by omega), h64]
  rw [inRange_iff (by omega), h3] at ha
  rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0]
  omega

/-- A callee's scratch stack: the function's outer memory, below the frame. -/
theorem callee_out (hpre : DyingNextPre rt S σ0 fr m0) (hSr : Sr + 64 ≤ S) {d : MachineData}
    (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 64) {a : BitVec 64} (ha : scratch d Sr a) :
    Out σ0 S m0 fr.blocks a ∧ a.toNat < (rspOf m0).toNat - 64 ∧ scratchRet m0 S a := by
  obtain ⟨hS0, hS1⟩ := stack_bounds hpre
  have h64 := rsp_sub (x := rspOf m0) (n := 64) (by omega)
  unfold scratch at ha
  rw [hd] at ha
  have h3 : (rspOf m0 - BitVec.ofNat 64 64 - BitVec.ofNat 64 Sr).toNat = (rspOf m0).toNat - 64 - Sr :=
    by rw [rsp_sub (by omega), h64]
  rw [inRange_iff (by omega), h3] at ha
  refine ⟨.inr (.inl ?_), by omega, ?_⟩
  · rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0]
    omega
  · unfold scratchRet
    rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0]
    omega

/-- **A callee's stack is there**, entered 64 bytes below the entry's RSP. -/
theorem callee_stackOk (hpre : DyingNextPre rt S σ0 fr m0) (hSr : Sr + 64 ≤ S) {d : MachineData}
    (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 64) (hk : Kept m0.dmem d.dmem) : StackOk d Sr := by
  obtain ⟨hS0, hS1⟩ := stack_bounds hpre
  have h64 := rsp_sub (x := rspOf m0) (n := 64) (by omega)
  refine ⟨by rw [hd, h64]; omega, by rw [hd, h64]; omega, fun i hi => ?_⟩
  have := hk _ ((pre_parts hpre).1.1.2.2 (S - 64 - Sr + i) (by omega))
  have he : rspOf m0 - BitVec.ofNat 64 S + BitVec.ofNat 64 (S - 64 - Sr + i) =
      rspOf d - BitVec.ofNat 64 Sr + BitVec.ofNat 64 i := by
    apply BitVec.eq_of_toNat_eq
    rw [hd, toNat_add_ofNat _ _ (by rw [rsp_sub hS0]; omega), rsp_sub hS0,
      toNat_add_ofNat _ _ (by rw [rsp_sub (by omega), h64]; omega), rsp_sub (by omega), h64]
    omega
  rwa [he] at this

/-- **A callee's runtime precondition**, entered 64 bytes below the entry's RSP, after the blocks
`F` of the tree were freed. -/
theorem callee_rtPre (hpre : DyingNextPre rt S σ0 fr m0) (hSr : Sr + 64 ≤ S) {σ : RtState}
    {F : List (BitVec 64 × Nat)} {d : MachineData} (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 64)
    (hk : Kept m0.dmem d.dmem) (hF : ∀ f ∈ F, f ∈ fr.blocks) (hrt : RtI rt σ0 m0 F σ d) :
    RtPre rt Sr σ d := by
  obtain ⟨hrt0, -, -, -, -, -, -, -⟩ := pre_parts hpre
  refine ⟨callee_stackOk hpre hSr hd hk, hrt.1.1, hrt.1.2.1, fun a ha ho => ?_, hrt.1.2.2,
    fun l hl i hi h => hrt0.2.2.2.2.2 l hl i hi (callee_stack hpre hSr hd h).1⟩
  obtain ⟨hs, -⟩ := callee_stack hpre hSr hd ha
  have hsr := hs
  obtain ⟨hS0, hS1⟩ := stack_bounds hpre
  unfold scratchRet at hs
  rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0] at hs
  rcases hrt.2.1 _ ho with h | h | ⟨b, hb, hin⟩
  · exact hrt0.2.2.2.1 _ hsr h
  · obtain ⟨i, hi, rfl⟩ := addr_of_range (b := rspOf m0 - BitVec.ofNat 64 S) (a := a) (n := S + 8)
      (by rw [rsp_sub hS0]; omega) (by rw [rsp_sub hS0]; omega)
    have hm := hrt0.1.2.2 i hi
    unfold Unm at h; rw [Option.isNone_iff_eq_none.mp h] at hm; cases hm
  · obtain ⟨⟨-, hap⟩, -, -, -, hnw, -⟩ := blk_facts hpre (hF b hb)
    have := inRange_nat hnw hin
    unfold Apart at hap
    rw [rsp_sub hS0] at hap
    omega

end

end

end ProverAsm.Bus.X64.LayoutOf.DyingNext
