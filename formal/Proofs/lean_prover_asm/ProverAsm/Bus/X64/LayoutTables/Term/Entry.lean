module

public import ProverAsm.Bus.X64.LayoutTables.Term.Facts
public import Elf.X64.Sym.WalkCmd
import Elf.X64.Sym.Cfg.RtPost

/-!
# `col` and `prod`: the entry and a callee's stack

The entry cut (`entryCut`: the frame, the result, `malloc`'s GOT slot, `E::ONE`, `E::GEN`) from
`TermPre` (`entry_at`); a callee entered `F` bytes below the entry's RSP (`callee_rtPre`,
`callee_out`); the constants' words (`one_words`, `gen_words`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.Term

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier

set_option Elab.async false

@[expose] public section

/-! ## Constants -/

/-- An `E`'s byte. -/
theorem esAt_byte {d : DataMem} {a : BitVec 64} {x : E} (hx : EsAt d a [x]) {j : Nat} (hj : j < 24) :
    d.get? (a + BitVec.ofNat 64 j) = x.toBytes[j]? := by
  have hl : j < ([x].flatMap E.toBytes).length := by simp [E_toBytes_length]; omega
  rw [hx.2 j hl, ← List.getElem?_eq_getElem hl]
  simp

theorem one_bytes : ∀ j < 3, ∀ i < 8,
    (eNew 1 0 0).toBytes[8 * j + i]? = some (byteOf (BitVec.ofNat 64 (if j = 0 then 1 else 0)) i) := by
  decide

theorem gen_bytes : ∀ j < 3, ∀ i < 8,
    eGen.toBytes[8 * j + i]? = some (byteOf (BitVec.ofNat 64 (if j = 0 then 2 else 0)) i) := by
  decide

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr F ret : Nat} {xs : List (BitVec 64 × Nat)} {σ0 : RtState}
  {m0 : MachineData}

/-- The entry's ghosts. -/
abbrev g0 (F : Nat) (m0 : MachineData) : Nat → BitVec 64 := entryG m0 F labs

/-- The entry's regions. -/
theorem entry_regions {d : MachineData} :
    ((entryCut F ret).envAt k (g0 F m0) d).regions =
      [(rspOf m0 - BitVec.ofNat 64 F, F + 8), (reg m0 .rdi, 24), (gotAddr "malloc", 8), (oneAddr, 24),
        (genAddr, 24)] := by
  show [(g0 F m0 17, F + 8), (g0 F m0 5, 24), (g0 F m0 18, 8), (g0 F m0 19, 24), (g0 F m0 20, 24)] = _
  have h17 : g0 F m0 17 = rspOf m0 - BitVec.ofNat 64 F := by rw [g0, entryG_low (by decide)]; rfl
  have h5 : g0 F m0 5 = reg m0 .rdi := by
    rw [g0, entryG_low (by decide)]; exact fixedG_reg m0 F .rdi
  have h18 : g0 F m0 18 = gotAddr "malloc" := by
    unfold g0 entryG; rw [dite_eq_left ⟨by decide, by simp [labs, gotLabs]⟩]; rfl
  have h19 : g0 F m0 19 = oneAddr := by
    unfold g0 entryG; rw [dite_eq_left ⟨by decide, by simp [labs, gotLabs]⟩]; rfl
  have h20 : g0 F m0 20 = genAddr := by
    unfold g0 entryG; rw [dite_eq_left ⟨by decide, by simp [labs, gotLabs]⟩]; rfl
  rw [h17, h5, h18, h19, h20]

/-- A range off the stack is apart from the frame. -/
theorem apart_frame (hC : Ctx F S xs σ0 m0) {b : BitVec 64}
    {n : Nat} (h : Apart b n (rspOf m0 - BitVec.ofNat 64 S) (S + 8)) :
    Apart b n (rspOf m0 - BitVec.ofNat 64 F) (F + 8) := by
  obtain ⟨hS0, hS1⟩ := hC.stack
  have hS := hC.hS
  unfold Apart at h ⊢
  rw [rsp_sub hS0] at h
  rw [rsp_sub (by omega)]
  omega

/-- **The entry's environment is well formed.** -/
theorem entry_wf (hpre : TermPre rt S σ0 m0) (hC : Ctx F S [] σ0 m0) :
    ((entryCut F ret).envAt k (g0 F m0) m0).WFRo := by
  obtain ⟨hS0, hS1⟩ := hC.stack
  have hS := hC.hS
  obtain ⟨⟨⟨-, -, hmapS⟩, -, -, -, -, -⟩, -, -, hmapR, ⟨hall, -⟩, hgs, hgo, hone, hgen⟩ := pre_parts hpre
  obtain ⟨⟨hnwR, hapR⟩, -, hgaR⟩ := hall (reg m0 .rdi, 24) (by simp)
  have hmal : "malloc" ∈ runtimeSyms := by simp [runtimeSyms]
  have hnwG := (hgs.1 _ hmal).2.1
  have hapG : Apart (gotAddr "malloc") 8 (rspOf m0 - BitVec.ofNat 64 S) (S + 8) :=
    apart_of_pt (by decide) (by omega) fun i hi j hj he => hgo _ hmal i hi (by
      rw [he]; unfold scratchRet InRange; rw [add_ofNat_sub, Nat.mod_eq_of_lt (by omega)]; exact hj)
  have hgR : Apart (gotAddr "malloc") 8 (reg m0 .rdi) 24 :=
    apart_of_pt (by decide) (by decide) fun i hi j hj he =>
      blk_not_got hgaR (by norm_num) hj hmal hi he.symm
  obtain ⟨hesO, ⟨hnwO, hapO⟩, hORo, -⟩ := hone
  obtain ⟨hesN, ⟨hnwN, hapN⟩, hNR, -⟩ := hgen
  have hlo := rsp_sub (x := rspOf m0) (n := F) (by omega)
  have hfr : NoWrap (rspOf m0 - BitVec.ofNat 64 F) (F + 8) := by unfold NoWrap; rw [hlo]; omega
  have hmapF : Mapped m0.dmem (rspOf m0 - BitVec.ofNat 64 F) (F + 8) := fun i hi => by
    have := hmapS (S - F + i) (by omega)
    rwa [show rspOf m0 - BitVec.ofNat 64 S + BitVec.ofNat 64 (S - F + i) =
      rspOf m0 - BitVec.ofNat 64 F + BitVec.ofNat 64 i by
        apply BitVec.eq_of_toNat_eq
        rw [toNat_add_ofNat _ _ (by rw [rsp_sub hS0]; omega), rsp_sub hS0,
          toNat_add_ofNat _ _ (by rw [hlo]; omega), hlo]
        omega] at this
  have hFR := apart_frame hC hapR
  have hFG := apart_frame hC hapG
  have hFO := apart_frame hC hapO
  have hFN := apart_frame hC hapN
  refine ⟨fun r b n hb => ?_, fun r b n hb => ?_, fun r r' b b' n n' hro hne hb hb' => ?_⟩
  · rw [entry_regions] at hb
    match r, hb with
    | 0, hb => cases hb; exact hfr
    | 1, hb => cases hb; exact hnwR
    | 2, hb => cases hb; exact hnwG
    | 3, hb => cases hb; exact hnwO
    | 4, hb => cases hb; exact hnwN
  · rw [entry_regions] at hb
    match r, hb with
    | 0, hb => cases hb; exact hmapF
    | 1, hb => cases hb; exact hmapR
    | 2, hb => cases hb; exact (hgs.1 _ hmal).1.1
    | 3, hb => cases hb; exact esAt_mapped hesO
    | 4, hb => cases hb; exact esAt_mapped hesN
  · have hro' : r ∉ [2, 3, 4] := hro
    rw [entry_regions] at hb hb'
    unfold Apart at hFR hFG hFO hFN hgR hORo hNR
    dsimp only at hFR hFG hFO hFN hgR hORo hNR
    match r, r', hb, hb' with
    | 0, 1, hb, hb' => cases hb; cases hb'; rw [hlo]; omega
    | 0, 2, hb, hb' => cases hb; cases hb'; rw [hlo]; omega
    | 0, 3, hb, hb' => cases hb; cases hb'; rw [hlo]; omega
    | 0, 4, hb, hb' => cases hb; cases hb'; rw [hlo]; omega
    | 1, 0, hb, hb' => cases hb; cases hb'; rw [hlo]; omega
    | 1, 2, hb, hb' => cases hb; cases hb'; omega
    | 1, 3, hb, hb' => cases hb; cases hb'; omega
    | 1, 4, hb, hb' => cases hb; cases hb'; omega
    | 0, 0, _, _ => exact absurd rfl hne
    | 1, 1, _, _ => exact absurd rfl hne
    | 2, _, _, _ => simp at hro'
    | 3, _, _, _ => simp at hro'
    | 4, _, _, _ => simp at hro'

omit [Host] in
/-- A constant's word at the entry. -/
theorem const_word {a : BitVec 64} {x : E} (hx : EsAt m0.dmem a [x]) {j v : Nat} (hj : j < 3)
    (hv : ∀ i < 8, x.toBytes[8 * j + i]? = some (byteOf (BitVec.ofNat 64 v) i)) :
    ∀ i < 8, m0.dmem.get? (a + BitVec.ofNat 64 (8 * j + i)) = some (byteOf (BitVec.ofNat 64 v) i) :=
  fun i hi => (esAt_byte hx (by omega)).trans (hv i hi)

/-- **At the entry.** -/
theorem entry_at (hpre : TermPre rt S σ0 m0) (hC : Ctx F S [] σ0 m0) :
    At2 k m0 F (Out F [] σ0 S m0) (Hp σ0 m0) (entryCut F ret) (fun _ d => d.df = false) (g0 F m0)
      ⟨m0, Host.addrOf k⟩ := by
  obtain ⟨-, hdf, -, -, -, hgs, -, hone, hgen⟩ := pre_parts hpre
  refine At2.entry2 (entry_wf hpre hC) (fun wr hw i hi => ?_) (fun r b n hr i hi => ?_) hdf
  · have hb2 : ((Cut2.entry F [(5, 24)] labs labW ret [2, 3, 4]).envAt k
        (entryG m0 F labs) m0).base 2 = gotAddr "malloc" := entry_label_base (j := 0) (by decide)
    have hb3 : ((Cut2.entry F [(5, 24)] labs labW ret [2, 3, 4]).envAt k
        (entryG m0 F labs) m0).base 3 = oneAddr := entry_label_base (j := 1) (by decide)
    have hb4 : ((Cut2.entry F [(5, 24)] labs labW ret [2, 3, 4]).envAt k
        (entryG m0 F labs) m0).base 4 = genAddr := entry_label_base (j := 2) (by decide)
    simp only [labW, gotWords, List.mapIdx_cons, List.mapIdx_nil, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only at hi ⊢
    · rw [hb2, Nat.zero_add]
      exact GotSlots.byte hgs (by simp [runtimeSyms]) hi
    · rw [hb3]; exact const_word hone.1 (j := 0) (by decide) (fun i hi => one_bytes 0 (by decide) i hi) i hi
    · rw [hb3]; exact const_word hone.1 (j := 1) (by decide) (fun i hi => one_bytes 1 (by decide) i hi) i hi
    · rw [hb3]; exact const_word hone.1 (j := 2) (by decide) (fun i hi => one_bytes 2 (by decide) i hi) i hi
    · rw [hb4]; exact const_word hgen.1 (j := 0) (by decide) (fun i hi => gen_bytes 0 (by decide) i hi) i hi
    · rw [hb4]; exact const_word hgen.1 (j := 1) (by decide) (fun i hi => gen_bytes 1 (by decide) i hi) i hi
    · rw [hb4]; exact const_word hgen.1 (j := 2) (by decide) (fun i hi => gen_bytes 2 (by decide) i hi) i hi
  · have hr' : ((entryCut F ret).envAt k (g0 F m0) m0).regions[r]? = some (b, n) := hr
    rw [entry_regions] at hr'
    match r, hr' with
    | 0, hr => cases hr; exact (frame_ok hC (frame_in hC hi).1 (frame_in hC hi).2).2.2
    | 1, hr => cases hr; exact (res_mine hpre hC hi).not_out hC
    | 2, hr => cases hr; exact (got_mine hpre hi).not_out hC
    | 3, hr => cases hr; exact (const_mine hC hone hi).not_out hC
    | 4, hr => cases hr; exact (const_mine hC hgen hi).not_out hC

/-! ## A callee's stack -/

/-- A callee's stack, entered `F` bytes below the entry's RSP with `Sr` bytes, is the function's
and below the frame. -/
theorem callee_stack (hC : Ctx F S xs σ0 m0) (hSr : Sr + F ≤ S) {d : MachineData}
    (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 F) {a : BitVec 64} (ha : scratchRet d Sr a) :
    scratchRet m0 S a ∧ a.toNat < (rspOf m0).toNat - F + 8 := by
  obtain ⟨hS0, hS1⟩ := hC.stack
  have h64 := rsp_sub (x := rspOf m0) (n := F) (by omega)
  unfold scratchRet at ha ⊢
  rw [hd] at ha
  have h3 : (rspOf m0 - BitVec.ofNat 64 F - BitVec.ofNat 64 Sr).toNat = (rspOf m0).toNat - F - Sr :=
    by rw [rsp_sub (by omega), h64]
  rw [inRange_iff (by omega), h3] at ha
  rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0]
  omega

/-- A callee's scratch stack: the function's outer memory, below the frame. -/
theorem callee_out (hC : Ctx F S xs σ0 m0) (hSr : Sr + F ≤ S) {d : MachineData}
    (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 F) {a : BitVec 64} (ha : scratch d Sr a) :
    Out F xs σ0 S m0 a ∧ a.toNat < (rspOf m0).toNat - F ∧ scratchRet m0 S a := by
  obtain ⟨hS0, hS1⟩ := hC.stack
  have h64 := rsp_sub (x := rspOf m0) (n := F) (by omega)
  unfold scratch at ha
  rw [hd] at ha
  have h3 : (rspOf m0 - BitVec.ofNat 64 F - BitVec.ofNat 64 Sr).toNat = (rspOf m0).toNat - F - Sr :=
    by rw [rsp_sub (by omega), h64]
  rw [inRange_iff (by omega), h3] at ha
  refine ⟨.inr (.inl ?_), by omega, ?_⟩
  · rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0]
    omega
  · unfold scratchRet
    rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0]
    omega

/-- **A callee's stack is there**, entered `F` bytes below the entry's RSP. -/
theorem callee_stackOk (hC : Ctx F S xs σ0 m0) (hSr : Sr + F ≤ S) {d : MachineData}
    (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 F) (hk : Kept m0.dmem d.dmem) : StackOk d Sr := by
  obtain ⟨hS0, hS1⟩ := hC.stack
  have h64 := rsp_sub (x := rspOf m0) (n := F) (by omega)
  refine ⟨by rw [hd, h64]; omega, by rw [hd, h64]; omega, fun i hi => ?_⟩
  have := hk _ (hC.stk.2.2 (S - F - Sr + i) (by omega))
  have he : rspOf m0 - BitVec.ofNat 64 S + BitVec.ofNat 64 (S - F - Sr + i) =
      rspOf d - BitVec.ofNat 64 Sr + BitVec.ofNat 64 i := by
    apply BitVec.eq_of_toNat_eq
    rw [hd, toNat_add_ofNat _ _ (by rw [rsp_sub hS0]; omega), rsp_sub hS0,
      toNat_add_ofNat _ _ (by rw [rsp_sub (by omega), h64]; omega), rsp_sub (by omega), h64]
    omega
  rwa [he] at this

/-- **A callee's runtime precondition**, entered `F` bytes below the entry's RSP. -/
theorem callee_rtPre (hC : Ctx F S xs σ0 m0) (hSr : Sr + F ≤ S) {σ : RtState}
    {d : MachineData} (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 F) (hk : Kept m0.dmem d.dmem)
    (hrt : RtOk rt σ0 m0 σ d) : RtPre rt Sr σ d := by
  have hgo := hC.got
  refine ⟨callee_stackOk hC hSr hd hk, hrt.1.1, hrt.1.2.1, fun a ha ho => ?_, hrt.1.2.2,
    fun l hl i hi h => hgo l hl i hi (callee_stack hC hSr hd h).1⟩
  obtain ⟨hs, -⟩ := callee_stack hC hSr hd ha
  obtain ⟨hm, hn⟩ := stack_ok hC hs
  rcases hrt.2 a ho with h | h
  · exact hn h
  · unfold Unm at h; rw [Option.isNone_iff_eq_none.mp h] at hm; cases hm

/-- `callee_stackOk` in a function that states what it keeps with `rtRel`. -/
theorem callee_stackOk_rt (hC : Ctx F S xs σ0 m0) (hSr : Sr + F ≤ S) {d : MachineData}
    (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 F) (hk : KeptRel (rtRel σ0.own) m0.dmem d.dmem) : StackOk d Sr :=
  callee_stackOk_of hC.stack.1 hC.stack.2 hSr hd fun _ ha => hk.getRt (stack_ok hC ha).2 (stack_ok hC ha).1

/-- `callee_rtPre` in a function that states what it keeps with `rtRel`. -/
theorem callee_rtPre_rt (hC : Ctx F S xs σ0 m0) (hSr : Sr + F ≤ S) {σ : RtState}
    {d : MachineData} (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 F)
    (hk : KeptRel (rtRel σ0.own) m0.dmem d.dmem) (hrt : RtOk rt σ0 m0 σ d) : RtPre rt Sr σ d := by
  refine ⟨callee_stackOk_rt hC hSr hd hk, hrt.1.1, hrt.1.2.1, fun a ha ho => ?_, hrt.1.2.2,
    fun l hl i hi h => hC.got l hl i hi (callee_stack hC hSr hd h).1⟩
  obtain ⟨hs, -⟩ := callee_stack hC hSr hd ha
  obtain ⟨hm, hn⟩ := stack_ok hC hs
  rcases hrt.2 a ho with h | h
  · exact hn h
  · unfold Unm at h; rw [Option.isNone_iff_eq_none.mp h] at hm; cases hm

end

end

end ProverAsm.Bus.X64.LayoutTables.Term
