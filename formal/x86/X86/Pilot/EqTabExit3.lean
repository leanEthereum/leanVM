module

public import X86.Pilot.EqTabExit2

/-!
# `multilinear::eq_table`: the return

From `free(low)`'s return (`A126`): `wX` pops RBX, R12, R14, R15 and returns; `Post` from what `A126` carries.
-/

namespace X86.Pilot.EqTab

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.EqTabWalks
open X86.Code.F.Multilinear_eq_table
open X86.Pilot.EqTableSerial (El mulEl eqT TblAt outOf rP nOf rV lenOf szOf blk)

@[expose] public section

section
variable [XHost] [AllocModel]

/-- **The return.** -/
theorem exitR {D k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre D m) {o : BitVec 64}
    (st : MachineState) (hA : A126 D k m o st) : Eventually (stepX) (Ret D m) st := by
  obtain ⟨-, hBm, hBn, -⟩ := frame hpre
  have hk := hA.cf.kept
  have hBm' := hBm.of_kept hk
  let E := Env.ofMachine st.data [(B m, 120)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hBm', hBn⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E SF st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hA.rsp.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
  ok_split wX_ok with x1 x2 x3 x4
  refine walk_then hp wX hwf (by walk_ret) hA.pc hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => .done _ ?_, trivial⟩
  have hmem : wX.S0.mem = [] := x4
  have hww : writesWithin wX.S0 [] = true := by
    unfold writesWithin
    rw [hmem]
    rfl
  have hf1 : SameOutside st.data.dmem st1.data.dmem (fun _ => False) :=
    (hm1.sameOutside_within hwf hww).mono fun _ ⟨_, hp, _⟩ => absurd hp (List.not_mem_nil)
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hw : ∀ a, word st1.data.dmem a = word st.data.dmem a := fun a => hf1.word fun _ _ h => h
  have hlv : ∀ p, live st1.data.dmem p = live st.data.dmem p := live_eq hf1 fun _ _ h => h
  have hblk : blk m st1.data = o := by unfold blk; rw [hw]; exact hA.w8
  refine ⟨exit_ret (r := 0) rfl hBm' (o := 112) (by decide) (hA.cf.word_at (by simp [ws])) hpc1,
    exit_rsp hm1 rfl x1 (k := 120) (by rw [← b_add m, BitVec.add_assoc, ← BitVec.ofNat_add]), ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [hw]; exact hA.w0
  · rw [hw]; exact hA.w16
  · rw [hblk]; exact hA.o0
  · rw [hblk]; exact hA.oal
  · rw [hblk]; exact ⟨hA.oF.1, hA.oF.2.1, hA.oF.2.2.1.of_kept hk1, hA.oF.2.2.2⟩
  · rw [hblk, hlv]; exact hA.lo
  · intro p _ hp
    rw [hlv]
    exact hA.lv p hp
  · rw [hblk]
    exact tbl_keep hf1 (by have := hA.oF.1; unfold NoWrap szOf at this; exact this) (fun _ _ _ h => h) hA.rows
  · exact (hA.frame.trans hf1).mono fun a ha => ha.elim id False.elim
  · exact ⟨exit_saved hm1 rfl hBm' x2 (popsW hA.cf) (keep_cs hA.cs), hk.trans hk1, hm1.df.trans hA.cf.df⟩

end

end

end X86.Pilot.EqTab
