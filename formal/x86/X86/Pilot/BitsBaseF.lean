module

public import X86.Pilot.BitsBaseKit

/-!
# `cpu::execute::bits_base`: back from `fault`

`tailF`: the box written into the result, the return. `len_lt`, `off_lt`: the stack arguments are `u32`s.
-/

namespace X86.Pilot.BitsBase

open X86.Sym X86.Code.F.Execute_bits_base_be8da4c4 X86.Alloc X86.AllocModel X86.Pilot.MallocKit

@[expose] public section

section
variable [XHostV] [AllocModel]

theorem len_lt {m : MachineData} (hpre : Pre m) : lenOf m < 2 ^ 32 := by
  have h := (frame_ok hpre.sp hpre.wNw hpre.wMap (o := 112 + 16) (n := 4) (by decide) (by decide)).1
  rw [rtop] at h
  exact wordN4_lt h

theorem off_lt {m : MachineData} (hpre : Pre m) : offOf m < 2 ^ 32 := by
  have h := (frame_ok hpre.sp hpre.wNw hpre.wMap (o := 112 + 8) (n := 4) (by decide) (by decide)).1
  rw [rtop] at h
  exact wordN4_lt h

/-- **Back from `fault`**: the box written into the result, the return. -/
theorem tailF {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + 36)) (hsp : rspOf st.data = R 112 m + BitVec.ofNat 64 24)
    (hbx : reg st.data .rbx = outOf m) (hw : WordsAt st.data.dmem (R 112 m) (ws m)) (hks : KS m st.data)
    (hdf : st.data.df = m.df) (hFm : Mapped st.data.dmem (R 112 m) 152) (hOm : Mapped st.data.dmem (outOf m) 16) :
    Eventually stepX (fun st' => st'.pc = retOf m ∧ rspOf st'.data = rspOf m + 8#64 ∧
      wordN st'.data.dmem (outOf m) 4 = 1 ∧ word st'.data.dmem (outOf m + BitVec.ofNat 64 8) = reg st.data .rax ∧
      SameOutside st.data.dmem st'.data.dmem (InRange (outOf m) 16) ∧ Kept st.data.dmem st'.data.dmem ∧
      (∀ r, calleeSaved r = true → reg st'.data r = reg m r) ∧ st'.data.df = m.df) st := by
  let E := Env.ofMachine st.data [(R 112 m, 152), (outOf m, 16)] (fun _ => 0) 0
  have hwf : E.WF := env_wf hpre hFm hOm rfl
  have hm : Match E ST st.data := match_ofMachine ⟨rfl, rfl, trivial⟩
    ⟨hsp.trans (eval_ptr rfl 24).symm, hbx.trans (ptr0 rfl).symm, trivial⟩ trivial trivial trivial
  ok_split wF_ok with hsp3 hpop3 h03 h83 hww3 hr3
  refine walk_then hp wF hwf (by walk_ret) hpc hm ⟨fun st3 ⟨hm3, _, hpc3⟩ => .done _ ?_, trivial⟩
  have hf3 : SameOutside st.data.dmem st3.data.dmem (InRange (outOf m) 16) := by
    have h := hm3.sameOutside_range hwf hww3 (r := 1) (sz := 16) (lo := 0) (hi := 16) rfl hpre.oNw (by decide)
    simp only [BitVec.add_zero, Nat.sub_zero] at h
    exact h
  have hw0 : wordN st3.data.dmem (outOf m) 4 = 1 := by
    have h := (hm3.loadSym hwf (r := 1) (o := 0) (n := 4) rfl (by decide) (by decide)).1
    rw [h03, BitVec.add_zero] at h
    exact ExecLogAt.wordN_eq h
  have hw8 : word st3.data.dmem (outOf m + BitVec.ofNat 64 8) = reg st.data .rax := by
    rw [hm3.word hwf (r := 1) (o := 8) (by rw [hr3]; rfl) rfl (by decide), h83]
    rfl
  exact ⟨exit_ret (r := 0) rfl hFm (o := 112) (by decide) (hw (112, word m.dmem (rspOf m)) (by simp [ws])) hpc3,
    exit_rsp hm3 rfl hsp3 (k := 120) (by rw [← r_add 112 m, BitVec.add_assoc, ← BitVec.ofNat_add]),
    hw0, hw8, hf3, hm3.kept hwf, exit_saved hm3 rfl hFm hpop3 (pops_ok hw) hks, hm3.df.trans hdf⟩

end

end

end X86.Pilot.BitsBase
