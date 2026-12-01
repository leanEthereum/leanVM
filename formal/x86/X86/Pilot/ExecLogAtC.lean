module

public import X86.Pilot.ExecLogAtKit

/-!
# `cpu::execute::log_at`: the `Err` exits

`tailD`: back from `fault`, its box written into the result (`ErrOut`), the return. `exitB`: the same exit for
`k_word_at`'s box.
-/

namespace X86.Pilot.ExecLogAt

open X86.Sym X86.Code.F.Execute_log_at_8d4fe02a X86.Alloc X86.AllocModel X86.Pilot.MallocKit

@[expose] public section

theorem wordN_eq {d : DataMem} {a : BitVec 64} {n : Nat} {x : BitVec 64}
    (h : Mem.loadInt d a n = some (x.toNat : Int)) : wordN d a n = x := by
  unfold wordN
  rw [h, Option.getD_some]
  apply BitVec.eq_of_toNat_eq
  simp

theorem trunc32_small {K : Nat} (h : K < 2 ^ 32) : UnOp.apply .trunc .W32 (BitVec.ofNat 64 K) = BitVec.ofNat 64 K := by
  apply BitVec.eq_of_toNat_eq
  simp only [UnOp.apply, ext, low, BitVec.toNat_setWidth, Width.bits, BitVec.toNat_ofNat]
  omega_only [h]

section
variable [XHostV] [AllocModel]

/-- An `Err` return from `d`: the tag word 1 and the box `b` in the result, nothing else changed. -/
def ErrOut (m d : MachineData) (b : BitVec 64) (st' : MachineState) : Prop :=
  st'.pc = retOf m ∧ rspOf st'.data = rspOf m + 8#64 ∧ wordN st'.data.dmem (outOf m) 4 = 1 ∧
    word st'.data.dmem (outOf m + BitVec.ofNat 64 8) = b ∧
    SameOutside d.dmem st'.data.dmem (InRange (outOf m) 16) ∧ Kept d.dmem st'.data.dmem ∧
    (∀ r, calleeSaved r = true → reg st'.data r = reg m r) ∧ st'.data.df = m.df

/-- The frame's and the result's places. -/
theorem places {m : MachineData} (hpre : Pre m) :
    NoWrap (R 112 m) 136 ∧ Apart (R 112 m) 136 (outOf m) 16 ∧ Apart (R 112 m) 136 base size := by
  have h1 := (frame_ok hpre (Kept.refl _) (o := 0) (n := 136) (by decide) (by decide)).2
  have h2 := frame_apart hpre hpre.oW.symm (o := 0) (n := 136) (by decide) (by decide)
  have h3 := frame_apart hpre hpre.wG (o := 0) (n := 136) (by decide) (by decide)
  rw [BitVec.add_zero] at h1 h2 h3
  exact ⟨h1, h2, h3⟩

/-- The walks' environment: the frame and the result. -/
theorem env_wf {m : MachineData} (hpre : Pre m) {d : DataMem} (hFm : Mapped d (R 112 m) 136)
    (hOm : Mapped d (outOf m) 16) {e : MachineData} (he : e.dmem = d) {v : Nat → BitVec 64} {r : BitVec 64} :
    (Env.ofMachine e [(R 112 m, 136), (outOf m, 16)] v r).WF := by
  obtain ⟨hFn, hFO, -⟩ := places hpre
  subst he
  exact Env.wf_of ⟨⟨hFm, hFn⟩, ⟨hOm, hpre.oNw⟩, trivial⟩
    (.cons (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact hFO)
      (.cons (fun _ hx => absurd hx List.not_mem_nil) .nil))

/-- **Back from `fault`**: the box written into the result, the return. -/
theorem tailD {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + 40)) (hsp : rspOf st.data = R 112 m + BitVec.ofNat 64 8)
    (hbx : reg st.data .rbx = outOf m) (hbp : reg st.data .rbp = reg m .rbp)
    (hw : WordsAt st.data.dmem (R 112 m) (ws m)) (hdf : st.data.df = m.df)
    (hFm : Mapped st.data.dmem (R 112 m) 136) (hOm : Mapped st.data.dmem (outOf m) 16) :
    Eventually stepX (ErrOut m st.data (reg st.data .rax)) st := by
  let E := Env.ofMachine st.data [(R 112 m, 136), (outOf m, 16)] (fun _ => 0) 0
  have hwf : E.WF := env_wf hpre hFm hOm rfl
  have hm : Match E SB st.data := match_ofMachine ⟨rfl, rfl, trivial⟩
    ⟨hsp.trans (eval_ptr rfl 8).symm, hbx.trans (ptr0 rfl).symm, trivial⟩ trivial trivial trivial
  ok_split wD_ok with hsp3 hpop3 hax3 h03 h83 hww3 hr3
  obtain ⟨hpops, hkeep⟩ := exit_regs hw hbp
  refine walk_then hp wD hwf (by walk_ret) hpc hm ⟨fun st3 ⟨hm3, _, hpc3⟩ => .done _ ?_, trivial⟩
  have hf3 : SameOutside st.data.dmem st3.data.dmem (InRange (outOf m) 16) := by
    have h := hm3.sameOutside_range hwf hww3 (r := 1) (sz := 16) (lo := 0) (hi := 16) rfl hpre.oNw (by decide)
    simp only [BitVec.add_zero, Nat.sub_zero] at h
    exact h
  have hw0 : wordN st3.data.dmem (outOf m) 4 = 1 := by
    have h := (hm3.loadSym hwf (r := 1) (o := 0) (n := 4) rfl (by decide) (by decide)).1
    rw [h03, BitVec.add_zero] at h
    exact wordN_eq h
  have hw8 : word st3.data.dmem (outOf m + BitVec.ofNat 64 8) = reg st.data .rax := by
    rw [hm3.word hwf (r := 1) (o := 8) (by rw [hr3]; rfl) rfl (by decide), h83]
    rfl
  exact ⟨exit_ret (r := 0) rfl hFm (o := 112) (by decide) (hw (112, word m.dmem (rspOf m)) (by simp [ws])) hpc3,
    exit_rsp hm3 rfl hsp3 (k := 120) (by rw [← r_add 112 m, BitVec.add_assoc, ← BitVec.ofNat_add]),
    hw0, hw8, hf3, hm3.kept hwf, exit_saved hm3 rfl hFm hpop3 hpops hkeep, hm3.df.trans hdf⟩

end

end

end X86.Pilot.ExecLogAt
