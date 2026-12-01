module

public import X86.Pilot.AHxArWalks
public import X86.Pilot.AHxAlC
public import X86.Pilot.ApplyHintOom

/-!
# `cpu::execute::apply_hint`, arms 1 to 4: the tail jump to `alloc`

`tail343`: from 343 (`.L_19`) with the caller's words in the frame, `w343` pops them and jumps to `alloc`; given its
precondition at the machine of the jump, the arm returns with `alloc`'s postcondition there (`∃ t`), the callee-saved
registers the entry's.
-/

namespace X86.Pilot.AHxAr

open X86 X86.Sym X86.Code.F.Execute_apply_hint_73260f48 X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.ApplyHint
  X86.Pilot.ExecScalarsMemSpec X86.Cfg

@[expose] public section

/-- `cpu::execute::alloc`. -/
def allocL : Label := "_RNvNtNtCs6aX68PUoJQI_19stable_lean_vm_core3cpu7execute5alloc"

variable [AllocModel] [XHostV]

/-- The machine of the jump to `alloc`: the arguments the arm left in `d`, RSP and DF the entry's, memory `d`'s. -/
structure At (m : MachineData) (d t : MachineData) : Prop where
  rdi : reg t .rdi = reg d .rdi
  rsi : reg t .rsi = reg d .rsi
  rdx : reg t .rdx = reg d .rdx
  rcx : reg t .rcx = reg d .rcx
  r8 : reg t .r8 = reg d .r8
  r9 : reg t .r9 = reg d .r9
  rsp : rspOf t = rspOf m
  df : t.df = m.df
  so : SameOutside d.dmem t.dmem fun _ => False
  kp : Kept d.dmem t.dmem

theorem tail343 {k : Nat} (hp : Placed code k) (halloc : Spec (Labels.label allocL) AHxAl.Pre AHxAl.Post)
    {m : MachineData} (hs : Stk 224 m) {st : MachineState} (hpc : st.pc = Host.addrOf (k + 343))
    (hsp : rspOf st.data = R 208 m + BitVec.ofNat 64 8) (hcf : CallFrame m (R 208 m) (ApplyHint.ws m) st.data)
    (hP : ∀ t, At m st.data t → AHxAl.Pre t) :
    Eventually (stepX) (fun s => s.pc = retOf m ∧ rspOf s.data = rspOf m + 8#64 ∧
      (∃ t, At m st.data t ∧ AHxAl.Post t s.data) ∧ Regs m s.data) st := by
  obtain ⟨fM0, fN⟩ := frame_ok hs
  have fM : Mapped st.data.dmem (R 208 m) 216 := fM0.of_kept hcf.kept
  let E := Env.ofMachine st.data [(R 208 m, 216)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨fM, fN⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E S343 st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hsp.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
  ok_split w343_ok with sp1 pop1 kp1 ww1 rg1
  walk_open hp w343 hwf hpc hm [] [] as st1 hm1 hc1 hpc1
  have hf1 : SameOutside st.data.dmem st1.data.dmem (fun _ => False) :=
    (hm1.sameOutside_within hwf ww1).mono fun q ⟨p, hp, _⟩ => by simp at hp
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hsp1 : rspOf st1.data = rspOf m := (hm1.regs .rsp _ sp1).trans ((eval_ptr rfl 208).trans (r_add 208 m))
  obtain ⟨hpops, hkeep⟩ := exit_regs hcf
  have hcs : ∀ r, calleeSaved r = true → reg st1.data r = reg m r := exit_saved hm1 rfl fM pop1 hpops hkeep
  have hA : At m st.data st1.data := ⟨reg_all hm1 kp1 (q := .rdi) (by simp), reg_all hm1 kp1 (q := .rsi) (by simp),
    reg_all hm1 kp1 (q := .rdx) (by simp), reg_all hm1 kp1 (q := .rcx) (by simp),
    reg_all hm1 kp1 (q := .r8) (by simp), reg_all hm1 kp1 (q := .r9) (by simp), hsp1, hm1.df.trans hcf.df, hf1, hk1⟩
  have hret : word st1.data.dmem (rspOf m) = word m.dmem (rspOf m) := by
    rw [hf1.word fun _ _ h => h]
    have := hcf.word_at (o := 208) (v := word m.dmem (rspOf m)) (by simp [ApplyHint.ws])
    rwa [r_add 208 m] at this
  refine (AHx.tail_spec halloc hpc1 (hP _ hA)).mono fun s ⟨h1, h2, h3⟩ => ⟨?_, by rw [h2, hsp1], ⟨_, hA, h3⟩,
    fun r hr => (h3.2.2.2.1 r hr).trans (hcs r hr), h3.2.2.2.2.trans hA.df⟩
  rw [h1]
  show Int64.ofBitVec (word st1.data.dmem (rspOf st1.data)) = Int64.ofBitVec (word m.dmem (rspOf m))
  rw [hsp1, hret]

end

end X86.Pilot.AHxAr
