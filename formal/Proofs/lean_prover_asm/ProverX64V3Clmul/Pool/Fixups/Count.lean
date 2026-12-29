module

public import ProverX64V3Clmul.Pool.Fixups.Common
public import ProverX64V3Clmul.Pool.Fixups.ExecFix

/-!
# A fixup's count (x86-64)

`cnt_spec`: from `L32` (directive `277`), with the count's address in RDI and the delta in the
frame's `u32` at `12`, the trampoline adds the delta to the count (`rmw32`, a `u32`
read-modify-write), steps R8 past the fixup (12 bytes), and goes on to the next fixup (`L12`,
directive `94`) unless R8 reaches the fixups' end (the frame's word at `144`), when it goes to the
segment's end (`L33`, directive `284`); the other registers kept.
-/

namespace ProverX64V3Clmul.Pool.Fixups

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Pool
open ProverX64V3Clmul.Execute.ExecuteRunClosure02
open ProverAsm.Runtime (WordAt wordOf rmw32 get?_rmw32 u32Byte EnvIn walk_thenIn)

public section

variable [Host] {k : Nat} {Rd Wr : BitVec 64 → Prop}

/-- The registers the count's update keeps. -/
@[expose] def cntKept : List Reg64 := [.rax, .rbx, .rcx, .rsi, .rbp, .r9, .r10, .r11, .r12, .r13, .r14, .r15]

/-- **A fixup's count** (`L32`): the delta (the frame's `u32` at `12`) added to the `u32` at RDI,
R8 past the fixup, the direction flag kept, then `L12` unless R8 is the fixups' end (the frame's word at `144`), else
`L33`. -/
theorem cnt_spec (hp : Placed code k) {m : MachineData} {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + 277)) (hrsp : rspOf st.data = stackBelow m 200)
    (hf : Mapped st.data.dmem (stackBelow m 208) 216) (hnf : NoWrap (stackBelow m 208) 216)
    (hfr : FrameIn Rd Wr m)
    {a : BitVec 64} {δ e : Nat} (hrw : ∀ i < 4, Rd (a + BitVec.ofNat 64 i) ∧ Wr (a + BitVec.ofNat 64 i))
    (hrdi : reg st.data .rdi = a)
    (hδ : WordAt st.data.dmem (stackBelow m 208 + BitVec.ofNat 64 20) 4 δ)
    (he : WordAt st.data.dmem (stackBelow m 208 + BitVec.ofNat 64 152) 8 e)
    (ha : Mapped st.data.dmem a 4) (haw : NoWrap a 4) (hap : Apart (stackBelow m 208) 216 a 4) :
    Eventually (step1Acc Rd Wr Host.exe) (fun st' ↦
      (∀ q, st'.data.dmem.get? q = (rmw32 a δ st.data.dmem).get? q) ∧
      reg st'.data .r8 = reg st.data .r8 + 12#64 ∧ rspOf st'.data = rspOf st.data ∧
      (∀ r ∈ cntKept, reg st'.data r = reg st.data r) ∧ st'.data.df = st.data.df ∧
      st'.pc = if reg st.data .r8 + 12#64 = BitVec.ofNat 64 e then Host.addrOf (k + 284)
        else Host.addrOf (k + 94)) st := by
  let env := fenv m st.data [(a, 4)] []
  have hwf : env.WFRo := fenv_wf hf hnf (by simpa using ⟨ha, haw, hap⟩) (.inl (by simp))
  have hin : EnvIn Rd Wr env := fenv_inRw hfr hrw
  have hb1 : env.base 1 = a := fenv_base (r := 0) rfl
  have hm : Match env cntS st.data :=
    match_ofMachine_ro (ro := []) ⟨rfl, rfl, trivial⟩
      ⟨fenv_rsp hrsp, fenv_ptr (r := 0) rfl (by show reg st.data .rdi = _; simp [hrdi]),
        trivial⟩ trivial trivial trivial
  have hδe : env.load 0 20 4 = BitVec.ofNat 64 δ := frame_word hδ
  have hee : env.load 0 152 8 = BitVec.ofNat 64 e := frame_word he
  have hce : env.load 1 0 4 = BitVec.ofNat 64 (wordOf st.data.dmem a 4) :=
    load_eval (r := 1) (off := 0) ⟨by show Mapped st.data.dmem _ 4; rw [hb1]; simpa using ha,
      by show wordOf st.data.dmem _ 4 = _; rw [hb1]; simp⟩
  obtain ⟨hr8, hrsp', hkeep, hmem⟩ := wCnt_S
  -- Both leaves: memory, R8 and the kept registers.
  have post : ∀ st' : MachineState, Match env wCnt.S0 st'.data →
      (∀ q, st'.data.dmem.get? q = (rmw32 a δ st.data.dmem).get? q) ∧
      reg st'.data .r8 = reg st.data .r8 + 12#64 ∧ rspOf st'.data = rspOf st.data ∧
      (∀ r ∈ cntKept, reg st'.data r = reg st.data r) ∧ st'.data.df = st.data.df :=
      fun st' hm' ↦ by
    refine ⟨fun q ↦ ?_, (hm'.regs .r8 _ hr8).trans ?_, ?_, fun r hr ↦ ?_, hm'.df⟩
    · rw [get?_rmw32]
      by_cases hq : InRange a 4 q
      · rw [ite_eq_left hq]
        have hq' : a + BitVec.ofNat 64 (q - a).toNat = q := by
          rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
        have hq4 : (q - a).toNat < 4 := hq
        have hr1 : env.regions[1]? = some (a, 4) := rfl
        rw [← hq', hm'.mem 1 a 4 hr1 _ hq4, hmem]
        simp only [memByte, findWrite, Nat.zero_le, hq4, Nat.zero_add, true_and, ite_true,
          Nat.sub_zero, Sym.eval]
        rw [hδe, hce, byteOf_add32 _ _ hq4, hq']
      · rw [ite_eq_right hq]
        by_cases hs : InRange (stackBelow m 208) 216 q
        · have hq' : stackBelow m 208 + BitVec.ofNat 64 (q - stackBelow m 208).toNat = q := by
            rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
          have hr0 : env.regions[0]? = some (stackBelow m 208, 216) := rfl
          rw [← hq', hm'.mem 0 _ 216 hr0 _ hs, hmem]
          simp [memByte, findWrite]
          rfl
        · refine hm'.outside q fun r b n hrn ↦ ?_
          rcases r with _ | _ | r
          · cases hrn; rw [← inRange_iff hnf]; exact hs
          · cases hrn; rw [← inRange_iff haw]; exact hq
          · simp [env, Env.ofMachine] at hrn
    · simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
      rw [BitVec.add_comm]; rfl
    · exact (hm'.regs .rsp _ hrsp').trans (hm.regs .rsp _ rfl).symm
    · exact reg_of_keepsAll (fun r v h ↦ hm'.regs r v h) hkeep hr
  have hcond : CmpOp.apply .eq .W64 ((Sym.bin .add .W64 (.lit 12) (.reg .r8)).eval env)
      ((Sym.load 0 152 8).eval env) = decide (reg st.data .r8 + 12#64 = BitVec.ofNat 64 e) := by
    simp only [Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64, hee]
    rw [BitVec.add_comm]
    rfl
  refine walk_thenIn hp wCnt hwf hin (by simp [AllOf, Stop.RetOk]) hpc hm
    ⟨fun st' h ↦ ?_, fun st' h ↦ ?_, trivial⟩
  · obtain ⟨hm', hc, hpc'⟩ := h
    obtain ⟨h1, h2, h3, h4, h5⟩ := post st' hm'
    refine .done _ ⟨h1, h2, h3, h4, h5, ?_⟩
    simp only [CondsOk, AllOf, SBool.eval, hcond, and_true, Bool.not_eq_eq_eq_not, Bool.not_true,
      decide_eq_false_iff_not] at hc
    rw [ite_eq_right hc]
    exact hpc'
  · obtain ⟨hm', hc, hpc'⟩ := h
    obtain ⟨h1, h2, h3, h4, h5⟩ := post st' hm'
    refine .done _ ⟨h1, h2, h3, h4, h5, ?_⟩
    simp only [CondsOk, AllOf, SBool.eval, hcond, and_true, Bool.not_eq_eq_eq_not, Bool.not_false,
      decide_eq_true_eq] at hc
    rw [ite_eq_left hc]
    exact hpc'

end

end ProverX64V3Clmul.Pool.Fixups
