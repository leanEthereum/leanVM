module

public import X86.Pilot.ADX4
public import X86.Pilot.ADXw
import all X86.Pilot.ADXw
public meta import X86.Code.F.Deferred_aggregate_deferred_claims
public meta import X86.Sym

/-!
# `aggregate_deferred_claims`'s exit: the weights' and the low `eq` table's frees (569 to 579)
-/

namespace X86.Pilot.ADX

open X86 X86.Model X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ADModel X86.Pilot.ADCallees X86.Pilot.ADDefs X86.Pilot.ADCuts X86.Pilot.SampleVecModel
open X86.Pilot.ADKit X86.Pilot.ADCallPre X86.Pilot.ADGrind X86.Pilot.ADLow X86.Pilot.ADHigh
open X86.Pilot.ADEntry X86.Pilot.ADXw X86.Code.F.Deferred_aggregate_deferred_claims

@[expose] public section

/-- A capacity's test against zero. -/
theorem cnd0 [Labels] (E : Env) {r o : Nat} {x : BitVec 64} (hx : E.load r o 8 = x) {b : Bool}
    (h : (SBool.cmp .eq .W64 (.load r o 8) (.lit 0)).eval E = b) : b = decide (x.toNat = 0) := by
  simp only [SBool.eval, Sym.eval, hx, eqN] at h
  rw [← h]
  rfl

/-- The callee-saved registers a walk keeps. -/
theorem cs_keep [Labels] {E : Env} {S : SState} {d : MachineData} (hm : Match E S d)
    (h : ([Reg64.rax, .rbx, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15].all
      fun q => S.reg q == some (.reg q)) = true) : ∀ r, calleeSaved r = true → d.regs.get64 r = E.regs r := by
  intro r hr
  cases r <;> first | exact absurd hr (by decide) | exact reg_all hm h (by simp)

section
variable [XHost] [AllocModel] {K Kc D : Nat} {m : MachineData}

/-- **A walk to the next free that writes nothing** (573 to 574, 578 to 579, ...). -/
theorem xf_walk {k n j j' : Nat} {hs : List (BitVec 64)} {EX : List (BitVec 64 × Nat)} {st : MachineState}
    (hpre : Pre K Kc m) (hA : XF k K m n j hs EX st) {st1 : MachineState} (hd : st1.data.dmem = st.data.dmem)
    (hdf : st1.data.df = st.data.df)
    (hsp : st1.data.regs.get64 .rsp = R0 m + BitVec.ofNat 64 8)
    (hbp : st1.data.regs.get64 .rbp = st.data.regs.get64 .rbp)
    (h14 : st1.data.regs.get64 .r14 = st.data.regs.get64 .r14)
    (hpc : st1.pc = Host.addrOf (k + j')) : XF k K m n j' hs EX st1 :=
  xf_same hpre hA hd hdf (hsp.trans (r0_8 m)) hbp h14 hpc

/-- **The weights' free** (569 to 573, or 574 when empty). -/
theorem step569 {k : Nat} (hp : Placed code k) (hc : Calls Kc D) (hpre : Pre K Kc m) {n : Nat}
    {hs : List (BitVec 64)} {EX : List (BitVec 64 × Nat)} {st : MachineState}
    (hA : XF k K m n 569 (fa m 80 :: hs) EX st) :
    Eventually stepX (fun st' => XF k K m n 574 hs EX st' ∨ XF k K m n 573 hs EX st') st := by
  have hR := r0_map hpre hA.bd.ko
  let E := Env.ofMachine st.data [(R0 m, 1032)] (fun _ => 0) (Host.addrOf (k + 573)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨hR, trivial⟩ (List.pairwise_singleton _ _)
  have hrsp : rspOf st.data = R0 m + BitVec.ofNat 64 8 := hA.bd.rsp.trans (r0_8 m).symm
  have hm : Match E X569 st.data := by match_with using [X569] [hrsp] []
  ok_split x569_ok with k0 sp0 m0 rg0 k1 di1 sp1 ra1 ww1 rg1
  have hcap : E.load 0 88 8 = word st.data.dmem (fa m 80) := by
    rw [load_eq (r := 0) rfl hR.1 (by decide), r0_fa m (o := 80) rfl]
  have hptr : E.load 0 96 8 = ptrAt st.data.dmem (fa m 80) := by
    rw [load_eq (r := 0) rfl hR.1 (by decide), r0_fa m (o := 88) rfl]; unfold ptrAt; rw [fa_off]
  refine walk_then hp x569 hwf (by walk_ret) hA.pc hm ⟨fun st1 ⟨hm1, hc1, hpc1⟩ => ?_,
    fun st1 ⟨hm1, hc1, hpc1⟩ => ?_, trivial⟩
  · have hd : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf m0
    exact .done _ (.inl (xf_drop (xf_walk hpre hA hd hm1.df ((reg_of hm1 sp0).trans (eval_ptr rfl 8))
      (reg_all hm1 k0 (by simp)) (reg_all hm1 k0 (by simp)) hpc1)))
  · have hc0 : capAt st.data.dmem (fa m 80) ≠ 0 := by
      have := cnd0 E hcap hc1.1
      unfold capAt; intro h; rw [h] at this; simp at this
    have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
    have hf1 : SameOutside st.data.dmem st1.data.dmem (InLim m [(0, 0, 8)]) :=
      frR hm1 hwf ww1 (r := 0) rfl (by decide)
    have hsp1 : rspOf st1.data = R0 m := (reg_of hm1 sp1).trans (ptr0 rfl)
    have hdi1 : reg st1.data .rdi = ptrAt st.data.dmem (fa m 80) := (reg_of hm1 di1).trans hptr
    exact call_leaf hpc1 hc.fr (xf_pre hpre hA hc0 hf1 hk1 hm1.df hsp1 hdi1) fun st2 hpc2 hsp2 hq =>
      .done _ (.inr (xf_free hpre hA hc0 hf1 hk1 hm1.df hsp1 hdi1 (cs_keep hm1 k1) hpc2 hsp2 hq))

end

end

end X86.Pilot.ADX
