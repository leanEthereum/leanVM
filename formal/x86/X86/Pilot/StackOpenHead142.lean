module

public import X86.Pilot.StackOpenHeadPs2

/-!
# `stack_open::open`'s head: to the samples' loop (`H142`)

Walk `w142` (`xorl %ebx, %ebx`) writes no memory: `At142` is `At143 0`, no challenge drawn.
-/

namespace X86.Pilot.StackOpenHead

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Cfg
  X86.Pilot.StackOpenModel X86.Pilot.StackOpenDefs X86.Pilot.StackOpenCuts X86.Pilot.StackOpenPs
  X86.Pilot.StackOpenSpec X86.Pilot.StackOpenWalksA X86.Code.F.Stack_open_open

@[expose] public section

section
variable [XHost] [AllocModel]

/-- **To the samples' loop.** -/
theorem h142 {C : Callees} {K k : Nat} (hp : Placed code k) : H142 C K k := by
  intro m hpre st a
  obtain ⟨hB, hG, hS1, hS2, h0, h8⟩ := geo hpre
  obtain ⟨gM, gN, gA⟩ := stackPartE hpre (b := G m) (n := 5456) (by omega) (by omega)
  have hk := a.bd.cf.kept
  have hal := hpre.al
  have hGa : (G m).toNat % 16 = 0 := by omega
  let E := Env.ofMachine st.data [(G m, 5456)] (fun _ => 0) 0
  have hwf : E.WF := by env_with [⟨gM.of_kept hk, gN⟩] [hG, h0, h8]
  have hrsp : st.data.regs.get64 .rsp = G m + BitVec.ofNat 64 32 := a.bd.rsp.trans (bG hpre)
  have hm : Match E S142 st.data := by match_with using [S142] [hrsp] [hG, hal, h0, h8, hGa]
  walk_keep hp w142 hwf a.pc hm as st1 hm1 hc1 hpc1
  ok_split w142_ok with kp bx sp mm rg
  have hww : writesWithin w142.S0 [] = true := by simp only [writesWithin, mm, List.all_nil]
  have hd : st1.data.dmem = st.data.dmem :=
    dmem_ext fun q => (hm1.sameOutside_within hwf hww) q fun ⟨p, hp, _⟩ => by simp at hp
  have hsp : rspOf st1.data = rspOf st.data := by
    show st1.data.regs.get64 .rsp = _
    rw [reg_of hm1 sp]
    exact (eval_ptr rfl 32).trans hrsp.symm
  refine .done _ ⟨hpc1, Body.of_mem a.bd hd hsp hm1.df, by rw [hd]; exact a.cfg, by decide, (reg_of hm1 bx).trans rfl,
    (reg_all hm1 kp (q := .r14) (by simp)).trans a.r14, by rw [hd]; exact a.sep,
    by rw [hd]; exact a.clv, by rw [hd]; exact a.cont, by rw [hd]; exact a.fw⟩

end

end

end X86.Pilot.StackOpenHead
