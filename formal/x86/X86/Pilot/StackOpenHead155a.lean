module

public import X86.Pilot.StackOpenHead155Kit

/-!
# `stack_open::open`'s head: to the turns' loop (`h155a`)

Walk `w155` writes no memory: RDX frame 3336, RCX 0, RBX frame 688, R14 frame 192; `At155` is `At159 0`.
-/

namespace X86.Pilot.StackOpenHead

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Cfg
  X86.Pilot.StackOpenModel X86.Pilot.StackOpenDefs X86.Pilot.StackOpenCuts X86.Pilot.StackOpenPs
  X86.Pilot.StackOpenSpec X86.Pilot.StackOpenWalksA X86.Code.F.Stack_open_open

@[expose] public section

section
variable [XHost] [AllocModel]

/-- **To the turns' loop.** -/
theorem h155a {C : Callees} {K k : Nat} (hp : Placed code k) : H155a C K k := by
  intro m hpre st a
  obtain ⟨hB, hG, hS1, hS2, h0, h8⟩ := geo hpre
  obtain ⟨gM, gN, gA⟩ := stackPartE hpre (b := G m) (n := 5456) (by omega) (by omega)
  have hk := a.bd.cf.kept
  have hal := hpre.al
  have hGa : (G m).toNat % 16 = 0 := by omega
  let E := Env.ofMachine st.data [(G m, 5456)] (fun _ => 0) 0
  have hwf : E.WF := by env_with [⟨gM.of_kept hk, gN⟩] [hG, h0, h8]
  have hrsp : st.data.regs.get64 .rsp = G m + BitVec.ofNat 64 32 := a.bd.rsp.trans (bG hpre)
  have hm : Match E S155 st.data := by match_with using [S155] [hrsp] [hG, hal, h0, h8, hGa]
  walk_keep hp w155 hwf a.pc hm as st1 hm1 hc1 hpc1
  ok_split w155_ok with kp bx cx dx sp r14 mm rg
  have hww : writesWithin w155.S0 [] = true := by simp only [writesWithin, mm, List.all_nil]
  have hd : st1.data.dmem = st.data.dmem :=
    dmem_ext fun q => (hm1.sameOutside_within hwf hww) q fun ⟨p, hp, _⟩ => by simp at hp
  have hsp : rspOf st1.data = rspOf st.data := by
    show st1.data.regs.get64 .rsp = _
    rw [reg_of hm1 sp]
    exact (eval_ptr rfl 32).trans hrsp.symm
  refine .done _ ⟨hpc1, ⟨Body.of_mem a.bd hd hsp hm1.df, by rw [hd]; exact a.cfg, by rw [hd]; exact a.clv,
    by rw [hd]; exact a.sep, by rw [hd], ?_, ?_, by rw [hd]; exact a.cont, by rw [hd]; exact a.fw⟩, by decide,
    (reg_of hm1 cx).trans rfl, ?_, by rw [hd]; rfl⟩
  · show st1.data.regs.get64 .rbx = _
    rw [reg_of hm1 bx]
    exact (eval_ptr rfl 720).trans (aG hpre 688).symm
  · show st1.data.regs.get64 .r14 = _
    rw [reg_of hm1 r14]
    exact (eval_ptr rfl 224).trans (aG hpre 192).symm
  · show st1.data.regs.get64 .rdx = _
    rw [reg_of hm1 dx]
    exact (eval_ptr rfl 3368).trans (aG hpre 3336).symm

end

end

end X86.Pilot.StackOpenHead
