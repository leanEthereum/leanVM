module

public import X86.Pilot.StackOpenBasis353Defs
public import X86.Pilot.StackOpenBasis353Model
public import X86.Pilot.StackOpenBasis331
public import X86.Pilot.StackOpenWalksK
public import X86.Pilot.StackOpenBasisBase

/-!
# `stack_open::open`'s basis: into the search and its patterns (`h373`, `h380`)

Walks `StackOpenWalksK.w373` (RBP the next slot, RDI `c + 1`, R14 the count `L` from frame 344, R13 `1048 L`, RAX the
patterns' end, RCX the first) and `w380` (the end: `At415`; else R15 the pattern, RCX 32). Neither writes memory:
`FixB.of_mem`, `Fix353.of_mem`.
-/

namespace X86.Pilot.StackOpenBasis

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Cfg
  X86.Pilot.StackOpenModel X86.Pilot.StackOpenDefs X86.Pilot.StackOpenCuts X86.Pilot.StackOpenPs
  X86.Pilot.StackOpenSpec X86.Pilot.StackOpenWalksK X86.Code.F.Stack_open_open X86.Pilot.StackOpenHead

@[expose] public section

theorem addPattern_len_le (ps : List Pattern) (c : Nat) (pi : List V) :
    (addPattern ps c pi).length ≤ ps.length + 1 := by
  unfold addPattern; split <;> simp

theorem patsTo_len_le (cl : List Claim) (c : Nat) : (patsTo cl c).length ≤ c := by
  induction c with
  | zero => simp [patsTo_zero]
  | succ c ih => rw [patsTo_succ]; have := addPattern_len_le (patsTo cl c) c (eqPart (cl.getD c ⟨0, []⟩).point
      (cl.getD c ⟨0, []⟩).offset 0 6); omega

section
variable [XHost] [AllocModel]

/-- **`FixB` through a step that changes no memory, RSP or DF.** -/
theorem FixB.of_mem {C : Callees} {K : Nat} {m : MachineData} {lam : V} {phi : List V} {st st' : MachineState}
    (h : FixB C K m lam phi st) (hd : st'.data.dmem = st.data.dmem) (hsp : rspOf st'.data = rspOf st.data)
    (hdf : st'.data.df = st.data.df) : FixB C K m lam phi st' :=
  ⟨Body.of_mem h.bd hd hsp hdf, by rw [hd]; exact h.cfg, by rw [hd]; exact h.clv, by rw [hd]; exact h.sep,
    by rw [hd]; exact h.ws, by rw [hd]; exact h.phiAt, by rw [hd]; exact h.w624, by rw [hd]; exact h.lams,
    by rw [hd]; exact h.lamO, by rw [hd]; exact h.w136, by rw [hd]; exact h.cont⟩

/-- **`Fix353` through a step that changes no memory, RSP or DF.** -/
theorem Fix353.of_mem {C : Callees} {K : Nat} {m : MachineData} {lam : V} {phi : List V} {c : Nat}
    {st st' : MachineState} (h : Fix353 C K m lam phi c st) (hd : st'.data.dmem = st.data.dmem)
    (hsp : rspOf st'.data = rspOf st.data) (hdf : st'.data.df = st.data.df) : Fix353 C K m lam phi c st' :=
  ⟨h.fx.of_mem hd hsp hdf, h.lt, by rw [hd]; exact h.w8, by rw [hd]; exact h.w96, by rw [hd]; exact h.own,
    h.base.elim fun sb hb => ⟨sb, hb.of_mem hd⟩⟩

/-- The patterns' count before claim `c`, at frame 344. -/
theorem w344 {C : Callees} {K : Nat} {m : MachineData} {c : Nat} (hpre : Pre C K m) {d : DataMem}
    (ht : TermsAt d (at' (B m) 304) (tAt m c 0)) (hc : c < clN m + 1) :
    word d (at' (B m) 344) = BitVec.ofNat 64 (patL m c) := by
  have np := ht.np
  unfold lenAt at np
  rw [at2, atAdd] at np
  have hcl := nt_le hpre
  have hL := patsTo_len_le (claimsOf m) c
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold patL; omega)]
  exact np

omit [XHost] [AllocModel] in
/-- Two places of the patterns' block are equal only at one index. -/
theorem at_inj {P : BitVec 64} {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : (at' P a).toNat = (at' P b).toNat) :
    a = b := by
  have e := BitVec.eq_of_toNat_eq h
  simp only [at'] at e
  have h1 := congrArg BitVec.toNat ((BitVec.add_right_inj P).mp e)
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h1
  exact h1

/-- **Into the search.** -/
theorem h373 {C : Callees} {K k : Nat} (hp : Placed code k) : H373 C K k := by
  intro m hpre lam phi c st a
  have fx := a.f.fx
  obtain ⟨hB, hG, hS1, hS2, h0, h8⟩ := geo hpre
  obtain ⟨gM, gN, -⟩ := stackPartE hpre (b := G m) (n := 5456) (by omega) (by omega)
  have hk := fx.bd.cf.kept
  have hal := hpre.al
  have hGa : (G m).toNat % 16 = 0 := by omega
  let E := Env.ofMachine st.data [(G m, 5456)] (fun _ => 0) 0
  have hwf : E.WF := by env_with [⟨gM.of_kept hk, gN⟩] [hG, h0, h8]
  have hrsp : st.data.regs.get64 .rsp = G m + BitVec.ofNat 64 32 := fx.bd.rsp.trans (bG hpre)
  have hm : Match E SF st.data := by match_with using [SF] [hrsp] [hG, hal, h0, h8, hGa]
  walk_keep hp w373 hwf a.pc hm as st1 hm1 hc1 hpc1
  ok_split w373_ok with kp ax cx di sp bp r13 r14 mm rg
  have hww : writesWithin w373.S0 [] = true := by simp only [writesWithin, mm, List.all_nil]
  have hd : st1.data.dmem = st.data.dmem :=
    dmem_ext fun q => (hm1.sameOutside_within hwf hww) q fun ⟨p, hp, _⟩ => by simp at hp
  have hsp : rspOf st1.data = rspOf st.data := by
    show st1.data.regs.get64 .rsp = _
    rw [reg_of hm1 sp]
    exact (eval_ptr rfl 32).trans hrsp.symm
  have hcl := a.f.lt
  have hL : E.load 0 376 8 = BitVec.ofNat 64 (patL m c) := by
    rw [load_eq rfl (gM.of_kept hk) (by decide), show G m + BitVec.ofNat 64 376 = at' (B m) 344 from
      (aG hpre 344).symm]
    exact w344 hpre a.terms hcl
  have e12 : E.regs .r12 = word st.data.dmem (at' (B m) 336) := a.r12
  have eP : word st1.data.dmem (at' (B m) 336) = word st.data.dmem (at' (B m) 336) := by rw [hd]
  refine .done _ ⟨hpc1, a.f.of_mem hd hsp hm1.df, by rw [hd]; exact a.terms, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    by rw [hd]; exact a.pi, Nat.zero_le _, ?_, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  · exact (reg_all hm1 kp (q := .rbx) (by simp)).trans a.rbx
  · show st1.data.regs.get64 .rbp = _
    rw [reg_of hm1 bp, hd]
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
    rw [show E.regs .rbp = slotP m st.data.dmem c from a.rbp]
    simp only [slotP, at']
    rw [show 8 * (c + 1) = 8 * c + 8 by omega, BitVec.add_comm, BitVec.add_assoc, ← BitVec.ofNat_add]
  · exact (reg_all hm1 kp (q := .r12) (by simp)).trans (a.r12.trans eP.symm)
  · show st1.data.regs.get64 .rdi = _
    rw [reg_of hm1 di]
    simp only [Sym.eval]
    rw [show E.regs .rbx = BitVec.ofNat 64 c from a.rbx]
    exact addN _ _
  · show st1.data.regs.get64 .r14 = _
    rw [reg_of hm1 r14]
    exact hL
  · show st1.data.regs.get64 .r13 = _
    rw [reg_of hm1 r13]
    simp only [Sym.eval]
    rw [hL, mulN, Nat.mul_comm]
  · show st1.data.regs.get64 .rax = _
    rw [reg_of hm1 ax, eP]
    simp only [Sym.eval]
    rw [hL, mulN, e12, Nat.mul_comm]
    simp only [BinOp.apply, low_W64, ext_W64, at']
  · show st1.data.regs.get64 .rcx = _
    rw [reg_of hm1 cx, eP, Nat.mul_zero]
    simp only [Sym.eval, at']
    rw [e12, BitVec.add_zero]

/-- **A pattern of the search**: its elements' loop, or none left. -/
theorem h380 {C : Callees} {K k : Nat} (hp : Placed code k) : H380 C K k := by
  intro m hpre lam phi c j st a
  have fx := a.f.fx
  obtain ⟨hB, hG, hS1, hS2, h0, h8⟩ := geo hpre
  obtain ⟨gM, gN, -⟩ := stackPartE hpre (b := G m) (n := 5456) (by omega) (by omega)
  have hk := fx.bd.cf.kept
  have hal := hpre.al
  have hGa : (G m).toNat % 16 = 0 := by omega
  let E := Env.ofMachine st.data [(G m, 5456)] (fun _ => 0) 0
  have hwf : E.WF := by env_with [⟨gM.of_kept hk, gN⟩] [hG, h0, h8]
  have hrsp : st.data.regs.get64 .rsp = G m + BitVec.ofNat 64 32 := fx.bd.rsp.trans (bG hpre)
  have hm : Match E SF st.data := by match_with using [SF] [hrsp] [hG, hal, h0, h8, hGa]
  have hcl := nt_le hpre
  have hc := a.f.lt
  have hLc := patsTo_len_le (claimsOf m) c
  have hjL := a.jl
  have hL' : patL m c ≤ c := hLc
  have ecx : E.regs .rcx = at' (word st.data.dmem (at' (B m) 336)) (1048 * j) := a.rcx
  have eax : E.regs .rax = at' (word st.data.dmem (at' (B m) 336)) (1048 * patL m c) := a.rg.rax
  walk_keep hp w380 hwf a.pc hm as st1 hm1 hc1 hpc1
  all_goals cnd hc1
  all_goals ok_split w380_ok with kp0 sp0 mm0 kp1 cx1 r151 sp1 mm1
  · -- none left
    have hww : writesWithin w380.S0 [] = true := by simp only [writesWithin, mm0, List.all_nil]
    have hd : st1.data.dmem = st.data.dmem :=
      dmem_ext fun q => (hm1.sameOutside_within hwf hww) q fun ⟨p, hp, _⟩ => by simp at hp
    have hsp : rspOf st1.data = rspOf st.data := by
      show st1.data.regs.get64 .rsp = _
      rw [reg_of hm1 sp0]
      exact (eval_ptr rfl 32).trans hrsp.symm
    rw [ecx, eax] at hc1
    have hj : j = patL m c := by
      have := at_inj (a := 1048 * j) (b := 1048 * patL m c) (by omega) (by omega) hc1
      omega
    subst hj
    have kr : ∀ r : Reg64, r ∈ [Reg64.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13,
        .r14, .r15] → st1.data.regs.get64 r = st.data.regs.get64 r := fun r hr => reg_all hm1 kp0 hr
    refine .done _ (.inr ⟨hpc1, a.f.of_mem hd hsp hm1.df, by rw [hd]; exact a.terms, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
      by rw [hd]; exact a.pi, a.ne⟩)
    all_goals try rw [hd]
    · exact (kr .rbx (by simp)).trans a.rg.rbx
    · exact (kr .rbp (by simp)).trans a.rg.rbp
    · exact (kr .r12 (by simp)).trans a.rg.r12
    · exact (kr .rdi (by simp)).trans a.rg.rdi
    · exact (kr .r14 (by simp)).trans a.rg.r14
    · exact (kr .r13 (by simp)).trans a.rg.r13
    · exact (kr .rax (by simp)).trans a.rg.rax
  · -- pattern `j`
    have hww : writesWithin w380.S1 [] = true := by simp only [writesWithin, mm1, List.all_nil]
    have hd : st1.data.dmem = st.data.dmem :=
      dmem_ext fun q => (hm1.sameOutside_within hwf hww) q fun ⟨p, hp, _⟩ => by simp at hp
    have hsp : rspOf st1.data = rspOf st.data := by
      show st1.data.regs.get64 .rsp = _
      rw [reg_of hm1 sp1]
      exact (eval_ptr rfl 32).trans hrsp.symm
    rw [ecx, eax] at hc1
    have hj : j < patL m c := by
      rcases Nat.lt_or_ge j (patL m c) with h | h
      · exact h
      · exact absurd (by rw [show j = patL m c by omega]) hc1
    have kr : ∀ r : Reg64, r ∈ [Reg64.rax, .rbx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13,
        .r14] → st1.data.regs.get64 r = st.data.regs.get64 r := fun r hr => reg_all hm1 kp1 hr
    refine .done _ (.inl ⟨hpc1, a.f.of_mem hd hsp hm1.df, by rw [hd]; exact a.terms, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
      by rw [hd]; exact a.pi, hj, by decide, ?_, ?_, a.ne, fun e' he => absurd he (Nat.not_lt_zero _)⟩)
    all_goals try rw [hd]
    · exact (kr .rbx (by simp)).trans a.rg.rbx
    · exact (kr .rbp (by simp)).trans a.rg.rbp
    · exact (kr .r12 (by simp)).trans a.rg.r12
    · exact (kr .rdi (by simp)).trans a.rg.rdi
    · exact (kr .r14 (by simp)).trans a.rg.r14
    · exact (kr .r13 (by simp)).trans a.rg.r13
    · exact (kr .rax (by simp)).trans a.rg.rax
    · exact (reg_of hm1 r151).trans ecx
    · exact reg_of hm1 cx1

end

end

end X86.Pilot.StackOpenBasis
