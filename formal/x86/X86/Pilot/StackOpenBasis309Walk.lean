module

public import X86.Pilot.StackOpenBasis331
public import X86.Pilot.StackOpenBasis309Fam

/-!
# `stack_open::open`'s basis: the walk to the claim blocks' `dispatch` (309 to 330)

`w309b`: RBX the block (RAX), R15 `n + 1`; the null block's panic refuted by `At309.nz`; the closure at frame 1264
(`&captures` frame 39, the claims' `Vec<&StackClaim>` pointer from frame 296, `n + 1`, `&lane_vars` frame 624, the
block), R12 frame 624, R13 `n`, RDI `n + 1`, ESI the task's label. `C309`: the machine at the call.
-/

namespace X86.Pilot.StackOpenBasis309

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Cfg
  X86.Pilot.StackOpenModel X86.Pilot.StackOpenDefs X86.Pilot.StackOpenCuts X86.Pilot.StackOpenPs
  X86.Pilot.StackOpenSpec X86.Pilot.StackOpenWalksB X86.Code.F.Stack_open_open X86.Pilot.StackOpenHead
  X86.Pilot.StackOpenBasis

@[expose] public section

section
variable [XHost] [AllocModel]

/-- **The machine at `dispatch`'s call** from cut 309's state `st`. -/
structure C309 (K : Nat) (m : MachineData) (st : MachineState) (d : MachineData) : Prop where
  rsp : rspOf d = G m + BitVec.ofNat 64 24
  rdi : reg d .rdi = BitVec.ofNat 64 (clN m + 1)
  rsi : Int64.ofBitVec (reg d .rsi) = Labels.label X86.Code.F.New_call_36.sym
  rdx : reg d .rdx = at' (B m) 1264
  rbx : reg d .rbx = reg st.data .rax
  r12 : reg d .r12 = at' (B m) 624
  r13 : reg d .r13 = BitVec.ofNat 64 (clN m)
  r14 : reg d .r14 = reg st.data .r14
  r15 : reg d .r15 = BitVec.ofNat 64 (clN m + 1)
  cf : CallFrame (mE m) (B m) (svWs m) d
  kp : Kept st.data.dmem d.dmem
  fr : SameOutside st.data.dmem d.dmem (InStk K m)
  lv : ∀ q, live d.dmem q = live st.data.dmem q
  kw : ∀ o, o + 8 ≤ 5424 → (o + 8 ≤ 1264 ∨ 1304 ≤ o) → word d.dmem (at' (B m) o) = word st.data.dmem (at' (B m) o)
  fb : ∀ q, ¬InRange (G m + BitVec.ofNat 64 24) 8 q → ¬InRange (at' (B m) 1264) 40 q →
    d.dmem.get? q = st.data.dmem.get? q
  c0 : word d.dmem (at' (B m) 1264) = at' (B m) 39
  c8 : word d.dmem (at' (B m) 1264 + BitVec.ofNat 64 8) = word st.data.dmem (at' (B m) 296)
  c16 : word d.dmem (at' (B m) 1264 + BitVec.ofNat 64 16) = BitVec.ofNat 64 (clN m + 1)
  c24 : word d.dmem (at' (B m) 1264 + BitVec.ofNat 64 24) = at' (B m) 624
  c32 : word d.dmem (at' (B m) 1264 + BitVec.ofNat 64 32) = reg st.data .rax

omit [AllocModel] in
/-- The task's label, zero-extended from 32 bits. -/
theorem callE (hz : (Labels.label X86.Code.F.New_call_36.sym).toBitVec.toNat < 2 ^ 32) (E : Env) :
    Int64.ofBitVec ((Sym.un .trunc .W32 (.label
      "_RINvNvMCs48I2BCgYXOC_15stable_parallelNtB5_4Task3new4callNCINvB5_8for_eachNCINvB5_11map_c\
        ollectNtNtNtCs0YqWd25m9hN_10stable_pcs10stack_open5basis11ClaimBlocksNCNvB1x_13initial_bas\
        iss_0E0E0EB1B_")).eval E) = Labels.label X86.Code.F.New_call_36.sym := by
  have e : (Sym.un .trunc .W32 (.label X86.Code.F.New_call_36.sym)).eval E =
      (Labels.label X86.Code.F.New_call_36.sym).toBitVec := by
    apply BitVec.eq_of_toNat_eq
    show (UnOp.apply .trunc .W32 (Labels.label X86.Code.F.New_call_36.sym).toBitVec).toNat = _
    simp only [UnOp.apply, ext, low, BitVec.toNat_setWidth, Width.bits]
    omega
  exact (congrArg Int64.ofBitVec e).trans rfl

/-- **The walk to `dispatch`'s call.** -/
theorem walk309 {C : Callees} {K k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre C K m)
    (hz : (Labels.label X86.Code.F.New_call_36.sym).toBitVec.toNat < 2 ^ 32) {phi : List V} {lam : V}
    {st : MachineState} (a : At309 C K k m phi lam st) {R : MachineState → Prop}
    (cont : ∀ st1, C309 K m st st1.data →
      st1.pc = Labels.label X86.End.dispatchLabel ∧ retOf st1.data = Host.addrOf (k + 331) →
      Eventually stepX R st1) : Eventually stepX R st := by
  have fx := a.fx
  obtain ⟨hB, hG, hS1, hS2, h0, h8⟩ := geo hpre
  obtain ⟨gM, gN, gA⟩ := stackPartE hpre (b := G m) (n := 5456) (by omega) (by omega)
  have hk := fx.bd.cf.kept
  have hal := hpre.al
  have hGa : (G m).toNat % 16 = 0 := by omega
  have hcl := nt_le hpre
  let E := Env.ofMachine st.data [(G m, 5456)] (fun _ => 0) (Host.addrOf (k + 331)).toBitVec
  have hwf : E.WF := by env_with [⟨gM.of_kept hk, gN⟩] [hG, h0, h8]
  have hrsp : st.data.regs.get64 .rsp = G m + BitVec.ofNat 64 32 := fx.bd.rsp.trans (bG hpre)
  have hm : Match E S309b st.data := by match_with using [S309b] [hrsp] [hG, hal, h0, h8, hGa]
  have ld : ∀ o, o + 8 ≤ 5456 → E.load 0 o 8 = word st.data.dmem (G m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq rfl (gM.of_kept hk) ho
  have L128 : E.load 0 128 8 = BitVec.ofNat 64 (clN m) := by
    rw [ld 128 (by decide), show G m + BitVec.ofNat 64 128 = at' (B m) 96 from (aG hpre 96).symm]
    exact fx.fw (96, _) (by unfold frameWs loopWs; exact List.mem_append_right _ (.tail _ (.head _)))
  walk_keep hp w309b hwf a.pc hm as st1 hm1 hc1 hpc1
  rotate_left
  · exfalso
    cnd hc1
    exact a.nz (BitVec.eq_of_toNat_eq hc1)
  ok_split w309b_ok with kp0 ax0 bx0 dx0 si0 di0 sp0 r120 r130 r150 ra0 m1328 m1320 m1312 m1304 m1296 ww rg0 kp1 bx1
    sp1 r151 mem1 rg1
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hf1 := soG hm1 hwf ww rfl rfl
  have hin1 := stk_ofG hpre (lim := [(0, 24, 32), (0, 1296, 1336)]) (by decide)
  have hfS : SameOutside st.data.dmem st1.data.dmem (InStk K m) := hf1.mono hin1
  have hcf1 := cf_keepG hpre fx.bd.cf hf1 (by decide) hm1.df hk1
  have hw1 : ∀ o, o + 8 ≤ 5456 →
      word st1.data.dmem (G m + BitVec.ofNat 64 o) = (loadSym w309b.S0.mem 0 o 8).eval E :=
    fun o ho => hm1.word hwf (r := 0) (sz := 5456) (by rw [rg0]; rfl) rfl ho
  have eG : ∀ o, o < 5456 → (G m + BitVec.ofNat 64 o).toNat = (rspOf m).toNat - 5448 + o := fun o ho => by
    rw [toNat_add_ofNat _ _ (by omega), hG]
  have hc (o : Nat) : at' (B m) 1264 + BitVec.ofNat 64 o = G m + BitVec.ofNat 64 (1296 + o) := by
    rw [aG hpre, BitVec.add_assoc, ← BitVec.ofNat_add]
  have frame_nat0 : (at' (B m) 1264).toNat = (rspOf m).toNat - 5416 + 1264 := by
    simp only [at']; rw [toNat_add_ofNat _ _ (by omega), hB]
  have hr12 : reg st1.data .r12 = at' (B m) 624 := by
    show st1.data.regs.get64 .r12 = _
    rw [reg_of hm1 r120, aG hpre]; exact eval_ptr rfl 656
  refine cont st1 ⟨?_, ?_, ?_, ?_, ?_, hr12, ?_, ?_, ?_, hcf1, hk1, hfS, live_stk hpre hfS, fun o ho hx => ?_,
    fun q h1 h2 => ?_, ?_, ?_, ?_, ?_, ?_⟩ hpc1
  · show st1.data.regs.get64 .rsp = _
    rw [reg_of hm1 sp0]; exact eval_ptr rfl 24
  · show st1.data.regs.get64 .rdi = _
    rw [reg_of hm1 di0]
    simp only [Sym.eval]
    rw [L128]
    exact addN _ _
  · show Int64.ofBitVec (st1.data.regs.get64 .rsi) = _
    rw [reg_of hm1 si0]
    exact callE hz E
  · show st1.data.regs.get64 .rdx = _
    rw [reg_of hm1 dx0, aG hpre]; exact eval_ptr rfl 1296
  · show st1.data.regs.get64 .rbx = _
    rw [reg_of hm1 bx0]; rfl
  · show st1.data.regs.get64 .r13 = _
    rw [reg_of hm1 r130]; exact L128
  · exact (reg_all hm1 kp0 (q := .r14) (by simp)).trans rfl
  · show st1.data.regs.get64 .r15 = _
    rw [reg_of hm1 r150]
    exact a.r12
  · refine hf1.word fun j hj h => ?_
    have e : (at' (B m) o + BitVec.ofNat 64 j).toNat = (rspOf m).toNat - 5416 + o + j := by
      simp only [at']; rw [BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega), hB]; omega
    obtain ⟨p, hp, hp1, hp2⟩ := h
    rw [e] at hp1 hp2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> dsimp only at hp1 hp2 <;> omega
  · refine hf1 q fun ⟨p, hp, hp1, hp2⟩ => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> dsimp only at hp1 hp2
    · exact h1 (by rw [inRange_iff (by rw [eG 24 (by decide)]; omega), eG 24 (by decide)]; omega)
    · exact h2 (by
        rw [inRange_iff (by rw [frame_nat0]; omega), frame_nat0]
        omega)
  · rw [show at' (B m) 1264 = G m + BitVec.ofNat 64 1296 from aG hpre 1264, hw1 _ (by decide), m1296, aG hpre]
    exact eval_ptr rfl 71
  · rw [hc 8, hw1 _ (by decide), m1304]
    show E.load 0 328 8 = _
    rw [ld 328 (by decide), aG hpre]
  · rw [hc 16, hw1 _ (by decide), m1312]
    exact a.r12
  · rw [hc 24, hw1 _ (by decide), m1320, aG hpre]; exact eval_ptr rfl 656
  · rw [hc 32, hw1 _ (by decide), m1328]; rfl

end

end

end X86.Pilot.StackOpenBasis309
