module

public import X86.Pilot.LayoutBuildWinLoop

/-!
# `cpu::layout::build`: the split's outer head

`w124` from `AtO d` to the inner head at column 0 (`2^d` in RDI); the column count 158 refutes the empty paths.
-/

namespace X86.Pilot.LayoutBuild

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.LayoutBuildGenWalks
open X86.Cfg
open X86.Code.F.Layout_build (code jumps)

@[expose] public section

/-- `1 << d`. -/
theorem shl1 {d : Nat} (hd : d < 64) :
    BinOp.apply .shl .W64 (BitVec.ofNat 64 1) (BitVec.ofNat 64 d) = BitVec.ofNat 64 (2 ^ d) := by
  apply BitVec.eq_of_toNat_eq
  have e : shiftCount .W64 (BitVec.ofNat 64 d) = d := by
    simp only [shiftCount, shiftMask, low, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    rw [show (63 : Nat) = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    omega
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [e, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.one_mul]

/-- A walk with no writes leaves the memory as it was. -/
theorem same_nil [Labels] {E : Env} {S : SState} {d : MachineData} (hm : Match E S d) (hwf : E.WF) (h : S.mem = []) :
    SameOutside E.mem0 d.dmem fun _ => False :=
  (hm.sameOutside_within hwf (lim := []) (by rw [writesWithin, h]; rfl)).mono fun _ ⟨_, hp, _⟩ => by simp at hp

section
variable [AllocModel] [XHost]

omit [XHost] in
/-- The column count at frame offset 24, in an environment whose region 0 is the frame's. -/
theorem l32 {D : Nat} {TP : MachineData → Prop} {m d : MachineData} (h : Pre D TP m) (hk : Kept m.dmem d.dmem)
    (hw : WordsAt d.dmem (F m) (LOw m)) {R : List (BitVec 64 × Nat)} {ret : BitVec 64}
    (hr : R[0]? = some (B0 m, 760)) : (Env.ofMachine d R (fun _ => 0) ret).load 0 32 8 = BitVec.ofNat 64 158 := by
  rw [load_eq (r := 0) hr ((reg0 h).1.of_kept hk) (by decide), ← f_b0,
    hw (24, BitVec.ofNat 64 (ncol m)) (by simp [LOw]), nc158 h]

/-- **`OuterOk`**: the outer head to the inner one at column 0. -/
theorem outerOk {D k : Nat} {TP : MachineData → Prop} (hp : Placed code k) : OuterOk D TP k := by
  intro m G Q Wp d st h hO
  have hN := nums h
  have nc := nc158 h
  have hk := hO.kk.cf.kept
  have hwf := eL_wf h hk (n := 160) (by decide) (Host.addrOf (k + 159)).toBitVec
  have hrsp : st.data.regs.get64 .rsp = B0 m + BitVec.ofNat 64 8 := hO.rsp.trans (fB hN).symm
  have hr13 : st.data.regs.get64 .r13 = layP m := hO.r13
  have hm : Match (EL m st.data 160 (Host.addrOf (k + 159)).toBitVec) S124 st.data := by
    match_with using [S124, EL] [hrsp, hr13] []
  have ll := l32 h hk (fun p hp => hO.fw p (List.mem_append_right _ hp)) (R := [(B0 m, 760), (layP m, 160)])
    (ret := (Host.addrOf (k + 159)).toBitVec) rfl
  change (EL m st.data 160 (Host.addrOf (k + 159)).toBitVec).load 0 32 8 = _ at ll
  ok_split w124_ok with z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 z16 z17 z18 z19 z20 z21 z22 a_cs a_k
    a_di a_sp a_8 a_9 a_mem a_rg
  walk_open hp w124 hwf hO.pc hm [ll] [] as st1 hm1 hc1 hpc1
  have hf := same_nil hm1 hwf a_mem
  have hcs := hm1.calleeSaved a_cs
  have hd := hO.d30
  refine .done _ ⟨hpc1, hd, by omega, (hm1.regs .rsp _ a_sp).trans ((eval_ptr rfl 8).trans (fB hN)),
    (reg_all hm1 a_k (by simp)).trans hO.rax, (reg_all hm1 a_k (by simp)).trans hO.rcx,
    (reg_all hm1 a_k (by simp)).trans hO.rsi, (reg_all hm1 a_k (by simp)).trans hO.rdx, ?_, ?_, hm1.regs .r9 _ a_9,
    (hcs .rbx rfl).trans hO.rbx, (hcs .rbp rfl).trans hO.rbp, (reg_all hm1 a_k (by simp)).trans hO.r10,
    (reg_all hm1 a_k (by simp)).trans hO.r11, (hcs .r12 rfl).trans hO.r12, (hcs .r13 rfl).trans hO.r13,
    (hcs .r14 rfl).trans hO.r14, (hcs .r15 rfl).trans hO.r15, fun p hp => ?_, fun c hc => ?_,
    MK.step h hO.kk ⟨fun p hp => (hf.word fun _ _ h => h).trans (hO.kk.cf.words p hp), hm1.df.trans hO.kk.cf.df,
      hk.trans (hm1.kept hwf)⟩ (hm1.kept hwf) (by simp [bs3]) (by simp [bs3]) own0 (fun h' => absurd rfl h')
      (fun h' => absurd rfl h') hf fun _ h => h.elim⟩
  · rw [show reg st1.data .rdi = _ from hm1.regs .rdi _ a_di]
    simp only [Sym.eval, EL, Env.ofMachine_regs]
    rw [show st.data.regs.get64 .rcx = _ from hO.rcx, show st.data.regs.get64 .rax = _ from hO.rax]
    exact shl1 (by unfold maxStackedLog at hd; omega)
  · rw [show reg st1.data .r8 = _ from hm1.regs .r8 _ a_8]
    simp only [Sym.eval, EL, Env.ofMachine_regs]
    rw [show st.data.regs.get64 .r14 = _ from hO.r14, Nat.sub_zero]
  · exact (hf.word fun _ _ h => h).trans (hO.fw p hp)
  · exact ⟨(hf.word fun _ _ h => h).trans (hO.win c hc).1, (hf.word fun _ _ h => h).trans (hO.win c hc).2⟩

end

end

end X86.Pilot.LayoutBuild
