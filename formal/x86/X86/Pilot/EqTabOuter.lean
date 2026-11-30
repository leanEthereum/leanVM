module

public import X86.Pilot.EqTabKit
public import X86.Pilot.EqTableSerial

/-!
# `multilinear::eq_table`: the outer head

Level `i` of the inline loop: `16 << i` into R8, the turn count `2^i` into R9, `r_i` into XMM1 and XMM2, the inner head
with `t = 0`.
-/

namespace X86.Pilot.EqTab

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.EqTabWalks X86.Code.F.Multilinear_eq_table
open X86.Pilot.EqTableSerial (El eqT midT TblAt outOf rP nOf rV addB shlB shrB pow_lt midT_zero)
open X86.Pilot.LayerMulAdd (tV tVal tV_val)

@[expose] public section

section
variable [XHost] [AllocModel]

/-- The outer head's environment: the frame, `r_i`. -/
abbrev EO (m d : MachineData) (i : Nat) : Env :=
  Env.ofMachine d [(B m, 120), (rP m + BitVec.ofNat 64 (16 * i), 16)] (fun _ => 0) 0

/-- **The outer head**: `r_i` into XMM1 and XMM2, the inner head with `t = 0`. -/
theorem outerStep {D k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre D m) (h16 : 15 < nOf m)
    {q : BitVec 64} {i : Nat} (st : MachineState) (hH : OHead D k m q i st) :
    Eventually (stepX) (IHead D k m q i 0) st := by
  obtain ⟨hBN, hBm, hBn, hBG, hBo, hBr⟩ := frame hpre
  have hc := hH.com
  have hk := hc.cf.kept
  have hi := hH.lt
  have r0 := hpre.rNw
  unfold NoWrap at r0
  unfold Apart at hBr
  have hA : (rP m + BitVec.ofNat 64 (16 * i)).toNat = (rP m).toNat + 16 * i := toNat_add_ofNat _ _ (by omega)
  have rm : Mapped st.data.dmem (rP m + BitVec.ofNat 64 (16 * i)) 16 :=
    (hpre.rMap.shift (o := 16 * i) (n' := 16) (by omega)).of_kept hk
  have rn : NoWrap (rP m + BitVec.ofNat 64 (16 * i)) 16 := hpre.rNw.shift (by omega) (by decide)
  have hwf : (EO m st.data i).WF :=
    Env.wf_of ⟨⟨hBm.of_kept hk, hBn⟩, ⟨rm, rn⟩, trivial⟩
      (List.pairwise_pair.mpr (by unfold Apart; dsimp only; rw [hA]; omega))
  have h0 : Match (EO m st.data i) (init [120, 16] [(.rsp, .ptr 0 8)]) st.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hH.rsp.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
  have hm : Match (EO m st.data i) SO st.data := by
    refine (h0.withAlias ?_).withVReg .mm0 (v := tV) (hH.v0.trans (tV_val _).symm)
    show BinOp.apply .add .W64 (st.data.regs.get64 .rsi) (st.data.regs.get64 .rcx) = _
    rw [Env.base_eq (b := rP m + BitVec.ofNat 64 (16 * i)) (n := 16) rfl, BitVec.ofInt_ofNat, BitVec.add_zero,
      show st.data.regs.get64 .rsi = rP m from hH.regs.rsi,
      show st.data.regs.get64 .rcx = BitVec.ofNat 64 (16 * i) from hH.regs.rcx, addB]
  ok_split wO_ok with o1 o2 o3 o4 o5 o6 o7 o8 o9
  refine walk_then hp wO hwf (by walk_ret) hH.pc hm ⟨fun st' ⟨hm', _, hpc'⟩ => .done _ ?_, trivial⟩
  have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf o9
  have kr : ∀ r ∈ kO, reg st'.data r = reg st.data r := fun r hr =>
    hm'.regs r _ (beq_iff_eq.mp (List.all_eq_true.mp o5 r hr))
  have hp16 : 16 * 2 ^ i ≤ 2 ^ 62 := pow_lt (by omega)
  have hpos : 0 < 2 ^ i := Nat.two_pow_pos i
  obtain ⟨w0, w8⟩ := rWords hpre hc.frame (k := i) (by omega)
  have l0 : (EO m st.data i).load 1 0 8 = (rV m i).1 := by
    rw [load_eq (r := 1) rfl rm (by decide), BitVec.add_zero]
    exact w0
  have l8 : (EO m st.data i).load 1 8 8 = (rV m i).2 := by
    rw [load_eq (r := 1) rfl rm (by decide)]
    exact w8
  have hv1 : m1S.eval (EO m st.data i) = aVal m i := by
    simp only [m1S, VSym.eval, Sym.eval]
    rw [l0, l8]
    rfl
  have hr8 : BinOp.apply .shl .W64 (st.data.regs.get64 .rdx) (st.data.regs.get64 .rdi) =
      BitVec.ofNat 64 (16 * 2 ^ i) := by
    rw [show st.data.regs.get64 .rdx = BitVec.ofNat 64 16 from hH.regs.rdx,
      show st.data.regs.get64 .rdi = BitVec.ofNat 64 i from hH.regs.rdi, shlB _ (by omega),
      show (BitVec.ofNat 64 16).toNat = 16 from rfl]
  have hsh : BinOp.apply .shr .W64 (BitVec.ofNat 64 (16 * 2 ^ i)) (BitVec.ofNat 64 4) = BitVec.ofNat 64 (2 ^ i) := by
    rw [shrB _ (by decide), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    congr 1
    omega
  have hu : CmpOp.apply .ult .W64 (BitVec.ofNat 64 (2 ^ i)) (BitVec.ofNat 64 1) = false := by
    simp only [CmpOp.apply, low_W64, BitVec.ult, BitVec.toNat_ofNat, decide_eq_false_iff_not,
      show Width.W64.bits = 64 from rfl]
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  refine ⟨hpc', hi, hpos, ⟨(kr .rax (by simp [kO])).trans hH.regs.rax, (kr .rbx (by simp [kO])).trans hH.regs.rbx,
    (kr .rcx (by simp [kO])).trans hH.regs.rcx, (kr .rdx (by simp [kO])).trans hH.regs.rdx,
    (kr .rsi (by simp [kO])).trans hH.regs.rsi, (kr .rdi (by simp [kO])).trans hH.regs.rdi,
    (kr .r12 (by simp [kO])).trans hH.regs.r12, (kr .r15 (by simp [kO])).trans hH.regs.r15⟩, ?_, ?_, ?_,
    (hm'.vregs .mm1 _ o7).trans hv1, ?_,
    ⟨hc.q0, hd ▸ hc.fresh, hd ▸ hc.lq, fun p hp => hd ▸ hc.lv p hp, hd ▸ hc.frame,
      ⟨fun p hp => hd ▸ hc.cf.words p hp, hm'.df.trans hc.cf.df, hd ▸ hc.cf.kept⟩, fun r hr => ?_⟩,
    (hm'.regs .rsp _ o4).trans (eval_ptr rfl 8), (hm'.vregs .mm0 _ o6).trans (tV_val _),
    fun j hj => by rw [midT_zero, hd]; exact hH.tbl j hj⟩
  · exact (hm'.regs .r8 _ o1).trans hr8
  · refine (hm'.regs .r9 _ o2).trans ?_
    show BinOp.apply .add .W64 (BinOp.apply .shr .W64 (BinOp.apply .shl .W64 (st.data.regs.get64 .rdx)
      (st.data.regs.get64 .rdi)) (BitVec.ofNat 64 4)) (if CmpOp.apply .ult .W64 (BinOp.apply .shr .W64
      (BinOp.apply .shl .W64 (st.data.regs.get64 .rdx) (st.data.regs.get64 .rdi)) (BitVec.ofNat 64 4))
      (BitVec.ofNat 64 1) = true then BitVec.ofNat 64 1 else BitVec.ofNat 64 0) = _
    rw [hr8, hsh, hu, addB]
    simp only [Bool.false_eq_true, ↓reduceIte, BitVec.add_zero, Nat.sub_zero]
  · refine (hm'.regs .r10 _ o3).trans ?_
    refine hH.regs.rax.trans ?_
    rw [Nat.mul_zero, Nat.zero_add]
  · refine (hm'.vregs .mm2 _ o8).trans ?_
    simp only [m2S, VSym.eval]
    rw [hv1]
    simp only [Sym.eval]
    rw [l8]
    rfl
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact (kr .rbp (by simp [kO])).trans (hc.cs .rbp (by simp))
    · exact (kr .r13 (by simp [kO])).trans (hc.cs .r13 (by simp))

end

end

end X86.Pilot.EqTab
