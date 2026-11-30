module

public import X86.Pilot.EqTableSerialHdr

/-!
# `multilinear::eq_table_serial`: the outer head, `r_i` into XMM1 and XMM2, the inner count `2^i`
-/

namespace X86.Pilot.EqTableSerial

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Code.F.Multilinear_eq_table_serial
open X86.Pilot.LayerMulAdd (tV tVal tV_val ev4)

@[expose] public section

section
variable [XHost] [AllocModel]

/-- `r_i`'s words at a point past `calloc`. -/
theorem rWords {m : MachineData} (hpre : Pre m) {q : BitVec 64} {d : MachineData} (hc : Com m q d) {i : Nat}
    (hi : i < nOf m) :
    word d.dmem (rP m + BitVec.ofNat 64 (16 * i)) = (rV m i).1 ∧
      word d.dmem (rP m + BitVec.ofNat 64 (16 * i) + BitVec.ofNat 64 8) = (rV m i).2 := by
  have hr := hpre.rO
  have e0 := keepC hpre hc.fresh hc.frame hpre.rMap hpre.rNw hpre.rG hpre.rW hr (o := 16 * i) (by omega)
  have e8 := keepC hpre hc.fresh hc.frame hpre.rMap hpre.rNw hpre.rG hpre.rW hr (o := 16 * i + 8) (by omega)
  rw [BitVec.ofNat_add, ← BitVec.add_assoc] at e8
  exact ⟨e0, e8⟩

/-- The outer head's environment: the frame, `r_i`. -/
abbrev EO (m d : MachineData) (i : Nat) : Env :=
  Env.ofMachine d [(R 48 m, 56), (rP m + BitVec.ofNat 64 (16 * i), 16)] (fun _ => 0) 0

/-- **The outer head**: the checks pass, `r_i` into XMM1 and XMM2, the inner head with `t = 0`. -/
theorem outerStep {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {q : BitVec 64} {i : Nat}
    (st : MachineState) (hH : OHead k m q i st) : Eventually (stepX) (IHead k m q i 0) st := by
  obtain ⟨hRm, hRn, hRG, aRo, aRr, aRt⟩ := hpre.geo
  have hc := hH.com
  have hk := hc.cf.kept
  have hi := hH.lt
  have h58 := hpre.n58
  have r0 := hpre.rNw
  unfold NoWrap at r0
  unfold Apart at aRr
  have hA : (rP m + BitVec.ofNat 64 (16 * i)).toNat = (rP m).toNat + 16 * i := toNat_add_ofNat _ _ (by omega)
  have rm : Mapped st.data.dmem (rP m + BitVec.ofNat 64 (16 * i)) 16 :=
    (hpre.rMap.shift (o := 16 * i) (n' := 16) (by omega)).of_kept hk
  have rn : NoWrap (rP m + BitVec.ofNat 64 (16 * i)) 16 := hpre.rNw.shift (by omega) (by decide)
  have hwf : (EO m st.data i).WF :=
    Env.wf_of ⟨⟨hRm.of_kept hk, hRn⟩, ⟨rm, rn⟩, trivial⟩
      (List.pairwise_pair.mpr (by unfold Apart; dsimp only; rw [hA]; omega))
  have h0 : Match (EO m st.data i) (init [56, 16] [(.rsp, .ptr 0 8)]) st.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hc.rsp.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
  have hm : Match (EO m st.data i) SO st.data := by
    refine (h0.withAlias ?_).withVReg .mm0 (v := tV) (hc.v0.trans (tV_val _).symm)
    show st.data.regs.get64 .r14 = _
    rw [Env.base_eq (b := rP m + BitVec.ofNat 64 (16 * i)) (n := 16) rfl, BitVec.ofInt_ofNat, BitVec.add_zero]
    exact hH.regs.r14
  have hdx : (EO m st.data i).regs .rdx = BitVec.ofNat 64 i := hH.regs.rdx
  ok_split wO_ok with o1 o2 o3 o4 o5 o6 o7 o8 o9
  refine walk_then hp wO hwf (by walk_ret) hH.pc hm ⟨fun _ ⟨_, hc0, _⟩ => ?_, fun _ ⟨_, hc0, _⟩ => ?_,
    fun _ ⟨_, hc0, _⟩ => ?_, fun _ ⟨_, hc0, _⟩ => ?_, fun st' ⟨hm', _, hpc'⟩ => .done _ ?_, trivial⟩
  · have h : c51.eval (EO m st.data i) = true := hc0.1
    rw [c51_false hH.regs.rsi hdx hH.regs.rcx hi h58] at h
    exact absurd h (by decide)
  · have h : c63.eval (EO m st.data i) = true := hc0.1
    rw [c63_false hdx (by omega)] at h
    exact absurd h (by decide)
  · have h : c59.eval (EO m st.data i) = true := hc0.2.1
    rw [c59_false hdx (by omega)] at h
    exact absurd h (by decide)
  · have h : c59.eval (EO m st.data i) = true := hc0.2.1
    rw [c59_false hdx (by omega)] at h
    exact absurd h (by decide)
  have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf o9
  have kr : ∀ r ∈ kO, reg st'.data r = reg st.data r := fun r hr =>
    hm'.regs r _ (beq_iff_eq.mp (List.all_eq_true.mp o5 r hr))
  have hp16 : 16 * 2 ^ i ≤ 2 ^ 62 := pow_lt (by omega)
  have hpos : 0 < 2 ^ i := Nat.two_pow_pos i
  obtain ⟨w0, w8⟩ := rWords hpre hc hi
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
  have hr8 : BinOp.apply .shl .W64 (st.data.regs.get64 .rdi) (st.data.regs.get64 .rdx) =
      BitVec.ofNat 64 (16 * 2 ^ i) := by
    rw [show st.data.regs.get64 .rdi = BitVec.ofNat 64 16 from hH.regs.rdi,
      show st.data.regs.get64 .rdx = BitVec.ofNat 64 i from hH.regs.rdx, shlB _ (by omega),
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
    (kr .r14 (by simp [kO])).trans hH.regs.r14⟩, ?_, ?_, ?_, (hm'.vregs .mm1 _ o7).trans hv1, ?_,
    ⟨hc.q0, hc.al, hd ▸ hc.fresh, hd ▸ hc.adds, hd ▸ hc.h0, hd ▸ hc.h8, hd ▸ hc.h16, hd ▸ hc.frame,
      ⟨fun p hp => hd ▸ hc.cf.words p hp, hm'.df.trans hc.cf.df, hd ▸ hc.cf.kept⟩, fun r hr => ?_,
      (hm'.regs .rsp _ o4).trans (eval_ptr rfl 8), (hm'.vregs .mm0 _ o6).trans (tV_val _)⟩,
    fun j hj => by rw [midT_zero, hd]; exact hH.tbl j hj⟩
  · refine (hm'.regs .r8 _ o1).trans ?_
    exact hr8
  · refine (hm'.regs .r9 _ o2).trans ?_
    show BinOp.apply .add .W64 (BinOp.apply .shr .W64 (BinOp.apply .shl .W64 (st.data.regs.get64 .rdi)
      (st.data.regs.get64 .rdx)) (BitVec.ofNat 64 4)) (if CmpOp.apply .ult .W64 (BinOp.apply .shr .W64
      (BinOp.apply .shl .W64 (st.data.regs.get64 .rdi) (st.data.regs.get64 .rdx)) (BitVec.ofNat 64 4))
      (BitVec.ofNat 64 1) = true then BitVec.ofNat 64 1 else BitVec.ofNat 64 0) = _
    rw [hr8, hsh, hu, addB]
    simp only [Bool.false_eq_true, ↓reduceIte, BitVec.add_zero, Nat.sub_zero]
  · refine (hm'.regs .r10 _ o3).trans ?_
    exact hH.regs.rax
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

end X86.Pilot.EqTableSerial
