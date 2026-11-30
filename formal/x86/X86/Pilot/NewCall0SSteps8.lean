module

public import X86.Pilot.NewCall0SSteps7
import all X86.Pilot.NewCall0W2
public meta import X86.Code.F.New_call
public meta import X86.Sym

/-!
# `__aggregate_with`'s witness task (`New_call`): `H_msg`'s counter and `finalize`

`s557`: `BE_32(j)` stored at 896 (`movbe`) and absorbed by the clone at 1216; `s562`: the clone finalized, call `j`'s
output at 256. `Lj`: what keeps `H_msg`'s loop facts (`xj_lo`).
-/

namespace X86.Pilot.NewCall0SSteps8

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call X86.Pilot.NewCall0Model X86.Pilot.ADCallees
  X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0XModel X86.Pilot.NewCall0XCuts X86.Pilot.NewCall0XKit
  X86.Pilot.NewCall0XKit2 X86.Pilot.NewCall0SModel X86.Pilot.NewCall0SCuts X86.Pilot.NewCall0SComp
  X86.Pilot.NewCall0SKit X86.Pilot.NewCall0SKit2 X86.Pilot.NewCall0SKit3 X86.Pilot.HasherModel
  X86.Pilot.NewCall0SBytes X86.Pilot.NewCall0W2 X86.Pilot.NewCall0SSteps5 X86.Pilot.NewCall0SSteps6
  X86.Pilot.NewCall0SSteps7

@[expose] public section

/-- Bytes a change may write keeping `H_msg`'s loop facts: missing the tuple's word at 56, the outputs at 320 and the
hasher at 2240. -/
def Lj (m : MachineData) (q : BitVec 64) : Prop :=
  q.toNat < (R m).toNat + 16 ∨ (R m).toNat + 80 ≤ q.toNat ∧ q.toNat < (R m).toNat + 336 ∨
    (R m).toNat + 400 ≤ q.toNat ∧ q.toNat < (R m).toNat + 2256 ∨ (R m).toNat + 2600 ≤ q.toNat

variable [AllocModel] [XHost] {m : MachineData} {i : Nat} {d0 : DataMem}

omit [XHost] in
/-- **`H_msg`'s loop facts through a change** keeping them and the registers. -/
theorem xj_lo (hpre : Pre m) {j : Nat} {st st2 : MachineState} (hX : XJ m i d0 j st)
    (hsh : SH m i d0 (hsR m i) st2) {Y : BitVec 64 → Prop} (hf : SameOutside st.data.dmem st2.data.dmem Y)
    (hY : ∀ q, Y q → Lj m q) (r12 : st2.data.regs.get64 .r12 = st.data.regs.get64 .r12)
    (r13 : st2.data.regs.get64 .r13 = st.data.regs.get64 .r13)
    (rbx : st2.data.regs.get64 .rbx = st.data.regs.get64 .rbx) : XJ m i d0 j st2 := by
  obtain ⟨g0, -, -, -, -, -, g6⟩ := geo hpre
  refine ⟨hsh, hX.lt, ws_stack hpre hX.ws hf (by simp) fun q hq p hp => ?_,
    hv_off hpre hf (by decide) (fun q hq => by have := hY q hq; unfold Lj at this; omega) hX.hv,
    fun j' hj' => ?_, r12.trans hX.r12, r13.trans hX.r13, rbx.trans hX.rbx⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    subst hp
    have := hY q hq
    unfold Lj at this
    dsimp only
    omega
  · have hl := hX.lt
    rw [← hX.out j' hj']
    refine List.map_congr_left fun u hu => ?_
    have hu' := List.mem_range.mp hu
    rw [hf _ fun hy => by
      have := hY _ hy
      unfold Lj at this
      rw [sp_r, BitVec.add_assoc, ← BitVec.ofNat_add, r_off hpre (by omega)] at this
      omega]

/-- The walks' environment and match in `H_msg`'s loop: region 0 the frame, R12 1216, R13 896. -/
theorem jmatch (hpre : Pre m) {j : Nat} {st : MachineState} (hX : XJ m i d0 j st) (ret : BitVec 64) :
    let E := Env.ofMachine st.data [(R m, 3392)] (fun _ => 0) ret
    E.WF ∧ Match E ((init [3392] [(.r12, .ptr 0 1232), (.r13, .ptr 0 912), (.rsp, .ptr 0 16)]).withAlign 0 4)
      st.data := by
  obtain ⟨-, -, -, -, -, g5, -⟩ := geo hpre
  refine ⟨env0 hpre hX.sh.sb.cf.kept _, ?_⟩
  have h0 : Match (Env.ofMachine st.data [(R m, 3392)] (fun _ => 0) ret)
      (init [3392] [(.r12, .ptr 0 1232), (.r13, .ptr 0 912), (.rsp, .ptr 0 16)]) st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨(hX.r12.trans (sp_r m 1216)).trans (eval_ptr rfl 1232).symm,
      (hX.r13.trans (sp_r m 896)).trans (eval_ptr rfl 912).symm, hX.sh.sb.rsp.trans (eval_ptr rfl 16).symm,
      trivial⟩ trivial trivial trivial
  exact h0.withAlign (r := 0) (k := 4) (by rw [Env.base_eq (b := R m) (n := 3392) rfl]; omega_only [g5])

/-- **The counter absorbed** (557 to 562): `BE_32(j)` stored at 896, absorbed by the clone at 1216. -/
theorem s557 {k : Nat} (hp : Placed code k)
    (hup : Spec (Labels.label HashTh.updL) HasherUpdate.Pre HasherUpdate.Post) : S557 k := by
  intro m hpre hP i d0 j st hX
  obtain ⟨g0, -, g2, g3, g4, g5, g6⟩ := geo hpre
  have hK : KS = 65536 := rfl
  obtain ⟨hwf, hm⟩ := jmatch hpre hX.xj (Host.addrOf (k + 562)).toBitVec
  ok_split w557_ok with kp dx si di sp r12 r13 ra l912 ww rg
  walk_open hp w557 hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
  have hf1 : SameOutside st.data.dmem st1.data.dmem (WY m [(0, 8, 16), (0, 912, 916)]) :=
    frR hm1 hwf ww (r := 0) rfl (by decide)
  have hk1 := hm1.kept hwf
  have hkm : Kept m.dmem st1.data.dmem := hX.xj.sh.sb.cf.kept.trans hk1
  have hM := mapR hpre hkm
  have hj := hX.xj.lt
  have b896 : bytesOf st1.data.dmem (SP m + BitVec.ofNat 64 896) 4 = be32 j := by
    rw [sp_r, bytes_wordN (by decide) (mapped_shift hM.1 (by decide)),
      match_wordN hm1 hwf (r := 0) (o := 912) (sz := 3392) (by rw [rg]; rfl) rfl (by decide) (by decide), l912]
    show (List.range 4).map (byteOf (UnOp.apply .byteSwap .W32 (st.data.regs.get64 .r14))) = _
    rw [hX.r14, be32_swap, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hD : (SP m + BitVec.ofNat 64 896).toNat = (R m).toNat + 912 := by
    rw [sp_r, r_off hpre (by omega)]
  have hc : HVs st.data.dmem (SP m + BitVec.ofNat 64 1216) (zB m.dmem (sT m i)) := by
    have h := hX.hc
    rw [show (if (557 : Nat) = 557 then ([] : List UInt8) else be32 j) = [] from rfl, List.append_nil] at h
    exact h
  refine upd_call (o := 1216) (a := SP m + BitVec.ofNat 64 896) (len := 4) hpre hP hX.xj.sh hf1
    (fun q hq => stk_wy hpre (by decide) (by decide) hq) hk1 hm1.df ((reg_of hm1 sp).trans (eval_ptr rfl 8))
    (by decide) (by decide) (by decide) ((reg_of hm1 di).trans ((eval_ptr rfl 1232).trans (sp_r m 1216).symm))
    ((reg_of hm1 si).trans ((eval_ptr rfl 912).trans (sp_r m 896).symm)) (by rw [reg_of hm1 dx]; rfl)
    (part_ok hpre.kMap hpre.kNw hkm (by omega) (by omega)).1 (by omega) ?_ ?_
    (hv_walk hpre hf1 hc (by decide)) hup hpc1 fun st2 hpc2 _ hsh hv2 hcs hf2 => .done _ ⟨hpc2, ?_, ?_, ?_, ?_, ?_⟩
  · unfold Apart
    rw [sp_r, r_off hpre (by omega), hD]
    omega
  · unfold Apart
    rw [hD, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  · refine xj_lo hpre hX.xj hsh (hf1.trans hf2) (fun q hq => ?_)
      (by rw [hcs .r12 rfl, reg_of hm1 r12]
          exact (eval_ptr rfl 1232).trans ((sp_r m 1216).symm.trans hX.xj.r12.symm))
      (by rw [hcs .r13 rfl, reg_of hm1 r13]
          exact (eval_ptr rfl 912).trans ((sp_r m 896).symm.trans hX.xj.r13.symm))
      (by rw [hcs .rbx rfl]; exact reg_all hm1 kp (q := .rbx) (by simp))
    unfold Lj
    rcases hq with ⟨r, hr, h1, h2⟩ | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;> dsimp only at h1 h2 <;> omega
    · omega
  · show HVs st2.data.dmem (SP m + BitVec.ofNat 64 1216) (zB m.dmem (sT m i) ++ be32 j)
    rw [← b896]
    exact hv2
  · rw [hcs .r14 rfl]
    exact (reg_all hm1 kp (q := .r14) (by simp)).trans hX.r14
  · rw [hcs .r15 rfl]
    exact (reg_all hm1 kp (q := .r15) (by simp)).trans hX.r15
  · rw [hcs .rbp rfl]
    exact (reg_all hm1 kp (q := .rbp) (by simp)).trans hX.rbp

/-- **`H_msg`'s call `j` finalized** (562 to 565): its output at 256. -/
theorem s562 {k : Nat} (hp : Placed code k)
    (hfin : Spec (Labels.label HashTh.finL) Finalize.Pre Finalize.Post) : S562 k := by
  intro m hpre hP i d0 j st hX
  obtain ⟨hwf, hm⟩ := jmatch hpre hX.xj (Host.addrOf (k + 565)).toBitVec
  ok_split w562_ok with kp si di sp r12 r13 ra ww rg
  walk_open hp w562 hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
  have hf1 : SameOutside st.data.dmem st1.data.dmem (WY m [(0, 8, 16)]) := frR hm1 hwf ww (r := 0) rfl (by decide)
  have hk1 := hm1.kept hwf
  refine fin_call (o := 1216) (od := 256) hpre hP hX.xj.sh hf1 (fun q hq => stk_ret hpre hq) hk1 hm1.df
    ((reg_of hm1 sp).trans (eval_ptr rfl 8)) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) ((reg_of hm1 si).trans ((eval_ptr rfl 1232).trans (sp_r m 1216).symm))
    ((reg_of hm1 di).trans ((eval_ptr rfl 272).trans (sp_r m 256).symm)) (hv_walk hpre hf1 hX.hc (by decide))
    hfin hpc1 fun st2 hpc2 _ hsh ho hcs hf2 => .done _ ⟨hpc2, ?_, ho, ?_, ?_⟩
  · refine xj_lo hpre hX.xj hsh (hf1.trans hf2) (fun q hq => ?_)
      (by rw [hcs .r12 rfl, reg_of hm1 r12]
          exact (eval_ptr rfl 1232).trans ((sp_r m 1216).symm.trans hX.xj.r12.symm))
      (by rw [hcs .r13 rfl, reg_of hm1 r13]
          exact (eval_ptr rfl 912).trans ((sp_r m 896).symm.trans hX.xj.r13.symm))
      (by rw [hcs .rbx rfl]; exact reg_all hm1 kp (q := .rbx) (by simp))
    unfold Lj
    rcases hq with ⟨r, hr, h1, h2⟩ | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      subst hr
      dsimp only at h1 h2
      omega
    · omega
  · rw [hcs .r15 rfl]
    exact (reg_all hm1 kp (q := .r15) (by simp)).trans hX.r15
  · rw [hcs .rbp rfl]
    exact (reg_all hm1 kp (q := .rbp) (by simp)).trans hX.rbp

end

end X86.Pilot.NewCall0SSteps8
