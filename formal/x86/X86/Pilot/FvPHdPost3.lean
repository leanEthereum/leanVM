module

public import X86.Pilot.FvPHdPost2

/-!
# `leanvm_fv_prove`'s guest: `Program::from`'s return

`s545`: from the return at 545, the result's niche refuted (its first word the instructions' capacity), the `memcpy`
of its 223 bytes from 11801 to 6161; the continuation at 554 gets the copy and RBX, R14 and RBP's low byte.
-/

namespace X86.Pilot.FvPHd

open X86 X86.Sym X86.Code X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.ADCallees
open X86.Pilot.DropKit X86.Pilot.DropCall X86.Pilot.FvPModel X86.Pilot.FvPDefs X86.Pilot.FvPCuts X86.Pilot.FvPOwn
open X86.Pilot.FvPOut X86.Pilot.FvPHdWalks X86.Pilot.FvPMem
open X86.Code.F.Leanvm_fv_prove (code jumps)

@[expose] public section

/-- A word's test against all ones. -/
theorem loadM1 [Labels] (env : Sym.Env) (o : Nat) :
    (SBool.cmp .eq .W64 (.load 0 o 8) (.lit 18446744073709551615)).eval env =
      (env.load 0 o 8 == BitVec.ofNat 64 18446744073709551615) := by
  simp [SBool.eval, CmpOp.apply, Sym.eval]

/-- Equal byte lists of mapped ranges, byte by byte. -/
theorem getB {d d' : DataMem} {a a' : BitVec 64} {n : Nat} (h : bytesOf d' a' n = bytesOf d a n)
    (hm : Mapped d a n) (hm' : Mapped d' a' n) :
    ∀ i < n, d'.get? (a' + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i) := by
  intro i hi
  have e := congrArg (fun l => l[i]?) h
  simp only [bytesOf, List.getElem?_map, List.getElem?_range hi, Option.map_some] at e
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (hm i hi)
  obtain ⟨y', hy'⟩ := Option.isSome_iff_exists.mp (hm' i hi)
  rw [hy, hy'] at e ⊢
  simpa using e

section
variable [XHost] [AllocModel] {k K Kn : Nat} {M : Ms} {m : MachineData}

/-- **From the return at 545** to the `memcpy`'s return at 554. -/
theorem s545 (hp : Placed code k) (hpre : Pre K Kn M m)
    (hmc : Spec (Labels.label "memcpy") Memcpy.Pre Memcpy.Post) {st st' : MachineState} (hbd : Body K m st)
    (hv : VecAt st.data.dmem (fa m 480) 40) {mc : MachineData} (ha : AtFrom m st.data.dmem mc)
    (hbx : reg mc .rbx = fa m 11792) (hpc' : st'.pc = Host.addrOf (k + 545)) (hsp' : rspOf st'.data = rspOf mc + 8#64)
    (hpost : IsaFrom.Post mc st'.data) {R : MachineState → Prop}
    (cont : ∀ st2, st2.pc = Host.addrOf (k + 554) → rspOf st2.data = G m → st2.data.df = m.df →
      Kept st'.data.dmem st2.data.dmem →
      SameOutside st'.data.dmem st2.data.dmem (fun q => InRange (fa m 6161) 223 q ∨ Fz K m q ∧
        ¬InRange (fa m 6152) 232 q ∧ ¬InRange base size q ∧ (m.dmem.get? q).isSome) →
      (∀ i < 223, st2.data.dmem.get? (fa m 6161 + BitVec.ofNat 64 i) =
        st'.data.dmem.get? (fa m 11801 + BitVec.ofNat 64 i)) →
      reg st2.data .rbx = fa m 6161 →
      (∀ t < 8, byteOf (reg st2.data .r14) t = (st'.data.dmem.get? (fa m (11792 + t))).getD 0) →
      byteOf (reg st2.data .rbp) 0 = (st'.data.dmem.get? (fa m 11800)).getD 0 → Eventually stepX R st2) :
    Eventually stepX R st' := by
  obtain ⟨n1, n2, n3, n4, n5, -⟩ := nums hpre
  have hkl := hpre.kLo
  have hkn := hpre.kN
  have hal := hpre.al
  unfold frame at hkl
  obtain ⟨hcp, -, -, -, -, -, -, -, -, -, -, hsv⟩ := hpost
  have hkm : Kept m.dmem mc.dmem := hbd.kept.trans ha.kept
  have hk' : Kept m.dmem st'.data.dmem := hkm.trans hsv.2.1
  have hsp1 : rspOf st'.data = G m := by rw [hsp', ha.rsp]; exact BitVec.sub_add_cancel _ _
  have hwf := E_wf hpre hk' (Host.addrOf (k + 554)).toBitVec
  have hm : Match (E m st'.data (Host.addrOf (k + 554)).toBitVec) S545 st'.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hsp1.trans ((BitVec.sub_add_cancel _ _).symm.trans
      (E_base m st'.data _ 16).symm), ((hsv.1 .rbx rfl).trans hbx).trans ((fa_ptr m 11792).symm.trans
      (E_base m st'.data _ 11808).symm), trivial⟩ trivial trivial trivial
  ok_split f545 with a0 s0 sp ww di si dx bx r14 rbp kp
  refine walk_then hp w545 hwf (by walk_ret) hpc' hm ⟨fun st1 hh => ?_, fun st1 hh => ?_, trivial⟩
  · -- The niche: the first word is the instructions' capacity.
    exfalso
    have h0 := hh.2.1.1
    dsimp only at h0
    rw [loadM1, beq_iff_eq, show (E m st'.data (Host.addrOf (k + 554)).toBitVec).load 0 11808 8 =
      word st'.data.dmem (fa m 11792) from E_load hpre hk' _ (o := 11792) (by decide)] at h0
    have h1 := hcp 0 (by omega)
    rw [show IsaFrom.outOf mc = fa m 11792 from ha.rdi, show IsaFrom.compOf mc = fa m 1920 from ha.rsi,
      Nat.mul_zero, BitVec.add_zero, BitVec.add_zero, ha.w0, h0] at h1
    have hc := hv.capOk
    unfold capAt at hc
    rw [← h1] at hc
    exact absurd hc (by decide)
  · obtain ⟨hm1, -, hpc1⟩ := hh
    have hsp2 : rspOf st1.data = G m - 8#64 := (hm1.regs .rsp _ sp).trans ((E_base _ _ _ 8).trans (by bv_omega))
    have hs1 : SameOutside st'.data.dmem st1.data.dmem (InRange (G m - 8#64) 8) := by
      have h := hm1.sameOutside_range hwf ww (r := 0) (sz := 19680) (lo := 8) (hi := 16) rfl
        ((reg0 hpre hk').2.mono (by decide)) (by decide)
      rw [show G m - 16#64 + BitVec.ofNat 64 8 = G m - 8#64 by bv_omega] at h
      exact h
    have hk1 : Kept m.dmem st1.data.dmem := hk'.trans (hm1.kept hwf)
    have hdi : Memcpy.dst st1.data = fa m 6161 := (hm1.regs .rdi _ di).trans ((E_base _ _ _ _).trans (fa_ptr m 6161))
    have hsi : Memcpy.src st1.data = fa m 11801 :=
      (hm1.regs .rsi _ si).trans ((E_base _ _ _ _).trans (fa_ptr m 11801))
    have hdx : Memcpy.len st1.data = 223 := by
      unfold Memcpy.len; rw [show reg st1.data .rdx = _ from hm1.regs .rdx _ dx]; rfl
    have h8 := FvPNode.g8_nat hpre
    have hz : (Memcpy.zone st1.data).toNat = (rspOf m).toNat - 19704 := by
      unfold Memcpy.zone; rw [hsp2, toNat_below (by rw [h8]; omega_only [n2, hkl, hkn]), h8]
      omega_only [n2, hkl, hkn]
    have fd := FvPNode.fa_nat hpre (o := 6161) (by omega)
    have fs := FvPNode.fa_nat hpre (o := 11801) (by omega)
    have hzm : Mapped st1.data.dmem (Memcpy.zone st1.data) 48 ∧ NoWrap (Memcpy.zone st1.data) 48 :=
      part_ok hpre.stk.wMap hpre.stk.wNw hk1 (by rw [hz, n4]; omega_only [n2, hkl, hkn])
        (by rw [hz, n4]; omega_only [n2, hkl, hkn])
    have hdm := FvPNode.frm hpre hk1 (o := 6161) (n := 223) (by omega) (by omega)
    have hsm := FvPNode.frm hpre hk1 (o := 11801) (n := 223) (by omega) (by omega)
    have pre : Memcpy.Pre st1.data :=
      { dMap := by rw [hdi, hdx]; exact hdm.1
        dNw := by rw [hdi, hdx]; exact hdm.2
        sMap := by rw [hsi, hdx]; exact hsm.1
        sNw := by rw [hsi, hdx]; exact hsm.2
        ds := by rw [hdi, hsi, hdx, Apart, fd, fs]; omega_only [n2, hkl, hkn]
        zMap := hzm.1
        zNw := hzm.2
        dz := by rw [hdi, hdx, Apart, fd, hz]; omega_only [n2, hkl, hkn]
        sz := by rw [hsi, hdx, Apart, fs, hz]; omega_only [n2, hkl, hkn]
        al := by rw [hsp2, h8]; omega_only [n2, hkl, hkn, hal]
        df := hm1.df.trans (hsv.2.2.trans ha.df) }
    refine call_leaf hpc1 hmc pre fun st2 hpc2 hsp2' hpost2 => ?_
    obtain ⟨hcpy, -, hso2, hsv2⟩ := hpost2
    rw [hdi, hsi, hdx] at hcpy
    rw [hdi, hdx] at hso2
    refine cont st2 hpc2 (by rw [hsp2', hsp2]; exact BitVec.sub_add_cancel _ _)
      (hsv2.2.2.trans (hm1.df.trans (hsv.2.2.trans (ha.df.trans hpre.stk.df.symm))))
      ((hm1.kept hwf).trans hsv2.2.1) ((hs1.trans hso2).mono fun q hq => ?_)
      (fun i hi => (getB hcpy hsm.1 (hdm.1.of_kept hsv2.2.1) i hi).trans (hs1 _ fun hq => ?_))
      ((hsv2.1 .rbx rfl).trans ((hm1.regs .rbx _ bx).trans ((E_base _ _ _ _).trans (fa_ptr m 6161))))
      (fun t ht => by
        rw [show reg st2.data .r14 = reg st1.data .r14 from hsv2.1 .r14 rfl,
          show reg st1.data .r14 = _ from hm1.regs .r14 _ r14,
          byteSrc_eval (show byteSrc (.load 0 11808 8) t = some (0, 11808 + t) by simp [byteSrc, ht])]
        show (st'.data.dmem.get? (G m - 16#64 + BitVec.ofNat 64 (11808 + t))).getD 0 = _
        rw [show 11808 + t = 11792 + t + 16 by omega, fa_ptr])
      (by
        rw [show reg st2.data .rbp = reg st1.data .rbp from hsv2.1 .rbp rfl,
          show reg st1.data .rbp = _ from hm1.regs .rbp _ rbp, byteSrc_eval (show byteSrc (.bin .merge .W8 (.reg .rbp)
          (.un .trunc .W8 (.load 0 11816 1))) 0 = some (0, 11816) by decide)]
        show (st'.data.dmem.get? (G m - 16#64 + BitVec.ofNat 64 11816)).getD 0 = _
        rw [show 11816 = 11800 + 16 by rfl, fa_ptr])
    · rcases hq with hq | hq | hq
      · refine .inr ⟨fz_lo hpre ?_ ?_, fun h => ?_, fun h => ?_, ?_⟩ <;>
          rw [inRange_iff (by rw [h8]; omega_only [n2, n3, hkl, hkn]), h8] at hq
        · omega_only [hq, n2, hkl, hkn]
        · omega_only [hq, n2, hkl, hkn]
        · have f := FvPNode.fa_nat hpre (o := 6152) (by omega)
          rw [inRange_iff (by rw [f]; omega_only [n2, n3, hkl, hkn]), f] at h; omega_only [h, hq, n2, hkl, hkn]
        · obtain ⟨-, -, -, n4', -, -, -, -, n9, -⟩ := nums hpre
          rw [inRange_iff base_nw] at h; rw [n4'] at n9; omega_only [h, hq, n9, n2, hkl, hkn]
        · exact win_data hpre (by rw [n4]; omega_only [hq, n2, hkl, hkn])
      · exact .inl hq
      · rw [inRange_iff (hzm.2.mono (by decide)), hz] at hq
        refine .inr ⟨fz_lo hpre (by omega_only [hq, n2, hkl, hkn]) (by omega_only [hq, n2, hkl, hkn]),
          fun h => ?_, fun h => ?_, win_data hpre (by rw [n4]; omega_only [hq, n2, hkl, hkn])⟩
        · have f := FvPNode.fa_nat hpre (o := 6152) (by omega)
          rw [inRange_iff (by rw [f]; omega_only [n2, n3, hkl, hkn]), f] at h; omega_only [h, hq, n2, hkl, hkn]
        · obtain ⟨-, -, -, n4', -, -, -, -, n9, -⟩ := nums hpre
          rw [inRange_iff base_nw] at h; rw [n4'] at n9; omega_only [h, hq, n9, n2, hkl, hkn]
    · rw [inRange_iff (by rw [h8]; omega_only [n2, n3, hkl, hkn]), h8,
        toNat_add_ofNat _ _ (by rw [fs]; omega_only [n2, n3, hkl, hkn, hi]), fs] at hq
      all_goals omega_only [hq, hi, n2, hkl, hkn]

end

end

end X86.Pilot.FvPHd
