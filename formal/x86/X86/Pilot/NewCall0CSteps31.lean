module

public import X86.Pilot.NewCall0CSteps30
public import X86.Pilot.NewCall0CW1788
import all X86.Pilot.NewCall0CW1788
public meta import X86.Code.F.New_call
public meta import X86.Sym

/-!
# `New_call`: an error past the bus (1790)

`s1790`: RBP one, R13 the frame's 1247; with the point's capacity (R14) zero to the heights' free (1615), else the
point's block (frame 56) freed (`vfree`), back at 1798.
-/

namespace X86.Pilot.NewCall0CSteps31

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call X86.Pilot.NewCall0Model
  X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0CCuts X86.Pilot.NewCall0CComp X86.Pilot.NewCall0CKit
  X86.Pilot.NewCall0CW1788 X86.Pilot.NewCall0CModel X86.Pilot.NewCall0XKit X86.Pilot.NewCall0CSteps12
  X86.Pilot.NewCall0CSteps17 X86.Pilot.NewCall0CSteps21

@[expose] public section

variable [AllocModel] [XHost]

/-- **An error past the bus** (1790 to 1615 or 1798). -/
theorem s1790 {k : Nat} (hp : Placed code k) (hfree : Spec (Labels.label "free") FreePre FreePost) : S1790 k := by
  intro m hpre hc i d0 _ st h0 hX
  let E := Env.ofMachine st.data [(R m, 3392)] (fun _ => 0) (Host.addrOf (k + 1798)).toBitVec
  have hwf : E.WF := env0 hpre hX.cb.cf.kept _
  have hm : Match E S1790c st.data := mS hpre hX.cb _
  have hmR := (mapR hpre hX.cb.cf.kept).1
  obtain ⟨n, hV⟩ := hX.v1
  ok_split w1790c_ok with kp0 di0 bp0 r130 sp0 mem0 rg0 kp1 di1 bp1 r131 sp1 ra1 rg1 ww1
  walk_open hp w1790c hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
  · -- capacity zero
    have he := hm1.dmem_eq hwf mem0
    have hbx : st1.data.regs.get64 .rbx = st.data.regs.get64 .rbx := reg_all hm1 kp0 (q := .rbx) (by simp)
    have hdi : st1.data.regs.get64 .rdi = word st.data.dmem (R m + BitVec.ofNat 64 32) :=
      (reg_of hm1 di0).trans (load_eq (r := 0) rfl hmR (by decide))
    exact .done _ (.inl ⟨hpc1, cb_dmem hX.cb he hm1.df ((reg_of hm1 sp0).trans (eval_ptr rfl 16)),
      (reg_of hm1 r130).trans (eval_ptr rfl 1247), (reg_of hm1 bp0).trans rfl, hX.nr,
      by rw [he, hbx]; exact hX.blk, by rw [he, hdi]; exact hX.hb, by rw [hbx, hdi]; exact hX.ap⟩)
  · have h := hc1.1
    change CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (st.data.regs.get64 .r14) (st.data.regs.get64 .r14))
      (BitVec.ofNat 64 0) = false at h
    rw [hX.r14] at h
    simp only [BinOp.apply, BitVec.and_self] at h
    exact vfree hfree hpre hX.cb hV (cap_ne h) hX.blk hX.hb hX.ap (frR hm1 hwf ww1 (r := 0) rfl (by decide))
      (hm1.kept hwf) hm1.df ((reg_of hm1 sp1).trans (eval_ptr rfl 8))
      ((reg_of hm1 di1).trans ((load_eq (r := 0) rfl hmR (by decide)).trans (hX.w56.trans ptr_w.symm)))
      (reg_all hm1 kp1 (q := .rbx) (by simp)) hpc1
      fun st2 hpc2 hB2 hcs hblk hhb hap _ => .done _ (.inr ⟨hpc2, hB2,
        (hcs .r13 rfl).trans ((reg_of hm1 r131).trans (eval_ptr rfl 1247)), (hcs .rbp rfl).trans (reg_of hm1 bp1),
        hX.nr, hblk, hhb, hap⟩)

end

end X86.Pilot.NewCall0CSteps31
