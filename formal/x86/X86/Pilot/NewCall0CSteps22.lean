module

public import X86.Pilot.NewCall0CSteps21
import all X86.Pilot.NewCall0CW1661
public meta import X86.Code.F.New_call
public meta import X86.Sym

/-!
# `New_call`: the bus's layers, the challenge back in RAX, RDX (1703, 1717)

`s1703`: back from `grow_one`, the challenge from R15, R13 to RAX, RDX (1705). `s1717`: back from `memmove`, from
R13 and frame 88 (1719). `LyIn.same`: the samples' loop facts with the same memory.
-/

namespace X86.Pilot.NewCall0CSteps22

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call X86.Pilot.NewCall0Model
  X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0CCuts X86.Pilot.NewCall0CComp X86.Pilot.NewCall0CKit
  X86.Pilot.NewCall0CW1661 X86.Pilot.NewCall0CModel X86.Pilot.NewCall0XKit X86.Pilot.NewCall0CSteps12
  X86.Pilot.NewCall0CSteps17 X86.Pilot.NewCall0CSteps19

@[expose] public section

variable [AllocModel] [XHost] {m : MachineData} {i : Nat} {d0 : DataMem}

omit [XHost] in
theorem _root_.X86.Pilot.NewCall0CCuts.LyIn.same {t s l : Nat} {pt : List E} {x : WS} {r : List E × WS} {y : WS}
    {st st' : MachineState} (h : LyIn m i d0 t s l pt x r y st) (he : st'.data.dmem = st.data.dmem)
    (hbx : st'.data.regs.get64 .rbx = st.data.regs.get64 .rbx) : LyIn m i d0 t s l pt x r y st' := by
  obtain ⟨h1, h2, h3, h4, h80, h56, h104, hV, hva⟩ := h
  exact ⟨h1, h2, h3, h4, by rw [he]; exact h80, by rw [he]; exact h56, by rw [he]; exact h104, hV.same he hbx,
    va_same hva he⟩

/-- **Back from `grow_one`** (1703 to 1705). -/
theorem s1703 {k : Nat} (hp : Placed code k) : S1703 k := by
  intro m hpre hc i d0 ts st h0 hX
  let E := Env.ofMachine st.data [(R m, 3392)] (fun _ => 0) 0
  have hwf : E.WF := env0 hpre hX.cb.cf.kept _
  have hm : Match E S1703c st.data := mS hpre hX.cb _
  obtain ⟨l, pt, x, r, y, hin, h14, hbp, hV2, hcap, hT, hch⟩ := hX.ly
  ok_split w1703c_ok with kp0 ax0 dx0 sp0 mem0 rg0
  walk_open hp w1703c hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
  have he := hm1.dmem_eq hwf mem0
  have hbx : st1.data.regs.get64 .rbx = st.data.regs.get64 .rbx := reg_all hm1 kp0 (q := .rbx) (by simp)
  exact .done _ ⟨hpc1, cb_dmem hX.cb he hm1.df ((reg_of hm1 sp0).trans (eval_ptr rfl 16)), hX.lt,
    ⟨l, pt, x, r, y, hin.same he hbx, (reg_all hm1 kp0 (q := .r14) (by simp)).trans h14,
      (reg_all hm1 kp0 (q := .rbp) (by simp)).trans hbp, hV2.same he hbx, by rw [he]; exact hcap,
      by rw [he]; exact hT, by rw [(reg_of hm1 ax0).trans rfl, (reg_of hm1 dx0).trans rfl]; exact hch⟩,
    hX.y4, hX.dp, hX.hs.same he hbx (reg_all hm1 kp0 (q := .r12) (by simp))⟩

/-- **Back from `memmove`** (1717 to 1719). -/
theorem s1717 {k : Nat} (hp : Placed code k) : S1717 k := by
  intro m hpre hc i d0 ts st h0 hX
  let E := Env.ofMachine st.data [(R m, 3392)] (fun _ => 0) 0
  have hwf : E.WF := env0 hpre hX.cb.cf.kept _
  have hm : Match E S1717c st.data := mS hpre hX.cb _
  have hmR := (mapR hpre hX.cb.cf.kept).1
  obtain ⟨l, pt, x, r, y, w, hin, h14, hbp, hH, hcap, hel, h15, hT, hch⟩ := hX.ly
  ok_split w1717c_ok with kp0 ax0 dx0 sp0 mem0 rg0
  walk_open hp w1717c hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
  have he := hm1.dmem_eq hwf mem0
  have hbx : st1.data.regs.get64 .rbx = st.data.regs.get64 .rbx := reg_all hm1 kp0 (q := .rbx) (by simp)
  exact .done _ ⟨hpc1, cb_dmem hX.cb he hm1.df ((reg_of hm1 sp0).trans (eval_ptr rfl 16)), hX.lt,
    ⟨l, pt, x, r, y, w, hin.same he hbx, (reg_all hm1 kp0 (q := .r14) (by simp)).trans h14,
      (reg_all hm1 kp0 (q := .rbp) (by simp)).trans hbp, hH.same he hbx, by rw [he]; exact hcap,
      by rw [he]; exact hel, by rw [he]; exact (reg_all hm1 kp0 (q := .r15) (by simp)).trans h15,
      by rw [he]; exact hT,
      by rw [(reg_of hm1 ax0).trans rfl, (reg_of hm1 dx0).trans (load_eq (r := 0) rfl hmR (by decide))]; exact hch⟩,
    hX.y4, hX.dp, hX.hs.same he hbx (reg_all hm1 kp0 (q := .r12) (by simp))⟩

end

end X86.Pilot.NewCall0CSteps22
