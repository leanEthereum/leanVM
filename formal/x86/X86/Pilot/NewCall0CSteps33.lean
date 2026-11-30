module

public import X86.Pilot.NewCall0CSteps32
import all X86.Pilot.NewCall0CW1788
public meta import X86.Code.F.New_call
public meta import X86.Sym

/-!
# `New_call`: the tables' columns (1820, 1825)

`s1820`: table `w - 2`'s width (frame `592 + 8 w`) to `skip_scalars` (`call1820`, one walk per table); `s1825`:
an error to 1790, the next table, or past the last the public input's `sample` (1833). `TQ.same`: `TQ` through no
write. Written by `scratchpad/nc0c/gens1820.py`.
-/

namespace X86.Pilot.NewCall0CSteps33

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call X86.Pilot.NewCall0Model
  X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0CCuts X86.Pilot.NewCall0CComp X86.Pilot.NewCall0CKit
  X86.Pilot.NewCall0CW1788 X86.Pilot.NewCall0CModel X86.Pilot.NewCall0XKit X86.Pilot.NewCall0CSteps12

@[expose] public section

variable [AllocModel] [XHost]

omit [XHost] in
/-- **`TQ` through no write**. -/
theorem _root_.X86.Pilot.NewCall0CCuts.TQ.same {m : MachineData} (hpre : Pre m) {i : Nat} {d0 : DataMem}
    {st st' : MachineState} (hB : CB m i d0 st) {r : List E × WS} {v : WS} (h : TQ m i d0 r v st)
    (he : st'.data.dmem = st.data.dmem) (hbx : st'.data.regs.get64 .rbx = st.data.regs.get64 .rbx)
    (h14 : st'.data.regs.get64 .r14 = st.data.regs.get64 .r14)
    (hbp : st'.data.regs.get64 .rbp = st.data.regs.get64 .rbp) : TQ m i d0 r v st' :=
  h.keep hpre hB (Y := fun _ => False) (fun q _ => by rw [he]) (fun _ hq => hq.elim) (fun q hq => by rw [he]; exact hq)
    (by rw [he]) hbx h14 hbp

/-- **Table `w - 2`'s `skip_scalars`** from a walk's leaf writing its return slot. -/
theorem call1820 {k : Nat}
    (hsk : Spec (Labels.label X86.Code.F.Skip_scalars.sym) SkipScalars.PreImg SkipScalars.Post)
    {m : MachineData} (hpre : Pre m) (hc : PC m)
    {i : Nat} {d0 : DataMem} (h0 : M0 m i d0) {w : Nat} {st st1 : MachineState} {env : Env}
    (hX : X1820 k m i d0 w st) (hf1 : SameOutside st.data.dmem st1.data.dmem (InLim m [(0, 8, 16)]))
    (hk1 : Kept st.data.dmem st1.data.dmem) (hdf1 : st1.data.df = st.data.df)
    (hsp1 : rspOf st1.data = R m + BitVec.ofNat 64 8) (hrdi : reg st1.data .rdi = T m)
    (hrsi : reg st1.data .rsi = BitVec.ofNat 64 (tableW.getD (w - 2) 0))
    (hbx : st1.data.regs.get64 .rbx = st.data.regs.get64 .rbx)
    (h13 : st1.data.regs.get64 .r13 = st.data.regs.get64 .r13)
    (h14 : st1.data.regs.get64 .r14 = st.data.regs.get64 .r14)
    (hbp : st1.data.regs.get64 .rbp = st.data.regs.get64 .rbp)
    (h15 : st1.data.regs.get64 .r15 = BitVec.ofNat 64 w)
    (hpc : Stop.Ok env k st1 (.call X86.Code.F.Skip_scalars.sym 1825)) :
    Eventually (stepX) (fun st => X1825 k m i d0 w st) st1 := by
  obtain ⟨g0, -, g2, g3, -, -, g6⟩ := geo hpre
  have hK : KS = 65536 := rfl
  obtain ⟨r, v, x, hTQ, hx, hT⟩ := hX.tq
  have hw := hX.w8
  have e : tqW m i v (w - 1) = skS (cIn m i).z (tableW.getD (w - 2) 0) x := by
    rw [show w - 1 = w - 2 + 1 by omega, tqW_succ m i v (by omega), hx]
    rfl
  have hc64 : tableW.getD (w - 2) 0 < 2 ^ 64 := by
    rcases (show w - 2 = 0 ∨ w - 2 = 1 ∨ w - 2 = 2 ∨ w - 2 = 3 ∨ w - 2 = 4 ∨ w - 2 = 5 by omega) with
      h | h | h | h | h | h <;> rw [h] <;> decide
  refine sk_call hsk hpre hc h0 hX.cb hT (lim := [(0, 8, 16)]) (by decide) hf1 hk1 hdf1 hsp1 hrdi hrsi hc64 hpc
    fun st2 hpc2 hB2 hcs hf2 _ hk2 hlv2 hok her => .done _ ⟨hpc2, hB2, hX.lt,
      (hcs .r13 rfl).trans (h13.trans hX.r13), hw, (hcs .r15 rfl).trans h15,
      ⟨r, v, hTQ.keep hpre hX.cb hf2 (fun q hq => .inl (hq.elim (tqok_lim hpre (lim := [(0, 8, 16)]) (by decide))
        (tqok_skw hpre))) hk2 hlv2 ((hcs .rbx rfl).trans hbx) ((hcs .r14 rfl).trans h14) ((hcs .rbp rfl).trans hbp),
        fun y hy => hok y (by rw [e] at hy; exact hy), fun hn => by rw [her (by rw [e] at hn; exact hn)]; decide⟩,
      fun j hj => ?_⟩
  rw [← hX.tw j hj]
  exact keepW hf2 (by rw [r_off hpre (by omega)]; omega) fun q hq => by
    rw [r_off hpre (by omega)]
    rcases hq with hq | hq
    · have := inLim1 hq
      omega
    · unfold SkW at hq
      omega

/-- **Table 0's columns**. -/
theorem s1820_2 {k : Nat} (hp : Placed code k)
    (hsk : Spec (Labels.label X86.Code.F.Skip_scalars.sym) SkipScalars.PreImg SkipScalars.Post)
    {m : MachineData} (hpre : Pre m) (hc : PC m) {i : Nat} {d0 : DataMem} (h0 : M0 m i d0) {st : MachineState}
    (hX : X1820 k m i d0 2 st) :
    Eventually (stepX) (fun st => X1825 k m i d0 2 st) st := by
  obtain ⟨g0, -, -, -, -, g5, g6⟩ := geo hpre
  let E := Env.ofMachine st.data [(R m, 3392)] (fun _ => 0) (Host.addrOf (k + 1825)).toBitVec
  have hwf : E.WF := env0 hpre hX.cb.cf.kept _
  have hm : Match E S1820_2 st.data := by
    have h0' : Match E (init [3392] [(.r15, .lit 2), (.rsp, .ptr 0 16)]) st.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨hX.r15.trans (by rfl), hX.cb.rsp.trans (eval_ptr rfl 16).symm, trivial⟩ trivial
        trivial trivial
    exact h0'.withAlign (r := 0) (k := 4) (by rw [Env.base_eq (b := R m) (n := 3392) rfl]; omega_only [g5])
  have hmR := (mapR hpre hX.cb.cf.kept).1
  have ht := hX.tw 0 (by decide)
  rw [show 608 + 8 * 0 = 608 from rfl] at ht
  ok_split w1820_2_ok with kp0 r150 si0 di0 sp0 ra0 rg0 ww0
  walk_open hp w1820_2 hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
  exact call1820 hsk hpre hc h0 hX (frR hm1 hwf ww0 (r := 0) rfl (by decide)) (hm1.kept hwf) hm1.df
    ((reg_of hm1 sp0).trans (eval_ptr rfl 8)) ((reg_of hm1 di0).trans (eval_ptr rfl 1232))
    ((reg_of hm1 si0).trans ((load_eq (r := 0) rfl hmR (by decide)).trans ht))
    (reg_all hm1 kp0 (q := .rbx) (by simp)) (reg_all hm1 kp0 (q := .r13) (by simp))
    (reg_all hm1 kp0 (q := .r14) (by simp)) (reg_all hm1 kp0 (q := .rbp) (by simp)) ((reg_of hm1 r150).trans rfl) hpc1

/-- **Table 1's columns**. -/
theorem s1820_3 {k : Nat} (hp : Placed code k)
    (hsk : Spec (Labels.label X86.Code.F.Skip_scalars.sym) SkipScalars.PreImg SkipScalars.Post)
    {m : MachineData} (hpre : Pre m) (hc : PC m) {i : Nat} {d0 : DataMem} (h0 : M0 m i d0) {st : MachineState}
    (hX : X1820 k m i d0 3 st) :
    Eventually (stepX) (fun st => X1825 k m i d0 3 st) st := by
  obtain ⟨g0, -, -, -, -, g5, g6⟩ := geo hpre
  let E := Env.ofMachine st.data [(R m, 3392)] (fun _ => 0) (Host.addrOf (k + 1825)).toBitVec
  have hwf : E.WF := env0 hpre hX.cb.cf.kept _
  have hm : Match E S1820_3 st.data := by
    have h0' : Match E (init [3392] [(.r15, .lit 3), (.rsp, .ptr 0 16)]) st.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨hX.r15.trans (by rfl), hX.cb.rsp.trans (eval_ptr rfl 16).symm, trivial⟩ trivial
        trivial trivial
    exact h0'.withAlign (r := 0) (k := 4) (by rw [Env.base_eq (b := R m) (n := 3392) rfl]; omega_only [g5])
  have hmR := (mapR hpre hX.cb.cf.kept).1
  have ht := hX.tw 1 (by decide)
  rw [show 608 + 8 * 1 = 616 from rfl] at ht
  ok_split w1820_3_ok with kp0 r150 si0 di0 sp0 ra0 rg0 ww0
  walk_open hp w1820_3 hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
  exact call1820 hsk hpre hc h0 hX (frR hm1 hwf ww0 (r := 0) rfl (by decide)) (hm1.kept hwf) hm1.df
    ((reg_of hm1 sp0).trans (eval_ptr rfl 8)) ((reg_of hm1 di0).trans (eval_ptr rfl 1232))
    ((reg_of hm1 si0).trans ((load_eq (r := 0) rfl hmR (by decide)).trans ht))
    (reg_all hm1 kp0 (q := .rbx) (by simp)) (reg_all hm1 kp0 (q := .r13) (by simp))
    (reg_all hm1 kp0 (q := .r14) (by simp)) (reg_all hm1 kp0 (q := .rbp) (by simp)) ((reg_of hm1 r150).trans rfl) hpc1

/-- **Table 2's columns**. -/
theorem s1820_4 {k : Nat} (hp : Placed code k)
    (hsk : Spec (Labels.label X86.Code.F.Skip_scalars.sym) SkipScalars.PreImg SkipScalars.Post)
    {m : MachineData} (hpre : Pre m) (hc : PC m) {i : Nat} {d0 : DataMem} (h0 : M0 m i d0) {st : MachineState}
    (hX : X1820 k m i d0 4 st) :
    Eventually (stepX) (fun st => X1825 k m i d0 4 st) st := by
  obtain ⟨g0, -, -, -, -, g5, g6⟩ := geo hpre
  let E := Env.ofMachine st.data [(R m, 3392)] (fun _ => 0) (Host.addrOf (k + 1825)).toBitVec
  have hwf : E.WF := env0 hpre hX.cb.cf.kept _
  have hm : Match E S1820_4 st.data := by
    have h0' : Match E (init [3392] [(.r15, .lit 4), (.rsp, .ptr 0 16)]) st.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨hX.r15.trans (by rfl), hX.cb.rsp.trans (eval_ptr rfl 16).symm, trivial⟩ trivial
        trivial trivial
    exact h0'.withAlign (r := 0) (k := 4) (by rw [Env.base_eq (b := R m) (n := 3392) rfl]; omega_only [g5])
  have hmR := (mapR hpre hX.cb.cf.kept).1
  have ht := hX.tw 2 (by decide)
  rw [show 608 + 8 * 2 = 624 from rfl] at ht
  ok_split w1820_4_ok with kp0 r150 si0 di0 sp0 ra0 rg0 ww0
  walk_open hp w1820_4 hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
  exact call1820 hsk hpre hc h0 hX (frR hm1 hwf ww0 (r := 0) rfl (by decide)) (hm1.kept hwf) hm1.df
    ((reg_of hm1 sp0).trans (eval_ptr rfl 8)) ((reg_of hm1 di0).trans (eval_ptr rfl 1232))
    ((reg_of hm1 si0).trans ((load_eq (r := 0) rfl hmR (by decide)).trans ht))
    (reg_all hm1 kp0 (q := .rbx) (by simp)) (reg_all hm1 kp0 (q := .r13) (by simp))
    (reg_all hm1 kp0 (q := .r14) (by simp)) (reg_all hm1 kp0 (q := .rbp) (by simp)) ((reg_of hm1 r150).trans rfl) hpc1

/-- **Table 3's columns**. -/
theorem s1820_5 {k : Nat} (hp : Placed code k)
    (hsk : Spec (Labels.label X86.Code.F.Skip_scalars.sym) SkipScalars.PreImg SkipScalars.Post)
    {m : MachineData} (hpre : Pre m) (hc : PC m) {i : Nat} {d0 : DataMem} (h0 : M0 m i d0) {st : MachineState}
    (hX : X1820 k m i d0 5 st) :
    Eventually (stepX) (fun st => X1825 k m i d0 5 st) st := by
  obtain ⟨g0, -, -, -, -, g5, g6⟩ := geo hpre
  let E := Env.ofMachine st.data [(R m, 3392)] (fun _ => 0) (Host.addrOf (k + 1825)).toBitVec
  have hwf : E.WF := env0 hpre hX.cb.cf.kept _
  have hm : Match E S1820_5 st.data := by
    have h0' : Match E (init [3392] [(.r15, .lit 5), (.rsp, .ptr 0 16)]) st.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨hX.r15.trans (by rfl), hX.cb.rsp.trans (eval_ptr rfl 16).symm, trivial⟩ trivial
        trivial trivial
    exact h0'.withAlign (r := 0) (k := 4) (by rw [Env.base_eq (b := R m) (n := 3392) rfl]; omega_only [g5])
  have hmR := (mapR hpre hX.cb.cf.kept).1
  have ht := hX.tw 3 (by decide)
  rw [show 608 + 8 * 3 = 632 from rfl] at ht
  ok_split w1820_5_ok with kp0 r150 si0 di0 sp0 ra0 rg0 ww0
  walk_open hp w1820_5 hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
  exact call1820 hsk hpre hc h0 hX (frR hm1 hwf ww0 (r := 0) rfl (by decide)) (hm1.kept hwf) hm1.df
    ((reg_of hm1 sp0).trans (eval_ptr rfl 8)) ((reg_of hm1 di0).trans (eval_ptr rfl 1232))
    ((reg_of hm1 si0).trans ((load_eq (r := 0) rfl hmR (by decide)).trans ht))
    (reg_all hm1 kp0 (q := .rbx) (by simp)) (reg_all hm1 kp0 (q := .r13) (by simp))
    (reg_all hm1 kp0 (q := .r14) (by simp)) (reg_all hm1 kp0 (q := .rbp) (by simp)) ((reg_of hm1 r150).trans rfl) hpc1

/-- **Table 4's columns**. -/
theorem s1820_6 {k : Nat} (hp : Placed code k)
    (hsk : Spec (Labels.label X86.Code.F.Skip_scalars.sym) SkipScalars.PreImg SkipScalars.Post)
    {m : MachineData} (hpre : Pre m) (hc : PC m) {i : Nat} {d0 : DataMem} (h0 : M0 m i d0) {st : MachineState}
    (hX : X1820 k m i d0 6 st) :
    Eventually (stepX) (fun st => X1825 k m i d0 6 st) st := by
  obtain ⟨g0, -, -, -, -, g5, g6⟩ := geo hpre
  let E := Env.ofMachine st.data [(R m, 3392)] (fun _ => 0) (Host.addrOf (k + 1825)).toBitVec
  have hwf : E.WF := env0 hpre hX.cb.cf.kept _
  have hm : Match E S1820_6 st.data := by
    have h0' : Match E (init [3392] [(.r15, .lit 6), (.rsp, .ptr 0 16)]) st.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨hX.r15.trans (by rfl), hX.cb.rsp.trans (eval_ptr rfl 16).symm, trivial⟩ trivial
        trivial trivial
    exact h0'.withAlign (r := 0) (k := 4) (by rw [Env.base_eq (b := R m) (n := 3392) rfl]; omega_only [g5])
  have hmR := (mapR hpre hX.cb.cf.kept).1
  have ht := hX.tw 4 (by decide)
  rw [show 608 + 8 * 4 = 640 from rfl] at ht
  ok_split w1820_6_ok with kp0 r150 si0 di0 sp0 ra0 rg0 ww0
  walk_open hp w1820_6 hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
  exact call1820 hsk hpre hc h0 hX (frR hm1 hwf ww0 (r := 0) rfl (by decide)) (hm1.kept hwf) hm1.df
    ((reg_of hm1 sp0).trans (eval_ptr rfl 8)) ((reg_of hm1 di0).trans (eval_ptr rfl 1232))
    ((reg_of hm1 si0).trans ((load_eq (r := 0) rfl hmR (by decide)).trans ht))
    (reg_all hm1 kp0 (q := .rbx) (by simp)) (reg_all hm1 kp0 (q := .r13) (by simp))
    (reg_all hm1 kp0 (q := .r14) (by simp)) (reg_all hm1 kp0 (q := .rbp) (by simp)) ((reg_of hm1 r150).trans rfl) hpc1

/-- **Table 5's columns**. -/
theorem s1820_7 {k : Nat} (hp : Placed code k)
    (hsk : Spec (Labels.label X86.Code.F.Skip_scalars.sym) SkipScalars.PreImg SkipScalars.Post)
    {m : MachineData} (hpre : Pre m) (hc : PC m) {i : Nat} {d0 : DataMem} (h0 : M0 m i d0) {st : MachineState}
    (hX : X1820 k m i d0 7 st) :
    Eventually (stepX) (fun st => X1825 k m i d0 7 st) st := by
  obtain ⟨g0, -, -, -, -, g5, g6⟩ := geo hpre
  let E := Env.ofMachine st.data [(R m, 3392)] (fun _ => 0) (Host.addrOf (k + 1825)).toBitVec
  have hwf : E.WF := env0 hpre hX.cb.cf.kept _
  have hm : Match E S1820_7 st.data := by
    have h0' : Match E (init [3392] [(.r15, .lit 7), (.rsp, .ptr 0 16)]) st.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨hX.r15.trans (by rfl), hX.cb.rsp.trans (eval_ptr rfl 16).symm, trivial⟩ trivial
        trivial trivial
    exact h0'.withAlign (r := 0) (k := 4) (by rw [Env.base_eq (b := R m) (n := 3392) rfl]; omega_only [g5])
  have hmR := (mapR hpre hX.cb.cf.kept).1
  have ht := hX.tw 5 (by decide)
  rw [show 608 + 8 * 5 = 648 from rfl] at ht
  ok_split w1820_7_ok with kp0 r150 si0 di0 sp0 ra0 rg0 ww0
  walk_open hp w1820_7 hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
  exact call1820 hsk hpre hc h0 hX (frR hm1 hwf ww0 (r := 0) rfl (by decide)) (hm1.kept hwf) hm1.df
    ((reg_of hm1 sp0).trans (eval_ptr rfl 8)) ((reg_of hm1 di0).trans (eval_ptr rfl 1232))
    ((reg_of hm1 si0).trans ((load_eq (r := 0) rfl hmR (by decide)).trans ht))
    (reg_all hm1 kp0 (q := .rbx) (by simp)) (reg_all hm1 kp0 (q := .r13) (by simp))
    (reg_all hm1 kp0 (q := .r14) (by simp)) (reg_all hm1 kp0 (q := .rbp) (by simp)) ((reg_of hm1 r150).trans rfl) hpc1

/-- **From 1820**: the step by the table. -/
theorem s1820 {k : Nat} (hp : Placed code k)
    (hsk : Spec (Labels.label X86.Code.F.Skip_scalars.sym) SkipScalars.PreImg SkipScalars.Post) : S1820 k := by
  intro m hpre hc i d0 w st h0 hX
  have hw := hX.w8
  rcases (show w = 2 ∨ w = 3 ∨ w = 4 ∨ w = 5 ∨ w = 6 ∨ w = 7 by omega) with rfl | rfl | rfl | rfl | rfl | rfl
  · exact s1820_2 hp hsk hpre hc h0 hX
  · exact s1820_3 hp hsk hpre hc h0 hX
  · exact s1820_4 hp hsk hpre hc h0 hX
  · exact s1820_5 hp hsk hpre hc h0 hX
  · exact s1820_6 hp hsk hpre hc h0 hX
  · exact s1820_7 hp hsk hpre hc h0 hX

end

end X86.Pilot.NewCall0CSteps33
