module

public import X86.Pilot.NewCall0CSk
public import X86.Pilot.NewCall0CHsE
public import X86.Pilot.NewCall0CKit2
public import X86.Pilot.NewCall0CSteps
import all X86.Pilot.NewCall0CW1296
public meta import X86.Code.F.New_call
public meta import X86.Sym

/-!
# `New_call`: the stack's words (1296), iterations 0 to 4

The loop adds `stackedW[c] << heights[c]` to the words (`acc1296`, by `wsum_succ`); iterations 0 to 4 return to the
loop's head (`x1296_next`). Written by `scratchpad/nc0c/gens1296.py`.
-/

namespace X86.Pilot.NewCall0CSteps10

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call X86.Pilot.NewCall0Model
  X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0CCuts X86.Pilot.NewCall0CComp X86.Pilot.NewCall0CKit
  X86.Pilot.NewCall0CW1296 X86.Pilot.NewCall0CModel X86.Pilot.NewCall0XKit

@[expose] public section

variable [AllocModel] [XHost]

/-- The loop's environment: the frame, the heights (RDI), the stacked widths' table. -/
theorem env1296 {k : Nat} {m : MachineData} (hpre : Pre m) (hc : PC m) {i : Nat} {d0 : DataMem} {c : Nat}
    {st : MachineState} (hX : X1296 k m i d0 c st) (ret : BitVec 64) :
    (Env.ofMachine st.data [(R m, 3392), (st.data.regs.get64 .rdi, 48), (KeccakF.tbl swL, 48)] (fun _ => 0)
      ret).WF := by
  obtain ⟨g0, -, g2, g3, g4, g5, g6⟩ := geo hpre
  have hK : KS = 65536 := rfl
  obtain ⟨hmR, hnR⟩ := mapR hpre hX.cb.cf.kept
  have hFB := hX.hb
  have hpR := apart_fresh (by decide) (by decide) hFB.nw hFB.fresh (mapR hpre hX.cb.k0).1
  unfold Apart at hpR
  have hfK := hc.sw.K (by decide)
  unfold Apart at hfK
  have hpL := apart_fresh (by decide) (by decide) hFB.nw hFB.fresh (hc.sw.M.of_kept hX.cb.k0)
  unfold Apart at hpL
  env_with [⟨hmR, hnR⟩, ⟨hFB.map, hFB.nw⟩, ⟨hc.sw.M.of_kept (hX.cb.k0.trans hX.cb.kp), hc.sw.N⟩]
    [hpR, hpL, hfK, g0, g2, g3, g4, hK]

/-- The loop's start state matched. -/
theorem m1296 {k : Nat} {m : MachineData} (hpre : Pre m) {i : Nat} {d0 : DataMem} {c : Nat}
    {st : MachineState} (hX : X1296 k m i d0 c st) (ret : BitVec 64) :
    Match (Env.ofMachine st.data [(R m, 3392), (st.data.regs.get64 .rdi, 48), (KeccakF.tbl swL, 48)] (fun _ => 0)
      ret) (((init [3392, 48, 48] [(.rcx, .lit (8 * c)), (.r13, .ptr 0 1247), (.rsp, .ptr 0 16)]
        [(".Lanon.3825c34f5a8ce124acc549245dc313b3.128", 2)]).withAlign 0 4).withAlias (.reg .rdi) 1 0) st.data := by
  obtain ⟨g0, -, -, -, -, g5, g6⟩ := geo hpre
  have h0 : Match (Env.ofMachine st.data [(R m, 3392), (st.data.regs.get64 .rdi, 48), (KeccakF.tbl swL, 48)]
      (fun _ => 0) ret) (init [3392, 48, 48] [(.rcx, .lit (8 * c)), (.r13, .ptr 0 1247), (.rsp, .ptr 0 16)]
      [(".Lanon.3825c34f5a8ce124acc549245dc313b3.128", 2)]) st.data :=
    match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨hX.rcx.trans (by rfl), hX.r13.trans (eval_ptr rfl 1247).symm,
      hX.cb.rsp.trans (eval_ptr rfl 16).symm, trivial⟩ ⟨(Env.base_eq rfl).trans rfl, trivial⟩ trivial trivial
  refine (h0.withAlign (r := 0) (k := 4) (by rw [Env.base_eq (b := R m) (n := 3392) rfl]; omega_only [g5])).withAlias
    (r := 1) (o := 0) ?_
  show st.data.regs.get64 .rdi = _
  rw [Env.base_eq (b := st.data.regs.get64 .rdi) (n := 48) rfl, show BitVec.ofInt 64 0 = 0#64 from rfl,
    BitVec.add_zero]

/-- **A loop term**: the words after table `c`. -/
theorem acc1296 {k : Nat} {m : MachineData} (hpre : Pre m) (hc : PC m) {i : Nat} {d0 : DataMem} {c : Nat}
    {st : MachineState} (h0 : M0 m i d0) (hX : X1296 k m i d0 c st) (ret : BitVec 64) :
    (accS (8 * c)).eval (Env.ofMachine st.data [(R m, 3392), (st.data.regs.get64 .rdi, 48), (KeccakF.tbl swL, 48)]
      (fun _ => 0) ret) = BitVec.ofNat 64 (wsum (cIn m i) (c + 1)) := by
  have hc6 := hX.c6
  have hkm : Kept m.dmem st.data.dmem := hX.cb.k0.trans hX.cb.kp
  have hh := hsM_le hX.ck (k := c) hc6
  rw [accS_eval (s := wsum (cIn m i) c) (w := stackedW.getD c 0) (h := hsM (cIn m i).z c) hX.rax ?_ ?_ (by omega),
    wsum_succ]
  · rw [load_eq (r := 2) rfl (hc.sw.M.of_kept hkm) (by omega), rc_word hpre hX.cb.fr h0.2 h0.1 hc.sw (by omega),
      sw_word hc.img c hc6]
  · rw [load_eqN (r := 1) rfl hX.hb.map (by omega)]
    exact wordN1_of_word (hX.hb.map.shift (by omega)) (by omega) (hX.hw c hc6)

/-- **The loop's next head**: the same memory, the kept registers, the words after table `c`. -/
theorem x1296_next {k c : Nat} {m : MachineData} {i : Nat} {d0 : DataMem} {st st1 : MachineState}
    (hX : X1296 k m i d0 c st) (hc5 : c + 1 < 6) (hpc : st1.pc = Host.addrOf (k + 1296)) (hB : CB m i d0 st1)
    (he : st1.data.dmem = st.data.dmem) (h13 : st1.data.regs.get64 .r13 = R m + BitVec.ofNat 64 1247)
    (hbx : st1.data.regs.get64 .rbx = st.data.regs.get64 .rbx)
    (hsi : st1.data.regs.get64 .rsi = st.data.regs.get64 .rsi)
    (hdi : st1.data.regs.get64 .rdi = st.data.regs.get64 .rdi)
    (hbp : st1.data.regs.get64 .rbp = st.data.regs.get64 .rbp)
    (h15 : st1.data.regs.get64 .r15 = st.data.regs.get64 .r15)
    (h12 : st1.data.regs.get64 .r12 = st.data.regs.get64 .r12)
    (hcx : st1.data.regs.get64 .rcx = BitVec.ofNat 64 (8 * (c + 1)))
    (hax : st1.data.regs.get64 .rax = BitVec.ofNat 64 (wsum (cIn m i) (c + 1))) : X1296 k m i d0 (c + 1) st1 :=
  ⟨hpc, hB, by omega, h13, hbp.trans hX.rbp, hc5, hcx, hax, hsi.trans hX.rsi, h15.trans hX.r15, hX.l8,
    by rw [he]; exact hX.tm, by rw [he]; exact hX.an, hX.hi0, hX.rt, hX.pw, hX.lm, hX.lb,
    by rw [he, hbx]; exact hX.rw, hX.ck, by rw [he, hbx]; exact hX.blk, by rw [he, hdi]; exact hX.hb,
    by rw [hbx, hdi]; exact hX.ap, by rw [he, hdi]; exact hX.hw, by rw [he]; exact hX.w64, by rw [he]; exact hX.w72,
    h12.trans hX.r12, by rw [he]; exact hX.w40⟩

/-- **Iteration 0** of the stack words' loop. -/
theorem s1296_0 {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) (hc : PC m) {i : Nat}
    {d0 : DataMem} {st : MachineState} (h0 : M0 m i d0) (hX : X1296 k m i d0 0 st) :
    Eventually (stepX) (fun st => X1296 k m i d0 (0 + 1) st ∨ X1615 k m i d0 st ∨ X1323 k m i d0 st) st := by
  let E := Env.ofMachine st.data [(R m, 3392), (st.data.regs.get64 .rdi, 48), (KeccakF.tbl swL, 48)] (fun _ => 0) 0
  have hwf : E.WF := env1296 hpre hc hX _
  have hm : Match E S1296_0 st.data := m1296 hpre hX _
  have ha : (accS 0).eval E = BitVec.ofNat 64 (wsum (cIn m i) (0 + 1)) := acc1296 hpre hc h0 hX _
  ok_split w1296_0_ok with kp0 ax0 cx0 sp0 r130 mem0 rg0
  walk_open hp w1296_0 hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
  have he : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf mem0
  have hsp : rspOf st1.data = SP m := (reg_of hm1 sp0).trans (eval_ptr rfl 16)
  exact .done _ (.inl (x1296_next hX (by decide) hpc1 (cb_dmem hX.cb he hm1.df hsp) he
    ((reg_of hm1 r130).trans (eval_ptr rfl 1247)) (reg_all hm1 kp0 (q := .rbx) (by simp))
    (reg_all hm1 kp0 (q := .rsi) (by simp)) (reg_all hm1 kp0 (q := .rdi) (by simp))
    (reg_all hm1 kp0 (q := .rbp) (by simp)) (reg_all hm1 kp0 (q := .r15) (by simp))
    (reg_all hm1 kp0 (q := .r12) (by simp)) ((reg_of hm1 cx0).trans (by rfl))
    ((reg_of hm1 ax0).trans ha)))

/-- **Iteration 1** of the stack words' loop. -/
theorem s1296_1 {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) (hc : PC m) {i : Nat}
    {d0 : DataMem} {st : MachineState} (h0 : M0 m i d0) (hX : X1296 k m i d0 1 st) :
    Eventually (stepX) (fun st => X1296 k m i d0 (1 + 1) st ∨ X1615 k m i d0 st ∨ X1323 k m i d0 st) st := by
  let E := Env.ofMachine st.data [(R m, 3392), (st.data.regs.get64 .rdi, 48), (KeccakF.tbl swL, 48)] (fun _ => 0) 0
  have hwf : E.WF := env1296 hpre hc hX _
  have hm : Match E S1296_1 st.data := m1296 hpre hX _
  have ha : (accS 8).eval E = BitVec.ofNat 64 (wsum (cIn m i) (1 + 1)) := acc1296 hpre hc h0 hX _
  ok_split w1296_1_ok with kp0 ax0 cx0 sp0 r130 mem0 rg0
  walk_open hp w1296_1 hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
  have he : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf mem0
  have hsp : rspOf st1.data = SP m := (reg_of hm1 sp0).trans (eval_ptr rfl 16)
  exact .done _ (.inl (x1296_next hX (by decide) hpc1 (cb_dmem hX.cb he hm1.df hsp) he
    ((reg_of hm1 r130).trans (eval_ptr rfl 1247)) (reg_all hm1 kp0 (q := .rbx) (by simp))
    (reg_all hm1 kp0 (q := .rsi) (by simp)) (reg_all hm1 kp0 (q := .rdi) (by simp))
    (reg_all hm1 kp0 (q := .rbp) (by simp)) (reg_all hm1 kp0 (q := .r15) (by simp))
    (reg_all hm1 kp0 (q := .r12) (by simp)) ((reg_of hm1 cx0).trans (by rfl))
    ((reg_of hm1 ax0).trans ha)))

/-- **Iteration 2** of the stack words' loop. -/
theorem s1296_2 {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) (hc : PC m) {i : Nat}
    {d0 : DataMem} {st : MachineState} (h0 : M0 m i d0) (hX : X1296 k m i d0 2 st) :
    Eventually (stepX) (fun st => X1296 k m i d0 (2 + 1) st ∨ X1615 k m i d0 st ∨ X1323 k m i d0 st) st := by
  let E := Env.ofMachine st.data [(R m, 3392), (st.data.regs.get64 .rdi, 48), (KeccakF.tbl swL, 48)] (fun _ => 0) 0
  have hwf : E.WF := env1296 hpre hc hX _
  have hm : Match E S1296_2 st.data := m1296 hpre hX _
  have ha : (accS 16).eval E = BitVec.ofNat 64 (wsum (cIn m i) (2 + 1)) := acc1296 hpre hc h0 hX _
  ok_split w1296_2_ok with kp0 ax0 cx0 sp0 r130 mem0 rg0
  walk_open hp w1296_2 hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
  have he : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf mem0
  have hsp : rspOf st1.data = SP m := (reg_of hm1 sp0).trans (eval_ptr rfl 16)
  exact .done _ (.inl (x1296_next hX (by decide) hpc1 (cb_dmem hX.cb he hm1.df hsp) he
    ((reg_of hm1 r130).trans (eval_ptr rfl 1247)) (reg_all hm1 kp0 (q := .rbx) (by simp))
    (reg_all hm1 kp0 (q := .rsi) (by simp)) (reg_all hm1 kp0 (q := .rdi) (by simp))
    (reg_all hm1 kp0 (q := .rbp) (by simp)) (reg_all hm1 kp0 (q := .r15) (by simp))
    (reg_all hm1 kp0 (q := .r12) (by simp)) ((reg_of hm1 cx0).trans (by rfl))
    ((reg_of hm1 ax0).trans ha)))

/-- **Iteration 3** of the stack words' loop. -/
theorem s1296_3 {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) (hc : PC m) {i : Nat}
    {d0 : DataMem} {st : MachineState} (h0 : M0 m i d0) (hX : X1296 k m i d0 3 st) :
    Eventually (stepX) (fun st => X1296 k m i d0 (3 + 1) st ∨ X1615 k m i d0 st ∨ X1323 k m i d0 st) st := by
  let E := Env.ofMachine st.data [(R m, 3392), (st.data.regs.get64 .rdi, 48), (KeccakF.tbl swL, 48)] (fun _ => 0) 0
  have hwf : E.WF := env1296 hpre hc hX _
  have hm : Match E S1296_3 st.data := m1296 hpre hX _
  have ha : (accS 24).eval E = BitVec.ofNat 64 (wsum (cIn m i) (3 + 1)) := acc1296 hpre hc h0 hX _
  ok_split w1296_3_ok with kp0 ax0 cx0 sp0 r130 mem0 rg0
  walk_open hp w1296_3 hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
  have he : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf mem0
  have hsp : rspOf st1.data = SP m := (reg_of hm1 sp0).trans (eval_ptr rfl 16)
  exact .done _ (.inl (x1296_next hX (by decide) hpc1 (cb_dmem hX.cb he hm1.df hsp) he
    ((reg_of hm1 r130).trans (eval_ptr rfl 1247)) (reg_all hm1 kp0 (q := .rbx) (by simp))
    (reg_all hm1 kp0 (q := .rsi) (by simp)) (reg_all hm1 kp0 (q := .rdi) (by simp))
    (reg_all hm1 kp0 (q := .rbp) (by simp)) (reg_all hm1 kp0 (q := .r15) (by simp))
    (reg_all hm1 kp0 (q := .r12) (by simp)) ((reg_of hm1 cx0).trans (by rfl))
    ((reg_of hm1 ax0).trans ha)))

/-- **Iteration 4** of the stack words' loop. -/
theorem s1296_4 {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) (hc : PC m) {i : Nat}
    {d0 : DataMem} {st : MachineState} (h0 : M0 m i d0) (hX : X1296 k m i d0 4 st) :
    Eventually (stepX) (fun st => X1296 k m i d0 (4 + 1) st ∨ X1615 k m i d0 st ∨ X1323 k m i d0 st) st := by
  let E := Env.ofMachine st.data [(R m, 3392), (st.data.regs.get64 .rdi, 48), (KeccakF.tbl swL, 48)] (fun _ => 0) 0
  have hwf : E.WF := env1296 hpre hc hX _
  have hm : Match E S1296_4 st.data := m1296 hpre hX _
  have ha : (accS 32).eval E = BitVec.ofNat 64 (wsum (cIn m i) (4 + 1)) := acc1296 hpre hc h0 hX _
  ok_split w1296_4_ok with kp0 ax0 cx0 sp0 r130 mem0 rg0
  walk_open hp w1296_4 hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
  have he : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf mem0
  have hsp : rspOf st1.data = SP m := (reg_of hm1 sp0).trans (eval_ptr rfl 16)
  exact .done _ (.inl (x1296_next hX (by decide) hpc1 (cb_dmem hX.cb he hm1.df hsp) he
    ((reg_of hm1 r130).trans (eval_ptr rfl 1247)) (reg_all hm1 kp0 (q := .rbx) (by simp))
    (reg_all hm1 kp0 (q := .rsi) (by simp)) (reg_all hm1 kp0 (q := .rdi) (by simp))
    (reg_all hm1 kp0 (q := .rbp) (by simp)) (reg_all hm1 kp0 (q := .r15) (by simp))
    (reg_all hm1 kp0 (q := .r12) (by simp)) ((reg_of hm1 cx0).trans (by rfl))
    ((reg_of hm1 ax0).trans ha)))

end

end X86.Pilot.NewCall0CSteps10
