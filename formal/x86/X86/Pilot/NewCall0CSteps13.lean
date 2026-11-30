module

public import X86.Pilot.NewCall0CSteps12
public import X86.Pilot.NewCall0CSteps3
import all X86.Pilot.NewCall0CW1563
public meta import X86.Code.F.New_call
public meta import X86.Sym

/-!
# `New_call`: the OOD scalar's tag (1563) and the bus's rows (1572), iterations 0 to 4

`s1563`: the tag nonzero (the stream exhausted), to the heights' free with the replay failed; else the rows started
(`bsum` at 0). `s1572_c`: `push_blocks[c] << heights[c]` added (`acc1572`, `bsum_succ`), back to the loop's head
(`x1572_next`). Written by `scratchpad/nc0c/gens1572.py`.
-/

namespace X86.Pilot.NewCall0CSteps13

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call X86.Pilot.NewCall0Model
  X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0CCuts X86.Pilot.NewCall0CComp X86.Pilot.NewCall0CKit
  X86.Pilot.NewCall0CW1563 X86.Pilot.NewCall0CModel X86.Pilot.NewCall0XKit X86.Pilot.NewCall0CSteps12

@[expose] public section

variable [AllocModel]

/-- **`HB` with the same memory** and RBX, RBP, R12. -/
theorem _root_.X86.Pilot.NewCall0CCuts.HB.same {m : MachineData} {i : Nat} {d0 : DataMem} {st st' : MachineState}
    (h : HB m i d0 st)
    (he : st'.data.dmem = st.data.dmem) (hbx : st'.data.regs.get64 .rbx = st.data.regs.get64 .rbx)
    (hbp : st'.data.regs.get64 .rbp = st.data.regs.get64 .rbp)
    (h12 : st'.data.regs.get64 .r12 = st.data.regs.get64 .r12) : HB m i d0 st' :=
  ⟨hbp.trans h.rbp, h12.trans h.r12, h.l8, h.hi0, h.rt, h.pw, h.lm, h.lb, h.ck, h.sl, by rw [he, hbx]; exact h.rw,
    by rw [he, hbx]; exact h.blk, by rw [he]; exact h.hb, by rw [he, hbx]; exact h.ap, by rw [he]; exact h.hw,
    by rw [he]; exact h.w48, by rw [he]; exact h.w96, by rw [he]; exact h.w64, by rw [he]; exact h.w72,
    by rw [he]; exact h.w40⟩

variable [XHost]

/-- The rows' loop environment: the frame, the heights (RDI), the push blocks' table. -/
theorem env1572 {k : Nat} {m : MachineData} (hpre : Pre m) (hc : PC m) {i : Nat} {d0 : DataMem} {c : Nat}
    {st : MachineState} (hX : X1572 k m i d0 c st) (ret : BitVec 64) :
    (Env.ofMachine st.data [(R m, 3392), (st.data.regs.get64 .rdi, 48), (KeccakF.tbl pbL, 48)] (fun _ => 0)
      ret).WF := by
  obtain ⟨g0, -, g2, g3, g4, g5, g6⟩ := geo hpre
  have hK : KS = 65536 := rfl
  obtain ⟨hmR, hnR⟩ := mapR hpre hX.cb.cf.kept
  have hFB : FB d0 st.data.dmem (st.data.regs.get64 .rdi) 48 := by rw [hX.rdi]; exact hX.hs.hb
  have hpR := apart_fresh (by decide) (by decide) hFB.nw hFB.fresh (mapR hpre hX.cb.k0).1
  unfold Apart at hpR
  have hfK := hc.pb.K (by decide)
  unfold Apart at hfK
  have hpL := apart_fresh (by decide) (by decide) hFB.nw hFB.fresh (hc.pb.M.of_kept hX.cb.k0)
  unfold Apart at hpL
  env_with [⟨hmR, hnR⟩, ⟨hFB.map, hFB.nw⟩, ⟨hc.pb.M.of_kept (hX.cb.k0.trans hX.cb.kp), hc.pb.N⟩]
    [hpR, hpL, hfK, g0, g2, g3, g4, hK]

/-- The rows' loop start state matched. -/
theorem m1572 {k : Nat} {m : MachineData} (hpre : Pre m) {i : Nat} {d0 : DataMem} {c : Nat}
    {st : MachineState} (hX : X1572 k m i d0 c st) (ret : BitVec 64) :
    Match (Env.ofMachine st.data [(R m, 3392), (st.data.regs.get64 .rdi, 48), (KeccakF.tbl pbL, 48)] (fun _ => 0)
      ret) (((init [3392, 48, 48] [(.rax, .lit (8 * c)), (.r13, .ptr 0 1247), (.r14, .ptr 0 1232), (.rsp, .ptr 0 16)]
        [(".Lanon.3825c34f5a8ce124acc549245dc313b3.13", 2)]).withAlign 0 4).withAlias (.reg .rdi) 1 0) st.data := by
  obtain ⟨g0, -, -, -, -, g5, g6⟩ := geo hpre
  have h0 : Match (Env.ofMachine st.data [(R m, 3392), (st.data.regs.get64 .rdi, 48), (KeccakF.tbl pbL, 48)]
      (fun _ => 0) ret) (init [3392, 48, 48] [(.rax, .lit (8 * c)), (.r13, .ptr 0 1247), (.r14, .ptr 0 1232),
      (.rsp, .ptr 0 16)] [(".Lanon.3825c34f5a8ce124acc549245dc313b3.13", 2)]) st.data :=
    match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨hX.rax.trans (by rfl), hX.r13.trans (eval_ptr rfl 1247).symm,
      hX.r14.trans (eval_ptr rfl 1232).symm, hX.cb.rsp.trans (eval_ptr rfl 16).symm, trivial⟩
      ⟨(Env.base_eq rfl).trans rfl, trivial⟩ trivial trivial
  refine (h0.withAlign (r := 0) (k := 4) (by rw [Env.base_eq (b := R m) (n := 3392) rfl]; omega_only [g5])).withAlias
    (r := 1) (o := 0) ?_
  show st.data.regs.get64 .rdi = _
  rw [Env.base_eq (b := st.data.regs.get64 .rdi) (n := 48) rfl, show BitVec.ofInt 64 0 = 0#64 from rfl,
    BitVec.add_zero]

/-- **A rows term**: the rows after table `c`. -/
theorem acc1572 {k : Nat} {m : MachineData} (hpre : Pre m) (hc : PC m) {i : Nat} {d0 : DataMem} {c : Nat}
    {st : MachineState} (h0 : M0 m i d0) (hX : X1572 k m i d0 c st) (ret : BitVec 64) :
    (acc2S (8 * c)).eval (Env.ofMachine st.data [(R m, 3392), (st.data.regs.get64 .rdi, 48), (KeccakF.tbl pbL, 48)]
      (fun _ => 0) ret) = BitVec.ofNat 64 (bsum (cIn m i) (c + 1)) := by
  have hc6 := hX.c6
  have hkm : Kept m.dmem st.data.dmem := hX.cb.k0.trans hX.cb.kp
  have hh := hsM_le hX.hs.ck (k := c) hc6
  have hFB : FB d0 st.data.dmem (st.data.regs.get64 .rdi) 48 := by rw [hX.rdi]; exact hX.hs.hb
  rw [acc2S_eval (s := bsum (cIn m i) c) (w := pushB.getD c 0) (h := hsM (cIn m i).z c) hX.r15 ?_ ?_ (by omega),
    bsum_succ]
  · rw [load_eq (r := 2) rfl (hc.pb.M.of_kept hkm) (by omega), rc_word hpre hX.cb.fr h0.2 h0.1 hc.pb (by omega),
      pb_word hc.img c hc6]
  · rw [load_eqN (r := 1) rfl hFB.map (by omega)]
    refine wordN1_of_word (hFB.map.shift (by omega)) (by omega) ?_
    rw [hX.rdi]
    exact hX.hs.hw c hc6

/-- **The rows' loop next head**. -/
theorem x1572_next {k c : Nat} {m : MachineData} {i : Nat} {d0 : DataMem} {st st1 : MachineState}
    (hX : X1572 k m i d0 c st) (hc5 : c + 1 < 6) (hpc : st1.pc = Host.addrOf (k + 1572)) (hB : CB m i d0 st1)
    (he : st1.data.dmem = st.data.dmem) (h13 : st1.data.regs.get64 .r13 = R m + BitVec.ofNat 64 1247)
    (h14 : st1.data.regs.get64 .r14 = R m + BitVec.ofNat 64 1232)
    (hbx : st1.data.regs.get64 .rbx = st.data.regs.get64 .rbx)
    (hdi : st1.data.regs.get64 .rdi = st.data.regs.get64 .rdi)
    (hbp : st1.data.regs.get64 .rbp = st.data.regs.get64 .rbp)
    (h12 : st1.data.regs.get64 .r12 = st.data.regs.get64 .r12)
    (hax : st1.data.regs.get64 .rax = BitVec.ofNat 64 (8 * (c + 1)))
    (h15 : st1.data.regs.get64 .r15 = BitVec.ofNat 64 (bsum (cIn m i) (c + 1))) : X1572 k m i d0 (c + 1) st1 := by
  obtain ⟨y, hy, hT⟩ := hX.tm
  exact ⟨hpc, hB, by omega, h13, h14, hbp.trans hX.rbp, hc5, hax, by rw [hdi, he]; exact hX.rdi, h15,
    ⟨y, hy, by rw [he]; exact hT⟩, hX.hs.same he hbx hbp h12⟩

/-- **Back from `next_scalar`** (1563 to 1615 or 1572): the OOD scalar's tag. -/
theorem s1563 {k : Nat} (hp : Placed code k) : S1563 k := by
  intro m hpre hc i d0 _ st h0 hX
  let E := Env.ofMachine st.data [(R m, 3392)] (fun _ => 0) 0
  have hwf : E.WF := env0 hpre hX.cb.cf.kept _
  have hm : Match E S1563c st.data := m0 hpre hX.cb hX.r13 hX.r14 _
  have hmR := (mapR hpre hX.cb.cf.kept).1
  have htag : ∀ v < 2, word st.data.dmem (R m + BitVec.ofNat 64 592) = BitVec.ofNat 64 v →
      (Sym.load 0 592 1).eval E = BitVec.ofNat 64 v := fun v hv h => by
    show E.load 0 592 1 = _
    rw [load_eqN (r := 0) rfl hmR (by decide)]
    exact wordN1_of_word (hmR.shift (by decide)) (by omega) h
  ok_split w1563c_ok with kp0 di0 sp0 r130 r140 mem0 rg0 kp1 ax1 di1 sp1 r131 r141 r151 mem1 rg1
  walk_open hp w1563c hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
  · -- the tag nonzero: the heights' free
    have h := hc1.1
    change (SBool.not (SBool.cmp .eq .W8 (Sym.load 0 592 1) (.lit 0))).eval E = true at h
    have he : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf mem0
    have hn : rp4 m i = none := by
      cases e : rp4 m i with
      | none => rfl
      | some y =>
        rw [NewCall0CSteps3.tag_eval (by decide) (htag 0 (by decide) (hX.ok y e).1)] at h
        exact absurd h (by decide)
    exact .done _ (.inl (x1615_of hX.hs hX.cb hpc1 he hm1.df ((reg_of hm1 sp0).trans (eval_ptr rfl 16))
      ((reg_of hm1 r130).trans (eval_ptr rfl 1247)) (reg_all hm1 kp0 (q := .rbp) (by simp))
      (reg_all hm1 kp0 (q := .rbx) (by simp)) ((reg_of hm1 di0).trans (load_eq (r := 0) rfl hmR (by decide))) hn))
  · -- the tag zero: the bus's rows
    have h := hc1.1
    change (SBool.not (SBool.cmp .eq .W8 (Sym.load 0 592 1) (.lit 0))).eval E = false at h
    have he : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf mem1
    obtain ⟨y, hy⟩ : ∃ y, rp4 m i = some y := by
      cases e : rp4 m i with
      | none =>
        rw [NewCall0CSteps3.tag_eval (by decide) (htag 1 (by decide) (hX.er e))] at h
        exact absurd h (by decide)
      | some y => exact ⟨y, rfl⟩
    have hs := hX.hs
    have hlm := hs.lm
    have hlb := hs.lb
    have h64 : E.load 0 64 8 = BitVec.ofNat 64 (annLo (cIn m i).z 0) :=
      (load_eq (r := 0) rfl hmR (by decide)).trans (hs.w64.trans (toN _))
    have hbx := reg_all hm1 kp1 (q := .rbx) (by simp)
    have hbp := reg_all hm1 kp1 (q := .rbp) (by simp)
    have h12 := reg_all hm1 kp1 (q := .r12) (by simp)
    exact .done _ (.inr ⟨hpc1, cb_dmem hX.cb he hm1.df ((reg_of hm1 sp1).trans (eval_ptr rfl 16)), by decide,
      (reg_of hm1 r131).trans (eval_ptr rfl 1247), (reg_of hm1 r141).trans (eval_ptr rfl 1232),
      hbp.trans hX.rbp, by decide, (reg_of hm1 ax1).trans rfl,
      (reg_of hm1 di1).trans ((load_eq (r := 0) rfl hmR (by decide)).trans (by rw [he])),
      (reg_of hm1 r151).trans ((r15S_eval hX.rbp h64 hs.r12 (by omega) (by omega)).trans (by simp [bsum])),
      ⟨y, hy, by rw [he]; exact (hX.ok y hy).2⟩, hs.same he hbx hbp h12⟩)

/-- **Iteration 0** of the bus's rows' loop. -/
theorem s1572_0 {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) (hc : PC m) {i : Nat}
    {d0 : DataMem} {st : MachineState} (h0 : M0 m i d0) (hX : X1572 k m i d0 0 st) :
    Eventually (stepX) (fun st => X1572 k m i d0 (0 + 1) st ∨ X1615 k m i d0 st ∨ X1612 k m i d0 st) st := by
  let E := Env.ofMachine st.data [(R m, 3392), (st.data.regs.get64 .rdi, 48), (KeccakF.tbl pbL, 48)] (fun _ => 0) 0
  have hwf : E.WF := env1572 hpre hc hX _
  have hm : Match E S1572_0 st.data := m1572 hpre hX _
  have ha : (acc2S 0).eval E = BitVec.ofNat 64 (bsum (cIn m i) (0 + 1)) := acc1572 hpre hc h0 hX _
  ok_split w1572_0_ok with kp0 ax0 r150 sp0 r130 r140 mem0 rg0
  walk_open hp w1572_0 hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
  have he : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf mem0
  have hsp : rspOf st1.data = SP m := (reg_of hm1 sp0).trans (eval_ptr rfl 16)
  exact .done _ (.inl (x1572_next hX (by decide) hpc1 (cb_dmem hX.cb he hm1.df hsp) he
    ((reg_of hm1 r130).trans (eval_ptr rfl 1247)) ((reg_of hm1 r140).trans (eval_ptr rfl 1232))
    (reg_all hm1 kp0 (q := .rbx) (by simp)) (reg_all hm1 kp0 (q := .rdi) (by simp))
    (reg_all hm1 kp0 (q := .rbp) (by simp)) (reg_all hm1 kp0 (q := .r12) (by simp))
    ((reg_of hm1 ax0).trans (by rfl)) ((reg_of hm1 r150).trans ha)))

/-- **Iteration 1** of the bus's rows' loop. -/
theorem s1572_1 {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) (hc : PC m) {i : Nat}
    {d0 : DataMem} {st : MachineState} (h0 : M0 m i d0) (hX : X1572 k m i d0 1 st) :
    Eventually (stepX) (fun st => X1572 k m i d0 (1 + 1) st ∨ X1615 k m i d0 st ∨ X1612 k m i d0 st) st := by
  let E := Env.ofMachine st.data [(R m, 3392), (st.data.regs.get64 .rdi, 48), (KeccakF.tbl pbL, 48)] (fun _ => 0) 0
  have hwf : E.WF := env1572 hpre hc hX _
  have hm : Match E S1572_1 st.data := m1572 hpre hX _
  have ha : (acc2S 8).eval E = BitVec.ofNat 64 (bsum (cIn m i) (1 + 1)) := acc1572 hpre hc h0 hX _
  ok_split w1572_1_ok with kp0 ax0 r150 sp0 r130 r140 mem0 rg0
  walk_open hp w1572_1 hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
  have he : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf mem0
  have hsp : rspOf st1.data = SP m := (reg_of hm1 sp0).trans (eval_ptr rfl 16)
  exact .done _ (.inl (x1572_next hX (by decide) hpc1 (cb_dmem hX.cb he hm1.df hsp) he
    ((reg_of hm1 r130).trans (eval_ptr rfl 1247)) ((reg_of hm1 r140).trans (eval_ptr rfl 1232))
    (reg_all hm1 kp0 (q := .rbx) (by simp)) (reg_all hm1 kp0 (q := .rdi) (by simp))
    (reg_all hm1 kp0 (q := .rbp) (by simp)) (reg_all hm1 kp0 (q := .r12) (by simp))
    ((reg_of hm1 ax0).trans (by rfl)) ((reg_of hm1 r150).trans ha)))

/-- **Iteration 2** of the bus's rows' loop. -/
theorem s1572_2 {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) (hc : PC m) {i : Nat}
    {d0 : DataMem} {st : MachineState} (h0 : M0 m i d0) (hX : X1572 k m i d0 2 st) :
    Eventually (stepX) (fun st => X1572 k m i d0 (2 + 1) st ∨ X1615 k m i d0 st ∨ X1612 k m i d0 st) st := by
  let E := Env.ofMachine st.data [(R m, 3392), (st.data.regs.get64 .rdi, 48), (KeccakF.tbl pbL, 48)] (fun _ => 0) 0
  have hwf : E.WF := env1572 hpre hc hX _
  have hm : Match E S1572_2 st.data := m1572 hpre hX _
  have ha : (acc2S 16).eval E = BitVec.ofNat 64 (bsum (cIn m i) (2 + 1)) := acc1572 hpre hc h0 hX _
  ok_split w1572_2_ok with kp0 ax0 r150 sp0 r130 r140 mem0 rg0
  walk_open hp w1572_2 hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
  have he : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf mem0
  have hsp : rspOf st1.data = SP m := (reg_of hm1 sp0).trans (eval_ptr rfl 16)
  exact .done _ (.inl (x1572_next hX (by decide) hpc1 (cb_dmem hX.cb he hm1.df hsp) he
    ((reg_of hm1 r130).trans (eval_ptr rfl 1247)) ((reg_of hm1 r140).trans (eval_ptr rfl 1232))
    (reg_all hm1 kp0 (q := .rbx) (by simp)) (reg_all hm1 kp0 (q := .rdi) (by simp))
    (reg_all hm1 kp0 (q := .rbp) (by simp)) (reg_all hm1 kp0 (q := .r12) (by simp))
    ((reg_of hm1 ax0).trans (by rfl)) ((reg_of hm1 r150).trans ha)))

/-- **Iteration 3** of the bus's rows' loop. -/
theorem s1572_3 {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) (hc : PC m) {i : Nat}
    {d0 : DataMem} {st : MachineState} (h0 : M0 m i d0) (hX : X1572 k m i d0 3 st) :
    Eventually (stepX) (fun st => X1572 k m i d0 (3 + 1) st ∨ X1615 k m i d0 st ∨ X1612 k m i d0 st) st := by
  let E := Env.ofMachine st.data [(R m, 3392), (st.data.regs.get64 .rdi, 48), (KeccakF.tbl pbL, 48)] (fun _ => 0) 0
  have hwf : E.WF := env1572 hpre hc hX _
  have hm : Match E S1572_3 st.data := m1572 hpre hX _
  have ha : (acc2S 24).eval E = BitVec.ofNat 64 (bsum (cIn m i) (3 + 1)) := acc1572 hpre hc h0 hX _
  ok_split w1572_3_ok with kp0 ax0 r150 sp0 r130 r140 mem0 rg0
  walk_open hp w1572_3 hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
  have he : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf mem0
  have hsp : rspOf st1.data = SP m := (reg_of hm1 sp0).trans (eval_ptr rfl 16)
  exact .done _ (.inl (x1572_next hX (by decide) hpc1 (cb_dmem hX.cb he hm1.df hsp) he
    ((reg_of hm1 r130).trans (eval_ptr rfl 1247)) ((reg_of hm1 r140).trans (eval_ptr rfl 1232))
    (reg_all hm1 kp0 (q := .rbx) (by simp)) (reg_all hm1 kp0 (q := .rdi) (by simp))
    (reg_all hm1 kp0 (q := .rbp) (by simp)) (reg_all hm1 kp0 (q := .r12) (by simp))
    ((reg_of hm1 ax0).trans (by rfl)) ((reg_of hm1 r150).trans ha)))

/-- **Iteration 4** of the bus's rows' loop. -/
theorem s1572_4 {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) (hc : PC m) {i : Nat}
    {d0 : DataMem} {st : MachineState} (h0 : M0 m i d0) (hX : X1572 k m i d0 4 st) :
    Eventually (stepX) (fun st => X1572 k m i d0 (4 + 1) st ∨ X1615 k m i d0 st ∨ X1612 k m i d0 st) st := by
  let E := Env.ofMachine st.data [(R m, 3392), (st.data.regs.get64 .rdi, 48), (KeccakF.tbl pbL, 48)] (fun _ => 0) 0
  have hwf : E.WF := env1572 hpre hc hX _
  have hm : Match E S1572_4 st.data := m1572 hpre hX _
  have ha : (acc2S 32).eval E = BitVec.ofNat 64 (bsum (cIn m i) (4 + 1)) := acc1572 hpre hc h0 hX _
  ok_split w1572_4_ok with kp0 ax0 r150 sp0 r130 r140 mem0 rg0
  walk_open hp w1572_4 hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
  have he : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf mem0
  have hsp : rspOf st1.data = SP m := (reg_of hm1 sp0).trans (eval_ptr rfl 16)
  exact .done _ (.inl (x1572_next hX (by decide) hpc1 (cb_dmem hX.cb he hm1.df hsp) he
    ((reg_of hm1 r130).trans (eval_ptr rfl 1247)) ((reg_of hm1 r140).trans (eval_ptr rfl 1232))
    (reg_all hm1 kp0 (q := .rbx) (by simp)) (reg_all hm1 kp0 (q := .rdi) (by simp))
    (reg_all hm1 kp0 (q := .rbp) (by simp)) (reg_all hm1 kp0 (q := .r12) (by simp))
    ((reg_of hm1 ax0).trans (by rfl)) ((reg_of hm1 r150).trans ha)))

end

end X86.Pilot.NewCall0CSteps13
