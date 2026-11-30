module

public import X86.Pilot.NewCall0CRa
public import X86.Pilot.NewCall0CRpl
public import X86.Pilot.NewCall0CSteps
import all X86.Pilot.NewCall0CW1218
public meta import X86.Code.F.New_call
public meta import X86.Sym

/-!
# `New_call`: a child slot's rows' bound loop (1218), iterations 0 to 5

`s1218_c` (`NewCall0CW1218`'s walks): row `c + 1` (frame's announced scalar) at most `2 ^ 30`, back to the loop at
`c + 1`; above, the rows' block freed with the replay failed (`sizes_rows`). `rows_bad`: a row above `2 ^ 30` fails
`sizes`' range. Written by `scratchpad/nc0c/gens1218.py`.
-/

namespace X86.Pilot.NewCall0CSteps7

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call X86.Pilot.NewCall0Model
  X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0CCuts X86.Pilot.NewCall0CComp X86.Pilot.NewCall0CKit
  X86.Pilot.NewCall0CW1218 X86.Pilot.NewCall0CModel X86.Pilot.NewCall0XKit

@[expose] public section

/-- A row above `2 ^ 30`: `sizes`' range fails. -/
theorem rows_bad {z : RVKc.Strm} {c : Nat} (hc : c < 6) (h : 2 ^ 30 < annLo z (c + 1)) :
    ¬((List.range 6).map fun k => annLo z (k + 1)).all (· ≤ 2 ^ 30) = true := fun hall => by
  have := List.all_eq_true.mp hall _ (List.mem_map.mpr ⟨c, List.mem_range.mpr hc, rfl⟩)
  simp only [decide_eq_true_eq] at this
  omega

variable [AllocModel] [XHost]

/-- The walks' environment at 1218: the frame, the rows' block, the floors' table. -/
theorem env1218 {k : Nat} {m : MachineData} (hpre : Pre m) (hc : PC m) {i : Nat} {d0 : DataMem} {c : Nat}
    {st : MachineState} (hX : X1218 k m i d0 c st) (ret : BitVec 64) :
    (Env.ofMachine st.data [(R m, 3392), (st.data.regs.get64 .rbx, 48), (KeccakF.tbl fL, 48)] (fun _ => 0)
      ret).WF := by
  obtain ⟨g0, -, g2, g3, g4, g5, g6⟩ := geo hpre
  have hK : KS = 65536 := rfl
  obtain ⟨hmR, hnR⟩ := mapR hpre hX.cb.cf.kept
  have hFB := hX.blk
  have hpR := apart_fresh (by decide) (by decide) hFB.nw hFB.fresh (mapR hpre hX.cb.k0).1
  unfold Apart at hpR
  have hfK := hc.fl.K (by decide)
  unfold Apart at hfK
  have hpL := apart_fresh (by decide) (by decide) hFB.nw hFB.fresh (hc.fl.M.of_kept hX.cb.k0)
  unfold Apart at hpL
  env_with [⟨hmR, hnR⟩, ⟨hFB.map, hFB.nw⟩, ⟨hc.fl.M.of_kept (hX.cb.k0.trans hX.cb.kp), hc.fl.N⟩]
    [hpR, hpL, hfK, g0, g2, g3, g4, hK]

/-- **Iteration 0** of the rows' bound loop. -/
theorem s1218_0 {k : Nat} (hp : Placed code k) (hfree : Spec (Labels.label "free") FreePre FreePost)
    {m : MachineData} (hpre : Pre m) (hc : PC m) {i : Nat} {d0 : DataMem} {st : MachineState}
    (hX : X1218 k m i d0 0 st) :
    Eventually (stepX) (fun st => X1617 k m i d0 st ∨ X1620 k m i d0 st ∨ X1267 k m i d0 st ∨
      X1218 k m i d0 (0 + 1) st) st := by
  obtain ⟨g0, -, -, -, -, g5, g6⟩ := geo hpre
  have hFB := hX.blk
  let E := Env.ofMachine st.data [(R m, 3392), (st.data.regs.get64 .rbx, 48), (KeccakF.tbl fL, 48)] (fun _ => 0)
    (Host.addrOf (k + 1620)).toBitVec
  have hwf : E.WF := env1218 hpre hc hX _
  have hm : Match E S1218_0 st.data := by
    have h0 : Match E (init [3392, 48, 48] [(.rcx, .lit 0), (.r13, .ptr 0 1247), (.rsp, .ptr 0 16)]
        [(".Lanon.3825c34f5a8ce124acc549245dc313b3.127", 2)]) st.data :=
      match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨hX.rcx.trans (by rfl), hX.r13.trans (eval_ptr rfl 1247).symm,
        hX.cb.rsp.trans (eval_ptr rfl 16).symm, trivial⟩ ⟨(Env.base_eq rfl).trans rfl, trivial⟩ trivial trivial
    refine (h0.withAlign (r := 0) (k := 4) (by rw [Env.base_eq (b := R m) (n := 3392) rfl]; omega_only [g5])).withAlias
      (r := 1) (o := 0) ?_
    show st.data.regs.get64 .rbx = _
    rw [Env.base_eq (b := st.data.regs.get64 .rbx) (n := 48) rfl, show BitVec.ofInt 64 0 = 0#64 from rfl,
      BitVec.add_zero]
  have hrow : E.load 1 0 8 = BitVec.ofNat 64 (RVKc.c0 (cIn m i).z 1).toNat := by
    rw [load_eq (r := 1) rfl hFB.map (by decide), ← NewCall0Steps1.toN]
    exact hX.rw 0 (by decide)
  have hb := (RVKc.c0 (cIn m i).z 1).isLt
  ok_split w1218_0_ok with kp0 cx0 sp0 r130 mem0 rg0 kp1 cx1 di1 sp1 r131 ra1 ww1 rg1
  walk_open hp w1218_0 hwf hX.pc hm [hrow] [hb] as st1 hm1 hc1 hpc1
  · -- the row at most `2 ^ 30`: the next iteration
    have hle : (RVKc.c0 (cIn m i).z 1).toNat < 1073741825 := by leaf_only hc1 [hrow] [hb]
    have he : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf mem0
    have hsp : rspOf st1.data = SP m := (reg_of hm1 sp0).trans (eval_ptr rfl 16)
    have hbx : st1.data.regs.get64 .rbx = st.data.regs.get64 .rbx := reg_all hm1 kp0 (q := .rbx) (by simp)
    refine .done _ (.inr (.inr (.inr ⟨hpc1, cb_dmem hX.cb he hm1.df hsp, by omega,
      (reg_of hm1 r130).trans (eval_ptr rfl 1247), (reg_all hm1 kp0 (q := .rbp) (by simp)).trans hX.rbp, by omega,
      (reg_of hm1 cx0).trans (by rfl), (reg_all hm1 kp0 (q := .rax) (by simp)).trans (hX.rax.trans (by rw [hbx])),
      (reg_all hm1 kp0 (q := .rdx) (by simp)).trans hX.rdx, (reg_all hm1 kp0 (q := .r12) (by simp)).trans hX.r12,
      (reg_all hm1 kp0 (q := .r14) (by simp)).trans hX.r14, (reg_all hm1 kp0 (q := .r15) (by simp)).trans hX.r15,
      hX.l8, by rw [he]; exact hX.tm, by rw [he]; exact hX.an, hX.hi0, hX.rt, hX.pw, hX.lm,
      by rw [he, hbx]; exact hX.rw, fun j hj => ?_, by rw [he, hbx]; exact hFB,
      by rw [he]; exact hX.w40⟩)))
    rcases (show j < 0 ∨ j = 0 by omega) with hj | rfl
    · exact hX.ck j hj
    · show (RVKc.c0 (cIn m i).z 1).toNat ≤ 2 ^ 30
      omega
  · -- the row above `2 ^ 30`: the block freed, the replay failed
    have hgt : 1073741825 ≤ (RVKc.c0 (cIn m i).z 1).toNat := by leaf_only hc1 [hrow] [hb]
    have hf1 := frR hm1 hwf ww1 (r := 0) rfl (by decide)
    exact fc_call hfree hpre hX.cb (lim := [(0, 8, 16)]) (by decide) hFB (hf1.mono fun _ h => .inl h) (hm1.kept hwf)
      hm1.df ((reg_of hm1 sp1).trans (eval_ptr rfl 8)) ((reg_of hm1 di1).trans (by rfl)) hpc1
      fun st2 hpc2 hB2 hcs _ _ _ => .done _ (.inr (.inl ⟨hpc2, hB2,
        (hcs .r13 rfl).trans ((reg_of hm1 r131).trans (eval_ptr rfl 1247)),
        (hcs .rbp rfl).trans ((reg_all hm1 kp1 (q := .rbp) (by simp)).trans hX.rbp),
        chRes_none (rpl_sizes hX.l8 hX.hi0 hX.rt (sizes_rows hX.pw (rows_bad (c := 0) (by decide)
          (show 2 ^ 30 < (RVKc.c0 (cIn m i).z 1).toNat by omega))))⟩))

/-- **Iteration 1** of the rows' bound loop. -/
theorem s1218_1 {k : Nat} (hp : Placed code k) (hfree : Spec (Labels.label "free") FreePre FreePost)
    {m : MachineData} (hpre : Pre m) (hc : PC m) {i : Nat} {d0 : DataMem} {st : MachineState}
    (hX : X1218 k m i d0 1 st) :
    Eventually (stepX) (fun st => X1617 k m i d0 st ∨ X1620 k m i d0 st ∨ X1267 k m i d0 st ∨
      X1218 k m i d0 (1 + 1) st) st := by
  obtain ⟨g0, -, -, -, -, g5, g6⟩ := geo hpre
  have hFB := hX.blk
  let E := Env.ofMachine st.data [(R m, 3392), (st.data.regs.get64 .rbx, 48), (KeccakF.tbl fL, 48)] (fun _ => 0)
    (Host.addrOf (k + 1620)).toBitVec
  have hwf : E.WF := env1218 hpre hc hX _
  have hm : Match E S1218_1 st.data := by
    have h0 : Match E (init [3392, 48, 48] [(.rcx, .lit 8), (.r13, .ptr 0 1247), (.rsp, .ptr 0 16)]
        [(".Lanon.3825c34f5a8ce124acc549245dc313b3.127", 2)]) st.data :=
      match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨hX.rcx.trans (by rfl), hX.r13.trans (eval_ptr rfl 1247).symm,
        hX.cb.rsp.trans (eval_ptr rfl 16).symm, trivial⟩ ⟨(Env.base_eq rfl).trans rfl, trivial⟩ trivial trivial
    refine (h0.withAlign (r := 0) (k := 4) (by rw [Env.base_eq (b := R m) (n := 3392) rfl]; omega_only [g5])).withAlias
      (r := 1) (o := 0) ?_
    show st.data.regs.get64 .rbx = _
    rw [Env.base_eq (b := st.data.regs.get64 .rbx) (n := 48) rfl, show BitVec.ofInt 64 0 = 0#64 from rfl,
      BitVec.add_zero]
  have hrow : E.load 1 8 8 = BitVec.ofNat 64 (RVKc.c0 (cIn m i).z 2).toNat := by
    rw [load_eq (r := 1) rfl hFB.map (by decide), ← NewCall0Steps1.toN]
    exact hX.rw 1 (by decide)
  have hb := (RVKc.c0 (cIn m i).z 2).isLt
  ok_split w1218_1_ok with kp0 cx0 sp0 r130 mem0 rg0 kp1 cx1 di1 sp1 r131 ra1 ww1 rg1
  walk_open hp w1218_1 hwf hX.pc hm [hrow] [hb] as st1 hm1 hc1 hpc1
  · -- the row at most `2 ^ 30`: the next iteration
    have hle : (RVKc.c0 (cIn m i).z 2).toNat < 1073741825 := by leaf_only hc1 [hrow] [hb]
    have he : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf mem0
    have hsp : rspOf st1.data = SP m := (reg_of hm1 sp0).trans (eval_ptr rfl 16)
    have hbx : st1.data.regs.get64 .rbx = st.data.regs.get64 .rbx := reg_all hm1 kp0 (q := .rbx) (by simp)
    refine .done _ (.inr (.inr (.inr ⟨hpc1, cb_dmem hX.cb he hm1.df hsp, by omega,
      (reg_of hm1 r130).trans (eval_ptr rfl 1247), (reg_all hm1 kp0 (q := .rbp) (by simp)).trans hX.rbp, by omega,
      (reg_of hm1 cx0).trans (by rfl), (reg_all hm1 kp0 (q := .rax) (by simp)).trans (hX.rax.trans (by rw [hbx])),
      (reg_all hm1 kp0 (q := .rdx) (by simp)).trans hX.rdx, (reg_all hm1 kp0 (q := .r12) (by simp)).trans hX.r12,
      (reg_all hm1 kp0 (q := .r14) (by simp)).trans hX.r14, (reg_all hm1 kp0 (q := .r15) (by simp)).trans hX.r15,
      hX.l8, by rw [he]; exact hX.tm, by rw [he]; exact hX.an, hX.hi0, hX.rt, hX.pw, hX.lm,
      by rw [he, hbx]; exact hX.rw, fun j hj => ?_, by rw [he, hbx]; exact hFB,
      by rw [he]; exact hX.w40⟩)))
    rcases (show j < 1 ∨ j = 1 by omega) with hj | rfl
    · exact hX.ck j hj
    · show (RVKc.c0 (cIn m i).z 2).toNat ≤ 2 ^ 30
      omega
  · -- the row above `2 ^ 30`: the block freed, the replay failed
    have hgt : 1073741825 ≤ (RVKc.c0 (cIn m i).z 2).toNat := by leaf_only hc1 [hrow] [hb]
    have hf1 := frR hm1 hwf ww1 (r := 0) rfl (by decide)
    exact fc_call hfree hpre hX.cb (lim := [(0, 8, 16)]) (by decide) hFB (hf1.mono fun _ h => .inl h) (hm1.kept hwf)
      hm1.df ((reg_of hm1 sp1).trans (eval_ptr rfl 8)) ((reg_of hm1 di1).trans (by rfl)) hpc1
      fun st2 hpc2 hB2 hcs _ _ _ => .done _ (.inr (.inl ⟨hpc2, hB2,
        (hcs .r13 rfl).trans ((reg_of hm1 r131).trans (eval_ptr rfl 1247)),
        (hcs .rbp rfl).trans ((reg_all hm1 kp1 (q := .rbp) (by simp)).trans hX.rbp),
        chRes_none (rpl_sizes hX.l8 hX.hi0 hX.rt (sizes_rows hX.pw (rows_bad (c := 1) (by decide)
          (show 2 ^ 30 < (RVKc.c0 (cIn m i).z 2).toNat by omega))))⟩))

/-- **Iteration 2** of the rows' bound loop. -/
theorem s1218_2 {k : Nat} (hp : Placed code k) (hfree : Spec (Labels.label "free") FreePre FreePost)
    {m : MachineData} (hpre : Pre m) (hc : PC m) {i : Nat} {d0 : DataMem} {st : MachineState}
    (hX : X1218 k m i d0 2 st) :
    Eventually (stepX) (fun st => X1617 k m i d0 st ∨ X1620 k m i d0 st ∨ X1267 k m i d0 st ∨
      X1218 k m i d0 (2 + 1) st) st := by
  obtain ⟨g0, -, -, -, -, g5, g6⟩ := geo hpre
  have hFB := hX.blk
  let E := Env.ofMachine st.data [(R m, 3392), (st.data.regs.get64 .rbx, 48), (KeccakF.tbl fL, 48)] (fun _ => 0)
    (Host.addrOf (k + 1620)).toBitVec
  have hwf : E.WF := env1218 hpre hc hX _
  have hm : Match E S1218_2 st.data := by
    have h0 : Match E (init [3392, 48, 48] [(.rcx, .lit 16), (.r13, .ptr 0 1247), (.rsp, .ptr 0 16)]
        [(".Lanon.3825c34f5a8ce124acc549245dc313b3.127", 2)]) st.data :=
      match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨hX.rcx.trans (by rfl), hX.r13.trans (eval_ptr rfl 1247).symm,
        hX.cb.rsp.trans (eval_ptr rfl 16).symm, trivial⟩ ⟨(Env.base_eq rfl).trans rfl, trivial⟩ trivial trivial
    refine (h0.withAlign (r := 0) (k := 4) (by rw [Env.base_eq (b := R m) (n := 3392) rfl]; omega_only [g5])).withAlias
      (r := 1) (o := 0) ?_
    show st.data.regs.get64 .rbx = _
    rw [Env.base_eq (b := st.data.regs.get64 .rbx) (n := 48) rfl, show BitVec.ofInt 64 0 = 0#64 from rfl,
      BitVec.add_zero]
  have hrow : E.load 1 16 8 = BitVec.ofNat 64 (RVKc.c0 (cIn m i).z 3).toNat := by
    rw [load_eq (r := 1) rfl hFB.map (by decide), ← NewCall0Steps1.toN]
    exact hX.rw 2 (by decide)
  have hb := (RVKc.c0 (cIn m i).z 3).isLt
  ok_split w1218_2_ok with kp0 cx0 sp0 r130 mem0 rg0 kp1 cx1 di1 sp1 r131 ra1 ww1 rg1
  walk_open hp w1218_2 hwf hX.pc hm [hrow] [hb] as st1 hm1 hc1 hpc1
  · -- the row at most `2 ^ 30`: the next iteration
    have hle : (RVKc.c0 (cIn m i).z 3).toNat < 1073741825 := by leaf_only hc1 [hrow] [hb]
    have he : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf mem0
    have hsp : rspOf st1.data = SP m := (reg_of hm1 sp0).trans (eval_ptr rfl 16)
    have hbx : st1.data.regs.get64 .rbx = st.data.regs.get64 .rbx := reg_all hm1 kp0 (q := .rbx) (by simp)
    refine .done _ (.inr (.inr (.inr ⟨hpc1, cb_dmem hX.cb he hm1.df hsp, by omega,
      (reg_of hm1 r130).trans (eval_ptr rfl 1247), (reg_all hm1 kp0 (q := .rbp) (by simp)).trans hX.rbp, by omega,
      (reg_of hm1 cx0).trans (by rfl), (reg_all hm1 kp0 (q := .rax) (by simp)).trans (hX.rax.trans (by rw [hbx])),
      (reg_all hm1 kp0 (q := .rdx) (by simp)).trans hX.rdx, (reg_all hm1 kp0 (q := .r12) (by simp)).trans hX.r12,
      (reg_all hm1 kp0 (q := .r14) (by simp)).trans hX.r14, (reg_all hm1 kp0 (q := .r15) (by simp)).trans hX.r15,
      hX.l8, by rw [he]; exact hX.tm, by rw [he]; exact hX.an, hX.hi0, hX.rt, hX.pw, hX.lm,
      by rw [he, hbx]; exact hX.rw, fun j hj => ?_, by rw [he, hbx]; exact hFB,
      by rw [he]; exact hX.w40⟩)))
    rcases (show j < 2 ∨ j = 2 by omega) with hj | rfl
    · exact hX.ck j hj
    · show (RVKc.c0 (cIn m i).z 3).toNat ≤ 2 ^ 30
      omega
  · -- the row above `2 ^ 30`: the block freed, the replay failed
    have hgt : 1073741825 ≤ (RVKc.c0 (cIn m i).z 3).toNat := by leaf_only hc1 [hrow] [hb]
    have hf1 := frR hm1 hwf ww1 (r := 0) rfl (by decide)
    exact fc_call hfree hpre hX.cb (lim := [(0, 8, 16)]) (by decide) hFB (hf1.mono fun _ h => .inl h) (hm1.kept hwf)
      hm1.df ((reg_of hm1 sp1).trans (eval_ptr rfl 8)) ((reg_of hm1 di1).trans (by rfl)) hpc1
      fun st2 hpc2 hB2 hcs _ _ _ => .done _ (.inr (.inl ⟨hpc2, hB2,
        (hcs .r13 rfl).trans ((reg_of hm1 r131).trans (eval_ptr rfl 1247)),
        (hcs .rbp rfl).trans ((reg_all hm1 kp1 (q := .rbp) (by simp)).trans hX.rbp),
        chRes_none (rpl_sizes hX.l8 hX.hi0 hX.rt (sizes_rows hX.pw (rows_bad (c := 2) (by decide)
          (show 2 ^ 30 < (RVKc.c0 (cIn m i).z 3).toNat by omega))))⟩))

/-- **Iteration 3** of the rows' bound loop. -/
theorem s1218_3 {k : Nat} (hp : Placed code k) (hfree : Spec (Labels.label "free") FreePre FreePost)
    {m : MachineData} (hpre : Pre m) (hc : PC m) {i : Nat} {d0 : DataMem} {st : MachineState}
    (hX : X1218 k m i d0 3 st) :
    Eventually (stepX) (fun st => X1617 k m i d0 st ∨ X1620 k m i d0 st ∨ X1267 k m i d0 st ∨
      X1218 k m i d0 (3 + 1) st) st := by
  obtain ⟨g0, -, -, -, -, g5, g6⟩ := geo hpre
  have hFB := hX.blk
  let E := Env.ofMachine st.data [(R m, 3392), (st.data.regs.get64 .rbx, 48), (KeccakF.tbl fL, 48)] (fun _ => 0)
    (Host.addrOf (k + 1620)).toBitVec
  have hwf : E.WF := env1218 hpre hc hX _
  have hm : Match E S1218_3 st.data := by
    have h0 : Match E (init [3392, 48, 48] [(.rcx, .lit 24), (.r13, .ptr 0 1247), (.rsp, .ptr 0 16)]
        [(".Lanon.3825c34f5a8ce124acc549245dc313b3.127", 2)]) st.data :=
      match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨hX.rcx.trans (by rfl), hX.r13.trans (eval_ptr rfl 1247).symm,
        hX.cb.rsp.trans (eval_ptr rfl 16).symm, trivial⟩ ⟨(Env.base_eq rfl).trans rfl, trivial⟩ trivial trivial
    refine (h0.withAlign (r := 0) (k := 4) (by rw [Env.base_eq (b := R m) (n := 3392) rfl]; omega_only [g5])).withAlias
      (r := 1) (o := 0) ?_
    show st.data.regs.get64 .rbx = _
    rw [Env.base_eq (b := st.data.regs.get64 .rbx) (n := 48) rfl, show BitVec.ofInt 64 0 = 0#64 from rfl,
      BitVec.add_zero]
  have hrow : E.load 1 24 8 = BitVec.ofNat 64 (RVKc.c0 (cIn m i).z 4).toNat := by
    rw [load_eq (r := 1) rfl hFB.map (by decide), ← NewCall0Steps1.toN]
    exact hX.rw 3 (by decide)
  have hb := (RVKc.c0 (cIn m i).z 4).isLt
  ok_split w1218_3_ok with kp0 cx0 sp0 r130 mem0 rg0 kp1 cx1 di1 sp1 r131 ra1 ww1 rg1
  walk_open hp w1218_3 hwf hX.pc hm [hrow] [hb] as st1 hm1 hc1 hpc1
  · -- the row at most `2 ^ 30`: the next iteration
    have hle : (RVKc.c0 (cIn m i).z 4).toNat < 1073741825 := by leaf_only hc1 [hrow] [hb]
    have he : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf mem0
    have hsp : rspOf st1.data = SP m := (reg_of hm1 sp0).trans (eval_ptr rfl 16)
    have hbx : st1.data.regs.get64 .rbx = st.data.regs.get64 .rbx := reg_all hm1 kp0 (q := .rbx) (by simp)
    refine .done _ (.inr (.inr (.inr ⟨hpc1, cb_dmem hX.cb he hm1.df hsp, by omega,
      (reg_of hm1 r130).trans (eval_ptr rfl 1247), (reg_all hm1 kp0 (q := .rbp) (by simp)).trans hX.rbp, by omega,
      (reg_of hm1 cx0).trans (by rfl), (reg_all hm1 kp0 (q := .rax) (by simp)).trans (hX.rax.trans (by rw [hbx])),
      (reg_all hm1 kp0 (q := .rdx) (by simp)).trans hX.rdx, (reg_all hm1 kp0 (q := .r12) (by simp)).trans hX.r12,
      (reg_all hm1 kp0 (q := .r14) (by simp)).trans hX.r14, (reg_all hm1 kp0 (q := .r15) (by simp)).trans hX.r15,
      hX.l8, by rw [he]; exact hX.tm, by rw [he]; exact hX.an, hX.hi0, hX.rt, hX.pw, hX.lm,
      by rw [he, hbx]; exact hX.rw, fun j hj => ?_, by rw [he, hbx]; exact hFB,
      by rw [he]; exact hX.w40⟩)))
    rcases (show j < 3 ∨ j = 3 by omega) with hj | rfl
    · exact hX.ck j hj
    · show (RVKc.c0 (cIn m i).z 4).toNat ≤ 2 ^ 30
      omega
  · -- the row above `2 ^ 30`: the block freed, the replay failed
    have hgt : 1073741825 ≤ (RVKc.c0 (cIn m i).z 4).toNat := by leaf_only hc1 [hrow] [hb]
    have hf1 := frR hm1 hwf ww1 (r := 0) rfl (by decide)
    exact fc_call hfree hpre hX.cb (lim := [(0, 8, 16)]) (by decide) hFB (hf1.mono fun _ h => .inl h) (hm1.kept hwf)
      hm1.df ((reg_of hm1 sp1).trans (eval_ptr rfl 8)) ((reg_of hm1 di1).trans (by rfl)) hpc1
      fun st2 hpc2 hB2 hcs _ _ _ => .done _ (.inr (.inl ⟨hpc2, hB2,
        (hcs .r13 rfl).trans ((reg_of hm1 r131).trans (eval_ptr rfl 1247)),
        (hcs .rbp rfl).trans ((reg_all hm1 kp1 (q := .rbp) (by simp)).trans hX.rbp),
        chRes_none (rpl_sizes hX.l8 hX.hi0 hX.rt (sizes_rows hX.pw (rows_bad (c := 3) (by decide)
          (show 2 ^ 30 < (RVKc.c0 (cIn m i).z 4).toNat by omega))))⟩))

/-- **Iteration 4** of the rows' bound loop. -/
theorem s1218_4 {k : Nat} (hp : Placed code k) (hfree : Spec (Labels.label "free") FreePre FreePost)
    {m : MachineData} (hpre : Pre m) (hc : PC m) {i : Nat} {d0 : DataMem} {st : MachineState}
    (hX : X1218 k m i d0 4 st) :
    Eventually (stepX) (fun st => X1617 k m i d0 st ∨ X1620 k m i d0 st ∨ X1267 k m i d0 st ∨
      X1218 k m i d0 (4 + 1) st) st := by
  obtain ⟨g0, -, -, -, -, g5, g6⟩ := geo hpre
  have hFB := hX.blk
  let E := Env.ofMachine st.data [(R m, 3392), (st.data.regs.get64 .rbx, 48), (KeccakF.tbl fL, 48)] (fun _ => 0)
    (Host.addrOf (k + 1620)).toBitVec
  have hwf : E.WF := env1218 hpre hc hX _
  have hm : Match E S1218_4 st.data := by
    have h0 : Match E (init [3392, 48, 48] [(.rcx, .lit 32), (.r13, .ptr 0 1247), (.rsp, .ptr 0 16)]
        [(".Lanon.3825c34f5a8ce124acc549245dc313b3.127", 2)]) st.data :=
      match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨hX.rcx.trans (by rfl), hX.r13.trans (eval_ptr rfl 1247).symm,
        hX.cb.rsp.trans (eval_ptr rfl 16).symm, trivial⟩ ⟨(Env.base_eq rfl).trans rfl, trivial⟩ trivial trivial
    refine (h0.withAlign (r := 0) (k := 4) (by rw [Env.base_eq (b := R m) (n := 3392) rfl]; omega_only [g5])).withAlias
      (r := 1) (o := 0) ?_
    show st.data.regs.get64 .rbx = _
    rw [Env.base_eq (b := st.data.regs.get64 .rbx) (n := 48) rfl, show BitVec.ofInt 64 0 = 0#64 from rfl,
      BitVec.add_zero]
  have hrow : E.load 1 32 8 = BitVec.ofNat 64 (RVKc.c0 (cIn m i).z 5).toNat := by
    rw [load_eq (r := 1) rfl hFB.map (by decide), ← NewCall0Steps1.toN]
    exact hX.rw 4 (by decide)
  have hb := (RVKc.c0 (cIn m i).z 5).isLt
  ok_split w1218_4_ok with kp0 cx0 sp0 r130 mem0 rg0 kp1 cx1 di1 sp1 r131 ra1 ww1 rg1
  walk_open hp w1218_4 hwf hX.pc hm [hrow] [hb] as st1 hm1 hc1 hpc1
  · -- the row at most `2 ^ 30`: the next iteration
    have hle : (RVKc.c0 (cIn m i).z 5).toNat < 1073741825 := by leaf_only hc1 [hrow] [hb]
    have he : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf mem0
    have hsp : rspOf st1.data = SP m := (reg_of hm1 sp0).trans (eval_ptr rfl 16)
    have hbx : st1.data.regs.get64 .rbx = st.data.regs.get64 .rbx := reg_all hm1 kp0 (q := .rbx) (by simp)
    refine .done _ (.inr (.inr (.inr ⟨hpc1, cb_dmem hX.cb he hm1.df hsp, by omega,
      (reg_of hm1 r130).trans (eval_ptr rfl 1247), (reg_all hm1 kp0 (q := .rbp) (by simp)).trans hX.rbp, by omega,
      (reg_of hm1 cx0).trans (by rfl), (reg_all hm1 kp0 (q := .rax) (by simp)).trans (hX.rax.trans (by rw [hbx])),
      (reg_all hm1 kp0 (q := .rdx) (by simp)).trans hX.rdx, (reg_all hm1 kp0 (q := .r12) (by simp)).trans hX.r12,
      (reg_all hm1 kp0 (q := .r14) (by simp)).trans hX.r14, (reg_all hm1 kp0 (q := .r15) (by simp)).trans hX.r15,
      hX.l8, by rw [he]; exact hX.tm, by rw [he]; exact hX.an, hX.hi0, hX.rt, hX.pw, hX.lm,
      by rw [he, hbx]; exact hX.rw, fun j hj => ?_, by rw [he, hbx]; exact hFB,
      by rw [he]; exact hX.w40⟩)))
    rcases (show j < 4 ∨ j = 4 by omega) with hj | rfl
    · exact hX.ck j hj
    · show (RVKc.c0 (cIn m i).z 5).toNat ≤ 2 ^ 30
      omega
  · -- the row above `2 ^ 30`: the block freed, the replay failed
    have hgt : 1073741825 ≤ (RVKc.c0 (cIn m i).z 5).toNat := by leaf_only hc1 [hrow] [hb]
    have hf1 := frR hm1 hwf ww1 (r := 0) rfl (by decide)
    exact fc_call hfree hpre hX.cb (lim := [(0, 8, 16)]) (by decide) hFB (hf1.mono fun _ h => .inl h) (hm1.kept hwf)
      hm1.df ((reg_of hm1 sp1).trans (eval_ptr rfl 8)) ((reg_of hm1 di1).trans (by rfl)) hpc1
      fun st2 hpc2 hB2 hcs _ _ _ => .done _ (.inr (.inl ⟨hpc2, hB2,
        (hcs .r13 rfl).trans ((reg_of hm1 r131).trans (eval_ptr rfl 1247)),
        (hcs .rbp rfl).trans ((reg_all hm1 kp1 (q := .rbp) (by simp)).trans hX.rbp),
        chRes_none (rpl_sizes hX.l8 hX.hi0 hX.rt (sizes_rows hX.pw (rows_bad (c := 4) (by decide)
          (show 2 ^ 30 < (RVKc.c0 (cIn m i).z 5).toNat by omega))))⟩))

/-- **Iteration 5** of the rows' bound loop. -/
theorem s1218_5 {k : Nat} (hp : Placed code k) (hfree : Spec (Labels.label "free") FreePre FreePost)
    {m : MachineData} (hpre : Pre m) (hc : PC m) {i : Nat} {d0 : DataMem} {st : MachineState}
    (hX : X1218 k m i d0 5 st) :
    Eventually (stepX) (fun st => X1617 k m i d0 st ∨ X1620 k m i d0 st ∨ X1267 k m i d0 st ∨
      X1218 k m i d0 (5 + 1) st) st := by
  obtain ⟨g0, -, -, -, -, g5, g6⟩ := geo hpre
  have hFB := hX.blk
  let E := Env.ofMachine st.data [(R m, 3392), (st.data.regs.get64 .rbx, 48), (KeccakF.tbl fL, 48)] (fun _ => 0)
    (Host.addrOf (k + 1620)).toBitVec
  have hwf : E.WF := env1218 hpre hc hX _
  have hm : Match E S1218_5 st.data := by
    have h0 : Match E (init [3392, 48, 48] [(.rcx, .lit 40), (.r13, .ptr 0 1247), (.rsp, .ptr 0 16)]
        [(".Lanon.3825c34f5a8ce124acc549245dc313b3.127", 2)]) st.data :=
      match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨hX.rcx.trans (by rfl), hX.r13.trans (eval_ptr rfl 1247).symm,
        hX.cb.rsp.trans (eval_ptr rfl 16).symm, trivial⟩ ⟨(Env.base_eq rfl).trans rfl, trivial⟩ trivial trivial
    refine (h0.withAlign (r := 0) (k := 4) (by rw [Env.base_eq (b := R m) (n := 3392) rfl]; omega_only [g5])).withAlias
      (r := 1) (o := 0) ?_
    show st.data.regs.get64 .rbx = _
    rw [Env.base_eq (b := st.data.regs.get64 .rbx) (n := 48) rfl, show BitVec.ofInt 64 0 = 0#64 from rfl,
      BitVec.add_zero]
  have hrow : E.load 1 40 8 = BitVec.ofNat 64 (RVKc.c0 (cIn m i).z 6).toNat := by
    rw [load_eq (r := 1) rfl hFB.map (by decide), ← NewCall0Steps1.toN]
    exact hX.rw 5 (by decide)
  have hb := (RVKc.c0 (cIn m i).z 6).isLt
  ok_split w1218_5_ok with kp0 cx0 sp0 r130 mem0 rg0 kp1 cx1 di1 sp1 r131 ra1 ww1 rg1
  walk_open hp w1218_5 hwf hX.pc hm [hrow] [hb] as st1 hm1 hc1 hpc1
  · -- the row at most `2 ^ 30`: the next iteration
    have hle : (RVKc.c0 (cIn m i).z 6).toNat < 1073741825 := by leaf_only hc1 [hrow] [hb]
    have he : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf mem0
    have hsp : rspOf st1.data = SP m := (reg_of hm1 sp0).trans (eval_ptr rfl 16)
    have hbx : st1.data.regs.get64 .rbx = st.data.regs.get64 .rbx := reg_all hm1 kp0 (q := .rbx) (by simp)
    refine .done _ (.inr (.inr (.inr ⟨hpc1, cb_dmem hX.cb he hm1.df hsp, by omega,
      (reg_of hm1 r130).trans (eval_ptr rfl 1247), (reg_all hm1 kp0 (q := .rbp) (by simp)).trans hX.rbp, by omega,
      (reg_of hm1 cx0).trans (by rfl), (reg_all hm1 kp0 (q := .rax) (by simp)).trans (hX.rax.trans (by rw [hbx])),
      (reg_all hm1 kp0 (q := .rdx) (by simp)).trans hX.rdx, (reg_all hm1 kp0 (q := .r12) (by simp)).trans hX.r12,
      (reg_all hm1 kp0 (q := .r14) (by simp)).trans hX.r14, (reg_all hm1 kp0 (q := .r15) (by simp)).trans hX.r15,
      hX.l8, by rw [he]; exact hX.tm, by rw [he]; exact hX.an, hX.hi0, hX.rt, hX.pw, hX.lm,
      by rw [he, hbx]; exact hX.rw, fun j hj => ?_, by rw [he, hbx]; exact hFB,
      by rw [he]; exact hX.w40⟩)))
    rcases (show j < 5 ∨ j = 5 by omega) with hj | rfl
    · exact hX.ck j hj
    · show (RVKc.c0 (cIn m i).z 6).toNat ≤ 2 ^ 30
      omega
  · -- the row above `2 ^ 30`: the block freed, the replay failed
    have hgt : 1073741825 ≤ (RVKc.c0 (cIn m i).z 6).toNat := by leaf_only hc1 [hrow] [hb]
    have hf1 := frR hm1 hwf ww1 (r := 0) rfl (by decide)
    exact fc_call hfree hpre hX.cb (lim := [(0, 8, 16)]) (by decide) hFB (hf1.mono fun _ h => .inl h) (hm1.kept hwf)
      hm1.df ((reg_of hm1 sp1).trans (eval_ptr rfl 8)) ((reg_of hm1 di1).trans (by rfl)) hpc1
      fun st2 hpc2 hB2 hcs _ _ _ => .done _ (.inr (.inl ⟨hpc2, hB2,
        (hcs .r13 rfl).trans ((reg_of hm1 r131).trans (eval_ptr rfl 1247)),
        (hcs .rbp rfl).trans ((reg_all hm1 kp1 (q := .rbp) (by simp)).trans hX.rbp),
        chRes_none (rpl_sizes hX.l8 hX.hi0 hX.rt (sizes_rows hX.pw (rows_bad (c := 5) (by decide)
          (show 2 ^ 30 < (RVKc.c0 (cIn m i).z 6).toNat by omega))))⟩))

end

end X86.Pilot.NewCall0CSteps7
