module

public import X86.Pilot.ExecScalarsBackCuts
public meta import X86.Code.F.Execute_execute_scalars
public meta import X86.Sym

/-!
# `cpu::execute::execute_scalars`: the `MUL` back-solve, its first cells

`b1`: from 355, `cell(c)`. `b2`: `c` unwritten ends the back-solve (420, the model's back-solve does nothing), else
`cell(a)`. `b3`: `cell(b)`, `a`'s state byte and its being written kept in RBX's and RBP's low bytes. Each step takes
the rest as a continuation. `bk_walk`: `BK` through a walk alone; `ld92`: the state byte the walks test.
-/

namespace X86.Pilot.ExecScalarsBack

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.ExecPages X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsCuts X86.Pilot.ExecScalarsKeep
open X86.Pilot.ExecScalarsCongr X86.Pilot.ExecScalarsMemAt X86.Pilot.ExecScalarsXorDefs X86.Pilot.ExecScalarsMulDefs
open X86.Pilot.ExecScalarsCellCall X86.Pilot.ExecScalarsXor
open X86.Code.F.Execute_execute_scalars

@[expose] public section

variable [AllocModel] [XHost] {S : Sem} {GR : GRep S}

omit [XHost] in
/-- **`BK` through a walk alone.** -/
theorem bk_walk {m : MachineData} {s : StW S.G} {ca cb cc : Nat} {mw : MemW} {st : MachineState}
    (hB : BK GR m s ca cb cc mw st) {lim : List (Nat × Nat × Nat)} (hl : inScr8 lim = true) (ho : offK lim = true)
    {st1 : MachineState}
    (hf1 : SameOutside st.data.dmem st1.data.dmem fun q => ∃ p ∈ lim, (F8 m).toNat + p.2.1 ≤ q.toNat ∧
      q.toNat < (F8 m).toNat + p.2.2)
    (hk1 : Kept st.data.dmem st1.data.dmem) (hdf : st1.data.df = st.data.df) (hrsp : rspOf st1.data = Fr m)
    (hr : ∀ q ∈ [Reg64.r12, .r14, .r15], reg st1.data q = reg st.data q) : BK GR m s ca cb cc mw st1 :=
  bk_ret hB hl ho hf1 hk1 (X := fun _ => False) (fun _ _ => rfl) (Kept.refl _) (fun _ h => h.elim)
    (fun _ _ _ _ _ _ h => h) hdf hrsp hr

omit [XHost] in
/-- The state byte at frame offset 84, the cell's. -/
theorem ld92 {m : MachineData} {st : MachineState} (hs : Stk (1736 + cStk) m) (hF : Mapped st.data.dmem (F8 m) 1752)
    {vars : Nat → BitVec 64} {ret : BitVec 64} {x : CellW} (hcl : cellOf st.data.dmem (at' (Fr m) 64) = x) :
    (Env.ofMachine st.data [(F8 m, 1752)] vars ret).load 0 92 1 = BitVec.ofNat 64 x.st ∧ x.st < 256 := by
  have e : (Env.ofMachine st.data [(F8 m, 1752)] vars ret).load 0 92 1 = wordN st.data.dmem (at' (Fr m) 84) 1 := by
    rw [load_eqN (r := 0) rfl hF (by decide), f8_at hs 84]
  have hx : x.st = (wordN st.data.dmem (at' (Fr m) 84) 1).toNat := by
    rw [← hcl]
    show (wordN _ (at' (at' (Fr m) 64) 20) 1).toNat = _
    rw [at_add]
  have hm : Mapped st.data.dmem (at' (Fr m) 84) 1 := by
    have := hF.shift (o := 92) (n' := 1) (by decide)
    rwa [show F8 m + BitVec.ofNat 64 92 = at' (Fr m) 84 from f8_at hs 84] at this
  refine ⟨?_, by rw [hx]; exact wordN1_lt hm⟩
  rw [e, hx]
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem b1 {k : Nat} (hp : Placed code k) (hcell : Spec (Labels.label cellL) MemCell.Pre MemCell.Post)
    {m : MachineData} {s : StW S.G} {ca cb cc : Nat} {st : MachineState} {Q : MachineState → Prop} (hj : JtOk m)
    (hA : MAt GR k m s ca cb cc 355 s.mem st)
    (hc : ∀ st', C361 GR k m s ca cb cc st' → Eventually stepX Q st') : Eventually stepX Q st := by
  have hB := MAt.bk hA
  have bd := hB.bd
  have hs := bd.stk
  have hF8 := f8_map hs bd
  let E := Env.ofMachine st.data [(F8 m, 1752)] (fun _ => 0) (Host.addrOf (k + 361)).toBitVec
  have hwf : E.WF := by env_with [hF8] []
  have hrsp8 : st.data.regs.get64 .rsp = F8 m + BitVec.ofNat 64 8 := bd.rsp.trans (f8_add hs).symm
  have hm : Match E SF st.data := by
    match_with using [SF] [hrsp8] []
  walk_open hp wB1 hwf hA.pc hm [] [] as st1 hm1 hc1 hpc1
  ok_split wB1_f0 with g1 g2 g3 g4 g5 g6 g7 g8
  have hf1 := frR hm1 hwf g3 (r := 0) rfl (by decide)
  have hrsp1 : rspOf st1.data = F8 m := (reg_of hm1 g1).trans (ptr0 rfl)
  have hkp : ∀ q ∈ [Reg64.r12, .r14, .r15], reg st1.data q = reg st.data q := fun q hq =>
    reg_of hm1 (beq_iff_eq.mp (List.all_eq_true.mp g8 q hq))
  have ld : ∀ o, o + 8 ≤ 1744 → E.load 0 (8 + o) 8 = word st.data.dmem (at' (Fr m) o) := fun o ho => by
    rw [load_eq (r := 0) rfl hF8.1 (by omega_only [ho]), f8_at hs o]
  obtain ⟨hP, hQ⟩ := bk_cell hB hj (lim := [(0, 0, 8)]) (by decide) (by decide) hf1 (hm1.kept hwf) hm1.df hrsp1
    ((reg_of hm1 g7).trans ((eval_ptr rfl 72).trans (f8_at hs 64))) ((reg_of hm1 g4).trans (ld 280 (by decide)))
    ((reg_of hm1 g5).trans (ld 288 (by decide))) (c := cc) (Nat.lt_trans hB.kp.c28 (by decide))
    ((reg_of hm1 g6).trans ((ld 8 (by decide)).trans hB.w8)) hkp
  refine call_leaf hpc1 hcell hP fun st2 hpc2 hsp2 hq => hc st2 ?_
  obtain ⟨b2, cl2, -⟩ := hQ st2 hq (by rw [hsp2, hrsp1, f8_add hs])
  exact ⟨hpc2, b2, cl2⟩

theorem b2 {k : Nat} (hp : Placed code k) (hcell : Spec (Labels.label cellL) MemCell.Pre MemCell.Post)
    {m : MachineData} {s : StW S.G} {ca cb cc : Nat} {mb : MemW} {st : MachineState} (hj : JtOk m)
    (hbs : backSolve S ca cb cc s.mem = .ok mb) (hA : C361 GR k m s ca cb cc st)
    (hc : ∀ st', C369 GR k m s ca cb cc st' → Eventually stepX (MAt GR k m s ca cb cc 420 mb) st') :
    Eventually stepX (MAt GR k m s ca cb cc 420 mb) st := by
  have hB := hA.bk
  have bd := hB.bd
  have hs := bd.stk
  have hF8 := f8_map hs bd
  let E := Env.ofMachine st.data [(F8 m, 1752)] (fun _ => 0) (Host.addrOf (k + 369)).toBitVec
  have hwf : E.WF := by env_with [hF8] []
  have hrsp8 : st.data.regs.get64 .rsp = F8 m + BitVec.ofNat 64 8 := bd.rsp.trans (f8_add hs).symm
  have hm : Match E SF st.data := by
    match_with using [SF] [hrsp8] []
  obtain ⟨l92, lt⟩ := ld92 hs hF8.1 (vars := fun _ => 0) (ret := (Host.addrOf (k + 369)).toBitVec) hA.cl
  have hcmp : SBool.eval E (.cmp .eq .W8 (.load 0 92 1) (.lit 2)) = s.mem.written cc := by
    show CmpOp.apply .eq .W8 (E.load 0 92 1) (BitVec.ofNat 64 2) = _
    rw [l92, eq8 (by simp only [BitVec.toNat_ofNat]; omega) (by decide)]
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show (s.mem.cell cc).st < 2 ^ 64 by omega), MemW.written]
    rfl
  walk_open hp wB2 hwf hA.pc hm [] [] as st1 hm1 hc1 hpc1
  · have h : SBool.eval E (.not (.cmp .eq .W8 (.load 0 92 1) (.lit 2))) = true := hc1.1
    have hw : s.mem.written cc = false := by
      have e : SBool.eval E (.not (.cmp .eq .W8 (.load 0 92 1) (.lit 2))) =
        !SBool.eval E (.cmp .eq .W8 (.load 0 92 1) (.lit 2)) := rfl
      rw [e, hcmp] at h
      simpa using h
    rw [bs_skip (by simp [hw])] at hbs
    cases hbs
    ok_split wB2_f0 with g1 g2 g3 g4
    have hf1 := frR hm1 hwf g3 (r := 0) rfl (by decide)
    refine .done _ (BK.mat (bk_walk hB (lim := []) (by decide) (by decide) hf1 (hm1.kept hwf) hm1.df
      ((reg_of hm1 g1).trans ((eval_ptr rfl 8).trans (f8_add hs))) fun q hq =>
        reg_of hm1 (beq_iff_eq.mp (List.all_eq_true.mp g4 q hq))) hpc1)
  have hw : s.mem.written cc = true := by
    have h : SBool.eval E (.not (.cmp .eq .W8 (.load 0 92 1) (.lit 2))) = false := hc1.1
    have e : SBool.eval E (.not (.cmp .eq .W8 (.load 0 92 1) (.lit 2))) =
      !SBool.eval E (.cmp .eq .W8 (.load 0 92 1) (.lit 2)) := rfl
    rw [e, hcmp] at h
    simpa using h
  ok_split wB2_f1 with g1 g2 g3 g4 g5 g6 g7 g8 g9
  have hf1 := frR hm1 hwf g3 (r := 0) rfl (by decide)
  have hrsp1 : rspOf st1.data = F8 m := (reg_of hm1 g1).trans (ptr0 rfl)
  have hkp : ∀ q ∈ [Reg64.r12, .r14, .r15], reg st1.data q = reg st.data q := fun q hq =>
    reg_of hm1 (beq_iff_eq.mp (List.all_eq_true.mp g9 q hq))
  have ld : ∀ o, o + 8 ≤ 1744 → E.load 0 (8 + o) 8 = word st.data.dmem (at' (Fr m) o) := fun o ho => by
    rw [load_eq (r := 0) rfl hF8.1 (by omega_only [ho]), f8_at hs o]
  obtain ⟨hP, hQ⟩ := bk_cell hB hj (lim := [(0, 0, 8)]) (by decide) (by decide) hf1 (hm1.kept hwf) hm1.df hrsp1
    ((reg_of hm1 g7).trans ((eval_ptr rfl 72).trans (f8_at hs 64))) ((reg_of hm1 g4).trans (ld 280 (by decide)))
    ((reg_of hm1 g5).trans (ld 288 (by decide))) (c := ca) (Nat.lt_trans hB.kp.a28 (by decide))
    ((reg_of hm1 g6).trans ((ld 16 (by decide)).trans hB.w16)) hkp
  refine call_leaf hpc1 hcell hP fun st2 hpc2 hsp2 hq => hc st2 ?_
  obtain ⟨b2, cl2, hcs⟩ := hQ st2 hq (by rw [hsp2, hrsp1, f8_add hs])
  exact ⟨hpc2, b2, cl2, hw, (hcs .r13 rfl).trans ((reg_of hm1 g8).trans ((eval_ptr rfl 72).trans (f8_at hs 64)))⟩

end

end X86.Pilot.ExecScalarsBack
