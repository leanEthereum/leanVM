module

public import X86.Pilot.ExecScalarsBackStep1
public meta import X86.Code.F.Execute_execute_scalars
public meta import X86.Sym

/-!
# `cpu::execute::execute_scalars`: the `MUL` back-solve's tests

`b3`: `cell(b)`, `a`'s state byte and its being written kept in RBX's and RBP's low bytes (`mergeB`, `mergeP`).
`b4`: equal written-ness ends the back-solve (420), `b` the known operand goes to 909, else `cell(a)` again (`c0_eval`:
the test of equal written-ness). `b5`: `cell(b)` from 909.
-/

namespace X86.Pilot.ExecScalarsBack

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.ExecPages X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsCuts X86.Pilot.ExecScalarsKeep
open X86.Pilot.ExecScalarsCongr X86.Pilot.ExecScalarsMemAt X86.Pilot.ExecScalarsXorDefs X86.Pilot.ExecScalarsMulDefs
open X86.Pilot.ExecScalarsCellCall X86.Pilot.ExecScalarsXor
open X86.Code.F.Execute_execute_scalars

@[expose] public section

theorem low8eq {v n : Nat} (hv : v < 256) (hn : n < 256) :
    (low .W8 (BitVec.ofNat 64 v) == low .W8 (BitVec.ofNat 64 n)) = decide (v = n) := by
  have := eq8 (x := BitVec.ofNat 64 v) (n := n) (by simp only [BitVec.toNat_ofNat]; omega) hn
  simp only [CmpOp.apply, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show v < 2 ^ 64 by omega)] at this
  exact this

theorem mergeB [Labels] {E : Env} {v : Nat} (hl : E.load 0 92 1 = BitVec.ofNat 64 v) :
    low .W8 ((Sym.bin .merge .W8 (.reg .rbx) stB).eval E) = low .W8 (BitVec.ofNat 64 v) := by
  show low .W8 (BinOp.apply .merge .W8 (E.regs .rbx) (UnOp.apply .trunc .W8 (E.load 0 92 1))) = _
  simp only [BinOp.apply, UnOp.apply, Gf2.low8_replaceLow, low_ext, hl]

theorem mergeP [Labels] {E : Env} {v : Nat} (hv : v < 256) (hl : E.load 0 92 1 = BitVec.ofNat 64 v) :
    low .W8 ((Sym.bin .merge .W8 (.reg .rbp)
      (.ite (.cmp .eq .W8 (.bin .merge .W8 (.reg .rbx) stB) (.lit 2)) (.lit 1) (.lit 0))).eval E) =
      low .W8 (BitVec.ofNat 64 (if v = 2 then 1 else 0)) := by
  have hb := mergeB (E := E) hl
  show low .W8 (BinOp.apply .merge .W8 (E.regs .rbp)
    (if CmpOp.apply .eq .W8 ((Sym.bin .merge .W8 (.reg .rbx) stB).eval E) (BitVec.ofNat 64 2) then
      BitVec.ofNat 64 1 else BitVec.ofNat 64 0)) = _
  simp only [BinOp.apply, Gf2.low8_replaceLow, CmpOp.apply, hb, low8eq hv (show 2 < 256 by decide)]
  by_cases h : v = 2 <;> simp [h]

/-- The test of equal written-ness. -/
def c0S : SBool := .cmp .eq .W8 (.reg .rbp) (.bin .merge .W8 (.reg .rax)
  (.ite (.cmp .eq .W8 (.load 0 92 1) (.lit 2)) (.lit 1) (.lit 0)))

/-- The test of `a`'s state byte. -/
def bxS : SBool := .not (.cmp .eq .W8 (.reg .rbx) (.lit 2))

/-- The test of equal written-ness: `a`'s flag in RBP's low byte against `b`'s state byte. -/
theorem c0_eval [Labels] {E : Env} {sa sb : Nat} (hb : sb < 256)
    (hbp : low .W8 (E.regs .rbp) = low .W8 (BitVec.ofNat 64 (if sa = 2 then 1 else 0)))
    (hl : E.load 0 92 1 = BitVec.ofNat 64 sb) : SBool.eval E c0S = (decide (sa = 2) == decide (sb = 2)) := by
  show CmpOp.apply .eq .W8 (E.regs .rbp) (BinOp.apply .merge .W8 (E.regs .rax)
    (if CmpOp.apply .eq .W8 (E.load 0 92 1) (BitVec.ofNat 64 2) then BitVec.ofNat 64 1 else BitVec.ofNat 64 0)) = _
  simp only [CmpOp.apply, BinOp.apply, Gf2.low8_replaceLow, hbp, hl, low8eq hb (show 2 < 256 by decide)]
  by_cases h1 : sa = 2 <;> by_cases h2 : sb = 2 <;> simp [h1, h2] <;> decide

theorem written_eq (mw : MemW) (c : Nat) : mw.written c = decide ((mw.cell c).st = 2) := by
  unfold MemW.written
  by_cases h : (mw.cell c).st = 2 <;> simp [h]

theorem trunc32_of {c : Nat} (hc : c < 2 ^ 32) : UnOp.apply .trunc .W32 (BitVec.ofNat 64 c) = BitVec.ofNat 64 c := by
  apply BitVec.eq_of_toNat_eq
  simp only [UnOp.apply, ext, low, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Width.bits]
  omega

variable [AllocModel] [XHost] {S : Sem} {GR : GRep S}

theorem b3 {k : Nat} (hp : Placed code k) (hcell : Spec (Labels.label cellL) MemCell.Pre MemCell.Post)
    {m : MachineData} {s : StW S.G} {ca cb cc : Nat} {st : MachineState} {Q : MachineState → Prop} (hj : JtOk m)
    (hA : C369 GR k m s ca cb cc st)
    (hc : ∀ st', C377 GR k m s ca cb cc st' → Eventually stepX Q st') : Eventually stepX Q st := by
  have hB := hA.bk
  have bd := hB.bd
  have hs := bd.stk
  have hF8 := f8_map hs bd
  let E := Env.ofMachine st.data [(F8 m, 1752)] (fun _ => 0) (Host.addrOf (k + 377)).toBitVec
  have hwf : E.WF := by env_with [hF8] []
  have hrsp8 : st.data.regs.get64 .rsp = F8 m + BitVec.ofNat 64 8 := bd.rsp.trans (f8_add hs).symm
  have hm : Match E SF st.data := by
    match_with using [SF] [hrsp8] []
  obtain ⟨l92, lt⟩ := ld92 hs hF8.1 (vars := fun _ => 0) (ret := (Host.addrOf (k + 377)).toBitVec) hA.cl
  walk_open hp wB3 hwf hA.pc hm [] [] as st1 hm1 hc1 hpc1
  ok_split wB3_f0 with g1 g2 g3 g4 g5 g6 g7 g8 g9 g10
  have hf1 := frR hm1 hwf g3 (r := 0) rfl (by decide)
  have hrsp1 : rspOf st1.data = F8 m := (reg_of hm1 g1).trans (ptr0 rfl)
  have hkp : ∀ q ∈ [Reg64.r12, .r13, .r14, .r15], reg st1.data q = reg st.data q := fun q hq =>
    reg_of hm1 (beq_iff_eq.mp (List.all_eq_true.mp g10 q hq))
  have ld : ∀ o, o + 8 ≤ 1744 → E.load 0 (8 + o) 8 = word st.data.dmem (at' (Fr m) o) := fun o ho => by
    rw [load_eq (r := 0) rfl hF8.1 (by omega_only [ho]), f8_at hs o]
  have hcb : cb < 2 ^ 32 := Nat.lt_trans hB.kp.b28 (by decide)
  obtain ⟨hP, hQ⟩ := bk_cell hB hj (lim := [(0, 0, 8)]) (by decide) (by decide) hf1 (hm1.kept hwf) hm1.df hrsp1
    ((reg_of hm1 g7).trans hA.r13) ((reg_of hm1 g4).trans (ld 280 (by decide)))
    ((reg_of hm1 g5).trans (ld 288 (by decide))) (c := cb) hcb
    ((reg_of hm1 g6).trans (by
      show UnOp.apply .trunc .W32 (st.data.regs.get64 .r12) = _
      rw [show st.data.regs.get64 .r12 = _ from hB.r12, trunc32_of hcb]))
    fun q hq => hkp q (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq ⊢; rcases hq with h | h | h <;>
      simp [h])
  refine call_leaf hpc1 hcell hP fun st2 hpc2 hsp2 hq => hc st2 ?_
  obtain ⟨b2, cl2, hcs⟩ := hQ st2 hq (by rw [hsp2, hrsp1, f8_add hs])
  refine ⟨hpc2, b2, cl2, hA.wc, ?_, ?_, lt⟩
  · exact (congrArg (low .W8) ((hcs .rbx rfl).trans (reg_of hm1 g8))).trans (mergeB l92)
  · exact (congrArg (low .W8) ((hcs .rbp rfl).trans (reg_of hm1 g9))).trans (mergeP lt l92)

theorem b4 {k : Nat} (hp : Placed code k) (hcell : Spec (Labels.label cellL) MemCell.Pre MemCell.Post)
    {m : MachineData} {s : StW S.G} {ca cb cc : Nat} {mb : MemW} {st : MachineState} (hj : JtOk m)
    (hbs : backSolve S ca cb cc s.mem = .ok mb) (hA : C377 GR k m s ca cb cc st)
    (h9 : ∀ st', C909 GR k m s ca cb cc st' → Eventually stepX (MAt GR k m s ca cb cc 420 mb) st')
    (hc : ∀ st', CK GR k m s ca cb cc 389 ca cb st' → Eventually stepX (MAt GR k m s ca cb cc 420 mb) st') :
    Eventually stepX (MAt GR k m s ca cb cc 420 mb) st := by
  have hB := hA.bk
  have bd := hB.bd
  have hs := bd.stk
  have hF8 := f8_map hs bd
  let E := Env.ofMachine st.data [(F8 m, 1752)] (fun _ => 0) (Host.addrOf (k + 389)).toBitVec
  have hwf : E.WF := by env_with [hF8] []
  have hrsp8 : st.data.regs.get64 .rsp = F8 m + BitVec.ofNat 64 8 := bd.rsp.trans (f8_add hs).symm
  have hm : Match E SF st.data := by
    match_with using [SF] [hrsp8] []
  obtain ⟨l92, lt⟩ := ld92 hs hF8.1 (vars := fun _ => 0) (ret := (Host.addrOf (k + 389)).toBitVec) hA.cl
  have hc0 := c0_eval (E := E) lt hA.rbp l92
  have hbx : SBool.eval E bxS = !decide ((s.mem.cell ca).st = 2) := by
    show (!CmpOp.apply .eq .W8 (st.data.regs.get64 .rbx) (BitVec.ofNat 64 2)) = _
    simp only [CmpOp.apply]
    rw [show low .W8 (st.data.regs.get64 .rbx) = _ from hA.rbx, low8eq hA.sa (by decide)]
  have wa := written_eq s.mem ca
  have wb := written_eq s.mem cb
  walk_open hp wB4 hwf hA.pc hm [] [] as st1 hm1 hc1 hpc1
  · have h : SBool.eval E c0S = true := hc1.1
    rw [hc0] at h
    simp only [beq_iff_eq] at h
    rw [bs_skip (by rw [hA.wc, wa, wb, h]; simp)] at hbs
    cases hbs
    ok_split wB4_f0 with g1 g2 g3 g4
    exact .done _ (BK.mat (bk_walk hB (lim := []) (by decide) (by decide) (frR hm1 hwf g3 (r := 0) rfl (by decide))
      (hm1.kept hwf) hm1.df ((reg_of hm1 g1).trans ((eval_ptr rfl 8).trans (f8_add hs))) fun q hq =>
        reg_of hm1 (beq_iff_eq.mp (List.all_eq_true.mp g4 q hq))) hpc1)
  · have h1 : SBool.eval E bxS = true := hc1.1
    have h2 : SBool.eval E c0S = false := hc1.2.1
    rw [hbx] at h1
    rw [hc0] at h2
    have ha' : decide ((s.mem.cell ca).st = 2) = false := by simpa using h1
    rw [ha'] at h2
    have hb' : decide ((s.mem.cell cb).st = 2) = true := by simpa using h2
    ok_split wB4_f1 with g1 g2 g3 g4
    exact h9 _ ⟨hpc1, bk_walk hB (lim := []) (by decide) (by decide) (frR hm1 hwf g3 (r := 0) rfl (by decide))
      (hm1.kept hwf) hm1.df ((reg_of hm1 g1).trans ((eval_ptr rfl 8).trans (f8_add hs))) (fun q hq =>
        reg_of hm1 (beq_iff_eq.mp (List.all_eq_true.mp g4 q hq))), hA.wc, wa.trans ha', wb.trans hb'⟩
  have h1 : SBool.eval E bxS = false := hc1.1
  have h2 : SBool.eval E c0S = false := hc1.2.1
  rw [hbx] at h1
  rw [hc0] at h2
  have ha' : decide ((s.mem.cell ca).st = 2) = true := by simpa using h1
  rw [ha'] at h2
  have hb' : decide ((s.mem.cell cb).st = 2) = false := by simpa using h2
  have hwa : s.mem.written ca = true := wa.trans ha'
  have hwb : s.mem.written cb = false := wb.trans hb'
  ok_split wB4_f2 with g1 g2 g3 g4 g5 g6 g7 g8 g9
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
  refine ⟨hpc2, b2, cl2, (hcs .r13 rfl).trans ((reg_of hm1 g8).trans ((eval_ptr rfl 72).trans (f8_at hs 64))), ?_,
    hB.kp.b28⟩
  rw [bs_known hA.wc (by rw [hwa, hwb]; decide), hwa]
  rfl

theorem b5 {k : Nat} (hp : Placed code k) (hcell : Spec (Labels.label cellL) MemCell.Pre MemCell.Post)
    {m : MachineData} {s : StW S.G} {ca cb cc : Nat} {st : MachineState} {Q : MachineState → Prop} (hj : JtOk m)
    (hA : C909 GR k m s ca cb cc st)
    (hc : ∀ st', CK GR k m s ca cb cc 915 cb ca st' → Eventually stepX Q st') : Eventually stepX Q st := by
  have hB := hA.bk
  have bd := hB.bd
  have hs := bd.stk
  have hF8 := f8_map hs bd
  let E := Env.ofMachine st.data [(F8 m, 1752)] (fun _ => 0) (Host.addrOf (k + 915)).toBitVec
  have hwf : E.WF := by env_with [hF8] []
  have hrsp8 : st.data.regs.get64 .rsp = F8 m + BitVec.ofNat 64 8 := bd.rsp.trans (f8_add hs).symm
  have hm : Match E SF st.data := by
    match_with using [SF] [hrsp8] []
  walk_open hp wB5 hwf hA.pc hm [] [] as st1 hm1 hc1 hpc1
  ok_split wB5_f0 with g1 g2 g3 g4 g5 g6 g7 g8 g9
  have hf1 := frR hm1 hwf g3 (r := 0) rfl (by decide)
  have hrsp1 : rspOf st1.data = F8 m := (reg_of hm1 g1).trans (ptr0 rfl)
  have hkp : ∀ q ∈ [Reg64.r12, .r14, .r15], reg st1.data q = reg st.data q := fun q hq =>
    reg_of hm1 (beq_iff_eq.mp (List.all_eq_true.mp g9 q hq))
  have ld : ∀ o, o + 8 ≤ 1744 → E.load 0 (8 + o) 8 = word st.data.dmem (at' (Fr m) o) := fun o ho => by
    rw [load_eq (r := 0) rfl hF8.1 (by omega_only [ho]), f8_at hs o]
  have hcb : cb < 2 ^ 32 := Nat.lt_trans hB.kp.b28 (by decide)
  obtain ⟨hP, hQ⟩ := bk_cell hB hj (lim := [(0, 0, 8)]) (by decide) (by decide) hf1 (hm1.kept hwf) hm1.df hrsp1
    ((reg_of hm1 g7).trans ((eval_ptr rfl 72).trans (f8_at hs 64))) ((reg_of hm1 g4).trans (ld 280 (by decide)))
    ((reg_of hm1 g5).trans (ld 288 (by decide))) (c := cb) hcb
    ((reg_of hm1 g6).trans (by
      show UnOp.apply .trunc .W32 (st.data.regs.get64 .r12) = _
      rw [show st.data.regs.get64 .r12 = _ from hB.r12, trunc32_of hcb])) hkp
  refine call_leaf hpc1 hcell hP fun st2 hpc2 hsp2 hq => hc st2 ?_
  obtain ⟨b2, cl2, hcs⟩ := hQ st2 hq (by rw [hsp2, hrsp1, f8_add hs])
  refine ⟨hpc2, b2, cl2, (hcs .r13 rfl).trans ((reg_of hm1 g8).trans ((eval_ptr rfl 72).trans (f8_at hs 64))), ?_,
    hB.kp.a28⟩
  rw [bs_known hA.wc (by rw [hA.wa, hA.wb]; decide), hA.wa]
  rfl

end

end X86.Pilot.ExecScalarsBack
