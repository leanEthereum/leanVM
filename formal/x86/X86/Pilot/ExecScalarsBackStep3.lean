module

public import X86.Pilot.ExecScalarsBackStep2
public meta import X86.Code.F.Execute_execute_scalars
public meta import X86.Sym

/-!
# `cpu::execute::execute_scalars`: the `MUL` back-solve's known operand

From the known cell (389 for `a`, 915 for `b`): a zero known word is the model's `backSolve` fault (921, refuted by
the model's success), else the target and the known word's high half saved, its low half in RBX, and `cell(c)`
(`b6a`, `b6b`), to `C403`.
-/

namespace X86.Pilot.ExecScalarsBack

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.ExecPages X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsCuts X86.Pilot.ExecScalarsKeep
open X86.Pilot.ExecScalarsCongr X86.Pilot.ExecScalarsMemAt X86.Pilot.ExecScalarsXorDefs X86.Pilot.ExecScalarsMulDefs
open X86.Pilot.ExecScalarsCellCall X86.Pilot.ExecScalarsXor
open X86.Code.F.Execute_execute_scalars

@[expose] public section

/-- The zero test of the known word. -/
def z0S : SBool := .cmp .eq .W64 (.bin .or .W64 (.load 0 80 8) (.load 0 72 8)) (.lit 0)

variable [AllocModel] [XHost] {S : Sem} {GR : GRep S}

omit [XHost] in
/-- The cell's words at frame offsets 64 and 72 as the walks load them. -/
theorem ld72 {m : MachineData} {st : MachineState} (hs : Stk (1736 + cStk) m) (hF : Mapped st.data.dmem (F8 m) 1752)
    {vars : Nat → BitVec 64} {ret : BitVec 64} {x : CellW} (hcl : cellOf st.data.dmem (at' (Fr m) 64) = x) :
    (Env.ofMachine st.data [(F8 m, 1752)] vars ret).load 0 72 8 = x.w.1 ∧
      (Env.ofMachine st.data [(F8 m, 1752)] vars ret).load 0 80 8 = x.w.2 := by
  rw [← hcl, load_eq (r := 0) rfl hF (by decide), load_eq (r := 0) rfl hF (by decide), f8_at hs 64, f8_at hs 72]
  exact ⟨rfl, by show _ = word _ (at' (at' (Fr m) 64) 8); rw [at_add]⟩

omit [AllocModel] [XHost] in
theorem z0_eval [Labels] {E : Env} {w : W2} (h72 : E.load 0 72 8 = w.1) (h80 : E.load 0 80 8 = w.2) :
    SBool.eval E z0S = decide (w = (0#64, 0#64)) := by
  show CmpOp.apply .eq .W64 (BinOp.apply .or .W64 (E.load 0 80 8) (E.load 0 72 8)) (BitVec.ofNat 64 0) = _
  rw [or0, h72, h80]

/-- **After `cell(c)` from a known cell**: `C403`. -/
theorem c403_of {k : Nat} {m : MachineData} {s : StW S.G} {ca cb cc o kc tg : Nat} {st st1 st2 : MachineState}
    (hA : CK GR k m s ca cb cc o kc tg st) (hne : s.mem.get kc ≠ (0, 0))
    (hpc2 : st2.pc = Host.addrOf (k + 403)) (b2 : BK GR m s ca cb cc s.mem st2)
    (cl2 : cellOf st2.data.dmem (at' (Fr m) 64) = s.mem.cell cc)
    (hf2 : SameOutside st1.data.dmem st2.data.dmem (InRange (at' (Fr m) 64) 24))
    (hbx : reg st2.data .rbx = (s.mem.get kc).1) (h488 : word st1.data.dmem (at' (Fr m) 488) = (s.mem.get kc).2)
    (h436 : wordN st1.data.dmem (at' (Fr m) 436) 4 = BitVec.ofNat 64 tg) :
    C403 GR k m s ca cb cc (s.mem.get kc) tg st2 := by
  have hs := hA.bk.bd.stk
  have tg32 : tg < 2 ^ 64 := Nat.lt_trans hA.tg28 (by decide)
  refine ⟨hpc2, b2, cl2, hbx, ?_, ?_, ?_, hA.tg28⟩
  · rw [← h488]
    exact word_congr fun i hi => hf2 _ (out64 hs (o := 488) (n := 8) (by decide) (by decide) hi)
  · unfold u32
    rw [wordN_congr fun i hi => hf2 _ (out64 hs (o := 436) (n := 4) (by decide) (by decide) hi), h436,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt tg32]
  · rw [hA.hbs]
    simp only [hne, ↓reduceIte]

theorem b6a {k : Nat} (hp : Placed code k) (hcell : Spec (Labels.label cellL) MemCell.Pre MemCell.Post)
    {m : MachineData} {s : StW S.G} {ca cb cc : Nat} {mb : MemW} {st : MachineState} {Q : MachineState → Prop}
    (hj : JtOk m) (hok : backSolve S ca cb cc s.mem = .ok mb) (hA : CK GR k m s ca cb cc 389 ca cb st)
    (hc : ∀ st', C403 GR k m s ca cb cc (s.mem.get ca) cb st' → Eventually stepX Q st') : Eventually stepX Q st := by
  have hB := hA.bk
  have bd := hB.bd
  have hs := bd.stk
  have hF8 := f8_map hs bd
  let E := Env.ofMachine st.data [(F8 m, 1752)] (fun _ => 0) (Host.addrOf (k + 403)).toBitVec
  have hwf : E.WF := by env_with [hF8] []
  have hrsp8 : st.data.regs.get64 .rsp = F8 m + BitVec.ofNat 64 8 := bd.rsp.trans (f8_add hs).symm
  have hm : Match E SF st.data := by
    match_with using [SF] [hrsp8] []
  obtain ⟨l72, l80⟩ := ld72 hs hF8.1 (vars := fun _ => 0) (ret := (Host.addrOf (k + 403)).toBitVec) hA.cl
  have hz := z0_eval (E := E) l72 l80
  walk_open hp wB6 hwf hA.pc hm [] [] as st1 hm1 hc1 hpc1
  · exfalso
    have h : SBool.eval E z0S = true := hc1.1
    rw [hz] at h
    have h0' : (s.mem.cell ca).w = (0#64, 0#64) := by simpa using h
    have h0 : s.mem.get ca = (0, 0) := h0'
    rw [hA.hbs] at hok
    simp only [h0] at hok
    exact absurd hok (by simp)
  have hne : s.mem.get ca ≠ (0, 0) := by
    have h : SBool.eval E z0S = false := hc1.1
    rw [hz] at h
    have h' : ¬(s.mem.cell ca).w = (0#64, 0#64) := by simpa using h
    exact h'
  ok_split wB6_f1 with g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11
  have hf1 := frR hm1 hwf g3 (r := 0) rfl (by decide)
  have hrsp1 : rspOf st1.data = F8 m := (reg_of hm1 g1).trans (ptr0 rfl)
  have hkp : ∀ q ∈ [Reg64.r12, .r13, .r14, .r15], reg st1.data q = reg st.data q := fun q hq =>
    reg_of hm1 (beq_iff_eq.mp (List.all_eq_true.mp g11 q hq))
  have ld : ∀ o, o + 8 ≤ 1744 → E.load 0 (8 + o) 8 = word st.data.dmem (at' (Fr m) o) := fun o ho => by
    rw [load_eq (r := 0) rfl hF8.1 (by omega_only [ho]), f8_at hs o]
  have hcb : cb < 2 ^ 32 := Nat.lt_trans hB.kp.b28 (by decide)
  obtain ⟨hP, hQ⟩ := bk_cell hB hj (by decide) (by decide) hf1 (hm1.kept hwf) hm1.df hrsp1
    ((reg_of hm1 g7).trans hA.r13) ((reg_of hm1 g4).trans (ld 280 (by decide)))
    ((reg_of hm1 g5).trans (ld 288 (by decide))) (c := cc) (Nat.lt_trans hB.kp.c28 (by decide))
    ((reg_of hm1 g6).trans ((ld 8 (by decide)).trans hB.w8))
    fun q hq => hkp q (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq ⊢; rcases hq with h | h | h <;>
      simp [h])
  refine call_leaf hpc1 hcell hP fun st2 hpc2 hsp2 hq => hc st2 ?_
  obtain ⟨b2, cl2, hcs⟩ := hQ st2 hq (by rw [hsp2, hrsp1, f8_add hs])
  have hf2 := hq.2.1
  rw [show st1.data.regs.get64 .rdi = at' (Fr m) 64 from (reg_of hm1 g7).trans hA.r13]
    at hf2
  refine c403_of hA hne hpc2 b2 cl2 hf2 ((hcs .rbx rfl).trans ((reg_of hm1 g8).trans l72)) ?_ ?_
  · rw [← f8_at hs 488, Match.word hm1 hwf (r := 0) (sz := 1752) (by rw [g2]; rfl) rfl (by decide), g10]
    exact l80
  · rw [← f8_at hs 436, match_wordN hm1 hwf (r := 0) (by rw [g2]; rfl) rfl (by decide) (by decide), g9]
    show UnOp.apply .trunc .W32 (st.data.regs.get64 .r12) = _
    rw [show st.data.regs.get64 .r12 = _ from hB.r12, trunc32_of hcb]

theorem b6b {k : Nat} (hp : Placed code k) (hcell : Spec (Labels.label cellL) MemCell.Pre MemCell.Post)
    {m : MachineData} {s : StW S.G} {ca cb cc : Nat} {mb : MemW} {st : MachineState} {Q : MachineState → Prop}
    (hj : JtOk m) (hok : backSolve S ca cb cc s.mem = .ok mb) (hA : CK GR k m s ca cb cc 915 cb ca st)
    (hc : ∀ st', C403 GR k m s ca cb cc (s.mem.get cb) ca st' → Eventually stepX Q st') : Eventually stepX Q st := by
  have hB := hA.bk
  have bd := hB.bd
  have hs := bd.stk
  have hF8 := f8_map hs bd
  let E := Env.ofMachine st.data [(F8 m, 1752)] (fun _ => 0) (Host.addrOf (k + 403)).toBitVec
  have hwf : E.WF := by env_with [hF8] []
  have hrsp8 : st.data.regs.get64 .rsp = F8 m + BitVec.ofNat 64 8 := bd.rsp.trans (f8_add hs).symm
  have hm : Match E SF st.data := by
    match_with using [SF] [hrsp8] []
  obtain ⟨l72, l80⟩ := ld72 hs hF8.1 (vars := fun _ => 0) (ret := (Host.addrOf (k + 403)).toBitVec) hA.cl
  have hz := z0_eval (E := E) l72 l80
  walk_open hp wB7 hwf hA.pc hm [] [] as st1 hm1 hc1 hpc1
  rotate_left
  · exfalso
    have h : SBool.eval E (.not z0S) = false := hc1.1
    have h' : SBool.eval E z0S = true := by simpa [SBool.eval] using h
    rw [hz] at h'
    have h0' : (s.mem.cell cb).w = (0#64, 0#64) := by simpa using h'
    have h0 : s.mem.get cb = (0, 0) := h0'
    rw [hA.hbs] at hok
    simp only [h0] at hok
    exact absurd hok (by simp)
  have hne : s.mem.get cb ≠ (0, 0) := by
    have h : SBool.eval E (.not z0S) = true := hc1.1
    have h' : SBool.eval E z0S = false := by simpa [SBool.eval] using h
    rw [hz] at h'
    have h'' : ¬(s.mem.cell cb).w = (0#64, 0#64) := by simpa using h'
    exact h''
  ok_split wB7_f0 with g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11
  have hf1 := frR hm1 hwf g3 (r := 0) rfl (by decide)
  have hrsp1 : rspOf st1.data = F8 m := (reg_of hm1 g1).trans (ptr0 rfl)
  have hkp : ∀ q ∈ [Reg64.r12, .r13, .r14, .r15], reg st1.data q = reg st.data q := fun q hq =>
    reg_of hm1 (beq_iff_eq.mp (List.all_eq_true.mp g11 q hq))
  have ld : ∀ o, o + 8 ≤ 1744 → E.load 0 (8 + o) 8 = word st.data.dmem (at' (Fr m) o) := fun o ho => by
    rw [load_eq (r := 0) rfl hF8.1 (by omega_only [ho]), f8_at hs o]
  have hca : ca < 2 ^ 32 := Nat.lt_trans hB.kp.a28 (by decide)
  obtain ⟨hP, hQ⟩ := bk_cell hB hj (by decide) (by decide) hf1 (hm1.kept hwf) hm1.df hrsp1
    ((reg_of hm1 g7).trans hA.r13) ((reg_of hm1 g4).trans (ld 280 (by decide)))
    ((reg_of hm1 g5).trans (ld 288 (by decide))) (c := cc) (Nat.lt_trans hB.kp.c28 (by decide))
    ((reg_of hm1 g6).trans ((ld 8 (by decide)).trans hB.w8))
    fun q hq => hkp q (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq ⊢; rcases hq with h | h | h <;>
      simp [h])
  refine call_leaf hpc1 hcell hP fun st2 hpc2 hsp2 hq => hc st2 ?_
  obtain ⟨b2, cl2, hcs⟩ := hQ st2 hq (by rw [hsp2, hrsp1, f8_add hs])
  have hf2 := hq.2.1
  rw [show st1.data.regs.get64 .rdi = at' (Fr m) 64 from (reg_of hm1 g7).trans hA.r13]
    at hf2
  refine c403_of hA hne hpc2 b2 cl2 hf2 ((hcs .rbx rfl).trans ((reg_of hm1 g8).trans l72)) ?_ ?_
  · rw [← f8_at hs 488, Match.word hm1 hwf (r := 0) (sz := 1752) (by rw [g2]; rfl) rfl (by decide), g10]
    exact l80
  · rw [← f8_at hs 436, match_wordN hm1 hwf (r := 0) (by rw [g2]; rfl) rfl (by decide) (by decide), g9]
    show UnOp.apply .trunc .W32 (E.load 0 24 8) = _
    rw [ld 16 (by decide), hB.w16, trunc32_of hca]

end

end X86.Pilot.ExecScalarsBack
