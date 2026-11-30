module

public import X86.Pilot.ExecScalarsMulDefs
public import X86.Pilot.ExecScalarsMulWalks
public import X86.Pilot.ExecScalarsXorStep1
public meta import X86.Code.F.Execute_execute_scalars
public meta import X86.Sym

/-!
# `cpu::execute::execute_scalars`: the `MUL` arm to its back-solve

`wX1` from the arm: the three cells' bound checks refuted by the model's success, the first read's call by the tag 1,
to the back-solve (355, a cut): `Body` there by `keep_scr`.
-/

namespace X86.Pilot.ExecScalarsMulStep0

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.ExecPages X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsCuts X86.Pilot.ExecScalarsKeep
open X86.Pilot.ExecScalarsCongr X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsMemSpec
open X86.Pilot.ExecScalarsMemAt X86.Pilot.ExecScalarsXorDefs X86.Pilot.ExecScalarsXor X86.Pilot.ExecScalarsHeadStep
open X86.Pilot.ExecScalarsXorKit X86.Pilot.ExecScalarsSetStep1 X86.Pilot.ExecScalarsXorStep1
open X86.Pilot.ExecScalarsMulDefs
open X86.Code.F.Execute_execute_scalars

@[expose] public section

variable [AllocModel] [XHost]

theorem m0 {S : Sem} (GR : GRep S) {k : Nat} (hp : Placed code k) {m : MachineData}
    {s : StW S.G} {st : MachineState} {a b c : Nat} (hop : (ctx m).op s.pc = .mul a b c)
    (hA : ArmAt GR k m s st) (ha : s.fp + a < maxCells) (hb : s.fp + b < maxCells) (hc : s.fp + c < maxCells) :
    Eventually stepX (MAt GR k m s (s.fp + a) (s.fp + b) (s.fp + c) 355 s.mem) st := by
  have bd := hA.bd
  have hs := bd.stk
  obtain ⟨htag, ea, eb, ec⟩ := opOf_mul (d := m.dmem) (a := opA m s.pc) hop
  have hpc : st.pc = Host.addrOf (k + 337) := by rw [hA.pc, hop]; rfl
  have hfp := hA.ok.fp
  have ha' : s.fp + a < 268435456 := ha
  have hb' : s.fp + b < 268435456 := hb
  have hc' : s.fp + c < 268435456 := hc
  have hrec := (bd.prog.recs s.pc hA.lt).1
  have h8 : Mapped m.dmem (at' (opA m s.pc) 8) 8 := fun i hi => by
    have := hrec (8 + i) (by omega)
    unfold at'
    rwa [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hrax : st.data.regs.get64 .rax = BitVec.ofNat 64 a := hA.rax.trans (by rw [ea])
  have hrbp : st.data.regs.get64 .rbp = BitVec.ofNat 64 s.fp := hA.rbp
  have h12 : UnOp.apply .trunc .W32 (st.data.regs.get64 .r12) = BitVec.ofNat 64 b := by
    have : st.data.regs.get64 .r12 = word m.dmem (at' (opA m s.pc) 8) := hA.r12
    rw [this, trunc_word h8, eb]
  have hF8 := f8_map hs bd
  let E := Env.ofMachine st.data [(F8 m, 1752)] (fun _ => 0) (Host.addrOf (k + 426)).toBitVec
  have hwf : E.WF := by env_with [hF8] []
  have hl16 : E.load 0 16 8 = BitVec.ofNat 64 c := by
    rw [load_eq (r := 0) rfl hF8.1 (by decide), f8_at hs 8, hA.w8, shr_word h8, at_at, ec]
  have h10 : CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (st.data.regs.get64 .r10) (st.data.regs.get64 .r10))
      (BitVec.ofNat 64 0) = false := by
    rw [tst8 _ _ hA.r10, htag]
    rfl
  have hrsp8 : st.data.regs.get64 .rsp = F8 m + BitVec.ofNat 64 8 := bd.rsp.trans (f8_add hs).symm
  have hm : Match E SF st.data := by
    match_with using [SF] [hrsp8] []
  walk_open hp wX1 hwf hpc hm [hrax, hrbp, h12, hl16, h10] [ha', hb', hc', hfp] as st1 hm1 hc1 hpc1
  · exfalso
    have h : SBool.eval E (.cmp .eq .W8 (.bin .and .W8 (.reg .r10) (.reg .r10)) (.lit 0)) = true := hc1.1
    have e : SBool.eval E (.cmp .eq .W8 (.bin .and .W8 (.reg .r10) (.reg .r10)) (.lit 0)) =
      CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (st.data.regs.get64 .r10) (st.data.regs.get64 .r10))
        (BitVec.ofNat 64 0) := rfl
    rw [e, h10] at h
    exact absurd h (by decide)
  ok_split wX1_f4 with g1 g2 g3 g4 g5 g6 g7 g8 g9
  have hf1 := frR hm1 hwf g3 (r := 0) rfl (by decide)
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hscr : SameOutside st.data.dmem st1.data.dmem (Scr m) := hf1.mono fun q hq => scr_of8 hs (by decide) hq
  have hrsp1 : rspOf st1.data = rspOf st.data :=
    ((reg_of hm1 g1).trans ((eval_ptr rfl 8).trans (f8_add hs))).trans bd.rsp.symm
  obtain ⟨b1, d1⟩ := keep_scr bd hA.dec hscr hk1 hm1.df hrsp1
  have hcA : cA.eval E = BitVec.ofNat 64 (s.fp + a) := by
    show BinOp.apply .add .W64 (st.data.regs.get64 .rax) (st.data.regs.get64 .rbp) = _
    rw [hrax, hrbp, add_ofNat]
  have hcB : cB.eval E = BitVec.ofNat 64 (s.fp + b) := by
    show BinOp.apply .add .W64 (st.data.regs.get64 .rbp) (UnOp.apply .trunc .W32 (st.data.regs.get64 .r12)) = _
    rw [hrbp, h12, add_ofNat, Nat.add_comm]
  have hcC : cC.eval E = BitVec.ofNat 64 (s.fp + c) := by
    show BinOp.apply .add .W64 (st.data.regs.get64 .rbp) (E.load 0 16 8) = _
    rw [hrbp, hl16, add_ofNat, Nat.add_comm]
  have hr14 : (wX1.S4.reg .r14 == some (.reg .r14)) = true := List.all_eq_true.mp g9 .r14 (by simp)
  have hp60 : s.pc + 1 < 2 ^ 32 := by
    rw [← hA.w60]
    exact wordN4_lt ((fr_map hs).1.of_kept bd.cf.kept |>.shift (o := 60) (n' := 4) (by decide))
  have wa := fun (o n : Nat) (h0 : o + n ≤ 1744) (h2 : offL [(0, 16, 32), (0, 56, 64)] o n = true) =>
    walk_agree hs hf1 h0 h2
  have fw : ∀ o, o + 8 ≤ 1744 →
      word st1.data.dmem (at' (Fr m) o) = word st1.data.dmem (F8 m + BitVec.ofNat 64 (8 + o)) :=
    fun o _ => by rw [f8_at hs o]
  refine .done _ ⟨hpc1, b1, d1, ⟨?_, ?_, ?_, ⟨?_, ?_⟩, hA.ok, ha, hb, hc, hp60⟩, ?_, ?_, ?_, ?_⟩
  · rw [reg, reg_of hm1 (beq_iff_eq.mp hr14)]
    exact hA.r14
  · rw [fw 48 (by decide), Match.word hm1 hwf (r := 0) (sz := 1752) (by rw [g2]; rfl) rfl (by decide), g4]
    exact hA.r11
  · unfold u32
    rw [(wa 60 4 (by decide) (by decide)).wdN (by decide)]
    exact hA.w60
  · exact ((wa 424 8 (by decide) (by decide)).wd (by decide)).trans hA.sv.1
  · exact ((wa 504 8 (by decide) (by decide)).wd (by decide)).trans hA.sv.2
  · rw [reg, reg_of hm1 g7]
    exact hcB
  · rw [reg, reg_of hm1 g8]
    show low .W8 (UnOp.apply .trunc .W32 (st.data.regs.get64 .r10)) = _
    rw [low8_trunc32]
    exact hA.r10.trans (by rw [htag])
  · rw [fw 16 (by decide), Match.word hm1 hwf (r := 0) (sz := 1752) (by rw [g2]; rfl) rfl (by decide), g5]
    exact hcA
  · rw [fw 8 (by decide), Match.word hm1 hwf (r := 0) (sz := 1752) (by rw [g2]; rfl) rfl (by decide), g6]
    exact hcC

end

end X86.Pilot.ExecScalarsMulStep0
