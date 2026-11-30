module

public import X86.Pilot.ExecScalarsXorDefs
public import X86.Pilot.ExecScalarsXorWalks
public import X86.Pilot.ExecScalarsXorKit
public import X86.Pilot.ExecScalarsSetStep1
public meta import X86.Code.F.Execute_execute_scalars
public meta import X86.Sym

/-!
# `cpu::execute::execute_scalars`: the `XOR` arm to the first read's return

`wX1` from the arm: the three cells' bound checks refuted by the model's success, the tag's test (`MUL`'s back-solve)
by the tag 0, then `Mem::read(fp + a)` by `ReadSpec`; `Body` after it by `keep_scr` and `ret_body`.
-/

namespace X86.Pilot.ExecScalarsXorStep1

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.ExecPages X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsCuts X86.Pilot.ExecScalarsKeep
open X86.Pilot.ExecScalarsCongr X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsMemSpec
open X86.Pilot.ExecScalarsMemAt X86.Pilot.ExecScalarsXorDefs X86.Pilot.ExecScalarsXor X86.Pilot.ExecScalarsHeadStep
open X86.Pilot.ExecScalarsXorKit X86.Pilot.ExecScalarsRead X86.Pilot.ExecScalarsSetStep1
open X86.Code.F.Execute_execute_scalars

@[expose] public section

theorem low8_trunc32 (x : BitVec 64) : low .W8 (UnOp.apply .trunc .W32 x) = low .W8 x := by
  apply BitVec.eq_of_toNat_eq
  simp only [UnOp.apply, ext, low, BitVec.toNat_setWidth, Width.bits]
  omega

theorem at_at (F : BitVec 64) (a b : Nat) : at' (at' F a) b = at' F (a + b) := by
  unfold at'
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

/-- `UFit` through a change keeping the reads vector's capacity and length words. -/
theorem ufit_congr {d d' : DataMem} {F : BitVec 64} (h0 : Agree d d' (at' F 376) 8) (h1 : Agree d d' (at' F 392) 8)
    (h : UFit d F) : UFit d' F := by
  have e1 : at' (at' F 272) 104 = at' F 376 := at_at F 272 104
  have e2 : at' F 376 + BitVec.ofNat 64 16 = at' F 392 := at_at F 376 16
  have hc : capAt d' (at' (at' F 272) 104) = capAt d (at' (at' F 272) 104) := by
    unfold capAt
    rw [e1, h0.wd (by decide)]
  have hl : lenAt d' (at' (at' F 272) 104) = lenAt d (at' (at' F 272) 104) := by
    unfold lenAt
    rw [e1, e2, h1.wd (by decide)]
  unfold UFit
  rw [hc, hl]
  exact h

variable [AllocModel] [XHost]

theorem x1 {S : Sem} (GR : GRep S) {k : Nat} (hp : Placed code k) (hrd : ReadSpec) {m : MachineData}
    {s : StW S.G} {st : MachineState} {a b c : Nat} (hop : (ctx m).op s.pc = .xor a b c)
    (hA : ArmAt GR k m s st) (ha : s.fp + a < maxCells) (hb : s.fp + b < maxCells) (hc : s.fp + c < maxCells)
    (hfit : UFit st.data.dmem (Fr m)) :
    Eventually stepX (XA GR k m s (s.fp + a) (s.fp + b) (s.fp + c) 0 (s.mem.read (s.fp + a)).2
      (s.mem.read (s.fp + a)).1) st := by
  have bd := hA.bd
  have hs := bd.stk
  obtain ⟨htag, ea, eb, ec⟩ := opOf_xor (d := m.dmem) (a := opA m s.pc) hop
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
      (BitVec.ofNat 64 0) = true := by
    rw [tst8 _ _ hA.r10, htag]
    rfl
  have hrsp8 : st.data.regs.get64 .rsp = F8 m + BitVec.ofNat 64 8 := bd.rsp.trans (f8_add hs).symm
  have hm : Match E SF st.data := by
    match_with using [SF] [hrsp8] []
  walk_open hp wX1 hwf hpc hm [hrax, hrbp, h12, hl16, h10] [ha', hb', hc', hfp] as st1 hm1 hc1 hpc1
  rotate_left
  · exfalso
    have h : SBool.eval E (.cmp .eq .W8 (.bin .and .W8 (.reg .r10) (.reg .r10)) (.lit 0)) = false := hc1.1
    have e : SBool.eval E (.cmp .eq .W8 (.bin .and .W8 (.reg .r10) (.reg .r10)) (.lit 0)) =
      CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (st.data.regs.get64 .r10) (st.data.regs.get64 .r10))
        (BitVec.ofNat 64 0) := rfl
    rw [e, h10] at h
    exact absurd h (by decide)
  ok_split wX1_f3 with g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11 g12
  have hf1 := frR hm1 hwf g3 (r := 0) rfl (by decide)
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hscr : SameOutside st.data.dmem st1.data.dmem (Scr m) := hf1.mono fun q hq => scr_of8 hs (by decide) hq
  obtain ⟨bF, dF⟩ := keep_scr (st' := frSt st st1.data) bd hA.dec hscr hk1 hm1.df rfl
  have hrsp1 : rspOf st1.data = F8 m := (reg_of hm1 g1).trans (ptr0 rfl)
  have hMC := memCallAt_of hs bF (d1 := st1.data) rfl rfl hrsp1
  have hcA : cA.eval E = BitVec.ofNat 64 (s.fp + a) := by
    show BinOp.apply .add .W64 (st.data.regs.get64 .rax) (st.data.regs.get64 .rbp) = _
    rw [hrax, hrbp, add_ofNat]
  have hcB : cB.eval E = BitVec.ofNat 64 (s.fp + b) := by
    show BinOp.apply .add .W64 (st.data.regs.get64 .rbp) (UnOp.apply .trunc .W32 (st.data.regs.get64 .r12)) = _
    rw [hrbp, h12, add_ofNat, Nat.add_comm]
  have hcC : cC.eval E = BitVec.ofNat 64 (s.fp + c) := by
    show BinOp.apply .add .W64 (st.data.regs.get64 .rbp) (E.load 0 16 8) = _
    rw [hrbp, hl16, add_ofNat, Nat.add_comm]
  have hrdi : st1.data.regs.get64 .rdi = at' (Fr m) 272 :=
    (reg_of hm1 g7).trans ((eval_ptr rfl 280).trans (f8_at hs 272))
  have hrsi : st1.data.regs.get64 .rsi = BitVec.ofNat 64 (s.fp + a) := (reg_of hm1 g9).trans hcA
  have hsi : (st1.data.regs.get64 .rsi).toNat = s.fp + a := by
    rw [hrsi, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (show s.fp + a < 2 ^ 64 by omega_only [ha'])
  have hmem : memOf st1.data.dmem (at' (Fr m) 272) = s.mem := dF.1
  have hfit1 : UFit st1.data.dmem (Fr m) :=
    ufit_congr (walk_agree hs hf1 (by decide) (by decide)) (walk_agree hs hf1 (by decide) (by decide)) hfit
  have hPre : ReadPre st1.data := by
    refine ⟨by rw [reg, hrdi]; exact hMC, by rw [reg, hsi]; omega, ?_⟩
    rw [reg, hrdi]
    exact hfit1
  refine call_leaf hpc1 hrd hPre fun st2 hpc2 hsp2 hq => .done _ ?_
  obtain ⟨hrax2, hrdx2, he, hcs, hdf2⟩ := hq
  simp only [reg] at hrax2 hrdx2 he
  rw [hrdi, hsi, hmem] at hrax2 hrdx2 he
  rw [win_eq hs hrsp1] at he
  have hrsp2 : rspOf st2.data = Fr m := hsp2.trans (by rw [hrsp1]; exact f8_add hs)
  obtain ⟨b2, d2⟩ := ret_body bF dF he (fun _ h => .inr h) hdf2 hrsp2
  have both : ∀ o' n', o' + n' ≤ 1744 → (o' + n' ≤ 272 ∨ 416 ≤ o') →
      offL [(0, 0, 8), (0, 16, 32), (0, 56, 64)] o' n' = true →
      Agree st.data.dmem st2.data.dmem (at' (Fr m) o') n' := fun o' n' h0 h1 h2 =>
    agree_trans (walk_agree hs hf1 h0 h2) (fr_call bF he h0 h1 fun i hi => winM_fr hs h0 hi)
  have cw : ∀ o', o' + 8 ≤ 272 → word st2.data.dmem (at' (Fr m) o') = word st1.data.dmem (at' (Fr m) o') :=
    fun o' h0 => (fr_call bF he (o := o') (n := 8) (by omega) (.inl h0)
      fun i hi => winM_fr hs (by omega) hi).wd (by decide)
  have hr14 : (wX1.S3.reg .r14 == some (.reg .r14)) = true := List.all_eq_true.mp g12 .r14 (by simp)
  have hp60 : s.pc + 1 < 2 ^ 32 := by
    rw [← hA.w60]
    exact wordN4_lt ((fr_map hs).1.of_kept bd.cf.kept |>.shift (o := 60) (n' := 4) (by decide))
  refine ⟨hpc2, b2, d2, ⟨?_, ?_, ?_, ⟨?_, ?_⟩, hA.ok, ha, hb, hc, hp60⟩, hrax2, hrdx2, ?_, ?_, ?_, ?_, ?_⟩
  · rw [reg, hcs .r14 rfl, reg_of hm1 (beq_iff_eq.mp hr14)]
    exact hA.r14
  · rw [cw 48 (by decide), ← f8_at hs 48, Match.word hm1 hwf (r := 0) (sz := 1752) (by rw [g2]; rfl) rfl (by decide),
      g4]
    exact hA.r11
  · unfold u32
    rw [(both 60 4 (by decide) (.inl (by decide)) (by decide)).wdN (by decide)]
    exact hA.w60
  · exact ((both 424 8 (by decide) (.inr (by decide)) (by decide)).wd (by decide)).trans hA.sv.1
  · exact ((both 504 8 (by decide) (.inr (by decide)) (by decide)).wd (by decide)).trans hA.sv.2
  · rw [reg, hcs .rbx rfl]
    exact (reg_of hm1 g8).trans ((eval_ptr rfl 280).trans (f8_at hs 272))
  · rw [reg, hcs .r12 rfl, reg_of hm1 g10]
    exact hcB
  · rw [reg, hcs .r15 rfl, reg_of hm1 g11]
    show low .W8 (UnOp.apply .trunc .W32 (st.data.regs.get64 .r10)) = _
    rw [low8_trunc32]
    exact hA.r10.trans (by rw [htag])
  · rw [cw 16 (by decide), ← f8_at hs 16, Match.word hm1 hwf (r := 0) (sz := 1752) (by rw [g2]; rfl) rfl (by decide),
      g5]
    exact hcA
  · rw [cw 8 (by decide), ← f8_at hs 8, Match.word hm1 hwf (r := 0) (sz := 1752) (by rw [g2]; rfl) rfl (by decide),
      g6]
    exact hcC

end

end X86.Pilot.ExecScalarsXorStep1
