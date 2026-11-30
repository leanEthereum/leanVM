module

public import X86.Pilot.ExecScalarsKKit
public import X86.Pilot.ExecScalarsXorStep1
public import X86.Pilot.ExecScalarsFetchMatch
public meta import X86.Code.F.Execute_execute_scalars
public meta import X86.Sym

/-!
# `cpu::execute::execute_scalars`: the `KECCAK` arm to the first read's return

`wK b` (`OutCells`' byte `b`) from the arm: the record's fields spilled, the cells' addresses (each bound check's
`OutOfMemory` refuted by the model's success), `Mem::read` of cell 0 by `ReadSpec`, to `KR 0` (`post_wK`). `k0`: the
three walks.
-/

namespace X86.Pilot.ExecScalarsK

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.ExecPages X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsCuts X86.Pilot.ExecScalarsKeep
open X86.Pilot.ExecScalarsCongr X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsMemSpec
open X86.Pilot.ExecScalarsMemAt X86.Pilot.ExecScalarsXorDefs X86.Pilot.ExecScalarsHeadStep
open X86.Pilot.ExecScalarsXorKit X86.Pilot.ExecScalarsRead X86.Pilot.ExecScalarsKW
open X86.Code.F.Execute_execute_scalars

@[expose] public section

theorem take1 (k : KOp) (fp : Nat) : (k.cells fp).take 1 = [k.cell fp 0] := by
  have h := (written_ge k).1
  unfold KOp.cells
  rw [show k.written = (k.written - 1) + 1 by omega, List.range_succ_eq_map]
  simp

/-- A byte's zero extension, from its low byte. -/
theorem zext_low {x y : BitVec 64} (h : low .W8 x = low .W8 y) (hy : y.toNat < 256) :
    UnOp.apply (.zext .W8) .W32 x = y := by
  apply BitVec.eq_of_toNat_eq
  have := congrArg BitVec.toNat h
  simp only [UnOp.apply, ext, low, BitVec.toNat_setWidth, Width.bits] at this ⊢
  omega

theorem byte_lt {d : DataMem} {a : BitVec 64} (hm : Mapped d a 1) : (wordN d a 1).toNat < 256 := by
  obtain ⟨y, -, hy⟩ := ExecScalarsFetch.wordN1_eq hm
  rw [hy, BitVec.toNat_ofNat]
  have := y.toNat_lt
  omega

theorem ofNat_tn (x : BitVec 64) : BitVec.ofNat 64 x.toNat = x := BitVec.eq_of_toNat_eq (by simp)

variable [AllocModel] [XHost] {S : Sem}

/-- The arm's environment: the frame, `OutCells::cells`, `KECCAK_CELLS`. -/
abbrev EK (st : MachineState) (m : MachineData) (kk : Nat) : Env :=
  Env.ofMachine st.data [(F8 m, 1752), (swT, 3), (kcT, 416)] (fun _ => 0) (Host.addrOf (kk + 583)).toBitVec

theorem post_wK (GR : GRep S) {kk : Nat} (hrd : ReadSpec) {m : MachineData} {s : StW S.G} {st : MachineState}
    {k : KOp} {b : Nat} (hA : ArmAt GR kk m s st) (hop : (ctx m).op s.pc = .keccak k)
    (hk : k = kopOf m.dmem (opA m s.pc)) (hb : k.oc = b) (hbs : k.inOdd < 2 ∧ k.outOdd < 2 ∧ k.oc < 3)
    (hall : ∀ c < k.written, k.cellOk s.fp c) (hrok : readsOk ((k.cells s.fp).take 13) s.mem = true)
    {S' : SState} {st1 : MachineState} (hwf : (EK st m kk).WF) (hm1 : Match (EK st m kk) S' st1.data)
    (hl : kLeaf b S' = true) (hpc1 : Stop.Ok (EK st m kk) kk st1 (.call readL 583)) :
    Eventually stepX (KR GR kk m s k 0) st1 := by
  have bd := hA.bd
  have hs := bd.stk
  have hW : k.written = 13 + nOf b := by unfold KOp.written KOp.outN nOf; rw [hb]
  have hN : k.outN = nOf b := by unfold KOp.outN nOf; rw [hb]
  have hW26 := (written_ge k).2
  unfold kLeaf at hl
  ok_split hl with g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11 g12 g13
  rw [← hW] at g5 g7
  have hf1 := frR hm1 hwf g3 (r := 0) rfl (by decide)
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hscr : SameOutside st.data.dmem st1.data.dmem (Scr m) := hf1.mono fun q hq => scr_of8 hs (by decide) hq
  obtain ⟨bF, dF⟩ := keep_scr (st' := frSt st st1.data) bd hA.dec hscr hk1 hm1.df rfl
  have hrsp1 : rspOf st1.data = F8 m := (reg_of hm1 g1).trans (ptr0 rfl)
  have hMC := memCallAt_of hs bF (d1 := st1.data) rfl rfl hrsp1
  have hoff := offs hA hk (rs := [(F8 m, 1752), (swT, 3), (kcT, 416)]) (v := fun _ => 0)
    (ret := (Host.addrOf (kk + 583)).toBitVec)
  have hrbp : (Sym.reg .rbp).eval (EK st m kk) = BitVec.ofNat 64 s.fp := hA.rbp
  have hcell : ∀ c < k.written, (cellSym c).eval (EK st m kk) = BitVec.ofNat 64 (k.cell s.fp c) := fun c hc =>
    cell_eval hoff hrbp (hall c hc)
  have hmc : maxCells = 268435456 := rfl
  have hc28 : ∀ c < k.written, k.cell s.fp c < 268435456 := fun c hc => (hall c hc).2
  have hrdi : st1.data.regs.get64 .rdi = at' (Fr m) 272 :=
    (reg_of hm1 g9).trans ((eval_ptr rfl 280).trans (f8_at hs 272))
  have hrsi : st1.data.regs.get64 .rsi = BitVec.ofNat 64 (k.cell s.fp 0) := (reg_of hm1 g8).trans (hcell 0 (by omega))
  have hsi : (st1.data.regs.get64 .rsi).toNat = k.cell s.fp 0 := by
    rw [hrsi, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (show k.cell s.fp 0 < 2 ^ 64 by have := hc28 0 (by omega); omega)
  have hmem : memOf st1.data.dmem (at' (Fr m) 272) = s.mem := dF.1
  have hu0 := reads_pre hrok (i := 0) (by rw [List.length_take, cells_length]; omega)
  simp only [List.take_zero, readsW] at hu0
  have hPre : ReadPre st1.data := by
    refine ⟨by rw [reg, hrdi]; exact hMC, by rw [reg, hsi]; have := hc28 0 (by omega); omega, ?_⟩
    rw [reg, hrdi]
    exact ufit_of hmem hu0
  refine call_leaf hpc1 hrd hPre fun st2 hpc2 hsp2 hq => .done _ ?_
  obtain ⟨hrax2, hrdx2, he, hcs, hdf2⟩ := hq
  simp only [reg] at hrax2 hrdx2 he
  rw [hrdi, hsi, hmem] at hrax2 hrdx2 he
  rw [win_eq hs hrsp1] at he
  have hrsp2 : rspOf st2.data = Fr m := hsp2.trans (by rw [hrsp1]; exact f8_add hs)
  obtain ⟨b2, d2⟩ := ret_body bF dF he (fun _ h => .inr h) hdf2 hrsp2
  have both : ∀ o' n', o' + n' ≤ 1744 → (o' + n' ≤ 272 ∨ 416 ≤ o') →
      offL [(0, 0, 8), (0, 16, 32), (0, 56, 64), (0, 460, 495), (0, 968, 1072)] o' n' = true →
      Agree st.data.dmem st2.data.dmem (at' (Fr m) o') n' := fun o' n' h0 h1 h2 =>
    agree_trans (walk_agree hs hf1 h0 h2) (fr_call bF he h0 h1 fun i hi => winM_fr hs h0 hi)
  have cw : ∀ o' n', o' + n' ≤ 1744 → (o' + n' ≤ 272 ∨ 416 ≤ o') →
      Agree st1.data.dmem st2.data.dmem (at' (Fr m) o') n' := fun o' n' h0 h1 =>
    fr_call bF he h0 h1 fun i hi => winM_fr hs h0 hi
  have wd1 : ∀ o', o' + 8 ≤ 1744 → (o' + 8 ≤ 272 ∨ 416 ≤ o') →
      word st2.data.dmem (at' (Fr m) o') = (loadSym S'.mem 0 (8 + o') 8).eval (EK st m kk) := fun o' h0 h1 => by
    rw [(cw o' 8 h0 h1).wd (Nat.le_refl 8), ← f8_at hs o',
      Match.word hm1 hwf (r := 0) (sz := 1752) (by rw [g2]; rfl) rfl (by omega)]
  have hkp : ∀ q ∈ [Reg64.r14, .r15], st1.data.regs.get64 q = st.data.regs.get64 q := fun q hq =>
    reg_of hm1 (beq_iff_eq.mp (List.all_eq_true.mp g13 q hq))
  have hp60 : s.pc + 1 < 2 ^ 32 := by
    rw [← hA.w60]
    exact wordN4_lt ((fr_map hs).1.of_kept bd.cf.kept |>.shift (o := 60) (n' := 4) (by decide))
  have hrec := (bd.prog.recs s.pc hA.lt).1
  refine ⟨hpc2, b2, ⟨hop, ?_, ?_, ?_, ⟨?_, ?_⟩, hA.ok, hp60, ?_, ?_, fun c hc => ?_, fun i hi hw => ?_, hall, hbs,
    hrok, hA.jt⟩, by decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  · rw [reg, hcs .r14 rfl, hkp .r14 (by simp)]
    exact hA.r14
  · rw [wd1 48 (by decide) (.inl (by decide)), g6]
    exact hA.r11
  · exact (congrArg BitVec.toNat ((both 60 4 (by decide) (.inl (by decide)) (by decide)).wdN (by decide))).trans
      hA.w60
  · exact ((both 424 8 (by decide) (.inr (by decide)) (by decide)).wd (by decide)).trans hA.sv.1
  · exact ((both 504 8 (by decide) (.inr (by decide)) (by decide)).wd (by decide)).trans hA.sv.2
  · rw [wd1 8 (by decide) (.inl (by decide)), g4]
    show UnOp.apply (.zext .W8) .W32 (st.data.regs.get64 .rdx) = _
    rw [zext_low hA.dl (byte_lt (rec_map hrec (o := 3) (by decide) |>.mono (by decide))), hk]
    exact (ofNat_tn _).symm
  · rw [wd1 16 (by decide) (.inl (by decide)), g5]
    rfl
  · have hz := beq_iff_eq.mp (List.all_eq_true.mp g7 c (List.mem_range.mpr hc))
    rw [agree_u32 (cw 960 104 (by decide) (.inr (by decide))) (by omega)]
    unfold u32
    rw [← f8_at hs (960 + 4 * c), show 8 + (960 + 4 * c) = 968 + 4 * c by omega,
      match_wordN hm1 hwf (r := 0) (sz := 1752) (by rw [g2]; rfl) rfl (by omega) (by decide), hz, hcell c hc,
      BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (show k.cell s.fp c < 2 ^ 64 by have := hc28 c hc; omega)
  · rw [agree_u32 (both 520 104 (by decide) (.inr (by decide)) (by decide)) (by omega)]
    have := hA.z (i + 2) (by omega)
    rwa [show 512 + 4 * (i + 2) = 520 + 4 * i by omega] at this
  · rw [take1, readsW]
    exact d2
  · rw [take1]
    exact hrax2
  · rw [take1]
    exact hrdx2
  · rw [reg, hcs .rbp rfl, reg_of hm1 g10]
    rfl
  · rw [reg, hcs .r12 rfl]
    exact (reg_of hm1 g11).trans ((eval_ptr rfl 280).trans (f8_at hs 272))
  · rw [reg, hcs .rbx rfl, reg_of hm1 g12, hN]
    rfl
  · rw [reg, hcs .r15 rfl, hkp .r15 (by simp)]
    refine hA.r15.trans ?_
    rw [hk]
    exact congrArg (low .W8) (ofNat_tn _).symm

end

end X86.Pilot.ExecScalarsK
