module

public import X86.Pilot.ExecScalarsJumpStep5

/-!
# `cpu::execute::execute_scalars`: the `JUMP` arm's second `log_below` and the row

`wJ6` from the first `log_below`'s return: `NotAGPower` (1033) refuted by its success, the destination at frame word
60, then `GPow::log_below(&mut g, f, MAX_CELLS)` by `LogSpec`. `wJ7` from its return: 1038 refuted likewise, the next
`fp` in EBP, to the row (869).
-/

namespace X86.Pilot.ExecScalarsJumpStep6

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.ExecPages X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsCuts X86.Pilot.ExecScalarsKeep
open X86.Pilot.ExecScalarsCongr X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsMemSpec
open X86.Pilot.ExecScalarsMemAt X86.Pilot.ExecScalarsXorDefs X86.Pilot.ExecScalarsXor X86.Pilot.ExecScalarsHeadStep
open X86.Pilot.ExecScalarsXorKit X86.Pilot.ExecScalarsXorStep1 X86.Pilot.ExecScalarsXorStep4
open X86.Pilot.ExecScalarsJumpDefs X86.Pilot.ExecScalarsJumpCuts X86.Pilot.ExecScalarsFetch
open X86.Pilot.ExecScalarsGSpec X86.Pilot.ExecScalarsGKeep X86.Pilot.ExecScalarsJumpStep5
open X86.Code.F.Execute_execute_scalars

@[expose] public section

variable [AllocModel] [XHost]

theorem j6 {S : Sem} (GR : GRep S) {k : Nat} (hp : Placed code k) (hlog : LogSpec GR) (hlaw : LogLaw S)
    {m : MachineData} {s : StW S.G} {st : MachineState} {ca cb cc : Nat} {mw : MemW} {vf : W2} {npc nfp : Nat}
    {g1 g2 : S.G} (hX : JE GR k m s ca cb cc mw vf npc g1 st) (hl2 : S.logBelow g1 vf.1 maxCells = (some nfp, g2)) :
    Eventually stepX (JF GR k m s ca cb cc mw npc nfp g2) st := by
  have bd := hX.bd
  have hs := bd.stk
  have kp := hX.kp
  have hF8 := f8_map hs bd
  let E := Env.ofMachine st.data [(F8 m, 1752)] (fun _ => 0) (Host.addrOf (k + 718)).toBitVec
  have hwf : E.WF := by env_with [hF8] []
  have hrsp8 : st.data.regs.get64 .rsp = F8 m + BitVec.ofNat 64 8 := bd.rsp.trans (f8_add hs).symm
  have hm : Match E ExecScalarsXor.SF st.data := by
    match_with using [ExecScalarsXor.SF] [hrsp8] []
  have hrax : st.data.regs.get64 .rax = 1 := hX.rax
  walk_open hp wJ6 hwf hX.pc hm [hrax] [] as st1 hm1 hc1 hpc1
  · exfalso
    have h := hc1.1
    have hEr : E.regs .rax = 1 := hrax
    simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, hEr] at h
    first | done | exact absurd h (by decide)
  ok_split wJ6_f1 with f1 f2 f3 f4 f5 f6 f7 f8
  have hf1 := frR hm1 hwf f3 (r := 0) rfl (by decide)
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hscr : SameOutside st.data.dmem st1.data.dmem (Scr m) := hf1.mono fun q hq => scr_of8 hs (by decide) hq
  obtain ⟨bF, dF⟩ := keep_scr (st' := frSt st st1.data) bd hX.dec hscr hk1 hm1.df rfl
  have hrsp1 : rspOf st1.data = F8 m := (reg_of hm1 f1).trans (ptr0 rfl)
  have hGC := gCallAt_of bF (d1 := st1.data) rfl rfl hrsp1
  have hrdi : st1.data.regs.get64 .rdi = at' (Fr m) 640 := (reg_of hm1 f5).trans hX.r12
  have hrsi : st1.data.regs.get64 .rsi = vf.1 := by
    rw [reg_of hm1 f6]
    show E.load 0 24 8 = _
    rw [load_eq (r := 0) rfl hF8.1 (by decide), f8_at hs 16]
    exact hX.w16
  have hrdx : (st1.data.regs.get64 .rdx).toNat = maxCells := by rw [reg_of hm1 f7]; rfl
  have hPre : LogPre GR st1.data := by
    show GCallAt GR st1.data (reg st1.data .rdi)
    rw [reg, hrdi]
    exact hGC
  have h60 : u32 st1.data.dmem (at' (Fr m) 60) = npc := by
    unfold u32
    rw [← f8_at hs 60, match_wordN hm1 hwf (r := 0) (sz := 1752) (by rw [f2]; rfl) rfl (by decide) (by decide), f4]
    show (UnOp.apply .trunc .W32 (st.data.regs.get64 .rdx)).toNat = _
    have hd : st.data.regs.get64 .rdx = BitVec.ofNat 64 npc := hX.rdx
    rw [hd, trunc_ofNat hX.npc32, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (Nat.lt_trans hX.npc32 (by decide))
  refine call_leaf hpc1 hlog hPre fun st2 hpc2 hsp2 hq => .done _ ?_
  obtain ⟨hrax2, hrdx2, he, hcs, hdf2⟩ := hq
  simp only [reg] at hrax2 hrdx2 he
  have eg : GR.dec st1.data.dmem (at' (Fr m) 640) = g1 := dF.2.1
  simp only [hrdi, hrsi, hrdx, eg, hl2] at hrax2 hrdx2 he
  rw [win_eq hs hrsp1] at he
  have hrsp2 : rspOf st2.data = Fr m := hsp2.trans (by rw [hrsp1]; exact f8_add hs)
  obtain ⟨b2, d2⟩ := keep_g bF (gEff_mono he fun _ h => .inr h) dF hdf2 (hrsp2.trans bd.rsp.symm)
  have both : ∀ o n, o + n ≤ 1744 → (o + n ≤ 640 ∨ 736 ≤ o) → offL [(0, 0, 8), (0, 68, 72)] o n = true →
      Agree st.data.dmem st2.data.dmem (at' (Fr m) o) n := fun o n h0 h1 h2 =>
    agree_trans (walk_agree hs hf1 h0 h2) (fr_callG bF he h0 h1)
  have hkp : ∀ q ∈ [Reg64.rbx, .r14], st1.data.regs.get64 q = st.data.regs.get64 q :=
    fun q hq => reg_of hm1 (beq_iff_eq.mp (List.all_eq_true.mp f8 q hq))
  refine ⟨hpc2, b2, d2, ?_, ?_, ?_, ⟨?_, ?_⟩, kp.ok, hrax2, hrdx2 nfp rfl, ?_, ?_, hX.npc32,
    hlaw _ _ _ _ _ hl2⟩
  · rw [reg, hcs .r14 rfl, hkp .r14 (by simp)]
    exact kp.r14
  · rw [(both 48 8 (by decide) (.inl (by decide)) (by decide)).wd (by decide)]
    exact kp.w48
  · unfold u32
    rw [((fr_callG bF he (o := 60) (n := 4) (by decide) (.inl (by decide)))).wdN (by decide)]
    exact h60
  · exact ((both 424 8 (by decide) (.inl (by decide)) (by decide)).wd (by decide)).trans kp.sv.1
  · exact ((both 504 8 (by decide) (.inl (by decide)) (by decide)).wd (by decide)).trans kp.sv.2
  · rw [reg, hcs .rbx rfl, hkp .rbx (by simp)]
    exact hX.rbx
  · exact (u32s3_of (both 520 4 (by decide) (.inl (by decide)) (by decide))
      (both 524 4 (by decide) (.inl (by decide)) (by decide))
      (both 528 4 (by decide) (.inl (by decide)) (by decide))).trans hX.row

theorem j7 {S : Sem} (GR : GRep S) {k : Nat} (hp : Placed code k) {m : MachineData} {s : StW S.G}
    {st : MachineState} {ca cb cc : Nat} {mw : MemW} {npc nfp : Nat} {g2 : S.G}
    (hX : JF GR k m s ca cb cc mw npc nfp g2 st) :
    Eventually stepX (RowAt GR k m s (4, (MemW.bump [ca, cb, cc] mw).1, (MemW.bump [ca, cb, cc] mw).2, g2, npc,
      nfp)) st := by
  have bd := hX.bd
  have hs := bd.stk
  have hF8 := f8_map hs bd
  let E := Env.ofMachine st.data [(F8 m, 1752)] (fun _ => 0) 0
  have hwf : E.WF := by env_with [hF8] []
  have hrsp8 : st.data.regs.get64 .rsp = F8 m + BitVec.ofNat 64 8 := bd.rsp.trans (f8_add hs).symm
  have hm : Match E ExecScalarsXor.SF st.data := by
    match_with using [ExecScalarsXor.SF] [hrsp8] []
  have hrax : st.data.regs.get64 .rax = 1 := hX.rax
  walk_open hp wJ7 hwf hX.pc hm [hrax] [] as st1 hm1 hc1 hpc1
  · exfalso
    have h := hc1.1
    have hEr : E.regs .rax = 1 := hrax
    simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, hEr] at h
    first | done | exact absurd h (by decide)
  ok_split wJ7_f1 with f1 f2 f3 f4 f5 f6 f7
  have hf1 := frR hm1 hwf f3 (r := 0) rfl (by decide)
  have hall : ∀ q, st1.data.dmem.get? q = st.data.dmem.get? q := fun q => hf1 q fun ⟨_, hp', _⟩ => by simp at hp'
  have hrsp1 : rspOf st1.data = rspOf st.data :=
    ((reg_of hm1 f1).trans ((eval_ptr rfl 8).trans (f8_add hs))).trans bd.rsp.symm
  obtain ⟨b1, d1⟩ := keep_scr bd hX.dec (fun q _ => hall q) (hm1.kept hwf) hm1.df hrsp1
  have hag : ∀ a n, Agree st.data.dmem st1.data.dmem a n := fun _ _ _ _ => hall _
  have hlen : (MemW.bump [ca, cb, cc] mw).1.length = 3 := rfl
  have hkp : ∀ q ∈ [Reg64.rbx, .r14], st1.data.regs.get64 q = st.data.regs.get64 q := fun q hq =>
    reg_of hm1 (beq_iff_eq.mp (List.all_eq_true.mp f7 q hq))
  have hn32 : nfp < 2 ^ 32 := Nat.lt_trans hX.nfp28 (by decide)
  have hr := hX.row
  rw [u32s_three] at hr
  refine .done _ ⟨hpc1, b1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_⟩, d1, hX.ok, ⟨hX.npc32, hn32⟩, hX.nfp28,
    show 4 < 6 by decide, by rw [hlen]; rfl⟩
  · rw [reg, hkp .rbx (by simp)]
    exact hX.rbx
  · rw [hlen]
    exact (reg_of hm1 f4).trans ((eval_ptr rfl 532).trans (f8_at hs 524))
  · rw [hlen]
    exact (reg_of hm1 f6).trans ((eval_ptr rfl 544).trans (f8_at hs 536))
  · refine (reg_of hm1 f5).trans ?_
    show UnOp.apply .trunc .W32 (st.data.regs.get64 .rdx) = _
    have hd : st.data.regs.get64 .rdx = BitVec.ofNat 64 nfp := hX.rdx
    rw [hd, trunc_ofNat hn32]
  · rw [reg, hkp .r14 (by simp)]
    exact hX.r14
  · unfold u32
    rw [(hag _ 4).wdN (Nat.le_refl 4)]
    exact hX.w60
  · rw [(hag _ 8).wd (Nat.le_refl 8)]
    exact hX.w48
  · intro i hi
    rw [hlen] at hi
    rw [← hr]
    unfold u32
    rw [(hag _ 4).wdN (Nat.le_refl 4)]
    match i, hi with
    | 0, _ => rfl
    | 1, _ => rfl
    | 2, _ => rfl
  · exact ((hag _ 8).wd (Nat.le_refl 8)).trans hX.sv.1
  · exact ((hag _ 8).wd (Nat.le_refl 8)).trans hX.sv.2

end

end X86.Pilot.ExecScalarsJumpStep6
