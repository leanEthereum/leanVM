module

public import X86.Pilot.ExecScalarsXorStep1

/-!
# `cpu::execute::execute_scalars`: the `XOR` arm's `bump_access_counts`

`wX4` from `put`'s return: its fault branch refuted (RAX zero), the three cells stored at frame offset 64, table 0 in
RBX (the tag 0), then `bump_access_counts(&[ca, cb, cc], &mut row[2..5])` by `BumpSpec`, the counts before the bumps
at frame offset 520.
-/

namespace X86.Pilot.ExecScalarsXorStep4

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.ExecPages X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsCuts X86.Pilot.ExecScalarsKeep
open X86.Pilot.ExecScalarsCongr X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsMemSpec
open X86.Pilot.ExecScalarsMemAt X86.Pilot.ExecScalarsXorDefs X86.Pilot.ExecScalarsXor X86.Pilot.ExecScalarsHeadStep
open X86.Pilot.ExecScalarsXorKit X86.Pilot.ExecScalarsXorStep1
open X86.Code.F.Execute_execute_scalars

@[expose] public section

theorem u32s_three (d : DataMem) (F : BitVec 64) (o : Nat) :
    u32s d (at' F o) 3 = [u32 d (at' F o), u32 d (at' F (o + 4)), u32 d (at' F (o + 8))] := by
  unfold u32s
  simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil, List.cons_append,
    at_at, Nat.mul_zero, Nat.add_zero]

variable [AllocModel] [XHost]

theorem x4 {S : Sem} (GR : GRep S) {k : Nat} (hp : Placed code k) (hbump : BumpSpec) {m : MachineData}
    {s : StW S.G} {st : MachineState} {ca cb cc : Nat} {mw : MemW} (hX : XC GR k m s ca cb cc mw st) :
    Eventually stepX (XD GR k m s ca cb cc mw) st := by
  have bd := hX.bd
  have hs := bd.stk
  have kp := hX.kp
  have ha' : ca < 268435456 := kp.a28
  have hb' : cb < 268435456 := kp.b28
  have hc' : cc < 268435456 := kp.c28
  have hrax : st.data.regs.get64 .rax = BitVec.ofNat 64 0 := hX.rax
  have hF8 := f8_map hs bd
  let E := Env.ofMachine st.data [(F8 m, 1752)] (fun _ => 0) (Host.addrOf (k + 864)).toBitVec
  have hwf : E.WF := by env_with [hF8] []
  have hrsp8 : st.data.regs.get64 .rsp = F8 m + BitVec.ofNat 64 8 := bd.rsp.trans (f8_add hs).symm
  have hm : Match E SF st.data := by
    match_with using [SF] [hrsp8] []
  walk_open hp wX4 hwf hX.pc hm [hrax] [] as st1 hm1 hc1 hpc1
  · exfalso
    have h := hc1.1
    have hEr : E.regs .rax = BitVec.ofNat 64 0 := hrax
    simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self, hEr] at h
    first | done | exact absurd h (by decide)
  ok_split wX4_f1 with g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11 g12
  have hf1 := frR hm1 hwf g3 (r := 0) rfl (by decide)
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hscr : SameOutside st.data.dmem st1.data.dmem (Scr m) := hf1.mono fun q hq => scr_of8 hs (by decide) hq
  obtain ⟨bF, dF⟩ := keep_scr (st' := frSt st st1.data) bd hX.dec hscr hk1 hm1.df rfl
  have hrsp1 : rspOf st1.data = F8 m := (reg_of hm1 g1).trans (ptr0 rfl)
  have hMC := memCallAt_of hs bF (d1 := st1.data) rfl rfl hrsp1
  have hF := fr_nw hs
  have hfm1 : Mapped st1.data.dmem (Fr m) 1744 := (fr_map hs).1.of_kept bF.cf.kept
  have hkp : ∀ q ∈ [Reg64.rbp, .r12, .r14, .r15], st1.data.regs.get64 q = st.data.regs.get64 q := fun q hq =>
    reg_of hm1 (beq_iff_eq.mp (List.all_eq_true.mp g12 q hq))
  have hrdi : st1.data.regs.get64 .rdi = at' (Fr m) 272 := (reg_of hm1 g7).trans hX.rbp
  have hrsi : st1.data.regs.get64 .rsi = at' (Fr m) 64 := (reg_of hm1 g8).trans ((eval_ptr rfl 72).trans (f8_at hs 64))
  have hrcx : st1.data.regs.get64 .rcx = at' (Fr m) 520 :=
    (reg_of hm1 g10).trans ((eval_ptr rfl 528).trans (f8_at hs 520))
  have hrdx : (st1.data.regs.get64 .rdx).toNat = 3 := by rw [reg_of hm1 g9]; rfl
  have tr32 : ∀ {x : Nat}, x < 268435456 → (UnOp.apply .trunc .W32 (BitVec.ofNat 64 x)).toNat = x := fun hx => by
    rw [trunc_ofNat (by omega), BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  have hcell : ∀ o (v : Sym), o + 4 ≤ 1744 → loadSym wX4.S1.mem 0 (8 + o) 4 = v →
      u32 st1.data.dmem (at' (Fr m) o) = (v.eval E).toNat := fun o v h0 hv => by
    unfold u32
    rw [← f8_at hs o, match_wordN hm1 hwf (r := 0) (sz := 1752) (by rw [g2]; rfl) rfl (by omega) (by decide), hv]
  have hl24 : E.load 0 24 8 = BitVec.ofNat 64 ca := by
    rw [load_eq (r := 0) rfl hF8.1 (by decide), f8_at hs 16, hX.w16]
  have hl424 : E.load 0 424 8 = BitVec.ofNat 64 cb := by
    rw [load_eq (r := 0) rfl hF8.1 (by decide), f8_at hs 416, hX.w416]
  have h12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 cc := hX.r12
  have c0 : u32 st1.data.dmem (at' (Fr m) 64) = ca := by
    rw [hcell 64 _ (by decide) g4]
    show (UnOp.apply .trunc .W32 (E.load 0 24 8)).toNat = _
    rw [hl24, tr32 ha']
  have c1 : u32 st1.data.dmem (at' (Fr m) 68) = cb := by
    rw [hcell 68 _ (by decide) g5]
    show (UnOp.apply .trunc .W32 (E.load 0 424 8)).toNat = _
    rw [hl424, tr32 hb']
  have c2 : u32 st1.data.dmem (at' (Fr m) 72) = cc := by
    rw [hcell 72 _ (by decide) g6]
    show (UnOp.apply .trunc .W32 (st.data.regs.get64 .r12)).toNat = _
    rw [h12, tr32 hc']
  have hcells : cellsOf st1.data = [ca, cb, cc] := by
    unfold cellsOf
    rw [reg, reg, hrdx, hrsi, u32s_three, c0, c1, c2]
  have hmem : memOf st1.data.dmem (at' (Fr m) 272) = mw := dF.1
  have eF : ∀ o, o + 8 ≤ 1744 → (at' (Fr m) o).toNat = (Fr m).toNat + o := fun o ho =>
    X86.Sym.toNat_add_ofNat _ _ (by omega_only [hF, ho])
  have hPre : BumpPre st1.data := by
    have hreg : ∀ o, o + 12 ≤ 1744 → ∀ q, InRange (at' (Fr m) o) 12 q →
        ¬InMem st1.data.dmem (at' (Fr m) 272) q ∧ ¬WinM m q ∧ ¬InRange base size q := fun o ho q hq => by
      obtain ⟨hk, he⟩ := inRange_eq hq
      rw [← he]
      exact ⟨fr_notInMem hs bF ho hk, winM_fr hs ho hk, win_notBase hs (fr_win hs ho hk)⟩
    refine ⟨by rw [reg, hrdi]; exact hMC, by rw [reg, hrdx]; decide, by rw [reg, hrdx]; decide, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_⟩
    · rw [reg, reg, hrdx, hrsi]; exact hfm1.shift (by decide)
    · rw [reg, reg, hrdx, hrsi]; unfold NoWrap; rw [eF 64 (by decide)]; omega_only [hF]
    · rw [reg, reg, hrdx, hrcx]; exact hfm1.shift (by decide)
    · rw [reg, reg, hrdx, hrcx]; unfold NoWrap; rw [eF 520 (by decide)]; omega_only [hF]
    · rw [reg, reg, reg, hrdx, hrcx, hrdi]; unfold Apart; rw [eF 520 (by decide), eF 272 (by decide)]
      omega_only []
    · rw [reg, reg, reg, hrdx, hrcx, hrdi, win_eq hs hrsp1]
      exact hreg 520 (by decide)
    · rw [reg, reg, reg, hrdx, hrsi, hrdi]; unfold Apart; rw [eF 64 (by decide), eF 272 (by decide)]
      omega_only []
    · rw [reg, reg, reg, hrdx, hrsi, hrdi, win_eq hs hrsp1]
      exact hreg 64 (by decide)
    · rw [reg, reg, reg, hrdx, hrsi, hrcx]; unfold Apart; rw [eF 64 (by decide), eF 520 (by decide)]
      omega_only []
  refine call_leaf hpc1 hbump hPre fun st2 hpc2 hsp2 hq => .done _ ?_
  obtain ⟨he, hu, hcs, hdf2⟩ := hq
  simp only [reg] at he hu
  rw [hrdi, hrcx, hrdx, hcells, hmem, win_eq hs hrsp1] at he
  rw [hrcx, hrdx, hrdi, hcells, hmem] at hu
  have hrsp2 : rspOf st2.data = Fr m := hsp2.trans (by rw [hrsp1]; exact f8_add hs)
  have hX' : ∀ q, (WinM m q ∨ InRange (at' (Fr m) 520) (4 * 3) q) → Scr m q := fun q h => by
    rcases h with h | h
    · exact .inr h
    · obtain ⟨hk, he'⟩ := inRange_eq h
      generalize (q - at' (Fr m) 520).toNat = j at hk he'
      refine .inl ⟨(504, 136), by decide, ?_⟩
      rw [← he']
      unfold at'
      rw [inRange_add_iff (by omega_only [hF]), BitVec.add_assoc, ← BitVec.ofNat_add,
        X86.Sym.toNat_add_ofNat _ _ (by omega_only [hF, hk])]
      omega_only [hk]
  obtain ⟨b2, d2⟩ := ret_body bF dF he hX' hdf2 hrsp2
  have both : ∀ o' n', o' + n' ≤ 1744 → (o' + n' ≤ 272 ∨ 416 ≤ o') → (o' + n' ≤ 520 ∨ 532 ≤ o') →
      offL [(0, 0, 8), (0, 72, 84)] o' n' = true → Agree st.data.dmem st2.data.dmem (at' (Fr m) o') n' :=
    fun o' n' h0 h1 h3 h2 => agree_trans (walk_agree hs hf1 h0 h2) (fr_call bF he h0 h1 fun i hi h => by
      rcases h with h | h
      · exact winM_fr hs h0 hi h
      · exact fr_apart hs h0 (by decide) h3 hi h)
  have h15 : CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (st.data.regs.get64 .r15) (st.data.regs.get64 .r15))
      (BitVec.ofNat 64 0) = true := by
    rw [tst8 _ _ hX.r15]
    rfl
  refine ⟨hpc2, b2, d2, ⟨?_, ?_, ?_, ⟨?_, ?_⟩, kp.ok, kp.a28, kp.b28, kp.c28, kp.pc1⟩, ?_, hu⟩
  · rw [reg, hcs .r14 rfl, hkp .r14 (by simp)]
    exact kp.r14
  · rw [(both 48 8 (by decide) (.inl (by decide)) (.inl (by decide)) (by decide)).wd (by decide)]
    exact kp.w48
  · unfold u32
    rw [(both 60 4 (by decide) (.inl (by decide)) (.inl (by decide)) (by decide)).wdN (by decide)]
    exact kp.w60
  · exact ((both 424 8 (by decide) (.inr (by decide)) (.inl (by decide)) (by decide)).wd (by decide)).trans kp.sv.1
  · exact ((both 504 8 (by decide) (.inr (by decide)) (.inl (by decide)) (by decide)).wd (by decide)).trans kp.sv.2
  · rw [reg, hcs .rbx rfl, reg_of hm1 g11]
    show BinOp.apply .merge .W8 (BitVec.ofNat 64 0) (if !(CmpOp.apply .eq .W8 (BinOp.apply .and .W8
      (st.data.regs.get64 .r15) (st.data.regs.get64 .r15)) (BitVec.ofNat 64 0)) then BitVec.ofNat 64 1
      else BitVec.ofNat 64 0) = 0
    rw [h15]
    rfl

end

end X86.Pilot.ExecScalarsXorStep4
