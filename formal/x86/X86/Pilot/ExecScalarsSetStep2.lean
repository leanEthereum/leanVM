module

public import X86.Pilot.ExecScalarsSetDefs
public import X86.Pilot.ExecScalarsSetWalks
public import X86.Pilot.ExecScalarsHead
public meta import X86.Code.F.Execute_execute_scalars
public meta import X86.Sym

/-!
# `cpu::execute::execute_scalars`: the `SET` arm from `put` to `bump_access_counts`' return

`wS2` from `put`'s return: its fault branch refuted (RAX zero), the cell stored at frame offset 64, then
`bump_access_counts(&[cell], &mut row[2..3])` by `BumpSpec`, the count before the bump at frame offset 520.
-/

namespace X86.Pilot.ExecScalarsSetStep2

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.ExecPages X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsCuts X86.Pilot.ExecScalarsKeep
open X86.Pilot.ExecScalarsCongr X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsMemSpec
open X86.Pilot.ExecScalarsMemAt X86.Pilot.ExecScalarsSetDefs X86.Pilot.ExecScalarsSet X86.Pilot.ExecScalarsHeadStep
open X86.Code.F.Execute_execute_scalars

@[expose] public section

variable [AllocModel] [XHost]

omit [AllocModel] [XHost] in
theorem u32s_one (d : DataMem) (p : BitVec 64) : u32s d p 1 = [u32 d p] := by
  show [u32 d (at' p (4 * 0))] = _
  rw [Nat.mul_zero, at0]

theorem set2 {S : Sem} (GR : GRep S) {k : Nat} (hp : Placed code k) (hbump : BumpSpec) {m : MachineData}
    {s : StW S.G} {st : MachineState} {c : Nat} {mw : MemW} (hP : SetP GR k m s c mw st) :
    Eventually stepX (SetQ GR k m s c mw) st := by
  have bd := hP.bd
  have hs := bd.stk
  have hc28 := hP.c28
  have hc' : c < 268435456 := hc28
  have hrax : st.data.regs.get64 .rax = BitVec.ofNat 64 0 := hP.rax
  have hF8 := f8_map hs bd
  let E := Env.ofMachine st.data [(F8 m, 1752)] (fun _ => 0) (Host.addrOf (k + 536)).toBitVec
  have hwf : E.WF := by env_with [hF8] []
  have hrsp8 : st.data.regs.get64 .rsp = F8 m + BitVec.ofNat 64 8 := bd.rsp.trans (f8_add hs).symm
  have hm : Match E SF st.data := by
    match_with using [SF] [hrsp8] []
  walk_open hp wS2 hwf hP.pc hm [hrax] [] as st1 hm1 hc1 hpc1
  · exfalso
    have h := hc1.1
    have hEr : E.regs .rax = BitVec.ofNat 64 0 := hrax
    simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self, hEr] at h
    first | done | exact absurd h (by decide)
  ok_split wS2_f1 with g1 g2 g3 g4 g5 g6 g7 g8 g9
  have hf1 := frR hm1 hwf g3 (r := 0) rfl (by decide)
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hscr : SameOutside st.data.dmem st1.data.dmem (Scr m) := hf1.mono fun q hq => scr_of8 hs (by decide) hq
  obtain ⟨bF, dF⟩ := keep_scr (st' := frSt st st1.data) bd hP.dec hscr hk1 hm1.df rfl
  have hrsp1 : rspOf st1.data = F8 m := (reg_of hm1 g1).trans (ptr0 rfl)
  have hMC := memCallAt_of hs bF (d1 := st1.data) rfl rfl hrsp1
  have hF := fr_nw hs
  have hfm1 : Mapped st1.data.dmem (Fr m) 1744 := (fr_map hs).1.of_kept bF.cf.kept
  have hrdi : st1.data.regs.get64 .rdi = at' (Fr m) 272 := (reg_of hm1 g5).trans hP.rbx
  have hrsi : st1.data.regs.get64 .rsi = at' (Fr m) 64 := (reg_of hm1 g6).trans ((eval_ptr rfl 72).trans (f8_at hs 64))
  have hrcx : st1.data.regs.get64 .rcx = at' (Fr m) 520 :=
    (reg_of hm1 g8).trans ((eval_ptr rfl 528).trans (f8_at hs 520))
  have hrdx : (st1.data.regs.get64 .rdx).toNat = 1 := by rw [reg_of hm1 g7]; rfl
  have hcell : u32 st1.data.dmem (at' (Fr m) 64) = c := by
    unfold u32
    rw [← f8_at hs 64, match_wordN hm1 hwf (r := 0) (sz := 1752) (by rw [g2]; rfl) rfl (by decide) (by decide), g4]
    show (UnOp.apply .trunc .W32 (st.data.regs.get64 .rbp)).toNat = c
    have hbp : st.data.regs.get64 .rbp = BitVec.ofNat 64 c := hP.rbp
    rw [hbp, trunc_ofNat (by omega_only [hc']), BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (show c < 2 ^ 64 by omega_only [hc'])
  have hcells : cellsOf st1.data = [c] := by
    unfold cellsOf
    rw [reg, reg, hrdx, hrsi, u32s_one, hcell]
  have hmem : memOf st1.data.dmem (at' (Fr m) 272) = mw := dF.1
  have eF : ∀ o, o + 8 ≤ 1744 → (at' (Fr m) o).toNat = (Fr m).toNat + o := fun o ho =>
    X86.Sym.toNat_add_ofNat _ _ (by omega_only [hF, ho])
  have hPre : BumpPre st1.data := by
    have hreg : ∀ o, o + 4 ≤ 1744 → ∀ q, InRange (at' (Fr m) o) 4 q →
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
  rw [hrcx, hrdx, hrdi, hcells, hmem, u32s_one] at hu
  have hrsp2 : rspOf st2.data = Fr m := hsp2.trans (by rw [hrsp1]; exact f8_add hs)
  have hX : ∀ q, (WinM m q ∨ InRange (at' (Fr m) 520) (4 * 1) q) → Scr m q := fun q h => by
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
  obtain ⟨b2, d2⟩ := ret_body bF dF he hX hdf2 hrsp2
  have both : ∀ o' n', o' + n' ≤ 1744 → (o' + n' ≤ 272 ∨ 416 ≤ o') → (o' + n' ≤ 520 ∨ 524 ≤ o') →
      offL [(0, 0, 8), (0, 72, 76)] o' n' = true → Agree st.data.dmem st2.data.dmem (at' (Fr m) o') n' :=
    fun o' n' h0 h1 h3 h2 => agree_trans (walk_agree hs hf1 h0 h2) (fr_call bF he h0 h1 fun i hi h => by
      rcases h with h | h
      · exact winM_fr hs h0 hi h
      · exact fr_apart hs h0 (by decide) h3 hi h)
  have hr14 : (wS2.S1.reg .r14 == some (.reg .r14)) = true := List.all_eq_true.mp g9 .r14 (by simp)
  refine ⟨hpc2, b2, d2, ?_, ?_, ?_, ?_, ⟨?_, ?_⟩, hP.ok, hP.pc1⟩
  · rw [reg, hcs .r14 rfl, reg_of hm1 (beq_iff_eq.mp hr14)]
    exact hP.r14
  · unfold u32
    rw [(both 48 4 (by decide) (.inl (by decide)) (.inl (by decide)) (by decide)).wdN (by decide)]
    exact hP.w48
  · unfold u32
    rw [(both 60 4 (by decide) (.inl (by decide)) (.inl (by decide)) (by decide)).wdN (by decide)]
    exact hP.w60
  · exact (List.head_eq_of_cons_eq hu).trans rfl
  · exact ((both 424 8 (by decide) (.inr (by decide)) (.inl (by decide)) (by decide)).wd (by decide)).trans hP.sv.1
  · exact ((both 504 8 (by decide) (.inr (by decide)) (.inl (by decide)) (by decide)).wd (by decide)).trans hP.sv.2

end

end X86.Pilot.ExecScalarsSetStep2
