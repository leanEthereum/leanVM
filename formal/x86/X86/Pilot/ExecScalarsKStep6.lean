module

public import X86.Pilot.ExecScalarsKStep5
public meta import X86.Code.F.Execute_execute_scalars
public meta import X86.Sym

/-!
# `cpu::execute::execute_scalars`: the `KECCAK` arm's counts and row

`kb_step`: from the `put` loop's head with every output `put`, `wH n` to 724, `wB` calls
`bump_access_counts(&mem, 960, W, 520)` (`BumpSpec`), to `KB`. `ke_step`: `wE` to the row (869): table 5, the `W`
counts and 26 - W zeros.
-/

namespace X86.Pilot.ExecScalarsK

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.ExecPages X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsCuts X86.Pilot.ExecScalarsKeep
open X86.Pilot.ExecScalarsCongr X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsMemSpec
open X86.Pilot.ExecScalarsMemAt X86.Pilot.ExecScalarsHeadStep X86.Pilot.ExecScalarsKW
open X86.Code.F.Execute_execute_scalars

@[expose] public section

theorem bump_length : ∀ (cs : List Nat) (m : MemW), (MemW.bump cs m).1.length = cs.length
  | [], _ => rfl
  | _ :: cs, _ => by simp only [MemW.bump, List.length_cons, bump_length cs]

variable [AllocModel] [XHost] {S : Sem}

/-- **`KK` through the counts' writes**: the ranges but the counts kept, the counts past `W` zero. -/
theorem KK.mvz {m : MachineData} {s : StW S.G} {k : KOp} {st st' : MachineState} (h : KK m s k st)
    (hA : ∀ p ∈ kkR, p.1 ≠ 520 → Agree st.data.dmem st'.data.dmem (at' (Fr m) p.1) p.2)
    (hz : ∀ i < 26, k.written ≤ i → u32 st'.data.dmem (at' (Fr m) (520 + 4 * i)) = 0)
    (h14 : reg st'.data .r14 = reg st.data .r14) : KK m s k st' := by
  have a8 := hA (8, 8) (by simp [kkR]) (by decide)
  have a16 := hA (16, 8) (by simp [kkR]) (by decide)
  have a48 := hA (48, 8) (by simp [kkR]) (by decide)
  have a60 := hA (60, 4) (by simp [kkR]) (by decide)
  have a424 := hA (424, 8) (by simp [kkR]) (by decide)
  have a504 := hA (504, 8) (by simp [kkR]) (by decide)
  have a960 := hA (960, 104) (by simp [kkR]) (by decide)
  have hw := (written_ge k).2
  refine ⟨h.op, h14.trans h.r14, (a48.wd (Nat.le_refl 8)).trans h.w48,
    (congrArg BitVec.toNat (a60.wdN (Nat.le_refl 4))).trans h.w60, ⟨(a424.wd (Nat.le_refl 8)).trans h.sv.1,
    (a504.wd (Nat.le_refl 8)).trans h.sv.2⟩, h.ok, h.pc1, (a8.wd (Nat.le_refl 8)).trans h.w8,
    (a16.wd (Nat.le_refl 8)).trans h.w16, fun c hc => ?_, hz, h.okc, h.bytes, h.rok, h.jt⟩
  rw [agree_u32 a960 (by omega)]
  exact h.cells c hc

theorem kb_step (GR : GRep S) {kk : Nat} (hp : Placed code kk) (hbump : BumpSpec) {m : MachineData}
    {s : StW S.G} {k : KOp} {mj : MemW} {st : MachineState} (hP : KP GR kk m s k k.outN mj st) {S0 S1 : SState}
    (hw : run code jumps [724] 645 (SP k.outN) =
      some [⟨[(hCond k.outN, true)], S0, .at 724⟩, ⟨[(hCond k.outN, false)], S1, .call putL 653⟩])
    (hf : hLeaf k.outN S0 S1 = true) : Eventually stepX (KB GR kk m s k mj) st := by
  have bd := hP.bd
  have hs := bd.stk
  have kp := hP.kp
  have hW := written_ge k
  have hF8 := f8_map hs bd
  let E := Env.ofMachine st.data [(F8 m, 1752)] (fun _ => 0) (Host.addrOf (kk + 653)).toBitVec
  have hwf : E.WF := by env_with [hF8] []
  have hrsp8 : st.data.regs.get64 .rsp = F8 m + BitVec.ofNat 64 8 := bd.rsp.trans (f8_add hs).symm
  have hm : Match E (SP k.outN) st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hrsp8.trans (eval_ptr rfl 8).symm, hP.r15, trivial⟩ trivial trivial trivial
  have hrbx : st.data.regs.get64 .rbx = BitVec.ofNat 64 (4 * k.outN) := hP.rbx
  walk_open hp hw hwf hP.pc hm [] [] as st1 hm1 hc1 hpc1
  rotate_left
  · exfalso
    have h : SBool.eval E (hCond k.outN) = false := hc1.1
    have e : SBool.eval E (hCond k.outN) =
        CmpOp.apply .eq .W64 (BitVec.ofNat 64 (4 * k.outN)) (BitVec.ofNat 64 (4 * k.outN)) :=
      congrArg (fun x => CmpOp.apply .eq .W64 x (BitVec.ofNat 64 (4 * k.outN))) hrbx
    rw [e, cmp_eq] at h
    exact absurd h (by decide)
  unfold hLeaf at hf
  ok_split hf with g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11 g12 g13
  have hf1 := frR hm1 hwf g3 (r := 0) rfl (by decide)
  have hall : ∀ q, st1.data.dmem.get? q = st.data.dmem.get? q := fun q => hf1 q fun ⟨_, hp', _⟩ => by simp at hp'
  have hrsp1 : rspOf st1.data = rspOf st.data :=
    ((reg_of hm1 g1).trans ((eval_ptr rfl 8).trans (f8_add hs))).trans bd.rsp.symm
  obtain ⟨b1, d1⟩ := keep_scr bd hP.dec (fun q _ => hall q) (hm1.kept hwf) hm1.df hrsp1
  have h14 : st1.data.regs.get64 .r14 = st.data.regs.get64 .r14 :=
    reg_of hm1 (beq_iff_eq.mp (List.all_eq_true.mp g4 .r14 (by simp)))
  have hpc1' : st1.pc = Host.addrOf (kk + 724) := hpc1
  -- the counts
  have bs1 := b1.stk
  have hF81 := f8_map hs b1
  let E1 := Env.ofMachine st1.data [(F8 m, 1752)] (fun _ => 0) (Host.addrOf (kk + 730)).toBitVec
  have hwf1 : E1.WF := by env_with [hF81] []
  have hrsp8' : st1.data.regs.get64 .rsp = F8 m + BitVec.ofNat 64 8 := b1.rsp.trans (f8_add hs).symm
  have hm' : Match E1 ExecScalarsXor.SF st1.data := by
    match_with using [ExecScalarsXor.SF] [hrsp8'] []
  walk_open hp wB hwf1 hpc1' hm' [] [] as st2 hm2 hc2 hpc2
  have hb := wB_f
  unfold bLeaf at hb
  ok_split hb with c1 c2 c3 c4 c5 c6 c7 c8
  have hf2 := frR hm2 hwf1 c3 (r := 0) rfl (by decide)
  have hk2 : Kept st1.data.dmem st2.data.dmem := hm2.kept hwf1
  have hscr : SameOutside st1.data.dmem st2.data.dmem (Scr m) := hf2.mono fun q hq => scr_of8 hs (by decide) hq
  obtain ⟨bF, dF⟩ := keep_scr (st' := frSt st1 st2.data) b1 d1 hscr hk2 hm2.df rfl
  have hrsp2 : rspOf st2.data = F8 m := (reg_of hm2 c1).trans (ptr0 rfl)
  have hMC := memCallAt_of hs bF (d1 := st2.data) rfl rfl hrsp2
  have hF := fr_nw hs
  have hfm2 : Mapped st2.data.dmem (Fr m) 1744 := (fr_map hs).1.of_kept bF.cf.kept
  have hrdi : st2.data.regs.get64 .rdi = at' (Fr m) 272 :=
    (reg_of hm2 c5).trans ((eval_ptr rfl 280).trans (f8_at hs 272))
  have hrsi : st2.data.regs.get64 .rsi = at' (Fr m) 960 :=
    (reg_of hm2 c4).trans ((eval_ptr rfl 968).trans (f8_at hs 960))
  have hrcx : st2.data.regs.get64 .rcx = at' (Fr m) 520 :=
    (reg_of hm2 c7).trans ((eval_ptr rfl 528).trans (f8_at hs 520))
  have hrdx : (st2.data.regs.get64 .rdx).toNat = k.written := by
    rw [reg_of hm2 c6]
    show (E1.load 0 24 8).toNat = _
    rw [load_eq (r := 0) rfl hF81.1 (by decide), f8_at hs 16, show word st1.data.dmem (at' (Fr m) 16) =
      word st.data.dmem (at' (Fr m) 16) from word_congr fun i _ => hall _, kp.w16, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (show k.written < 2 ^ 64 by omega)
  have hcells : cellsOf st2.data = k.cells s.fp := by
    unfold cellsOf u32s KOp.cells
    rw [reg, reg, hrdx, hrsi]
    refine List.map_congr_left fun c hc => ?_
    have hc' := List.mem_range.mp hc
    rw [at_at]
    unfold u32
    rw [show wordN st2.data.dmem (at' (Fr m) (960 + 4 * c)) 4 = wordN st.data.dmem (at' (Fr m) (960 + 4 * c)) 4 from
      wordN_congr fun i hi => (walk_agree hs hf2 (o := 960 + 4 * c) (n := 4) (by omega)
        (by simp only [offL, List.all_cons, List.all_nil, Bool.and_true, Bool.or_eq_true, decide_eq_true_eq]
            omega) i hi).trans (hall _)]
    exact kp.cells c hc'
  have hmem : memOf st2.data.dmem (at' (Fr m) 272) = mj := dF.1
  have eF : ∀ o, o + 8 ≤ 1744 → (at' (Fr m) o).toNat = (Fr m).toNat + o := fun o ho =>
    X86.Sym.toNat_add_ofNat _ _ (by omega_only [hF, ho])
  have hPre : BumpPre st2.data := by
    have hreg : ∀ o n, 0 < n → o + n ≤ 1744 → ∀ q, InRange (at' (Fr m) o) n q →
        ¬InMem st2.data.dmem (at' (Fr m) 272) q ∧ ¬WinM m q ∧ ¬InRange base size q := fun o n hn ho q hq => by
      have eo := frN hs (o := o) (by omega)
      have hnw : (at' (Fr m) o).toNat + n ≤ 2 ^ 64 := by rw [eo]; omega
      have hq' := (X86.Sym.inRange_iff hnw).mp hq
      rw [eo] at hq'
      have e : q = at' (Fr m) o + BitVec.ofNat 64 (q.toNat - (Fr m).toNat - o) := by
        apply BitVec.eq_of_toNat_eq
        rw [X86.Sym.toNat_add_ofNat _ _ (by rw [eo]; omega), eo]
        omega
      rw [e]
      exact ⟨fr_notInMem hs bF ho (by omega), winM_fr hs ho (by omega), win_notBase hs (fr_win hs ho (by omega))⟩
    refine ⟨by rw [reg, hrdi]; exact hMC, by rw [reg, hrdx]; omega, by rw [reg, hrdx]; omega, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_⟩
    · rw [reg, reg, hrdx, hrsi]; exact hfm2.shift (by omega)
    · rw [reg, reg, hrdx, hrsi]; unfold NoWrap; rw [eF 960 (by decide)]; omega_only [hF, hW]
    · rw [reg, reg, hrdx, hrcx]; exact hfm2.shift (by omega)
    · rw [reg, reg, hrdx, hrcx]; unfold NoWrap; rw [eF 520 (by decide)]; omega_only [hF, hW]
    · rw [reg, reg, reg, hrdx, hrcx, hrdi]; unfold Apart; rw [eF 520 (by decide), eF 272 (by decide)]
      omega_only []
    · rw [reg, reg, reg, hrdx, hrcx, hrdi, win_eq hs hrsp2]
      exact hreg 520 _ (by omega) (by omega)
    · rw [reg, reg, reg, hrdx, hrsi, hrdi]; unfold Apart; rw [eF 960 (by decide), eF 272 (by decide)]
      omega_only []
    · rw [reg, reg, reg, hrdx, hrsi, hrdi, win_eq hs hrsp2]
      exact hreg 960 _ (by omega) (by omega)
    · rw [reg, reg, reg, hrdx, hrsi, hrcx]; unfold Apart; rw [eF 960 (by decide), eF 520 (by decide)]
      omega_only [hW]
  refine call_leaf hpc2 hbump hPre fun st3 hpc3 hsp3 hq => .done _ ?_
  obtain ⟨he, hu, hcs, hdf3⟩ := hq
  simp only [reg] at he hu
  rw [hrdi, hrcx, hrdx, hcells, hmem, win_eq hs hrsp2] at he
  rw [hrcx, hrdx, hrdi, hcells, hmem] at hu
  have hrsp3 : rspOf st3.data = Fr m := hsp3.trans (by rw [hrsp2]; exact f8_add hs)
  have hX : ∀ q, (WinM m q ∨ InRange (at' (Fr m) 520) (4 * k.written) q) → Scr m q := fun q h => by
    rcases h with h | h
    · exact .inr h
    · exact scr_fr hs (List.any_eq_true.mpr ⟨(504, 136), by simp [scrR], by simp; omega⟩) h
  obtain ⟨b3, d3⟩ := ret_body bF dF he hX hdf3 hrsp3
  have ag : ∀ o n, o + n ≤ 1744 → (o + n ≤ 272 ∨ 416 ≤ o) → (o + n ≤ 520 ∨ 520 + 4 * k.written ≤ o) →
      Agree st.data.dmem st3.data.dmem (at' (Fr m) o) n := fun o n h0 h1 h2 i hi =>
    ((fr_call bF he h0 h1 fun i hi h => h.elim (winM_fr hs h0 hi) (fr_apart hs h0 (by omega) h2 hi)) i hi).trans
      ((walk_agree hs hf2 (lim := [(0, 0, 8)]) h0 (by
        simp only [offL, List.all_cons, List.all_nil, Bool.and_true, Bool.or_eq_true, decide_eq_true_eq]
        omega) i hi).trans (hall _))
  refine ⟨hpc3, b3, kp.mvz (fun p hp h5 => ?_) (fun i hi hwi => ?_) ?_, d3, hu⟩
  · obtain ⟨h0, h1, -, -⟩ := kkR_mem hp
    refine ag p.1 p.2 h0 h1 ?_
    simp only [kkR, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with h | h | h | h | h | h | h | h <;> rw [h] at h5 ⊢ <;>
      first | exact absurd rfl h5 | (dsimp only; omega)
  · exact (congrArg BitVec.toNat ((ag (520 + 4 * i) 4 (by omega) (.inr (by omega)) (.inr (by omega))).wdN
      (Nat.le_refl 4))).trans (kp.z i hi hwi)
  · rw [reg, hcs .r14 rfl, reg_of hm2 (beq_iff_eq.mp (List.all_eq_true.mp c8 .r14 (by simp)))]
    exact h14

end

end X86.Pilot.ExecScalarsK
