module

public import X86.Pilot.ExecScalarsKStep2
public import X86.Pilot.Permute
public import X86.Code.F.Keccak_lanes_of_cells
public import X86.Code.F.Keccak256_keccak_f
public meta import X86.Code.F.Execute_execute_scalars
public meta import X86.Sym

/-!
# `cpu::execute::execute_scalars`: the `KECCAK` arm's lanes and permutation

`kl_step`: from `KM`, `wL` calls `lanes_of_cells(1280, in_odd, 1072)` (`LanesOfCells`' contract), to `KL`.
`kf_step`: from `KL`, `wF` calls `keccak_f(1280)` (`Permute`'s contract), to `KF`.
-/

namespace X86.Pilot.ExecScalarsK

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.ExecPages X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsCuts X86.Pilot.ExecScalarsKeep
open X86.Pilot.ExecScalarsCongr X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsMemSpec
open X86.Pilot.ExecScalarsMemAt X86.Pilot.ExecScalarsHeadStep X86.Pilot.ExecScalarsKW
open X86.Code.F.Execute_execute_scalars

@[expose] public section

/-- `lanes_of_cells`' sources: limbs of the thirteen cells. -/
theorem src8 : ([false, true].all fun b => (List.range 25).all fun l =>
    (LanesOfCells.laneSrc b l).all fun o => o % 8 == 0 && decide (o + 8 ≤ 208)) = true := by
  decide +kernel

theorem src_of {b : Bool} {l o : Nat} (hl : l < 25) (h : LanesOfCells.laneSrc b l = some o) :
    o % 8 = 0 ∧ o + 8 ≤ 208 := by
  have h8 := src8
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h8
  have h' := (by cases b; exact h8.1 l hl; exact h8.2 l hl :
    (LanesOfCells.laneSrc b l).all (fun o => o % 8 == 0 && decide (o + 8 ≤ 208)) = true)
  rw [h] at h'
  simpa using h'

variable [AllocModel] [XHost] {S : Sem}

theorem kl_step (GR : GRep S) {kk : Nat} (hp : Placed code kk)
    (hlc : Spec (Labels.label X86.Code.F.Keccak_lanes_of_cells.sym) LanesOfCells.Pre LanesOfCells.Post)
    {m : MachineData} {s : StW S.G} {k : KOp} {st : MachineState} (hM : KM GR kk m s k st) :
    Eventually stepX (KL GR kk m s k) st := by
  have bd := hM.bd
  have hs := bd.stk
  have kp := hM.kp
  have hj := kp.jt
  have hF8 := f8_map hs bd
  let E := Env.ofMachine st.data [(F8 m, 1752)] (fun _ => 0) (Host.addrOf (kk + 605)).toBitVec
  have hwf : E.WF := by env_with [hF8] []
  have hrsp8 : st.data.regs.get64 .rsp = F8 m + BitVec.ofNat 64 8 := bd.rsp.trans (f8_add hs).symm
  have hm : Match E ExecScalarsXor.SF st.data := by
    match_with using [ExecScalarsXor.SF] [hrsp8] []
  walk_open hp wL hwf hM.pc hm [] [] as st1 hm1 hc1 hpc1
  have hf := wL_f
  unfold lLeaf at hf
  ok_split hf with g1 g2 g3 g4 g5 g6 g7 g8
  have hf1 := frR hm1 hwf g3 (r := 0) rfl (by decide)
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hscr : SameOutside st.data.dmem st1.data.dmem (Scr m) := hf1.mono fun q hq => scr_of8 hs (by decide) hq
  have hrsp1 : rspOf st1.data = F8 m := (reg_of hm1 g1).trans (ptr0 rfl)
  have hkm : Kept m.dmem st1.data.dmem := fun q h => hk1 q (bd.cf.kept q h)
  have hkp : ∀ q ∈ [Reg64.rbx, .r12, .r14, .r15], st1.data.regs.get64 q = st.data.regs.get64 q := fun q hq =>
    reg_of hm1 (beq_iff_eq.mp (List.all_eq_true.mp g8 q hq))
  have e1 := fr_nat hs
  have e2 := wn_nat hs
  have e3 := f8_nat hs
  have hF := fr_nw hs
  have hsp := hs.sp
  have hcs : cStk = 4096 := rfl
  have fO := frN hs (o := 1280) (by decide)
  have fC := frN hs (o := 1072) (by decide)
  have hrdi : st1.data.regs.get64 .rdi = at' (Fr m) 1280 :=
    (reg_of hm1 g5).trans ((eval_ptr rfl 1288).trans (f8_at hs 1280))
  have hrdx : st1.data.regs.get64 .rdx = at' (Fr m) 1072 := (reg_of hm1 g6).trans hM.r12
  have hio := kp.bytes.1
  have hrsi : st1.data.regs.get64 .rsi = BitVec.ofNat 64 k.inOdd := by
    rw [reg_of hm1 g4]
    show UnOp.apply (.zext .W8) .W32 (st.data.regs.get64 .r15) = _
    exact zext_low hM.r15 (by rw [BitVec.toNat_ofNat]; omega)
  have mL : Mapped m.dmem LanesOfCells.lab 832 := LanesOfCells.cellBytes_length ▸ F64Inv.mapped_of_bytes hj.lcAt
  have aT := ExecScalarsBack.agree_tab bd hscr mL hj.lcNw hj.lcW hj.lcG
  have hlW := hj.lcW
  have hlN := hj.lcNw
  unfold Apart nWn at hlW
  unfold NoWrap at hlN
  have hPre : LanesOfCells.Pre st1.data := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ExecScalarsBack.bytesAt_of hj.lcAt (fun i hi => aT i
      (by rw [LanesOfCells.cellBytes_length] at hi; exact hi)), hj.lcNw, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp -failIfUnchanged only [LanesOfCells.outOf, LanesOfCells.cellsOf, hrdi, hrdx, hrsi, hrsp1]
    · rw [BitVec.toNat_ofNat]; exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hio
    · exact (wpart hs hkm (by omega) (by omega)).1
    · exact (wpart hs hkm (by omega) (by omega)).2
    · exact (wpart hs hkm (by omega) (by omega)).1
    · exact (wpart hs hkm (by omega) (by omega)).2
    · exact (wpart hs hkm (by omega) (by omega)).1
    · exact (wpart hs hkm (by omega) (by omega)).2
    · unfold Apart; omega
    · unfold Apart; omega
    · unfold Apart; omega
    · unfold Apart; omega
    · unfold Apart; omega
    · unfold Apart; omega
  refine call_leaf hpc1 hlc hPre fun st2 hpc2 hsp2 hq => .done _ ?_
  obtain ⟨hl, hso, hsv⟩ := hq
  have hodd : LanesOfCells.oddOf st1.data = (k.inOdd == 1) := by
    unfold LanesOfCells.oddOf
    rw [hrsi, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show k.inOdd < 2 ^ 64 by omega)]
  rw [LanesOfCells.outOf, hrdi] at hl hso
  rw [LanesOfCells.cellsOf, hrdx, hodd] at hl
  have hrsp2 : rspOf st2.data = Fr m := hsp2.trans (by rw [hrsp1]; exact f8_add hs)
  obtain ⟨b2, d2, ag⟩ := kret bd hM.dec (by decide) hf1 hk1 hso hsv.2.1 (fun q h => scr_fr hs (by decide) h)
    (hsv.2.2.trans hm1.df) hrsp2
  refine ⟨hpc2, b2, kp.mv (fun p hp => ?_) ?_, d2, ?_, ?_, fun l hl25 => ?_⟩
  · obtain ⟨h0, -, -, h3⟩ := kkR_mem hp
    exact ag p.1 p.2 h0 (by simp [kkR] at hp; rcases hp with h | h | h | h | h | h | h | h <;> rw [h] <;> decide)
      fun i hi => fr_apart hs h0 (by decide) h3 hi
  · rw [reg, hsv.1 .r14 rfl, hkp .r14 (by simp)]
  · rw [reg, hsv.1 .r13 rfl]
    exact (reg_of hm1 g7).trans ((eval_ptr rfl 1288).trans (f8_at hs 1280))
  · rw [reg, hsv.1 .rbx rfl, hkp .rbx (by simp)]
    exact hM.rbx
  · rw [← at_at (Fr m) 1280 (8 * l)]
    refine (hl l hl25).trans ?_
    unfold laneOf
    rcases ho : LanesOfCells.laneSrc (k.inOdd == 1) l with _ | o
    · rfl
    · obtain ⟨o8, o208⟩ := src_of hl25 ho
      dsimp only
      have wk := (walk_agree hs hf1 (o := 1072 + o) (n := 8) (by omega)
        (by simp only [offL, List.all_cons, List.all_nil, Bool.and_true, Bool.or_eq_true, decide_eq_true_eq]; omega))
      rw [show at' (Fr m) 1072 + BitVec.ofNat 64 o = at' (Fr m) (1072 + o) from at_at _ _ _,
        wk.wd (Nat.le_refl 8)]
      obtain ⟨i1, i2⟩ := hM.ins (o / 16) (by omega)
      split
      · rw [show 1072 + o = 1072 + 16 * (o / 16) by omega]
        exact i1
      · rw [show 1072 + o = 1080 + 16 * (o / 16) by omega]
        exact i2

theorem kf_step (GR : GRep S) {kk : Nat} (hp : Placed code kk)
    (hkf : Spec (Labels.label X86.Code.F.Keccak256_keccak_f.sym) Permute.Pre Permute.Post)
    {m : MachineData} {s : StW S.G} {k : KOp} {st : MachineState} (hL : KL GR kk m s k st) :
    Eventually stepX (KF GR kk m s k) st := by
  have bd := hL.bd
  have hs := bd.stk
  have kp := hL.kp
  have hj := kp.jt
  have hF8 := f8_map hs bd
  let E := Env.ofMachine st.data [(F8 m, 1752)] (fun _ => 0) (Host.addrOf (kk + 607)).toBitVec
  have hwf : E.WF := by env_with [hF8] []
  have hrsp8 : st.data.regs.get64 .rsp = F8 m + BitVec.ofNat 64 8 := bd.rsp.trans (f8_add hs).symm
  have hm : Match E ExecScalarsXor.SF st.data := by
    match_with using [ExecScalarsXor.SF] [hrsp8] []
  walk_open hp wF hwf hL.pc hm [] [] as st1 hm1 hc1 hpc1
  have hf := wF_f
  unfold fLeaf at hf
  ok_split hf with g1 g2 g3 g4 g5
  have hf1 := frR hm1 hwf g3 (r := 0) rfl (by decide)
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hscr : SameOutside st.data.dmem st1.data.dmem (Scr m) := hf1.mono fun q hq => scr_of8 hs (by decide) hq
  have hrsp1 : rspOf st1.data = F8 m := (reg_of hm1 g1).trans (ptr0 rfl)
  have hkm : Kept m.dmem st1.data.dmem := fun q h => hk1 q (bd.cf.kept q h)
  have hkp : ∀ q ∈ [Reg64.rbx, .r12, .r13, .r14, .r15], st1.data.regs.get64 q = st.data.regs.get64 q :=
    fun q hq => reg_of hm1 (beq_iff_eq.mp (List.all_eq_true.mp g5 q hq))
  have e1 := fr_nat hs
  have e2 := wn_nat hs
  have e3 := f8_nat hs
  have hF := fr_nw hs
  have hsp := hs.sp
  have hcs : cStk = 4096 := rfl
  have fO := frN hs (o := 1280) (by decide)
  have hrdi : st1.data.regs.get64 .rdi = at' (Fr m) 1280 := (reg_of hm1 g4).trans hL.r13
  have eG : (Permute.G st1.data).toNat = (Fr m).toNat - 296 := by
    unfold Permute.G
    rw [hrsp1, toNat_below (by omega)]
    omega
  have mR : Mapped m.dmem (KeccakF.tbl KeccakF.rcL) 192 := KeccakF.rcBytes_length ▸ F64Inv.mapped_of_bytes hj.rcAt
  have aT := ExecScalarsBack.agree_tab bd hscr mR hj.rcNw hj.rcW hj.rcG
  have hrW := hj.rcW
  have hrN := hj.rcNw
  unfold Apart nWn at hrW
  unfold NoWrap at hrN
  have hPre : Permute.Pre st1.data := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ExecScalarsBack.bytesAt_of hj.rcAt (fun i hi => aT i
      (by rw [KeccakF.rcBytes_length] at hi; exact hi)), hj.rcNw, ?_, ?_⟩ <;>
      simp -failIfUnchanged only [KeccakF.a, reg, hrdi]
    · exact (wpart hs hkm (by omega_only [fO, e1, e2, hsp, hcs]) (by omega_only [fO, hF])).1
    · exact (wpart hs hkm (by omega_only [fO, e1, e2, hsp, hcs]) (by omega_only [fO, hF])).2
    · rw [hrsp1]; omega_only [e3, e1, hsp, hcs]
    · exact (wpart hs hkm (by rw [eG]; omega_only [e1, e2, hsp, hcs]) (by rw [eG]; omega_only [e1, hsp, hcs])).1
    · exact (wpart hs hkm (by rw [eG]; omega_only [e1, e2, hsp, hcs]) (by rw [eG]; omega_only [e1, hsp, hcs])).2
    · unfold Apart; rw [eG]; omega_only [fO, e1, hsp, hcs]
    · unfold Apart; omega_only [fO, e1, e2, hsp, hcs, hrW, hrN, hF]
    · unfold Apart; rw [eG]; omega_only [e1, e2, hsp, hcs, hrW, hrN]
  refine call_leaf hpc1 hkf hPre fun st2 hpc2 hsp2 hq => .done _ ?_
  obtain ⟨hl, hso, hsv⟩ := hq
  have hA : KeccakF.A st1.data = stateOf (k.inOdd == 1) (kVs k s) := by
    unfold KeccakF.A KeccakF.lanesAt stateOf
    refine congrArg Vector.ofFn (funext fun j => ?_)
    have hj25 := j.isLt
    rw [KeccakF.a, reg, hrdi, show at' (Fr m) 1280 + BitVec.ofNat 64 (8 * j.val) = at' (Fr m) (1280 + 8 * j.val)
      from at_at _ _ _, (walk_agree hs hf1 (o := 1280 + 8 * j.val) (n := 8) (by omega_only [hj25])
      (by simp only [offL, List.all_cons, List.all_nil, Bool.and_true, Bool.or_eq_true, decide_eq_true_eq]
          omega_only [hj25])).wd
      (Nat.le_refl 8), hL.lanes j.val j.isLt]
  rw [KeccakF.a, reg, hrdi, hA] at hl
  rw [KeccakF.a, reg, hrdi] at hso
  have hrsp2 : rspOf st2.data = Fr m := hsp2.trans (by rw [hrsp1]; exact f8_add hs)
  have hX : ∀ q, (InRange (at' (Fr m) 1280) 200 q ∨ InRange (Permute.G st1.data) 288 q) → Scr m q := fun q h =>
    h.elim (scr_fr hs (by decide)) fun h => by
      rw [X86.Sym.inRange_iff (by rw [eG]; omega_only [e1, hsp, hcs]), eG] at h
      exact scr_below hs (by omega_only [h, e1, e2, hsp, hcs]) (by omega_only [h, e1, hsp, hcs])
  obtain ⟨b2, d2, ag⟩ := kret bd hL.dec (by decide) hf1 hk1 hso hsv.2.1 hX (hsv.2.2.trans hm1.df) hrsp2
  refine ⟨hpc2, b2, kp.mv (fun p hp => ?_) ?_, d2, ?_, fun l hl25 => ?_⟩
  · obtain ⟨h0, -, -, h3⟩ := kkR_mem hp
    exact ag p.1 p.2 h0 (by simp [kkR] at hp; rcases hp with h | h | h | h | h | h | h | h <;> rw [h] <;> decide)
      fun i hi h => h.elim (fr_apart hs h0 (by decide) h3 hi)
        (out_below hs h0 hi (by rw [eG]; omega_only [e1, hsp, hcs]))
  · rw [reg, hsv.1 .r14 rfl, hkp .r14 (by simp)]
  · rw [reg, hsv.1 .rbx rfl, hkp .rbx (by simp)]
    exact hL.rbx
  · rw [← at_at (Fr m) 1280 (8 * l)]
    exact hl l hl25

end

end X86.Pilot.ExecScalarsK
