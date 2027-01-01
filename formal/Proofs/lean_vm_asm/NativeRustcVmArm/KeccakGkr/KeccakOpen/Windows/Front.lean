module

public import NativeRustcVmArm.KeccakGkr.KeccakOpen.Windows.Frame
public meta import Bridge.NativeRustcVmArm.Code.Vm.KeccakOpen
public meta import NativeRustcVmArm.KeccakGkr.KeccakOpen.Exec

namespace NativeRustcVmArm.KeccakGkr.KeccakOpen.Windows

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeRustcVmArm.Arrays NativeRustcVmArm.Sumcheck
open NativeRustcVmArm.Vm.KeccakOpen NativeVm.Math.Keccak LeanVM.Protocol.Verifier
open NativeRustcVm (Region WordAt EWAt EWsAt addr_add_add addr_add_zero)
open NativeRustcVm.KeccakGkr (off)

@[expose] public section

abbrev frameEnv (m st : MachineData) := Env.ofMachine st [(fbA m, 448)]

def recordS : SState := init [(64, false)] .sp [(.X24, .ptr 0 0)]

def recordFrameS : SState := init [(448, true), (64, false)] (.ptr 0 0) [(.X24, .ptr 1 0)]

def savedRecordS : SState :=
  init [(448, true), (64, false)] (.ptr 0 0) [] [] [] [(.load 0 112 8, (1, 0))]

def reloadedS : SState := init [(448, true), (64, false)] (.ptr 0 0) [(.X12, .ptr 1 0)]

structure WordHead (a : Region) (m : MachineData) (t : TState) (p sl : Array EW) (gamma value : EW)
    (iw slots inputRow row : Array EW) (v : Nat) (st : MachineData) : Prop where
  fixed : Fixed a m t p sl gamma value iw slots inputRow st
  index : st.regs.X22.toBitVec = BitVec.ofNat 64 v
  x19 : st.regs.X19.toBitVec = eqA m
  row : EWsAt st.dmem (comRowA m) row.toList

structure FirstFactor [Labels] (a : Region) (m : MachineData) (t : TState) (p sl : Array EW) (gamma value : EW)
    (iw slots inputRow row : Array EW) (v : Nat) (st : MachineData) : Prop where
  fixed : Fixed a m t p sl gamma value iw slots inputRow st
  product : EWAt st.dmem (loc m 304) (gamma * iw.getD v 0)
  record : st.regs.X24.toBitVec = recordAddr v
  index : st.regs.X22.toBitVec = BitVec.ofNat 64 v
  x19 : st.regs.X19.toBitVec = eqA m
  row : EWsAt st.dmem (comRowA m) row.toList

end

set_option Elab.async false

sym_block front18 := exec b18 bodyS
sym_block front19 := exec b19 recordS
sym_block front20 := exec b20 regsS

public section

variable [Host] {a : Region} {s t : TState} {inst iw slots inputs row p sl : Array EW}
  {first claim : KeccakClaimW} {m : MachineData} {k : Nat} {gamma value : EW} {v : Nat}

theorem frame_match (h : KeccakOpenPre a s inst first claim iw m) {st : MachineData} (hb : Body m st) :
    (frameEnv m st).WF ∧ Match (frameEnv m st) bodyS st := by
  obtain ⟨hm, hn, _⟩ := frame_ok h.1 frame_le
  exact ⟨wf_one (Mapped.kept' hm hb.kept) hn,
    match_ofMachine ⟨rfl, fun _ ↦ frame_aligned h.1 frame_le rfl, trivial⟩
      (by rw [hb.sp]; simp [Sym.eval]) trivial trivial trivial trivial⟩

omit [Host] in
private theorem record_region [Labels] : inputWindowsRegion = (⟨inputWindowsAddr, 6400⟩ : Region) := by
  change (⟨inputWindowsAddr, (NativeRustcVm.Data.Item.bytes .keccakInputWindows).length⟩ : Region) = _
  rw [tableBytes]

theorem record_ok (h : KeccakOpenPre a s inst first claim iw m) {st : MachineData} (hb : Body m st)
    (hv : v < 100) : Readable st (recordAddr v) 64 ∧ InputWindowsAt st := by
  have hr : inputWindowsRegion ∈ rsOf a inst.size m := by simp
  have hreg := Areas.ok (pre_areas h) (Or.inr hr)
  rw [record_region] at hreg
  have hsub := sub_ok hreg (o := 64 * v) (n := 64) (show 64 * v + 64 ≤ 6400 by omega)
  have ht := hb.bytesAt (pre_areas h) h.1 hr (o := 0)
    (bs := NativeRustcVm.Data.Item.bytes .keccakInputWindows)
    (show 0 + (NativeRustcVm.Data.Item.bytes .keccakInputWindows).length ≤
      (NativeRustcVm.Data.Item.bytes .keccakInputWindows).length from (Nat.zero_add _).le)
    (by change NativeRustcVm.BytesAt m.dmem (inputWindowsAddr + 0#64) _; rw [BitVec.add_zero]; exact h.2.2.1)
  refine ⟨⟨Mapped.kept' hsub.1 hb.kept, hsub.2⟩, ?_⟩
  change NativeRustcVm.BytesAt st.dmem inputWindowsAddr (NativeRustcVm.Data.Item.bytes .keccakInputWindows)
  rw [show inputWindowsAddr = inputWindowsRegion.addr from rfl, ← addr_add_zero inputWindowsRegion.addr]
  exact ht

theorem record_frame_wf (h : KeccakOpenPre a s inst first claim iw m) {st : MachineData} (hb : Body m st)
    (hv : v < 100) : (Env.ofMachine st [(fbA m, 448), (recordAddr v, 64)]).WF := by
  have hs := (record_ok h hb hv).1
  obtain ⟨hm, hn, _⟩ := frame_ok h.1 frame_le
  have hr : inputWindowsRegion ∈ rsOf a inst.size m := by simp
  have hread := Areas.ok (pre_areas h) (Or.inr hr)
  have hstack := Areas.stack_rs (pre_areas h) hr
  rw [record_region] at hread hstack
  have e : stackBelow m keccakOpenStack + BitVec.ofNat 64 (keccakOpenStack - 448) = fbA m := by
    unfold stackBelow fbA
    rw [show keccakOpenStack = 2768 from rfl]
    bv_omega
  have hsep : Apart (fbA m) 448 (recordAddr v) 64 := by
    rw [← e]
    exact Apart.sub (o := keccakOpenStack - 448) (n := 448) (o' := 64 * v) (n' := 64)
      hstack (noWrap_stackBelow h.1) hread.2 (by decide)
      (show 64 * v + 64 ≤ 6400 by omega)
      (by decide) (by decide)
  exact Env.wf_of ⟨⟨Mapped.kept' hm hb.kept, hn⟩, hs, trivial⟩
    (.cons (by simpa only [List.mem_singleton, forall_eq] using hsep) (.cons nofun .nil))

omit [Host] in
theorem stride (n : Nat) : BitVec.ofNat 64 n * 24#64 = BitVec.ofNat 64 (24 * n) := by
  rw [← BitVec.ofNat_mul, Nat.mul_comm]

omit [Host] in
theorem nat_ult {i j : Nat} (hi : i < 2 ^ 64) (hj : j < 2 ^ 64) :
    (BitVec.ofNat 64 i).ult (BitVec.ofNat 64 j) = decide (i < j) := by
  simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj]

omit [Host] in
theorem nat_beq {i j : Nat} (hi : i < 2 ^ 64) (hj : j < 2 ^ 64) :
    (BitVec.ofNat 64 i == BitVec.ofNat 64 j) = decide (i = j) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ← BitVec.toNat_inj]
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj]

private theorem keep_readonly {st st' : MachineData} {env : Env} {S T : SState} (hb : Body m st)
    (hm : Match env S st) (hm' : Match env T st') (hwf : env.WF) (hd : env.mem0 = st.dmem)
    (hk : keepsAll S T [] = true) : Body m st' ∧ st'.dmem = st.dmem := by
  refine ⟨hb.of_block hm hm' hwf hd.symm all_slots hk, ?_⟩
  have hm0 : T.mem = [] := by
    simp only [keepsAll, Bool.and_eq_true, List.isEmpty_iff] at hk
    exact hk.2
  exact (hm'.dmem_eq hwf hm0).trans hd

theorem front_run (hp : Placed code k) (h : KeccakOpenPre a s inst first claim iw m) (hmul : MulSpec)
    (hiw : iw.size = 100) (hslots : slots.size = 64) (hinputs : inputs.size = 64) (hrow : row.size = 64)
    (hv : v < 100) {st : MachineState} (hpc : st.pc = Host.addrOf (k + b18Offset))
    (I : WordHead a m t p sl gamma value iw slots inputs row v st.data) :
    Eventually (step1 Host.exe) (fun u ↦ u.pc = Host.addrOf (k + b21Offset) ∧
      FirstFactor a m t p sl gamma value iw slots inputs row v u.data ∧
      u.data.regs.X8.toBitVec = BitVec.ofNat 64 (firstWin v).fromBit ∧
      u.data.regs.X20.toBitVec = BitVec.ofNat 64 (firstWin v).len) st := by
  have F := I.fixed
  let env := frameEnv m st.data
  obtain ⟨hwf, hm0⟩ := frame_match h F.body
  have hi := first_fits hv
  refine exec_at (b18_in_code.trans hp.1 (by simp [b18])) front18 hwf hpc hm0 fun u hm1 hp1 ↦ ?_
  obtain ⟨bu, du⟩ := keep_readonly F.body hm0 hm1 hwf rfl (by decide)
  have lx : env.load 0 80 8 = iwA m := (load_word F.w80).trans (UInt64.toBitVec_ofBitVec _)
  have hx0 : u.data.regs.X0.toBitVec = loc m 304 := by
    exact (hm1.regs .X0 (.ptr 0 304) rfl).trans rfl
  have hx1 : u.data.regs.X1.toBitVec = loc m 328 := by
    exact (hm1.regs .X1 (.ptr 0 328) rfl).trans rfl
  have hx2 : u.data.regs.X2.toBitVec = off (iwA m) (24 * v) := by
    rw [show u.data.regs.X2.toBitVec = _ from hm1.regs .X2 _ rfl]
    sym_simp
    change env.regs .X22 * 24#64 + env.load 0 80 8 = _
    rw [show env.regs .X22 = _ from I.index, lx, stride, BitVec.add_comm]
  have hx24 : u.data.regs.X24.toBitVec = recordAddr v := by
    rw [show u.data.regs.X24.toBitVec = _ from hm1.regs .X24 _ rfl]
    sym_simp
    change inputWindowsAddr + (st.data.regs.X22.toBitVec <<< 6) = _
    rw [I.index]
    have he : BitVec.ofNat 64 v <<< 6 = BitVec.ofNat 64 (64 * v) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (show v < 2 ^ 64 by omega), Nat.shiftLeft_eq,
        show v * 2 ^ 6 = 64 * v by omega]
    exact congrArg (inputWindowsAddr + ·) he
  have hx22 : u.data.regs.X22.toBitVec = BitVec.ofNat 64 v := (hm1.regs .X22 _ rfl).trans I.index
  have hx19 : u.data.regs.X19.toBitVec = eqA m := (hm1.regs .X19 _ rfl).trans I.x19
  have hok0 := local_mul_ok h bu (o := 304) (by decide)
  have hok1 := local_mul_ok h bu (o := 328) (by decide)
  have hr : ewsRegion (iwA m) keccakInputWords ∈ rsOf a inst.size m := by simp
  have hok2 := external_mul_ok h bu (Areas.ok (pre_areas h) (.inr hr))
    (Areas.stack_rs (pre_areas h) hr).symm (o := 24 * v) (by change 24 * v + 24 ≤ 24 * 100; omega)
  have pre : EWMulPre u.data := by
    unfold EWMulPre
    rw [hx0, hx1, hx2]
    exact ⟨bu.stackOk h.1 (by decide) (by decide), hok0.1, hok0.2, hok1.1, hok1.2, hok2.1, hok2.2⟩
  have hg : EWAt u.data.dmem u.data.regs.X1.toBitVec gamma := by rw [hx1, du]; exact F.data.gammaAt
  have hi' : EWAt u.data.dmem u.data.regs.X2.toBitVec (iw.getD v 0) := by
    rw [hx2, du]; exact ewsAt_getD (a := iwA m) F.iw (by rwa [hiw])
  refine call_then hp1 hmul pre fun w hp2 pw ↦ ?_
  obtain ⟨bw, kw, sw⟩ := mul_setup h bu hx0 (fun _ hh ↦ .inr (.inr (.inr (.inr hh)))) pw
  have f' := F.advance h (hiw.trans wordCount.symm) hslots hinputs bw (by rwa [du] at kw)
    (fun q hq ↦ (sw q (fun hh ↦ hq (setup_writes_word hh))).trans (congrArg (fun d ↦ d.get? q) du))
  have product : EWAt w.data.dmem (loc m 304) (gamma * iw.getD v 0) :=
    hx0 ▸ pw.1 gamma (iw.getD v 0) hg hi'
  have wx24 : w.data.regs.X24.toBitVec = recordAddr v :=
    (congrArg UInt64.toBitVec (pw.2.2.1 .X24 rfl)).trans hx24
  have wx22 : w.data.regs.X22.toBitVec = BitVec.ofNat 64 v :=
    (congrArg UInt64.toBitVec (pw.2.2.1 .X22 rfl)).trans hx22
  have wx19 : w.data.regs.X19.toBitVec = eqA m :=
    (congrArg UInt64.toBitVec (pw.2.2.1 .X19 rfl)).trans hx19
  have row' := row_keep_setup h hrow (by rw [du]; exact I.row) sw
  let env' := Env.ofMachine w.data [(recordAddr v, 64)]
  obtain ⟨ho, hrec⟩ := record_ok h bw hv
  have wf := wf_one ho.1 ho.2
  have mm : Match env' recordS w.data := match_ofMachine ⟨rfl, nofun, trivial⟩ rfl
    ⟨by change w.data.regs.X24.toBitVec = recordAddr v + 0#64; rwa [BitVec.add_zero], trivial⟩
    trivial trivial trivial
  obtain ⟨_, lf, ll, _⟩ := record_first hv hrec
  have ef : env'.load 0 8 8 = BitVec.ofNat 64 (firstWin v).fromBit := load_word lf
  have el : env'.load 0 16 8 = BitVec.ofNat 64 (firstWin v).len := load_word ll
  refine exec_at (b19_in_code.trans hp.1 (by simp [b19])) front19 wf hp2 mm fun w1 mw1 hp3 ↦ ?_
  obtain ⟨bw1, dw1⟩ := keep_readonly bw mm mw1 wf rfl (by decide)
  have r8 : w1.data.regs.X8.toBitVec = BitVec.ofNat 64 (firstWin v).fromBit := (mw1.regs .X8 _ rfl).trans ef
  have r20 : w1.data.regs.X20.toBitVec = BitVec.ofNat 64 (firstWin v).len := (mw1.regs .X20 _ rfl).trans el
  have r9 : w1.data.regs.X9.toBitVec = BitVec.ofNat 64 ((firstWin v).len + (firstWin v).fromBit) := by
    rw [show w1.data.regs.X9.toBitVec = _ from mw1.regs .X9 _ rfl]
    sym_simp
    rw [el, ef, ← BitVec.ofNat_add]
  simp only [PcOk] at hp3
  sym_simp at hp3
  rw [el, ef, ← BitVec.ofNat_add, nat_ult (by omega) (by omega), decide_eq_false (by omega)] at hp3
  simp only [Bool.false_eq_true, ↓reduceIte] at hp3
  refine exec_at (b20_in_code.trans hp.1 (by simp [b20])) front20 (Env.wf_nil _) hp3 (match_nil _)
    fun w2 mw2 hp4 ↦ .done _ ?_
  obtain ⟨bw2, dw2⟩ := keep_readonly bw1 (match_nil _) mw2 (Env.wf_nil _) rfl (by decide)
  have ke1 := KeccakGkr.Match.regs_keep mm mw1 [.X24, .X22, .X19] (by decide)
  have ke2 := KeccakGkr.Match.regs_keep (match_nil _) mw2 [.X8, .X20, .X24, .X22, .X19] (by decide)
  have df : w2.data.dmem = w.data.dmem := dw2.trans dw1
  refine ⟨?_, ⟨?_, by rw [df]; exact product, ?_, ?_, ?_, by rw [df]; exact row'⟩,
    (congrArg UInt64.toBitVec (ke2 .X8 (by simp))).trans r8,
    (congrArg UInt64.toBitVec (ke2 .X20 (by simp))).trans r20⟩
  · simp only [PcOk] at hp4
    sym_simp at hp4
    simp only [Env.ofMachine_regs, show (w1.data.regs.getXReg .X9).toBitVec = _ from r9] at hp4
    have hh : (firstWin v).len + (firstWin v).fromBit ≤ 64 := by omega
    have hbv : (firstWin v).len + (firstWin v).fromBit < 2 ^ 64 := by omega
    rw [nat_ult hbv (by decide : 64 < 2 ^ 64), nat_beq hbv (by decide : 64 < 2 ^ 64)] at hp4
    by_cases e : (firstWin v).len + (firstWin v).fromBit = 64
    · simpa only [e, Nat.lt_irrefl, decide_false, decide_true, Bool.not_true, Bool.and_false,
        Bool.false_eq_true, ↓reduceIte, Nat.add_assoc, b20Offset, b20_length, b20Length, b21Offset] using hp4
    · have hlt : (firstWin v).len + (firstWin v).fromBit < 64 := lt_of_le_of_ne hh e
      simpa only [hlt, decide_true, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
        Nat.add_assoc, b20Offset, b20_length, b20Length, b21Offset] using hp4
  · exact f'.advance h (hiw.trans wordCount.symm) hslots hinputs bw2 (by rw [df]; exact fun _ hh ↦ hh)
      (by rw [df]; exact fun _ _ ↦ rfl)
  · exact (congrArg UInt64.toBitVec ((ke2 .X24 (by simp)).trans (ke1 .X24 (by simp)))).trans wx24
  · exact (congrArg UInt64.toBitVec ((ke2 .X22 (by simp)).trans (ke1 .X22 (by simp)))).trans wx22
  · exact (congrArg UInt64.toBitVec ((ke2 .X19 (by simp)).trans (ke1 .X19 (by simp)))).trans wx19

end

end NativeRustcVmArm.KeccakGkr.KeccakOpen.Windows
