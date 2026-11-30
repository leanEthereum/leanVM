module

public import X86.Pilot.ExecScalarsKStep3
public meta import X86.Code.F.Execute_execute_scalars
public meta import X86.Sym

/-!
# `cpu::execute::execute_scalars`: the `KECCAK` arm's outputs

`ko_step`: from `KF`, `wO o` (`out_odd` `o`, known at frame word 8) writes the thirteen output cells by
`CELL_LANES` (known) at 64 and calls `memcpy(1072, 64, 208)`, to `KO` (`post_wO`). `kp0`: `wP` to the `put` loop's
head, none `put` (`KP 0`).
-/

namespace X86.Pilot.ExecScalarsK

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.ExecPages X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsCuts X86.Pilot.ExecScalarsKeep
open X86.Pilot.ExecScalarsCongr X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsMemSpec
open X86.Pilot.ExecScalarsMemAt X86.Pilot.ExecScalarsHeadStep X86.Pilot.ExecScalarsKW X86.Pilot.ExecScalarsRowDefs
open X86.Code.F.Execute_execute_scalars

@[expose] public section

/-- `cells_of_state`'s cell `c`. -/
theorem kout_getD (st : X86.Model.Keccak.KeccakState) (odd : Bool) {c : Nat} (hc : c < 13) :
    (cellsOfSt st odd).getD c (0, 0) =
      ((((LanesOfCells.cellLanes odd).getD c (none, none)).1.map fun l => (X86.Model.Keccak.lane st l).toBitVec).getD 0,
        (((LanesOfCells.cellLanes odd).getD c (none, none)).2.map
          fun l => (X86.Model.Keccak.lane st l).toBitVec).getD 0) := by
  have hl : (LanesOfCells.cellLanes odd).length = 13 := by cases odd <;> decide
  have hc' : c < (LanesOfCells.cellLanes odd).length := by rw [hl]; exact hc
  unfold cellsOfSt
  simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hc']

theorem lane_of {odd : Bool} {c : Nat} (hc : c < 13) :
    (((LanesOfCells.cellLanes odd).getD c (none, none)).1.all (· < 25)) = true ∧
      (((LanesOfCells.cellLanes odd).getD c (none, none)).2.all (· < 25)) = true := by
  have h := lanes_lt
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, List.all_eq_true] at h
  have hl : (LanesOfCells.cellLanes odd).length = 13 := by cases odd <;> decide
  have hm : (LanesOfCells.cellLanes odd).getD c (none, none) ∈ LanesOfCells.cellLanes odd := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    exact List.getElem_mem _
  cases odd
  · exact h.1.1 _ hm
  · exact h.1.2 _ hm

/-- The output cells from the lanes. -/
theorem outs_eq [Labels] {E : Env} {st : X86.Model.Keccak.KeccakState} {odd : Bool} {c : Nat} (hc : c < 13)
    (lw : ∀ l < 25, (lSym (some l)).eval E = (X86.Model.Keccak.lane st l).toBitVec) :
    (lSym ((LanesOfCells.cellLanes odd).getD c (none, none)).1).eval E = ((cellsOfSt st odd).getD c (0, 0)).1 ∧
      (lSym ((LanesOfCells.cellLanes odd).getD c (none, none)).2).eval E = ((cellsOfSt st odd).getD c (0, 0)).2 := by
  rw [kout_getD st odd hc]
  obtain ⟨l1, l2⟩ := lane_of (odd := odd) hc
  generalize (LanesOfCells.cellLanes odd).getD c (none, none) = p at l1 l2 ⊢
  obtain ⟨p1, p2⟩ := p
  refine ⟨?_, ?_⟩
  · rcases p1 with _ | l
    · rfl
    · exact lw l (by simpa using l1)
  · rcases p2 with _ | l
    · rfl
    · exact lw l (by simpa using l2)

theorem outN_cases (k : KOp) : k.outN = 1 ∨ k.outN = 2 ∨ k.outN = 13 := by
  unfold KOp.outN
  split
  · exact .inl rfl
  · split
    · exact .inr (.inl rfl)
    · exact .inr (.inr rfl)

variable [AllocModel] [XHost] {S : Sem}

/-- The outputs' environment: the frame, `CELL_LANES`. -/
abbrev EO (st : MachineState) (m : MachineData) (kk : Nat) : Env :=
  Env.ofMachine st.data [(F8 m, 1752), (LanesOfCells.lab, 832)] (fun _ => 0) (Host.addrOf (kk + 643)).toBitVec

theorem post_wO (GR : GRep S) {kk : Nat} (hmc : MemcpySpec) {m : MachineData} {s : StW S.G} {k : KOp}
    {st : MachineState} (hF : KF GR kk m s k st) {o : Nat} (ho : k.outOdd = o) {S' : SState} {st1 : MachineState}
    (hwf : (EO st m kk).WF) (hm1 : Match (EO st m kk) S' st1.data) (hl : oLeaf o S' = true)
    (hpc1 : Stop.Ok (EO st m kk) kk st1 (.call "memcpy" 643)) : Eventually stepX (KO GR kk m s k) st1 := by
  have bd := hF.bd
  have hs := bd.stk
  have kp := hF.kp
  have hF8 := f8_map hs bd
  unfold oLeaf at hl
  ok_split hl with g1 g2 g3 g4 g5 g6 g7 g8
  have hf1 := frR hm1 hwf g3 (r := 0) rfl (by decide)
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hrsp1 : rspOf st1.data = F8 m := (reg_of hm1 g1).trans (ptr0 rfl)
  have hkp : ∀ q ∈ [Reg64.rbx, .r12, .r13, .r14, .r15], st1.data.regs.get64 q = st.data.regs.get64 q :=
    fun q hq => reg_of hm1 (beq_iff_eq.mp (List.all_eq_true.mp g8 q hq))
  have w1 : ∀ o', o' + 8 ≤ 1744 → word st1.data.dmem (at' (Fr m) o') = (loadSym S'.mem 0 (8 + o') 8).eval
      (EO st m kk) := fun o' h0 => by
    rw [← f8_at hs o', Match.word hm1 hwf (r := 0) (sz := 1752) (by rw [g2]; rfl) rfl (by omega)]
  refine mc_call hmc bd hF.dec (by decide) hf1 hk1 hm1.df hrsp1
    ((reg_of hm1 g5).trans ((eval_ptr rfl 1080).trans (f8_at hs 1072)))
    ((reg_of hm1 g6).trans ((eval_ptr rfl 72).trans (f8_at hs 64))) (reg_of hm1 g7) hpc1
    fun st2 hpc2 b2 d2 hcs hcp ag => .done _ ?_
  refine ⟨hpc2, b2, kp.mv (fun p hp => ?_) ?_, d2, ?_, fun c hc => ?_⟩
  · obtain ⟨h0, -, h2, -⟩ := kkR_mem hp
    exact ag p.1 p.2 h0 (by simp [kkR] at hp; rcases hp with h | h | h | h | h | h | h | h <;> rw [h] <;> decide) h2
  · rw [reg, hcs .r14 rfl, hkp .r14 (by simp)]
  · rw [reg, hcs .rbx rfl, hkp .rbx (by simp)]
    exact hF.rbx
  · have e1 := hcp (2 * c) (by omega)
    have e2 := hcp (2 * c + 1) (by omega)
    rw [show 1072 + 8 * (2 * c) = 1072 + 16 * c by omega, show 64 + 8 * (2 * c) = 64 + 16 * c by omega,
      w1 _ (by omega), show 8 + (64 + 16 * c) = 72 + 16 * c by omega] at e1
    rw [show 1072 + 8 * (2 * c + 1) = 1080 + 16 * c by omega, show 64 + 8 * (2 * c + 1) = 72 + 16 * c by omega,
      w1 _ (by omega), show 8 + (72 + 16 * c) = 80 + 16 * c by omega] at e2
    have hv := List.all_eq_true.mp g4 c (List.mem_range.mpr hc)
    simp only [Bool.and_eq_true, beq_iff_eq] at hv
    rw [← ho] at hv
    rw [e1, e2, hv.1, hv.2]
    unfold kOut
    refine outs_eq hc fun l hl => ?_
    show (EO st m kk).load 0 (1288 + 8 * l) 8 = _
    rw [load_eq (r := 0) rfl hF8.1 (by omega), show 1288 + 8 * l = 8 + (1280 + 8 * l) by omega, f8_at hs]
    exact hF.lanes l hl

theorem ko_step (GR : GRep S) {kk : Nat} (hp : Placed code kk) (hmc : MemcpySpec) {m : MachineData}
    {s : StW S.G} {k : KOp} {st : MachineState} (hF : KF GR kk m s k st) : Eventually stepX (KO GR kk m s k) st := by
  have bd := hF.bd
  have hs := bd.stk
  have kp := hF.kp
  have hj := kp.jt
  have hF8 := f8_map hs bd
  have mL : Mapped m.dmem LanesOfCells.lab 832 := LanesOfCells.cellBytes_length ▸ F64Inv.mapped_of_bytes hj.lcAt
  have aT := ExecScalarsFetch.agree_m bd mL hj.lcNw hj.lcW hj.lcG
  have p1 : Mapped st.data.dmem LanesOfCells.lab 832 ∧ NoWrap LanesOfCells.lab 832 :=
    ⟨ExecScalarsLiveKit.Agree.mapped aT mL, hj.lcNw⟩
  have e3 := f8_nat hs
  have e2 := wn_nat hs
  have hsp := hs.sp
  have hc : cStk = 4096 := rfl
  have a01 : Apart (F8 m) 1752 LanesOfCells.lab 832 :=
    ExecScalarsFetch.apart_sub (apart_symm hj.lcW) (by omega_only [e3, e2, hsp, hc])
      (by unfold nWn; omega_only [e3, e2, hsp, hc]) (Nat.le_refl _) (Nat.le_refl _)
  have hwf : (EO st m kk).WF := by
    refine Env.wf_of ?_ ?_
    · simp only [Env.ofMachine_regions, Env.ofMachine_mem0, AllOf]
      exact ⟨hF8, p1, trivial⟩
    · simp only [Env.ofMachine_regions]
      exact List.pairwise_pair.mpr a01
  have hrsp8 : st.data.regs.get64 .rsp = F8 m + BitVec.ofNat 64 8 := bd.rsp.trans (f8_add hs).symm
  have hw8 : word st.data.dmem (F8 m + BitVec.ofNat 64 16) = BitVec.ofNat 64 k.outOdd := by
    rw [show (16 : Nat) = 8 + 8 from rfl, f8_at hs 8]
    exact kp.w8
  have hm : ∀ o, k.outOdd = o → Match (EO st m kk) (SO o) st.data := fun o ho => by
    have h0 : Match (EO st m kk) (init [1752, 832] [(.rsp, .ptr 0 8)] [(LanesOfCells.tL, 1)]) st.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hrsp8.trans (eval_ptr rfl 8).symm, trivial⟩ ⟨rfl, trivial⟩ trivial trivial
    refine (h0.withKnownBytes (r := 0) (off := 16) (n := 8) (v := .lit o) fun i hi => ?_).withKnownTable (r := 1)
      (ExecScalarsBack.bytesAt_of hj.lcAt fun i hi => aT i (by rw [LanesOfCells.cellBytes_length] at hi; exact hi))
      lcKnown_ok
    show st.data.dmem.get? (F8 m + BitVec.ofNat 64 (16 + i)) = some (byteOf (BitVec.ofNat 64 o) i)
    rw [add_ofNat_add, get?_of_word (hF8.1.shift (o := 16) (n' := 8) (by decide)) hi, hw8, ho]
  rcases (show k.outOdd = 0 ∨ k.outOdd = 1 by have := kp.bytes.2.1; omega) with ho | ho
  · walk_open hp wO0 hwf hF.pc (hm 0 ho) [] [] as st1 hm1 hc1 hpc1
    exact post_wO GR hmc hF ho hwf hm1 wO_f.1 hpc1
  · walk_open hp wO1 hwf hF.pc (hm 1 ho) [] [] as st1 hm1 hc1 hpc1
    exact post_wO GR hmc hF ho hwf hm1 wO_f.2 hpc1

/-- The `put` loop's head, none `put`. -/
theorem kp0 (GR : GRep S) {kk : Nat} (hp : Placed code kk) {m : MachineData} {s : StW S.G} {k : KOp}
    {st : MachineState} (hO : KO GR kk m s k st) : Eventually stepX (KP GR kk m s k 0 (kM13 k s)) st := by
  have bd := hO.bd
  have hs := bd.stk
  have kp := hO.kp
  have hF8 := f8_map hs bd
  let E := Env.ofMachine st.data [(F8 m, 1752)] (fun _ => 0) 0
  have hwf : E.WF := by env_with [hF8] []
  have hrsp8 : st.data.regs.get64 .rsp = F8 m + BitVec.ofNat 64 8 := bd.rsp.trans (f8_add hs).symm
  have hm : Match E ExecScalarsXor.SF st.data := by
    match_with using [ExecScalarsXor.SF] [hrsp8] []
  walk_open hp wP hwf hO.pc hm [] [] as st1 hm1 hc1 hpc1
  have hf := wP_f
  unfold pLeaf at hf
  ok_split hf with g1 g2 g3 g4 g5 g6
  have hf1 := frR hm1 hwf wP_w (r := 0) rfl (by decide)
  have hall : ∀ q, st1.data.dmem.get? q = st.data.dmem.get? q := fun q => hf1 q fun ⟨_, hp', _⟩ => by simp at hp'
  have hrsp1 : rspOf st1.data = rspOf st.data :=
    ((reg_of hm1 g1).trans ((eval_ptr rfl 8).trans (f8_add hs))).trans bd.rsp.symm
  obtain ⟨b1, d1⟩ := keep_scr bd hO.dec (fun q _ => hall q) (hm1.kept hwf) hm1.df hrsp1
  have hag : ∀ a n, Agree st.data.dmem st1.data.dmem a n := fun _ _ _ _ => hall _
  have hkp : ∀ q ∈ [Reg64.r12, .r13, .r14], st1.data.regs.get64 q = st.data.regs.get64 q := fun q hq =>
    reg_of hm1 (beq_iff_eq.mp (List.all_eq_true.mp g6 q hq))
  have hn : k.outN ≤ 13 := by have := written_ge k; unfold KOp.written at this; omega
  refine .done _ ⟨hpc1, b1, kp.mv (fun p _ => hag _ _) (hkp .r14 (by simp)), Nat.zero_le _, rfl, d1, ?_,
    (reg_of hm1 g5), fun c hc => ⟨((hag _ 8).wd (Nat.le_refl 8)).trans (hO.outs c hc).1,
      ((hag _ 8).wd (Nat.le_refl 8)).trans (hO.outs c hc).2⟩⟩
  · rw [reg, reg_of hm1 g4]
    show BinOp.apply .shl .W32 (st.data.regs.get64 .rbx) (BitVec.ofNat 64 2) = _
    have hb : st.data.regs.get64 .rbx = BitVec.ofNat 64 k.outN := hO.rbx
    rw [hb]
    rcases outN_cases k with h | h | h <;> rw [h] <;> decide

end

end X86.Pilot.ExecScalarsK
