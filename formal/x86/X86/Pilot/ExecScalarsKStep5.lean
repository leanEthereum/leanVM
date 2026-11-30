module

public import X86.Pilot.ExecScalarsKStep4
public meta import X86.Code.F.Execute_execute_scalars
public meta import X86.Sym

/-!
# `cpu::execute::execute_scalars`: the `KECCAK` arm's `put`s

`kp_step`: from the `put` loop's head with `j` outputs `put` (`KP j`), `j` below their count, `wH j` calls
`Mem::put(cell 13 + j, output j)` (`PutSpec`), `wQ` back to the head, to `KP (j + 1)`.
-/

namespace X86.Pilot.ExecScalarsK

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.ExecPages X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsCuts X86.Pilot.ExecScalarsKeep
open X86.Pilot.ExecScalarsCongr X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsMemSpec
open X86.Pilot.ExecScalarsMemAt X86.Pilot.ExecScalarsHeadStep X86.Pilot.ExecScalarsKW X86.Pilot.ExecScalarsPutLink
open X86.Code.F.Execute_execute_scalars

@[expose] public section

theorem zip_getD {α β : Type} : ∀ (l : List α) (l' : List β) (j : Nat) (a : α) (b : β), j < l.length →
    j < l'.length → (l.zip l').getD j (a, b) = (l.getD j a, l'.getD j b)
  | [], _, _, _, _, h1, _ => absurd h1 (Nat.not_lt_zero _)
  | _ :: _, [], _, _, _, _, h2 => absurd h2 (Nat.not_lt_zero _)
  | _ :: _, _ :: _, 0, _, _, _, _ => rfl
  | _ :: xs, _ :: ys, j + 1, a, b, h1, h2 => by
    simp only [List.zip_cons_cons, List.getD_cons_succ]
    exact zip_getD xs ys j a b (by simpa using h1) (by simpa using h2)

theorem kPs_length {S : Sem} (k : KOp) (s : StW S.G) : (kPs k s).length = k.outN := by
  unfold kPs kOut
  rw [List.length_zip, List.length_drop, cells_length, cellsOf_length]
  have := (written_ge k)
  unfold KOp.written at this ⊢
  omega

theorem kPs_getD {S : Sem} (k : KOp) (s : StW S.G) {j : Nat} (hj : j < k.outN) :
    (kPs k s).getD j (0, (0, 0)) = (k.cell s.fp (13 + j), (kOut k (kVs k s)).getD j (0, 0)) := by
  have hW := written_ge k
  have h13 : j < 13 := by unfold KOp.written at hW; omega
  have hl : (kOut k (kVs k s)).length = 13 := cellsOf_length _ _
  unfold kPs
  rw [zip_getD _ _ _ _ _ (by rw [List.length_drop, cells_length]; unfold KOp.written; omega) (by rw [hl]; exact h13)]
  congr 1
  rw [List.getD_eq_getElem?_getD, List.getElem?_drop, ← List.getD_eq_getElem?_getD]
  exact cells_getD k s.fp (by unfold KOp.written; omega)

/-- Two different small numbers compare unequal. -/
theorem cmp_ne {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : a ≠ b) :
    CmpOp.apply .eq .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) ≠ true := by
  simp only [CmpOp.apply, low_W64]
  intro he
  have := congrArg BitVec.toNat (beq_iff_eq.mp he)
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
  exact h this

/-- Two equal numbers compare equal. -/
theorem cmp_eq (a : Nat) : CmpOp.apply .eq .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 a) = true := by
  simp [CmpOp.apply]

variable [AllocModel] [XHost] {S : Sem}

theorem kp_step (GR : GRep S) {kk : Nat} (hp : Placed code kk) (hput : PutSpec) {m : MachineData} {s : StW S.G}
    {k : KOp} {j : Nat} {mj : MemW} {st : MachineState} (hP : KP GR kk m s k j mj st) (hj : j < k.outN)
    {S0 S1 : SState} (hw : run code jumps [724] 645 (SP j) =
      some [⟨[(hCond j, true)], S0, .at 724⟩, ⟨[(hCond j, false)], S1, .call putL 653⟩])
    (hf : hLeaf j S0 S1 = true) {mp : MemW} (hmp : putsW (kPs k s) (kM13 k s) = .ok mp) :
    Eventually stepX (fun st' => ∃ mj', KP GR kk m s k (j + 1) mj' st') st := by
  have bd := hP.bd
  have hs := bd.stk
  have kp := hP.kp
  have hW := written_ge k
  have hn : k.outN ≤ 13 := by unfold KOp.written at hW; omega
  have hF8 := f8_map hs bd
  let E := Env.ofMachine st.data [(F8 m, 1752)] (fun _ => 0) (Host.addrOf (kk + 653)).toBitVec
  have hwf : E.WF := by env_with [hF8] []
  have hrsp8 : st.data.regs.get64 .rsp = F8 m + BitVec.ofNat 64 8 := bd.rsp.trans (f8_add hs).symm
  have hm : Match E (SP j) st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hrsp8.trans (eval_ptr rfl 8).symm, hP.r15, trivial⟩ trivial trivial trivial
  have hrbx : st.data.regs.get64 .rbx = BitVec.ofNat 64 (4 * k.outN) := hP.rbx
  walk_open hp hw hwf hP.pc hm [] [] as st1 hm1 hc1 hpc1
  · exfalso
    have h : SBool.eval E (hCond j) = true := hc1.1
    have e : SBool.eval E (hCond j) = CmpOp.apply .eq .W64 (BitVec.ofNat 64 (4 * k.outN)) (BitVec.ofNat 64 (4 * j)) :=
      congrArg (fun x => CmpOp.apply .eq .W64 x (BitVec.ofNat 64 (4 * j))) hrbx
    rw [e] at h
    exact absurd h (cmp_ne (by omega) (by omega) (by omega))
  unfold hLeaf at hf
  ok_split hf with g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11 g12 g13
  -- the model
  obtain ⟨mi, mi', h1, h2, h3⟩ := puts_pre hmp (i := j) (by rw [kPs_length]; exact hj)
  have emj : mi = mj := by rw [hP.puts] at h1; exact (Except.ok.inj h1).symm
  subst emj
  rw [kPs_getD k s hj] at h2
  have hpo := putS_ok h2
  -- the call
  have hf1 := frR hm1 hwf g7 (r := 0) rfl (by decide)
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hscr : SameOutside st.data.dmem st1.data.dmem (Scr m) := hf1.mono fun q hq => scr_of8 hs (by decide) hq
  obtain ⟨bF, dF⟩ := keep_scr (st' := frSt st st1.data) bd hP.dec hscr hk1 hm1.df rfl
  have hrsp1 : rspOf st1.data = F8 m := (reg_of hm1 g5).trans (ptr0 rfl)
  have hMC := memCallAt_of hs bF (d1 := st1.data) rfl rfl hrsp1
  have hrdi : st1.data.regs.get64 .rdi = at' (Fr m) 272 :=
    (reg_of hm1 g9).trans ((eval_ptr rfl 280).trans (f8_at hs 272))
  have hc28 : k.cell s.fp (13 + j) < 268435456 := (kp.okc (13 + j) (by unfold KOp.written; omega)).2
  have hrsi : st1.data.regs.get64 .rsi = BitVec.ofNat 64 (k.cell s.fp (13 + j)) := by
    rw [reg_of hm1 g8]
    show E.load 0 (1020 + 4 * j) 4 = _
    rw [load_eqN (r := 0) rfl hF8.1 (by omega), show 1020 + 4 * j = 8 + (960 + 4 * (13 + j)) by omega, f8_at hs,
      ← ofNat_u32, kp.cells (13 + j) (by unfold KOp.written; omega)]
  have hsi : (st1.data.regs.get64 .rsi).toNat = k.cell s.fp (13 + j) := by
    rw [hrsi, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (show k.cell s.fp (13 + j) < 2 ^ 64 by omega)
  obtain ⟨o1, o2⟩ := hP.outs j (by omega)
  have hrdx : st1.data.regs.get64 .rdx = ((kOut k (kVs k s)).getD j (0, 0)).1 := by
    rw [reg_of hm1 g10]
    show E.load 0 (1080 + 16 * j) 8 = _
    rw [load_eq (r := 0) rfl hF8.1 (by omega), show 1080 + 16 * j = 8 + (1072 + 16 * j) by omega, f8_at hs]
    exact o1
  have hrcx : st1.data.regs.get64 .rcx = ((kOut k (kVs k s)).getD j (0, 0)).2 := by
    rw [reg_of hm1 g11]
    show E.load 0 (1088 + 16 * j) 8 = _
    rw [load_eq (r := 0) rfl hF8.1 (by omega), show 1088 + 16 * j = 8 + (1080 + 16 * j) by omega, f8_at hs]
    exact o2
  have hmem : memOf st1.data.dmem (at' (Fr m) 272) = mi := dF.1
  have hvk : (st1.data.regs.get64 .rdx, st1.data.regs.get64 .rcx) = (kOut k (kVs k s)).getD j (0, 0) := by
    rw [hrdx, hrcx]
  have hPre : PutPre st1.data := by
    refine ⟨by rw [reg, hrdi]; exact hMC, by rw [reg, hsi]; omega, ?_⟩
    rw [reg, reg, reg, reg, hrdi, hsi, hvk, hmem, hpo.1]
    simp
  refine call_leaf hpc1 hput hPre fun st2 hpc2 hsp2 hq => ?_
  obtain ⟨hrax2, he⟩ := hq.1 mi' (by rw [reg, reg, reg, reg, hrdi, hsi, hvk, hmem]; exact hpo.2)
  rw [reg, hrdi, win_eq hs hrsp1] at he
  obtain ⟨hcs, hdf2⟩ := hq.2
  have hrsp2 : rspOf st2.data = Fr m := hsp2.trans (by rw [hrsp1]; exact f8_add hs)
  obtain ⟨b2, d2⟩ := ret_body bF dF he (fun _ h => .inr h) hdf2 hrsp2
  have both : ∀ o' n', o' + n' ≤ 1744 → (o' + n' ≤ 272 ∨ 416 ≤ o') → offL [(0, 0, 8)] o' n' = true →
      Agree st.data.dmem st2.data.dmem (at' (Fr m) o') n' := fun o' n' h0 h1 h2 =>
    agree_trans (walk_agree hs hf1 h0 h2) (fr_call bF he h0 h1 fun i hi => winM_fr hs h0 hi)
  have hkp1 : ∀ q ∈ [Reg64.rbx, .r14], st1.data.regs.get64 q = st.data.regs.get64 q := fun q hq =>
    reg_of hm1 (beq_iff_eq.mp (List.all_eq_true.mp g13 q hq))
  -- back to the head
  have b2s := b2.stk
  have hF82 := f8_map b2s b2
  let E2 := Env.ofMachine st2.data [(F8 m, 1752)] (fun _ => 0) 0
  have hwf2 : E2.WF := by env_with [hF82] []
  have hrsp8' : st2.data.regs.get64 .rsp = F8 m + BitVec.ofNat 64 8 := b2.rsp.trans (f8_add hs).symm
  have hm2 : Match E2 ExecScalarsXor.SF st2.data := by
    match_with using [ExecScalarsXor.SF] [hrsp8'] []
  have hrax0 : st2.data.regs.get64 .rax = BitVec.ofNat 64 0 := hrax2
  walk_open hp wQ hwf2 hpc2 hm2 [hrax0] [] as st3 hm3 hc3 hpc3
  rotate_left
  · exfalso
    have h := hc3.1
    have hEr : E2.regs .rax = BitVec.ofNat 64 0 := hrax0
    simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self, hEr] at h
    first | done | exact absurd h (by decide)
  have hq := wQ_f
  unfold qLeaf at hq
  ok_split hq with q1 q2 q3 q4 q5
  have hf3 := frR hm3 hwf2 wQ_w (r := 0) rfl (by decide)
  have hall : ∀ q, st3.data.dmem.get? q = st2.data.dmem.get? q := fun q => hf3 q fun ⟨_, hp', _⟩ => by simp at hp'
  have hrsp3 : rspOf st3.data = rspOf st2.data :=
    ((reg_of hm3 q1).trans ((eval_ptr rfl 8).trans (f8_add hs))).trans b2.rsp.symm
  obtain ⟨b3, d3⟩ := keep_scr b2 d2 (fun q _ => hall q) (hm3.kept hwf2) hm3.df hrsp3
  have hkp3 : ∀ q ∈ [Reg64.rbx, .r12, .r13, .r14], st3.data.regs.get64 q = st2.data.regs.get64 q :=
    fun q hq => reg_of hm3 (beq_iff_eq.mp (List.all_eq_true.mp q5 q hq))
  have ag : ∀ o' n', o' + n' ≤ 1744 → (o' + n' ≤ 272 ∨ 416 ≤ o') → offL [(0, 0, 8)] o' n' = true →
      Agree st.data.dmem st3.data.dmem (at' (Fr m) o') n' := fun o' n' h0 h1 h2 i hi =>
    (hall _).trans (both o' n' h0 h1 h2 i hi)
  refine .done _ ⟨mi', hpc3, b3, kp.mv (fun p hp => ?_) ?_, by omega, h3, d3, ?_, ?_, fun c hc => ?_⟩
  · obtain ⟨h0, h1, -, -⟩ := kkR_mem hp
    exact ag p.1 p.2 h0 h1 (by simp [kkR] at hp; rcases hp with h | h | h | h | h | h | h | h <;> rw [h] <;> decide)
  · rw [reg, hkp3 .r14 (by simp), hcs .r14 rfl, hkp1 .r14 (by simp)]
  · rw [reg, hkp3 .rbx (by simp), hcs .rbx rfl, hkp1 .rbx (by simp)]
    exact hrbx
  · rw [reg, reg_of hm3 q4]
    show BinOp.apply .add .W64 (BitVec.ofNat 64 4) (st2.data.regs.get64 .r15) = _
    rw [hcs .r15 rfl, reg_of hm1 g12]
    show BinOp.apply .add .W64 (BitVec.ofNat 64 4) (BitVec.ofNat 64 (4 * j)) = _
    rw [ExecScalarsSetStep1.add_ofNat, show 4 * j + 4 = 4 * (j + 1) by omega]
  · have a1 := ag (1072 + 16 * c) 16 (by omega) (.inr (by omega))
      (by simp only [offL, List.all_cons, List.all_nil, Bool.and_true, Bool.or_eq_true, decide_eq_true_eq]; omega)
    obtain ⟨v1, v2⟩ := hP.outs c hc
    refine ⟨(a1.wd (by decide)).trans v1, ?_⟩
    have := (a1.sub (o := 8) (k := 8) (by decide)).wd (Nat.le_refl 8)
    rw [at_at, show 1072 + 16 * c + 8 = 1080 + 16 * c by omega] at this
    exact this.trans v2

end

end X86.Pilot.ExecScalarsK
