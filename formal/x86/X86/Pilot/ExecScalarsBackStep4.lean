module

public import X86.Pilot.ExecScalarsBackStep3
public meta import X86.Code.F.Execute_execute_scalars
public meta import X86.Sym

/-!
# `cpu::execute::execute_scalars`: the `MUL` back-solve's inverse and product

`b7`: `F128::inv` of the known word (its tables from `JtOk`, its stack below the return slot, scratch), `c`'s word
kept in R13:RBP, to `C408`. `b8`: `field::mul` of `c`'s word by the inverse, to `C413`. `agree_tab`: a table the
entry holds outside the window, as the loop sees it.
-/

namespace X86.Pilot.ExecScalarsBack

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.ExecPages X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsCuts X86.Pilot.ExecScalarsKeep
open X86.Pilot.ExecScalarsCongr X86.Pilot.ExecScalarsMemAt X86.Pilot.ExecScalarsXorDefs X86.Pilot.ExecScalarsMulDefs
open X86.Pilot.ExecScalarsCellCall X86.Pilot.ExecScalarsXor X86.Model
open X86.Code.F.Execute_execute_scalars

@[expose] public section

variable [AllocModel] {S : Sem} {GR : GRep S}

/-- **A table of the entry outside the window**, through a scratch change. -/
theorem agree_tab {m : MachineData} {st : MachineState} (bd : Body GR m st) {d : DataMem}
    (hf : SameOutside st.data.dmem d (Scr m)) {a : BitVec 64} {n : Nat} (hm : Mapped m.dmem a n) (hnw : NoWrap a n)
    (hW : Apart a n (Wn m) nWn) (hG : Apart a n base size) : Agree m.dmem d a n := fun i hi =>
  (hf _ fun h => not_inRange_of_apart hW hnw (win_facts bd.stk).1 hi (scr_win bd.stk h)).trans
    (ExecScalarsFetch.agree_m bd hm hnw hW hG i hi)

omit [AllocModel] in
theorem bytesAt_of {d d' : DataMem} {a : BitVec 64} {bs : List UInt8} (h : BytesAt d a bs)
    (hA : Agree d d' a bs.length) : BytesAt d' a bs := fun i hi => (hA i hi).trans (h i hi)

/-- `F128::inv`'s stack from the return slot: in the callees' window, below the frame. -/
theorem inv_win {m : MachineData} (hs : Stk (1736 + cStk) m) {d1 : MachineData} (hr : rspOf d1 = F8 m) :
    (F128Inv.W d1).toNat = (rspOf m).toNat - 1928 ∧ (∀ q, InRange (F128Inv.W d1) 184 q → Scr m q) ∧
    (∀ o n, o + n ≤ 1744 → ∀ i < n, ¬InRange (F128Inv.W d1) 184 (at' (Fr m) o + BitVec.ofNat 64 i)) ∧
    (∀ {a : BitVec 64} {n : Nat}, Apart a n (Wn m) nWn → Apart a n (F128Inv.W d1) 192) ∧
    Mapped m.dmem (F128Inv.W d1) 192 ∧ NoWrap (F128Inv.W d1) 192 := by
  have e1 := f8_nat hs
  have e2 := wn_nat hs
  have eF := fr_nat hs
  have hF := fr_nw hs
  have hsp := hs.sp
  have hcs : cStk = 4096 := rfl
  have hW := (win_facts hs).1
  unfold NoWrap nWn at hW
  have eW : (F128Inv.W d1).toNat = (rspOf m).toNat - 1928 := by
    unfold F128Inv.W
    rw [toNat_below (by rw [hr, e1]; omega_only [hsp, hcs]), hr, e1]
    omega_only [hsp, hcs]
  refine ⟨eW, fun q hq => .inr ?_, fun o n h0 i hi hq => ?_, fun ha => ?_, ?_, ?_⟩
  · unfold WinM at *
    rw [X86.Sym.inRange_iff (by rw [eW]; omega_only [hsp, hcs, hW]), eW] at hq
    rw [X86.Sym.inRange_iff (by omega_only [hW]), e2]
    omega_only [hq, hsp, hcs]
  · rw [X86.Sym.inRange_iff (by rw [eW]; omega_only [hsp, hcs, hW]), eW] at hq
    unfold at' at hq
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, X86.Sym.toNat_add_ofNat _ _ (by omega_only [hF, h0, hi])] at hq
    omega_only [hq, eF, hsp, hcs, h0, hi]
  · unfold Apart nWn at *
    rw [eW]
    omega_only [ha, e2, hsp, hcs]
  · have hwm := hs.wMap
    have e : Wn m + BitVec.ofNat 64 (stack + 1736 + cStk - 1928) = F128Inv.W d1 := by
      apply BitVec.eq_of_toNat_eq
      rw [X86.Sym.toNat_add_ofNat _ _ (by omega_only [hW, hcs]), eW, e2]
      omega_only [hsp, hcs]
    rw [← e]
    exact hwm.shift (by omega_only [hcs])
  · unfold NoWrap
    rw [eW]
    omega_only [hsp, hcs, hW]

variable [XHost]

/-- `F128::inv`. -/
def invL : Label := "_RNvMNtNtCskB3gjX9qNab_17stable_primitives5field8gf2_64x2NtB2_4F1283inv"

theorem b7 {k : Nat} (hp : Placed code k) (hinv : Spec (Labels.label invL) F128Inv.Pre F128Inv.Post)
    {m : MachineData} {s : StW S.G} {ca cb cc : Nat} {kn : W2} {tg : Nat} {st : MachineState}
    {Q : MachineState → Prop} (hj : JtOk m) (hA : C403 GR k m s ca cb cc kn tg st)
    (hc : ∀ st', C408 GR k m s ca cb cc kn tg st' → Eventually stepX Q st') : Eventually stepX Q st := by
  have hB := hA.bk
  have bd := hB.bd
  have hs := bd.stk
  have hF8 := f8_map hs bd
  let E := Env.ofMachine st.data [(F8 m, 1752)] (fun _ => 0) (Host.addrOf (k + 408)).toBitVec
  have hwf : E.WF := by env_with [hF8] []
  have hrsp8 : st.data.regs.get64 .rsp = F8 m + BitVec.ofNat 64 8 := bd.rsp.trans (f8_add hs).symm
  have hm : Match E SF st.data := by
    match_with using [SF] [hrsp8] []
  obtain ⟨l72, l80⟩ := ld72 hs hF8.1 (vars := fun _ => 0) (ret := (Host.addrOf (k + 408)).toBitVec) hA.cl
  walk_open hp wB8 hwf hA.pc hm [] [] as st1 hm1 hc1 hpc1
  ok_split wB8_f0 with g1 g2 g3 g4 g5 g6 g7 g8
  have hf1 := frR hm1 hwf g3 (r := 0) rfl (by decide)
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hscr : SameOutside st.data.dmem st1.data.dmem (Scr m) := hf1.mono fun q hq => scr_of8 hs (by decide) hq
  have hrsp1 : rspOf st1.data = F8 m := (reg_of hm1 g1).trans (ptr0 rfl)
  obtain ⟨-, wS, wF, wA, wM, wN⟩ := inv_win hs hrsp1
  have e1 := f8_nat hs
  have hsp := hs.sp
  have hcs : cStk = 4096 := rfl
  have hal := bd.al
  have hPre : F128Inv.Pre st1.data := by
    refine ⟨?_, ?_, (wM.of_kept bd.cf.kept).of_kept hk1, wN,
      bytesAt_of hj.gAt (agree_tab bd hscr (F64Inv.mapped_of_bytes hj.gAt) hj.gNw hj.gW hj.gG), hj.gNw, hj.gAl,
      wA hj.gW, bytesAt_of hj.tAt (agree_tab bd hscr (F64Inv.mapped_of_bytes hj.tAt) hj.tNw hj.tW hj.tG), hj.tNw,
      wA hj.tW⟩
    · rw [hrsp1, e1]
      omega_only [hsp, hcs]
    · rw [hrsp1, e1]
      omega_only [hal, hsp, hcs]
  refine call_leaf hpc1 hinv hPre fun st2 hpc2 hsp2 hq => hc st2 ?_
  obtain ⟨hax, hdx, hf2, hcs2, hk2, hdf2⟩ := hq
  have hrsp2 : rspOf st2.data = Fr m := hsp2.trans (by rw [hrsp1]; exact f8_add hs)
  have h0 : F128Inv.c0Of st1.data = kn.1 := (reg_of hm1 g4).trans hA.rbx
  have h1 : F128Inv.c1Of st1.data = kn.2 := by
    refine (reg_of hm1 g5).trans ?_
    show E.load 0 496 8 = _
    rw [load_eq (r := 0) rfl hF8.1 (by decide), f8_at hs 488]
    exact hA.w488
  rw [h0, h1] at hax hdx
  have hk3 : ∀ q ∈ [Reg64.r12, .r14, .r15], reg st1.data q = reg st.data q := fun q hq =>
    reg_of hm1 (beq_iff_eq.mp (List.all_eq_true.mp g8 q hq))
  have b2 := bk_ret hB (lim := [(0, 0, 8)]) (by decide) (by decide) hf1 hk1 hf2 hk2 wS
    (fun o n h0 _ i hi => wF o n h0 i hi) (hdf2.trans hm1.df) hrsp2 fun q hq => (hcs2 q (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with h | h | h <;> rw [h] <;> rfl)).trans
      (hk3 q hq)
  refine ⟨hpc2, b2, hax, hdx, (hcs2 .r13 rfl).trans ((reg_of hm1 g6).trans l72),
    (hcs2 .rbp rfl).trans ((reg_of hm1 g7).trans l80), ?_, hA.hbs, hA.tg28⟩
  rw [← hA.w436]
  unfold u32
  exact congrArg BitVec.toNat (wordN_congr fun i hi =>
    (hf2 _ (wF 436 4 (by decide) i hi)).trans (walk_agree hs hf1 (o := 436) (n := 4) (by decide) (by decide) i hi))

theorem b8 {k : Nat} (hp : Placed code k) (hfm : FMulSpec)
    {m : MachineData} {s : StW S.G} {ca cb cc : Nat} {kn : W2} {tg : Nat} {st : MachineState}
    {Q : MachineState → Prop} (hj : JtOk m) (hA : C408 GR k m s ca cb cc kn tg st)
    (hc : ∀ st', C413 GR k m s ca cb cc kn tg st' → Eventually stepX Q st') : Eventually stepX Q st := by
  have hB := hA.bk
  have bd := hB.bd
  have hs := bd.stk
  have hF8 := f8_map hs bd
  let E := Env.ofMachine st.data [(F8 m, 1752)] (fun _ => 0) (Host.addrOf (k + 413)).toBitVec
  have hwf : E.WF := by env_with [hF8] []
  have hrsp8 : st.data.regs.get64 .rsp = F8 m + BitVec.ofNat 64 8 := bd.rsp.trans (f8_add hs).symm
  have hm : Match E SF st.data := by
    match_with using [SF] [hrsp8] []
  walk_open hp wB9 hwf hA.pc hm [] [] as st1 hm1 hc1 hpc1
  ok_split wB9_f0 with g1 g2 g3 g4 g5 g6 g7 g8
  have hf1 := frR hm1 hwf g3 (r := 0) rfl (by decide)
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hscr : SameOutside st.data.dmem st1.data.dmem (Scr m) := hf1.mono fun q hq => scr_of8 hs (by decide) hq
  have hrsp1 : rspOf st1.data = F8 m := (reg_of hm1 g1).trans (ptr0 rfl)
  have aT : Agree m.dmem st1.data.dmem mulT 16 := agree_tab bd hscr hj.mul hj.mulNw hj.mulW hj.mulG
  have e3 := f8_nat hs
  have e2 := wn_nat hs
  have hsp := hs.sp
  have hcs : cStk = 4096 := rfl
  have hFn := hF8.2
  unfold NoWrap at hFn
  have hPre : FieldMul.Pre st1.data := by
    refine ⟨fun i hi => (show (st1.data.dmem.get? (mulT + BitVec.ofNat 64 i)).isSome = true by
      rw [aT i hi]; exact hj.mul i hi), hj.mulNw, hj.mulAl, ?_, ?_, ?_⟩
    · rw [hrsp1]
      exact (hF8.1.mono (by decide)).of_kept hk1
    · rw [hrsp1]
      unfold NoWrap
      omega_only [hFn]
    · rw [hrsp1]
      exact ExecScalarsFetch.apart_sub hj.mulW (Nat.le_refl _) (Nat.le_refl _) (by omega_only [e3, e2, hsp, hcs])
        (by unfold nWn; omega_only [e3, e2, hsp, hcs])
  refine call_leaf hpc1 hfm hPre fun st2 hpc2 hsp2 hq => hc st2 ?_
  obtain ⟨hrax2, hrdx2, hd2, hcs2, -, hdf2⟩ := hq
  have hrsp2 : rspOf st2.data = Fr m := hsp2.trans (by rw [hrsp1]; exact f8_add hs)
  have hk3 : ∀ q ∈ [Reg64.r12, .r14, .r15], reg st1.data q = reg st.data q := fun q hq =>
    reg_of hm1 (beq_iff_eq.mp (List.all_eq_true.mp g8 q hq))
  have b2 := bk_ret hB (lim := [(0, 0, 8)]) (by decide) (by decide) hf1 hk1 (X := fun _ => False)
    (fun q _ => by rw [hd2]) (fun q h => by rw [hd2]; exact h) (fun _ h => h.elim) (fun _ _ _ _ _ _ h => h)
    (hdf2.trans hm1.df) hrsp2 fun q hq => (hcs2 q (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with h | h | h <;> rw [h] <;> rfl)).trans
      (hk3 q hq)
  have hg : word128 st1.data.dmem FieldMul.tableAddr = gSpillW := by
    rw [← hj.mulB]
    show word st1.data.dmem (mulT + BitVec.ofNat 64 8) ++ word st1.data.dmem mulT =
      word m.dmem (mulT + BitVec.ofNat 64 8) ++ word m.dmem mulT
    have h8 := (aT.sub (o := 8) (k := 8) (by decide)).wd (by decide)
    unfold at' at h8
    rw [aT.wd (by decide), h8]
  have hab : FieldMul.prod st1.data = mulF128 gSpillW (pair (s.mem.get cc).2 (s.mem.get cc).1)
      (pair (F128Inv.invF128 kn.1 kn.2).2 (F128Inv.invF128 kn.1 kn.2).1) := by
    unfold FieldMul.prod FieldMul.a FieldMul.b
    rw [hg, reg, reg, reg, reg, reg_of hm1 g4, reg_of hm1 g5, reg_of hm1 g6, reg_of hm1 g7]
    show mulF128 gSpillW (pair (st.data.regs.get64 .rbp) (st.data.regs.get64 .r13))
      (pair (st.data.regs.get64 .rdx) (st.data.regs.get64 .rax)) = _
    have e1 : st.data.regs.get64 .rax = _ := hA.rax
    have e2 : st.data.regs.get64 .rbp = _ := hA.rbp
    have e3 : st.data.regs.get64 .rdx = _ := hA.rdx
    have e4 : st.data.regs.get64 .r13 = _ := hA.r13
    rw [e1, e2, e3, e4]
  refine ⟨hpc2, b2, ?_, ?_, ?_, hA.hbs, hA.tg28⟩
  · exact hrax2.trans (by rw [hab]; rfl)
  · exact hrdx2.trans (by rw [hab]; rfl)
  · rw [← hA.w436]
    unfold u32
    rw [hd2]
    exact congrArg BitVec.toNat (wordN_congr fun i hi =>
      walk_agree hs hf1 (o := 436) (n := 4) (by decide) (by decide) i hi)

end

end X86.Pilot.ExecScalarsBack
