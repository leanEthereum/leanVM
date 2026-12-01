module

public import X86.Pilot.DotRowsTask
public import X86.Cfg.SpecWXmulXAtF128

/-!
# `dot_rows`' pool task (`New_call_20`), every step's writes confined: the entry, `try_map`, the row head

`Wt m`, what `Post` frames: the range's slots and the frame below the return address. Each walk writes the frame
(`covG`), the store also row `i`'s slot (`covOut`); `try_map`'s window is in the frame.
-/

namespace X86.Pilot.DotRowsTask

open X86.Sym X86.Code.F.New_call_69122d05
open X86.Pilot.ReduceMap (red64)
open X86.Pilot.XmulXAtF128 (tmL pL pL_lane0 pL_lane1)

@[expose] public section

theorem wA_w : allWithin (run code jumps [24] 0 SA) [(0, 0, 200)] = true := by decide +kernel
theorem wO_w : allWithin (run code jumps [47] 24 SO) [(0, 0, 200)] = true := by decide +kernel
theorem wI_w : allWithin (run code jumps [47] 47 SI) [(0, 0, 200)] = true := by decide +kernel
theorem wR_w : allWithin (run code jumps [24] 89 SR) [(1, 0, 16)] = true := by decide +kernel

section
variable [XHostV]

/-- What every step may write: the range's slots, the frame below the return address. -/
abbrev Wt (m : MachineData) : BitVec 64 → Prop := fun p => InRange (outR m) (oN m) p ∨ InRange (G m) 200 p

omit [XHostV] in
theorem covG {m : MachineData} (hpre : Pre m) :
    ∀ q : BitVec 64, (G m).toNat + 0 ≤ q.toNat → q.toNat < (G m).toNat + 200 → Wt m q := by
  have k0 := hpre.kNw
  unfold NoWrap at k0
  exact fun q h1 h2 => .inr (inRange_of_nat (by omega) (by omega) h2)

omit [XHostV] in
theorem covOut {m : MachineData} (hpre : Pre m) {i : Nat} (h1 : sOf m ≤ i) (h2 : i < eOf m) :
    ∀ q : BitVec 64, (outAt m i).toNat + 0 ≤ q.toNat → q.toNat < (outAt m i).toNat + 16 → Wt m q := by
  have o0 := hpre.oNw
  unfold NoWrap oN at o0
  have hn : (outAt m i).toNat = (outR m).toNat + 16 * (i - sOf m) := by
    rw [outAt_eq h1, toNat_add_ofNat _ _ (by omega)]
  refine fun q hq1 hq2 => .inl ?_
  unfold oN
  exact inRange_of_nat o0 (by omega) (by omega)

theorem entryW {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) :
    Eventually (wstep (Wt m)) (fun st => Ret m st ∨ OHead k m (sOf m) st) ⟨m, Host.addrOf k⟩ := by
  have k0 := hpre.kNw
  unfold NoWrap at k0
  let E := Env.ofMachine m [(G m, 208), (clOf m, 40)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hpre.kMap, hpre.kNw⟩, ⟨hpre.cMap, hpre.cNw⟩, trivial⟩ (by simp [E, hpre.kc])
  have hm : Match E SA m :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨((eval_ptr rfl 200).trans (g_add m)).symm,
      ((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm, trivial⟩ trivial trivial trivial
  have hl1 : ∀ o, o + 8 ≤ 40 → E.load 1 o 8 = word m.dmem (clOf m + BitVec.ofNat 64 o) := fun o ho =>
    load_eq (r := 1) rfl hpre.cMap ho
  have hok := wA_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hsp0, hcs0⟩, hww0⟩, hr0⟩, hrg⟩, hmi⟩, hpush⟩, hww1⟩, hr1⟩ := hok
  simp only [regsAre, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq] at hrg
  obtain ⟨hsi, hsp1, h12, h13, h14⟩ := hrg
  simp only [memIs, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq] at hmi
  obtain ⟨m48, m56, m64, m72, m80, m88⟩ := hmi
  have hcond : ∀ b : Bool, (SBool.not (SBool.cmp .ult .W64 (.reg .rsi) (.reg .rdx))).eval E = b →
      (b = true ↔ eOf m ≤ sOf m) := by
    intro b hb
    simp only [SBool.eval, CmpOp.apply, low_W64, BitVec.ult] at hb
    rw [← hb]
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_lt]
    rfl
  refine walk_thenW hp wA hwf (by walk_ret)
    (allWithin_box (r := 0) (lo := 0) (hi := 200) wA wA_w rfl (by decide) (covG hpre)) rfl hm
      ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_),
    fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr ?_), trivial⟩
  · have hes := (hcond _ hc.1).mp rfl
    have hf := hm'.sameOutside_range hwf hww0 (r := 0) (sz := 208) (lo := 88) (hi := 200) rfl
      (hpre.kNw.mono (by decide)) (by decide)
    refine ⟨?_, ?_, fun i h1 h2 => absurd h2 (by omega), hf.mono fun p h => .inr (h.widen (by decide)
      (hpre.kNw.mono (by decide)) (by decide)), hm'.calleeSaved hcs0, hm'.kept hwf, hm'.df⟩
    · rw [hpc', show (Sym.load 0 200 8).eval E = E.load 0 200 8 from rfl,
        load_eq (r := 0) rfl hpre.kMap (by decide), g_add]
      rfl
    · rw [show rspOf st'.data = _ from hm'.regs .rsp _ hsp0]
      refine (eval_ptr (env := E) (sz := 208) rfl 208).trans ?_
      rw [← g_add m, BitVec.add_assoc, ← BitVec.ofNat_add]
  · have hlt : sOf m < eOf m := by
      have := hcond _ hc.1
      simp only [Bool.false_eq_true, false_iff, Nat.not_le] at this
      exact this
    have hw0 : ∀ o, o + 8 ≤ 208 → word st'.data.dmem (G m + BitVec.ofNat 64 o) = (loadSym wA.S1.mem 0 o 8).eval E :=
      fun o ho => hm'.word hwf (r := 0) (sz := 208) (by rw [hr1]; rfl) rfl ho
    have hf := hm'.sameOutside_range hwf hww1 (r := 0) (sz := 208) (lo := 48) (hi := 200) rfl
      (hpre.kNw.mono (by decide)) (by decide)
    refine ⟨hpc', Nat.le_refl _, hlt, (hm'.regs .r14 _ h14).trans (BitVec.eq_of_toNat_eq (by
        rw [BitVec.toNat_ofNat]; exact (Nat.mod_eq_of_lt (m.regs.get64 .rsi).isLt).symm)),
      (hm'.regs .rsi _ hsi).trans (hl1 24 (by decide)), (hm'.regs .r12 _ h12).trans (eval_ptr rfl 96),
      (hm'.regs .r13 _ h13).trans (eval_ptr rfl 32), (hm'.regs .rsp _ hsp1).trans (eval_ptr rfl 32),
      ⟨?_, ?_, ?_, ?_, ?_, ?_, fun p hp => ?_, ?_, hm'.kept hwf, hm'.df⟩,
      ⟨fun t h1 h2 => absurd h2 (by omega), hf.mono fun p h => .inr (h.widen (by decide)
        (hpre.kNw.mono (by decide)) (by decide))⟩⟩
    · rw [hw0 48 (by decide), m48]; exact (hl1 0 (by decide)).trans (by rw [BitVec.add_zero]; rfl)
    · rw [hw0 56 (by decide), m56]; exact hl1 24 (by decide)
    · rw [hw0 64 (by decide), m64]; exact hl1 32 (by decide)
    · rw [hw0 72 (by decide), m72]; exact hl1 16 (by decide)
    · rw [hw0 80 (by decide), m80]; exact hl1 8 (by decide)
    · rw [hw0 88 (by decide), m88]; rfl
    · have hb : p.2 + 8 ≤ 208 := by
        simp only [pushL, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      rw [hw0 _ hb, beq_iff_eq.mp (List.all_eq_true.mp hpush p hp)]
      rfl
    · rw [hf.word fun j hj => by range_omega, g_add]
      rfl

/-! ## Frames of walks in the frame region -/

/-- **`try_map`**: the two limbs reduced into the frame at RSP. -/
theorem callStepW {k : Nat} (htm : SpecW (Labels.label tmL) ReduceMap.Pre ReduceMap.Wt ReduceMap.Post) {m : MachineData}
    (hpre : Pre m) {i : Nat} (st : MachineState) (hA : AtCall k m i st) : Eventually (wstep (Wt m)) (A89 k m i) st := by
  obtain ⟨hg, -⟩ := g_nat hpre
  have k0 := hpre.kNw
  unfold NoWrap at k0
  have hk : Kept m.dmem st.data.dmem := hA.fix.kept
  have hz : ReduceMap.zOf st.data = G m + BitVec.ofNat 64 8 := by
    unfold ReduceMap.zOf
    rw [hA.rsp]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have hpreR : ReduceMap.Pre st.data := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      try simp only [ReduceMap.outOf, ReduceMap.inOf, hA.rdi, hA.rsi, hz]
    · exact (hpre.kMap.shift (by decide)).of_kept hk
    · exact hpre.kNw.shift (by decide) (by decide)
    · exact (hpre.kMap.shift (by decide)).of_kept hk
    · exact hpre.kNw.shift (by decide) (by decide)
    · rw [hA.rsp, toNat_add_ofNat _ _ (by omega)]; omega
    · exact (hpre.kMap.shift (by decide)).of_kept hk
    · exact hpre.kNw.shift (by decide) (by decide)
    · unfold Apart; rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]; omega
    · unfold Apart; rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]; omega
    · unfold Apart; rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]; omega
  refine call_leafW (env := Env.ofMachine st.data [] (fun _ => 0) 0) (k := k) (i := 89) ⟨hA.pc, hA.ret⟩ htm hpreR
    (fun q h => .inr (by
      rcases h with h | h
      · simp only [ReduceMap.outOf, hA.rdi] at h
        exact h.widen (by decide) (hpre.kNw.mono (by decide)) (by decide)
      · rw [hz] at h
        exact h.widen (by decide) (hpre.kNw.mono (by decide)) (by decide)))
    fun st2 hpc2 hsp2 hQ => .done _ ?_
  obtain ⟨hout, hf, hsv⟩ := hQ
  simp only [ReduceMap.outOf, ReduceMap.inOf, hA.rdi, hA.rsi, hz] at hout hf
  have ho0 := hout 0 (by decide)
  have ho1 := hout 1 (by decide)
  simp only [Nat.mul_zero, Nat.zero_add, Nat.mul_one, BitVec.add_zero, BitVec.add_assoc, ← BitVec.ofNat_add,
    Nat.reduceAdd] at ho0 ho1
  rw [hA.w96, hA.w104] at ho0
  rw [hA.w112, hA.w120] at ho1
  have hR : ∀ q, (InRange (G m + BitVec.ofNat 64 32) 16 q ∨ InRange (G m + BitVec.ofNat 64 8) 16 q) →
      InRange (G m) 200 q := fun q h => by
    rcases h with h | h
    · exact h.widen (by decide) (hpre.kNw.mono (by decide)) (by decide)
    · exact h.widen (by decide) (hpre.kNw.mono (by decide)) (by decide)
  refine ⟨hpc2, hA.ge, hA.lt, ho0, ho1, (hsv.1 .rbx rfl).trans hA.rbx, (hsv.1 .r14 rfl).trans hA.r14,
    (hsv.1 .r12 rfl).trans hA.r12, (hsv.1 .r13 rfl).trans hA.r13,
    hsp2.trans (by rw [hA.rsp, BitVec.add_assoc, ← BitVec.ofNat_add]),
    fix_of hA.fix hf (fun o ho j hj => by rintro (h | h) <;> revert h <;> range_omega) hsv.2.1 hsv.2.2,
    prog_of hpre hA.prog (Nat.le_of_lt hA.lt) hf hR⟩

/-! ## The row head -/

/-- **The row head**: the bounds checks, then the products' head, or for an empty dot `try_map`. -/
theorem oturnW {k : Nat} (hp : Placed code k) (htm : SpecW (Labels.label tmL) ReduceMap.Pre ReduceMap.Wt ReduceMap.Post)
    {m : MachineData} (hpre : Pre m) {i : Nat} (st : MachineState) (hH : OHead k m i st) :
    Eventually (wstep (Wt m)) (fun st' => IHead k m i 0 st' ∨ A89 k m i st') st := by
  obtain ⟨hg, hal⟩ := g_nat hpre
  have k0 := hpre.kNw
  unfold NoWrap at k0
  have hk := hH.fix.kept
  have hge := hH.ge
  have hlt := hH.lt
  have hb := hpre.bnd i hge hlt
  have hrl : (rlenOf m).toNat < 2 ^ 64 := (rlenOf m).isLt
  have hle : i ≤ eOf m := Nat.le_of_lt hlt
  let E := Env.ofMachine st.data [(G m, 208), (wpOf m, 8), (hdrOf m, 16)] (fun _ => 0) (Host.addrOf (k + 89)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨hpre.kMap.of_kept hk, hpre.kNw⟩, ⟨hpre.pMap.of_kept hk, hpre.pNw⟩,
    ⟨hpre.hMap.of_kept hk, hpre.hNw⟩, trivial⟩ (by simp [E, hpre.kp, hpre.kh, hpre.ph])
  have hl0 : ∀ o, o + 8 ≤ 208 → (Sym.load 0 o 8).eval E = word st.data.dmem (G m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 0) rfl (hpre.kMap.of_kept hk) ho
  have hW : (Sym.load 1 0 8).eval E = wOf m := by
    show E.load 1 0 8 = _
    rw [load_eq (r := 1) rfl (hpre.pMap.of_kept hk) (by decide), rdw hpre hle hH.prog.frame hpre.op hpre.kp hpre.pNw
      (by decide), BitVec.add_zero]
    rfl
  have hWp : (Sym.load 2 0 8).eval E = wtpOf m := by
    show E.load 2 0 8 = _
    rw [load_eq (r := 2) rfl (hpre.hMap.of_kept hk) (by decide), rdw hpre hle hH.prog.frame hpre.oh hpre.kh hpre.hNw
      (by decide), BitVec.add_zero]
    rfl
  have hWl : (Sym.load 2 8 8).eval E = wlOf m := by
    show E.load 2 8 8 = _
    rw [load_eq (r := 2) rfl (hpre.hMap.of_kept hk) (by decide), rdw hpre hle hH.prog.frame hpre.oh hpre.kh hpre.hNw
      (by decide)]
    rfl
  have hn := nS_eval hW hWl
  have hm : Match E SO st.data := by
    have h0 : Match E (init [208, 8, 16] [(.rsp, .ptr 0 32), (.rsi, .load 0 56 8), (.r12, .ptr 0 96),
        (.r13, .ptr 0 32)]) st.data :=
      match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨hH.rsp.trans (eval_ptr rfl 32).symm,
        hH.rsi.trans ((hl0 56 (by decide)).trans hH.fix.s56).symm, hH.r12.trans (eval_ptr rfl 96).symm,
        hH.r13.trans (eval_ptr rfl 32).symm, trivial⟩ trivial trivial trivial
    refine (h0.withAlias ?_).withAlias ?_
    · rw [hl0 72 (by decide), hH.fix.s72, Env.base_eq (b := wpOf m) (n := 8) rfl]
      exact (BitVec.add_zero _).symm
    · rw [hl0 56 (by decide), hH.fix.s56, Env.base_eq (b := hdrOf m) (n := 16) rfl]
      exact (BitVec.add_zero _).symm
  have hWi : (BinOp.apply .mul .W64 (wOf m) (BitVec.ofNat 64 i)).toNat = (wOf m).toNat * i := bv_mul_nat (by omega)
  have hi14 : (Sym.reg .r14).eval E = BitVec.ofNat 64 i := hH.r14
  have hrl' : (Sym.load 0 80 8).eval E = rlenOf m := (hl0 80 (by decide)).trans hH.fix.s80
  have hok := wO_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨hrg2, hmi2⟩, hww2⟩, hr2⟩, hrg3⟩, hm3⟩ := hok
  simp only [regsAre, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq] at hrg2 hrg3
  simp only [memIs, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq] at hmi2
  obtain ⟨si2, di2, sp2, bx2, r142, r122, r132⟩ := hrg2
  obtain ⟨m96, m104, m112, m120⟩ := hmi2
  obtain ⟨ax3, cx3, si3, di3, dx3, r83, r93, r103, sp3, r123, r133, r143⟩ := hrg3
  have hn0 : ∀ b : Bool, (SBool.cmp .eq .W64 (.bin .and .W64 nS nS) (.lit 0)).eval E = b → (b = true ↔ nOf m = 0) := by
    intro b hb
    simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval, BinOp.apply, ext_W64, BitVec.and_self] at hb
    rw [← hb, beq_iff_eq, show nS.eval E = _ from hn]
    have hn64 : nOf m < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.min_le_left _ _) (wOf m).isLt
    constructor
    · intro h
      have := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn64] at this
      exact this
    · intro h; rw [h]
  refine walk_thenW hp wO hwf (by walk_ret)
    (allWithin_box (r := 0) (lo := 0) (hi := 200) wO wO_w rfl (by decide) (covG hpre)) hH.pc hm
      ⟨fun _ ⟨_, hc, _⟩ => ?_, fun _ ⟨_, hc, _⟩ => ?_,
    fun st1 ⟨hm1, hc, hpc1⟩ => ?_, fun st1 ⟨hm1, hc, hpc1⟩ => .done _ (.inl ?_), trivial⟩
  · exfalso
    have h : (SBool.cmp .ult .W64 (.load 0 80 8) (.bin .mul .W64 (.load 1 0 8) (.reg .r14))).eval E = true := hc.1
    simp only [SBool.eval, CmpOp.apply, low_W64, BitVec.ult, decide_eq_true_eq] at h
    rw [hrl', show (Sym.bin .mul .W64 (.load 1 0 8) (.reg .r14)).eval E = BinOp.apply .mul .W64
      ((Sym.load 1 0 8).eval E) ((Sym.reg .r14).eval E) from rfl, hW, hi14, hWi] at h
    omega
  · exfalso
    have h : ((SBool.cmp .ult .W64 (.load 1 0 8) (.bin .sub .W64 (.load 0 80 8) (.bin .mul .W64 (.load 1 0 8)
        (.reg .r14)))).not.and (SBool.cmp .eq .W64 (.load 1 0 8) (.bin .sub .W64 (.load 0 80 8) (.bin .mul .W64
        (.load 1 0 8) (.reg .r14)))).not).eval E = true := hc.1
    simp only [SBool.eval, CmpOp.apply, low_W64, BitVec.ult, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, beq_eq_false_iff_ne] at h
    rw [show (Sym.bin .sub .W64 (.load 0 80 8) (.bin .mul .W64 (.load 1 0 8) (.reg .r14))).eval E =
      BinOp.apply .sub .W64 (rlenOf m) (BinOp.apply .mul .W64 (wOf m) (BitVec.ofNat 64 i)) by
      rw [← hrl', ← hW, ← hi14]; rfl, hW] at h
    obtain ⟨h1, h2⟩ := h
    have e : (BinOp.apply .sub .W64 (rlenOf m) (BinOp.apply .mul .W64 (wOf m) (BitVec.ofNat 64 i))).toNat =
        (rlenOf m).toNat - (wOf m).toNat * i := by
      have hm' : BinOp.apply .mul .W64 (wOf m) (BitVec.ofNat 64 i) = wOf m * BitVec.ofNat 64 i := by
        simp only [BinOp.apply, low_W64, ext_W64]
      have hle' : (wOf m * BitVec.ofNat 64 i).toNat ≤ (rlenOf m).toNat := by rw [← hm', hWi]; omega
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr hle'), ← hm', hWi]
    rw [e] at h1
    exact h2 (BitVec.eq_of_toNat_eq (by rw [e]; omega))
  · -- An empty dot: `try_map` of zeros.
    have h0 := (hn0 _ hc.1).mp rfl
    simp only [Stop.Ok] at hpc1
    have hw1 : ∀ o, o + 8 ≤ 208 → word st1.data.dmem (G m + BitVec.ofNat 64 o) = (loadSym wO.S2.mem 0 o 8).eval E :=
      fun o ho => hm1.word hwf (r := 0) (sz := 208) (by rw [hr2]; rfl) rfl ho
    have hf := hm1.sameOutside_within hwf hww2
    refine Eventually.monoW
      (callStepW htm hpre st1 ⟨hpc1.1, hpc1.2, hge, hlt, (hm1.regs .rdi _ di2).trans (eval_ptr rfl 32),
      (hm1.regs .rsi _ si2).trans (eval_ptr rfl 96), (hm1.regs .rsp _ sp2).trans (eval_ptr rfl 24),
      by rw [hw1 96 (by decide), m96, h0]; rfl, by rw [hw1 104 (by decide), m104, h0]; rfl,
      by rw [hw1 112 (by decide), m112, h0]; rfl, by rw [hw1 120 (by decide), m120, h0]; rfl,
      by rw [hm1.regs .rbx _ bx2]; show BinOp.apply .add .W64 (st.data.regs.get64 .r14) (BitVec.ofNat 64 1) = _
         rw [hH.r14]; simp only [BinOp.apply, low_W64, ext_W64]; rfl,
      by rw [hm1.regs .r14 _ r142]; show BinOp.apply .shl .W64 (st.data.regs.get64 .r14) (BitVec.ofNat 64 4) = _
         rw [hH.r14]; simp only [BinOp.apply, low_W64, ext_W64]; rfl,
      (hm1.regs .r12 _ r122).trans (eval_ptr rfl 96), (hm1.regs .r13 _ r132).trans (eval_ptr rfl 32),
      fix_of hH.fix hf (notW (by decide) rfl hpre.kNw) (hm1.kept hwf) hm1.df,
      prog_of hpre hH.prog hle hf (inG (by decide) rfl hpre.kNw)⟩) fun _ h => .inr h
  · -- The products' head.
    have hnz : nOf m ≠ 0 := fun h => absurd ((hn0 _ hc.1).mpr h) (by decide)
    have hd : st1.data.dmem = st.data.dmem := Match.dmem_eq hm1 hwf hm3
    have hk1 : Kept m.dmem st1.data.dmem := hd ▸ hk
    refine ⟨hpc1, hge, hlt, by omega, ?_, (hm1.regs .r9 _ r93).trans hWp, (hm1.regs .r10 _ r103).trans rfl,
      (hm1.regs .rdx _ dx3).trans hn, (hm1.regs .rsi _ si3).trans rfl, (hm1.regs .rdi _ di3).trans rfl,
      (hm1.regs .rax _ ax3).trans rfl, (hm1.regs .rcx _ cx3).trans rfl, (hm1.regs .r14 _ r143).trans hH.r14,
      (hm1.regs .r12 _ r123).trans (eval_ptr rfl 96), (hm1.regs .r13 _ r133).trans (eval_ptr rfl 32),
      (hm1.regs .rsp _ sp3).trans (eval_ptr rfl 32), ?_, ?_⟩
    · rw [hm1.regs .r8 _ r83]
      show BinOp.apply .add .W64 ((Sym.load 0 48 8).eval E) (BinOp.apply .mul .W64 (BinOp.apply .mul .W64
        ((Sym.load 1 0 8).eval E) (st.data.regs.get64 .r14)) (BitVec.ofNat 64 8)) = _
      rw [hl0 48 (by decide), hH.fix.s48, hW, hH.r14]
      have hr0 := hpre.rNw
      unfold NoWrap at hr0
      apply BitVec.eq_of_toNat_eq
      rw [show BinOp.apply .add .W64 (rowsOf m) (BinOp.apply .mul .W64 (BinOp.apply .mul .W64 (wOf m)
          (BitVec.ofNat 64 i)) (BitVec.ofNat 64 8)) = rowsOf m + BinOp.apply .mul .W64 (wOf m) (BitVec.ofNat 64 i) *
          BitVec.ofNat 64 8 by simp only [BinOp.apply, low_W64, ext_W64],
        BitVec.toNat_add, BitVec.toNat_mul, hWi, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      omega
    · exact ⟨hd ▸ hH.fix.s48, hd ▸ hH.fix.s56, hd ▸ hH.fix.s64, hd ▸ hH.fix.s72, hd ▸ hH.fix.s80, hd ▸ hH.fix.s88,
        fun p hp => hd ▸ hH.fix.push p hp, hd ▸ hH.fix.retS, hk1, hm1.df.trans hH.fix.df⟩
    · exact hd ▸ hH.prog

/-! ## A product turn -/

end

end

end X86.Pilot.DotRowsTask
