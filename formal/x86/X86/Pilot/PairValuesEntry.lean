module

public import X86.Pilot.PairValuesEntryDefs

/-!
# `keccak_gkr::table::pair_values` (`Table_pair_values`): the pushes and `Table`'s checks (0 to 36, 176 or 261)

`e0`: the pushes, to 10. `e10`: the tag; `Table`'s two slice checks (traps, refuted from `TabPre.bound`); fewer rows
than `BITS`, zero values, to the tail; else `Table`'s first turn (176), the chunks `rows.len / 1600` by a magic
multiplication (`nch_eval`); `Witness` to 36.
-/

namespace X86.Pilot.PairValuesEntry

open X86.Sym X86.Code.F.Table_pair_values X86.Pilot.PairValuesModel X86.Pilot.PairValuesDefs
open X86.Pilot.PairValuesWalks X86.Pilot.PairValuesExit X86.Pilot.PairValuesKit X86.Pilot.PairValuesEntryDefs

@[expose] public section

theorem nch_eval [Labels] (E : Env) :
    nchS.eval E = BitVec.ofNat 64 ((E.regs .r9).toNat / 1600) := by
  have hx := (E.regs .r9).isLt
  simp only [nchS, Sym.eval, BinOp.apply, low_W64, ext_W64, BitVec.unsigned, Width.bits, Int.shiftRight_eq_div_pow,
    show shiftCount .W64 (BitVec.ofNat 64 6) = 6 from rfl]
  rw [show (737869762948382065#64).toNat = 737869762948382065 from rfl,
    show ∀ y : BitVec 64, y.ushiftRight 6 = y >>> 6 from fun _ => rfl, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow, ← Int.natCast_mul, ← Int.natCast_ediv, BitVec.ofInt_natCast]
  congr 1
  omega

section
variable [XHost]

theorem e0 {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) :
    Eventually (stepX) (At10 k m) ⟨m, Host.addrOf k⟩ := by
  obtain ⟨hmS, hnS⟩ := sa_part hpre
  let E := Env.ofMachine m [(SA m, 56)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hmS, hnS⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E S0 m :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨(sa_add m).symm.trans (eval_ptr rfl 48).symm, trivial⟩ trivial trivial
      trivial
  ok_split w0_ok with hsp hbp hkp hww hrg hsv
  refine walk_then hp w0 hwf (by walk_ret) rfl hm ⟨fun st' ⟨hm', _, hpc'⟩ => .done _ ?_, trivial⟩
  have hrg0 : w0.S0.regions[0]? = some 56 := by rw [hrg]; rfl
  refine ⟨hpc', ?_, ⟨(X86.Cfg.reg_of hm' hbp).trans (eval_ptr rfl 40), fun i hi => ?_, hm'.df, hm'.kept hwf⟩, ?_,
    fun r hr => X86.Cfg.reg_all hm' hkp hr⟩
  · refine (X86.Cfg.reg_of hm' hsp).trans ?_
    show BinOp.apply .sub .W64 (BinOp.apply .and .W64 ((Sym.ptr 0 0).eval E) (BitVec.ofNat 64 18446744073709551584))
      (BitVec.ofNat 64 4064) = _
    have h0 : (Sym.ptr 0 0).eval E = SA m + BitVec.ofNat 64 0 := eval_ptr (r := 0) rfl 0
    rw [h0]
    simp only [BinOp.apply, low_W64, ext_W64]
    exact rsp10 hpre
  · rw [hm'.word hwf (r := 0) (sz := 56) hrg0 rfl (by omega),
      beq_iff_eq.mp (List.all_eq_true.mp hsv i (List.mem_range.mpr hi))]
    rfl
  · have h := hm'.sameOutside_range hwf hww (r := 0) (sz := 56) (lo := 0) (hi := 48) rfl
      (by unfold NoWrap at hnS ⊢; omega) (by decide)
    simp only [BitVec.add_zero, Nat.sub_zero] at h
    exact h

end

section
variable [XHost]

/-- The frame at a leaf of `w10`. -/
theorem base10 {k : Nat} {m : MachineData} (hpre : Pre m) {st st' : MachineState} (hA : At10 k m st)
    (hw : SameOutside st.data.dmem st'.data.dmem (Wl m)) (hrsp : rspOf st'.data = FB m)
    (hrbp : st'.data.regs.get64 .rbp = st.data.regs.get64 .rbp) (hk : Kept st.data.dmem st'.data.dmem)
    (hdf : st'.data.df = st.data.df) (h0 : fwd m st'.data.dmem 0 = m.regs.get64 .r8)
    (h32 : fwd m st'.data.dmem 32 = m.regs.get64 .r9) : Base m st' :=
  ⟨hrsp, Fix.step hpre hA.fix (hw.mono fun _ h => .inl h) hrbp hk hdf,
    (hA.frame.trans (hw.mono fun _ h => .inl h)).mono fun _ h => h.elim (sa_wr hpre) (wf_wr hpre), h0, h32⟩

/-- `Table`'s numbers: the table's length and pointer, `6400 p`, `2 rows`, the slice checks' difference. -/
theorem tabNums {m : MachineData} (hpre : Pre m) (ht : IsTab m) :
    6400 * pN m + 2 * rowsN m ≤ tblN m ∧ tblN m < 2 ^ 64 ∧
      (m.regs.get64 .rcx * BitVec.ofNat 64 6400).toNat = 6400 * pN m ∧
      (m.regs.get64 .r9 + m.regs.get64 .r9).toNat = 2 * rowsN m ∧
      (sw m 16 - m.regs.get64 .rcx * BitVec.ofNat 64 6400).toNat = tblN m - 6400 * pN m := by
  have hb := (hpre.tab ht).bound
  have hl : tblN m < 2 ^ 64 := (sw m 16).isLt
  have h1 : (m.regs.get64 .rcx * BitVec.ofNat 64 6400).toNat = 6400 * pN m := by
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat]
    simp only [Width.bits]
    unfold pN at hb ⊢
    rw [show 6400 % 2 ^ 64 = 6400 from rfl, Nat.mod_eq_of_lt (by omega), Nat.mul_comm]
  refine ⟨hb, hl, h1, ?_, ?_⟩
  · rw [BitVec.toNat_add]
    simp only [Width.bits]
    unfold rowsN at hb ⊢
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [h1]; unfold tblN at hb; omega)), h1]
    rfl

theorem e10 {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) (st : MachineState)
    (hA : At10 k m st) :
    Eventually (stepX) (fun st' => C261 k m st' ∨ C176 k m 0 0 st' ∨ At36 k m st') st := by
  have hk := hA.fix.kept
  have hfr0 : SameOutside m.dmem st.data.dmem (Wr m) := hA.frame.mono fun _ h => sa_wr hpre h
  obtain ⟨m0, n0⟩ := f0_map hpre hk
  obtain ⟨m1, n1⟩ := hpre.src.part0 hk (n' := 48) (by decide) (by decide)
  let E := Env.ofMachine st.data [(F0 m, 5664), (srcP m, 48)] (fun _ => 0) 0
  have hwf : E.WF :=
    Env.wf_of ⟨⟨m0, n0⟩, ⟨m1, n1⟩, trivial⟩
      (List.pairwise_pair.mpr (hpre.src.f0 hpre (n' := 48) (by decide)))
  have hm0 : Match E (init [5664, 48] [(.rsp, .ptr 0 1600)]) st.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hA.rsp.trans (eval_ptr rfl 1600).symm, trivial⟩ trivial trivial trivial
  have hm : Match E S10 st.data := by
    refine (hm0.withAlign ?_).withAlias ?_
    · rw [Env.base_eq (b := F0 m) (n := 5664) rfl]
      exact f0_al hpre
    · show st.data.regs.get64 .rdx = E.base 1 + BitVec.ofInt 64 0
      rw [Env.base_eq (b := srcP m) (n := 48) rfl, hA.regs .rdx (by simp)]
      exact (BitVec.add_zero _).symm
  have htag : (SBool.not (.cmp .eq .W32 (.load 1 0 4) (.lit 1))).eval E = !decide (IsTab m) :=
    tag_eval hpre rfl hk hfr0
  have hreg : ∀ r ∈ [Reg64.rdi, .rsi, .rdx, .rcx, .r8, .r9], E.regs r = m.regs.get64 r := hA.regs
  have hL : ∀ o, o + 8 ≤ 48 → E.load 1 o 8 = sw m o := fun o ho =>
    (load_eq (r := 1) rfl m1 ho).trans (X86.Pilot.PairValuesCongr.word_keepW hfr0 hpre hpre.src (by omega))
  have h9 : ((Sym.reg .r9).eval E).toNat = rowsN m := by
    show (E.regs .r9).toNat = _
    rw [hreg .r9 (by simp)]
    rfl
  ok_split w10a_ok with ahsp ahbp ah10 ah14 ahkp ahww ahrg ah32 ah64
  ok_split w10d_ok with dhsp dhbp dhbx dh12 dh13 dh14 dh15 dh10 dhww dhrg dh32 dh64 dh40 dh56 dh72 dh80 dh88
  ok_split w10e_ok with ehsp ehbp eh14 ehww ehrg eh32 eh64 ehv
  refine walk_then hp w10 hwf (by walk_ret) hA.pc hm ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr (.inr ?_)),
    fun st' ⟨_, hc, _⟩ => ?_, fun st' ⟨_, hc, _⟩ => ?_, fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr (.inl ?_)),
    fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_), trivial⟩
  · -- `Witness`
    have hw := f0_same hpre hm' hwf rfl ahww (by decide)
    have hrg0 : w10.S0.regions[0]? = some 5664 := by rw [ahrg]; rfl
    have ht : ¬IsTab m := by
      have h : (SBool.not (.cmp .eq .W32 (.load 1 0 4) (.lit 1))).eval E = _ := hc.1
      rw [htag] at h
      simpa using h
    refine ⟨hpc', base10 hpre hA hw (rsp_fb hm' rfl ahsp) (X86.Cfg.reg_of hm' ahbp) (hm'.kept hwf) hm'.df ?_ ?_, ht,
      fun r hr => (X86.Cfg.reg_all hm' ahkp hr).trans (hA.regs r (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; rcases hr with rfl | rfl | rfl <;> simp)),
      (X86.Cfg.reg_of hm' ah10).trans (hreg .rdx (by simp)), (X86.Cfg.reg_of hm' ah14).trans (hreg .rdi (by simp))⟩
    · rw [fwd_walk hm' hwf rfl hrg0 (by decide), ah32]
      exact hreg .r8 (by simp)
    · rw [fwd_walk hm' hwf rfl hrg0 (by decide), ah64]
      exact hreg .r9 (by simp)
  · -- the table's first check
    have ht : IsTab m := by
      have h : (SBool.not (.cmp .eq .W32 (.load 1 0 4) (.lit 1))).eval E = _ := hc.2.1
      rw [htag] at h
      simpa using h
    obtain ⟨hb, -, h1, -, -⟩ := tabNums hpre ht
    have h : (SBool.cmp .ult .W64 (.load 1 16 8) (.bin .mul .W64 (.reg .rcx) (.lit 6400))).eval E = true := hc.1
    rw [ult_eval] at h
    have h' := of_decide_eq_true h
    have e2 : (Sym.bin .mul .W64 (.reg .rcx) (.lit 6400)).eval E = m.regs.get64 .rcx * BitVec.ofNat 64 6400 := by
      show BinOp.apply .mul .W64 (E.regs .rcx) (BitVec.ofNat 64 6400) = _
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [hreg .rcx (by simp)]
    rw [show (Sym.load 1 16 8).eval E = sw m 16 from hL 16 (by decide), e2, h1] at h'
    unfold tblN at hb
    omega
  · -- the table's second check
    have ht : IsTab m := by
      have h : (SBool.not (.cmp .eq .W32 (.load 1 0 4) (.lit 1))).eval E = _ := hc.2.2.1
      rw [htag] at h
      simpa using h
    obtain ⟨hb, -, -, h2, h3⟩ := tabNums hpre ht
    have h := gt_of hc.1
    have e3 : (Sym.bin .sub .W64 (.load 1 16 8) (.bin .mul .W64 (.reg .rcx) (.lit 6400))).eval E =
        sw m 16 - m.regs.get64 .rcx * BitVec.ofNat 64 6400 := by
      show BinOp.apply .sub .W64 (E.load 1 16 8) (BinOp.apply .mul .W64 (E.regs .rcx) (BitVec.ofNat 64 6400)) = _
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [hreg .rcx (by simp), hL 16 (by decide)]
    have e4 : (Sym.bin .add .W64 (.reg .r9) (.reg .r9)).eval E = m.regs.get64 .r9 + m.regs.get64 .r9 := by
      show BinOp.apply .add .W64 (E.regs .r9) (E.regs .r9) = _
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [hreg .r9 (by simp)]
    rw [e3, e4, h2, h3] at h
    omega
  · -- `Table`'s first turn
    have ht : IsTab m := by
      have h : (SBool.not (.cmp .eq .W32 (.load 1 0 4) (.lit 1))).eval E = _ := hc.2.2.2.1
      rw [htag] at h
      simpa using h
    have hr := gt_of hc.1
    rw [h9, show ((Sym.lit 1599).eval E).toNat = 1599 from rfl] at hr
    have hw := f0_same hpre hm' hwf rfl dhww (by decide)
    have hrg0 : w10.S3.regions[0]? = some 5664 := by rw [dhrg]; rfl
    have fw : ∀ o, 32 + o + 8 ≤ 5664 → fwd m st'.data.dmem o = (loadSym w10.S3.mem 0 (32 + o) 8).eval E :=
      fun o ho => fwd_walk hm' hwf rfl hrg0 ho
    refine ⟨hpc', base10 hpre hA hw (rsp_fb hm' rfl dhsp) (X86.Cfg.reg_of hm' dhbp) (hm'.kept hwf) hm'.df
      ((fw 0 (by decide)).trans (by rw [dh32]; exact hreg .r8 (by simp)))
      ((fw 32 (by decide)).trans (by rw [dh64]; exact hreg .r9 (by simp))),
      ⟨ht, by unfold nch; omega, by decide, (fw 8 (by decide)).trans (by rw [dh40]; exact hreg .rdi (by simp)),
      (fw 24 (by decide)).trans (by rw [dh56]; exact hreg .rsi (by simp)), (fw 40 (by decide)).trans ?_,
      (fw 48 (by decide)).trans (by rw [dh80]; rfl), (fw 56 (by decide)).trans ?_,
      (X86.Cfg.reg_of hm' dh12).trans ((eval_ptr rfl 1536).trans (f0_ptr m 1504)),
      (X86.Cfg.reg_of hm' dhbx).trans ((eval_ptr rfl 448).trans (f0_ptr m 416)), (X86.Cfg.reg_of hm' dh13).trans ?_,
      (X86.Cfg.reg_of hm' dh14).trans ?_, (X86.Cfg.reg_of hm' dh15).trans rfl, fun i hi => absurd hi (by omega)⟩,
      (X86.Cfg.reg_of hm' dh10).trans ?_⟩
    · rw [dh72, nch_eval, hreg .r9 (by simp)]
      rfl
    · rw [dh88]
      show BinOp.apply .add .W64 (BitVec.ofNat 64 32) (E.regs .rdx) = _
      rw [hreg .rdx (by simp)]
      simp only [BinOp.apply, low_W64, ext_W64]
      exact BitVec.add_comm _ _
    · show BinOp.apply .add .W64 (E.regs .r8) (BitVec.ofNat 64 96) = _
      rw [hreg .r8 (by simp)]
      simp only [BinOp.apply, low_W64, ext_W64]
      rfl
    · show BinOp.apply .add .W64 (BitVec.ofNat 64 25696) (BinOp.apply .add .W64 (BinOp.apply .mul .W64
        (E.regs .rcx) (BitVec.ofNat 64 102400)) (E.load 1 8 8)) = _
      rw [hreg .rcx (by simp), hL 8 (by decide)]
      simp only [BinOp.apply, low_W64, ext_W64]
      have hc : m.regs.get64 .rcx = BitVec.ofNat 64 (pN m) := (BitVec.ofNat_toNat _ _).trans (BitVec.setWidth_eq _)
        |>.symm
      rw [hc, ← BitVec.ofNat_mul]
      calc BitVec.ofNat 64 25696 + (BitVec.ofNat 64 (pN m * 102400) + sw m 8)
          = sw m 8 + (BitVec.ofNat 64 (pN m * 102400) + BitVec.ofNat 64 25696) := by ac_rfl
        _ = _ := by
          rw [← BitVec.ofNat_add]
          unfold tblP
          congr 2
          omega
    · show BinOp.apply .add .W64 (BitVec.ofNat 64 32) (E.regs .rdx) = _
      rw [hreg .rdx (by simp)]
      simp only [BinOp.apply, low_W64, ext_W64]
      exact BitVec.add_comm _ _
  · -- fewer rows than `BITS`: zero values
    have ht : IsTab m := by
      have h : (SBool.not (.cmp .eq .W32 (.load 1 0 4) (.lit 1))).eval E = _ := hc.2.2.2.1
      rw [htag] at h
      simpa using h
    have hr := le_of hc.1
    rw [h9, show ((Sym.lit 1599).eval E).toNat = 1599 from rfl] at hr
    have hw := f0_same hpre hm' hwf rfl ehww (by decide)
    have hrg0 : w10.S4.regions[0]? = some 5664 := by rw [ehrg]; rfl
    refine ⟨hpc', base10 hpre hA hw (rsp_fb hm' rfl ehsp) (X86.Cfg.reg_of hm' ehbp) (hm'.kept hwf) hm'.df
      ((fwd_walk hm' hwf rfl hrg0 (by decide)).trans (by rw [eh32]; exact hreg .r8 (by simp)))
      ((fwd_walk hm' hwf rfl hrg0 (by decide)).trans (by rw [eh64]; exact hreg .r9 (by simp))),
      (X86.Cfg.reg_of hm' eh14).trans (hreg .rdi (by simp)), fun j hj c hc => ?_,
      ⟨fun _ i hi => absurd hi (by unfold nch; omega), fun h => absurd ht h, fun h => absurd ht h,
        fun h => absurd ht h⟩⟩
    have hx := beq_iff_eq.mp (List.all_eq_true.mp ehv (2 * j + c) (List.mem_range.mpr (by omega)))
    rw [fwd_walk hm' hwf rfl hrg0 (by omega), show 32 + (96 + 16 * j + 8 * c) = 128 + 8 * (2 * j + c) by omega, hx]
    unfold V
    rw [ite_eq_left ht, ite_eq_right (show ¬3200 ≤ rowsN m by omega)]
    rfl

end

end

end X86.Pilot.PairValuesEntry
