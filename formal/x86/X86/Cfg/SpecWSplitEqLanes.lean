module

public import X86.Cfg.SpecWSplitEqLanesKit

/-!
# `SplitEq::lanes`, every step's writes confined

The pilot's `toAt8`, `stepB`, `stepC` (`partial`), `mulCall` (`mul_unreduced`, `reduce`), `stepC2`, `stepD`,
`stepG`, `spec` over `wstep (Wt m)`: `SpecW` with `Wt` the `Post`'s frame.
-/

namespace X86.Pilot.SplitEqLanes

open X86.Sym X86.Code.F.Lanes_1083684c
open X86.Pilot.MulUnreduced (kar)
open X86.Pilot.LayerMulAdd (mulE)

@[expose] public section

section
variable [XHostV]

/-- **The prologue**: the saves pushed, the frame aligned. -/
theorem toAt8W {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) :
    Eventually (wstep (Wt m)) (At8 k m) ⟨m, Host.addrOf k⟩ := by
  have hg := geo hpre.kLo hpre.kNw
  have hsa := hg.sa; have ht := hg.t; have hl := hg.lo; have hh := hg.hi
  let E := Env.ofMachine m [(SA m, 40)] (fun _ => 0) 0
  have hmS : Mapped m.dmem (SA m) 40 := mapped_sub hpre.kMap hpre.kNw (by omega) (by omega)
  have hnS : NoWrap (SA m) 40 := by unfold NoWrap; omega
  have hwf : E.WF := Env.wf_of ⟨⟨hmS, hnS⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E SE m :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨((eval_ptr rfl 32).trans (sa32 m)).symm, trivial⟩ trivial trivial trivial
  have hok := wE_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hsp, hbp⟩, hdi⟩, hsi⟩, hdx⟩, hsv⟩, hk2⟩, hk3⟩, hww⟩, hr⟩ := hok
  refine walk_thenW hp wE hwf (by walk_ret)
    (allWithin_box wE wE_w (r := 0) (lo := 0) (hi := 32) rfl (by decide) (covSA hpre)) rfl hm
      ⟨fun st' ⟨hm', _, hpc'⟩ => .done _ ?_, trivial⟩
  have hf : SameOutside m.dmem st'.data.dmem (InRange (SA m + BitVec.ofNat 64 0) (32 - 0)) :=
    hm'.sameOutside_range hwf hww (r := 0) (sz := 40) (lo := 0) (hi := 32) rfl (hnS.mono (by decide)) (by decide)
  simp only [BitVec.add_zero, Nat.sub_zero] at hf
  refine ⟨hpc', ?_, hm'.regs .rdi _ hdi, hm'.regs .rsi _ hsi, hm'.regs .rdx _ hdx,
    fun r hr => hm'.regs r _ (beq_iff_eq.mp (List.all_eq_true.mp hk3 r hr)), ⟨?_, fun i hi => ?_,
    fun r hr => hm'.regs r _ (beq_iff_eq.mp (List.all_eq_true.mp hk2 r hr)), hm'.df, hm'.kept hwf, hf.mono fun p h =>
      ?_⟩⟩
  · rw [show rspOf st'.data = _ from hm'.regs .rsp _ hsp]
    show BinOp.apply .sub .W64 (BinOp.apply .and .W64 ((Sym.ptr 0 0).eval E) (BitVec.ofNat 64 18446744073709551584))
      (BitVec.ofNat 64 544) = _
    rw [show (Sym.ptr 0 0).eval E = SA m from (eval_ptr rfl 0).trans (BitVec.add_zero _)]
    simp only [BinOp.apply, low_W64, ext_W64]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, and_m32, g_add hg (by decide), hg.g, hsa, BitVec.toNat_ofNat]
    simp only [Width.bits]
    omega
  · exact (hm'.regs .rbp _ hbp).trans (eval_ptr rfl 24)
  · rw [hm'.word hwf (r := 0) (sz := 40) (by rw [hr]; rfl) rfl (by omega)]
    have := beq_iff_eq.mp (List.all_eq_true.mp hsv i (by simp; omega))
    rw [this]
    rfl
  · rw [inRange_iff (by omega)] at h
    omega

/-- **Past the high table's bound check**: the zero output returned, or in the table. -/
theorem stepBW {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) (st : MachineState) (hA : At8 k m st) :
    Eventually (wstep (Wt m)) (fun st' => Ret m st' ∨ At14 k m st') st := by
  have hg := geo hpre.kLo hpre.kNw
  have hsa := hg.sa; have ht := hg.t; have hgg := hg.g; have hl := hg.lo; have hh := hg.hi
  have sK := hpre.sK; have oK := hpre.oK; have s0 := hpre.sNw; have o0 := hpre.oNw
  unfold Apart at sK oK
  unfold NoWrap at s0 o0
  have hwf := wf_EB hpre hA.fx.kept
  have hm := match_EB hpre hA
  have hok := wB_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hsp0, hsv0⟩, hk20⟩, hz0⟩, hww0⟩, hr0⟩, hax1⟩, h81⟩, hsi1⟩, hdi1⟩, hsp1⟩, hbp1⟩, hk1⟩,
    hmem1⟩ := hok
  -- `self`'s bytes and words are `m`'s.
  have hsw : ∀ o, o + 8 ≤ 56 → (Sym.load 2 o 8).eval (EB m st.data) = wS m o := fun o ho => by
    show (EB m st.data).load 2 o 8 = _
    rw [load_eq (r := 2) rfl (hpre.sMap.of_kept hA.fx.kept) ho, hA.fx.frame.word fun i hi => by
      rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)]; omega]
    rfl
  have hlb : (Sym.load 2 48 1).eval (EB m st.data) = BitVec.ofNat 64 (lbOf m) := by
    rw [eval_load1 (r := 2) rfl, hA.fx.frame _ fun h => by
      obtain ⟨h1, h2⟩ := h
      rw [toNat_add_ofNat _ _ (by omega)] at h1 h2; omega]
    rfl
  have hblk : blkS.eval (EB m st.data) = (kbOf m).ushiftRight (lbOf m) := by
    rw [blkS_eval _ hpre.lb hlb]
    show (st.data.regs.get64 .rdx <<< 3).ushiftRight _ = _
    rw [hA.rdx]
    rfl
  have hcond : ∀ b : Bool, (SBool.not (SBool.cmp .ult .W64 blkS (.load 2 40 8))).eval (EB m st.data) = b →
      (b = true ↔ ¬blkOf m < hiN m) := by
    intro b hb
    simp only [SBool.eval, CmpOp.apply, low_W64, BitVec.ult, hblk, hsw 40 (by decide)] at hb
    rw [← hb]
    simp only [Bool.not_eq_true', decide_eq_false_iff_not]
    rfl
  refine walk_thenW hp wB hwf (by walk_ret)
    (allWithin_box wB wB_w (r := 3) (lo := 0) (hi := 128) rfl (by decide) (covOut hpre)) hA.pc hm
      ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_),
    fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr ?_), trivial⟩
  · -- The zero output.
    have hge := (hcond _ hc.1).mp rfl
    have hfw : SameOutside st.data.dmem st'.data.dmem (InRange (outOf m + BitVec.ofNat 64 0) (128 - 0)) :=
      hm'.sameOutside_range hwf hww0 (r := 3) (sz := 128) (lo := 0) (hi := 128) rfl hpre.oNw (by decide)
    simp only [BitVec.add_zero, Nat.sub_zero] at hfw
    have hlS : ∀ o, o + 8 ≤ 40 → (Sym.load 1 o 8).eval (EB m st.data) = word st.data.dmem (SA m + BitVec.ofNat 64 o) :=
      fun o ho => load_eq (r := 1) rfl ((mapped_sub hpre.kMap hpre.kNw (by omega) (by omega)).of_kept hA.fx.kept) ho
    have hret : word st.data.dmem (SA m + BitVec.ofNat 64 32) = word m.dmem (rspOf m) := by
      rw [sa32]
      exact hA.fx.frame.word fun i hi => by
        rw [toNat_add_ofNat _ _ (by omega)]; omega
    have hpc0 : st'.pc = Int64.ofBitVec ((Sym.load 1 32 8).eval (EB m st.data)) := hpc'
    refine ⟨by rw [hpc0, hlS 32 (by decide), hret]; rfl, ?_, fun h => absurd h hge, fun _ q hq => ?_, ?_, ?_⟩
    · rw [show rspOf st'.data = _ from hm'.regs .rsp _ hsp0]
      refine (eval_ptr (env := EB m st.data) (r := 1) (sz := 40) rfl 40).trans ?_
      rw [show (40 : Nat) = 32 + 8 from rfl, add_ofNat_add, sa32]
    · rw [hm'.word hwf (r := 3) (sz := 128) (by rw [hr0]; rfl) rfl (by omega),
        beq_iff_eq.mp (List.all_eq_true.mp hz0 q (List.mem_range.mpr hq)), zS_eval]
    · refine (hA.fx.frame.trans hfw).mono fun p h => ?_
      rcases h with h | h
      · exact .inr ((inRange_iff (by omega)).mpr ⟨by omega, by omega⟩)
      · exact .inl h
    · refine ⟨fun r hr => ?_, hA.fx.kept.trans (hm'.kept hwf), hm'.df.trans hA.fx.df⟩
      have hcases : r = .rbx ∨ r = .r14 ∨ r = .r15 ∨ r = .rbp ∨ r ∈ kept2 := by
        cases r <;> simp_all [calleeSaved, kept2]
      have hsv := fun i (hi : i < 4) => beq_iff_eq.mp (List.all_eq_true.mp hsv0 i (by simp; omega))
      rcases hcases with rfl | rfl | rfl | rfl | hmem
      · rw [hm'.regs .rbx _ (hsv 0 (by decide)), hlS 0 (by decide)]; exact hA.fx.sv 0 (by decide)
      · rw [hm'.regs .r14 _ (hsv 1 (by decide)), hlS 8 (by decide)]; exact hA.fx.sv 1 (by decide)
      · rw [hm'.regs .r15 _ (hsv 2 (by decide)), hlS 16 (by decide)]; exact hA.fx.sv 2 (by decide)
      · rw [hm'.regs .rbp _ (hsv 3 (by decide)), hlS 24 (by decide)]; exact hA.fx.sv 3 (by decide)
      · exact (hm'.regs r _ (beq_iff_eq.mp (List.all_eq_true.mp hk20 r hmem))).trans (hA.fx.cs r hmem)
  · -- In the table.
    have hlt : blkOf m < hiN m := by
      have := hcond _ hc.1
      simp only [Bool.false_eq_true, false_iff, Decidable.not_not] at this
      exact this
    have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf hmem1
    refine ⟨hpc', (hm'.regs .rsp _ hsp1).trans (eval_ptr rfl 32), ?_, (hm'.regs .r8 _ h81).trans hblk,
      (hm'.regs .rdi _ hdi1).trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)),
      (hm'.regs .rsi _ hsi1).trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)),
      fun r hr => ?_, ⟨(hm'.regs .rbp _ hbp1).trans (eval_ptr rfl 24), fun i hi => by rw [hd]; exact hA.fx.sv i hi,
        fun r hr => ?_, hm'.df.trans hA.fx.df, hd ▸ hA.fx.kept, hd ▸ hA.fx.frame⟩, hlt⟩
    · rw [hm'.regs .rax _ hax1, kbS_eval]
      show st.data.regs.get64 .rdx <<< 3 = _
      rw [hA.rdx]
      rfl
    · have hr' : r ∈ [Reg64.rbx, .r12, .r13, .r14, .r15] := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
        rcases hr with rfl | rfl | rfl <;> simp
      exact (hm'.regs r _ (beq_iff_eq.mp (List.all_eq_true.mp hk1 r hr'))).trans (hA.k3 r hr)
    · have hr' : r ∈ [Reg64.rbx, .r12, .r13, .r14, .r15] := by
        simp only [kept2, List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
        rcases hr with rfl | rfl <;> simp
      exact (hm'.regs r _ (beq_iff_eq.mp (List.all_eq_true.mp hk1 r hr'))).trans (hA.fx.cs r hr)

/-- **In the high table**: the high value read; fewer than eight values left, `partial`'s; else on to the load. -/
theorem stepCW {k : Nat} (hp : Placed code k)
    (hpart : SpecW (Labels.label partL) Partial16.Pre Partial16.Wt Partial16.Post)
    {m : MachineData} (hpre : Pre m) (st : MachineState) (hA : At14 k m st) :
    Eventually (wstep (Wt m)) (fun st' => At51 k m st' ∨ At26 k m st') st := by
  have hg := geo hpre.kLo hpre.kNw
  have hsa := hg.sa; have ht := hg.t; have hgg := hg.g; have hl := hg.lo; have hh := hg.hi
  have hrd := hpre.rd hA.lt
  have hat := at_le hrd.lN
  have hwf := wf_EC hpre hrd hA.fx.kept (Host.addrOf (k + 51)).toBitVec
  let E := EC m st.data (Host.addrOf (k + 51)).toBitVec
  have hsw : ∀ o, o + 8 ≤ 56 → (Sym.load 1 o 8).eval E = wS m o := fun o ho =>
    (load_eq (r := 1) rfl (hpre.sMap.of_kept hA.fx.kept) ho).trans (keepW hpre hA.fx hpre.sK hpre.sNw ho)
  have hhw : ∀ o, o + 8 ≤ 16 → (Sym.load 2 o 8).eval E = word m.dmem (hiE m + BitVec.ofNat 64 o) := fun o ho =>
    (load_eq (r := 2) rfl (hrd.hMap.of_kept hA.fx.kept) ho).trans (keepW hpre hA.fx hrd.hK hrd.hNw ho)
  have hm : Match E SC st.data := by
    have h0 : Match E (init [576, 56, 16] [(.rsp, .ptr 0 32), (.rsi, .ptr 1 0)]) st.data :=
      match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨hA.rsp.trans (eval_ptr rfl 32).symm,
        hA.rsi.trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm, trivial⟩ trivial trivial trivial
    refine (h0.withAlign (r := 0) (k := 5) ?_).withAlias ?_
    · rw [Env.base_eq (b := G m) (n := 576) rfl, hgg]; omega
    · show BinOp.apply .add .W64 ((Sym.load 1 32 8).eval E) (BinOp.apply .shl .W64 (st.data.regs.get64 .r8)
        (BitVec.ofNat 64 4)) = _
      rw [hsw 32 (by decide), hA.r8, shl4, Env.base_eq (b := hiE m) (n := 16) rfl, BitVec.ofInt_ofNat,
        BitVec.add_zero]
      simp only [BinOp.apply, low_W64, ext_W64]
      rfl
  have hok := wC_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hdi0, hsi0⟩, hdx0⟩, hcx0⟩, h80⟩, h140⟩, h150⟩, hbx0⟩, hsp0⟩, hk0⟩, hww0⟩, hr0⟩,
    hcx1⟩, hdx1⟩, hsi1⟩, h141⟩, h151⟩, hsp1⟩, hk1⟩, hmem1⟩ := hok
  have hatS : atS.eval E = BitVec.ofNat 64 (atOf m) := by
    rw [atS_eval E (hsw 16 (by decide)) hA.rax]
    apply BitVec.eq_of_toNat_eq
    unfold atOf
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (BitVec.isLt _)]
  have hr8 : (Sym.bin .sub .W64 (.load 1 16 8) atS).eval E = BitVec.ofNat 64 (loN m - atOf m) := by
    show BinOp.apply .sub .W64 ((Sym.load 1 16 8).eval E) (atS.eval E) = _
    rw [hsw 16 (by decide), hatS]
    simp only [BinOp.apply, low_W64, ext_W64]
    exact sub_nat _ (by unfold loN at hat; omega)
  have hcond : ∀ b : Bool, ((SBool.cmp .ult .W64 (.bin .sub .W64 (.load 1 16 8) atS) (.lit 7)).or
      (SBool.cmp .eq .W64 (.bin .sub .W64 (.load 1 16 8) atS) (.lit 7))).eval E = b →
      (b = true ↔ loN m - atOf m ≤ 7) := by
    intro b hb
    simp only [SBool.eval, CmpOp.apply, low_W64, BitVec.ult, hr8] at hb
    rw [← hb]
    have hl7 : loN m - atOf m < 2 ^ 64 := by have := (wS m 16).isLt; unfold loN; omega
    simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq]
    rw [show (Sym.lit 7).eval E = BitVec.ofNat 64 7 from rfl]
    constructor
    · rintro (h | h)
      · simp only [BitVec.toNat_ofNat, Width.bits] at h; omega
      · have := congrArg BitVec.toNat h
        simp only [BitVec.toNat_ofNat] at this; omega
    · intro h
      rcases Nat.lt_or_ge (loN m - atOf m) 7 with h' | h'
      · exact .inl (by simp only [BitVec.toNat_ofNat, Width.bits]; omega)
      · exact .inr (BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_ofNat]; omega))
  refine walk_thenW hp wC hwf (by walk_ret)
    (allWithin_box wC wC_w (r := 0) (lo := 0) (hi := 576) rfl (by decide) (covG hpre)) hA.pc hm
      ⟨fun st1 ⟨hm1, hc, hpc1⟩ => ?_,
    fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr ?_), trivial⟩
  · -- `partial`.
    have hn := (hcond _ hc.1).mp rfl
    have hk1 : Kept m.dmem st1.data.dmem := hA.fx.kept.trans (hm1.kept hwf)
    have hsp1 : rspOf st1.data = G m + BitVec.ofNat 64 24 := (hm1.regs .rsp _ hsp0).trans (eval_ptr rfl 24)
    have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (G m + BitVec.ofNat 64 24) (32 - 24)) :=
      hm1.sameOutside_range hwf hww0 (r := 0) (sz := 576) (lo := 24) (hi := 32) rfl
        (by unfold NoWrap; omega) (by decide)
    have hpreP := partPre hpre hrd hk1 ((hm1.regs .rdi _ hdi0).trans (eval_ptr rfl 32))
      ((hm1.regs .rsi _ hsi0).trans (hsw 8 (by decide))) ((hm1.regs .rdx _ hdx0).trans (hsw 16 (by decide)))
      ((hm1.regs .rcx _ hcx0).trans hatS) ((hm1.regs .r8 _ h80).trans hr8) hsp1 hn
    have hcs1 : ∀ r ∈ [Reg64.rbp, .r12, .r13], st1.data.regs.get64 r = st.data.regs.get64 r := fun r hr =>
      hm1.regs r _ (beq_iff_eq.mp (List.all_eq_true.mp hk0 r hr))
    have hfx1 := fx_step hpre hA.fx hf1 (fun p h => fr_G hg (by decide) h) (hcs1 .rbp (by simp))
      (fun r hr => hcs1 r (k2_sub r hr)) hm1.df (hm1.kept hwf)
    refine call_leafW hpc1 hpart hpreP (fun p h => pWin hpre hsp1 ((hm1.regs .rdi _ hdi0).trans (eval_ptr rfl 32)) p h)
      fun st2 hpc2 hsp2 hQ => .done _ (.inl ?_)
    obtain ⟨hw, hf2, hsv2⟩ := hQ
    have hval : Partial16.valOf st1.data = loE m := by
      unfold Partial16.valOf loE
      rw [(hm1.regs .rsi _ hsi0).trans (hsw 8 (by decide)), (hm1.regs .rcx _ hcx0).trans hatS, shl4',
        toNat_at hrd.lN]
    have hout : Partial16.outOf st1.data = G m + BitVec.ofNat 64 32 := (hm1.regs .rdi _ hdi0).trans (eval_ptr rfl 32)
    have hnN : Partial16.nOf st1.data = loN m - atOf m := by
      unfold Partial16.nOf
      rw [(hm1.regs .r8 _ h80).trans hr8, toNat_n hrd.lN]
    have hzn : Partial16.zoneOf st1.data = G m - BitVec.ofNat 64 128 := by
      unfold Partial16.zoneOf; rw [hsp1]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    rw [hout, hzn] at hf2
    rw [hout, hval, hnN] at hw
    have hz : (G m - BitVec.ofNat 64 128).toNat = (G m).toNat - 128 := by
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    have hfx2 := fx_step hpre hfx1 hf2 (fun p h => by
      rcases h with h | h
      · exact fr_G hg (by decide) h
      · rw [inRange_iff (by rw [hz]; omega), hz] at h; omega)
      (hsv2.1 .rbp rfl) (fun r hr => hsv2.1 r (k2_cs r hr)) hsv2.2.2 hsv2.2.1
    refine ⟨hpc2, hsp2.trans (by rw [hsp1, BitVec.add_assoc]; rfl), (hsv2.1 .r14 rfl).trans
      ((hm1.regs .r14 _ h140).trans (hhw 0 (by decide))), (hsv2.1 .r15 rfl).trans
      ((hm1.regs .r15 _ h150).trans (hhw 8 (by decide))), (hsv2.1 .rbx rfl).trans ((hm1.regs .rbx _ hbx0).trans hA.rdi),
      hfx2, fun e he h hh2 => ?_, hA.lt⟩
    have hq := hw (2 * e + h) (by omega)
    rw [← add_ofNat_add, show 32 + 8 * (2 * e + h) = 32 + 16 * e + 8 * h by omega] at hq
    rw [hq]
    unfold lv
    by_cases hin : atOf m + e < loN m
    · simp only [show 2 * e + h < 2 * (loN m - atOf m) by omega, hin, ↓reduceIte]
      rw [show 8 * (2 * e + h) = 16 * e + 8 * h by omega]
      have hnL : nLo m = loN m - atOf m := Nat.min_eq_right (by omega)
      exact keepW hpre hfx1 hrd.lK hrd.lNw (by rw [hnL]; omega)
    · simp only [show ¬(2 * e + h < 2 * (loN m - atOf m)) by omega, hin, ↓reduceIte]
  · -- Eight values left.
    have hge : 8 ≤ loN m - atOf m := by
      have := hcond _ hc.1
      simp only [Bool.false_eq_true, false_iff] at this
      omega
    have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf hmem1
    have hc1 : ∀ r ∈ [Reg64.rbp, .rbx, .rdi, .r12, .r13], st'.data.regs.get64 r = st.data.regs.get64 r := fun r hr =>
      hm'.regs r _ (beq_iff_eq.mp (List.all_eq_true.mp hk1 r hr))
    refine ⟨hpc', (hm'.regs .rsp _ hsp1).trans (eval_ptr rfl 32), (hm'.regs .rcx _ hcx1).trans hatS,
      (hm'.regs .rdx _ hdx1).trans (hsw 16 (by decide)), (hm'.regs .rsi _ hsi1).trans (hsw 8 (by decide)),
      (hm'.regs .r14 _ h141).trans (hhw 0 (by decide)), (hm'.regs .r15 _ h151).trans (hhw 8 (by decide)),
      (hc1 .rdi (by simp)).trans hA.rdi,
        ⟨(hc1 .rbp (by simp)).trans hA.fx.rbp, fun i hi => by rw [hd]; exact hA.fx.sv i hi,
        fun r hr => (hc1 r (k2_sub5 r hr)).trans (hA.fx.cs r hr), hm'.df.trans hA.fx.df, hd ▸ hA.fx.kept,
        hd ▸ hA.fx.frame⟩, hge, hrd, hA.lt⟩

/-- **The product**: `mul_unreduced` of the values and the splat, then `reduce` into the output. -/
theorem mulCallW {k : Nat} (hp : Placed code k)
    (hmul : SpecW (Labels.label mulL) MulUnreduced.Pre MulUnreduced.Wt MulUnreduced.Post)
    (hred : SpecW (Labels.label redL) AccReduce.Pre AccReduce.Wt AccReduce.Post) {m : MachineData} (hpre : Pre m)
    (st : MachineState) (hA : AtM k m st) : Eventually (wstep (Wt m)) (At69 k m) st := by
  have hg := geo hpre.kLo hpre.kNw
  have hsa := hg.sa; have ht := hg.t; have hgg := hg.g; have hl := hg.lo; have hh := hg.hi
  have oK := hpre.oK
  unfold Apart at oK
  refine call_leafW (env := Env.ofMachine st.data [] (fun _ => 0) 0) (k := k) (i := 66) ⟨hA.pc, hA.ret⟩ hmul
    (mulPre hpre hA) (fun p h => mWin hpre hA.rdi p h) fun st2 hpc2 hsp2 hQ => ?_
  obtain ⟨hout, hfQ, hsvQ⟩ := hQ
  unfold MulUnreduced.outOf at hout hfQ
  rw [hA.rdi] at hout hfQ
  have hfx2 := fx_step hpre hA.fx hfQ (fun p h => fr_G hg (by decide) h) (hsvQ.1 .rbp rfl)
    (fun r hr => hsvQ.1 r (k2_cs r hr)) hsvQ.2.2 hsvQ.2.1
  have hsp2' : rspOf st2.data = G m + BitVec.ofNat 64 32 := hsp2.trans (by rw [hA.rsp, BitVec.add_assoc]; rfl)
  let EF := Env.ofMachine st2.data [(G m, 576)] (fun _ => 0) (Host.addrOf (k + 69)).toBitVec
  have m0 : Mapped st2.data.dmem (G m) 576 := (mapped_sub hpre.kMap hpre.kNw (by omega) (by omega)).of_kept hfx2.kept
  have n0 : NoWrap (G m) 576 := by unfold NoWrap; omega
  have hwf : EF.WF := Env.wf_of ⟨⟨m0, n0⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match EF SD st2.data := by
    have h0 : Match EF (init [576] [(.rsp, .ptr 0 32)]) st2.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨hsp2'.trans (eval_ptr rfl 32).symm, trivial⟩ trivial trivial trivial
    refine h0.withAlign (r := 0) (k := 5) ?_
    rw [Env.base_eq (b := G m) (n := 576) rfl, hgg]; omega
  have hok := wF_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨hdi3, hsi3⟩, hsp3⟩, hk3⟩, hww3⟩, hr3⟩ := hok
  refine walk_thenW hp wF hwf (by walk_ret)
    (allWithin_box wF wF_w (r := 0) (lo := 0) (hi := 576) rfl (by decide) (covG hpre)) hpc2 hm
      ⟨fun st3 ⟨hm3, _, hpc3⟩ => ?_, trivial⟩
  have hf3 : SameOutside st2.data.dmem st3.data.dmem (InRange (G m + BitVec.ofNat 64 24) (32 - 24)) :=
    hm3.sameOutside_range hwf hww3 (r := 0) (sz := 576) (lo := 24) (hi := 32) rfl (n0.mono (by decide)) (by decide)
  have hc3 : ∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], st3.data.regs.get64 r = st2.data.regs.get64 r :=
    fun r hr => hm3.regs r _ (beq_iff_eq.mp (List.all_eq_true.mp hk3 r hr))
  have hfx3 := fx_step hpre hfx2 hf3 (fun p h => fr_G hg (by decide) h) (hc3 .rbp (by simp))
    (fun r hr => hc3 r (k2_sub6 r hr))
    hm3.df (hm3.kept hwf)
  have hdi' : st3.data.regs.get64 .rdi = outOf m :=
    (hm3.regs .rdi _ hdi3).trans ((hsvQ.1 .rbx rfl).trans hA.rbx)
  have hsi' : st3.data.regs.get64 .rsi = G m + BitVec.ofNat 64 288 :=
    (hm3.regs .rsi _ hsi3).trans ((hsvQ.1 .r14 rfl).trans hA.r14)
  have hsp' : rspOf st3.data = G m + BitVec.ofNat 64 24 := (hm3.regs .rsp _ hsp3).trans (eval_ptr rfl 24)
  refine call_leafW hpc3 hred (redPre hpre hfx3 hsi' hdi' hsp') (fun p h => rWin hdi' p h) fun st4 hpc4 _ hQ2 => .done _
    ?_
  obtain ⟨hw4, hf4, hsv4⟩ := hQ2
  unfold AccReduce.outOf at hw4 hf4
  rw [hdi'] at hw4 hf4
  refine ⟨hpc4, (hsv4.1 .rbp rfl).trans hfx3.rbp, fun i hi => ?_,
    fun r hr => (hsv4.1 r (k2_cs r hr)).trans (hfx3.cs r hr),
    hsv4.2.2.trans hfx3.df, hfx3.kept.trans hsv4.2.1, (hfx3.frame.trans hf4).mono fun p h => h.elim .inr .inl,
    fun e he c hc => ?_, hA.lt⟩
  · rw [hf4.word fun j hj h => by
      rw [inRange_iff hpre.oNw] at h
      rw [toNat_add_ofNat _ _ (by rw [sa_add hg (by omega)]; omega), sa_add hg (by omega)] at h
      omega]
    exact hfx3.sv i hi
  · rw [hw4 e he c hc]
    unfold mulE AccReduce.accW AccReduce.accOf
    rw [hsi']
    have ha : ∀ i < 2, MulUnreduced.aW st.data e i = lv m e i := fun i hi => by
      unfold MulUnreduced.aW MulUnreduced.selfOf
      rw [hA.rsi, ← add_ofNat_add, show 32 + (16 * e + 8 * i) = 32 + 16 * e + 8 * i by omega]
      exact hA.lo e he i hi
    have hb : ∀ i < 2, MulUnreduced.bW st.data e i = hv m i := fun i hi => by
      unfold MulUnreduced.bW MulUnreduced.rhsOf
      rw [hA.rdx, ← add_ofNat_add, show 160 + (16 * e + 8 * i) = 160 + 8 * (2 * e + i) by omega,
        hA.spl _ (by omega), show (2 * e + i) % 2 = i by omega]
    have hacc : ∀ h < 2, word st3.data.dmem (G m + BitVec.ofNat 64 288 +
        BitVec.ofNat 64 (64 * (e / 2) + 32 * c + 16 * (e % 2) + 8 * h)) =
        (kar c (lv m e 0) (lv m e 1) (hv m 0) (hv m 1)).extractLsb' (64 * h) 64 := fun h hh2 => by
      rw [hf3.word fun j hj hin => by
        rw [inRange_iff (by rw [g_add hg (by decide)]; omega), g_add hg (by decide), ← add_ofNat_add,
          g3 hg (by omega)] at hin
        omega, hout e he c hc h hh2, ha 0 (by decide), ha 1 (by decide), hb 0 (by decide), hb 1 (by decide)]
    rw [hacc 0 (by decide), hacc 1 (by decide)]

/-- **Eight values**: loaded into the frame, the splat, `mul_unreduced`'s call. -/
theorem stepC2W {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) (st : MachineState) (hA : At26 k m st) :
    Eventually (wstep (Wt m)) (AtM k m) st := by
  have hg := geo hpre.kLo hpre.kNw
  have hsa := hg.sa; have ht := hg.t; have hgg := hg.g; have hl := hg.lo; have hh := hg.hi
  have hrd := hA.rd
  have hat := at_le hrd.lN
  have hge := hA.ge
  have hn8 : nLo m = 8 := Nat.min_eq_left hge
  have lK := hrd.lK; have l0 := hrd.lNw
  rw [hn8] at lK l0
  unfold Apart at lK
  unfold NoWrap at l0
  let E := Env.ofMachine st.data [(G m, 576), (loE m, 128)] (fun _ => 0) (Host.addrOf (k + 66)).toBitVec
  have m0 : Mapped st.data.dmem (G m) 576 := (mapped_sub hpre.kMap hpre.kNw (by omega) (by omega)).of_kept hA.fx.kept
  have n0 : NoWrap (G m) 576 := by unfold NoWrap; omega
  have m1 : Mapped st.data.dmem (loE m) 128 := by
    have := hrd.lMap.of_kept hA.fx.kept; rw [hn8] at this; exact this
  have a1 : Apart (G m) 576 (loE m) 128 := by unfold Apart; omega
  have hwf : E.WF := Env.wf_of ⟨⟨m0, n0⟩, ⟨m1, by unfold NoWrap; omega⟩, trivial⟩ (by simp [E, a1])
  have hm : Match E SC2 st.data := by
    have h0 : Match E (init [576, 128] [(.rsp, .ptr 0 32)]) st.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hA.rsp.trans (eval_ptr rfl 32).symm, trivial⟩ trivial trivial trivial
    refine (h0.withAlign (r := 0) (k := 5) ?_).withAlias ?_
    · rw [Env.base_eq (b := G m) (n := 576) rfl, hgg]; omega
    · show BinOp.apply .add .W64 (st.data.regs.get64 .rsi) (BinOp.apply .shl .W64 (st.data.regs.get64 .rcx)
        (BitVec.ofNat 64 4)) = _
      rw [hA.rsi, hA.rcx, shl4, toNat_at hrd.lN, Env.base_eq (b := loE m) (n := 128) rfl, BitVec.ofInt_ofNat,
        BitVec.add_zero]
      simp only [BinOp.apply, low_W64, ext_W64]
      rfl
  have hok := wC2_ok
  simp only [mulOk, Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hdi, hsi⟩, hdx⟩, h14⟩, hbx⟩, hsp⟩, hk⟩, hspl⟩, hlo⟩, hww⟩, hr⟩ := hok
  refine walk_thenW hp wC2 hwf (by walk_ret)
    (allWithin_box wC2 wC2_w (r := 0) (lo := 0) (hi := 576) rfl (by decide) (covG hpre)) hA.pc hm
      ⟨fun _ ⟨_, hc, _⟩ => ?_, fun st1 ⟨hm1, _, hpc1⟩ => .done _ ?_,
    trivial⟩
  · -- The bound check: impossible with eight values left.
    exfalso
    have h : (SBool.not (SBool.cmp .ult .W64 (.bin .add .W64 (.reg .rcx) (.lit 7)) (.reg .rdx))).eval E = true := hc.1
    simp only [SBool.eval, CmpOp.apply, low_W64, BitVec.ult, Bool.not_eq_true', decide_eq_false_iff_not] at h
    apply h
    show (BinOp.apply .add .W64 (st.data.regs.get64 .rcx) (BitVec.ofNat 64 7)).toNat < (st.data.regs.get64 .rdx).toNat
    rw [hA.rcx, hA.rdx]
    exact add7_lt _ _ (by rw [toNat_at hrd.lN]; unfold loN at hge hat; omega)
  · have hf : SameOutside st.data.dmem st1.data.dmem (InRange (G m + BitVec.ofNat 64 24) (288 - 24)) :=
      hm1.sameOutside_range hwf hww (r := 0) (sz := 576) (lo := 24) (hi := 288) rfl (n0.mono (by decide)) (by decide)
    have hc1 : ∀ r ∈ [Reg64.rbp, .r12, .r13], st1.data.regs.get64 r = st.data.regs.get64 r := fun r hr =>
      hm1.regs r _ (beq_iff_eq.mp (List.all_eq_true.mp hk r hr))
    have hfx := fx_step hpre hA.fx hf (fun p h => fr_G hg (by decide) h) (hc1 .rbp (by simp))
      (fun r hr => hc1 r (k2_sub r hr)) hm1.df (hm1.kept hwf)
    refine ⟨hpc1.1, hpc1.2, (hm1.regs .rsp _ hsp).trans (eval_ptr rfl 24),
      (hm1.regs .rdi _ hdi).trans (eval_ptr rfl 288),
      (hm1.regs .rsi _ hsi).trans (eval_ptr rfl 32), (hm1.regs .rdx _ hdx).trans (eval_ptr rfl 160),
      (hm1.regs .r14 _ h14).trans (eval_ptr rfl 288), (hm1.regs .rbx _ hbx).trans hA.rdi, hfx, fun e he h hh2 => ?_,
      splW hm1 hwf rfl (by rw [hr]; rfl) (fun j hj => beq_iff_eq.mp (List.all_eq_true.mp hspl j
        (List.mem_range.mpr hj))) hA.r14 hA.r15, hA.lt⟩
    rw [show 32 + 16 * e + 8 * h = 32 + 8 * (2 * e + h) by omega,
      hm1.word hwf (r := 0) (sz := 576) (by rw [hr]; rfl) rfl (by omega),
      beq_iff_eq.mp (List.all_eq_true.mp hlo (2 * e + h) (List.mem_range.mpr (by omega)))]
    show E.load 1 (8 * (2 * e + h)) 8 = _
    rw [load_eq (r := 1) rfl m1 (by omega), keepW hpre hA.fx hrd.lK hrd.lNw (by rw [hn8]; omega)]
    unfold lv
    simp only [show atOf m + e < loN m by omega, ↓reduceIte]
    rw [show 8 * (2 * e + h) = 16 * e + 8 * h by omega]

/-- **Back from `partial`**: the splat, `mul_unreduced`'s call. -/
theorem stepDW {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) (st : MachineState) (hA : At51 k m st) :
    Eventually (wstep (Wt m)) (AtM k m) st := by
  have hg := geo hpre.kLo hpre.kNw
  have hsa := hg.sa; have ht := hg.t; have hgg := hg.g; have hl := hg.lo; have hh := hg.hi
  let E := Env.ofMachine st.data [(G m, 576)] (fun _ => 0) (Host.addrOf (k + 66)).toBitVec
  have m0 : Mapped st.data.dmem (G m) 576 := (mapped_sub hpre.kMap hpre.kNw (by omega) (by omega)).of_kept hA.fx.kept
  have n0 : NoWrap (G m) 576 := by unfold NoWrap; omega
  have hwf : E.WF := Env.wf_of ⟨⟨m0, n0⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E SD st.data := by
    have h0 : Match E (init [576] [(.rsp, .ptr 0 32)]) st.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨hA.rsp.trans (eval_ptr rfl 32).symm, trivial⟩ trivial trivial trivial
    refine h0.withAlign (r := 0) (k := 5) ?_
    rw [Env.base_eq (b := G m) (n := 576) rfl, hgg]; omega
  have hok := wD_ok
  simp only [mulOk, Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hdi, hsi⟩, hdx⟩, h14⟩, hbx⟩, hsp⟩, hk⟩, hspl⟩, hlo⟩, hww⟩, hr⟩ := hok
  refine walk_thenW hp wD hwf (by walk_ret)
    (allWithin_box wD wD_w (r := 0) (lo := 0) (hi := 576) rfl (by decide) (covG hpre)) hA.pc hm
      ⟨fun st1 ⟨hm1, _, hpc1⟩ => .done _ ?_, trivial⟩
  have hf : SameOutside st.data.dmem st1.data.dmem (InRange (G m + BitVec.ofNat 64 24) (288 - 24)) :=
    hm1.sameOutside_range hwf hww (r := 0) (sz := 576) (lo := 24) (hi := 288) rfl (n0.mono (by decide)) (by decide)
  have hc1 : ∀ r ∈ [Reg64.rbp, .r12, .r13], st1.data.regs.get64 r = st.data.regs.get64 r := fun r hr =>
    hm1.regs r _ (beq_iff_eq.mp (List.all_eq_true.mp hk r hr))
  have hfx := fx_step hpre hA.fx hf (fun p h => fr_G hg (by decide) h) (hc1 .rbp (by simp))
    (fun r hr => hc1 r (k2_sub r hr)) hm1.df (hm1.kept hwf)
  refine ⟨hpc1.1, hpc1.2, (hm1.regs .rsp _ hsp).trans (eval_ptr rfl 24), (hm1.regs .rdi _ hdi).trans (eval_ptr rfl 288),
    (hm1.regs .rsi _ hsi).trans (eval_ptr rfl 32), (hm1.regs .rdx _ hdx).trans (eval_ptr rfl 160),
    (hm1.regs .r14 _ h14).trans (eval_ptr rfl 288), (hm1.regs .rbx _ hbx).trans hA.rbx, hfx, fun e he h hh2 => ?_,
    splW hm1 hwf rfl (by rw [hr]; rfl) (fun j hj => beq_iff_eq.mp (List.all_eq_true.mp hspl j
      (List.mem_range.mpr hj))) hA.r14 hA.r15, hA.lt⟩
  rw [show 32 + 16 * e + 8 * h = 32 + 8 * (2 * e + h) by omega,
    hm1.word hwf (r := 0) (sz := 576) (by rw [hr]; rfl) rfl (by omega),
    beq_iff_eq.mp (List.all_eq_true.mp hlo (2 * e + h) (List.mem_range.mpr (by omega)))]
  show E.load 0 (32 + 8 * (2 * e + h)) 8 = _
  rw [load_eq (r := 0) rfl m0 (by omega), show 32 + 8 * (2 * e + h) = 32 + 16 * e + 8 * h by omega]
  exact hA.lo e he h hh2

/-- **The epilogue**: the saves popped, the return. -/
theorem stepGW {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) (st : MachineState) (hA : At69 k m st) :
    Eventually (wstep (Wt m)) (Ret m) st := by
  have hg := geo hpre.kLo hpre.kNw
  have hsa := hg.sa; have ht := hg.t; have hl := hg.lo; have hh := hg.hi
  have oK := hpre.oK
  unfold Apart at oK
  let E := Env.ofMachine st.data [(SA m, 40)] (fun _ => 0) 0
  have m0 : Mapped st.data.dmem (SA m) 40 := (mapped_sub hpre.kMap hpre.kNw (by omega) (by omega)).of_kept hA.kept
  have n0 : NoWrap (SA m) 40 := by unfold NoWrap; omega
  have hwf : E.WF := Env.wf_of ⟨⟨m0, n0⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E SG st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hA.rbp.trans (eval_ptr rfl 24).symm, trivial⟩ trivial trivial trivial
  have hok := wG_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨hsp, hsv⟩, hk2⟩, hmem⟩ := hok
  refine walk_thenW hp wG hwf (by walk_ret)
    (allWithin_cov wG wG_w (fun _ h => by simp at h)) hA.pc hm ⟨fun st' ⟨hm', _, hpc'⟩ => .done _ ?_, trivial⟩
  have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf hmem
  have hlS : ∀ o, o + 8 ≤ 40 → (Sym.load 0 o 8).eval E = word st.data.dmem (SA m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 0) rfl m0 ho
  have hret : word st.data.dmem (SA m + BitVec.ofNat 64 32) = word m.dmem (rspOf m) := by
    rw [sa32]
    exact hA.frame.word fun i hi h => by
      rcases h with h | h
      · rw [inRange_iff hpre.oNw, toNat_add_ofNat _ _ (by omega)] at h; omega
      · rw [toNat_add_ofNat _ _ (by omega)] at h; omega
  have hpc0 : st'.pc = Int64.ofBitVec ((Sym.load 0 32 8).eval E) := hpc'
  have hsv' := fun i (hi : i < 4) => beq_iff_eq.mp (List.all_eq_true.mp hsv i (by simp; omega))
  refine ⟨by rw [hpc0, hlS 32 (by decide), hret]; rfl, ?_, ⟨fun _ e he c hc => by rw [hd]; exact hA.out e he c hc,
    fun h => absurd hA.lt (by omega), (hd ▸ hA.frame).mono fun p h => h.elim .inl fun h =>
      .inr ((inRange_iff (by have := hpre.kNw; unfold NoWrap at this; omega)).mpr ⟨h.1, by omega⟩), ?_⟩⟩
  · rw [show rspOf st'.data = _ from hm'.regs .rsp _ hsp]
    refine (eval_ptr (env := E) (r := 0) (sz := 40) rfl 40).trans ?_
    rw [show (40 : Nat) = 32 + 8 from rfl, add_ofNat_add, sa32]
  · refine ⟨fun r hr => ?_, hd ▸ hA.kept, hm'.df.trans hA.df⟩
    have hcases : r = .rbx ∨ r = .r14 ∨ r = .r15 ∨ r = .rbp ∨ r ∈ kept2 := by
      cases r <;> simp_all [calleeSaved, kept2]
    rcases hcases with rfl | rfl | rfl | rfl | hmem
    · rw [hm'.regs .rbx _ (hsv' 0 (by decide)), hlS 0 (by decide)]; exact hA.sv 0 (by decide)
    · rw [hm'.regs .r14 _ (hsv' 1 (by decide)), hlS 8 (by decide)]; exact hA.sv 1 (by decide)
    · rw [hm'.regs .r15 _ (hsv' 2 (by decide)), hlS 16 (by decide)]; exact hA.sv 2 (by decide)
    · rw [hm'.regs .rbp _ (hsv' 3 (by decide)), hlS 24 (by decide)]; exact hA.sv 3 (by decide)
    · exact (hm'.regs r _ (beq_iff_eq.mp (List.all_eq_true.mp hk2 r hmem))).trans (hA.cs r hmem)

/-- **The contract**: placed anywhere, `lanes` returns the eight `eq` values. -/
theorem specW {k : Nat} (hp : Placed code k)
    (hpart : SpecW (Labels.label partL) Partial16.Pre Partial16.Wt Partial16.Post)
    (hmul : SpecW (Labels.label mulL) MulUnreduced.Pre MulUnreduced.Wt MulUnreduced.Post)
    (hred : SpecW (Labels.label redL) AccReduce.Pre AccReduce.Wt AccReduce.Post) :
    SpecW (Host.addrOf k) Pre Wt Post := by
  intro m hpre
  refine Eventually.bindW (toAt8W hp hpre) fun st hA => Eventually.bindW (stepBW hp hpre st hA) fun st1 h1 => ?_
  rcases h1 with hR | h14
  · exact .done _ hR
  refine Eventually.bindW (stepCW hp hpart hpre st1 h14) fun st2 h2 => ?_
  have hM : Eventually (wstep (Wt m)) (AtM k m) st2 := h2.elim (stepDW hp hpre st2) (stepC2W hp hpre st2)
  exact Eventually.bindW hM fun st3 h3 => Eventually.bindW (mulCallW hp hmul hred hpre st3 h3) fun st4 h4 =>
    stepGW hp hpre st4 h4

end

end

end X86.Pilot.SplitEqLanes
