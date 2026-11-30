module

public import X86.Pilot.LayoutBuildTailKit
public import X86.Pilot.LayoutBuildTWalks
public import X86.Pilot.LayoutBuildWinEntry
public import X86.Cfg.Tac2

/-!
# `cpu::layout::build`: the inputs' allocation (`InAllocOk`)

`wT0` from 216: `nrows = len / 29` (`nrS`: `mulhi` by `1908283869694091547`, the binary's division by 29, exact for
every 64-bit length), the inputs' size check (`Checks.inSz`), then 249 for no rows (the dangling 8) or
`__rust_alloc(200 nrows, 8)` (`TK.alloc`) and `wT1` to 249.
-/

namespace X86.Pilot.LayoutBuild

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.RustAllocKit X86.Pilot.LayoutBuildTWalks
open X86.Cfg
open X86.Code.F.Layout_build (code jumps)

@[expose] public section

theorem mulhiN (x y : BitVec 64) : (BinOp.apply .mulhi .W64 x y).toNat = x.toNat * y.toNat / 2 ^ 64 := by
  simp only [BinOp.apply, low_W64, ext_W64, Width.bits, BitVec.unsigned]
  rw [BitVec.toNat_ofInt]
  have hx := x.isLt
  have hy := y.isLt
  have h1 : x.toNat * y.toNat < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul_of_lt_of_lt hx hy
  rw [Int.shiftRight_eq_div_pow]
  have h2 : x.toNat * y.toNat / 2 ^ 64 < 2 ^ 64 := Nat.div_lt_of_lt_mul h1
  omega

/-- The binary's division by 29. -/
theorem magic29 (n t : Nat) (hn : n < 2 ^ 64) (h1 : t * 2 ^ 64 ≤ n * 1908283869694091547)
    (h2 : n * 1908283869694091547 < (t + 1) * 2 ^ 64) : ((n - t) / 2 + t) / 16 = n / 29 := by
  omega

theorem nrS_eval [Labels] {E : Env} {n : Nat} (hL : E.load 1 192 8 = BitVec.ofNat 64 n) (hn : n < 2 ^ 64) :
    nrS.eval E = BitVec.ofNat 64 (n / 29) := by
  have ht := mulhiN (BitVec.ofNat 64 1908283869694091547) (BitVec.ofNat 64 n)
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, show 1908283869694091547 % 2 ^ 64 = 1908283869694091547 from rfl,
    Nat.mod_eq_of_lt hn] at ht
  have hm : mhS.eval E = BinOp.apply .mulhi .W64 (BitVec.ofNat 64 1908283869694091547) (BitVec.ofNat 64 n) := by
    simp only [mhS, Sym.eval, hL]
  generalize hT : BinOp.apply .mulhi .W64 (BitVec.ofNat 64 1908283869694091547) (BitVec.ofNat 64 n) = T at hm ht
  have tlo : T.toNat * 2 ^ 64 ≤ n * 1908283869694091547 := by
    rw [ht]; omega
  have thi : n * 1908283869694091547 < (T.toNat + 1) * 2 ^ 64 := by
    rw [ht]; omega
  have tle : T.toNat ≤ n := by omega
  have e := magic29 n T.toNat hn tlo thi
  simp only [nrS, Sym.eval, hL, hm, BinOp.apply, low_W64, ext_W64,
    show shiftCount .W64 (BitVec.ofNat 64 1) = 1 from rfl, show shiftCount .W64 (BitVec.ofNat 64 4) = 4 from rfl]
  apply BitVec.eq_of_toNat_eq
  have hT64 := T.isLt
  have hsr : ∀ (x : BitVec 64) (s : Nat), (x.ushiftRight s).toNat = x.toNat / 2 ^ s := fun x s => by
    rw [show x.ushiftRight s = x >>> s from rfl, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  simp only [hsr, BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat, Width.bits]
  rw [Nat.mod_eq_of_lt hn, show (2 ^ 64 - T.toNat + n) % 2 ^ 64 = n - T.toNat by omega,
    show (T.toNat + (n - T.toNat) / 2 ^ 1) % 2 ^ 64 = (n - T.toNat) / 2 + T.toNat by omega, e]
  exact (Nat.mod_eq_of_lt (by omega)).symm

theorem szS_eval [Labels] {E : Env} {n : Nat} (hL : E.load 1 192 8 = BitVec.ofNat 64 n) (hn : n < 2 ^ 64) :
    szS.eval E = BitVec.ofNat 64 (200 * (n / 29)) := by
  simp only [szS, Sym.eval, nrS_eval hL hn, BinOp.apply, low_W64, ext_W64]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  simp only [Width.bits]
  omega

section
variable [AllocModel]

/-- The stack and the execution's first 200 bytes. -/
def E216 (m d : MachineData) (ret : BitVec 64) : Env :=
  Env.ofMachine d [(B0 m, 760), (execP m, 200)] (fun _ => 0) ret

theorem e216_wf {D : Nat} {TP : MachineData → Prop} {m d : MachineData} (h : Pre D TP m) (hkp : Keep D m d.dmem)
    (hk : Kept m.dmem d.dmem) (ret : BitVec 64) : (E216 m d ret).WF := by
  have hN := nums h
  obtain ⟨b0m, b0n, -⟩ := reg0 h
  have em : Mapped m.dmem (execP m) 248 := h.hMap (execP m, 248) (by simp [hdrs])
  have en : NoWrap (execP m) 248 := h.hNw (execP m, 248) (by simp [hdrs])
  have ew : Apart (execP m) 248 (W D m) (wN D + 8) := h.hW (execP m, 248) (by simp [hdrs])
  have r0 := hN.r0
  have big := hN.big
  have hw := hN.w
  have hb := hN.b0
  unfold Apart at ew
  rw [hw] at ew
  have a0 : Apart (B0 m) 760 (execP m) 200 := by
    unfold Apart
    rw [hb]
    omega_only [ew, r0, big]
  have emd : Mapped d.dmem (execP m) 200 := fun i hi => by
    rw [hdrByte h hkp (b := (execP m, 248)) (by simp [hdrs]) (by simp only; omega)]
    exact em i (by omega)
  refine Env.wf_of ⟨⟨b0m.of_kept hk, b0n⟩, ⟨emd, en.mono (by decide : 200 ≤ 248)⟩, trivial⟩ ?_
  refine List.pairwise_cons.mpr ⟨?_, List.pairwise_singleton _ _⟩
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  subst hx
  exact a0

/-- A word of the execution's header in `E216`. -/
theorem e216_load {D : Nat} {TP : MachineData → Prop} {m d : MachineData} (h : Pre D TP m) (hkp : Keep D m d.dmem)
    {o : Nat} (ho : o + 8 ≤ 200) (ret : BitVec 64) : (E216 m d ret).load 1 o 8 = ew m o := by
  have em : Mapped m.dmem (execP m) 248 := h.hMap (execP m, 248) (by simp [hdrs])
  have emd : Mapped d.dmem (execP m) 200 := fun i hi => by
    rw [hdrByte h hkp (b := (execP m, 248)) (by simp [hdrs]) (by simp only; omega)]
    exact em i (by omega)
  unfold E216
  rw [load_eq (r := 1) rfl emd ho]
  unfold ew
  exact word_congr fun i hi => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hdrByte h hkp (b := (execP m, 248)) (by simp [hdrs]) (by simp only; omega)

omit [AllocModel] in
theorem ew192 (m : MachineData) : ew m 192 = BitVec.ofNat 64 (rowsL m 5) := by
  unfold rowsL
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- The rows' length bound the inputs' size check gives. -/
theorem rowsL_le {D : Nat} {TP : MachineData → Prop} {m : MachineData} (h : Pre D TP m) :
    rowsL m 5 ≤ 1337388945343942519 := by
  have := h.ck.inSz
  unfold nrows maxRow at this
  omega

variable [XHost]

/-- `TK` at the windows' end. -/
theorem tkV {D k : Nat} {m : MachineData} {G Q Wp P : BitVec 64} {cap : Nat} {st : MachineState}
    (hV : AtV D k m G Q Wp P cap st) : TK D m G Q Wp P cap [] [] st.data :=
  ⟨by rw [List.append_nil]; exact hV.fw, hV.win, hV.capB, hV.pZ, by rw [List.append_nil]; exact hV.kk⟩

/-- **`InAllocOk`**: 216 to 249, `__rust_alloc`'s nonnull contract. -/
theorem inAllocOk {D k : Nat} {TP : MachineData → Prop} (hp : Placed code k)
    (hra : Spec (Labels.label raL) RustAlloc.Pre (NonNull RustAlloc.Post)) : InAllocOk D TP k := by
  intro m G Q Wp P cap st h hV
  have hN := nums h
  obtain ⟨b0m, b0n, -⟩ := reg0 h
  have hT := tkV hV
  have hk0 := hT.kk.cf.kept
  have hrL := rowsL_le h
  have hr64 : rowsL m 5 < 2 ^ 64 := by omega
  have hb200 : 200 * (rowsL m 5 / 29) < 2 ^ 64 := by omega
  have hnr : nrows m = rowsL m 5 / 29 := rfl
  have hwf := e216_wf h hT.kk.kp hk0 (Host.addrOf (k + 241)).toBitVec
  have l192 : (E216 m st.data (Host.addrOf (k + 241)).toBitVec).load 1 192 8 = BitVec.ofNat 64 (rowsL m 5) :=
    (e216_load h hT.kk.kp (by decide) _).trans (ew192 m)
  have l184 : (E216 m st.data (Host.addrOf (k + 241)).toBitVec).load 1 184 8 = rowsP m 5 :=
    e216_load h hT.kk.kp (by decide) _
  have nrE := nrS_eval l192 hr64
  have szE := szS_eval l192 hr64
  rw [← hnr] at nrE szE
  have hrsp : st.data.regs.get64 .rsp = B0 m + BitVec.ofNat 64 8 := hV.rsp.trans (fB hN).symm
  have hr8 : st.data.regs.get64 .r8 = execP m := hV.r8
  have hm : Match (E216 m st.data (Host.addrOf (k + 241)).toBitVec) ST0 st.data := by
    match_with using [ST0, E216] [hrsp, hr8] []
  ok_split wT0_ok with a_k a_bx a_cx a_12 a_14 a_15 a_sp a_200 a_48 a_ww a_rg b_k b_bx b_12 b_14 b_15 b_di b_si b_sp
    b_48 b_ww b_rg
  have cfx : CallFrame m (F m) (ws m ++ LV m G Q Wp P cap) st.data :=
    ⟨fun p hp => (List.mem_append.mp hp).elim (hT.kk.cf.words p) (fun hp' => hT.fw p (by simpa using hp')),
      hT.kk.cf.df, hT.kk.cf.kept⟩
  walk_open hp wT0 hwf hV.pc hm [] [] as st1 hm1 hc1 hpc1
  · -- No rows: the dangling 8.
    have c : (SBool.cmp .eq .W64 (.bin .and .W64 szS szS) (.lit 0)).eval
        (E216 m st.data (Host.addrOf (k + 241)).toBitVec) = true := hc1.1
    simp only [SBool.eval, Sym.eval, szE, andz, ofNat_eq0 (by omega : 200 * nrows m < 2 ^ 64),
      decide_eq_true_eq] at c
    have hz : nrows m = 0 := by omega
    have hrg : wT0.S0.regions[0]? = some 760 := by rw [a_rg]; rfl
    have hk01 := hm1.kept hwf
    have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (B0 m) 752) := by
      have h' := hm1.sameOutside_range hwf a_ww (r := 0) (sz := 760) (lo := 0) (hi := 752) rfl
        (b0n.mono (by decide)) (by decide)
      simp only [BitVec.add_zero, Nat.sub_zero] at h'
      exact h'
    have cf1 := cfW cfx hm1 hwf a_ww rfl (by simp [wordsAvoid, sh, ws, LV, L14w, LOw, LSw, LPw])
      (by decide)
    have w40 := fword hm1 hwf rfl hrg (o := 40) (by decide)
    have w192 := fword hm1 hwf rfl hrg (o := 192) (by decide)
    rw [a_48] at w40
    rw [a_200] at w192
    have hT1 : TK D m G Q Wp P cap [(40, 8#64), (192, BitVec.ofNat 64 (nrows m))] [] st1.data := by
      refine TK.step h hT ⟨fun p hp => cf1.words p (List.mem_append_left _ hp), cf1.df, cf1.kept⟩ hk01 hf1
        fun p hp => ?_
      rcases List.mem_append.mp hp with hp | hp
      · exact cf1.words p (List.mem_append_right _ hp)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl
        · exact w40
        · rw [w192, hz]; rfl
    have hT1' := hT1.add0
    rw [List.nil_append, show (0 : Nat) = 200 * nrows m by omega] at hT1'
    refine .done _ ⟨8#64, hpc1, (hm1.regs .rsp _ a_sp).trans ((eval_ptr rfl 8).trans (fB hN)),
      (hm1.regs .r12 _ a_12).trans l184, (keepR' hm1 a_k (by simp)).trans hV.r13,
      (hm1.regs .r14 _ a_14).trans szE, (hm1.regs .r15 _ a_15).trans nrE, (hm1.regs .rbx _ a_bx).trans l192,
      hm1.regs .rcx _ a_cx, hT1'⟩
  · -- `__rust_alloc(200 nrows, 8)`.
    have c : (SBool.cmp .eq .W64 (.bin .and .W64 szS szS) (.lit 0)).eval
        (E216 m st.data (Host.addrOf (k + 241)).toBitVec) = false := hc1.1
    simp only [SBool.eval, Sym.eval, szE, andz, ofNat_eq0 (by omega : 200 * nrows m < 2 ^ 64),
      decide_eq_false_iff_not] at c
    have hrg : wT0.S1.regions[0]? = some 760 := by rw [b_rg]; rfl
    have hk01 := hm1.kept hwf
    have hk1 : Kept m.dmem st1.data.dmem := hk0.trans hk01
    have hsp1 : rspOf st1.data = R 752 m := (hm1.regs .rsp _ b_sp).trans (ptr0 rfl)
    have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (B0 m) 752) := by
      have h' := hm1.sameOutside_range hwf b_ww (r := 0) (sz := 760) (lo := 0) (hi := 752) rfl
        (b0n.mono (by decide)) (by decide)
      simp only [BitVec.add_zero, Nat.sub_zero] at h'
      exact h'
    have cf1 := cfW cfx hm1 hwf b_ww rfl (by simp [wordsAvoid, sh, ws, LV, L14w, LOw, LSw, LPw])
      (by decide)
    have w40 := fword hm1 hwf rfl hrg (o := 40) (by decide)
    rw [b_48] at w40
    have hT1 : TK D m G Q Wp P cap [(40, 8#64)] [] st1.data := by
      refine TK.step h hT ⟨fun p hp => cf1.words p (List.mem_append_left _ hp), cf1.df, cf1.kept⟩ hk01 hf1
        fun p hp => ?_
      rcases List.mem_append.mp hp with hp | hp
      · exact cf1.words p (List.mem_append_right _ hp)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        subst hp
        exact w40
    have hdi : RustAlloc.sizeOf st1.data = 200 * nrows m := by
      unfold RustAlloc.sizeOf
      rw [show reg st1.data .rdi = _ from hm1.regs .rdi _ b_di, szE, BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (by omega)
    have hal : RustAlloc.alignOf st1.data = 2 ^ (RustAlloc.alignOf st1.data).log2 := by
      unfold RustAlloc.alignOf
      rw [show reg st1.data .rsi = _ from hm1.regs .rsi _ b_si]
      show (BitVec.ofNat 64 8).toNat = 2 ^ (BitVec.ofNat 64 8).toNat.log2
      decide +kernel
    have hpre1 := rustAllocPre (rstk h) hsp1 hk1 (hm1.df.trans hT.kk.cf.df) hal
    refine call_leaf hpc1 hra hpre1 fun st2 hpc2 hsp2 hqq => ?_
    obtain ⟨hT2, hcs2⟩ := TK.alloc h hT1 (by simp) hsp1 hdi (by omega) hqq
    -- `wT1` to 249.
    have hk2 : Kept m.dmem st2.data.dmem := hT2.kk.cf.kept
    have hwf2 : (Env.ofMachine st2.data [(B0 m, 760)] (fun _ => 0) 0).WF :=
      Env.wf_of ⟨⟨b0m.of_kept hk2, b0n⟩, trivial⟩ (List.pairwise_singleton _ _)
    have hrsp2 : st2.data.regs.get64 .rsp = B0 m + BitVec.ofNat 64 8 := hsp2.trans (by rw [hsp1]; rfl)
    have hm2 : Match (Env.ofMachine st2.data [(B0 m, 760)] (fun _ => 0) 0) LayoutBuildTWalks.ST st2.data := by
      match_with using [LayoutBuildTWalks.ST] [hrsp2] []
    ok_split wT1_ok with c_cs c_cx c_sp c_200 c_ww c_rg
    walk_open hp wT1 hwf2 hpc2 hm2 [] [] as st3 hm3 hc3 hpc3
    · exfalso
      have c : (SBool.cmp .eq .W64 (.bin .and .W64 (.reg .rax) (.reg .rax)) (.lit 0)).eval
        (Env.ofMachine st2.data [(B0 m, 760)] (fun _ => 0) 0) = true := hc3.1
      simp only [SBool.eval, Sym.eval, andz, beq_iff_eq] at c
      exact hqq.2 c
    have hrg3 : wT1.S0.regions[0]? = some 760 := by rw [c_rg]; rfl
    have hk23 := hm3.kept hwf2
    have hf3 : SameOutside st2.data.dmem st3.data.dmem (InRange (B0 m) 752) := by
      have h' := hm3.sameOutside_range hwf2 c_ww (r := 0) (sz := 760) (lo := 0) (hi := 752) rfl
        (b0n.mono (by decide)) (by decide)
      simp only [BitVec.add_zero, Nat.sub_zero] at h'
      exact h'
    have cfx2 : CallFrame m (F m) (ws m ++ (LV m G Q Wp P cap ++ [(40, 8#64)])) st2.data :=
      ⟨fun p hp => (List.mem_append.mp hp).elim (hT2.kk.cf.words p) (hT2.fw p), hT2.kk.cf.df, hT2.kk.cf.kept⟩
    have cf3 := cfW cfx2 hm3 hwf2 c_ww rfl (by simp [wordsAvoid, sh, ws, LV, L14w, LOw, LSw, LPw])
      (by decide)
    have hcs3 := hm3.calleeSaved c_cs
    have w192 := fword hm3 hwf2 rfl hrg3 (o := 192) (by decide)
    rw [c_200] at w192
    have r15 : reg st2.data .r15 = BitVec.ofNat 64 (nrows m) := (hcs2 .r15 rfl).trans ((hm1.regs .r15 _ b_15).trans nrE)
    have hT3 : TK D m G Q Wp P cap [(40, 8#64), (192, BitVec.ofNat 64 (nrows m))] ([] ++ [(reg st2.data .rax,
        200 * nrows m)]) st3.data := by
      refine TK.step h hT2 ⟨fun p hp => cf3.words p (List.mem_append_left _ hp), cf3.df, cf3.kept⟩ hk23 hf3
        fun p hp => ?_
      rcases List.mem_append.mp hp with hp | hp
      · exact cf3.words p (List.mem_append_right _ (List.mem_append_left _ hp))
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl
        · exact cf3.words _ (List.mem_append_right _ (List.mem_append_right _ (by simp)))
        · exact w192.trans r15
    have c23 : ∀ q, calleeSaved q = true → reg st3.data q = reg st1.data q := fun q hq =>
      (hcs3 q hq).trans (hcs2 q hq)
    exact .done _ ⟨reg st2.data .rax, hpc3, (hm3.regs .rsp _ c_sp).trans ((eval_ptr rfl 8).trans (fB hN)),
      (c23 .r12 rfl).trans ((hm1.regs .r12 _ b_12).trans l184),
      (c23 .r13 rfl).trans ((keepR' hm1 b_k (by simp)).trans hV.r13),
      (c23 .r14 rfl).trans ((hm1.regs .r14 _ b_14).trans szE),
      (c23 .r15 rfl).trans ((hm1.regs .r15 _ b_15).trans nrE),
      (c23 .rbx rfl).trans ((hm1.regs .rbx _ b_bx).trans l192), hm3.regs .rcx _ c_cx, hT3⟩
  · -- The size check's trap: refuted by `Checks.inSz`.
    exfalso
    have c : (SBool.or (.cmp .ult .W64 (.load 1 192 8) (.lit 1337388945343942519))
        (.cmp .eq .W64 (.load 1 192 8) (.lit 1337388945343942519))).eval
          (E216 m st.data (Host.addrOf (k + 241)).toBitVec) = false := hc1.1
    simp only [SBool.eval, Sym.eval, l192, CmpOp.apply, low_W64] at c
    rcases Nat.lt_or_eq_of_le hrL with hl | hl
    · rw [ult_lit hl (by decide)] at c
      exact absurd c (by simp)
    · rw [hl] at c
      exact absurd c (by decide +kernel)

end

end

end X86.Pilot.LayoutBuild
