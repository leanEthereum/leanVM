module

public import X86.Pilot.AHxInvInv
public import X86.Auto.FInvDefs

/-!
# `cpu::execute::apply_hint`, arm 14 (`Inverse`)

`stepW` (`word_at`), then `w33`'s leaves: `word_at`'s box returned, the `Fault::OutOfMemory` tail (`oom`) when
`fp + dst` passes `MAX_CELLS`, the zero word put, or `F128::inv` and the inverse put (`invTail`). `body`: the arm's
`BodyOk`, given its callees' contracts.
-/

namespace X86.Pilot.AHxInv

open X86 X86.Sym X86.Code.F.Execute_apply_hint_73260f48 X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.ApplyHint
  X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsMemSpec X86.Pilot.ExecScalarsDec
  X86.Pilot.ExecScalarsCuts X86.Pilot.PBits X86.Pilot.PutModel X86.Cfg X86.Pilot.ExecPages

@[expose] public section

/-- `F128::inv`. -/
def invL : Label := "_RNvMNtNtCsfbRHrTo4UN0_17stable_primitives5field8gf2_64x2NtB2_4F1283inv"

/-- `w33`'s conditions: `word_at`'s tag, `fp + dst` past `MAX_CELLS`, the word zero. -/
def byteS : SBool := .not (.cmp .eq .W8 (.load 0 72 1) (.lit 0))
def ge2S : SBool := .not (.cmp .ult .W64 c2S (.lit 268435456))
def zeroS : SBool := .cmp .eq .W64 (.bin .or .W64 (.load 0 88 8) (.load 0 80 8)) (.lit 0)

variable [AllocModel] [XHostV]

omit [AllocModel] [XHostV] in
theorem invWin_nat {r x s : Nat} (g : s + 4088 ≤ r) (h : r - 392 ≤ x ∧ x < r - 392 + 184) :
    r - (s + 4088) ≤ x ∧ x < r - (s + 4088) + (s + 4096) := by
  have e : r - (s + 4088) + (s + 4096) = r + 8 := by
    rw [show s + 4096 = s + 4088 + 8 by rw [Nat.add_assoc], ← Nat.add_assoc, Nat.sub_add_cancel g]
  refine ⟨Nat.le_trans (Nat.sub_le_sub_left (Nat.le_trans (by decide) (Nat.le_add_left 4088 s)) r) h.1, ?_⟩
  rw [e]
  have h392 : 392 ≤ r := Nat.le_trans (Nat.le_trans (by decide) (Nat.le_add_left 4088 s)) g
  exact Nat.lt_of_lt_of_le h.2 (Nat.le_trans (Nat.add_le_add_left (by decide : 184 ≤ 392) _)
    (by rw [Nat.sub_add_cancel h392]; exact Nat.le_add_right r 8))

/-- `F128::inv`'s window lies in the arm's. -/
theorem invWin {m : MachineData} (hb : BP m) {a q : BitVec 64} (ha : a.toNat = (rspOf m).toNat - 392)
    (hn : NoWrap a 184) (h : InRange a 184 q) : Win m q := by
  obtain ⟨g1, g2, g3⟩ := geoW hb
  have wn : NoWrap (W (cStk - 8) m) (stack + cStk) := by have h := hb.mem.stk.wNw; rwa [cstk8] at h
  unfold Win
  rw [X86.Sym.inRange_iff wn, g1]
  rw [X86.Sym.inRange_iff hn, ha] at h
  have hc : cStk = 4096 := rfl
  rw [hc]
  exact invWin_nat g2 h

theorem stepE {k : Nat} (hp : Placed code k)
    (hfault : Spec (Labels.label WordAt.faultL) ExecFault.Pre ExecFault.Post)
    (hinv : Spec (Labels.label invL) X86.Auto.FInv.Pre F128Inv.Post) (hput : PutSpec) {m : MachineData}
    (hpre : ApplyHint.Pre m) (hb : BP m) {st : MachineState} (hA : A33 k m st) :
    Eventually (stepX) (fun s => s.pc = retOf m ∧ rspOf s.data = rspOf m + 8#64 ∧ Q m s.data) st := by
  have hs := hpre.stk
  obtain ⟨hR, hW, h0, w0⟩ := nats hs
  obtain ⟨hBm0, hBn⟩ := frame_ok hs
  obtain ⟨g1, g2, g3⟩ := geoW hb
  have hM := hb.mem
  have hc : cStk = 4096 := rfl
  have wn : NoWrap (W (cStk - 8) m) (stack + cStk) := by have h := hM.stk.wNw; rwa [cstk8] at h
  have hBm : Mapped st.data.dmem (R 208 m) 216 := hBm0.of_kept hA.cf.kept
  let E := Env.ofMachine st.data [(R 208 m, 216)] (fun _ => 0) (Host.addrOf (k + 45)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨hBm, hBn⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E S33 st.data := match_ofMachine ⟨rfl, trivial⟩
    ⟨hA.rsp.trans (eval_ptr rfl 8).symm, hA.r14.trans (eval_ptr rfl 72).symm, trivial⟩ trivial trivial trivial
  ok_split w33_ok with a0 sp0 pop0 ww0 rg0 sp1 ww1 rg1 di2 si2 dx2 cx2 sp2 pop2 ww2 rg2 di3 si3 sp3 r143 bp3 bx3
    r123 r133 r153 ra3 ww3 rg3
  have hd32 : (dstOf m).toNat < 2 ^ 32 := Print.wordN4_lt (hb.hMap.shift (o := 8) (n' := 4) (by decide))
  have hf32 : fpOf m < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have hc2v : c2S.eval E = BitVec.ofNat 64 (c2 m) := c2_eval hA.rbx hA.r15 hd32 hf32
  have hge2 : ge2S.eval E = decide (2 ^ 28 ≤ c2 m) := ge2_eval (E := E) (c := c2 m) (by unfold c2; omega) hc2v
  have hm72 : Mapped st.data.dmem (R 208 m + BitVec.ofNat 64 72) 8 :=
    (frame_part hBm hBn (Kept.refl _) (o := 72) (n := 8) (by decide) (by decide)).1
  have hl72 : (Sym.load 0 72 1).eval E = wordN st.data.dmem (R 208 m + BitVec.ofNat 64 72) 1 :=
    load_eqN (r := 0) rfl hBm (by decide)
  have hbyte : byteS.eval E = decide (2 ^ 28 ≤ c1 m) := by
    by_cases h : c1 m < 2 ^ 28
    · rw [byteS, byte_eval (v := 0) (by decide) (hl72.trans (wordN1_of_word hm72 (by decide) (hA.ok h).1)),
        decide_eq_false (show ¬(0 : Nat) ≠ 0 from fun h' => h' rfl), decide_eq_false (Nat.not_le.mpr h)]
    · rw [byteS, byte_eval (v := 1) (by decide)
        (hl72.trans (wordN1_of_word hm72 (by decide) (hA.err (Nat.le_of_not_lt h)).1)),
        decide_eq_true (show (1 : Nat) ≠ 0 by decide), decide_eq_true (Nat.le_of_not_lt h)]
  have hl80 : (Sym.load 0 80 8).eval E = word st.data.dmem (R 208 m + BitVec.ofNat 64 80) :=
    load_eq (r := 0) rfl hBm (by decide)
  have hl88 : (Sym.load 0 88 8).eval E = word st.data.dmem (R 208 m + BitVec.ofNat 64 88) :=
    load_eq (r := 0) rfl hBm (by decide)
  have hra : ∀ {d : DataMem}, SameOutside st.data.dmem d (fun _ => False) →
      word d (rspOf m) = word m.dmem (rspOf m) := fun hfw => by
    have e := hA.cf.word_at (o := 208) (v := word m.dmem (rspOf m)) (by simp [ApplyHint.ws])
    rw [r_add 208 m] at e
    exact (hfw.word fun _ _ h => h).trans e
  obtain ⟨hpops, hkeep⟩ := exit_regs hA.cf
  walk_open hp w33 hwf hA.pc hm [] [] as st1 hm1 hc1 hpc1
  · have hge : 2 ^ 28 ≤ c1 m := by
      have h : byteS.eval E = true := hc1.1; rw [hbyte] at h; exact of_decide_eq_true h
    obtain ⟨-, hbox⟩ := hA.err hge
    have hfw : SameOutside st.data.dmem st1.data.dmem (fun _ => False) :=
      (hm1.sameOutside_within hwf ww0).mono fun q ⟨p, hp, _⟩ => by simp at hp
    have hax : reg st1.data .rax = word st.data.dmem (R 208 m + BitVec.ofNat 64 80) := (hm1.regs .rax _ a0).trans hl80
    exact .done _ ⟨exit_ret (r := 0) rfl hBm (o := 208) (by decide) (hA.cf.word_at (by simp [ApplyHint.ws])) hpc1,
      exit_rsp hm1 rfl sp0 (k := 216) (by rw [← r_add 208 m, BitVec.add_assoc, ← BitVec.ofNat_add]),
      fun _ => by rw [hax]; exact hbox.keep hfw (hm1.kept hwf), fun h => absurd h (Nat.not_lt.mpr hge),
      fun h => absurd h (Nat.not_lt.mpr hge), exit_saved hm1 rfl hBm pop0 hpops hkeep, hm1.df.trans hA.cf.df⟩
  · have hlt1 : c1 m < 2 ^ 28 := by
      have h : byteS.eval E = false := hc1.2.1; rw [hbyte] at h; exact Nat.lt_of_not_le (of_decide_eq_false h)
    have hfw : SameOutside st.data.dmem st1.data.dmem (fun _ => False) :=
      (hm1.sameOutside_within hwf ww1).mono fun q ⟨p, hp, _⟩ => by simp at hp
    have hge2' : 2 ^ 28 ≤ c2 m := by
      have h : ge2S.eval E = true := hc1.1; rw [hge2] at h; exact of_decide_eq_true h
    have hcf1 : CallFrame m (R 208 m) (ApplyHint.ws m) st1.data :=
      hA.cf.walk hm1 hwf ww1 (r := 0) (sz := 216) rfl rfl fun q hq => by simp at hq
    have hsp1 : rspOf st1.data = R 208 m + BitVec.ofNat 64 8 := (hm1.regs .rsp _ sp1).trans (eval_ptr rfl 8)
    have hk1 : Kept m.dmem st1.data.dmem := hA.cf.kept.trans (hm1.kept hwf)
    have hf1 : SameOutside m.dmem st1.data.dmem (Win m) :=
      ((hA.ok hlt1).2.2.2.trans hfw).mono fun q h => h.elim id False.elim
    exact (oom hp hfault hs hpc1 hsp1 hcf1).mono fun st' ⟨hpc', hsp', ho⟩ => ⟨hpc', hsp',
      fun h => absurd hlt1 (Nat.not_lt.mpr h), fun _ _ => oomW hM hk1 hf1 ho,
      fun _ h => absurd h (Nat.not_lt.mpr hge2'),
      ho.2.2.2.2.2.2.1, ho.2.2.2.2.2.2.2.2⟩
  · have hlt1 : c1 m < 2 ^ 28 := by
      have h : byteS.eval E = false := hc1.2.2.1; rw [hbyte] at h; exact Nat.lt_of_not_le (of_decide_eq_false h)
    have hlt2 : c2 m < 2 ^ 28 := by
      have h : ge2S.eval E = false := hc1.2.1; rw [hge2] at h; exact Nat.lt_of_not_le (of_decide_eq_false h)
    obtain ⟨-, h80, h88, hfo⟩ := hA.ok hlt1
    have hz : zeroS.eval E = true := hc1.1
    rw [zeroS, zero_eval (hl80.trans h80) (hl88.trans h88)] at hz
    have hv0 : vE m = (0#64, 0#64) := Prod.ext (of_decide_eq_true hz).1 (of_decide_eq_true hz).2
    have hxo : xOf m = (0#64, 0#64) := by unfold xOf; simp only [hv0, ↓reduceIte]
    have hfw : SameOutside st.data.dmem st1.data.dmem (fun _ => False) :=
      (hm1.sameOutside_within hwf ww2).mono fun q ⟨p, hp, _⟩ => by simp at hp
    have hsp1 : rspOf st1.data = rspOf m := (hm1.regs .rsp _ sp2).trans ((eval_ptr rfl 208).trans (r_add 208 m))
    have hdi1 : reg st1.data .rdi = MOf m := (hm1.regs .rdi _ di2).trans hA.rbp
    have hsi1 : reg st1.data .rsi = BitVec.ofNat 64 (c2 m) := by
      refine (hm1.regs .rsi _ si2).trans ?_
      show UnOp.apply .trunc .W32 (c2S.eval E) = _
      rw [hc2v, Store.trunc32, BitVec.toNat_ofNat]
      congr 1
      omega
    have hc2n : (reg st1.data .rsi).toNat = c2 m := by rw [hsi1, BitVec.toNat_ofNat]; omega
    have e1 : reg st1.data .rdx = 0#64 := (hm1.regs .rdx _ dx2).trans rfl
    have e2 : reg st1.data .rcx = 0#64 := (hm1.regs .rcx _ cx2).trans rfl
    have hv : (reg st1.data .rdx, reg st1.data .rcx) = xOf m := by rw [hxo, e1, e2]
    refine (AHx.tailPut hput hM hpc1 hsp1 hdi1 (by rw [hc2n]; omega) (exit_saved hm1 rfl hBm pop2 hpops hkeep)
      (hm1.df.trans hA.cf.df) (hra hfw) ((hfo.trans hfw).mono fun q h => h.elim id False.elim)
      (hA.cf.kept.trans (hm1.kept hwf)) (by rw [hc2n, hv]; exact hb.fit hlt1 hlt2)).mono
      fun s ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, fun h => absurd hlt1 (Nat.not_lt.mpr h),
        fun _ h => absurd hlt2 (Nat.not_lt.mpr h), fun _ _ mw hpm => h3 mw (by rw [hc2n, hv]; exact hpm), h4⟩
  have hlt1 : c1 m < 2 ^ 28 := by
    have h : byteS.eval E = false := hc1.2.2.1; rw [hbyte] at h; exact Nat.lt_of_not_le (of_decide_eq_false h)
  have hlt2 : c2 m < 2 ^ 28 := by
    have h : ge2S.eval E = false := hc1.2.1; rw [hge2] at h; exact Nat.lt_of_not_le (of_decide_eq_false h)
  obtain ⟨-, h80, h88, hfo⟩ := hA.ok hlt1
  have hnz : vE m ≠ (0#64, 0#64) := by
    have hz : zeroS.eval E = false := hc1.1
    rw [zeroS, zero_eval (hl80.trans h80) (hl88.trans h88)] at hz
    intro h
    exact absurd ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩ (of_decide_eq_false hz)
  have hk1 : Kept m.dmem st1.data.dmem := hA.cf.kept.trans (hm1.kept hwf)
  have hfw : SameOutside st.data.dmem st1.data.dmem (InRange (R 208 m) 8) :=
    (frR hm1 hwf ww3 (r := 0) rfl rfl).mono fun q ⟨p, hp, h1, h2⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp
      have hBn' := hBn
      unfold NoWrap at hBn'
      rw [X86.Sym.inRange_iff (by omega)]
      dsimp only at h1 h2
      omega
  have hf1 : SameOutside m.dmem st1.data.dmem (Win m) :=
    (hfo.trans hfw).mono fun q h => h.elim id fun h => w224_win hM (inW0 hs (by decide) h)
  have hcf1 : CallFrame m (R 208 m) (ApplyHint.ws m) st1.data :=
    hA.cf.walk hm1 hwf ww3 (r := 0) (sz := 216) rfl rfl fun q hq hne => absurd (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rw [hq]) hne
  have hsp1 : rspOf st1.data = R 208 m := by reg_fast [] []
  have lW : (F128Inv.W st1.data).toNat = (rspOf m).toNat - 392 := by
    unfold F128Inv.W; rw [hsp1, toNat_below (by rw [hR]; omega_only [g2, hc]), hR]; omega_only [g2]
  have nW : NoWrap (F128Inv.W st1.data) 192 := by unfold NoWrap; rw [lW]; omega_only [g2, g3, g1, hc]
  have aiW : ∀ {a : BitVec 64} {n : Nat}, Apart a n (W (cStk - 8) m) (stack + cStk) →
      Apart a n (F128Inv.W st1.data) 192 := fun h =>
    LogBelow.apart_in h (by rw [lW, g1]; omega_only [g2]) (by rw [lW, g1]; omega_only [g2, hc])
  have hby : ∀ {a : BitVec 64} {bs : List UInt8}, BytesAt m.dmem a bs → NoWrap a bs.length →
      Apart a bs.length (W (cStk - 8) m) (stack + cStk) → BytesAt st1.data.dmem a bs := fun hbs hn hA' i hi =>
    (hf1 _ (not_inRange_of_apart hA' hn wn hi)).trans (hbs i hi)
  have hP : F128Inv.Pre st1.data := ⟨by rw [hsp1, hR]; omega_only [g2, hc], by rw [hsp1, hR]; have := hM.al; omega,
    mapped_sub (hM.stk.wMap.of_kept hk1) hM.stk.wNw (by rw [lW, g1]; omega_only [g2])
      (by rw [lW, g1]; omega_only [g2, hc]), nW, hby hb.gAt hb.gNw hb.gW, hb.gNw, hb.gAl, aiW hb.gW,
    hby hb.tAt hb.tNw hb.tW, hb.tNw, aiW hb.tW⟩
  have hc0 : F128Inv.c0Of st1.data = (vE m).1 := (hm1.regs .rdi _ di3).trans (hl80.trans h80)
  have hc1' : F128Inv.c1Of st1.data = (vE m).2 := (hm1.regs .rsi _ si3).trans (hl88.trans h88)
  have hfm : word128 st1.data.dmem FieldMul.tableAddr = word128 m.dmem FieldMul.tableAddr := by
    have k : ∀ o, o + 8 ≤ 16 → word st1.data.dmem (FieldMul.tableAddr + BitVec.ofNat 64 o) =
        word m.dmem (FieldMul.tableAddr + BitVec.ofNat 64 o) := fun o ho =>
      hf1.word fun i hi h => not_inRange_of_apart hb.fmW hb.fmN wn (i := o + i) (by omega_only [ho, hi])
        (by rw [BitVec.ofNat_add, ← BitVec.add_assoc]; exact h)
    unfold word128
    rw [k 8 (by decide), ← BitVec.add_zero FieldMul.tableAddr, k 0 (by decide)]
  have hP2 : X86.Auto.FInv.Pre st1.data :=
    ⟨hP, hb.fmM.of_kept hk1, hfm.trans hb.fmV, hb.fmN, hb.fmA, aiW hb.fmW⟩
  refine CallFrame.step hcf1 hpc1 hinv hP2 (X := InRange (F128Inv.W st1.data) 184)
    (fun d' hq => ⟨hq.2.2.1, hq.2.2.2⟩) (fun p hp j hj hx => ?_) fun st2 hpc2 hsp2 hq hcf2 hcs2 => ?_
  · obtain ⟨e, h1, h2⟩ := wnat hs hp hj
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
    rw [X86.Sym.inRange_iff (nW.mono (by decide)), e, lW] at hx
    omega
  have hf2 : SameOutside m.dmem st2.data.dmem (Win m) := (hf1.trans (hq.2.2.1.mono fun q h =>
    invWin hb lW (nW.mono (by decide)) h)).mono fun q h => h.elim id id
  refine invTail hp hput hpre hb hlt1 hlt2 hnz hpc2 (by rw [hsp2, hsp1]) hcf2
    ((hcs2 .rbp rfl).trans ((hm1.regs .rbp _ bp3).trans hA.rbp))
    ((hcs2 .r14 rfl).trans ((hm1.regs .r14 _ r143).trans hc2v)) (by rw [← hc0, ← hc1']; exact hq.1)
    (by rw [← hc0, ← hc1']; exact hq.2.1) hf2

/-- **Arm 14**: `Inverse` puts its cell's inverse (zero for zero). -/
theorem body {k : Nat} (hp : Placed code k) (hwa : Spec (Labels.label KWordAt.waL) WordAt.Pre WordAt.Post)
    (hfault : Spec (Labels.label WordAt.faultL) ExecFault.Pre ExecFault.Post)
    (hinv : Spec (Labels.label invL) X86.Auto.FInv.Pre F128Inv.Post) (hput : PutSpec) : BodyOk k 14 BP Q :=
  fun _ hpre hb _ ha => (stepW hp hwa hpre hb ha).bind fun _ hA => stepE hp hfault hinv hput hpre hb hA

end

end X86.Pilot.AHxInv
