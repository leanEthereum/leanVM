module

public import X86.Pilot.NewCall0CSteps38
public import X86.Pilot.NewCall0CRa
public import X86.Pilot.NewCall0CSteps6
public import X86.Pilot.NewCall0CW1869
import all X86.Pilot.NewCall0CW1869
public meta import X86.Code.F.New_call
public meta import X86.Sym

/-!
# `New_call`: the summary stored, the point's copy allocated (1869)

`s1869`: the summary's words to frame 336..416 (`gs_mk`: `TF` to `GS`); `point.len() * 16` overflowing traps (never:
the point's capacity bounds it, `ov_eval`); an empty point to 1901, else `__rust_alloc(16 len, 8)` to 1897.
-/

namespace X86.Pilot.NewCall0CSteps39

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call X86.Pilot.NewCall0Model
  X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0CCuts X86.Pilot.NewCall0CComp X86.Pilot.NewCall0CKit
  X86.Pilot.NewCall0CW1869 X86.Pilot.NewCall0CModel X86.Pilot.NewCall0XKit X86.Pilot.PushKit
  X86.Pilot.NewCall0CSteps6

@[expose] public section

/-- `len * 16` overflowing `isize` (`len >> 60` nonzero or `len << 4` above `2 ^ 63 - 8`), false below `2 ^ 59`. -/
theorem ov_eval [Labels] {E : Env} {X : Sym} (h : (X.eval E).toNat < 2 ^ 59) :
    (SBool.cmp .eq .W8 (.bin .or .W8 (.bin .merge .W8 (.lit 9223372036854775800)
      (.ite (.and (.not (.cmp .ult .W64 (.bin .shl .W64 X (.lit 4)) (.lit 9223372036854775800)))
        (.not (.cmp .eq .W64 (.bin .shl .W64 X (.lit 4)) (.lit 9223372036854775800)))) (.lit 1) (.lit 0)))
      (.bin .merge .W8 (.bin .shr .W64 X (.lit 60))
        (.ite (.not (.cmp .eq .W64 (.bin .shr .W64 X (.lit 60)) (.lit 0))) (.lit 1) (.lit 0)))) (.lit 0)).eval E =
      true := by
  show CmpOp.apply .eq .W8 (BinOp.apply .or .W8 (BinOp.apply .merge .W8 (BitVec.ofNat 64 9223372036854775800)
    (if (!(CmpOp.apply .ult .W64 (BinOp.apply .shl .W64 (X.eval E) (BitVec.ofNat 64 4))
      (BitVec.ofNat 64 9223372036854775800)) && !(CmpOp.apply .eq .W64 (BinOp.apply .shl .W64 (X.eval E)
      (BitVec.ofNat 64 4)) (BitVec.ofNat 64 9223372036854775800))) = true then BitVec.ofNat 64 1
      else BitVec.ofNat 64 0)) (BinOp.apply .merge .W8 (BinOp.apply .shr .W64 (X.eval E) (BitVec.ofNat 64 60))
    (if (!(CmpOp.apply .eq .W64 (BinOp.apply .shr .W64 (X.eval E) (BitVec.ofNat 64 60)) (BitVec.ofNat 64 0))) = true
      then BitVec.ofNat 64 1 else BitVec.ofNat 64 0))) (BitVec.ofNat 64 0) = true
  generalize X.eval E = x at h ⊢
  have hsh : BinOp.apply .shl .W64 x (BitVec.ofNat 64 4) = BitVec.ofNat 64 (x.toNat * 2 ^ 4) := by
    have e := shl_ofNat x.toNat (s := 4) (by decide)
    rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at e
  have hu : CmpOp.apply .ult .W64 (BitVec.ofNat 64 (x.toNat * 2 ^ 4)) (BitVec.ofNat 64 9223372036854775800) = true := by
    simp only [CmpOp.apply, low_W64, BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq]
    rw [Nat.mod_eq_of_lt (a := x.toNat * 2 ^ 4) (by show _ < 2 ^ 64; omega_only [h]),
      Nat.mod_eq_of_lt (a := 9223372036854775800) (by decide)]
    omega_only [h]
  have hc : shiftCount .W64 (BitVec.ofNat 64 60) = 60 := by decide
  have hs : BinOp.apply .shr .W64 x (BitVec.ofNat 64 60) = BitVec.ofNat 64 0 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BinOp.apply, low_W64, ext_W64, hc, BitVec.toNat_ofNat, Nat.zero_mod]
    show (x >>> 60).toNat = 0
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    exact Nat.div_eq_of_lt (by omega_only [h])
  have he : CmpOp.apply .eq .W64 (BitVec.ofNat 64 0) (BitVec.ofNat 64 0) = true := by decide
  rw [hsh, hu, hs, he]
  simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  decide

variable [AllocModel] [XHost] {m : MachineData} {i : Nat} {d0 : DataMem}

omit [AllocModel] [XHost] in
theorem lsym [Labels] {S : SState} {E : Env} {o : Nat} {v : Sym} (h : loadSym S.mem 0 o 8 = v) :
    (loadSym S.mem 0 o 8).eval E = v.eval E := by
  rw [h]

/-- **The summary stored**: `TF` to `GS` through frame writes from 8 on missing 40..48 and 56..72, the summary's words
written as the binary stores them. -/
theorem gs_mk (hpre : Pre m) {pt : List E} {st st1 : MachineState} (hB : CB m i d0 st) (h : TF m i d0 pt st)
    {Y : BitVec 64 → Prop} (hf : SameOutside st.data.dmem st1.data.dmem Y)
    (hY : ∀ q, Y q → (R m).toNat + 8 ≤ q.toNat ∧ q.toNat < (R m).toNat + 3392 ∧
      ¬((R m).toNat + 40 ≤ q.toNat ∧ q.toNat < (R m).toNat + 48 ∨ (R m).toNat + 56 ≤ q.toNat ∧
        q.toNat < (R m).toNat + 72))
    (hk : Kept st.data.dmem st1.data.dmem) (hlv : live st1.data.dmem = live st.data.dmem)
    (hbx : st1.data.regs.get64 .rbx = st.data.regs.get64 .rbx)
    (w336 : word st1.data.dmem (vA m 336) = BitVec.ofNat 64 6)
    (w344 : word st1.data.dmem (vA m 344) = st.data.regs.get64 .rbx)
    (w352 : word st1.data.dmem (vA m 352) = BitVec.ofNat 64 6)
    (w360 : word st1.data.dmem (vA m 360) = st.data.regs.get64 .r14)
    (w368 : word st1.data.dmem (vA m 368) = word st.data.dmem (vA m 56))
    (w376 : word st1.data.dmem (vA m 376) = st.data.regs.get64 .rbp)
    (w384 : word st1.data.dmem (vA m 384) = word st.data.dmem (vA m 64))
    (w392 : word st1.data.dmem (vA m 392) = word st.data.dmem (vA m 72)) : GS m i d0 pt st1 := by
  have kf : ∀ o, (40 ≤ o ∧ o + 8 ≤ 48 ∨ 56 ≤ o ∧ o + 8 ≤ 72) →
      word st1.data.dmem (vA m o) = word st.data.dmem (vA m o) := fun o ho =>
    fw_keep hpre hf (by omega) fun q hq => by have := (hY q hq).2.2; omega
  have kb : ∀ {p : BitVec 64} {N : Nat}, FB d0 st.data.dmem p N → ∀ q, InRange p N q →
      st1.data.dmem.get? q = st.data.dmem.get? q := fun hF q hq => hf q fun hy => by
    have h1 := fresh_out hpre hB hF.fresh hq
    have h2 := hY q hy
    omega
  have hlen : pt.length < 2 ^ 64 := by
    have h1 := h.vf.le
    have h2 := h.vf.cap
    omega
  have hc : capAt st1.data.dmem (vA m 360) = capAt st.data.dmem (vA m 480) :=
    congrArg BitVec.toNat (w360.trans h.r14)
  have hp : ptrAt st1.data.dmem (vA m 360) = ptrAt st.data.dmem (vA m 480) := by
    unfold PushKit.ptrAt
    rw [vA_add, vA_add]
    exact w368.trans h.w56
  have hl : lenAt st1.data.dmem (vA m 360) = lenAt st.data.dmem (vA m 480) := by
    rw [h.vf.len]
    unfold lenAt
    rw [vA_add]
    show (word st1.data.dmem (vA m 376)).toNat = _
    rw [w376, h.rbp, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen]
  refine ⟨h.rp, (h.vf.toVH.toG).copy hc hp hl hk fun _ => congrFun hlv _, ?_, fun h0 => ?_, w336, w352,
    fun k hk => ?_, by rw [w344]; exact h.blk.keep hk (congrFun hlv _), w384.trans h.w64, w392.trans h.w72,
    (kf 56 (by decide)).trans w368.symm, (kf 64 (by decide)).trans h.w64, hbx.trans w344.symm,
    (kf 40 (by decide)).trans h.w40⟩
  · rw [hp, elems_keep hf fun j hj hq => ?_]
    · exact h.vf.el
    · have hle := h.vf.le
      have h0 : capAt st.data.dmem (vA m 480) ≠ 0 := by
        intro e
        rw [e] at hle
        have : pt.length = 0 := by omega
        rw [this] at hj
        omega
      have hF := h.vf.blk h0
      have hnw := hF.nw
      unfold NoWrap at hnw
      have hin : InRange (ptrAt st.data.dmem (vA m 480)) (capAt st.data.dmem (vA m 480) * 16)
          (ptrAt st.data.dmem (vA m 480) + BitVec.ofNat 64 j) := inRange_add hF.nw (by omega)
      have h1 := fresh_out hpre hB hF.fresh hin
      have h2 := hY _ hq
      omega
  · rw [hc] at h0 ⊢
    rw [hp, w344]
    exact h.vf.apR h0
  · rw [w344, ← h.rw k hk]
    refine word_congr fun t ht => ?_
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact kb h.blk _ (inRange_add h.blk.nw (by omega))

/-- **A write `GS` survives**: to a byte not data memory, to the registry, or to the stack window off the summary's
words. -/
theorem gsok_of (hpre : Pre m) (hk0 : Kept m.dmem d0) {pt : List E} {st : MachineState}
    (hkm : Kept m.dmem st.data.dmem) (h : GS m i d0 pt st) {q : BitVec 64}
    (hq : st.data.dmem.get? q = none ∨ InRange base size q ∨
      ((Z m).toNat ≤ q.toNat ∧ q.toNat < (R m).toNat + 3392 ∧
        ¬((R m).toNat + 40 ≤ q.toNat ∧ q.toNat < (R m).toNat + 48 ∨ (R m).toNat + 56 ≤ q.toNat ∧
    q.toNat < (R m).toNat + 72) ∧
        ¬((R m).toNat + 336 ≤ q.toNat ∧ q.toNat < (R m).toNat + 400))) : GSok m st.data.dmem q := by
  obtain ⟨g0, -, g2, g3, g4, -, -⟩ := geo hpre
  have hK : KS = 65536 := rfl
  have kG := hpre.kG
  unfold Apart at kG
  have hbn := base_nw (self := ‹AllocModel›)
  unfold NoWrap at hbn
  obtain ⟨hmR, hnR⟩ := mapR hpre hkm
  have hnR' := hnR
  unfold NoWrap at hnR'
  have fz : ∀ {p : BitVec 64} {n : Nat}, (∀ j < n, d0.get? (p + BitVec.ofNat 64 j) = none) → InRange p n q →
      ¬((Z m).toNat ≤ q.toNat ∧ q.toNat < (R m).toNat + 3392) := fun hf hin hz => by
    have hzq : InRange (Z m) (stack + KS + 8) q := by
      rw [inRange_iff g4]
      omega
    have := STKAt.mapped_in (hpre.kMap.of_kept hk0) hzq
    rw [fresh_at hf hin] at this
    exact absurd this (by decide)
  have rgo : ∀ {p : BitVec 64} {n : Nat}, NoWrap p n → Apart p n base size → InRange base size q →
      ¬InRange p n q := fun hnw ha hb hin => by
    unfold NoWrap at hnw
    unfold Apart at ha
    rw [inRange_iff hbn] at hb
    rw [inRange_iff hnw] at hin
    omega
  rcases hq with hq | hq | hq
  · have nm : ∀ {b : BitVec 64} {n : Nat}, Mapped st.data.dmem b n → ¬InRange b n q := fun hM hin => by
      have := STKAt.mapped_in hM hin
      rw [hq] at this
      exact absurd this (by decide)
    refine ⟨fun hc => nm hmR (by rw [inRange_iff hnR']; omega), fun hc => nm hmR (by rw [inRange_iff hnR']; omega),
      fun h0 => nm (h.vg.blk h0).map, nm h.blk.map⟩
  · have hq' := hq
    rw [inRange_iff hbn] at hq'
    refine ⟨fun hc => by omega_only [hc, hq', kG, g0, g2, g3, hK],
      fun hc => by omega_only [hc, hq', kG, g0, g2, g3, hK],
      fun h0 => rgo (h.vg.blk h0).nw (h.vg.blk h0).rg hq, rgo h.blk.nw h.blk.rg hq⟩
  · exact ⟨hq.2.2.1, hq.2.2.2, fun h0 hin => fz (h.vg.blk h0).fresh hin ⟨hq.1, hq.2.1⟩,
      fun hin => fz h.blk.fresh hin ⟨hq.1, hq.2.1⟩⟩

/-- **From 1869**: the summary stored; an empty point to 1901, else `__rust_alloc(16 len, 8)` to 1897. -/
theorem s1869 {k : Nat} (hp : Placed code k)
    (hra : Spec (Labels.label "_RNvCseLJZi906U4A_7___rustc12___rust_alloc") RustAlloc.Pre
      (MallocKit.NonNull RustAlloc.Post)) : S1869 k := by
  intro m hpre hc i d0 _ st h0 hX
  obtain ⟨g0, -, g2, g3, g4, g5, g6⟩ := geo hpre
  have hK : KS = 65536 := rfl
  obtain ⟨hmR, -⟩ := mapR hpre hX.cb.cf.kept
  obtain ⟨pt, hT⟩ := hX.tf
  have hlt : pt.length < 2 ^ 59 := by
    have h1 := hT.vf.le
    have h2 := hT.vf.cap
    omega
  have hbp : st.data.regs.get64 .rbp = BitVec.ofNat 64 pt.length := hT.rbp
  let E := Env.ofMachine st.data [(R m, 3392)] (fun _ => 0) (Host.addrOf (k + 1897)).toBitVec
  have hwf : E.WF := env0 hpre hX.cb.cf.kept _
  have hm : Match E S1869c st.data := by
    have h0' : Match E (init [3392] [(.r13, .ptr 0 1232), (.rsp, .ptr 0 16)]) st.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨hX.r13.trans (eval_ptr rfl 1232).symm,
        hX.cb.rsp.trans (eval_ptr rfl 16).symm, trivial⟩ trivial trivial trivial
    exact h0'.withAlign (r := 0) (k := 4) (by rw [Env.base_eq (b := R m) (n := 3392) rfl]; omega_only [g5])
  have hov : ((Sym.reg .rbp).eval E).toNat < 2 ^ 59 := by
    show (st.data.regs.get64 .rbp).toNat < _
    rw [hbp, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by show _ < 2 ^ 64; omega)]
    exact hlt
  have hsh : BinOp.apply .shl .W64 (st.data.regs.get64 .rbp) (BitVec.ofNat 64 4) =
      BitVec.ofNat 64 (pt.length * 16) := by
    rw [hbp, shl_ofNat _ (by decide)]
  ok_split w1869c_ok with kp0 di0 r130 sp0 a408 a400 a392 a384 a376 a368 a360 a352 a344 a336 rg0 ww0
    kp1 di1 r131 sp1 b408 b400 b392 b384 b376 b368 b360 b352 b344 b336 rg1 ww1
    kp2 si2 di2 r132 sp2 ra2 c408 c400 c392 c384 c376 c368 c360 c352 c344 c336 rg2 ww2
  have ld : ∀ o, o + 8 ≤ 3392 → (Sym.load 0 o 8).eval E = word st.data.dmem (vA m o) := fun o ho =>
    load_eq (r := 0) rfl hmR ho
  walk_open hp w1869c hwf hX.pc hm [↓ov_eval hov, Bool.not_true, Bool.false_eq_true, hsh, andW] [hlt]
    as st1 hm1 hc1 hpc1
  · -- an empty point: to 1901
    have hz : pt.length = 0 := by leaf_only hc1 [↓ov_eval hov, Bool.not_true, Bool.false_eq_true, hsh, andW] [hlt]
    have hf1 := frR hm1 hwf ww1 (r := 0) rfl (by decide)
    have hr0 : w1869c.S1.regions[0]? = some 3392 := by rw [rg1]; rfl
    have ww : ∀ o, o + 8 ≤ 3392 → word st1.data.dmem (R m + BitVec.ofNat 64 o) =
        (loadSym w1869c.S1.mem 0 o 8).eval E := fun o ho => Sym.Match.word hm1 hwf hr0 rfl ho
    refine .done _ (.inl ⟨hpc1, cb_walk hpre hX.cb hm1 hwf ww1 rfl (by decide)
      ((reg_of hm1 sp1).trans (eval_ptr rfl 16)), (reg_of hm1 r131).trans (eval_ptr rfl 1232), pt,
      gs_mk hpre hX.cb hT hf1 (fun q hq => ?_) (hm1.kept hwf) (fw_lv hpre (lim := [(0, 336, 416)]) (by decide) hf1)
        (reg_all hm1 kp1 (q := .rbx) (by simp)) ((ww 336 (by decide)).trans (lsym b336))
        ((ww 344 (by decide)).trans (lsym b344)) ((ww 352 (by decide)).trans (lsym b352))
        ((ww 360 (by decide)).trans (lsym b360)) ((ww 368 (by decide)).trans ((lsym b368).trans (ld 56 (by decide))))
        ((ww 376 (by decide)).trans (lsym b376)) ((ww 384 (by decide)).trans ((lsym b384).trans (ld 64 (by decide))))
        ((ww 392 (by decide)).trans ((lsym b392).trans (ld 72 (by decide)))),
      (reg_all hm1 kp1 (q := .rbp) (by simp)).trans hbp, hz⟩)
    have := inLim (lo := 336) (hi := 416) (by decide) hq
    omega
  · -- `__rust_alloc(16 len, 8)`: to 1897
    have hnz : pt.length ≠ 0 := by leaf_only hc1 [↓ov_eval hov, Bool.not_true, Bool.false_eq_true, hsh, andW] [hlt]
    have hf1 := frR hm1 hwf ww2 (r := 0) rfl (by decide)
    have hk1 := hm1.kept hwf
    have hr0 : w1869c.S2.regions[0]? = some 3392 := by rw [rg2]; rfl
    have ww : ∀ o, o + 8 ≤ 3392 → word st1.data.dmem (R m + BitVec.ofNat 64 o) =
        (loadSym w1869c.S2.mem 0 o 8).eval E := fun o ho => Sym.Match.word hm1 hwf hr0 rfl ho
    have hG1 : GS m i d0 pt st1 := gs_mk hpre hX.cb hT hf1 (fun q hq => by
        have := inLim_two hq
        omega) hk1 (fw_lv hpre (lim := [(0, 8, 16), (0, 336, 416)]) (by decide) hf1)
      (reg_all hm1 kp2 (q := .rbx) (by simp)) ((ww 336 (by decide)).trans (lsym c336))
      ((ww 344 (by decide)).trans (lsym c344)) ((ww 352 (by decide)).trans (lsym c352))
      ((ww 360 (by decide)).trans (lsym c360)) ((ww 368 (by decide)).trans ((lsym c368).trans (ld 56 (by decide))))
      ((ww 376 (by decide)).trans (lsym c376)) ((ww 384 (by decide)).trans ((lsym c384).trans (ld 64 (by decide))))
      ((ww 392 (by decide)).trans ((lsym c392).trans (ld 72 (by decide))))
    have hkm1 : Kept m.dmem st1.data.dmem := hX.cb.k0.trans (hX.cb.kp.trans hk1)
    refine ra_call hra hpre hX.cb (lim := [(0, 8, 16), (0, 336, 416)]) (by decide) hf1 hk1 hm1.df
      ((reg_of hm1 sp2).trans (eval_ptr rfl 8)) (n := pt.length * 16) (by omega) (by omega)
      ((reg_of hm1 di2).trans hsh)
      ((reg_of hm1 si2).trans (by rfl)) hpc1
      fun st2 hpc2 hB2 hcs hFB2 hnz2 hfa hlv hk2 hfine hco => .done _ (.inr ?_)
    have hG2 : GS m i d0 pt st2 := hG1.keep hpre hfine (fun q hq => gsok_of hpre hX.cb.k0 hkm1 hG1 (by
        rcases hq with hq | hq | hq
        · exact .inl (fresh_at hfa hq)
        · exact .inr (.inl hq)
        · exact .inr (.inr ⟨by omega_only [hq, g0, g2, g3, hK], by omega_only [hq], by omega_only [hq],
            by omega_only [hq]⟩))) hk2 (fun q hq => hlv q fun e => by
        have h3 := hfa 0 (by omega)
        rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, ← e] at h3
        rw [h3] at hq
        exact absurd hq (by decide)) (hcs .rbx rfl)
    have k2 : ∀ o, 16 ≤ o → o + 8 ≤ 3392 → word st2.data.dmem (vA m o) = word st1.data.dmem (vA m o) :=
      fun o h1 h2 => fw_keep hpre hco h2 fun q hq => by omega
    obtain ⟨hc2, hp2, -⟩ := hdr_eq (m := m) (d := st1.data.dmem) (d' := st2.data.dmem) (o := 360) (o' := 360)
      (k2 360 (by decide) (by decide)) (k2 368 (by decide) (by decide)) (k2 376 (by decide) (by decide))
    refine ⟨hpc2, hB2, (hcs .r13 rfl).trans ((reg_of hm1 r132).trans (eval_ptr rfl 1232)), pt, hG2,
      (hcs .rbp rfl).trans ((reg_all hm1 kp2 (q := .rbp) (by simp)).trans hbp), by omega, hFB2, hnz2,
      fun h0 => ?_, ?_⟩
    · rw [hc2] at h0 ⊢
      rw [hp2]
      exact (blk_ra hpre hX.cb.k0 (hG1.vg.blk h0) (by omega) hFB2.nw hfa hlv hfine hk2).2.2.symm
    · rw [k2 344 (by decide) (by decide)]
      exact (blk_ra hpre hX.cb.k0 hG1.blk (by omega) hFB2.nw hfa hlv hfine hk2).2.2.symm

end

end X86.Pilot.NewCall0CSteps39
