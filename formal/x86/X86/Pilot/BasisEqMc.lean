module

public import X86.Pilot.BasisEqFe

/-!
# `eq_part`: `out[at << (mid - start)..][..eq.len()].copy_from_slice(&eq)`

`w42` computes the place `pos = at << (mid - start)` (`posS_eval`), checks `pos ≤ out.len()` and
`eq.len() ≤ out.len() - pos` (both hold by `pos_fit`, so its two `ud2` leaves are refuted) and calls `memcpy` with
`out.ptr + 16 pos`, `eq.ptr`, `16 eq.len()`; `A59` is the point after it returns: the result's entries `resT m`.
-/

namespace X86.Pilot.BasisEq

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Code.F.Basis_eq_part_396ddf76
open X86.Pilot.EqTableSerial (El eqT TblAt ofNatTo shlB)
open X86.Pilot.FromSums (inR_ex none_of_kept)

@[expose] public section

theorem eqNat {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    CmpOp.apply .eq .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = decide (a = b) := by
  simp only [CmpOp.apply, low_W64]
  by_cases h : a = b
  · subst h
    simp
  · have hne : BitVec.ofNat 64 a ≠ BitVec.ofNat 64 b := fun he => h (by
      have := congrArg BitVec.toNat he
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
      exact this)
    simp [h, hne]

section
variable [XHostV] [AllocModel]

/-- Back from `memcpy`: the result's entries in the buffer `p`. -/
structure A59 (k : Nat) (m : MachineData) (q p : BitVec 64) (c : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 59)
  rsp : rspOf st.data = R 112 m + BitVec.ofNat 64 8
  rbx : reg st.data .rbx = outOf m
  r12 : reg st.data .r12 = R 112 m + BitVec.ofNat 64 40
  r14 : reg st.data .r14 = q
  cf : CallFrame m (R 112 m) (ws m) st.data
  w16 : word st.data.dmem (R 112 m + BitVec.ofNat 64 16) = BitVec.ofNat 64 (2 ^ kOf m)
  w40 : word st.data.dmem (R 112 m + BitVec.ofNat 64 40) = BitVec.ofNat 64 c
  w48 : word st.data.dmem (R 112 m + BitVec.ofNat 64 48) = p
  w56 : word st.data.dmem (R 112 m + BitVec.ofNat 64 56) = BitVec.ofNat 64 (lenR m)
  q0 : q ≠ 0
  fresh : Fresh m.dmem st.data.dmem q (16 * 2 ^ kOf m)
  lq : live st.data.dmem q = some (16 * 2 ^ kOf m)
  cl : lenR m ≤ c
  c63 : c * 16 < 2 ^ 63
  p0 : p ≠ 0
  pfresh : Fresh m.dmem st.data.dmem p (c * 16)
  pq : Apart p (c * 16) q (16 * 2 ^ kOf m)
  lp : live st.data.dmem p = some (c * 16)
  tbl : TblAt st.data.dmem p (resT m) (lenR m)
  fr : SameOutside m.dmem st.data.dmem (fun a => InRange base size a ∨ InRange (W 408 m) (stack + 408) a ∨
    m.dmem.get? a = none)
  lv : ∀ a, (m.dmem.get? a).isSome → live st.data.dmem a = live m.dmem a

/-- **The copy**: from `from_elem`'s return to `memcpy`'s. -/
theorem toMc {k : Nat} (hp : Placed code k) (hmc : Spec (Labels.label "memcpy") Memcpy.Pre Memcpy.Post)
    {m : MachineData} (hpre : Pre m) {q p : BitVec 64} {c : Nat} (st : MachineState) (hA : A42 k m q p c st) :
    Eventually (stepX) (A59 k m q p c) st := by
  obtain ⟨g0, g1, g2, g3⟩ := geo hpre
  have hk := hA.cf.kept
  obtain ⟨hFm, hFn⟩ := frame_ok hpre hk
  have hF := hA.fresh
  have hpF := hA.pfresh
  have hL58 := lenR_le hpre.e58
  obtain ⟨hm1s, hm2s⟩ := mid_le (n := nOf m) hpre.se
  have hfit : posOf m + 2 ^ kOf m ≤ lenR m := pos_fit (offOf m) hm1s hm2s
  have hk1 := Nat.one_le_two_pow (n := kOf m)
  let E := Env.ofMachine st.data [(R 112 m, 120)] (fun _ => 0) (Host.addrOf (k + 59)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨hFm, hFn⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E S42 st.data := match_ofMachine ⟨rfl, trivial⟩
    ⟨hA.r12.trans (eval_ptr rfl 40).symm, hA.rsp.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
  have hl56 : E.load 0 56 8 = BitVec.ofNat 64 (lenR m) := (load_eq (r := 0) rfl hFm (by decide)).trans hA.w56
  have hl32 : E.load 0 32 8 = BitVec.ofNat 64 (2 ^ kOf m) := (load_eq (r := 0) rfl hFm (by decide)).trans hA.w32
  have hl24 : E.load 0 24 8 = q := (load_eq (r := 0) rfl hFm (by decide)).trans hA.w24
  have hl48 : E.load 0 48 8 = p := (load_eq (r := 0) rfl hFm (by decide)).trans hA.w48
  have hpos : posS.eval E = BitVec.ofNat 64 (posOf m) :=
    posS_eval hA.r15 (reg m .rcx).isLt hA.rbp hA.r14 hA.r13 hm1s hm2s hpre.e63 hpre.e58
  have hLt : lenR m < 2 ^ 64 := by omega_only [hL58]
  have hpl : posOf m ≤ lenR m := Nat.le_trans (Nat.le_add_right _ _) hfit
  have hkl : 2 ^ kOf m ≤ lenR m := Nat.le_trans (Nat.le_add_left _ _) hfit
  have hPt : posOf m < 2 ^ 64 := by omega_only [hL58, hpl]
  have hKt : 2 ^ kOf m < 2 ^ 64 := by omega_only [hL58, hkl]
  refine walk_then hp w42 hwf ?_ hA.pc hm ?_
  · simp +zetaDelta -failIfUnchanged only [AllOf, Stop.RetOk, Env.ofMachine_ret, and_true]
    all_goals first | exact trivial | with_reducible rfl | rfl
  simp only [AllOf, and_true]
  repeat' apply And.intro
  all_goals
    intro st1 hl
    have hm1 := hl.1
    have hc1 := hl.2.1
    have hpc1 := hl.2.2
    clear hl
    dsimp -failIfUnchanged only at hm1 hc1 hpc1
  · exfalso
    have h : CmpOp.apply .ult .W64 (E.load 0 56 8) (posS.eval E) = true := hc1.1
    rw [hl56, hpos, ult_ofNat hLt hPt, decide_eq_true_eq] at h
    omega_only [h, hfit, hk1]
  · exfalso
    have h : (SBool.and (.not (.cmp .ult .W64 (.load 0 32 8) (.bin .sub .W64 (.load 0 56 8) posS)))
      (.not (.cmp .eq .W64 (.load 0 32 8) (.bin .sub .W64 (.load 0 56 8) posS)))).eval E = true := hc1.1
    simp only [SBool.eval, Sym.eval] at h
    rw [hl56, hl32, hpos, subN hpl, ult_ofNat (b := lenR m - posOf m) hKt (by omega_only [hLt]),
      eqNat (b := lenR m - posOf m) hKt (by omega_only [hLt])] at h
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h
    omega_only [h.1, h.2, hfit]
  ok_split w42_ok with o1 o2 o3 o4 o5 o6 o7 o8 o9 o10 o11 o12 o13 o14 o15 o16 o17 o18 o19 o20 o21 o22 o23 o24
  have hk1' : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hkm : Kept m.dmem st1.data.dmem := hk.trans hk1'
  have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (R 112 m) 8) := by
    have h := hm1.sameOutside_range hwf o23 (r := 0) (sz := 120) (lo := 0) (hi := 8) rfl (hFn.mono (by omega))
      (by decide)
    simp only [BitVec.add_zero, Nat.sub_zero] at h
    exact h
  have hcf1 : CallFrame m (R 112 m) (ws m) st1.data :=
    CallFrame.walk hA.cf hm1 hwf o23 (r := 0) (sz := 120) rfl (by simp [wordsAvoid, ws]) (by simp)
  have hsp1 : rspOf st1.data = R 112 m := (hm1.regs .rsp _ o19).trans (ptr0 rfl)
  have hR : (rspOf st1.data).toNat = (rspOf m).toNat - 112 := by rw [hsp1, g2]
  have hpn := hpF.1
  unfold NoWrap at hpn
  have hdst : Memcpy.dst st1.data = p + BitVec.ofNat 64 (16 * posOf m) := by
    refine (hm1.regs .rdi _ (beq_iff_eq.mp w42_dst)).trans ?_
    show BinOp.apply .add .W64 (E.load 0 48 8) (BinOp.apply .shl .W64 (posS.eval E) (BitVec.ofNat 64 4)) = _
    rw [hl48, hpos, shlB _ (by decide), BitVec.toNat_ofNat, Nat.mod_eq_of_lt hPt]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [show posOf m * 2 ^ 4 = 16 * posOf m by omega]
  have hsrc : Memcpy.src st1.data = q := (hm1.regs .rsi _ o18).trans hl24
  have hlen : Memcpy.len st1.data = 16 * 2 ^ kOf m := by
    unfold Memcpy.len
    rw [show reg st1.data .rdx = _ from hm1.regs .rdx _ o17]
    show (BinOp.apply .shl .W64 (E.load 0 32 8) (BitVec.ofNat 64 4)).toNat = _
    rw [hl32, shlB _ (by decide), BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hKt,
      Nat.mod_eq_of_lt (by omega_only [hL58, hkl])]
    omega_only []
  have eZ : (Memcpy.zone st1.data).toNat = (rspOf m).toNat - 152 := by
    unfold Memcpy.zone
    rw [toNat_below (by omega_only [hR, g0]), hR]
    omega_only [g0]
  have eD : (p + BitVec.ofNat 64 (16 * posOf m)).toNat = p.toNat + 16 * posOf m :=
    toNat_add_ofNat _ _ (by omega_only [hpn, hfit, hpre.e58, hA.cl, hk1])
  obtain ⟨zM0, zN⟩ := win_part hpre (d := m.dmem) (fun _ h => h) (b := Memcpy.zone st1.data) (n := 48)
    (by omega_only [eZ, g0]) (by omega_only [eZ, g0])
  have hc0 : 0 < c * 16 := by
    have := Nat.one_le_two_pow (n := eOf m - sOf m)
    have := hA.cl
    unfold lenR at this
    omega
  have hpz : Apart p (c * 16) (Memcpy.zone st1.data) 48 := AllocZeroed.fresh_apart hpF hc0 zM0 (by decide) zN
  have hqz : Apart q (16 * 2 ^ kOf m) (Memcpy.zone st1.data) 48 :=
    AllocZeroed.fresh_apart hF (by omega) zM0 (by decide) zN
  have hpq := hA.pq
  have hcl := hA.cl
  unfold Apart at hpz hqz hpq
  have hP : Memcpy.Pre st1.data := by
    refine ⟨?_, ?_, ?_, ?_, ?_, zM0.of_kept hkm, zN, ?_, ?_, ?_, ?_⟩ <;>
      simp -failIfUnchanged only [hdst, hsrc, hlen]
    · exact (hpF.2.2.1.of_kept hk1').shift (by omega_only [hfit, hcl])
    · exact NoWrap.shift hpF.1 (by omega_only [hfit, hcl]) (by omega)
    · exact hF.2.2.1.of_kept hk1'
    · exact hF.1
    · unfold Apart
      rw [eD]
      omega_only [hpq, hfit, hcl]
    · unfold Apart
      rw [eD]
      omega_only [hpz, hfit, hcl]
    · unfold Apart
      omega_only [hqz]
    · rw [hR]
      have := hpre.al
      omega_only [this, g0]
    · exact hm1.df.trans (hA.cf.df.trans hpre.stk.df)
  have hFm0 := (frame_ok hpre (d := m.dmem) fun _ h => h).1
  have hX : ∀ w ∈ ws m, ∀ j < 8, ¬(InRange (Memcpy.dst st1.data) (Memcpy.len st1.data)
      (R 112 m + BitVec.ofNat 64 w.1 + BitVec.ofNat 64 j) ∨
      InRange (Memcpy.zone st1.data) 40 (R 112 m + BitVec.ofNat 64 w.1 + BitVec.ofNat 64 j)) := by
    intro w hw j hj hx
    have ho : 64 ≤ w.1 ∧ w.1 ≤ 112 := by
      simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
    rcases hx with h | h
    · rw [hdst, hlen] at h
      obtain ⟨u, hu, he⟩ := inR_ex h
      have h1 := hFm0 (w.1 + j) (by omega)
      rw [he, ← add_ofNat_add, hpF.2.1 _ (by omega_only [hu, hfit, hcl])] at h1
      exact absurd h1 (by decide)
    · have hn' := hFn
      unfold NoWrap at hn'
      rw [inRange_iff (by omega_only [eZ, g0, g3]), toNat_add_ofNat _ _ (by omega_only [hn', ho, hj]), eZ,
        g2] at h
      omega_only [h, g0, ho, hj]
  refine CallFrame.step hcf1 hpc1 hmc hP (fun _ hq => ⟨hq.2.2.1, hq.2.2.2⟩) hX
    fun st2 hpc2 hsp2 hq hcf2 hcs2 => .done _ ?_
  obtain ⟨hcp, -, hfr2, hsv⟩ := hq
  rw [hdst, hsrc, hlen] at hcp
  rw [hdst, hlen] at hfr2
  have hk2 : Kept st1.data.dmem st2.data.dmem := hsv.2.1
  have hf12 := hf1.trans hfr2
  have hRw : ∀ o, 8 ≤ o → o + 8 ≤ 64 → word st2.data.dmem (R 112 m + BitVec.ofNat 64 o) =
      word st.data.dmem (R 112 m + BitVec.ofNat 64 o) := by
    intro o ho1 ho2
    have hn' := hFn
    unfold NoWrap at hn'
    refine hf12.word fun j hj h => ?_
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at h
    rcases h with h | h | h
    · rw [inRange_iff (by omega_only [hn']), toNat_add_ofNat _ _ (by omega_only [hn', hj, ho2])] at h
      omega_only [h, hj, ho1]
    · obtain ⟨u, hu, he⟩ := inR_ex h
      have h1 := hFm0 (o + j) (by omega)
      rw [he, ← add_ofNat_add, hpF.2.1 _ (by omega_only [hu, hfit, hcl])] at h1
      exact absurd h1 (by decide)
    · rw [inRange_iff (by omega_only [eZ, g0, g3]), toNat_add_ofNat _ _ (by omega_only [hn', hj, ho2]), eZ,
        g2] at h
      omega_only [h, g0, hj, ho1]
  have hbase : ∀ i < size, ¬(InRange (R 112 m) 8 (base + BitVec.ofNat 64 i) ∨
      InRange (p + BitVec.ofNat 64 (16 * posOf m)) (16 * 2 ^ kOf m) (base + BitVec.ofNat 64 i) ∨
      InRange (Memcpy.zone st1.data) 40 (base + BitVec.ofNat 64 i)) := by
    intro i hi h
    have wG := hpre.stk.wG
    have b0 := base_nw (self := ‹AllocModel›)
    unfold Apart at wG
    unfold NoWrap at b0
    rw [g1] at wG
    rcases h with h | h | h
    · exact not_inRange_of_apart ((apartRG hpre).symm.mono (Nat.le_refl _) (by decide)) base_nw
        (hFn.mono (by decide)) hi h
    · exact not_inRange_of_apart hpF.2.2.2.symm base_nw hpF.1 hi (h.widen0 (by omega_only [hfit, hcl]) hpF.1)
    · rw [inRange_iff (by omega_only [eZ, g0, g3]), toNat_add_ofNat _ _ (by omega_only [b0, hi]), eZ] at h
      omega_only [h, wG, g0, hi]
  have hlv2 : ∀ a, live st2.data.dmem a = live st.data.dmem a := MallocKit.live_eq hf12 hbase
  have hqk : ∀ o, o + 8 ≤ 16 * 2 ^ kOf m → word st1.data.dmem (q + BitVec.ofNat 64 o) =
      word st.data.dmem (q + BitVec.ofNat 64 o) := fun o ho => hf1.word fun j hj h => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at h
    exact fresh_out hF hFm0 (by omega) (inR_mono h (by omega))
  have hpw : ∀ o, o + 8 ≤ c * 16 → (o + 8 ≤ 16 * posOf m ∨ 16 * posOf m + 16 * 2 ^ kOf m ≤ o) →
      word st2.data.dmem (p + BitVec.ofNat 64 o) = word st.data.dmem (p + BitVec.ofNat 64 o) := by
    intro o ho1 ho2
    refine hf12.word fun j hj h => ?_
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at h
    rcases h with h | h | h
    · exact fresh_out hpF hFm0 (by omega) (inR_mono h (by omega))
    · rw [inRange_iff (by omega_only [eD, hpn, hfit, hcl]), eD,
        toNat_add_ofNat _ _ (by omega_only [hpn, ho1, hj])] at h
      omega_only [h, ho2, hj]
    · rw [inRange_iff (by omega_only [eZ, g0, g3]), toNat_add_ofNat _ _ (by omega_only [hpn, ho1, hj])] at h
      omega_only [h, hpz, ho1, hj]
  have hcw : ∀ o, o + 8 ≤ 16 * 2 ^ kOf m → word st2.data.dmem (p + BitVec.ofNat 64 (16 * posOf m) +
      BitVec.ofNat 64 o) = word st.data.dmem (q + BitVec.ofNat 64 o) := fun o ho =>
    (word_of_bytesOf hcp (hF.2.2.1.of_kept hk1') (hpF.2.2.1.of_kept (hk1'.trans hk2) |>.shift
      (by omega_only [hfit, hcl])) ho).trans (hqk o ho)
  refine ⟨hpc2, rsp_back (o := 0) (by rw [hsp1, BitVec.add_zero]) hsp2,
    (hcs2 .rbx rfl).trans ((reg_all hm1 o16 (by simp)).trans hA.rbx),
    (hcs2 .r12 rfl).trans ((hm1.regs .r12 _ o20).trans (eval_ptr rfl 40)),
    (hcs2 .r14 rfl).trans ((hm1.regs .r14 _ o21).trans hl24), hcf2,
    (hRw 16 (by decide) (by decide)).trans hA.w16, (hRw 40 (by decide) (by decide)).trans hA.w40,
    (hRw 48 (by decide) (by decide)).trans hA.w48, (hRw 56 (by decide) (by decide)).trans hA.w56, hA.q0,
    ⟨hF.1, hF.2.1, hF.2.2.1.of_kept (hk1'.trans hk2), hF.2.2.2⟩, by rw [hlv2]; exact hA.lq, hcl, hA.c63, hA.p0,
    ⟨hpF.1, hpF.2.1, hpF.2.2.1.of_kept (hk1'.trans hk2), hpF.2.2.2⟩, hA.pq, by rw [hlv2]; exact hA.lp,
    fun j hj => ?_, (hA.fr.trans hf12).mono fun a h => ?_, fun a ha => by rw [hlv2]; exact hA.lv a ha⟩
  · unfold resT
    by_cases hin : posOf m ≤ j ∧ j < posOf m + 2 ^ kOf m
    · simp only [hin, and_self, ↓reduceIte]
      have ea : p + BitVec.ofNat 64 (16 * j) = p + BitVec.ofNat 64 (16 * posOf m) +
          BitVec.ofNat 64 (16 * (j - posOf m)) := by
        rw [← add_ofNat_add]
        congr 2
        omega
      obtain ⟨t0, t1⟩ := hA.tbl (j - posOf m) (by omega)
      refine ⟨by rw [ea, hcw _ (by omega)]; exact t0, ?_⟩
      rw [ea, ← add_ofNat_add, hcw _ (by omega), add_ofNat_add]
      exact t1
    · simp only [hin, ↓reduceIte]
      obtain ⟨z0, z1⟩ := hA.zero j hj
      refine ⟨by rw [hpw _ (by omega) (by omega)]; exact z0, ?_⟩
      rw [← add_ofNat_add, hpw _ (by omega) (by omega)]
      exact z1
  · rcases h with (h | h | h) | (h | h | h)
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr h)
    · exact .inr (.inl (inW_sub hpre (by omega_only []) (by omega_only [g0, g2]) (by omega_only [g0, g2]) h))
    · obtain ⟨u, hu, rfl⟩ := inR_ex h
      rw [← add_ofNat_add]
      exact .inr (.inr (hpF.2.1 _ (by omega_only [hu, hfit, hcl])))
    · exact .inr (.inl (inW_sub hpre (by omega_only []) (by omega_only [eZ, g0]) (by omega_only [eZ, g0]) h))

end

end

end X86.Pilot.BasisEq
