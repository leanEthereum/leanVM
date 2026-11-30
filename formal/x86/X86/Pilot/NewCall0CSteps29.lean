module

public import X86.Pilot.NewCall0CSteps28
public import X86.Pilot.NewCall0CSteps4
public import X86.Pilot.NewCall0CSm
import all X86.Pilot.NewCall0CW1743
public meta import X86.Code.F.New_call
public meta import X86.Sym

/-!
# `New_call`: the bus's last scalar and the tables' sample (1754, 1759)

`s1754`: the bytecode's sumcheck failed, to the point's free (1804); else `next_scalar` into frame 592 (`ns_call`),
back at 1759 with the bus's point (`bq`). `s1759`: no scalar left (the tag's low 32 bits one), to 1804; else the
point's capacity, pointer (frame 56) and length to R14, RBP, `sample` (`smp_call`), back at 1773.
-/

namespace X86.Pilot.NewCall0CSteps29

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call X86.Pilot.NewCall0Model
  X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0CCuts X86.Pilot.NewCall0CComp X86.Pilot.NewCall0CKit
  X86.Pilot.NewCall0CW1743 X86.Pilot.NewCall0CModel X86.Pilot.NewCall0XKit X86.Pilot.NewCall0CSteps12
  X86.Pilot.NewCall0CSteps17 X86.Pilot.NewCall0CSteps28 X86.Pilot.PushKit

@[expose] public section

/-- Four bytes of a word below 256. -/
theorem wordN4_of_word {d : DataMem} {a : BitVec 64} (hm : Mapped d a 8) {v : Nat} (hv : v < 256)
    (h : word d a = BitVec.ofNat 64 v) : wordN d a 4 = BitVec.ofNat 64 v := by
  have h1 := X86.Sym.loadInt_of_get? d a 4 (fun i => (d.get? (a + BitVec.ofNat 64 i)).getD 0) fun i hi => by
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hm i (by omega))
    rw [hb]
    rfl
  have b0 := byteOf_word hm h (i := 0) (by decide)
  have b1 := byteOf_word hm h (i := 1) (by decide)
  have b2 := byteOf_word hm h (i := 2) (by decide)
  have b3 := byteOf_word hm h (i := 3) (by decide)
  have u : ∀ x : Nat, (UInt8.ofNat x).toNat = x % 256 := fun x => by simp
  unfold wordN
  rw [h1, show List.range 4 = [0, 1, 2, 3] from rfl]
  apply BitVec.eq_of_toNat_eq
  simp only [List.map_cons, List.map_nil, X86.Sym.ofBytes_natCast, Option.getD_some, BitVec.ofInt_natCast,
    Nat.ofBytes, List.foldr_cons, List.foldr_nil, BitVec.toNat_ofNat, b0, b1, b2, b3, u]
  omega

theorem t01 : CmpOp.apply .eq .W32 (BitVec.ofNat 64 0) (BitVec.ofNat 64 1) = false := by decide
theorem t11 : CmpOp.apply .eq .W32 (BitVec.ofNat 64 1) (BitVec.ofNat 64 1) = true := by decide

variable [AllocModel] [XHost]

/-- **Back from the bytecode's `replay_sumcheck`** (1754 to 1804 or 1759): `next_scalar`. -/
theorem s1754 {k : Nat} (hp : Placed code k)
    (hns : Spec (Labels.label X86.Code.F.Next_scalar.sym) NextScalar.PreImg NextScalar.Post) : S1754 k := by
  intro m hpre hc i d0 t st h0 hX
  let E := Env.ofMachine st.data [(R m, 3392)] (fun _ => 0) (Host.addrOf (k + 1759)).toBitVec
  have hwf : E.WF := env0 hpre hX.cb.cf.kept _
  have hm : Match E S1754c st.data := mS hpre hX.cb _
  obtain ⟨g0, -, g2, g3, -, -, g6⟩ := geo hpre
  have hK : KS = 65536 := rfl
  obtain ⟨x7, pt, x, y, h7, hl, hy, hok, her⟩ := hX.ly
  ok_split w1754c_ok with kp0 sp0 mem0 rg0 kp1 si1 di1 sp1 ra1 rg1 ww1
  walk_open hp w1754c hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
  · -- the sumcheck failed
    have h := hc1.1
    change (!(CmpOp.apply .eq .W64 (st.data.regs.get64 .rax) (BitVec.ofNat 64 18446744073709551615))) = true at h
    rw [Bool.not_eq_true'] at h
    have hax := neM h
    have hn : rsc (cIn m i).z 3 4 y = none := by
      cases e : rsc (cIn m i).z 3 4 y with
      | none => rfl
      | some r => exact absurd (hok r e).1 hax
    obtain ⟨-, l, hVH⟩ := her hn
    exact .done _ (.inl (x1804_of hX.cb hX.hs (nr_rs hX.hs hX.y4 hX.dp h7 hl hy hn) hVH hpc1
      (hm1.dmem_eq hwf mem0) hm1.df ((reg_of hm1 sp0).trans (eval_ptr rfl 16))
      (reg_all hm1 kp0 (q := .rbx) (by simp)) (reg_all hm1 kp0 (q := .r12) (by simp))))
  · -- `next_scalar`
    have h := hc1.1
    change (!(CmpOp.apply .eq .W64 (st.data.regs.get64 .rax) (BitVec.ofNat 64 18446744073709551615))) = false at h
    rw [Bool.not_eq_false'] at h
    have hax := eqM h
    obtain ⟨r, hr⟩ : ∃ r, rsc (cIn m i).z 3 4 y = some r := by
      cases e : rsc (cIn m i).z 3 4 y with
      | none => exact absurd hax (her e).1
      | some r => exact ⟨r, rfl⟩
    obtain ⟨-, hT, hV⟩ := hok r hr
    have hf1 := frR hm1 hwf ww1 (r := 0) rfl (by decide)
    have hbx : st1.data.regs.get64 .rbx = st.data.regs.get64 .rbx := reg_all hm1 kp1 (q := .rbx) (by simp)
    have h12 : st1.data.regs.get64 .r12 = st.data.regs.get64 .r12 := reg_all hm1 kp1 (q := .r12) (by simp)
    refine ns_call hns hpre hc h0 hX.cb hT hf1 (hm1.kept hwf) hm1.df ((reg_of hm1 sp1).trans (eval_ptr rfl 8))
      ((reg_of hm1 si1).trans (eval_ptr rfl 1232)) ((reg_of hm1 di1).trans (eval_ptr rfl 592)) hpc1
      fun st2 hpc2 hB2 hcs hf2 hk2 hlv2 hok2 her2 => .done _ (.inr ⟨hpc2, hB2,
        ⟨(pt.take (szOf m i).lb ++ r.1, r.2), bq_eq h7 hl hy hr, ?_, fun w hw => ?_, fun hw => ?_⟩, hX.y4, hX.dp,
        ?_⟩)
    · exact hV.keep hpre (by decide) hf2 (fun q hq => by
        unfold NsW at hq
        refine ⟨by omega, by omega, fun h0 hi => ?_⟩
        have := fresh_win hpre hX.cb (hV.blk h0).fresh hi
        omega) hk2 (fun q _ => congrFun hlv2 q) ((hcs .rbx rfl).trans hbx)
    · by_cases hlt : r.2.2.1 < (cIn m i).z.L
      · simp only [ns_eq, hlt, ↓reduceIte, Option.some.injEq] at hw
        subst hw
        exact ⟨(hok2 hlt).1, (hok2 hlt).2.2.2⟩
      · simp [ns_eq, hlt] at hw
    · by_cases hlt : r.2.2.1 < (cIn m i).z.L
      · simp [ns_eq, hlt] at hw
      · exact her2 (by omega)
    · exact hX.hs.keep hpre hf2 (fun q hq => hlok_stk hpre hX.cb hX.hs (by unfold NsW at hq; omega)
        (by unfold NsW at hq; omega)) hk2 (fun q _ => congrFun hlv2 q) ((hcs .rbx rfl).trans hbx)
        ((hcs .r12 rfl).trans h12)

/-- **Back from `next_scalar`** (1759 to 1804 or 1773): the point to R14, frame 56, RBP, `sample`. -/
theorem s1759 {k : Nat} (hp : Placed code k)
    (hsm : Spec (Labels.label X86.Code.F.Sample_2.sym) SpongeSample.PreImg SpongeSample.Post) : S1759 k := by
  intro m hpre hc i d0 t st h0 hX
  let E := Env.ofMachine st.data [(R m, 3392)] (fun _ => 0) (Host.addrOf (k + 1773)).toBitVec
  have hwf : E.WF := env0 hpre hX.cb.cf.kept _
  have hm : Match E S1759c st.data := mS hpre hX.cb _
  have hmR := (mapR hpre hX.cb.cf.kept).1
  obtain ⟨g0, -, g2, g3, -, -, g6⟩ := geo hpre
  have hK : KS = 65536 := rfl
  obtain ⟨r, hq, hV, hok, her⟩ := hX.ly
  ok_split w1759c_ok with kp0 sp0 mem0 rg0 kp1 di1 bp1 r131 r141 sp1 mem1 rg1 kp2 ax2 di2 bp2 r132 r142 r152 sp2
    ra2 rg2 w562 ww2
  cases hns : ns (cIn m i).z r.2 with
  | none =>
    have hbE : E.load 0 592 4 = BitVec.ofNat 64 1 := by
      rw [load_eqN (r := 0) rfl hmR (by decide)]
      exact wordN4_of_word (hmR.shift (by decide)) (by decide) (her hns)
    walk_open hp w1759c hwf hX.pc hm [hbE, t11] [] as st1 hm1 hc1 hpc1
    all_goals try (tag_off hc1 [hbE, t11]; done)
    exact .done _ (.inl (x1804_of hX.cb hX.hs (nr_ns hX.hs hX.y4 hX.dp hq hns) hV.toVH hpc1
      (hm1.dmem_eq hwf mem0) hm1.df ((reg_of hm1 sp0).trans (eval_ptr rfl 16))
      (reg_all hm1 kp0 (q := .rbx) (by simp)) (reg_all hm1 kp0 (q := .r12) (by simp))))
  | some w =>
    obtain ⟨t0, hT⟩ := hok w hns
    have hbE : E.load 0 592 4 = BitVec.ofNat 64 0 := by
      rw [load_eqN (r := 0) rfl hmR (by decide)]
      exact wordN4_of_word (hmR.shift (by decide)) (by decide) t0
    have hcp := hV.cap
    have l480 : E.load 0 480 8 = word st.data.dmem (R m + BitVec.ofNat 64 480) := load_eq (r := 0) rfl hmR (by decide)
    have hcN : (word st.data.dmem (R m + BitVec.ofNat 64 480)).toNat < 2 ^ 59 := by
      have e : capAt st.data.dmem (vA m 480) = (word st.data.dmem (R m + BitVec.ofNat 64 480)).toNat := rfl
      omega
    walk_open hp w1759c hwf hX.pc hm [hbE, t01] [] as st1 hm1 hc1 hpc1
    all_goals try (tag_off hc1 [hbE, t01]; done)
    · -- the capacity is never `-1`
      exfalso
      have h := hc1.1
      change CmpOp.apply .eq .W64 (E.load 0 480 8) (BitVec.ofNat 64 18446744073709551615) = true at h
      rw [l480] at h
      have := congrArg BitVec.toNat (eqM h)
      rw [BitVec.toNat_ofNat] at this
      omega
    · -- `sample`
      have hf1 := frR hm1 hwf ww2 (r := 0) rfl (by decide)
      have hbx : st1.data.regs.get64 .rbx = st.data.regs.get64 .rbx := reg_all hm1 kp2 (q := .rbx) (by simp)
      have h12 : st1.data.regs.get64 .r12 = st.data.regs.get64 .r12 := reg_all hm1 kp2 (q := .r12) (by simp)
      have hr0 : w1759c.S2.regions[0]? = some 3392 := by rw [rg2]; rfl
      have hlen := hV.len
      have hpl : r.1.length < 2 ^ 64 := by rw [← hlen]; exact (word _ _).isLt
      refine smp_call hsm hpre hc h0 hX.cb hT (lim := [(0, 8, 16), (0, 56, 64)]) (by decide) hf1 (hm1.kept hwf)
        hm1.df ((reg_of hm1 sp2).trans (eval_ptr rfl 8)) ((reg_of hm1 di2).trans (eval_ptr rfl 1232)) hpc1
        fun st2 hpc2 hB2 hcs hf2 hf12 hk2 hlv2 hT2 _ => ?_
      have hbx2 : st2.data.regs.get64 .rbx = st.data.regs.get64 .rbx := (hcs .rbx rfl).trans hbx
      have k2 : ∀ o, 16 ≤ o → o + 8 ≤ 1232 → o + 8 ≤ 56 ∨ 64 ≤ o →
          word st2.data.dmem (R m + BitVec.ofNat 64 o) = word st.data.dmem (R m + BitVec.ofNat 64 o) :=
        fun o h1 h2 h3 => keepW hf2 (by rw [r_off hpre (by omega)]; omega) fun q hq => by
          rw [r_off hpre (by omega)]
          rcases hq with hq | hq
          · have := inLim_two (m := m) hq
            omega
          · unfold SkW at hq
            omega
      have k56 : word st2.data.dmem (R m + BitVec.ofNat 64 56) = word st1.data.dmem (R m + BitVec.ofNat 64 56) :=
        keepW hf12 (by rw [r_off hpre (by omega)]; omega) fun q hq => by
          rw [r_off hpre (by omega)]
          unfold SkW at hq
          omega
      refine .done _ (.inr ⟨hpc2, hB2, (hcs .r13 rfl).trans ((reg_of hm1 r132).trans (eval_ptr rfl 1247)),
        ⟨r, w, hq, hns, hV.keepK hpre hX.cb (by decide) hf2 (fun q hq => stk_skw hpre (by decide) hq) hk2 hlv2 hbx2,
          hT2, ?_, ?_, ?_, ?_⟩, hX.y4, hX.dp,
        hX.hs.keepK hpre hX.cb hf2 (fun q hq => stk_skw hpre (by decide) hq) hk2 hlv2 hbx2
          ((hcs .r12 rfl).trans h12)⟩)
      · rw [k2 480 (by decide) (by decide) (by decide)]
        exact (hcs .r14 rfl).trans ((reg_of hm1 r142).trans l480)
      · refine (hcs .rbp rfl).trans ((reg_of hm1 bp2).trans ((load_eq (r := 0) rfl hmR (by decide)).trans ?_))
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hpl, ← hlen]
        unfold lenAt vA
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      · rw [k56, k2 488 (by decide) (by decide) (by decide), Sym.Match.word hm1 hwf hr0 rfl (by decide), w562]
        exact load_eq (r := 0) rfl hmR (by decide)
      · rw [k2 32 (by decide) (by decide) (by decide)]
        exact (hcs .r15 rfl).trans ((reg_of hm1 r152).trans (load_eq (r := 0) rfl hmR (by decide)))

end

end X86.Pilot.NewCall0CSteps29
