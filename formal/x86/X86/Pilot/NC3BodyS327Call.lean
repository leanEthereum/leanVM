module

public import X86.Pilot.NC3BodyIface
public import X86.Pilot.NC3BodyKit2
public import X86.Pilot.NC3Item
public import X86.Pilot.NC3Zero
public import X86.Pilot.NC3BodyS327Walks

/-!
# `product::polynomial`'s pool task (`New_call_3`): a sums chunk's product

Chunk `g`'s head (327) to `mul_unreduced(&block[8 g ..], &splat(tasks[j]))` and back (346, `C346`): the product's
32 words at frame 736 are `cW` (`cstep`). `accG_keep`: the sums through writes missing their block.
-/

namespace X86.Pilot.NC3BodyS327Call

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_3 X86.Pilot.NC3Walks X86.Pilot.NC3Model
open X86.Pilot.NC3Kit X86.Pilot.NC3Entry X86.Pilot.NC3Item X86.Pilot.NC3Zero X86.Pilot.NC3BodyModel
open X86.Pilot.NC3BodyCuts X86.Pilot.NC3BodyKit X86.Pilot.NC3BodyKit2 X86.Pilot.NC3BodyIface
open X86.Pilot.NC3BodyS327Walks

@[expose] public section

/-- **The sums so far**, through writes missing their block. -/
theorem accG_keep {c : Cf} {m : MachineData} {i n j g : Nat} {d d' : DataMem} {sp : BitVec 64}
    (h : AccG c m i n j g d sp) (hnw : NoWrap sp 49152) {X : BitVec 64 → Prop} (hf : SameOutside d d' X)
    (hX : ∀ p, X p → ¬InRange sp 49152 p) : AccG c m i n j g d' sp :=
  fun w hw => (hf.word fun j hj hx => hX _ hx (in_word hnw (by omega) hj)).trans (h w hw)

/-- A frame address. -/
theorem fadd {m : MachineData} (a b : Nat) :
    F m + BitVec.ofNat 64 a + BitVec.ofNat 64 b = F m + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

variable [AllocModel] [XHost]

/-- Back from `mul_unreduced` (346): the product at frame 736. -/
structure C346 (k : Nat) (c : Cf) (m : MachineData) (i j : Nat) (d0 : DataMem) (sp bp : BitVec 64) (g : Nat)
    (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 346)
  kt : Kt c m i j d0 sp bp st
  lg : g < 192
  r12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 (128 * g)
  r15 : st.data.regs.get64 .r15 = sp
  wt : ∀ t < 4, fw m st.data.dmem (224 + 8 * t) = tk m j (t % 2)
  blk : BlkD m j st.data.dmem 24
  acc : AccG c m i (j - loN m i) j g st.data.dmem sp
  out : ∀ o < 32, fw m st.data.dmem (736 + 8 * o) = cW m j (32 * g + o)

/-- **Chunk `g`'s product**: from its head to `mul_unreduced` and back. -/
theorem cstep {k : Nat} (hp : Placed code k) (hmu : Spec (Labels.label muL) MulUnreduced.Pre MulUnreduced.Post)
    {c : Cf} {m : MachineData} (hpre : Pre m) {i j : Nat} {d0 : DataMem} {sp bp : BitVec 64} {g : Nat}
    (st : MachineState) (hH : H327 k c m i j d0 sp bp g st) : Eventually stepX (C346 k c m i j d0 sp bp g) st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := gp hpre
  have hB := hH.kt.bk
  have hI := hB.it
  have hk := hI.fx.cf.kept
  have hg := hH.lg
  obtain ⟨hmF, hnF⟩ := mapF hpre hk
  obtain ⟨hmS, hnS⟩ := mapSA hpre hk
  rw [NoWrap] at hnF hnS
  let E := Env.ofMachine st.data [(F m, 35584), (SA m, 56)] (fun _ => 0) (Host.addrOf (k + 346)).toBitVec
  have hwf : E.WF := by env_auto
  have hm0 : Match E (fr []) st.data := by match_auto using [fr] [hI.rsp, hI.fx.rbp]
  have hr12 : (st.data.regs.get64 .r12).toNat = 128 * g := by
    simp only [hH.r12, BitVec.toNat_ofNat, Width.bits, Nat.reducePow]
    omega
  have hm : Match E SC st.data := hm0.withBound (show (st.data.regs.get64 .r12).toNat < 24449 by omega)
  ok_split wC_ok with hc hdi hsi hdx hkp hself hrhs hww hrg
  unfold kp at hkp
  walk_leaves hp wC hwf hH.pc hm [] as st1 hm1 hc1 hpc1
  unfold NC3Walks.callOk at hc
  ok_split hc with hsp hbp
  have hf1 := frW hm1 hwf hww rfl (by decide)
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hX1 : ∀ p, limF m [(0, 24, 32), (0, 320, 448), (0, 544, 672)] p → Lo m p ∧ Cs m p := fun p hp =>
    ⟨limF_lo g1 (by decide) p hp, limF_cs (by decide) (by decide) (by decide) p hp⟩
  have hL1 := limF_in (m := m) (lim := [(0, 24, 32), (0, 320, 448), (0, 544, 672)]) (lo := 24) (hi := 672)
    (by decide)
  have hA1 := av_lim (m := m) (lim := [(0, 24, 32), (0, 320, 448), (0, 544, 672)]) (by decide) (by decide)
    (by decide)
  have hrbp1 : st1.data.regs.get64 .rbp = st.data.regs.get64 .rbp :=
    (reg_of hm1 hbp).trans ((eval_ptr rfl 40).trans hI.fx.rbp.symm)
  have hkp' : ∀ q ∈ [Reg64.rbx, .r12, .r13, .r14, .r15], st1.data.regs.get64 q = st.data.regs.get64 q :=
    fun q hq => reg_all hm1 hkp hq
  have hF1 := fx_keep hpre hI.fx hI.k0 hf1 (fun p hp => .inl (hX1 p hp)) hrbp1 (hkp' .rbx (by simp))
    (hkp' .r13 (by simp)) (hkp' .r14 (by simp)) hm1.df hk1
  have hsp1 : rspOf st1.data = F m + BitVec.ofNat 64 24 := (reg_of hm1 hsp).trans (eval_ptr rfl 24)
  have hdi1 : MulUnreduced.outOf st1.data = F m + BitVec.ofNat 64 736 := (reg_of hm1 hdi).trans (eval_ptr rfl 736)
  have hsi1 : MulUnreduced.selfOf st1.data = F m + BitVec.ofNat 64 544 :=
    (reg_of hm1 hsi).trans hI.fx.r13
  have hdx1 : MulUnreduced.rhsOf st1.data = F m + BitVec.ofNat 64 320 := (reg_of hm1 hdx).trans (eval_ptr rfl 320)
  have hW1 : ∀ o, o + 8 ≤ 35584 → fw m st1.data.dmem o = (loadSym wC.S0.mem 0 o 8).eval E :=
    fun o ho => hm1.word hwf (r := 0) (sz := 35584) (by rw [hrg]; rfl) rfl ho
  have hfm : ∀ o n, o + n ≤ 35584 → Mapped st1.data.dmem (F m + BitVec.ofNat 64 o) n ∧
      NoWrap (F m + BitVec.ofNat 64 o) n ∧ (F m + BitVec.ofNat 64 o).toNat = (F m).toNat + o := fun o n h => by
    have e := f_add hpre (o := o) (by omega)
    exact ⟨(mapped_sub hmF (by unfold NoWrap; exact hnF) (by rw [e]; omega_only []) (by rw [e]; omega_only [h]))
      |>.of_kept hk1, by unfold NoWrap; rw [e]; omega_only [h, hnF], e⟩
  obtain ⟨m544, n544, e544⟩ := hfm 544 128 (by decide)
  obtain ⟨m320, n320, e320⟩ := hfm 320 128 (by decide)
  obtain ⟨m736, n736, e736⟩ := hfm 736 256 (by decide)
  obtain ⟨m24, n24, e24⟩ := hfm 24 8 (by decide)
  have hP : MulUnreduced.Pre st1.data := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals simp only [MulUnreduced.selfOf, MulUnreduced.rhsOf, MulUnreduced.outOf] at hsi1 hdx1 hdi1 ⊢
    all_goals simp only [hsi1, hdx1, hdi1, hsp1]
    all_goals first
      | with_reducible exact m544 | with_reducible exact n544 | with_reducible exact m320
      | with_reducible exact n320 | with_reducible exact m736 | with_reducible exact n736
      | with_reducible exact m24 | with_reducible exact n24
      | (rw [e544]; omega_only [g0])
      | (rw [e320]; omega_only [g0])
      | (rw [e736]; omega_only [g0])
      | (unfold Apart; rw [e544, e320]; omega_only [])
      | (unfold Apart; rw [e544, e736]; omega_only [])
      | (unfold Apart; rw [e544, e24]; omega_only [])
      | (unfold Apart; rw [e320, e736]; omega_only [])
      | (unfold Apart; rw [e320, e24]; omega_only [])
      | (unfold Apart; rw [e736, e24]; omega_only [])
  have hXo : ∀ p, InRange (MulUnreduced.outOf st1.data) 256 p →
      (F m).toNat + 736 ≤ p.toNat ∧ p.toNat < (F m).toNat + 992 := fun p h => by
    rw [hdi1, inRange_iff n736, e736] at h
    omega_only [h]
  have hXZ : ∀ p, (limF m [(0, 24, 32), (0, 320, 448), (0, 544, 672)] p ∨
      InRange (MulUnreduced.outOf st1.data) 256 p) → Z m d0 p ∧ (Lo m p → Av m p) ∧
      (((F m).toNat + 24 ≤ p.toNat ∧ p.toNat < (F m).toNat + 32) ∨
        ((F m).toNat + 320 ≤ p.toNat ∧ p.toNat < (F m).toNat + 992)) := fun p h => by
    rcases h with h | h
    · have a1 := hL1 p h
      have a2 := limF_av (m := m) (lim := [(0, 24, 32), (0, 320, 448), (0, 544, 672)]) (lo := 32) (hi := 320)
        (by decide) p h
      exact ⟨.inl (hX1 p h), fun _ => hA1 p h, by omega_only [a1, a2]⟩
    · have := hXo p h
      refine ⟨.inl ⟨⟨by omega_only [this, g1], by omega_only [this]⟩, by unfold Cs; omega_only [this]⟩,
        fun _ => by unfold Av; omega_only [this], by omega_only [this]⟩
  refine CallFrame.step (env := E) hF1.cf hpc1 hmu hP (fun d' hq => ⟨hq.2.1, hq.2.2⟩)
    (ws_avoidZ hpre hI.k0 fun p hp => (hXZ p (.inr hp)).1) fun st2 hpc2 hsp2 hq hcf2 hcs2 => .done _ ?_
  have hf2 : SameOutside st.data.dmem st2.data.dmem (fun p => limF m [(0, 24, 32), (0, 320, 448), (0, 544, 672)] p ∨
      InRange (MulUnreduced.outOf st1.data) 256 p) := (hf1.trans hq.2.1).mono fun _ h => h
  have hk2 : Kept st.data.dmem st2.data.dmem := hk1.trans hq.2.2.2.1
  have kw : ∀ o, o + 8 ≤ 35584 → (o + 8 ≤ 24 ∨ (32 ≤ o ∧ o + 8 ≤ 320) ∨ 992 ≤ o) →
      fw m st2.data.dmem o = fw m st.data.dmem o :=
    fun o h1 h2 => fw_keep hpre hf2 h1 fun p hp => by have := (hXZ p hp).2.2; omega_only [this, h2]
  have hbk := bk_keep hpre hB hf2 (fun p h => (hXZ p h).1) (fun p h hl => (hXZ p h).2.1 hl)
    (by rw [rsp_back hsp1 hsp2]) (by rw [hcs2 .rbp rfl]; exact hrbp1) (by rw [hcs2 .rbx rfl]; exact hkp' .rbx (by simp))
    (by rw [hcs2 .r13 rfl]; exact hkp' .r13 (by simp)) (by rw [hcs2 .r14 rfl]; exact hkp' .r14 (by simp))
    (hcf2.df.trans hI.fx.cf.df.symm) hk2
  have hns : ∀ p, (limF m [(0, 24, 32), (0, 320, 448), (0, 544, 672)] p ∨
      InRange (MulUnreduced.outOf st1.data) 256 p) → ¬InRange sp 49152 p := fun p h hs => by
    obtain ⟨b, hb, rfl⟩ := in_off hs
    have := (hXZ _ h).2.2
    exact stk_some hpre hI.k0 ⟨by omega_only [this, g1], by omega_only [this, g1]⟩ (hB.snb.fresh b hb)
  -- The operands, as the walk left them.
  have hA : ∀ e < 8, ∀ h < 2, MulUnreduced.aW st1.data e h = blkW m j (8 * g + e) h := fun e he h hh => by
    unfold MulUnreduced.aW
    rw [hsi1, fadd, show 544 + (16 * e + 8 * h) = 544 + 8 * (2 * e + h) by omega]
    show fw m st1.data.dmem _ = _
    rw [hW1 _ (by omega), beq_iff_eq.mp (List.all_eq_true.mp hself (2 * e + h) (List.mem_range.mpr (by omega)))]
    show E.load 0 (10984 + 8 * (2 * e + h) + (st.data.regs.get64 .r12).toNat) 8 = _
    rw [hr12, load_eq rfl hmF (by omega), show 10984 + 8 * (2 * e + h) + 128 * g = 10984 + 16 * (8 * g + e) + 8 * h by
      omega]
    exact hH.blk _ (by omega) h hh
  have hBw : ∀ e < 8, ∀ h < 2, MulUnreduced.bW st1.data e h = tk m j h := fun e he h hh => by
    unfold MulUnreduced.bW
    rw [hdx1, fadd, show 320 + (16 * e + 8 * h) = 320 + 8 * (2 * e + h) by omega]
    show fw m st1.data.dmem _ = _
    rw [hW1 _ (by omega), beq_iff_eq.mp (List.all_eq_true.mp hrhs (2 * e + h) (List.mem_range.mpr (by omega)))]
    show E.load 0 (224 + 8 * ((2 * e + h) % 4)) 8 = _
    rw [load_eq rfl hmF (by omega)]
    refine (hH.wt _ (Nat.mod_lt _ (by decide))).trans ?_
    rw [show (2 * e + h) % 4 % 2 = h by omega]
  refine ⟨hpc2, kt_of hH.kt hbk fun o ho => kw o (by omega) (by omega), hg,
    by rw [hcs2 .r12 rfl, hkp' .r12 (by simp)]; exact hH.r12, by rw [hcs2 .r15 rfl, hkp' .r15 (by simp)]; exact hH.r15,
    fun t ht => (kw _ (by omega) (by omega)).trans (hH.wt t ht),
    fun e he h hh => (kw _ (by omega) (by omega)).trans (hH.blk e he h hh),
    accG_keep hH.acc hB.snb.nw hf2 hns, fun o ho => ?_⟩
  have he : 2 * (o / 8) + o % 4 / 2 < 8 := by omega
  have h1 := hq.1 (2 * (o / 8) + o % 4 / 2) he (o % 8 / 4) (by omega) (o % 2) (by omega)
  rw [hdi1, fadd, show 736 + (64 * ((2 * (o / 8) + o % 4 / 2) / 2) + 32 * (o % 8 / 4) +
    16 * ((2 * (o / 8) + o % 4 / 2) % 2) + 8 * (o % 2)) = 736 + 8 * o by omega, hA _ he 0 (by decide),
    hA _ he 1 (by decide), hBw _ he 0 (by decide), hBw _ he 1 (by decide)] at h1
  refine h1.trans ?_
  unfold cW
  rw [show (32 * g + o) / 32 = g by omega, show (32 * g + o) % 32 = o by omega, show (32 * g + o) % 2 = o % 2 by omega,
    Nat.add_assoc (8 * g)]

end

end X86.Pilot.NC3BodyS327Call
