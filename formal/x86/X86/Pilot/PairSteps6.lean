module

public import X86.Pilot.PairSteps5

/-!
# `keccak_gkr::table::Summand::pair`: a `k` turn's calls

From the `k` loop's head: `mul_unreduced` of the weights by `x[k]` (`call1`, to `AR`), its reduction (`call2`, to
`AN`), `mul_unreduced` of `B = w x[k] + constant[k]` by `y[k]` (`call3`, to `ATb`). What these points keep is `KMid`,
carried through writes of `KW`'s bytes (`kmid_step`). `ATb` is `PairInv.AT` without R8, which the second product
clobbers (the walk back sets it again).
-/

namespace X86.Pilot.PairSteps6

open X86.Sym X86.Code.F.Pair X86.Pilot.PairWalks X86.Pilot.PairWalksB X86.Pilot.PairModel X86.Pilot.PairInv
open X86.Pilot.PairSteps X86.Pilot.PairSteps2 X86.Pilot.PairSteps4
open X86.Pilot.LayerMulAdd (mulE)
open X86.Pilot.MulUnreduced (kar)
open X86.Pilot.Along (along)

@[expose] public section

section
variable [Host]

/-- After the second product: turn `t`'s contribution to accumulator `k` at 1760. -/
structure ATb (kk : Nat) (m : MachineData) (t k : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (kk + 191)
  mid : KMid m t k st
  term : ∀ e < 8, ∀ c < 2, ∀ q < 2,
    word st.data.dmem (G m + BitVec.ofNat 64 (1760 + accOff e c q)) = term m k t e c q

omit [Host] in
theorem in2 {g x : Nat} {lim : List (Nat × Nat × Nat)} {a b c d : Nat}
    (hl : lim.all (fun q => (decide (a ≤ q.2.1) && decide (q.2.2 ≤ b)) || (decide (c ≤ q.2.1) && decide (q.2.2 ≤ d)))
      = true)
    (h : ∃ q ∈ lim, g + q.2.1 ≤ x ∧ x < g + q.2.2) : (g + a ≤ x ∧ x < g + b) ∨ (g + c ≤ x ∧ x < g + d) := by
  obtain ⟨q, hq, h1, h2⟩ := h
  have := List.all_eq_true.mp hl q hq
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at this
  omega

/-- The frame bytes a `k` turn writes: the callees' slots and the flag, the weights' copy, `B`, the product. -/
def KW (m : MachineData) (p : BitVec 64) : Prop :=
  ((G m).toNat ≤ p.toNat ∧ p.toNat < (G m).toNat + 80) ∨ ((G m).toNat + 192 ≤ p.toNat ∧ p.toNat < (G m).toNat + 352) ∨
    ((G m).toNat + 864 ≤ p.toNat ∧ p.toNat < (G m).toNat + 992) ∨
    ((G m).toNat + 1760 ≤ p.toNat ∧ p.toNat < (G m).toNat + 2304)

theorem blocks_keep {m : MachineData} (hpre : Pre m) {t : Nat} {d d' : DataMem} (hB : Blocks m t d)
    {X : BitVec 64 → Prop} (hf : SameOutside d d' X) (hX : ∀ p, X p → KW m p) : Blocks m t d' := by
  have kg : ∀ o, 168 ≤ o → o + 8 ≤ 192 ∨ (352 ≤ o ∧ o + 8 ≤ 864) ∨ (1504 ≤ o ∧ o + 8 ≤ 1760) →
      word d' (G m + BitVec.ofNat 64 o) = word d (G m + BitVec.ofNat 64 o) := fun o h1 h2 =>
    keepG hpre hf (by omega) fun p hp => by have := hX p hp; unfold KW at this; omega
  refine ⟨fun k hk e he h hh => ?_, fun k hk e he h hh => ?_, fun e he h hh => ?_, fun e he h hh => ?_, ?_, ?_, ?_⟩
  · rw [kg _ (by omega) (by omega)]; exact hB.x k hk e he h hh
  · rw [kg _ (by omega) (by omega)]; exact hB.y k hk e he h hh
  · rw [kg _ (by omega) (by omega)]; exact hB.c e he h hh
  · rw [kg _ (by omega) (by omega)]; exact hB.z e he h hh
  · rw [kg 184 (by decide) (by decide)]; exact hB.wp
  · rw [kg 168 (by decide) (by decide)]; exact hB.nz
  · rw [kg 176 (by decide) (by decide)]; exact hB.nl

/-- **What a `k` turn's points keep**, through writes of `KW`'s bytes. -/
theorem kmid_step {m : MachineData} (hpre : Pre m) {t k : Nat} {st st' : MachineState} (hlt : t < 200) (hk2 : k < 2)
    (hF : Fix m st) (hB : Blocks m t st.data.dmem)
    (h88 : word st.data.dmem (G m + BitVec.ofNat 64 88) = BitVec.ofNat 64 (t / 8 + 1))
    (h160 : word st.data.dmem (G m + BitVec.ofNat 64 160) = BitVec.ofNat 64 (64 * (t / 8)))
    (h152 : word st.data.dmem (G m + BitVec.ofNat 64 152) = BitVec.ofNat 64 (along (64 * (t / 8)) 1))
    (h144 : word st.data.dmem (G m + BitVec.ofNat 64 144) = BitVec.ofNat 64 (along (64 * (t / 8)) 2))
    (hacc : ∀ k' < 2, ∀ e < 8, ∀ c < 2, ∀ q < 2,
        word st.data.dmem (G m + BitVec.ofNat 64 (992 + 256 * k' + accOff e c q)) =
      accAt m (if k' < k then t + 1 else t) k' e c q)
    {X : BitVec 64 → Prop} (hf : SameOutside st.data.dmem st'.data.dmem X) (hX : ∀ p, X p → KW m p)
    (hrbp : st'.data.regs.get64 .rbp = st.data.regs.get64 .rbp) (hdf : st'.data.df = st.data.df)
    (hk : Kept st.data.dmem st'.data.dmem) (hsp : rspOf st'.data = G m + BitVec.ofNat 64 64)
    (hfl : flagB m st'.data.dmem % 2 = (if k = 0 then 1 else 0))
    (h12 : st'.data.regs.get64 .r12 = G m + BitVec.ofNat 64 (608 + 128 * k))
    (h13 : st'.data.regs.get64 .r13 = G m + BitVec.ofNat 64 (992 + 256 * k))
    (hbx : st'.data.regs.get64 .rbx = G m + BitVec.ofNat 64 1760) : KMid m t k st' := by
  have kg : ∀ o, 80 ≤ o → o + 8 ≤ 192 ∨ (352 ≤ o ∧ o + 8 ≤ 864) ∨ (992 ≤ o ∧ o + 8 ≤ 1760) →
      word st'.data.dmem (G m + BitVec.ofNat 64 o) = word st.data.dmem (G m + BitVec.ofNat 64 o) := fun o h1 h2 =>
    keepG hpre hf (by omega) fun p hp => by have := hX p hp; unfold KW at this; omega
  refine ⟨hlt, hk2,
    fix_keep hpre hF hf (fun p hp => by have := hX p hp; unfold KW at this; unfold FW; omega) hrbp hdf hk,
    hsp, hfl, h12, h13, hbx, blocks_keep hpre hB hf hX, (kg 88 (by decide) (by decide)).trans h88,
    (kg 160 (by decide) (by decide)).trans h160, (kg 152 (by decide) (by decide)).trans h152,
    (kg 144 (by decide) (by decide)).trans h144, fun k' hk' e he c hc q hq => ?_⟩
  have := accOff_lt he hc hq
  rw [kg _ (by omega) (by omega)]
  exact hacc k' hk' e he c hc q hq

theorem kmid_next {m : MachineData} (hpre : Pre m) {t k : Nat} {st st' : MachineState} (hM : KMid m t k st)
    {X : BitVec 64 → Prop} (hf : SameOutside st.data.dmem st'.data.dmem X) (hX : ∀ p, X p → KW m p)
    (h79 : ∀ p, X p → p.toNat ≠ (G m).toNat + 79)
    (hrbp : st'.data.regs.get64 .rbp = st.data.regs.get64 .rbp) (hdf : st'.data.df = st.data.df)
    (hk : Kept st.data.dmem st'.data.dmem) (hsp : rspOf st'.data = G m + BitVec.ofNat 64 64)
    (h12 : st'.data.regs.get64 .r12 = st.data.regs.get64 .r12) (h13 : st'.data.regs.get64 .r13 =
        st.data.regs.get64 .r13)
    (hbx : st'.data.regs.get64 .rbx = st.data.regs.get64 .rbx) : KMid m t k st' := by
  have hfl : flagB m st'.data.dmem = flagB m st.data.dmem := by
    unfold flagB
    rw [hf _ fun h => h79 _ h (g_add hpre (by decide))]
  exact kmid_step hpre hM.lt hM.k2 hM.fix hM.blocks hM.lane hM.wA hM.wB hM.wC hM.acc hf hX hrbp hdf hk hsp
    (hfl ▸ hM.flag) (h12.trans hM.r12) (h13.trans hM.r13) (hbx.trans hM.rbx)

/-! ## The callees' results over the frame -/

theorem mulOut {m : MachineData} (hpre : Pre m) {d d' : MachineData} {oS oR : Nat}
    (hs : MulUnreduced.selfOf d = G m + BitVec.ofNat 64 oS) (hr : MulUnreduced.rhsOf d = G m + BitVec.ofNat 64 oR)
    (ho : MulUnreduced.outOf d = G m + BitVec.ofNat 64 1760) {a b : Nat → Nat → BitVec 64}
    (ha : ∀ e < 8, ∀ h < 2, word d.dmem (G m + BitVec.ofNat 64 (oS + 16 * e + 8 * h)) = a e h)
    (hb : ∀ e < 8, ∀ h < 2, word d.dmem (G m + BitVec.ofNat 64 (oR + 16 * e + 8 * h)) = b e h)
    (hQ : MulUnreduced.Post d d') :
    (∀ e < 8, ∀ c < 2, ∀ q < 2, word d'.dmem (G m + BitVec.ofNat 64 (1760 + accOff e c q)) =
      (kar c (a e 0) (a e 1) (b e 0) (b e 1)).extractLsb' (64 * q) 64) ∧
      SameOutside d.dmem d'.dmem (fun p => (G m).toNat + 1760 ≤ p.toNat ∧ p.toNat < (G m).toNat + 2016) ∧
      Saved d d' := by
  obtain ⟨hout, hf, hsv⟩ := hQ
  have eO := g_add hpre (o := 1760) (by decide)
  refine ⟨fun e he c hc q hq => ?_, hf.mono fun p h => ?_, hsv⟩
  · have h0 := hout e he c hc q hq
    rw [ho, BitVec.add_assoc, ← BitVec.ofNat_add] at h0
    rw [show 1760 + accOff e c q = 1760 + (64 * (e / 2) + 32 * c + 16 * (e % 2) + 8 * q) from rfl, h0]
    have hA : ∀ h < 2, MulUnreduced.aW d e h = a e h := fun h hh => by
      unfold MulUnreduced.aW
      rw [hs, BitVec.add_assoc, ← BitVec.ofNat_add, show oS + (16 * e + 8 * h) = oS + 16 * e + 8 * h by omega]
      exact ha e he h hh
    have hB : ∀ h < 2, MulUnreduced.bW d e h = b e h := fun h hh => by
      unfold MulUnreduced.bW
      rw [hr, BitVec.add_assoc, ← BitVec.ofNat_add, show oR + (16 * e + 8 * h) = oR + 16 * e + 8 * h by omega]
      exact hb e he h hh
    rw [hA 0 (by decide), hA 1 (by decide), hB 0 (by decide), hB 1 (by decide)]
  · rw [ho, inRange_iff (mapP hpre (Kept.refl _) (o := 1760) (n := 256) (by decide) (by decide)).2, eO] at h
    exact ⟨h.1, by omega⟩

theorem redOut {m : MachineData} (hpre : Pre m) {d d' : MachineData}
    (ha : AccReduce.accOf d = G m + BitVec.ofNat 64 1760) (ho : AccReduce.outOf d = G m + BitVec.ofNat 64 224)
    {a b : Nat → Nat → BitVec 64}
    (hacc : ∀ e < 8, ∀ c < 2, ∀ q < 2, word d.dmem (G m + BitVec.ofNat 64 (1760 + accOff e c q)) =
      (kar c (a e 0) (a e 1) (b e 0) (b e 1)).extractLsb' (64 * q) 64) (hQ : AccReduce.Post d d') :
    (∀ e < 8, ∀ c < 2, word d'.dmem (G m + BitVec.ofNat 64 (224 + 16 * e + 8 * c)) =
      mulE (a e 0) (a e 1) (b e 0) (b e 1) c) ∧
      SameOutside d.dmem d'.dmem (fun p => (G m).toNat + 224 ≤ p.toNat ∧ p.toNat < (G m).toNat + 352) ∧ Saved d d' := by
  obtain ⟨hout, hf, hsv⟩ := hQ
  have eO := g_add hpre (o := 224) (by decide)
  refine ⟨fun e he c hc => ?_, hf.mono fun p h => ?_, hsv⟩
  · have h0 := hout e he c hc
    rw [ho, BitVec.add_assoc, ← BitVec.ofNat_add, show 224 + (16 * e + 8 * c) = 224 + 16 * e + 8 * c by omega] at h0
    rw [h0]
    have hw : ∀ h < 2, AccReduce.accW d e c h = (kar c (a e 0) (a e 1) (b e 0) (b e 1)).extractLsb' (64 * h) 64 :=
      fun h hh => by
        unfold AccReduce.accW
        rw [ha, BitVec.add_assoc, ← BitVec.ofNat_add]
        exact hacc e he c hc h hh
    rw [hw 0 (by decide), hw 1 (by decide)]
    rfl
  · rw [ho, inRange_iff (mapP hpre (Kept.refl _) (o := 224) (n := 128) (by decide) (by decide)).2, eO] at h
    exact ⟨h.1, by omega⟩

/-! ## The calls -/

/-- The flag byte the first product's walk stores. -/
theorem flag_of {m : MachineData} (hpre : Pre m) {env : Env} {S : SState} {d : MachineData} (hm : Match env S d)
    (hwf : env.WF) (hb : env.regions[0]? = some (G m, 2304)) (hr : S.regions[0]? = some 2304) {x : Sym}
    (hl : loadSym S.mem 0 79 1 = .un (.bytes 0 1) .W64 (.un .trunc .W8 x)) (hk : Kept m.dmem d.dmem) :
    flagB m d.dmem % 2 = (x.eval env).toNat % 2 := by
  have h := hm.read hwf (r := 0) (o := 79) (n := 1) (sz := 2304) hr (by decide) (by decide)
  rw [hl, Env.base_eq hb] at h
  rw [← flagB_eq hpre hk]
  unfold wordN
  rw [h, Option.getD_some, BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  show (UnOp.apply (.bytes 0 1) .W64 (UnOp.apply .trunc .W8 (x.eval env))).toNat % 2 = _
  rw [byteT]
  omega

/-- **The first product**: the weights' block copied to 224, then `w x[k]` unreduced at 1760. -/
theorem call1 {kk : Nat} (hp : Placed code kk) (hmul : Spec (Labels.label mulL) MulUnreduced.Pre MulUnreduced.Post)
    {m : MachineData} (hpre : Pre m) {t k : Nat} (st : MachineState) (hK : KH kk m t k st) :
    Eventually (step1 Host.exe) (AR kk m t k) st := by
  have hl := hK.lt
  have hk2 := hK.k2
  obtain ⟨hga, g1, g2, g3, g4⟩ := gp hpre
  have pA := posA_lt hl (e := 7) (by decide)
  obtain ⟨hmG, hnG⟩ := mapG hpre hK.fix.kept
  obtain ⟨m1, e1⟩ := mapIn hK.fix.kept hpre.wMap hpre.wNw (i := posA t) (by omega)
  have wK := hpre.wK
  have w0 := hpre.wNw
  unfold Apart at wK
  unfold NoWrap at w0 hnG
  let E := Env.ofMachine st.data [(G m, 2304), (wP m + BitVec.ofNat 64 (16 * posA t), 128)] (fun _ => 0)
    (Host.addrOf (kk + 171)).toBitVec
  have hwf : E.WF := by
    simp only [E]
    env_wf
  have hm : Match E SK st.data := by
    have h0 : Match E (init [2304, 128] [(.rsp, .ptr 0 64)]) st.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hK.rsp.trans (eval_ptr rfl 64).symm, trivial⟩ trivial trivial trivial
    refine (h0.withAlign (r := 0) (k := 5) ?_).withAlias ?_
    · rw [Env.base_eq (b := G m) (n := 2304) rfl]; omega
    · show E.load 0 184 8 = E.base 1 + BitVec.ofInt 64 0
      rw [load_eq (r := 0) rfl hmG (by decide), hK.blocks.wp,
        Env.base_eq (b := wP m + BitVec.ofNat 64 (16 * posA t)) (n := 128) rfl,
        show BitVec.ofInt 64 0 = BitVec.ofNat 64 0 from rfl, BitVec.add_zero]
  ok_split wKb_ok with di si bx r15 sp kr lw l79 ww rg
  refine walk_then hp wKb hwf (by walk_ret) hK.pc hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  have hf1 := frR hm1 hwf ww (r := 0) (b := G m) (sz := 2304) rfl (by decide)
  have hk1 : Kept m.dmem st1.data.dmem := hK.fix.kept.trans (hm1.kept hwf)
  have hkq : ∀ q ∈ [Reg64.rbp, .r12, .r13, .r14, .rdx], st1.data.regs.get64 q = st.data.regs.get64 q := fun q hq =>
    hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp kr q hq))
  have hs : MulUnreduced.selfOf st1.data = G m + BitVec.ofNat 64 224 := (hm1.regs .rsi _ si).trans (eval_ptr rfl 224)
  have hr : MulUnreduced.rhsOf st1.data = G m + BitVec.ofNat 64 (352 + 128 * k) :=
    (hkq .rdx (by simp)).trans hK.rdx
  have ho : MulUnreduced.outOf st1.data = G m + BitVec.ofNat 64 1760 := (hm1.regs .rdi _ di).trans (eval_ptr rfl 1760)
  have hsp1 : rspOf st1.data = G m + BitVec.ofNat 64 56 := (hm1.regs .rsp _ sp).trans (eval_ptr rfl 56)
  have hw1 : ∀ o, o + 8 ≤ 2304 → word st1.data.dmem (G m + BitVec.ofNat 64 o) = (loadSym wKb.S0.mem 0 o 8).eval E :=
    fun o ho => hm1.word hwf (r := 0) (sz := 2304) (by rw [rg]; rfl) rfl ho
  have hX1 : ∀ p : BitVec 64, (∃ q ∈ [(0, 56, 64), (0, 79, 80), (0, 224, 352)], (G m).toNat + q.2.1 ≤ p.toNat ∧
      p.toNat < (G m).toNat + q.2.2) → (G m).toNat + 56 ≤ p.toNat ∧ p.toNat < (G m).toNat + 80 ∨
        (G m).toNat + 224 ≤ p.toNat ∧ p.toNat < (G m).toNat + 352 := fun p hp => in2 (by decide) hp
  have ha : ∀ e < 8, ∀ h < 2, word st1.data.dmem (G m + BitVec.ofNat 64 (224 + 16 * e + 8 * h)) = wW m t e h :=
    fun e he h hh => by
      rw [show 224 + 16 * e + 8 * h = 224 + 8 * (2 * e + h) by omega, hw1 _ (by omega),
        beq_iff_eq.mp (List.all_eq_true.mp lw _ (List.mem_range.mpr (by omega)))]
      exact ldIn hpre hK.fix hpre.wMap hpre.wNw hpre.wK (i := posA t) (by omega) rfl he hh
  have hb : ∀ e < 8, ∀ h < 2, word st1.data.dmem (G m + BitVec.ofNat 64 (352 + 128 * k + 16 * e + 8 * h)) =
      xW m k t e h := fun e he h hh => by
    rw [keepG hpre hf1 (o := 352 + 128 * k + 16 * e + 8 * h) (by omega) fun p hp => by have := hX1 p hp; omega]
    exact hK.blocks.x k hk2 e he h hh
  refine call_leaf hpc1 hmul (mulPre hpre hk1 hs hr ho hsp1 (by decide) (by omega) (by decide) (by omega) (by decide)
    (by omega) (by omega)) fun st2 hpc2 hsp2 hQ => .done _ ?_
  obtain ⟨hout, hfQ, hsv⟩ := mulOut hpre hs hr ho ha hb hQ
  have hX : ∀ p, ((∃ q ∈ [(0, 56, 64), (0, 79, 80), (0, 224, 352)], (G m).toNat + q.2.1 ≤ p.toNat ∧
      p.toNat < (G m).toNat + q.2.2) ∨ ((G m).toNat + 1760 ≤ p.toNat ∧ p.toNat < (G m).toNat + 2016)) → KW m p :=
    fun p hp => by
      unfold KW
      rcases hp with hp | hp
      · have := hX1 p hp; omega
      · omega
  have hfl : flagB m st2.data.dmem % 2 = (if k = 0 then 1 else 0) := by
    have h1 := flag_of hpre hm1 hwf rfl (by rw [rg]; rfl) l79 hk1
    have e79 := g_add hpre (o := 79) (by decide)
    have : flagB m st2.data.dmem = flagB m st1.data.dmem := by
      unfold flagB
      rw [hfQ _ fun h => by omega]
    rw [this, h1]
    exact hK.flag
  refine ⟨hpc2, kmid_step hpre hl hk2 hK.fix hK.blocks hK.lane hK.wA hK.wB hK.wC hK.acc (hf1.trans hfQ) hX
    ((hsv.1 .rbp rfl).trans (hkq .rbp (by simp))) (hsv.2.2.trans hm1.df) ((hm1.kept hwf).trans hsv.2.1)
    (by rw [hsp2, hsp1, BitVec.add_assoc]; rfl) hfl ((hsv.1 .r12 rfl).trans ((hkq .r12 (by simp)).trans hK.r12))
    ((hsv.1 .r13 rfl).trans ((hkq .r13 (by simp)).trans hK.r13))
    ((hsv.1 .rbx rfl).trans ((hm1.regs .rbx _ bx).trans (eval_ptr rfl 1760))),
    (hsv.1 .r14 rfl).trans ((hkq .r14 (by simp)).trans hK.r14),
    (hsv.1 .r15 rfl).trans ((hm1.regs .r15 _ r15).trans (eval_ptr rfl 224)), hout⟩

/-- **The reduction**: `w x[k]` reduced at 224. -/
theorem call2 {kk : Nat} (hp : Placed code kk) (hred : Spec (Labels.label redL) AccReduce.Pre AccReduce.Post)
    {m : MachineData} (hpre : Pre m) {t k : Nat} (st : MachineState) (hA : AR kk m t k st) :
    Eventually (step1 Host.exe) (AN kk m t k) st := by
  have hM := hA.mid
  obtain ⟨hwf, -⟩ := envO hpre hM.fix.kept (Host.addrOf (kk + 174)).toBitVec
  have hm := matchO hpre hM.rsp (Host.addrOf (kk + 174)).toBitVec
  ok_split wR_ok with di si sp kr ww rg
  refine walk_then hp wR hwf (by walk_ret) hA.pc hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  have hf1 := frR hm1 hwf ww (r := 0) (b := G m) (sz := 2304) rfl (by decide)
  have hk1 : Kept m.dmem st1.data.dmem := hM.fix.kept.trans (hm1.kept hwf)
  have hkq : ∀ q ∈ keepR, st1.data.regs.get64 q = st.data.regs.get64 q := fun q hq =>
    hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp kr q hq))
  have hF1 := fix_walk hpre hM.fix hf1 (by decide) (hkq .rbp (by simp [keepR])) hm1.df (hm1.kept hwf)
  have ha : AccReduce.accOf st1.data = G m + BitVec.ofNat 64 1760 := (hm1.regs .rsi _ si).trans hM.rbx
  have ho : AccReduce.outOf st1.data = G m + BitVec.ofNat 64 224 := (hm1.regs .rdi _ di).trans hA.r15
  have hsp1 : rspOf st1.data = G m + BitVec.ofNat 64 56 := (hm1.regs .rsp _ sp).trans (eval_ptr rfl 56)
  have hacc : ∀ e < 8, ∀ c < 2, ∀ q < 2, word st1.data.dmem (G m + BitVec.ofNat 64 (1760 + accOff e c q)) =
      (kar c (wW m t e 0) (wW m t e 1) (xW m k t e 0) (xW m k t e 1)).extractLsb' (64 * q) 64 :=
    fun e he c hc q hq => by
      have := accOff_lt he hc hq
      rw [keepL hpre hf1 (o := 1760 + accOff e c q) (by omega) (by simp; omega)]
      exact hA.prod e he c hc q hq
  refine call_leaf hpc1 hred (redPre hpre hk1 hF1.frame ha ho hsp1) fun st2 hpc2 hsp2 hQ => .done _ ?_
  obtain ⟨hout, hfQ, hsv⟩ := redOut hpre ha ho hacc hQ
  have hX : ∀ p, ((∃ q ∈ [(0, 56, 64)], (G m).toNat + q.2.1 ≤ p.toNat ∧ p.toNat < (G m).toNat + q.2.2) ∨
      ((G m).toNat + 224 ≤ p.toNat ∧ p.toNat < (G m).toNat + 352)) → KW m p ∧ p.toNat ≠ (G m).toNat + 79 :=
    fun p hp => by
      unfold KW
      rcases hp with hp | hp
      · have := inL (lo := 56) (hi := 64) (by decide) hp; omega
      · omega
  refine ⟨hpc2, kmid_next hpre hM (hf1.trans hfQ) (fun p hp => (hX p hp).1) (fun p hp => (hX p hp).2)
    ((hsv.1 .rbp rfl).trans (hkq .rbp (by simp [keepR]))) (hsv.2.2.trans hm1.df) ((hm1.kept hwf).trans hsv.2.1)
    (by rw [hsp2, hsp1, BitVec.add_assoc]; rfl) ((hsv.1 .r12 rfl).trans (hkq .r12 (by simp [keepR])))
    ((hsv.1 .r13 rfl).trans (hkq .r13 (by simp [keepR]))) ((hsv.1 .rbx rfl).trans (hkq .rbx (by simp [keepR]))),
    (hsv.1 .r14 rfl).trans ((hkq .r14 (by simp [keepR])).trans hA.r14), hout⟩

end

end

end X86.Pilot.PairSteps6
