module

public import X86.Pilot.IsaFromKit

/-!
# `Program::from`: a `g_pow` turn

From the `g_pow` loop's head at exponent `i` (`AtG`): `g_pow` of the exponent's `u32` in the frame, its result stored
in the tuple, then the head at `i + 1`, or after the last exponent the words stored after the powers, the tuple copied
and the store loop's head at column 2 (`AtS`).
-/

namespace X86.Pilot.IsaFrom

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.ExtKit X86.Pilot.ByteVecKit X86.Code.F.From

@[expose] public section

theorem cnt_ok (op : Op) : cntOk (parts op).2.1 = true := by
  cases op <;> rfl

/-- A frame write's footprint as numbers keeps the words outside it. -/
theorem keepN {d d' : DataMem} {X : BitVec 64 → Prop} (hf : SameOutside d d' X) {b : BitVec 64} {o w : Nat}
    (hn : b.toNat + o + w ≤ 2 ^ 64) (hX : ∀ q, X q → q.toNat < b.toNat + o ∨ b.toNat + o + w ≤ q.toNat) :
    wordN d' (b + BitVec.ofNat 64 o) w = wordN d (b + BitVec.ofNat 64 o) w :=
  hf.wordN fun j hj hx => by
    have h := hX _ hx
    rw [← add_ofNat_add, toNat_add_ofNat _ _ (by omega)] at h
    omega

theorem keepW {d d' : DataMem} {X : BitVec 64 → Prop} (hf : SameOutside d d' X) {b : BitVec 64} {o : Nat}
    (hn : b.toNat + o + 8 ≤ 2 ^ 64) (hX : ∀ q, X q → q.toNat < b.toNat + o ∨ b.toNat + o + 8 ≤ q.toNat) :
    _root_.X86.word d' (b + BitVec.ofNat 64 o) = _root_.X86.word d (b + BitVec.ofNat 64 o) :=
  hf.word fun j hj hx => by
    have h := hX _ hx
    rw [← add_ofNat_add, toNat_add_ofNat _ _ (by omega)] at h
    omega

theorem wOff_rng (k : Nat) : 24 ≤ wOff k ∧ wOff k ≤ 56 := by
  unfold wOff
  by_cases h0 : k = 0 <;> by_cases h1 : k = 1 <;> by_cases h2 : k = 2 <;> simp [h0, h1, h2]

section
variable [AllocModel] [XHost]

theorem mt_at {m : MachineData} (hpre : Pre m) : BytesAt m.dmem GPow.mT GPow.mBytes := by
  have h := X86.Loaded.bytesAt hpre.img (l := GPow.mL) (bs := GPow.mBytes ++ []) (by decide +kernel)
  rwa [List.append_nil] at h

/-- `g_pow`'s result from a machine whose tables are the entry's. -/
theorem gpowM_eq {m d : MachineData} {P : BitVec 64} {cur : Nat → BitVec 64} (hpre : Pre m) (hM : M1 m P cur d)
    {e : Nat} (he : GPow.eOf d = e) : GPow.gpowM d = gpD m.dmem e := by
  have hlt : e < 2 ^ 32 := by rw [← he]; unfold GPow.eOf; omega
  unfold GPow.gpowM GPow.aOf GPow.bOf GPow.gLo GPow.gHi gpD
  rw [he]
  split
  · rename_i h0
    exact hM.word hpre hpre.lo (by omega)
  · rw [hM.word hpre hpre.lo (by omega), hM.word hpre hpre.hi (by omega)]

/-- The numbers of the frame. -/
theorem bo {m : MachineData} (hpre : Pre m) {o : Nat} (ho : o < 464) :
    (B G m + BitVec.ofNat 64 o).toNat = (B G m).toNat + o := by
  have g := geo hpre.sp hpre.al hpre.kNw
  have := g.hB
  have := g.e0
  have := g.h0
  exact toNat_add_ofNat _ _ (by omega)

/-- **A `g_pow` turn.** -/
theorem gturn {k : Nat} (hp : Placed code k) (hgp : Spec (Labels.label gpL) GPow.Pre GPow.Post) {m : MachineData}
    (hpre : Pre m) {P : BitVec 64} {pc i : Nat} {st : MachineState} (hA : AtG k m P pc i st) :
    Eventually (stepX) (fun st' => AtG k m P pc (i + 1) st' ∨ AtS k m P pc 2 st') st := by
  have g := geo hpre.sp hpre.al hpre.kNw
  have hK := g.hK
  have hB := g.hB
  have h0 := g.h0
  have e0 := g.e0
  have b16 := g.b16
  have hi := hA.hi
  have hc9 := cnt_le m pc
  have hc : cntOk (cntM m pc) = true := cnt_ok _
  obtain ⟨⟨c1, S1, s1⟩, hw1, hok1⟩ := g_some hc hi
  unfold gLeaf at hok1
  simp only [Bool.and_eq_true, beq_iff_eq] at hok1
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨q1, q2⟩, q3⟩, q4⟩, q5⟩, q6⟩, q7⟩, q8⟩, q9⟩, q10⟩ := hok1
  subst q1 q2
  -- The first walk: to `g_pow`.
  obtain ⟨fM, fN, -⟩ := Pre.fr0 hpre hA.mid.cf.kept
  let E1 := Env.ofMachine st.data [(B G m, 464)] (fun _ => 0) (Host.addrOf (k + 132)).toBitVec
  have hwf1 : E1.WF := Env.wf_of ⟨⟨fM, fN⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm1 : Match E1 (SG (cntM m pc) i) st.data := by
    match_with using [SG] [hA.rsp, hA.r13, hA.rbx] [b16]
  refine walk_then hp hw1 hwf1 ⟨rfl, trivial⟩ hA.ip hm1 ⟨fun st1 ⟨hm1', _, hpc1⟩ => ?_, trivial⟩
  have hM1 := hA.mid.walk hpre hm1' hwf1 q9 rfl (by decide) (by simp [wordsAvoid, ws1, pushW, hdrW])
  have hf1 := frR hm1' hwf1 q9 (r := 0) rfl (by decide)
  have hsp1 : rspOf st1.data = B G m + BitVec.ofNat 64 8 := (reg_of hm1' q7).trans (eval_ptr rfl 8)
  have hdi1 : reg st1.data .rdi = wordN st.data.dmem (B G m + BitVec.ofNat 64 (84 + 4 * i)) 4 :=
    (reg_of hm1' q3).trans (load_eqN (r := 0) rfl fM (by omega))
  have hk1 := hM1.cf.kept
  -- `g_pow`'s precondition.
  have hF1 : (GPow.F st1.data).toNat = (B G m).toNat - 96 := by
    unfold GPow.F
    rw [hsp1, toNat_below (by rw [bo hpre (by decide)]; omega), bo hpre (by decide)]
    omega
  have lk := hpre.lo.k
  have hk' := hpre.hi.k
  have mk := hpre.mt.k
  unfold Apart at lk hk' mk
  have hP1 : GPow.Pre st1.data := by
    obtain ⟨wm, wn⟩ := part_ok hpre.kMap hpre.kNw hk1 (b := GPow.F st1.data) (n := 112) (by omega) (by omega)
    refine ⟨by rw [hsp1, bo hpre (by decide)]; omega, by rw [hsp1, bo hpre (by decide)]; omega, wm, wn,
      hpre.lo.map.of_kept hk1, hpre.lo.nw, hpre.hi.map.of_kept hk1, hpre.hi.nw,
      hM1.bytesAt hpre (by simpa [GPow.mBytes] using hpre.mt) (mt_at hpre), hpre.mt.nw,
      by unfold Apart; omega, by unfold Apart; omega, by unfold Apart; omega, hpre.lh⟩
  refine call_leaf hpc1 hgp hP1 fun st2 hpc2 hsp2 hQ => ?_
  obtain ⟨hrax, hf2, hsv2⟩ := hQ
  have hM2 : M1 m P (curF m pc 0) st2.data := hM1.keepX hpre hf2 hsv2.2.1 (fun q hq => by
      rw [inRange_iff (by omega), hF1] at hq
      rw [inK_iff hpre]
      omega)
    (hM1.cf.keep hf2 (fun p hp j hj hx => by
      have ho := ws1_off m P p hp
      rw [inRange_iff (by omega), hF1, ← add_ofNat_add, bo hpre (by omega)] at hx
      omega) hsv2.2.2 hsv2.2.1)
  -- The power.
  have hex := hA.ex i hi
  have hel := hA.el i hi
  have he : GPow.eOf st1.data = expM m pc i := by
    unfold GPow.eOf
    rw [show st1.data.regs.get64 .rdi = reg st1.data .rdi from rfl, hdi1, hex, BitVec.toNat_ofNat]
    show expM m pc i % 2 ^ 64 % 2 ^ 32 = expM m pc i
    omega_only [hel]
  have hrax2 : reg st2.data .rax = gpD m.dmem (expM m pc i) := hrax.trans (gpowM_eq hpre hM1 he)
  -- The frame from the head to `g_pow`'s return.
  have hf12 : SameOutside st.data.dmem st2.data.dmem
      (fun q => (B G m).toNat - 96 ≤ q.toNat ∧ q.toNat < (B G m).toNat + 16) := (hf1.trans hf2).mono fun q hq => by
    rcases hq with ⟨p, hp, h1, h2⟩ | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp
      exact ⟨by omega, h2⟩
    · rw [inRange_iff (by omega), hF1] at hq
      omega
  have kw : ∀ o, 16 ≤ o → o + 8 ≤ 456 →
      _root_.X86.word st2.data.dmem (B G m + BitVec.ofNat 64 o) =
        _root_.X86.word st.data.dmem (B G m + BitVec.ofNat 64 o) :=
    fun o h1 h2 => keepW hf12 (by omega) fun q hq => by omega
  have kn : ∀ o, 16 ≤ o → o + 4 ≤ 456 →
      wordN st2.data.dmem (B G m + BitVec.ofNat 64 o) 4 = wordN st.data.dmem (B G m + BitVec.ofNat 64 o) 4 :=
    fun o h1 h2 => keepN hf12 (by omega) fun q hq => by omega
  -- The second walk.
  have hc10 : cntM m pc < 10 := by omega
  obtain ⟨⟨c3, S3, s3⟩, hw3, hmid, hlast⟩ := h_some hc hi
  obtain ⟨fM2, -, -⟩ := Pre.fr0 hpre hM2.cf.kept
  let E2 := Env.ofMachine st2.data [(B G m, 464)] (fun _ => 0) 0
  have hwf2 : E2.WF := Env.wf_of ⟨⟨fM2, fN⟩, trivial⟩ (List.pairwise_singleton _ _)
  have rsp2 : rspOf st2.data = B G m + BitVec.ofNat 64 16 := by
    rw [hsp2, hsp1, BitVec.add_assoc]
    rfl
  have r13_2 : reg st2.data .r13 = BitVec.ofNat 64 i := (hsv2.1 .r13 rfl).trans (reg_of hm1' q5)
  have rbx_2 : reg st2.data .rbx = BitVec.ofNat 64 (cntM m pc) := (hsv2.1 .rbx rfl).trans (reg_of hm1' q6)
  have rbp_2 : reg st2.data .rbp = BitVec.ofNat 64 (i + 1) := (hsv2.1 .rbp rfl).trans (reg_of hm1' q4)
  have dst2 : _root_.X86.word st2.data.dmem (B G m + BitVec.ofNat 64 48) =
      B G m + BitVec.ofNat 64 (144 + 8 * cntM m pc) :=
    (kw 48 (by decide) (by decide)).trans hA.dst
  have h20 : Match E2 ((init [464] [(.rsp, .ptr 0 16), (.r13, .lit i), (.rbx, .lit (cntM m pc)),
      (.rbp, .lit (i + 1))]).withAlign 0 4) st2.data := by
    match_with using [] [rsp2, r13_2, rbx_2, rbp_2] [b16]
  have hm2 : Match E2 (SH (cntM m pc) i) st2.data := by
    refine h20.withKnownBytes fun j hj => ?_
    show st2.data.dmem.get? _ = _
    rw [Env.base_eq (b := B G m) (n := 464) rfl, add_ofNat_add, get?_of_word (fM2.shift (by decide)) hj, dst2,
      show ((144 : Int) + 8 * (cntM m pc : Int)) = ((144 + 8 * cntM m pc : Nat) : Int) by omega, eval_ptr rfl]
  have r12_2 : reg st2.data .r12 = BitVec.ofNat 64 (nOf m) :=
    (hsv2.1 .r12 rfl).trans ((reg_all hm1' q8 (q := .r12) (by simp)).trans hA.r12)
  have r14_2 : reg st2.data .r14 = P := (hsv2.1 .r14 rfl).trans ((reg_all hm1' q8 (q := .r14) (by simp)).trans hA.r14)
  have r15_2 : reg st2.data .r15 = BitVec.ofNat 64 (16 * nOf m) :=
    (hsv2.1 .r15 rfl).trans ((reg_all hm1' q8 (q := .r15) (by simp)).trans hA.r15)
  have ld2 : ∀ o, o + 8 ≤ 464 → E2.load 0 o 8 = _root_.X86.word st2.data.dmem (B G m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 0) rfl fM2 ho
  by_cases hlt : i + 1 < cntM m pc
  · have h := hmid hlt
    unfold hLeaf at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨r1, r2⟩, r3⟩, r4⟩, r5⟩, r6⟩, r7⟩, r8⟩, r9⟩ := h
    subst r1 r2
    refine walk_then hp hw3 hwf2 ⟨trivial, trivial⟩ hpc2 hm2
      ⟨fun st3 ⟨hm3, _, hpc3⟩ => .done _ (.inl ?_), trivial⟩
    have hf3 := frR hm3 hwf2 r8 (r := 0) rfl (by simp)
    have hX3 : ∀ q : BitVec 64, (∃ p ∈ [(0, 144 + 8 * i, 152 + 8 * i)], (B G m).toNat + p.2.1 ≤ q.toNat ∧
        q.toNat < (B G m).toNat + p.2.2) → (B G m).toNat + 144 + 8 * i ≤ q.toNat ∧
          q.toNat < (B G m).toNat + 152 + 8 * i := fun q ⟨p, hp, h1, h2⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp
      dsimp only at h1 h2
      exact ⟨by omega, by omega⟩
    have k3 : ∀ o, 16 ≤ o → o + 8 ≤ 456 → (o + 8 ≤ 144 + 8 * i ∨ 152 + 8 * i ≤ o) →
        _root_.X86.word st3.data.dmem (B G m + BitVec.ofNat 64 o) =
          _root_.X86.word st.data.dmem (B G m + BitVec.ofNat 64 o) := fun o h1 h2 h3 =>
      (keepW hf3 (by omega) fun q hq => by have := hX3 q hq; omega).trans (kw o h1 h2)
    have k3n : ∀ o, 16 ≤ o → o + 4 ≤ 144 →
        wordN st3.data.dmem (B G m + BitVec.ofNat 64 o) 4 = wordN st.data.dmem (B G m + BitVec.ofNat 64 o) 4 :=
      fun o h1 h2 => (keepN hf3 (by omega) fun q hq => by have := hX3 q hq; omega).trans (kn o h1 (by omega))
    refine ⟨hpc3, hA.lt, hlt, (reg_of hm3 r5).trans (eval_ptr rfl 16),
      (reg_all hm3 r6 (q := .r12) (by simp)).trans r12_2, reg_of hm3 r3, reg_of hm3 r4,
      (reg_all hm3 r6 (q := .r14) (by simp)).trans r14_2, (reg_all hm3 r6 (q := .r15) (by simp)).trans r15_2,
      hA.el, fun s hs => (k3n _ (by omega) (by omega)).trans (hA.ex s hs), fun q hq => ?_,
      (k3 48 (by decide) (by decide) (by omega)).trans hA.dst, (k3 64 (by decide) (by decide) (by omega)).trans hA.nx,
      (k3 136 (by decide) (by decide) (by omega)).trans hA.sv, fun s hs => ?_,
      hM2.walk hpre hm3 hwf2 r8 rfl (by simp; omega) (by simp [wordsAvoid, ws1, pushW, hdrW]; omega)⟩
    · have hw := wOff_rng q
      exact (k3 _ (by omega) (by omega) (by omega)).trans (hA.wd q hq)
    · by_cases hsi : s = i
      · subst hsi
        simp only [Nat.lt_succ_self s, ↓reduceIte]
        rw [hm3.word hwf2 (r := 0) (sz := 464) (by rw [r9]; rfl) rfl (by omega), r7]
        exact hrax2
      · rw [k3 _ (by omega) (by omega) (by omega), hA.tp s hs]
        by_cases h1 : s < i
        · simp only [h1, show s < i + 1 by omega, ↓reduceIte]
        · simp only [h1, show ¬s < i + 1 by omega, ↓reduceIte]
  · have hl : i + 1 = cntM m pc := by omega
    have h := hlast hl
    unfold eLeaf at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨r1, r2⟩, r3⟩, r4⟩, r5⟩, r6⟩, r7⟩, r8⟩, r9⟩, r10⟩, r11⟩ := h
    subst r1 r2
    refine walk_then hp hw3 hwf2 ⟨trivial, trivial⟩ hpc2 hm2
      ⟨fun st3 ⟨hm3, _, hpc3⟩ => .done _ (.inr ?_), trivial⟩
    refine ⟨hpc3, hA.lt, Nat.le_refl _, by decide, (reg_of hm3 r7).trans (eval_ptr rfl 16), reg_of hm3 r3, ?_, ?_,
      (reg_all hm3 r8 (q := .r12) (by simp)).trans r12_2, ?_, (reg_all hm3 r8 (q := .r14) (by simp)).trans r14_2,
      (reg_all hm3 r8 (q := .r15) (by simp)).trans r15_2, fun s hs => ?_,
      hM2.walk hpre hm3 hwf2 r10 rfl (by decide) (by simp [wordsAvoid, ws1, pushW, hdrW])⟩
    · refine (reg_of hm3 r4).trans ?_
      rw [show (Sym.load 0 136 8).eval E2 = E2.load 0 136 8 from rfl, ld2 136 (by decide),
        kw 136 (by decide) (by decide), hA.sv, Nat.sub_self, Nat.zero_mul, Nat.add_zero]
    · refine (reg_of hm3 r5).trans ?_
      rw [show (Sym.load 0 136 8).eval E2 = E2.load 0 136 8 from rfl, ld2 136 (by decide),
        kw 136 (by decide) (by decide), hA.sv]
    · refine (reg_of hm3 r6).trans ?_
      rw [show (Sym.load 0 64 8).eval E2 = E2.load 0 64 8 from rfl, ld2 64 (by decide),
        kw 64 (by decide) (by decide), hA.nx]
    · have hcp := beq_iff_eq.mp (List.all_eq_true.mp r9 s (List.mem_range.mpr hs))
      rw [hm3.word hwf2 (r := 0) (sz := 464) (by rw [r11]; rfl) rfl (by omega), hcp, tup_getD]
      unfold tS
      by_cases h1 : s + 1 < cntM m pc
      · simp only [h1, show s < cntM m pc by omega, ↓reduceIte]
        rw [show (Sym.load 0 (144 + 8 * s) 8).eval E2 = E2.load 0 (144 + 8 * s) 8 from rfl, ld2 _ (by omega),
          kw _ (by omega) (by omega), hA.tp s hs]
        simp only [show s < i by omega, ↓reduceIte]
      · simp only [h1, ↓reduceIte]
        by_cases h2 : s + 1 = cntM m pc
        · simp only [h2, show s < cntM m pc by omega, ↓reduceIte]
          rw [show (Sym.reg .rax).eval E2 = reg st2.data .rax from rfl, hrax2, show s = i by omega]
        · simp only [h2, show ¬s < cntM m pc by omega, ↓reduceIte]
          by_cases h3 : s < cntM m pc + 4
          · have hw := wOff_rng (s - cntM m pc)
            simp only [h3, ↓reduceIte]
            rw [show (Sym.load 0 (wOff (s - cntM m pc)) 8).eval E2 = E2.load 0 (wOff (s - cntM m pc)) 8 from rfl,
              ld2 _ (by omega), kw _ (by omega) (by omega), hA.wd _ (by omega)]
          · simp only [h3, ↓reduceIte]
            rw [show (Sym.load 0 (144 + 8 * s) 8).eval E2 = E2.load 0 (144 + 8 * s) 8 from rfl, ld2 _ (by omega),
              kw _ (by omega) (by omega), hA.tp s hs]
            simp only [show ¬s < i by omega, ↓reduceIte]

end

end

end X86.Pilot.IsaFrom
