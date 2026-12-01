module

public import X86.Pilot.LayoutOfFinKit
public import X86.Pilot.LayoutOfKappaS318

/-!
# `cpu::layout::layout_of`: what the end keeps

From `__rust_alloc` on, `log_bytecode`'s frame word is reused: the end keeps only the frame words it reads (`fwsE`:
`&rows`, the result, `taus`) in `KE`, `KFix` otherwise. Through a walk (`KE.walkR`, its writes off those words by
`avoidE`), a callee (`KE.step`), a `free` of a block fresh at the base (`KE.free`).
-/

namespace X86.Pilot.LayoutOf

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.CoordModel X86.Pilot.PushKit

@[expose] public section

/-- The frame words the end reads: `&rows` (128), the result (224), `taus` (456). -/
def fwsE (m : MachineData) : List (Nat × BitVec 64) :=
  [(128, rowsP m), (224, outOf m)] ++ (List.range 6).map fun t => (456 + 8 * t, BitVec.ofNat 64 (tauOf m t))

theorem fwsE_off (m : MachineData) : ∀ p ∈ fwsE m, p.1 = 128 ∨ p.1 = 224 ∨ (456 ≤ p.1 ∧ p.1 + 8 ≤ 504) := by
  intro p hp
  simp only [fwsE, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map, List.mem_range] at hp
  rcases hp with (rfl | rfl) | ⟨t, ht, rfl⟩ <;> simp <;> omega

theorem fwsE_sub (m : MachineData) : ∀ p ∈ fwsE m, p ∈ fws m := by
  intro p hp
  simp only [fwsE, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with (rfl | rfl) | h
  · simp [fws]
  · simp [fws]
  · exact List.mem_append_right _ h

/-- A walk's writes in region 0 off the end's frame words. -/
theorem avoidE (m : MachineData) {lim : List (Nat × Nat × Nat)}
    (hl : lim.all (fun q => q.1 != 0 || decide (q.2.2 ≤ 144) || (decide (152 ≤ q.2.1) && decide (q.2.2 ≤ 240)) ||
      (decide (248 ≤ q.2.1) && decide (q.2.2 ≤ 472)) || decide (520 ≤ q.2.1)) = true) :
    wordsAvoid (wsh (fwsE m)) 0 960 lim = true := by
  refine List.all_eq_true.mpr fun p hp => ?_
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  have hq' := fwsE_off m q hq
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨by omega, List.all_eq_true.mpr fun r hr => ?_⟩
  have := List.all_eq_true.mp hl r hr
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at this ⊢
  omega

variable [XHostV] [AllocModel]

/-- **What every point from `__rust_alloc` on keeps**: `KFix` with the end's frame words. -/
structure KE (m : MachineData) (d0 : DataMem) (st : MachineState) : Prop where
  cf : CallFrame m (F m) (ws m) st.data
  fw : WordsAt st.data.dmem (F m) (fwsE m)
  fr : SameOutside d0 st.data.dmem (Xk m d0)
  lv : ∀ q, (d0.get? q).isSome → live st.data.dmem q = live d0 q
  bd : Body m d0 6
  k0 : Kept m.dmem d0
  kd : Kept d0 st.data.dmem

theorem KFix.toKE {m : MachineData} {d0 : DataMem} {st : MachineState} (h : KFix m d0 st) : KE m d0 st :=
  ⟨h.cf, fun p hp => h.fw p (fwsE_sub m p hp), h.fr, h.lv, h.bd, h.k0, h.kd⟩

/-- **`KE` through a walk** in the frame (region 0 at `Fb`), missing the caller's and the end's words. -/
theorem KE.walkR {m : MachineData} (hpre : Pre m) {d0 : DataMem} {st st1 : MachineState} (h : KE m d0 st)
    {S : SState} {vars : Nat → BitVec 64} {ret : BitVec 64} {R : List (BitVec 64 × Nat)}
    (hR : R[0]? = some (Fb m, 960)) (hm : Match (Env.ofMachine st.data R vars ret) S st1.data)
    (hwf : (Env.ofMachine st.data R vars ret).WF) {lim : List (Nat × Nat × Nat)}
    (hw : writesWithin S lim = true) (hl : limOk lim = true) (hav : wordsAvoid (wsh (ws m)) 0 960 lim = true)
    (hav2 : wordsAvoid (wsh (fwsE m)) 0 960 lim = true) : KE m d0 st1 := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  have hwG := hpre.wG
  have hbw := AllocModel.base_nw
  unfold Apart at hwG
  unfold NoWrap at hbw
  have f0 := frR hm hwf hw (r := 0) hR (limOk_r hl)
  have hlv : ∀ q, live st1.data.dmem q = live st.data.dmem q := MallocKit.live_eq f0 fun i hi hx => by
    have := xk_lim hpre d0 hl hx
    obtain ⟨p, hp, h1, h2⟩ := hx
    have := List.all_eq_true.mp hl p hp
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at this
    rw [toNat_add_ofNat _ _ (by omega)] at h1 h2
    rcases this.2 with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> omega
  refine ⟨cf_unsh (CallFrame.walk1 (cf_sh h.cf) hm hwf hw hR hav (limOk_r hl)),
    of_wsh (WordsAt.walk1 (wsh_of h.fw) hm hwf hw hR hav2 (limOk_r hl)),
    (h.fr.trans f0).mono fun a ha => ha.elim id fun hx => xk_lim hpre d0 hl hx,
    fun q hq => (hlv q).trans (h.lv q hq), h.bd, h.k0, h.kd.trans (hm.kept hwf)⟩

/-- **`KE` through a callee** writing what `Xk` allows or bytes not data memory before it. -/
theorem KE.step {m : MachineData} (hpre : Pre m) {d0 : DataMem} {st st2 : MachineState} (h : KE m d0 st)
    (hcf : CallFrame m (F m) (ws m) st2.data)
    (hfw : WordsAt st2.data.dmem (F m) (fwsE m)) {X : BitVec 64 → Prop}
    (hf : SameOutside st.data.dmem st2.data.dmem X) (hX : ∀ a, X a → Xk m d0 a ∨ st.data.dmem.get? a = none)
    (hlv : ∀ q, (st.data.dmem.get? q).isSome → live st2.data.dmem q = live st.data.dmem q)
    (hkd : Kept d0 st2.data.dmem) : KE m d0 st2 := by
  refine ⟨hcf, hfw, (h.fr.trans hf).mono fun a ha => ha.elim id fun hx => ?_,
    fun q hq => (hlv q (h.kd q hq)).trans (h.lv q hq), h.bd, h.k0, hkd⟩
  rcases hX a hx with h1 | h1
  · exact h1
  · by_cases hg : InRange base size a
    · exact .inr (.inr (.inl hg))
    · exact .inr (.inr (.inr (fresh0 hpre h.fr h.cf.kept hg h1)))

/-- What a `free` called from the frame may write: the block, the registry, its window. -/
def FX (b : BitVec 64) (n : Nat) (st : MachineState) (x : BitVec 64) : Prop :=
  InRange b n x ∨ InRange base size x ∨ InRange (Alloc.win st.data) stack x

/-- A block fresh at the base, apart from the freed one, misses what a `free` called from the frame writes. -/
theorem FX_fresh {m : MachineData} (hpre : Pre m) {d0 : DataMem} (hk0 : Kept m.dmem d0) {st1 : MachineState}
    (hsp1 : rspOf st1.data = F m - 8#64) {b : BitVec 64} {n : Nat} {c : BitVec 64} {nc : Nat}
    (hc0 : ∀ i < nc, d0.get? (c + BitVec.ofNat 64 i) = none) (hcn : NoWrap c nc) (hcg : Apart c nc base size)
    (hcb : Apart c nc b n) (hbn : NoWrap b n) : ∀ i < nc, ¬FX b n st1 (c + BitVec.ofNat 64 i) := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  have hwn : NoWrap (W m) (wN + 8) := hpre.wNw
  unfold NoWrap at hwn
  have hs1 : (rspOf st1.data).toNat = (F m).toNat - 8 := by
    rw [hsp1, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, toNat_below (by omega)]
  have eWin : (Alloc.win st1.data).toNat = (F m).toNat - 8 - stack := by
    unfold Alloc.win; rw [toNat_below (by omega), hs1]
  intro i hi hx
  rcases hx with hx | hx | hx
  · exact not_inRange_of_apart hcb hcn hbn hi hx
  · exact not_inRange_of_apart hcg hcn AllocModel.base_nw hi hx
  · rw [inRange_iff (by omega)] at hx
    have := hk0 _ (win_some hpre (a := c + BitVec.ofNat 64 i) (by rw [inRange_iff (by omega)]; omega))
    rw [hc0 i hi] at this; exact absurd this (by decide)

/-- **A `free` of a block fresh at the base**, from a call leaf with RSP `F - 8`: `KE` kept, the frame's words, the
callee-saved registers and every byte outside `FX` kept, every other registry entry kept. -/
theorem KE.free {k i : Nat} (hfree : Spec (Labels.label "free") FreePre FreePost) {m : MachineData} (hpre : Pre m)
    {d0 : DataMem} {env : Env} {st1 : MachineState} (h : KE m d0 st1) (hpc : Stop.Ok env k st1 (.call "free" i))
    (hsp1 : rspOf st1.data = F m - 8#64) {b : BitVec 64} {n : Nat} (hdi : reg st1.data .rdi = b) (hb0 : b ≠ 0)
    (hn : 0 < n) (hlv : live st1.data.dmem b = some n) (hmap : Mapped st1.data.dmem b n) (hnw : NoWrap b n)
    (hrg : Apart b n base size) (hf0 : ∀ i < n, d0.get? (b + BitVec.ofNat 64 i) = none)
    {R : MachineState → Prop}
    (cont : ∀ st2 : MachineState, st2.pc = Host.addrOf (k + i) → rspOf st2.data = F m → KE m d0 st2 →
      (∀ r, calleeSaved r = true → reg st2.data r = reg st1.data r) →
      SameOutside st1.data.dmem st2.data.dmem (FX b n st1) →
      (∀ o, o + 8 ≤ 944 → word st2.data.dmem (F m + BitVec.ofNat 64 o) = word st1.data.dmem (F m + BitVec.ofNat 64 o)) →
      (∀ x, x ≠ b → live st2.data.dmem x = live st1.data.dmem x) → Eventually stepX R st2) :
    Eventually stepX R st1 := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  have hk1 := h.cf.kept
  have hk0 := h.k0
  have hwG := hpre.wG
  have hbw := AllocModel.base_nw
  have hwn : NoWrap (W m) (wN + 8) := hpre.wNw
  unfold Apart at hwG
  unfold NoWrap at hbw hwn
  have hs1 : (rspOf st1.data).toNat = (F m).toNat - 8 := by
    rw [hsp1, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, toNat_below (by omega)]
  have eWin : (Alloc.win st1.data).toNat = (F m).toNat - 8 - stack := by
    unfold Alloc.win; rw [toNat_below (by omega), hs1]
  have hbF : ∀ i < n, m.dmem.get? (b + BitVec.ofNat 64 i) = none := fun i hi => by
    cases hx : m.dmem.get? (b + BitVec.ofNat 64 i) with
    | none => rfl
    | some y => have := hk0 _ (by rw [hx]; rfl); rw [hf0 i hi] at this; exact absurd this (by decide)
  have hbW : Apart b n (W m) (wN + 8) := fresh_ap hbF hnw hn hpre.wMap (by omega)
  have hbn := hnw
  unfold NoWrap at hbn
  unfold Apart at hbW
  have wM : Mapped st1.data.dmem (Alloc.win st1.data) (stack + 8) := by
    have he : Alloc.win st1.data = W m + BitVec.ofNat 64 (wN - 936 - 8 - stack) :=
      BitVec.eq_of_toNat_eq (by rw [eWin, toNat_add_ofNat _ _ (by omega)]; omega)
    rw [he]; exact (hpre.wMap.shift (by omega)).of_kept hk1
  have hP : Alloc.FreePre st1.data := by
    refine ⟨⟨by omega, wM, by unfold NoWrap; omega, by unfold Apart; omega, h.cf.df.trans hpre.df⟩,
      .inr ⟨n, ?_⟩⟩
    rw [hdi]
    exact ⟨hlv, hmap, hnw, hrg, by unfold Apart; omega⟩
  have hlvb : live st1.data.dmem (reg st1.data .rdi) = some n := by rw [hdi]; exact hlv
  have hnz : reg st1.data .rdi ≠ 0 := by rw [hdi]; exact hb0
  have hFw : ∀ o, o + 8 ≤ 944 → ∀ j < 8, ¬FX b n st1 (F m + BitVec.ofNat 64 o + BitVec.ofNat 64 j) :=
    fun o ho j hj hx => by
      rcases hx with hx | hx | hx
      · rw [inRange_iff (by omega), off2, toNat_add_ofNat _ _ (by omega)] at hx
        omega
      · exact word_reg hpre ho j hj hx
      · exact word_low hpre ho (by omega) j hj hx
  refine CallFrame.free h.cf hpc hfree hP (X := fun x => InRange (reg st1.data .rdi) n x ∨
    InRange base size x ∨ InRange (Alloc.win st1.data) stack x) (Rf := InRange (reg st1.data .rdi) n)
    (fun d' hq => ?_) (fun p hp' j hj => ?_) fun st2 hpc2 hsp2 hq hcfo hcs2 => ?_
  · have h' := hq.2 n hlvb hnz
    exact ⟨h'.2.2.2.1, h'.2.2.2.2⟩
  · rw [hdi]; exact hFw p.1 (ws_off m p hp').2 j hj
  obtain ⟨-, hl2, hlq, hfr2, hso⟩ := hq.2 n hlvb hnz
  rw [hdi] at hl2 hlq hfr2 hso
  have hfr : SameOutside st1.data.dmem st2.data.dmem (FX b n st1) := hfr2
  have hkm2 : Kept m.dmem st2.data.dmem := fun x hx0 => hcfo.kept x (fun hr => by
    rw [hdi] at hr
    obtain ⟨i, hi, rfl⟩ := in_off' hr
    rw [hbF i hi] at hx0; exact absurd hx0 (by decide)) hx0
  have hX2 : ∀ x, FX b n st1 x → Xk m d0 x := fun x hx => by
    rcases hx with hx | hx | hx
    · obtain ⟨i, hi, rfl⟩ := in_off' hx
      exact .inr (.inr (.inr (hf0 i hi)))
    · exact .inr (.inr (.inl hx))
    · exact xk_win hpre d0 (by omega) (by omega) hx
  have hnb : ∀ x, (d0.get? x).isSome → x ≠ b := fun x hx e => by
    have := hf0 0 hn; rw [BitVec.add_zero, ← e] at this; rw [this] at hx; exact absurd hx (by decide)
  refine cont st2 hpc2 (by rw [hsp2, hsp1]; exact BitVec.sub_add_cancel _ _) ⟨CallFrame.rebase hcfo rfl hkm2,
    h.fw.keep hfr fun p hp' j hj => hFw p.1 (by have := fwsE_off m p hp'; omega) j hj,
    (h.fr.trans hfr).mono fun x hx => hx.elim id (hX2 x),
    fun x hx => (hlq x (hnb x hx)).trans (h.lv x hx), h.bd, hk0,
    fun x hx => hso.2.1 x (fun hr => by
      obtain ⟨i, hi, rfl⟩ := in_off' hr
      rw [hf0 i hi] at hx; exact absurd hx (by decide)) (h.kd x hx)⟩
    hcs2 hfr (fun o ho => hfr.word (hFw o ho)) hlq

end

end X86.Pilot.LayoutOf
