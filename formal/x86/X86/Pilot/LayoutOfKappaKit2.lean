module

public import X86.Pilot.LayoutOfKappaGeo
public import X86.Cfg.Tac2
public import X86.Cfg.Tac2Kit

/-!
# `cpu::layout::layout_of`: `KFix` through a walk and through a callee

A walk writing the frame below the headers or above them (`KFix.walk`), a callee whose writes are what `Xk` allows
or bytes not data memory before it (`KFix.step`).
-/

namespace X86.Pilot.LayoutOf

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.CoordModel X86.Pilot.PushKit

@[expose] public section

variable [XHostV] [AllocModel]

/-- The frame's ranges a walk may write, in region offsets: below the headers or above them. -/
def limOk (lim : List (Nat × Nat × Nat)) : Bool :=
  lim.all fun q => q.1 == 0 && ((decide (8 ≤ q.2.1) && decide (q.2.2 ≤ 288)) ||
    (decide (360 ≤ q.2.1) && decide (q.2.2 ≤ 904)))

omit [XHostV] [AllocModel] in
theorem limOk_r {lim : List (Nat × Nat × Nat)} (h : limOk lim = true) : lim.all (fun p => p.1 == 0) = true :=
  List.all_eq_true.mpr fun q hq => by
    have := List.all_eq_true.mp h q hq
    simp only [Bool.and_eq_true] at this
    exact this.1

theorem xk_lim {m : MachineData} (hpre : Pre m) (d0 : DataMem) {lim : List (Nat × Nat × Nat)} (h : limOk lim = true)
    {a : BitVec 64} (ha : ∃ p ∈ lim, (Fb m).toNat + p.2.1 ≤ a.toNat ∧ a.toNat < (Fb m).toNat + p.2.2) :
    Xk m d0 a := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  have hwn : NoWrap (W m) (wN + 8) := hpre.wNw
  unfold NoWrap at hwn
  have hFn : (F m + 344#64).toNat = (F m).toNat + 344 := toNat_add_ofNat _ _ (by omega)
  obtain ⟨p, hp, h1, h2⟩ := ha
  have := List.all_eq_true.mp h p hp
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at this
  rcases this.2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · exact .inl (by rw [inRange_iff (by omega)]; omega)
  · exact .inr (.inl (by rw [inRange_iff (by rw [hFn]; omega), hFn]; omega))

/-- **`KFix` through a walk** in the frame (region 0 at `Fb`), missing the caller's and the body's words. -/
theorem KFix.walk {m : MachineData} (hpre : Pre m) {d0 : DataMem} {st st1 : MachineState} (h : KFix m d0 st)
    {S : SState} {vars : Nat → BitVec 64} {ret : BitVec 64}
    (hm : Match (Env.ofMachine st.data [(Fb m, 960)] vars ret) S st1.data)
    (hwf : (Env.ofMachine st.data [(Fb m, 960)] vars ret).WF) {lim : List (Nat × Nat × Nat)}
    (hw : writesWithin S lim = true) (hl : limOk lim = true) (hav : wordsAvoid (wsh (ws m)) 0 960 lim = true)
    (hav2 : wordsAvoid (wsh (fws m)) 0 960 lim = true) : KFix m d0 st1 := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  have hwG := hpre.wG
  have hbw := AllocModel.base_nw
  unfold Apart at hwG
  unfold NoWrap at hbw
  have f0 := frR hm hwf hw (r := 0) rfl (limOk_r hl)
  have hlv : ∀ q, live st1.data.dmem q = live st.data.dmem q := MallocKit.live_eq f0 fun i hi hx => by
    have := xk_lim hpre d0 hl hx
    obtain ⟨p, hp, h1, h2⟩ := hx
    have := List.all_eq_true.mp hl p hp
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at this
    rw [toNat_add_ofNat _ _ (by omega)] at h1 h2
    rcases this.2 with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> omega
  refine ⟨cf_unsh (CallFrame.walk1 (cf_sh h.cf) hm hwf hw rfl hav (limOk_r hl)),
    of_wsh (WordsAt.walk1 (wsh_of h.fw) hm hwf hw rfl hav2 (limOk_r hl)),
    (h.fr.trans f0).mono fun a ha => ha.elim id fun hx => xk_lim hpre d0 hl hx,
    fun q hq => (hlv q).trans (h.lv q hq), h.bd, h.k0, h.kd.trans (hm.kept hwf)⟩

/-- `KFix.walk` in an environment with more regions after the frame. -/
theorem KFix.walkR {m : MachineData} (hpre : Pre m) {d0 : DataMem} {st st1 : MachineState} (h : KFix m d0 st)
    {S : SState} {vars : Nat → BitVec 64} {ret : BitVec 64} {R : List (BitVec 64 × Nat)}
    (hR : R[0]? = some (Fb m, 960)) (hm : Match (Env.ofMachine st.data R vars ret) S st1.data)
    (hwf : (Env.ofMachine st.data R vars ret).WF) {lim : List (Nat × Nat × Nat)}
    (hw : writesWithin S lim = true) (hl : limOk lim = true) (hav : wordsAvoid (wsh (ws m)) 0 960 lim = true)
    (hav2 : wordsAvoid (wsh (fws m)) 0 960 lim = true) : KFix m d0 st1 := by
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

/-- **`KFix` through a callee** writing what `Xk` allows or bytes not data memory before it. -/
theorem KFix.step {m : MachineData} (hpre : Pre m) {d0 : DataMem} {st st2 : MachineState} (h : KFix m d0 st)
    (hcf : CallFrame m (F m) (ws m) st2.data)
    (hfw : WordsAt st2.data.dmem (F m) (fws m)) {X : BitVec 64 → Prop}
    (hf : SameOutside st.data.dmem st2.data.dmem X) (hX : ∀ a, X a → Xk m d0 a ∨ st.data.dmem.get? a = none)
    (hlv : ∀ q, (st.data.dmem.get? q).isSome → live st2.data.dmem q = live st.data.dmem q)
    (hkd : Kept d0 st2.data.dmem) : KFix m d0 st2 := by
  refine ⟨hcf, hfw, (h.fr.trans hf).mono fun a ha => ha.elim id fun hx => ?_,
    fun q hq => (hlv q (h.kd q hq)).trans (h.lv q hq), h.bd, h.k0, hkd⟩
  rcases hX a hx with h1 | h1
  · exact h1
  · by_cases hg : InRange base size a
    · exact .inr (.inr (.inl hg))
    · exact .inr (.inr (.inr (fresh0 hpre h.fr h.cf.kept hg h1)))

end

end X86.Pilot.LayoutOf
