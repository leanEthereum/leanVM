module

public import X86.Pilot.LayoutOfKappaS318
public import X86.Pilot.LayoutOfTurnWalks

/-!
# `cpu::layout::layout_of`: what every point of a turn keeps

Relative to the memory `d0` at the turn's head (block 5, table `t`), until the first `table_blocks`: the caller's
frame, the body's words, the table order's bytes, every byte outside `Xk` (the window and the frame below the
headers, the frame above them, the registry, bytes fresh at `d0`) as at `d0`, the registry's entries at `d0`'s data
bytes, the body at `d0` (`TFix`). Through a walk in the frame (`TFix.walkR`) and a callee (`TFix.step`).
-/

namespace X86.Pilot.LayoutOf

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.CoordModel X86.Pilot.PushKit

@[expose] public section

variable [XHost] [AllocModel]

/-- **What every point of a turn keeps** until the first `table_blocks`. -/
structure TFix (m : MachineData) (t : Nat) (d0 : DataMem) (st : MachineState) : Prop where
  cf : CallFrame m (F m) (ws m) st.data
  fw : WordsAt st.data.dmem (F m) (fws m)
  od : ∀ i < 6, st.data.dmem.get? (F m + BitVec.ofNat 64 (440 + i)) = some (UInt8.ofNat i)
  fr : SameOutside d0 st.data.dmem (Xk m d0)
  lv : ∀ q, (d0.get? q).isSome → live st.data.dmem q = live d0 q
  bd : Body m d0 t
  k0 : Kept m.dmem d0
  kd : Kept d0 st.data.dmem

/-- The turn's head as the base of its `TFix`. -/
theorem AtL3.tfix {k t : Nat} {m : MachineData} {st : MachineState} (h : AtL3 k m t st) :
    TFix m t st.data.dmem st :=
  ⟨h.cf, h.fw, h.order, SameOutside.refl _ _, fun _ _ => rfl, h.bd, h.bd.kp, fun _ h => h⟩

/-- A walk's writes miss the table order's bytes (region offsets 456 to 462). -/
def odOk (lim : List (Nat × Nat × Nat)) : Bool := lim.all fun q => decide (q.2.2 ≤ 456) || decide (462 ≤ q.2.1)

/-- **`TFix` through a walk** in the frame (region 0 at `Fb`), missing the caller's and the body's words and the
order's bytes. -/
theorem TFix.walkR {m : MachineData} (hpre : Pre m) {t : Nat} {d0 : DataMem} {st st1 : MachineState}
    (h : TFix m t d0 st) {S : SState} {vars : Nat → BitVec 64} {ret : BitVec 64} {R : List (BitVec 64 × Nat)}
    (hR : R[0]? = some (Fb m, 960)) (hm : Match (Env.ofMachine st.data R vars ret) S st1.data)
    (hwf : (Env.ofMachine st.data R vars ret).WF) {lim : List (Nat × Nat × Nat)}
    (hw : writesWithin S lim = true) (hl : limOk lim = true) (hav : wordsAvoid (wsh (ws m)) 0 960 lim = true)
    (hav2 : wordsAvoid (wsh (fws m)) 0 960 lim = true) (hod : odOk lim = true) : TFix m t d0 st1 := by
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
    of_wsh (WordsAt.walk1 (wsh_of h.fw) hm hwf hw hR hav2 (limOk_r hl)), fun i hi => ?_,
    (h.fr.trans f0).mono fun a ha => ha.elim id fun hx => xk_lim hpre d0 hl hx,
    fun q hq => (hlv q).trans (h.lv q hq), h.bd, h.k0, h.kd.trans (hm.kept hwf)⟩
  rw [f0 _ fun hx => ?_]
  · exact h.od i hi
  obtain ⟨p, hp, h1, h2⟩ := hx
  have := List.all_eq_true.mp hod p hp
  have h3 := List.all_eq_true.mp hl p hp
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at this h3
  have e : Fb m + BitVec.ofNat 64 (456 + i) = F m + BitVec.ofNat 64 (440 + i) := by
    rw [show 456 + i = (440 + i) + 16 by omega, Fb_add]
  rw [← e, toNat_add_ofNat _ _ (by omega)] at h1 h2
  omega

/-- **`TFix` through a callee** writing what `Xk` allows or bytes not data memory before it, missing the order. -/
theorem TFix.step {m : MachineData} (hpre : Pre m) {t : Nat} {d0 : DataMem} {st st2 : MachineState}
    (h : TFix m t d0 st) (hcf : CallFrame m (F m) (ws m) st2.data)
    (hfw : WordsAt st2.data.dmem (F m) (fws m)) {X : BitVec 64 → Prop}
    (hf : SameOutside st.data.dmem st2.data.dmem X) (hX : ∀ a, X a → Xk m d0 a ∨ st.data.dmem.get? a = none)
    (hod : ∀ i < 6, ¬X (F m + BitVec.ofNat 64 (440 + i)))
    (hlv : ∀ q, (st.data.dmem.get? q).isSome → live st2.data.dmem q = live st.data.dmem q)
    (hkd : Kept d0 st2.data.dmem) : TFix m t d0 st2 := by
  refine ⟨hcf, hfw, fun i hi => (hf _ (hod i hi)).trans (h.od i hi), (h.fr.trans hf).mono fun a ha => ha.elim id
    fun hx => ?_, fun q hq => (hlv q (h.kd q hq)).trans (h.lv q hq), h.bd, h.k0, hkd⟩
  rcases hX a hx with h1 | h1
  · exact h1
  · by_cases hg : InRange base size a
    · exact .inr (.inr (.inl hg))
    · exact .inr (.inr (.inr (fresh0 hpre h.fr h.cf.kept hg h1)))

end

end X86.Pilot.LayoutOf
