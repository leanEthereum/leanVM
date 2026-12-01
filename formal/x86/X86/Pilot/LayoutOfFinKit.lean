module

public import X86.Pilot.LayoutOfFinCuts
public import X86.Pilot.LayoutOfKappaEnd

/-!
# `cpu::layout::layout_of`: what the steps from block 56 share

The kappas' words and the vector kept by writes that miss them (`KsAt.keep`, `CV.keep`); a frame walk's bytes are
data memory at `d0` (`lim_some`), so it misses every block fresh at `d0`.
-/

namespace X86.Pilot.LayoutOf

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.CoordModel X86.Pilot.PushKit

@[expose] public section

theorem KsAt.keep {d d' : DataMem} {q : BitVec 64} {ks : List (Option (BitVec 64))} (h : KsAt d q ks)
    {X : BitVec 64 → Prop} (hf : SameOutside d d' X) (hq : ∀ i < 16 * ks.length, ¬X (q + BitVec.ofNat 64 i)) :
    KsAt d' q ks := fun j hj => by
  have w : ∀ o, o + 8 ≤ 16 * ks.length → word d' (q + BitVec.ofNat 64 o) = word d (q + BitVec.ofNat 64 o) :=
    fun o ho => hf.word fun i hi => by rw [off2]; exact hq _ (by omega)
  obtain ⟨e0, e8⟩ := h j hj
  exact ⟨(w _ (by omega)).trans e0, fun v hv => (w _ (by omega)).trans (e8 v hv)⟩

theorem CV.keep [AllocModel] {d0 : DataMem} {q : BitVec 64} {c : Nat} {p : BitVec 64} {cs : List (BitVec 64)}
    {d d' : DataMem} (h : CV d0 q c p cs d) {X : BitVec 64 → Prop} (hf : SameOutside d d' X)
    (hp : c ≠ 0 → ∀ i < c * 8, ¬X (p + BitVec.ofNat 64 i)) (hlv : c ≠ 0 → live d' p = live d p) :
    CV d0 q c p cs d' := by
  refine ⟨h.le, h.c63, h.dang, fun hc => ?_, fun i hi => ?_⟩
  · obtain ⟨o1, o2, o3, o4, o5, o6, o7⟩ := h.own hc
    exact ⟨o1, (hlv hc).trans o2, fun i hi => by rw [hf _ (hp hc i hi)]; exact o3 i hi, o4, o5, o6, o7⟩
  · have hc : c ≠ 0 := by have := h.le; omega
    rw [hf.word fun x hx => by rw [off2]; exact hp hc _ (by have := h.le; omega)]
    exact h.val i hi

variable [XHostV] [AllocModel]

/-- **`KFix` through a callee that may free** blocks fresh at `d0`: the registry's entries kept at `d0`'s data
bytes. -/
theorem KFix.stepD {m : MachineData} (hpre : Pre m) {d0 : DataMem} {st st2 : MachineState} (h : KFix m d0 st)
    (hcf : CallFrame m (F m) (ws m) st2.data) (hfw : WordsAt st2.data.dmem (F m) (fws m)) {X : BitVec 64 → Prop}
    (hf : SameOutside st.data.dmem st2.data.dmem X) (hX : ∀ a, X a → Xk m d0 a ∨ st.data.dmem.get? a = none)
    (hlv : ∀ q, (d0.get? q).isSome → live st2.data.dmem q = live st.data.dmem q)
    (hkd : Kept d0 st2.data.dmem) : KFix m d0 st2 := by
  refine ⟨hcf, hfw, (h.fr.trans hf).mono fun a ha => ha.elim id fun hx => ?_,
    fun q hq => (hlv q hq).trans (h.lv q hq), h.bd, h.k0, hkd⟩
  rcases hX a hx with h1 | h1
  · exact h1
  · by_cases hg : InRange base size a
    · exact .inr (.inr (.inl hg))
    · exact .inr (.inr (.inr (fresh0 hpre h.fr h.cf.kept hg h1)))

/-- A frame walk's bytes are data memory at `d0`. -/
theorem lim_some {m : MachineData} (hpre : Pre m) {d0 : DataMem} (hk0 : Kept m.dmem d0)
    {lim : List (Nat × Nat × Nat)} (hl : lim.all (fun q => decide (q.2.2 ≤ 960)) = true) {a : BitVec 64}
    (ha : ∃ p ∈ lim, (Fb m).toNat + p.2.1 ≤ a.toNat ∧ a.toNat < (Fb m).toNat + p.2.2) : (d0.get? a).isSome := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  obtain ⟨p, hp, h1, h2⟩ := ha
  have := List.all_eq_true.mp hl p hp
  simp only [decide_eq_true_eq] at this
  have e : a = Fb m + BitVec.ofNat 64 (a.toNat - (Fb m).toNat) :=
    BitVec.eq_of_toNat_eq (by rw [toNat_add_ofNat _ _ (by omega)]; omega)
  rw [e]
  exact (frameM hpre hk0).1 _ (by omega)

/-- A byte fresh at `d0` misses a frame walk's writes. -/
theorem lim_miss {m : MachineData} (hpre : Pre m) {d0 : DataMem} (hk0 : Kept m.dmem d0)
    {lim : List (Nat × Nat × Nat)} (hl : lim.all (fun q => decide (q.2.2 ≤ 960)) = true) {a : BitVec 64}
    (ha : d0.get? a = none) : ¬∃ p ∈ lim, (Fb m).toNat + p.2.1 ≤ a.toNat ∧ a.toNat < (Fb m).toNat + p.2.2 :=
  fun hx => by have := lim_some hpre hk0 hl hx; rw [ha] at this; exact absurd this (by decide)

end

end X86.Pilot.LayoutOf
