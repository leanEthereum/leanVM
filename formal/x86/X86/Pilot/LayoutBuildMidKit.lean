module

public import X86.Pilot.LayoutBuildSplitLem
public import X86.Pilot.LayoutBuildQZero

/-!
# `cpu::layout::build`: what `MidOk`'s steps share

A step writing only the frame and one temporary buffer keeps `MK` (`MK.step`); a block fresh at the entry is apart
from a range of data memory (`fApart`); a byte of a sub-range (`inSub`).
-/

namespace X86.Pilot.LayoutBuild

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit

@[expose] public section

/-- A block whose bytes were not data memory is apart from a range that was. -/
theorem fApart {d0 : DataMem} {p a : BitVec 64} {n k : Nat}
    (hb : ∀ i < n, d0.get? (p + BitVec.ofNat 64 i) = none) (hp : NoWrap p n) (hm : Mapped d0 a k) (hn : 0 < n)
    (hk : 0 < k) : Apart p n a k := by
  unfold NoWrap at hp
  unfold Apart
  refine Classical.byContradiction fun hc => ?_
  rcases Nat.le_total a.toNat p.toNat with h | h
  · have e : a + BitVec.ofNat 64 (p.toNat - a.toNat) = p := by
      apply BitVec.eq_of_toNat_eq
      rw [toNat_add_ofNat _ _ (by omega)]
      omega
    have h1 := hm (p.toNat - a.toNat) (by omega)
    have h0 := hb 0 hn
    rw [BitVec.add_zero] at h0
    rw [e, h0] at h1
    exact absurd h1 (by decide)
  · have e : p + BitVec.ofNat 64 (a.toNat - p.toNat) = a := by
      apply BitVec.eq_of_toNat_eq
      rw [toNat_add_ofNat _ _ (by omega)]
      omega
    have h1 := hm 0 (by omega)
    have h0 := hb (a.toNat - p.toNat) (by omega)
    rw [BitVec.add_zero] at h1
    rw [e] at h0
    rw [h0] at h1
    exact absurd h1 (by decide)

theorem lbOff {a q : BitVec 64} {n : Nat} (h : InRange a n q) : ∃ i < n, q = a + BitVec.ofNat 64 i :=
  ⟨(q - a).toNat, h, by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]⟩

/-- A byte of a sub-range. -/
theorem inSub {p a : BitVec 64} {o n N : Nat} (hp : NoWrap p N) (ho : o + n ≤ N)
    (h : InRange (p + BitVec.ofNat 64 o) n a) : InRange p N a := by
  have hn : 0 < n := by unfold InRange at h; omega
  unfold NoWrap at hp
  rw [inRange_iff (by omega)]
  rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at h
  omega

theorem inMono {p a : BitVec 64} {n N : Nat} (h : InRange p n a) (hn : n ≤ N) : InRange p N a := by
  unfold InRange at *; omega

/-- No byte in two apart ranges. -/
theorem apX {a b x : BitVec 64} {n k : Nat} (hA : Apart a n b k) (ha : NoWrap a n) (hb : NoWrap b k)
    (h1 : InRange a n x) (h2 : InRange b k x) : False := by
  obtain ⟨j, hj, rfl⟩ := lbOff h1
  exact not_inRange_of_apart hA ha hb hj h2

section
variable [AllocModel] [XHostV]

omit [XHostV] in
/-- An entry byte of a buffer is fresh at the entry. -/
theorem Own.none {m : MachineData} {d : DataMem} {p a : BitVec 64} {n : Nat} (h : Own m d p n) (ha : InRange p n a) :
    m.dmem.get? a = none := by
  have hn : n ≠ 0 := by intro h0; unfold InRange at ha; omega
  rw [inR_eq (p := p) (a := a)]
  exact (h.2 hn).2.2.2.2.2 _ ha

/-- **A step writing only the frame's top and the buffer `(p, n)`** keeps `MK` (`n = 0`, `p = 8`: the frame only). -/
theorem MK.step {D : Nat} {TP : MachineData → Prop} {m : MachineData} (h : Pre D TP m) {G Q : BitVec 64}
    {bs : List (BitVec 64 × Nat)} {d d' : MachineData} (hk : MK D m G Q bs d) (cf : CallFrame m (F m) (ws m) d')
    (hkd : Kept d.dmem d'.dmem) (hG : (G, 8 * gpn m) ∈ bs) (hQ : (Q, 8 * qn m) ∈ bs) {p : BitVec 64} {n : Nat}
    (pO : Own m d.dmem p n) (hpG : n ≠ 0 → 8 * gpn m ≠ 0 → Apart p n G (8 * gpn m))
    (hpQ : n ≠ 0 → 8 * qn m ≠ 0 → Apart p n Q (8 * qn m)) {X : BitVec 64 → Prop}
    (hf : SameOutside d.dmem d'.dmem X) (hX : ∀ a, X a → InRange (B0 m) 752 a ∨ InRange p n a) :
    MK D m G Q bs d' := by
  obtain ⟨b0m, b0n, b0g⟩ := reg0 h
  have hreg : ∀ a, X a → ¬InRange base size a := fun a ha hr => by
    rcases hX a ha with h0 | h0
    · obtain ⟨j, hj, rfl⟩ := lbOff h0
      exact not_inRange_of_apart b0g b0n base_nw (by omega) hr
    · have hn : n ≠ 0 := by intro h0'; unfold InRange at h0; omega
      obtain ⟨-, -, -, pnw, pg, -⟩ := pO.2 hn
      obtain ⟨j, hj, rfl⟩ := lbOff h0
      exact not_inRange_of_apart pg pnw base_nw hj hr
  have hl : ∀ q, live d'.dmem q = live d.dmem q := live_eq hf fun i hi hx => hreg _ hx (by
    rw [inRange_iff base_nw, toNat_add_ofNat _ _ (by have := base_nw; unfold NoWrap at this; omega)]; omega)
  -- A word of another buffer `(b, nb)` apart from `(p, n)` is kept.
  have keepW : ∀ b nb, (b, nb) ∈ bs → (n ≠ 0 → nb ≠ 0 → Apart p n b nb) → ∀ i, 8 * i + 8 ≤ nb →
      word d'.dmem (b + BitVec.ofNat 64 (8 * i)) = word d.dmem (b + BitVec.ofNat 64 (8 * i)) := by
    intro b nb hb hA i hi
    have bO := hk.own _ hb
    have hnb : nb ≠ 0 := by omega
    obtain ⟨-, -, -, bnw, -, bnone⟩ := bO.2 hnb
    refine hf.word fun j hj hx => ?_
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
    rcases hX _ hx with h0 | h0
    · have := mapAt (b0m.mono (by decide)) h0
      rw [bnone _ (by omega)] at this
      exact absurd this (by decide)
    · have hn : n ≠ 0 := by intro h0'; unfold InRange at h0; omega
      obtain ⟨-, -, -, pnw, -, -⟩ := pO.2 hn
      exact not_inRange_of_apart (hA hn hnb).symm bnw pnw (by omega) h0
  refine ⟨cf, fun b hb => (hk.own b hb).keep (fun _ => hl _) hkd, hk.dj, fun i hi => ?_, fun j hj => ?_,
    ⟨(hk.kp.fr.trans hf).mono fun a ha => ha.elim id fun hx => ?_, fun q hq => (hl q).trans (hk.kp.lv q hq)⟩⟩
  · rw [keepW G _ hG (fun h1 h2 => hpG h1 h2) i (by omega)]
    exact hk.gV i hi
  · rw [keepW Q _ hQ (fun h1 h2 => hpQ h1 h2) j (by omega)]
    exact hk.qZ j hj
  · rcases hX a hx with h0 | h0
    · exact .inl (b0W h h0)
    · exact .inr (.inr (pO.none h0))

omit [AllocModel] in
/-- **The frame's words through a walk** whose region 0 is the stack at `B0 m`, its writes there missing them, its
writes elsewhere within their regions. -/
theorem cfW2 {m d : MachineData} {R : List (BitVec 64 × Nat)} {ret : BitVec 64} {S : SState}
    {st : MachineState} {ws : List (Nat × BitVec 64)} (hcf : CallFrame m (F m) ws d)
    (hm : Match (Env.ofMachine d R (fun _ => 0) ret) S st.data) (hwf : (Env.ofMachine d R (fun _ => 0) ret).WF)
    {lim : List (Nat × Nat × Nat)} (hw : writesWithin S lim = true) (hr : R[0]? = some (B0 m, 760))
    (hav : wordsAvoid (sh ws) 0 760 lim = true)
    (hsz : ∀ q ∈ lim, q.1 ≠ 0 → ∀ b sz', R[q.1]? = some (b, sz') → q.2.2 ≤ sz') :
    CallFrame m (F m) ws st.data := by
  have c := CallFrame.walk (B := B0 m) (ws := sh ws) ⟨wa_sh.mp hcf.words, hcf.df, hcf.kept⟩ hm hwf hw (r := 0)
    (sz := 760) hr hav fun q hq hne b sz' hb => by
      have h1 := hwf.disjoint q.1 0 b (B0 m) sz' 760 hne hb hr
      have h2 := hsz q hq hne b sz' hb
      unfold Apart
      omega
  exact ⟨wa_sh.mpr c.words, c.df, c.kept⟩

omit [AllocModel] [XHostV] in
/-- The windows' entries other than `c` through a write of entry `c`. -/
theorem winsW_keep {d d' : DataMem} {Wp : BitVec 64} {f : Nat → BitVec 64 × BitVec 64} {n N c : Nat}
    (hw : WinsW d Wp f n) {X : BitVec 64 → Prop} (hf : SameOutside d d' X)
    (hX : ∀ a, X a → InRange Wp (16 * N) a → InRange (Wp + BitVec.ofNat 64 (16 * c)) 16 a)
    (hnw : NoWrap Wp (16 * N)) (hn : n ≤ N) (hc : c < N) :
    ∀ c' < n, c' ≠ c → word d' (Wp + BitVec.ofNat 64 (16 * c')) = (f c').1 ∧
      word d' (Wp + BitVec.ofNat 64 (16 * c' + 8)) = (f c').2 := by
  intro c' hc' hne
  unfold NoWrap at hnw
  have ap : ∀ o, o < 16 → ¬X (Wp + BitVec.ofNat 64 (16 * c' + o)) := by
    intro o ho hx'
    have hin : InRange Wp (16 * N) (Wp + BitVec.ofNat 64 (16 * c' + o)) := by
      rw [inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)]
      omega
    have hx := hX _ hx' hin
    rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega),
      toNat_add_ofNat _ _ (by omega)] at hx
    omega
  refine ⟨?_, ?_⟩
  · rw [hf.word fun j hj => by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact ap _ (by omega)]
    exact (hw c' hc').1
  · rw [hf.word fun j hj => by rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc]; exact ap _ (by omega)]
    exact (hw c' hc').2

omit [XHostV] in
/-- An empty buffer. -/
theorem own0 {m : MachineData} {d : DataMem} : Own m d 8#64 0 := ⟨fun _ => rfl, fun h0 => absurd rfl h0⟩

end

end

end X86.Pilot.LayoutBuild
