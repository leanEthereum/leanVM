module

public import X86.Auto.RulesCallW
public import X86.Auto.ViewFn
public import X86.Auto.CalleesV

/-!
# Frame pieces: effects and kept facts

`FrP b L`: the bytes of frame pieces `L` (`(offset, length)` from the frame's base `b`), the one form a leaf's or a
callee's frame effect takes. `FrLocal b K P`: `P` reads only the pieces `K`, so it is kept by a leaf missing them
(`FrLocal.leaf`, `avoid` decided) and by an effect inside pieces apart from them (`FrLocal.eff`, `frApart` decided).
`At2H.footFr`: `callStackW`'s footprint obligation from a callee's effect as frame pieces (`footOk` decided).
-/

namespace X86.Auto.V

open X86.Sym X86.Cfg

@[expose] public section

/-- The bytes of frame pieces `L`, `(offset, length)` from `b`. -/
def FrP (b : BitVec 64) (L : List (Nat × Nat)) (a : BitVec 64) : Prop :=
  ∃ p ∈ L, InRange (b + BitVec.ofNat 64 p.1) p.2 a

/-- `P` reads only the frame pieces `K`. -/
def FrLocal (b : BitVec 64) (K : List (Nat × Nat)) (P : DataMem → Prop) : Prop :=
  ∀ d d' : DataMem, (∀ a, FrP b K a → d'.get? a = d.get? a) → P d → P d'

/-- Nonempty pieces `K` and `W` inside `n` bytes, each of `K` apart from each of `W`. -/
def frApart (n : Nat) (K W : List (Nat × Nat)) : Bool :=
  K.all fun p => decide (p.1 + p.2 ≤ n) && decide (0 < p.2) && W.all fun q => decide (q.1 + q.2 ≤ n) &&
    decide (0 < q.2) && (decide (q.1 + q.2 ≤ p.1) || decide (p.1 + p.2 ≤ q.1))

theorem frP_iff {b a : BitVec 64} {n o l : Nat} (hnw : NoWrap b n) (h : o + l ≤ n) (hl : 0 < l) :
    InRange (b + BitVec.ofNat 64 o) l a ↔ b.toNat + o ≤ a.toNat ∧ a.toNat < b.toNat + o + l := by
  unfold NoWrap at hnw
  rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)]

/-- **An effect inside pieces `W` apart from `K`** keeps what reads `K`. -/
theorem FrLocal.eff {b : BitVec 64} {n : Nat} {K W : List (Nat × Nat)} {P : DataMem → Prop} (hP : FrLocal b K P)
    (hnw : NoWrap b n) (hd : frApart n K W = true) {d d' : DataMem} (hF : SameOutside d d' (FrP b W)) (h : P d) :
    P d' := by
  refine hP d d' (fun a ⟨p, hp, ha⟩ => hF a fun ⟨q, hq, ha'⟩ => ?_) h
  have hp' := List.all_eq_true.mp hd p hp
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hp'
  obtain ⟨⟨hpn, hp0⟩, hW⟩ := hp'
  have hq' := hW q hq
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hq'
  rw [frP_iff hnw hpn hp0] at ha
  rw [frP_iff hnw hq'.1.1 hq'.1.2] at ha'
  omega

/-- Two facts reading pieces `K` and `K'`. -/
theorem FrLocal.and {b : BitVec 64} {K K' : List (Nat × Nat)} {P Q : DataMem → Prop} (hP : FrLocal b K P)
    (hQ : FrLocal b K' Q) : FrLocal b (K ++ K') fun d => P d ∧ Q d := fun d d' h ⟨hp, hq⟩ =>
  ⟨hP d d' (fun a ⟨p, hp, ha⟩ => h a ⟨p, List.mem_append_left _ hp, ha⟩) hp,
    hQ d d' (fun a ⟨p, hp, ha⟩ => h a ⟨p, List.mem_append_right _ hp, ha⟩) hq⟩

section
variable [XHostV] {k : Nat} {m0 : MachineData} {fsz : Nat} {O : List (BitVec 64 × Nat)} {A : Cut2H}
  {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState} {S : SState}

/-- The frame with the return slot does not wrap. -/
theorem At2H.nwFr (hA : At2H k m0 fsz O A P g st) (hr : A.rs[0]? = some (17, fsz + 8)) :
    NoWrap (fb m0 fsz) (fsz + 8) := by
  have h := hA.wf.noWrap 0 (g 17) (fsz + 8) (by show (A.regions g)[0]? = _; rw [Cut.regions_get, hr]; rfl)
  rwa [At2H.frameBase hA] at h

/-- **A leaf missing the pieces `K`** (`avoid`, decided) keeps what reads them. -/
theorem FrLocal.leaf (hA : At2H k m0 fsz O A P g st) (hm : Match (A.envAt k g st.data) S st'.data)
    (hr : A.rs[0]? = some (17, fsz + 8)) {K : List (Nat × Nat)} {Q : DataMem → Prop} (hQ : FrLocal (fb m0 fsz) K Q)
    (hav : K.all (fun p => decide (p.1 + p.2 ≤ fsz + 8) && avoid A.toCut 0 p.1 (p.1 + p.2) (limOf S)) = true)
    (h : Q st.data.dmem) : Q st'.data.dmem := by
  refine hQ _ _ (fun a ⟨p, hp, ha⟩ => ?_) h
  have hp' := List.all_eq_true.mp hav p hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hp'
  have hk := At2H.leafKeep hA hm hr hp'.1 hp'.2 a
  rw [At2H.frameBase hA, Nat.add_sub_cancel_left] at hk
  exact hk ha

/-- A callee's frame effect is inside its window or the call's ranges `W` of the frame (`L` the pieces, RSP at frame
offset `o`, the window `K` bytes below it). -/
def footOk (fsz o K : Nat) (W : List (Nat × Nat × Nat)) (L : List (Nat × Nat)) : Bool :=
  L.all fun p => decide (p.1 + p.2 ≤ fsz + 8) && decide (0 < p.2) &&
    ((decide (K ≤ o) && decide (o ≤ fsz + 8) && decide (o - K ≤ p.1) && decide (p.1 + p.2 ≤ o)) ||
      W.any fun w => w.1 == 0 && decide (w.2.1 ≤ p.1) && decide (p.1 + p.2 ≤ w.2.2) && decide (w.2.2 ≤ fsz + 8))

/-- **`callStackW`'s footprint from frame pieces** (`footOk`, decided). -/
theorem At2H.footFr (hA : At2H k m0 fsz O A P g st) (hr : A.rs[0]? = some (17, fsz + 8)) {x : BitVec 64} {o K : Nat}
    {W : List (Nat × Nat × Nat)} {L : List (Nat × Nat)} (hx : x = fb m0 fsz + BitVec.ofNat 64 o)
    (hok : footOk fsz o K W L = true) {d d' : DataMem} (hF : SameOutside d d' (FrP (fb m0 fsz) L)) :
    SameOutside d d' fun a => InRange (x - BitVec.ofNat 64 K) K a ∨ InLim (A.envAt k g st.data) W a := by
  have hnw := At2H.nwFr hA hr
  refine hF.mono fun a ⟨p, hp, ha⟩ => ?_
  have hp' := List.all_eq_true.mp hok p hp
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, beq_iff_eq] at hp'
  obtain ⟨⟨hpn, hp0⟩, hwin | ⟨w, hw, ⟨⟨hw0, hlo⟩, hhi⟩, hws⟩⟩ := hp'
  · left
    obtain ⟨⟨⟨hK, ho⟩, h1⟩, h2⟩ := hwin
    rw [frP_iff hnw hpn hp0] at ha
    rw [hx, sub_off _ hK, frP_iff hnw (by omega) (by omega)]
    omega
  · right
    obtain ⟨w0, lo, hi⟩ := w
    dsimp only at hw0 hlo hhi hws
    subst hw0
    refine At2H.inLim0 hA hr hw hws ?_
    rw [frP_iff hnw hpn hp0] at ha
    rw [In, frP_iff hnw (by omega) (by omega)]
    omega

end

end

end X86.Auto.V
