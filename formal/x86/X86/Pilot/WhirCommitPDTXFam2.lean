module

public import X86.Pilot.WhirCommitPDTXFam
public import X86.Pilot.TfBKit

/-!
# `New_call_27`'s dispatch family: the task's contract, the join

`pre_of`: `NC27.Pre R` at a range's entry; `post_of`: `NC27.PostK R` is the range's return in `NC27Fam.fam R`;
`tasks`: `TasksA` from `newCall27K`'s contract; `preA`: `dispatch`'s precondition from the stack's facts; `res`: every
task's block and digests on the join.
-/

namespace X86.Pilot.TXF

open X86 X86.Sym X86.AllocModel X86.Pilot.DispatchKit X86.Pilot.DispatchAlloc X86.Pilot.NC27Fam
open X86.Pilot.HashManyCall (Tabs TabsAp)
open X86.Pilot.TJF (nin ap_sub in_nat w0)
open X86.End (stackWin)

@[expose] public section

section
variable [AllocModel] [XHostV] {R : Nat} {m : MachineData} {c1 c2 : BitVec 64} {n1 n2 : Nat} {s e : Nat}
  {m1 m1' : MachineData}

theorem outB (he : e ≤ nOf m) {t : Nat} (h1 : s ≤ t) (h2 : t < e) {p : BitVec 64}
    (hp : InRange (bTA m t) (8 * bNA m R) p) : (fam R).out m s e p := ⟨he, t, h1, h2, .inl hp⟩

theorem outO (he : e ≤ nOf m) {t : Nat} (h1 : s ≤ t) (h2 : t < e) {p : BitVec 64}
    (hp : InRange (oTA m t) (NC27.oN R) p) : (fam R).out m s e p := ⟨he, t, h1, h2, .inr hp⟩

theorem ap_of (hA : At R m c1 n1 c2 n2) (hi : TaskInA (fam R) m s e m1) (he : e ≤ nOf m) {a : BitVec 64} {n : Nat}
    (hr : RdB m.dmem a n c1 n1 c2 n2) (hn : 0 < n) (hro' : ∀ p, InRange a n p → (fam R).ro m p) :
    NC27.Ap R m1 a n := by
  refine ⟨mapped_of_agree hr.map hr.nw fun _ hp => hro hi (hro' _ hp), hr.nw,
    kap hi hn fun _ hp => .inl (hro' _ hp), hr.g, fun t _ ht2 => ?_, fun t _ ht2 => ?_⟩
  · rw [eE hi he] at ht2
    rw [bTE hA hi (by omega), bNE hA hi]
    exact ap_sub hr.c1 (hA.bin t (by omega))
  · rw [eE hi he] at ht2
    rw [oTE hA hi (by omega)]
    exact ap_sub hr.c2 (hA.oin t (by omega))

theorem roTab {p : BitVec 64} (h : TabR p) : (fam R).ro m p :=
  .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr h)))))))))

/-- **The task's precondition** at a range's entry. -/
theorem pre_of (hA : At R m c1 n1 c2 n2) (hi : TaskInA (fam R) m s e m1) (hs : s < e) (he : e ≤ nOf m) :
    NC27.Pre R m1 := by
  have hk := hi.toIn.stack
  have knw := stack_nw hk
  obtain ⟨hk1, -, kmap⟩ := hk
  have hsN := sE hi hs he
  have heN := eE hi he
  have hcs := csE hA hi
  have hbN := bNE hA hi
  have hb0 : 0 < bNA m R := Nat.mul_pos (by have := hA.nn1; omega) (Nat.two_pow_pos R)
  have rng : ∀ t, NC27.sOf m1 ≤ t → t < NC27.eOf m1 → s ≤ t ∧ t < e ∧ t < nOf m := fun t h1 h2 => by
    rw [hsN] at h1; rw [heN] at h2; omega
  have hX : SameOutside m.dmem m1.dmem (fun p => ¬(fam R).ro m p) := fun p hp =>
    hro hi (Classical.not_not.mp hp)
  have tabsM : Tabs m1.dmem := hA.tabs.keep hX (fun i hi' hx => hx (roTab (.inl (inRange_self hA.tabs.rcNw hi'))))
    (fun i hi' hx => hx (roTab (.inr (.inl (inRange_self hA.tabs.m0Nw hi')))))
    (fun i hi' hx => hx (roTab (.inr (.inr (.inl (inRange_self hA.tabs.m1Nw hi'))))))
    (fun i hi' hx => hx (roTab (.inr (.inr (.inr (inRange_self hA.tabs.eNw hi'))))))
  have kT : ∀ {a : BitVec 64} {n : Nat}, NoWrap a n → 0 < n → (∀ p, InRange a n p → TabR p) →
      Apart a n (NC27.K R m1) (NC27.wsz R + 136) := fun _ hn h => kap hi hn fun p hp => .inl (roTab (h p hp))
  have hR8 : ∀ {t : Nat}, s ≤ t → t < e → ∀ p, InRange (bTA m t) (8 * bNA m R) p → (fam R).out m s e p :=
    fun h1 h2 _ hp => outB he h1 h2 hp
  have hRo : ∀ {t : Nat}, s ≤ t → t < e → ∀ p, InRange (oTA m t) (NC27.oN R) p → (fam R).out m s e p :=
    fun h1 h2 _ hp => outO he h1 h2 hp
  exact {
    kLo := hk1
    al := hi.toIn.align
    kMap := kmap
    kNw := knw
    kG := hi.regApart
    df := hi.toIn.df
    top := hA.top
    env := by rw [envE hi]; exact ap_of hA hi he hA.env (by decide) fun _ hp => .inl hp
    nnA := by rw [nnE hA hi]; exact ap_of hA hi he hA.nn (by decide) fun _ hp => .inr (.inl hp)
    spA := by rw [spE hA hi]; exact ap_of hA hi he hA.sp (by decide) fun _ hp => .inr (.inr (.inl hp))
    bn := by rw [bkE hA hi, totE hA hi, nnE hA hi]; exact hA.bn
    bs := by rw [bkE hA hi, totE hA hi, spE hA hi]; exact hA.bs
    ns := by rw [nnE hA hi, spE hA hi]; exact hA.ns
    cs0 := by rw [hcs, hA.cs1]; decide
    full := by rw [hcs, heN, totE hA hi, hA.cs1]; have := hA.full; omega
    bk := by
      rw [bkE hA hi, totE hA hi]
      exact ap_of hA hi he hA.bk (by have := hA.full; omega) fun _ hp => .inr (.inr (.inr (.inl hp)))
    nn1 := by rw [nnNE hA hi]; exact hA.nn1
    lenLt := by rw [hbN]; exact hA.lenLt
    o63 := hA.o63
    bl := fun t h1 h2 => by
      obtain ⟨-, -, ht⟩ := rng t h1 h2
      unfold NC27.blW; rw [ekE hA hi ht (by decide), hbN]; exact hA.bl t ht
    ol := fun t h1 h2 => by
      obtain ⟨-, -, ht⟩ := rng t h1 h2
      unfold NC27.olW; rw [ekE hA hi ht (by decide)]; exact hA.ol t ht
    blk := fun t h1 h2 => by
      obtain ⟨r1, r2, ht⟩ := rng t h1 h2
      rw [bTE hA hi ht, hbN]
      have hin := hA.bin t ht
      exact ⟨mapped_of_agree (sub_map hA.c1M hA.c1N hin) (sub_nw hA.c1N hin) fun p hp =>
          hi.toIn.shared p (.inr (hR8 r1 r2 p hp)), sub_nw hA.c1N hin,
        kap hi (by omega) fun p hp => .inr (hR8 r1 r2 p hp), (ap_sub hA.c1G.symm hin).symm, tabs_sub hA.t1 hin⟩
    out := fun t h1 h2 => by
      obtain ⟨r1, r2, ht⟩ := rng t h1 h2
      rw [oTE hA hi ht]
      have hin := hA.oin t ht
      exact ⟨mapped_of_agree (sub_map hA.c2M hA.c2N hin) (sub_nw hA.c2N hin) fun p hp =>
          hi.toIn.shared p (.inr (hRo r1 r2 p hp)), sub_nw hA.c2N hin,
        kap hi (by unfold NC27.oN; have := Nat.two_pow_pos R; omega) fun p hp => .inr (hRo r1 r2 p hp),
        (ap_sub hA.c2G.symm hin).symm, tabs_sub hA.t2 hin⟩
    bo := fun t t' h1 h2 h1' h2' => by
      obtain ⟨-, -, ht⟩ := rng t h1 h2
      obtain ⟨-, -, ht'⟩ := rng t' h1' h2'
      rw [bTE hA hi ht, hbN, oTE hA hi ht']
      exact ap_sub (ap_sub hA.c12.symm (hA.bin t ht)).symm (hA.oin t' ht')
    bb := fun t t' h1 h2 h1' h2' hne => by
      obtain ⟨-, -, ht⟩ := rng t h1 h2
      obtain ⟨-, -, ht'⟩ := rng t' h1' h2'
      rw [bTE hA hi ht, hbN, bTE hA hi ht']
      exact hA.bb t t' ht ht' hne
    oo := fun t t' h1 h2 h1' h2' hne => by
      obtain ⟨-, -, ht⟩ := rng t h1 h2
      obtain ⟨-, -, ht'⟩ := rng t' h1' h2'
      rw [oTE hA hi ht, oTE hA hi ht']
      exact hA.oo t t' ht ht' hne
    self := by
      rw [selfE hA hi]
      exact ap_of hA hi he hA.self (by decide) fun _ hp => .inr (.inr (.inr (.inr (.inl hp))))
    rows := fun j hj => by
      rw [selfE hA hi, splE hA hi, rowE hA hi]
      exact ap_of hA hi he (hA.rows j hj) (by have := hA.sp1; omega) fun _ hp =>
        .inr (.inr (.inr (.inr (.inr (.inl ⟨j, hj, hp⟩)))))
    rowSt := fun j hj => by
      rw [selfE hA hi, splE hA hi, startE hA hi, selfW hA hi (by decide)]; exact hA.rowSt j hj
    rowLy := fun j hj => by
      rw [selfE hA hi, splE hA hi, startE hA hi, selfW hA hi (by decide)]; exact hA.rowLy j hj
    tb := ap_of hA hi he hA.tb (by decide) fun _ hp => .inr (.inr (.inr (.inr (.inr (.inr (.inl hp))))))
    g0 := by
      rw [w0 hA.tb.nw (by decide) fun _ hp => hro hi (.inr (.inr (.inr (.inr (.inr (.inr (.inl hp)))))))]
      exact hA.g0
    g1 := by
      rw [word_of_agree (o := 8) hA.tb.nw (by decide) fun _ hp => hro hi (.inr (.inr (.inr (.inr (.inr (.inr (.inl
        hp)))))))]
      exact hA.g1
    clo := by
      rw [cloE hA hi]
      exact ap_of hA hi he hA.clo (by decide) fun _ hp => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl hp)))))))
    vt := by
      rw [vtE hA hi]
      exact ap_of hA hi he hA.vt (by decide) fun _ hp => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl
        hp))))))))
    vcl := by
      rw [vtE hA hi]
      show word m1.dmem (vtA m + BitVec.ofNat 64 40) = _
      rw [word_of_agree (o := 40) hA.vt.nw (by decide) fun _ hp => hro hi (.inr (.inr (.inr (.inr (.inr (.inr (.inr
        (.inr (.inl hp)))))))))]
      exact hA.vcl
    hs := by
      rw [hsE hA hi]
      exact ap_of hA hi he hA.hs (by decide) fun _ hp => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl
        hp)))))))))
    rb := by
      unfold LeafHash.rbOf; rw [hsE hA hi, hsW hA hi (by decide), nnNE hA hi]; exact hA.rb
    rbI := by
      unfold LeafHash.rbOf LeafHash.imOf; rw [hsE hA hi, hsW hA hi (by decide), hsW hA hi (by decide)]; exact hA.rbI
    l63 := by
      unfold LeafHash.imOf; rw [hsE hA hi, hsW hA hi (by decide)]; exact hA.l63
    tabs := tabsM
    tK := ⟨kT hA.tabs.rcNw (by decide) fun _ hp => .inl hp, kT hA.tabs.m0Nw (by decide) fun _ hp => .inr (.inl hp),
      kT hA.tabs.m1Nw (by decide) fun _ hp => .inr (.inr (.inl hp)),
      kT hA.tabs.eNw (by decide) fun _ hp => .inr (.inr (.inr hp))⟩
    tG := hA.tG }

end

end

end X86.Pilot.TXF
