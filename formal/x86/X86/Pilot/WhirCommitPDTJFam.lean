module

public import X86.Pilot.NC26Fam
public import X86.Pilot.DispatchAlloc
public import X86.Pilot.NC26Kit
public import X86.Pilot.WhirCommitPDTJTw

/-!
# `New_call_26`'s dispatch family at `top_layers`' dispatch

`At m c cn`: the dispatch entry's facts for `NC26Fam.fam`, every run inside the block `c` (`cn` bytes) and every range
`fam` reads apart from it and from the registry. `pre_of`: `NC26.Pre` at a range's entry; `post_of`: `NC26.Post` is the
range's return in the family; `tasks`: `TasksA` from `newCall26`'s contract; `preA`: `dispatch`'s precondition but the
stack's facts; `res`: every run's words on the join.
-/

namespace X86.Pilot.TJF

open X86 X86.Sym X86.AllocModel X86.Pilot.DispatchKit X86.Pilot.DispatchAlloc X86.Pilot.NC26Fam
open X86.End (stackWin)

@[expose] public section

section
variable [AllocModel] [XHostV]

/-- A twiddle row `fam` reads: as `Lay.Row` asks but the stack, apart from the registry and the block `c`. -/
structure RowA (d : DataMem) (sf : BitVec 64) (L : Nat) (c : BitVec 64) (cn : Nat) : Prop where
  st : (TransformCache.startAt d sf L).toNat ≤ (word d (sf + BitVec.ofNat 64 16)).toNat
  ly : L ≤ (word d (sf + BitVec.ofNat 64 16) - TransformCache.startAt d sf L).toNat
  rMap : Mapped d (TransformCache.rowAt d sf L) (8 * L)
  rNw : NoWrap (TransformCache.rowAt d sf L) (8 * L)
  rG : Apart (TransformCache.rowAt d sf L) (8 * L) base size
  rC : Apart (TransformCache.rowAt d sf L) (8 * L) c cn

/-- A range `fam` reads: data memory, not wrapping, apart from the registry and the block `c`. -/
structure RdA (d : DataMem) (a : BitVec 64) (n : Nat) (c : BitVec 64) (cn : Nat) : Prop where
  map : Mapped d a n
  nw : NoWrap a n
  g : Apart a n base size
  c : Apart a n c cn

/-- **The dispatch entry.** -/
structure At (m : MachineData) (c : BitVec 64) (cn : Nat) : Prop where
  env : RdA m.dmem (dataOf m) 48 c cn
  lay : RdA m.dmem (layA m) 8 c cn
  nr : RdA m.dmem (nrA m) 8 c cn
  ln : Apart (layA m) 8 (nrA m) 8
  rs : RdA m.dmem (rsA m) (16 * totA m) c cn
  self : RdA m.dmem (selfA m) 32 c cn
  tb : RdA m.dmem Lay.tbl 16 c cn
  g0 : word m.dmem Lay.tbl = BitVec.ofNat 64 VecLanes.G0
  g1 : word m.dmem (Lay.tbl + BitVec.ofNat 64 8) = BitVec.ofNat 64 VecLanes.G1
  rows : ∀ i < gA m, RowA m.dmem (selfA m) (NC26Fam.layN m + i) c cn
  l1 : 0 < NC26Fam.layN m
  nr0 : 0 < nrN m
  pw : csA m = 2 ^ gA m
  g32 : gA m < 32
  full : csA m * nOf m ≤ totA m
  lenEq : ∀ t < nOf m, ∀ j < csA m, rlA m (csA m * t + j) = rlA m (csA m * t)
  Llt : ∀ t < nOf m, rlA m (csA m * t) < 2 ^ 60
  rl0 : ∀ k < csA m * nOf m, 0 < rlA m k
  rin : ∀ k < csA m * nOf m, c.toNat ≤ (rpA m k).toNat ∧ (rpA m k).toNat + 8 * rlA m k ≤ c.toNat + cn
  cMap : Mapped m.dmem c cn
  cNw : NoWrap c cn
  cG : Apart c cn base size
  disj : ∀ k k', k < csA m * nOf m → k' < csA m * nOf m → k ≠ k' →
    Apart (rpA m k) (8 * rlA m k) (rpA m k') (8 * rlA m k')

end

theorem nin {a c p : BitVec 64} {n cn : Nat} (hap : Apart a n c cn) (ha : NoWrap a n)
    (hp : c.toNat ≤ p.toNat ∧ p.toNat < c.toNat + cn) : ¬InRange a n p := by
  unfold Apart at hap
  unfold NoWrap at ha
  rw [inRange_iff ha]
  omega

theorem ap_sub {a r c : BitVec 64} {n rn cn : Nat} (h : Apart a n c cn)
    (hr : c.toNat ≤ r.toNat ∧ r.toNat + rn ≤ c.toNat + cn) : Apart a n r rn := by
  unfold Apart at *
  omega

theorem in_nat {a p : BitVec 64} {n : Nat} (hn : NoWrap a n) (h : InRange a n p) :
    a.toNat ≤ p.toNat ∧ p.toNat < a.toNat + n := by
  unfold NoWrap at hn
  rwa [inRange_iff hn] at h

section
variable [AllocModel] [XHostV] {m : MachineData} {c : BitVec 64} {cn : Nat}

theorem run_nw (hA : At m c cn) {k : Nat} (hk : k < csA m * nOf m) : NoWrap (rpA m k) (8 * rlA m k) := by
  have := hA.rin k hk
  have := hA.cNw
  unfold NoWrap at *
  omega

theorem run_in (hA : At m c cn) {k : Nat} (hk : k < csA m * nOf m) {p : BitVec 64}
    (h : InRange (rpA m k) (8 * rlA m k) p) : c.toNat ≤ p.toNat ∧ p.toNat < c.toNat + cn := by
  have := in_nat (run_nw hA hk) h
  have := hA.rin k hk
  omega

theorem out_in (hA : At m c cn) {s e : Nat} {p : BitVec 64} (h : fam.out m s e p) :
    c.toNat ≤ p.toNat ∧ p.toNat < c.toNat + cn := by
  obtain ⟨he, k, -, hk, hp⟩ := h
  exact run_in hA (Nat.lt_of_lt_of_le hk (Nat.mul_le_mul_left _ he)) hp

/-- What `fam` reads is apart from a range apart from every range it reads. -/
theorem ro_not (hA : At m c cn) {Z : BitVec 64 → Prop}
    (hZ : ∀ a n, RdA m.dmem a n c cn → ∀ p, InRange a n p → ¬Z p)
    (hR : ∀ i < gA m, ∀ p, InRange (TransformCache.rowAt m.dmem (selfA m) (NC26Fam.layN m + i))
      (8 * (NC26Fam.layN m + i)) p → ¬Z p) {p : BitVec 64} (hp : fam.ro m p) : ¬Z p := by
  rcases hp with h | h | h | h | h | ⟨i, hi, h⟩ | h
  · exact hZ _ _ hA.env p h
  · exact hZ _ _ hA.lay p h
  · exact hZ _ _ hA.nr p h
  · exact hZ _ _ hA.rs p h
  · exact hZ _ _ hA.self p h
  · exact hR i hi p h
  · exact hZ _ _ hA.tb p h

theorem ro_notC (hA : At m c cn) {p : BitVec 64} (hp : c.toNat ≤ p.toNat ∧ p.toNat < c.toNat + cn) :
    ¬fam.ro m p := fun h =>
  ro_not hA (Z := fun q => c.toNat ≤ q.toNat ∧ q.toNat < c.toNat + cn)
    (fun _ _ hr _ hq hz => nin hr.c hr.nw hz hq)
    (fun i hi _ hq hz => nin (hA.rows i hi).rC (hA.rows i hi).rNw hz hq) h hp

theorem ro_notG (hA : At m c cn) {p : BitVec 64} (hp : InRange base size p) : ¬fam.ro m p := fun h => by
  have hb := in_nat base_nw hp
  exact ro_not hA (Z := fun q => base.toNat ≤ q.toNat ∧ q.toNat < base.toNat + size)
    (fun _ _ hr _ hq hz => nin hr.g hr.nw hz hq)
    (fun i hi _ hq hz => nin (hA.rows i hi).rG (hA.rows i hi).rNw hz hq) h hb

/-! ## A range's entry -/

variable {s e : Nat} {m1 : MachineData}

theorem hro (hi : TaskInA fam m s e m1) {p : BitVec 64} (hp : fam.ro m p) : m1.dmem.get? p = m.dmem.get? p :=
  hi.toIn.shared p (.inl hp)

omit [AllocModel] [XHostV] in
theorem w0 {d d' : DataMem} {a : BitVec 64} {n : Nat} (hn : NoWrap a n) (h8 : 8 ≤ n)
    (h : ∀ p, InRange a n p → d'.get? p = d.get? p) : word d' a = word d a := by
  have := word_of_agree (o := 0) hn h8 h
  rwa [BitVec.add_zero] at this

theorem envE (hi : TaskInA fam m s e m1) : NC26.envOf m1 = dataOf m := hi.toIn.data

theorem cw (hA : At m c cn) (hi : TaskInA fam m s e m1) {o : Nat} (ho : o + 8 ≤ 48) :
    word m1.dmem (NC26.ea m1 o) = word m.dmem (ca m o) := by
  show word m1.dmem (NC26.envOf m1 + _) = _
  rw [envE hi]
  exact word_of_agree hA.env.nw ho fun _ hp => hro hi (.inl hp)

theorem selfE (hA : At m c cn) (hi : TaskInA fam m s e m1) : NC26.selfP m1 = selfA m := by
  unfold NC26.selfP selfA
  rw [envE hi]
  exact w0 hA.env.nw (by decide) fun _ hp => hro hi (.inl hp)

theorem layE (hA : At m c cn) (hi : TaskInA fam m s e m1) : NC26.layP m1 = layA m := cw hA hi (by decide)
theorem nrE (hA : At m c cn) (hi : TaskInA fam m s e m1) : NC26.nrP m1 = nrA m := cw hA hi (by decide)
theorem rsE (hA : At m c cn) (hi : TaskInA fam m s e m1) : NC26.rsB m1 = rsA m := cw hA hi (by decide)
theorem csE (hA : At m c cn) (hi : TaskInA fam m s e m1) : NC26.cs m1 = csA m := by
  unfold NC26.cs csA; rw [cw hA hi (by decide)]
theorem totE (hA : At m c cn) (hi : TaskInA fam m s e m1) : NC26.tot m1 = totA m := by
  unfold NC26.tot totA; rw [cw hA hi (by decide)]
theorem layNE (hA : At m c cn) (hi : TaskInA fam m s e m1) : NC26.layN m1 = NC26Fam.layN m := by
  unfold NC26.layN NC26Fam.layN
  rw [layE hA hi, w0 hA.lay.nw (by decide) fun _ hp => hro hi (.inr (.inl hp))]
theorem nrNE (hA : At m c cn) (hi : TaskInA fam m s e m1) : NC26.nr m1 = nrN m := by
  unfold NC26.nr nrN
  rw [nrE hA hi, w0 hA.nr.nw (by decide) fun _ hp => hro hi (.inr (.inr (.inl hp)))]
theorem gE (hA : At m c cn) (hi : TaskInA fam m s e m1) : NC26.g m1 = gA m := by
  unfold NC26.g gA; rw [csE hA hi]

theorem rsW (hA : At m c cn) (hi : TaskInA fam m s e m1) {o : Nat} (ho : o + 8 ≤ 16 * totA m) :
    word m1.dmem (NC26.rsB m1 + BitVec.ofNat 64 o) = word m.dmem (rsA m + BitVec.ofNat 64 o) := by
  rw [rsE hA hi]
  exact word_of_agree hA.rs.nw ho fun _ hp => hro hi (.inr (.inr (.inr (.inl hp))))

theorem rpE (hA : At m c cn) (hi : TaskInA fam m s e m1) {k : Nat} (hk : k < totA m) : NC26.rp m1 k = rpA m k :=
  rsW hA hi (by omega)
theorem rlE (hA : At m c cn) (hi : TaskInA fam m s e m1) {k : Nat} (hk : k < totA m) : NC26.rl m1 k = rlA m k := by
  unfold NC26.rl rlA; rw [rsW hA hi (by omega)]

theorem selfW (hA : At m c cn) (hi : TaskInA fam m s e m1) {o : Nat} (ho : o + 8 ≤ 32) :
    word m1.dmem (selfA m + BitVec.ofNat 64 o) = word m.dmem (selfA m + BitVec.ofNat 64 o) :=
  word_of_agree hA.self.nw ho fun _ hp => hro hi (.inr (.inr (.inr (.inr (.inl hp)))))

theorem startE (hA : At m c cn) (hi : TaskInA fam m s e m1) (L : Nat) :
    TransformCache.startAt m1.dmem (selfA m) L = TransformCache.startAt m.dmem (selfA m) L := by
  unfold TransformCache.startAt; rw [selfW hA hi (by decide)]

theorem rowE (hA : At m c cn) (hi : TaskInA fam m s e m1) (L : Nat) :
    TransformCache.rowAt m1.dmem (selfA m) L = TransformCache.rowAt m.dmem (selfA m) L := by
  unfold TransformCache.rowAt; rw [selfW hA hi (by decide), startE hA hi]

theorem sE (hi : TaskInA fam m s e m1) (hs : s < e) (he : e ≤ nOf m) : NC26.sOf m1 = s := by
  unfold NC26.sOf; rw [hi.toIn.start, BitVec.toNat_ofNat]
  have : nOf m < 2 ^ 64 := BitVec.isLt _
  exact Nat.mod_eq_of_lt (by omega)

theorem eE (hi : TaskInA fam m s e m1) (he : e ≤ nOf m) : NC26.eOf m1 = e := by
  unfold NC26.eOf; rw [hi.toIn.stop, BitVec.toNat_ofNat]
  have : nOf m < 2 ^ 64 := BitVec.isLt _
  exact Nat.mod_eq_of_lt (by omega)

/-- The task's stack apart from what the family reads or writes. -/
theorem kap (hi : TaskInA fam m s e m1) {a : BitVec 64} {n : Nat} (hn : 0 < n)
    (hin : ∀ p, InRange a n p → fam.ro m p ∨ fam.out m s e p) : Apart a n (NC26.K m1) (stack + 280) :=
  (apart_of_notIn (by omega) hn fun p hk ha => hi.toIn.apart p hk (hin p ha)).symm

theorem ap_of (hA : At m c cn) (hi : TaskInA fam m s e m1) (he : e ≤ nOf m) {a : BitVec 64} {n : Nat}
    (hr : RdA m.dmem a n c cn) (hn : 0 < n) (hro' : ∀ p, InRange a n p → fam.ro m p) : NC26.Ap m1 a n := by
  refine ⟨mapped_of_agree hr.map hr.nw fun _ hp => hro hi (hro' _ hp), hr.nw,
    kap hi hn fun _ hp => .inl (hro' _ hp), hr.g, fun k _ hk2 => ?_⟩
  rw [csE hA hi, eE hi he] at hk2
  have hk : k < csA m * nOf m := Nat.lt_of_lt_of_le hk2 (Nat.mul_le_mul_left _ he)
  have ht : k < totA m := Nat.lt_of_lt_of_le hk hA.full
  rw [rpE hA hi ht, rlE hA hi ht]
  exact ap_sub hr.c (hA.rin k hk)

/-- **The task's precondition** at a range's entry. -/
theorem pre_of (hA : At m c cn) (hi : TaskInA fam m s e m1) (hs : s < e) (he : e ≤ nOf m) : NC26.Pre m1 := by
  have hk := hi.toIn.stack
  have knw := stack_nw hk
  obtain ⟨hk1, -, kmap⟩ := hk
  have hcs := csE hA hi
  have hsN := sE hi hs he
  have heN := eE hi he
  have hfull := hA.full
  have hpw := hA.pw
  have hcs0 : 0 < csA m := by rw [hpw]; exact Nat.two_pow_pos _
  have hce : csA m * e ≤ csA m * nOf m := Nat.mul_le_mul_left _ he
  have hcsS : csA m * s < csA m * e := Nat.mul_lt_mul_of_pos_left hs hcs0
  have rng : ∀ k, NC26.cs m1 * NC26.sOf m1 ≤ k → k < NC26.cs m1 * NC26.eOf m1 →
      csA m * s ≤ k ∧ k < csA m * nOf m ∧ k < totA m := fun k h1 h2 => by
    rw [hcs, hsN] at h1; rw [hcs, heN] at h2; omega
  have runOut : ∀ k, csA m * s ≤ k → k < csA m * e → ∀ p, InRange (rpA m k) (8 * rlA m k) p → fam.out m s e p :=
    fun k h1 h2 _ hp => ⟨he, k, h1, h2, hp⟩
  have hl1 := hA.l1
  exact {
    kLo := hk1
    kMap := kmap
    kNw := knw
    kG := hi.regApart
    df := hi.toIn.df
    env := by rw [envE hi]; exact ap_of hA hi he hA.env (by decide) fun _ hp => .inl hp
    lay := by rw [layE hA hi]; exact ap_of hA hi he hA.lay (by decide) fun _ hp => .inr (.inl hp)
    nrA := by rw [nrE hA hi]; exact ap_of hA hi he hA.nr (by decide) fun _ hp => .inr (.inr (.inl hp))
    ln := by rw [layE hA hi, nrE hA hi]; exact hA.ln
    nr0 := by rw [nrNE hA hi]; exact hA.nr0
    pw := by rw [hcs, gE hA hi]; exact hpw
    g32 := by rw [gE hA hi]; exact hA.g32
    full := by rw [hcs, heN, totE hA hi]; omega
    rs := by
      rw [rsE hA hi, totE hA hi]
      exact ap_of hA hi he hA.rs (by omega) fun _ hp => .inr (.inr (.inr (.inl hp)))
    lenEq := fun t h1 h2 j hj => by
      rw [hsN] at h1; rw [heN] at h2; rw [hcs] at hj ⊢
      have hj' : csA m * t + j < totA m := by
        have : csA m * (t + 1) ≤ csA m * nOf m := Nat.mul_le_mul_left _ (by omega)
        rw [Nat.mul_succ] at this; omega
      have ht' : csA m * t < totA m := by omega
      rw [rlE hA hi hj', rlE hA hi ht']
      exact hA.lenEq t (by omega) j hj
    Llt := fun t h1 h2 => by
      rw [hsN] at h1; rw [heN] at h2
      have : csA m * (t + 1) ≤ csA m * nOf m := Nat.mul_le_mul_left _ (by omega)
      rw [Nat.mul_succ] at this
      rw [hcs, rlE hA hi (by omega)]
      exact hA.Llt t (by omega)
    runs := fun k h1 h2 => by
      obtain ⟨r1, r2, r3⟩ := rng k h1 h2
      have h2' : k < csA m * e := by rw [hcs, heN] at h2; exact h2
      have hnw := run_nw hA r2
      have hin := hA.rin k r2
      have hcn := hA.cNw
      unfold NoWrap at hcn
      refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [rpE hA hi r3, rlE hA hi r3]
      · refine mapped_of_agree (fun i hi' => ?_) hnw fun p hp => hi.toIn.shared p (.inr (runOut k r1 h2' _ hp))
        have := hA.cMap ((rpA m k).toNat - c.toNat + i) (by omega)
        rwa [show c + BitVec.ofNat 64 ((rpA m k).toNat - c.toNat + i) = rpA m k + BitVec.ofNat 64 i by
          apply BitVec.eq_of_toNat_eq
          rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]
          omega] at this
      · exact hnw
      · exact kap hi (by have := hA.rl0 k r2; omega) fun _ hp => .inr (runOut k r1 h2' _ hp)
      · exact (ap_sub hA.cG.symm hin).symm
    disj := fun k k' h1 h2 h1' h2' hne => by
      obtain ⟨-, r2, r3⟩ := rng k h1 h2
      obtain ⟨-, r2', r3'⟩ := rng k' h1' h2'
      rw [rpE hA hi r3, rlE hA hi r3, rpE hA hi r3', rlE hA hi r3']
      exact hA.disj k k' r2 r2' hne
    self := by rw [selfE hA hi]; exact ap_of hA hi he hA.self (by decide) fun _ hp => .inr (.inr (.inr (.inr
      (.inl hp))))
    rows := fun i hi' => by
      rw [gE hA hi] at hi'
      have hr := hA.rows i hi'
      have hL : 0 < 8 * (NC26Fam.layN m + i) := by omega
      have roR : ∀ p, InRange (TransformCache.rowAt m.dmem (selfA m) (NC26Fam.layN m + i))
          (8 * (NC26Fam.layN m + i)) p → fam.ro m p := fun _ hp => .inr (.inr (.inr (.inr (.inr (.inl ⟨i, hi', hp⟩)))))
      rw [selfE hA hi, layNE hA hi]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [startE hA hi, selfW hA hi (by decide)]; exact hr.st
      · rw [startE hA hi, selfW hA hi (by decide)]; exact hr.ly
      · rw [rowE hA hi]; exact mapped_of_agree hr.rMap hr.rNw fun _ hp => hro hi (roR _ hp)
      · rw [rowE hA hi]; exact hr.rNw
      · rw [rowE hA hi]; exact kap hi hL fun _ hp => .inl (roR _ hp)
      · rw [rowE hA hi]; exact hr.rG
    rowsR := fun i hi' k h1 h2 => by
      rw [gE hA hi] at hi'
      obtain ⟨-, r2, r3⟩ := rng k h1 h2
      rw [selfE hA hi, layNE hA hi, rowE hA hi, rpE hA hi r3, rlE hA hi r3]
      exact ap_sub (hA.rows i hi').rC (hA.rin k r2)
    tb := ap_of hA hi he hA.tb (by decide) fun _ hp => .inr (.inr (.inr (.inr (.inr (.inr hp)))))
    g0 := by rw [w0 hA.tb.nw (by decide) fun _ hp => hro hi (.inr (.inr (.inr (.inr (.inr (.inr hp))))))]; exact hA.g0
    g1 := by
      rw [word_of_agree (o := 8) hA.tb.nw (by decide) fun _ hp => hro hi (.inr (.inr (.inr (.inr (.inr (.inr
        hp))))))]
      exact hA.g1 }

end

end

end X86.Pilot.TJF
