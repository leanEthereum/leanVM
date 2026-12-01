module

public import X86.Pilot.NC27Fam
public import X86.Pilot.WhirCommitPDTJFam

/-!
# `New_call_27`'s dispatch family at `transform`'s dispatch

`At R m c1 n1 c2 n2`: the dispatch entry's facts for `NC27Fam.fam R`, every block inside `c1` (`n1` bytes, the
codeword's), every `out` inside `c2` (`n2` bytes, the leaves'), and every range `fam` reads apart from both and from the
registry. `pre_of`: `NC27.Pre R` at a range's entry.
-/

namespace X86.Pilot.TXF

open X86 X86.Sym X86.AllocModel X86.Pilot.DispatchKit X86.Pilot.DispatchAlloc X86.Pilot.NC27Fam
open X86.Pilot.HashManyCall (Tabs TabsAp)
open X86.Pilot.TJF (nin ap_sub in_nat w0)

@[expose] public section

section
variable [AllocModel] [XHostV]

/-- A range `fam` reads: data memory, not wrapping, apart from the registry and both output blocks. -/
structure RdB (d : DataMem) (a : BitVec 64) (n : Nat) (c1 : BitVec 64) (n1 : Nat) (c2 : BitVec 64) (n2 : Nat) :
    Prop where
  map : Mapped d a n
  nw : NoWrap a n
  g : Apart a n base size
  c1 : Apart a n c1 n1
  c2 : Apart a n c2 n2

/-- **The dispatch entry.** -/
structure At (R : Nat) (m : MachineData) (c1 : BitVec 64) (n1 : Nat) (c2 : BitVec 64) (n2 : Nat) : Prop where
  env : RdB m.dmem (dataOf m) 64 c1 n1 c2 n2
  nn : RdB m.dmem (nnA m) 8 c1 n1 c2 n2
  sp : RdB m.dmem (spA m) 8 c1 n1 c2 n2
  bn : Apart (bkA m) (32 * totA m) (nnA m) 8
  bs : Apart (bkA m) (32 * totA m) (spA m) 8
  ns : Apart (nnA m) 8 (spA m) 8
  bk : RdB m.dmem (bkA m) (32 * totA m) c1 n1 c2 n2
  self : RdB m.dmem (selfA m) 32 c1 n1 c2 n2
  sp1 : 0 < splN m
  rows : ∀ j < R, RdB m.dmem (TransformCache.rowAt m.dmem (selfA m) (splN m + j)) (8 * (splN m + j)) c1 n1 c2 n2
  rowSt : ∀ j < R, (TransformCache.startAt m.dmem (selfA m) (splN m + j)).toNat ≤
    (word m.dmem (selfA m + BitVec.ofNat 64 16)).toNat
  rowLy : ∀ j < R, splN m + j ≤
    (word m.dmem (selfA m + BitVec.ofNat 64 16) - TransformCache.startAt m.dmem (selfA m) (splN m + j)).toNat
  tb : RdB m.dmem TransformCache.tbl 16 c1 n1 c2 n2
  g0 : word m.dmem TransformCache.tbl = BitVec.ofNat 64 VecLanes.G0
  g1 : word m.dmem (TransformCache.tbl + BitVec.ofNat 64 8) = BitVec.ofNat 64 VecLanes.G1
  clo : RdB m.dmem (cloA m) 8 c1 n1 c2 n2
  vt : RdB m.dmem (vtA m) 48 c1 n1 c2 n2
  vcl : word m.dmem (vtA m + 40#64) = (Labels.label TfB.clL).toBitVec
  hs : RdB m.dmem (hsA m) 216 c1 n1 c2 n2
  rb : LeafHash.rbOf m.dmem (hsA m) = 8 * nnN m
  rbI : LeafHash.rbOf m.dmem (hsA m) ≤ LeafHash.imOf m.dmem (hsA m)
  l63 : LeafHash.imOf m.dmem (hsA m) * 2 ^ R < 2 ^ 63
  tabs : Tabs m.dmem
  tG : TabsAp base size
  t1 : TabsAp c1 n1
  t2 : TabsAp c2 n2
  top : ∀ d p n, live d p = some n → p.toNat + n < 2 ^ 64
  cs1 : csA m = 1
  full : nOf m ≤ totA m
  nn1 : 1 ≤ nnN m
  lenLt : bNA m R < 2 ^ 60
  o63 : NC27.oN R < 2 ^ 63
  bl : ∀ t < nOf m, (word m.dmem (bkA m + BitVec.ofNat 64 (32 * (csA m * t) + 8))).toNat = bNA m R
  ol : ∀ t < nOf m, (word m.dmem (bkA m + BitVec.ofNat 64 (32 * (csA m * t) + 24))).toNat = 2 ^ R
  bin : ∀ t < nOf m, c1.toNat ≤ (bTA m t).toNat ∧ (bTA m t).toNat + 8 * bNA m R ≤ c1.toNat + n1
  oin : ∀ t < nOf m, c2.toNat ≤ (oTA m t).toNat ∧ (oTA m t).toNat + NC27.oN R ≤ c2.toNat + n2
  bb : ∀ t t', t < nOf m → t' < nOf m → t ≠ t' → Apart (bTA m t) (8 * bNA m R) (bTA m t') (8 * bNA m R)
  oo : ∀ t t', t < nOf m → t' < nOf m → t ≠ t' → Apart (oTA m t) (NC27.oN R) (oTA m t') (NC27.oN R)
  c1M : Mapped m.dmem c1 n1
  c1N : NoWrap c1 n1
  c1G : Apart c1 n1 base size
  c2M : Mapped m.dmem c2 n2
  c2N : NoWrap c2 n2
  c2G : Apart c2 n2 base size
  c12 : Apart c1 n1 c2 n2

end

theorem sub_nw {a c : BitVec 64} {n cn : Nat} (hc : NoWrap c cn) (h : c.toNat ≤ a.toNat ∧ a.toNat + n ≤ c.toNat + cn) :
    NoWrap a n := by
  unfold NoWrap at *; omega

theorem sub_map {d : DataMem} {a c : BitVec 64} {n cn : Nat} (hm : Mapped d c cn) (hc : NoWrap c cn)
    (h : c.toNat ≤ a.toNat ∧ a.toNat + n ≤ c.toNat + cn) : Mapped d a n := fun i hi => by
  unfold NoWrap at hc
  have := hm (a.toNat - c.toNat + i) (by omega)
  rwa [show c + BitVec.ofNat 64 (a.toNat - c.toNat + i) = a + BitVec.ofNat 64 i by
    apply BitVec.eq_of_toNat_eq
    rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]
    omega] at this

theorem nIn {a b q : BitVec 64} {n k : Nat} (h : Apart a n b k) (ha : NoWrap a n) (hb : NoWrap b k)
    (hq : InRange a n q) : ¬InRange b k q := by
  rw [inRange_iff ha] at hq; rw [inRange_iff hb]; unfold Apart at h; unfold NoWrap at ha hb; omega

section
variable [AllocModel] [XHostV] {R : Nat} {m : MachineData} {c1 c2 : BitVec 64} {n1 n2 : Nat}

omit [AllocModel] in
theorem tabs_sub {c a : BitVec 64} {n cn : Nat} (h : TabsAp c cn)
    (hs : c.toNat ≤ a.toNat ∧ a.toNat + n ≤ c.toNat + cn) : TabsAp a n :=
  ⟨ap_sub h.rc hs, ap_sub h.m0 hs, ap_sub h.m1 hs, ap_sub h.e hs⟩


theorem blk_in (hA : At R m c1 n1 c2 n2) {s e : Nat} {p : BitVec 64} (h : (fam R).out m s e p) :
    (c1.toNat ≤ p.toNat ∧ p.toNat < c1.toNat + n1) ∨ (c2.toNat ≤ p.toNat ∧ p.toNat < c2.toNat + n2) := by
  obtain ⟨he, t, -, ht, hp | hp⟩ := h
  · have hb := hA.bin t (by omega)
    have := in_nat (sub_nw hA.c1N hb) hp
    exact .inl (by omega)
  · have hb := hA.oin t (by omega)
    have := in_nat (sub_nw hA.c2N hb) hp
    exact .inr (by omega)

/-- What `fam` reads is apart from a range apart from every range it reads. -/
theorem ro_not (hA : At R m c1 n1 c2 n2) {Z : BitVec 64 → Prop}
    (hZ : ∀ a n, RdB m.dmem a n c1 n1 c2 n2 → ∀ p, InRange a n p → ¬Z p)
    (hT : ∀ p, TabR p → ¬Z p) {p : BitVec 64} (hp : (fam R).ro m p) : ¬Z p := by
  rcases hp with h | h | h | h | h | ⟨j, hj, h⟩ | h | h | h | h | h
  · exact hZ _ _ hA.env p h
  · exact hZ _ _ hA.nn p h
  · exact hZ _ _ hA.sp p h
  · exact hZ _ _ hA.bk p h
  · exact hZ _ _ hA.self p h
  · exact hZ _ _ (hA.rows j hj) p h
  · exact hZ _ _ hA.tb p h
  · exact hZ _ _ hA.clo p h
  · exact hZ _ _ hA.vt p h
  · exact hZ _ _ hA.hs p h
  · exact hT p h

omit [AllocModel] in
theorem tab_not {a : BitVec 64} {n : Nat} (ht : Tabs m.dmem) (h : TabsAp a n) (hn : NoWrap a n) {p : BitVec 64}
    (hp : TabR p) : ¬InRange a n p := by
  rcases hp with hp | hp | hp | hp
  · exact fun hq => nIn h.rc ht.rcNw hn hp hq
  · exact fun hq => nIn h.m0 ht.m0Nw hn hp hq
  · exact fun hq => nIn h.m1 ht.m1Nw hn hp hq
  · exact fun hq => nIn h.e ht.eNw hn hp hq

theorem ro_notO (hA : At R m c1 n1 c2 n2) {s e : Nat} {p : BitVec 64} (ho : (fam R).out m s e p) :
    ¬(fam R).ro m p := fun h => by
  rcases blk_in hA ho with hp | hp
  · exact ro_not hA (Z := fun q => c1.toNat ≤ q.toNat ∧ q.toNat < c1.toNat + n1)
      (fun _ _ hr _ hq hz => nin hr.c1 hr.nw hz hq)
      (fun q hq hz => tab_not hA.tabs hA.t1 hA.c1N hq (by rw [inRange_iff hA.c1N]; exact hz)) h hp
  · exact ro_not hA (Z := fun q => c2.toNat ≤ q.toNat ∧ q.toNat < c2.toNat + n2)
      (fun _ _ hr _ hq hz => nin hr.c2 hr.nw hz hq)
      (fun q hq hz => tab_not hA.tabs hA.t2 hA.c2N hq (by rw [inRange_iff hA.c2N]; exact hz)) h hp

theorem ro_notG (hA : At R m c1 n1 c2 n2) {p : BitVec 64} (hp : InRange base size p) : ¬(fam R).ro m p := fun h => by
  have hb := in_nat base_nw hp
  exact ro_not hA (Z := fun q => base.toNat ≤ q.toNat ∧ q.toNat < base.toNat + size)
    (fun _ _ hr _ hq hz => nin hr.g hr.nw hz hq)
    (fun q hq hz => tab_not hA.tabs hA.tG base_nw hq (by rw [inRange_iff base_nw]; exact hz)) h hb

/-! ## A range's entry -/

variable {s e : Nat} {m1 : MachineData}

theorem hro (hi : TaskInA (fam R) m s e m1) {p : BitVec 64} (hp : (fam R).ro m p) :
    m1.dmem.get? p = m.dmem.get? p :=
  hi.toIn.shared p (.inl hp)

theorem envE (hi : TaskInA (fam R) m s e m1) : NC27.envOf m1 = dataOf m := hi.toIn.data

theorem cw (hA : At R m c1 n1 c2 n2) (hi : TaskInA (fam R) m s e m1) {o : Nat} (ho : o + 8 ≤ 64) :
    word m1.dmem (NC27.ea m1 o) = word m.dmem (ca m o) := by
  show word m1.dmem (NC27.envOf m1 + _) = _
  rw [envE hi]
  exact word_of_agree hA.env.nw ho fun _ hp => hro hi (.inl hp)

theorem selfE (hA : At R m c1 n1 c2 n2) (hi : TaskInA (fam R) m s e m1) : NC27.selfP m1 = selfA m := by
  unfold NC27.selfP selfA
  rw [envE hi]
  exact w0 hA.env.nw (by decide) fun _ hp => hro hi (.inl hp)

theorem nnE (hA : At R m c1 n1 c2 n2) (hi : TaskInA (fam R) m s e m1) : NC27.nnP m1 = nnA m := cw hA hi (by decide)
theorem spE (hA : At R m c1 n1 c2 n2) (hi : TaskInA (fam R) m s e m1) : NC27.spP m1 = spA m := cw hA hi (by decide)
theorem cloE (hA : At R m c1 n1 c2 n2) (hi : TaskInA (fam R) m s e m1) : NC27.cloP m1 = cloA m :=
  cw hA hi (by decide)
theorem vtE (hA : At R m c1 n1 c2 n2) (hi : TaskInA (fam R) m s e m1) : NC27.vtP m1 = vtA m := cw hA hi (by decide)
theorem bkE (hA : At R m c1 n1 c2 n2) (hi : TaskInA (fam R) m s e m1) : NC27.bkB m1 = bkA m := cw hA hi (by decide)
theorem csE (hA : At R m c1 n1 c2 n2) (hi : TaskInA (fam R) m s e m1) : NC27.cs m1 = csA m := by
  unfold NC27.cs csA; rw [cw hA hi (by decide)]
theorem totE (hA : At R m c1 n1 c2 n2) (hi : TaskInA (fam R) m s e m1) : NC27.tot m1 = totA m := by
  unfold NC27.tot totA; rw [cw hA hi (by decide)]
theorem nnNE (hA : At R m c1 n1 c2 n2) (hi : TaskInA (fam R) m s e m1) : NC27.nn m1 = nnN m := by
  unfold NC27.nn nnN
  rw [nnE hA hi, w0 hA.nn.nw (by decide) fun _ hp => hro hi (.inr (.inl hp))]
theorem splE (hA : At R m c1 n1 c2 n2) (hi : TaskInA (fam R) m s e m1) : NC27.spl m1 = splN m := by
  unfold NC27.spl splN
  rw [spE hA hi, w0 hA.sp.nw (by decide) fun _ hp => hro hi (.inr (.inr (.inl hp)))]
theorem hsE (hA : At R m c1 n1 c2 n2) (hi : TaskInA (fam R) m s e m1) : NC27.hsP m1 = hsA m := by
  unfold NC27.hsP hsA
  rw [cloE hA hi, w0 hA.clo.nw (by decide) fun _ hp => hro hi (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl
    hp))))))))]

theorem bkW (hA : At R m c1 n1 c2 n2) (hi : TaskInA (fam R) m s e m1) {o : Nat} (ho : o + 8 ≤ 32 * totA m) :
    word m1.dmem (NC27.bkB m1 + BitVec.ofNat 64 o) = word m.dmem (bkA m + BitVec.ofNat 64 o) := by
  rw [bkE hA hi]
  exact word_of_agree hA.bk.nw ho fun _ hp => hro hi (.inr (.inr (.inr (.inl hp))))

theorem ekE (hA : At R m c1 n1 c2 n2) (hi : TaskInA (fam R) m s e m1) {t o : Nat} (ht : t < nOf m) (ho : o + 8 ≤ 32) :
    word m1.dmem (NC27.ek m1 (NC27.cs m1 * t) o) = word m.dmem (bkA m + BitVec.ofNat 64 (32 * (csA m * t) + o)) := by
  unfold NC27.ek
  rw [csE hA hi]
  exact bkW hA hi (by rw [hA.cs1] at *; have := hA.full; omega)

theorem bTE (hA : At R m c1 n1 c2 n2) (hi : TaskInA (fam R) m s e m1) {t : Nat} (ht : t < nOf m) :
    NC27.bT m1 t = bTA m t := by
  unfold NC27.bT bTA
  rw [ekE hA hi ht (by decide), Nat.add_zero]

theorem oTE (hA : At R m c1 n1 c2 n2) (hi : TaskInA (fam R) m s e m1) {t : Nat} (ht : t < nOf m) :
    NC27.oT m1 t = oTA m t := by
  unfold NC27.oT oTA
  rw [ekE hA hi ht (by decide)]

theorem bNE (hA : At R m c1 n1 c2 n2) (hi : TaskInA (fam R) m s e m1) : NC27.bN m1 R = bNA m R := by
  unfold NC27.bN bNA; rw [nnNE hA hi]

theorem selfW (hA : At R m c1 n1 c2 n2) (hi : TaskInA (fam R) m s e m1) {o : Nat} (ho : o + 8 ≤ 32) :
    word m1.dmem (selfA m + BitVec.ofNat 64 o) = word m.dmem (selfA m + BitVec.ofNat 64 o) :=
  word_of_agree hA.self.nw ho fun _ hp => hro hi (.inr (.inr (.inr (.inr (.inl hp)))))

theorem startE (hA : At R m c1 n1 c2 n2) (hi : TaskInA (fam R) m s e m1) (L : Nat) :
    TransformCache.startAt m1.dmem (selfA m) L = TransformCache.startAt m.dmem (selfA m) L := by
  unfold TransformCache.startAt; rw [selfW hA hi (by decide)]

theorem rowE (hA : At R m c1 n1 c2 n2) (hi : TaskInA (fam R) m s e m1) (L : Nat) :
    TransformCache.rowAt m1.dmem (selfA m) L = TransformCache.rowAt m.dmem (selfA m) L := by
  unfold TransformCache.rowAt; rw [selfW hA hi (by decide), startE hA hi]

theorem hsW (hA : At R m c1 n1 c2 n2) (hi : TaskInA (fam R) m s e m1) {o : Nat} (ho : o + 8 ≤ 216) :
    word m1.dmem (hsA m + BitVec.ofNat 64 o) = word m.dmem (hsA m + BitVec.ofNat 64 o) :=
  word_of_agree hA.hs.nw ho fun _ hp => hro hi (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl
    hp))))))))))

theorem sE (hi : TaskInA (fam R) m s e m1) (hs : s < e) (he : e ≤ nOf m) : NC27.sOf m1 = s := by
  unfold NC27.sOf; rw [hi.toIn.start, BitVec.toNat_ofNat]
  have : nOf m < 2 ^ 64 := BitVec.isLt _
  exact Nat.mod_eq_of_lt (by omega)

theorem eE (hi : TaskInA (fam R) m s e m1) (he : e ≤ nOf m) : NC27.eOf m1 = e := by
  unfold NC27.eOf; rw [hi.toIn.stop, BitVec.toNat_ofNat]
  have : nOf m < 2 ^ 64 := BitVec.isLt _
  exact Nat.mod_eq_of_lt (by omega)

/-- The task's stack apart from what the family reads or writes. -/
theorem kap (hi : TaskInA (fam R) m s e m1) {a : BitVec 64} {n : Nat} (hn : 0 < n)
    (hin : ∀ p, InRange a n p → (fam R).ro m p ∨ (fam R).out m s e p) : Apart a n (NC27.K R m1) (NC27.wsz R + 136) :=
  (apart_of_notIn (by omega) hn fun p hk ha => hi.toIn.apart p hk (hin p ha)).symm

end

end

end X86.Pilot.TXF
