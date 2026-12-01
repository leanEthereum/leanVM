module

public import X86.Pilot.DispatchView
public import X86.Pilot.WhirCommitPDMRSpec

/-!
# `MerkleTree::from_leaves`' dispatch family

A level of the tree dispatches `New_call_24` over `0..n` chunks with the closure `[&children, parents, 1024, len]` at
RDX: chunk `i` hashes child pairs `1024 i ..` into parents `1024 i ..`, `n = ceil(len / 1024)`. The family (`fam`):
the task's 3104 bytes of stack, the closure, the children's header, the children, the zero state and `hash_many`'s
tables read, range `s..e`'s parents written; parent `u` Keccak-256 of child pair `u` from the zero state. `At`: the
dispatch entry's facts. `tasks`: `Tasks` from `NC24.R.spec`; `preF`: `dispatch`'s precondition but the stack's facts;
`parents`: every parent on the join.
-/

namespace X86.Pilot.MFam

open X86 X86.Sym X86.Pilot.DispatchKit X86.Pilot.HashManyCall
open X86.End (stackWin)
open X86.Pilot.KeccakF (tbl rcL)
open X86.Pilot.PermuteAvx2 (m0L m1L)
open X86.Pilot.HashMany (endL)
open X86.Pilot.NC24Walks (zL)

@[expose] public section

section
variable [XHostV]

/-- The closure's fields: the children's header, the parents, their length; the children and their length. -/
def hdA (m : MachineData) : BitVec 64 := word m.dmem (dataOf m)
def ppA (m : MachineData) : BitVec 64 := word m.dmem (dataOf m + BitVec.ofNat 64 8)
def plA (m : MachineData) : Nat := (word m.dmem (dataOf m + BitVec.ofNat 64 24)).toNat
def cpA (m : MachineData) : BitVec 64 := word m.dmem (hdA m + BitVec.ofNat 64 8)
def clA (m : MachineData) : Nat := (word m.dmem (hdA m + BitVec.ofNat 64 16)).toNat

/-- `hash_many`'s tables. -/
def TabR (p : BitVec 64) : Prop :=
  InRange (tbl rcL) 192 p ∨ InRange (tbl m0L) 32 p ∨ InRange (tbl m1L) 32 p ∨ InRange (tbl endL) 8 p

/-- Range `s..e`'s parents. -/
def outR (m : MachineData) (s e : Nat) : BitVec 64 → Prop :=
  InRange (ppA m + BitVec.ofNat 64 (32 * (1024 * s))) (32 * (min (1024 * e) (plA m) - 1024 * s))

/-- Parent `u`'s word `j` at the dispatch entry's memory. -/
def parW (m : MachineData) (u j : Nat) : BitVec 64 :=
  (X86.Model.Keccak.lane (HashMany.finalAt m.dmem (tbl zL) (cpA m + BitVec.ofNat 64 (64 * u)) 64) j).toBitVec

/-- **The family.** -/
def fam : Family where
  S := 3104
  ro := fun m p => InRange (dataOf m) 32 p ∨ InRange (hdA m) 24 p ∨ InRange (cpA m) (32 * clA m) p ∨
    InRange (tbl zL) 200 p ∨ TabR p
  out := fun m s e p => e ≤ nOf m ∧ outR m s e p
  post := fun m s e _ m1' => ∀ u, 1024 * s ≤ u → u < min (1024 * e) (plA m) → ∀ j < 4,
    word m1'.dmem (ppA m + BitVec.ofNat 64 (32 * u + 8 * j)) = parW m u j

/-- **The dispatch entry**: the closure, the header, the children, the parents, the zero state and the tables. -/
structure At (m : MachineData) : Prop where
  dMap : Mapped m.dmem (dataOf m) 32
  dNw : NoWrap (dataOf m) 32
  w16 : word m.dmem (dataOf m + BitVec.ofNat 64 16) = BitVec.ofNat 64 1024
  hMap : Mapped m.dmem (hdA m) 24
  hNw : NoWrap (hdA m) 24
  cMap : Mapped m.dmem (cpA m) (32 * clA m)
  cNw : NoWrap (cpA m) (32 * clA m)
  cLt : (cpA m).toNat + 32 * clA m < 2 ^ 64
  pMap : Mapped m.dmem (ppA m) (32 * plA m)
  pNw : NoWrap (ppA m) (32 * plA m)
  pLt : 32 * plA m < 2 ^ 63
  zAt : BytesAt m.dmem (tbl zL) (List.replicate 200 0)
  zNw : NoWrap (tbl zL) 200
  zLo : (tbl zL).toNat < 2 ^ 32
  tabs : Tabs m.dmem
  dp : Apart (dataOf m) 32 (ppA m) (32 * plA m)
  hp : Apart (hdA m) 24 (ppA m) (32 * plA m)
  cp : Apart (cpA m) (32 * clA m) (ppA m) (32 * plA m)
  zp : Apart (tbl zL) 200 (ppA m) (32 * plA m)
  tp : TabsAp (ppA m) (32 * plA m)
  n : nOf m = (plA m + 1023) / 1024
  cl2 : 2 * plA m ≤ clA m

end

section
variable [XHostV] {m m1 : MachineData} {s e : Nat}

/-- A range's parents, as numbers. -/
theorem out_nat (hA : At m) {p : BitVec 64} (h : outR m s e p) :
    (ppA m).toNat + 32 * (1024 * s) ≤ p.toNat ∧ p.toNat < (ppA m).toNat + 32 * min (1024 * e) (plA m) ∧
      1024 * s < min (1024 * e) (plA m) := by
  have hn := hA.pNw
  unfold NoWrap at hn
  unfold outR at h
  rcases Nat.lt_or_ge (1024 * s) (min (1024 * e) (plA m)) with hlt | hle
  · have e1 : (ppA m + BitVec.ofNat 64 (32 * (1024 * s))).toNat = (ppA m).toNat + 32 * (1024 * s) :=
      toNat_add_ofNat _ _ (by omega)
    rw [inRange_iff (by rw [e1]; omega), e1] at h
    omega
  · unfold InRange at h
    rw [show min (1024 * e) (plA m) - 1024 * s = 0 by omega] at h
    omega

theorem out_ro (hA : At m) {p : BitVec 64} (h : outR m s e p) : ¬fam.ro m p := by
  have hn := hA.pNw
  have a1 := hA.dp
  have a2 := hA.hp
  have a3 := hA.cp
  have a4 := hA.zp
  have t1 := hA.tp.rc
  have t2 := hA.tp.m0
  have t3 := hA.tp.m1
  have t4 := hA.tp.e
  have n1 := hA.dNw
  have n2 := hA.hNw
  have n3 := hA.cNw
  have n4 := hA.zNw
  have ht := hA.tabs
  have n5 := ht.rcNw
  have n6 := ht.m0Nw
  have n7 := ht.m1Nw
  have n8 := ht.eNw
  unfold NoWrap at hn n1 n2 n3 n4 n5 n6 n7 n8
  unfold Apart at a1 a2 a3 a4 t1 t2 t3 t4
  have := out_nat hA h
  rintro (h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1)
  · rw [inRange_iff n1] at h1; omega
  · rw [inRange_iff n2] at h1; omega
  · rw [inRange_iff n3] at h1; omega
  · rw [inRange_iff n4] at h1; omega
  · rw [inRange_iff n5] at h1; omega
  · rw [inRange_iff n6] at h1; omega
  · rw [inRange_iff n7] at h1; omega
  · rw [inRange_iff n8] at h1; omega

theorem nb (hA : At m) (he : e ≤ nOf m) : 1024 * e < 2 ^ 64 := by
  have := hA.n
  have := hA.pLt
  omega

/-- The task's view of the closure: memory agreeing on `ro`. -/
theorem roS (hi : TaskIn fam m s e m1) : SameOutside m.dmem m1.dmem (fun p => ¬fam.ro m p) :=
  fun p hp => hi.shared p (.inl (Classical.not_not.mp hp))

theorem envE (hi : TaskIn fam m s e m1) : NC24.envOf m1 = dataOf m := hi.data

theorem hdrE (hA : At m) (hi : TaskIn fam m s e m1) : NC24.hdr m1 = hdA m := by
  unfold NC24.hdr
  rw [envE hi]
  have := word_of_agree (o := 0) hA.dNw (by decide) fun p hp => hi.shared p (.inl (.inl hp))
  rwa [BitVec.add_zero] at this

theorem cw (hA : At m) (hi : TaskIn fam m s e m1) {o : Nat} (ho : o + 8 ≤ 32) :
    word m1.dmem (NC24.envOf m1 + BitVec.ofNat 64 o) = word m.dmem (dataOf m + BitVec.ofNat 64 o) := by
  rw [envE hi]
  exact word_of_agree hA.dNw ho fun p hp => hi.shared p (.inl (.inl hp))

theorem hw (hA : At m) (hi : TaskIn fam m s e m1) {o : Nat} (ho : o + 8 ≤ 24) :
    word m1.dmem (NC24.hdr m1 + BitVec.ofNat 64 o) = word m.dmem (hdA m + BitVec.ofNat 64 o) := by
  rw [hdrE hA hi]
  exact word_of_agree hA.hNw ho fun p hp => hi.shared p (.inl (.inr (.inl hp)))

theorem ppE (hA : At m) (hi : TaskIn fam m s e m1) : NC24.pptr m1 = ppA m := cw hA hi (by decide)
theorem plE (hA : At m) (hi : TaskIn fam m s e m1) : NC24.plen m1 = plA m := by
  unfold NC24.plen; rw [cw hA hi (by decide)]; rfl
theorem wdE (hA : At m) (hi : TaskIn fam m s e m1) : NC24.wd m1 = 1024 := by
  unfold NC24.wd; rw [cw hA hi (by decide), hA.w16]; rfl
theorem cpE (hA : At m) (hi : TaskIn fam m s e m1) : NC24.cptr m1 = cpA m := hw hA hi (by decide)
theorem clE (hA : At m) (hi : TaskIn fam m s e m1) : NC24.clen m1 = clA m := by
  unfold NC24.clen; rw [hw hA hi (by decide)]; rfl
theorem sE (hA : At m) (hi : TaskIn fam m s e m1) (hs : s < e) (he : e ≤ nOf m) : NC24.sOf m1 = s := by
  unfold NC24.sOf; rw [show m1.regs.get64 .rsi = BitVec.ofNat 64 s from hi.start, BitVec.toNat_ofNat]
  have := nb hA he
  show s % 2 ^ 64 = s
  omega
theorem eE (hA : At m) (hi : TaskIn fam m s e m1) (he : e ≤ nOf m) : NC24.eOf m1 = e := by
  unfold NC24.eOf; rw [show m1.regs.get64 .rdx = BitVec.ofNat 64 e from hi.stop, BitVec.toNat_ofNat]
  have := nb hA he
  show e % 2 ^ 64 = e
  omega

/-- The task's stack apart from what the family reads or writes. -/
theorem kap (hi : TaskIn fam m s e m1) {a : BitVec 64} {n : Nat} (hn : 0 < n)
    (hin : ∀ p, InRange a n p → fam.ro m p ∨ fam.out m s e p) : Apart (NC24.K m1) 3112 a n :=
  apart_of_notIn (by decide) hn fun p hk ha => hi.apart p hk (hin p ha)

/-- **The task's precondition** at a range's entry. -/
theorem pre_of (hA : At m) (hi : TaskIn fam m s e m1) (hs : s < e) (he : e ≤ nOf m) : NC24.R.PreR m1 := by
  have hk := hi.stack
  have knw := stack_nw hk
  obtain ⟨hk1, -, kmap⟩ := hk
  have hpp := ppE hA hi
  have hpl := plE hA hi
  have hwd := wdE hA hi
  have hcp := cpE hA hi
  have hcl := clE hA hi
  have hsN := sE hA hi hs he
  have heN := eE hA hi he
  have hhd := hdrE hA hi
  have hn := hA.n
  have hpn := hA.pNw
  unfold NoWrap at hpn
  have hsl : 1024 * s < min (1024 * e) (plA m) := by omega
  have hrP : NC24.R.rP m1 = ppA m + BitVec.ofNat 64 (32 * (1024 * s)) := by
    unfold NC24.R.rP; rw [hpp, hwd, hsN]
  have hoN : NC24.outN m1 (NC24.eOf m1) = 32 * (min (1024 * e) (plA m) - 1024 * s) := by
    unfold NC24.outN; rw [hwd, hpl, hsN, heN]
  have oNw : NoWrap (ppA m + BitVec.ofNat 64 (32 * (1024 * s))) (32 * (min (1024 * e) (plA m) - 1024 * s)) := by
    unfold NoWrap; rw [toNat_add_ofNat _ _ (by omega)]; omega
  have hro := roS hi
  have ztab : ∀ i < 200, ¬¬fam.ro m (tbl zL + BitVec.ofNat 64 i) := fun i hi' hn' =>
    hn' (.inr (.inr (.inr (.inl (inRange_self hA.zNw hi')))))
  have ht := hA.tabs
  exact {
    kLo := hk1
    al := hi.align
    kMap := kmap
    kNw := knw
    df := hi.df
    eMap := by rw [envE hi]; exact mapped_of_agree hA.dMap hA.dNw fun p hp => hi.shared p (.inl (.inl hp))
    eNw := by rw [envE hi]; exact hA.dNw
    eK := by rw [envE hi]; exact (kap hi (by decide) fun p hp => .inl (.inl hp)).symm
    hMap := by rw [hhd]; exact mapped_of_agree hA.hMap hA.hNw fun p hp => hi.shared p (.inl (.inr (.inl hp)))
    hNw := by rw [hhd]; exact hA.hNw
    hK := by rw [hhd]; exact (kap hi (by decide) fun p hp => .inl (.inr (.inl hp))).symm
    hP := by rw [hhd, hpp, hpl]; exact hA.hp
    cMap := by
      rw [hcp, hcl]
      exact mapped_of_agree hA.cMap hA.cNw fun p hp => hi.shared p (.inl (.inr (.inr (.inl hp))))
    cNw := by rw [hcp, hcl]; exact hA.cNw
    cLt := by rw [hcp, hcl]; exact hA.cLt
    cK := by
      rw [hcp, hcl]
      have := hA.cl2
      exact (kap hi (by omega) fun p hp => .inl (.inr (.inr (.inl hp)))).symm
    cP := by rw [hcp, hcl, hpp, hpl]; exact hA.cp
    pMap := by
      rw [hrP, hoN]
      refine mapped_of_agree (fun i hi' => ?_) oNw fun p hp => hi.shared p (.inr ⟨he, hp⟩)
      have := hA.pMap (32 * (1024 * s) + i) (by omega)
      rwa [← BitVec.ofNat_add_ofNat, ← BitVec.add_assoc] at this
    pNw := by rw [hpp, hpl]; exact hA.pNw
    pLt := by rw [hpl]; exact hA.pLt
    pK := by rw [hrP, hoN]; exact (kap hi (by omega) fun p hp => .inr ⟨he, hp⟩).symm
    zAt := fun i hi' => (hro _ (ztab i (by rw [List.length_replicate] at hi'; exact hi'))).trans (hA.zAt i hi')
    zNw := hA.zNw
    zLo := hA.zLo
    zK := (kap hi (by decide) fun p hp => .inl (.inr (.inr (.inr (.inl hp))))).symm
    zP := by rw [hpp, hpl]; exact hA.zp
    w0 := by rw [hwd]; decide
    ch := by
      intro i h1 h2
      rw [hsN] at h1; rw [heN] at h2
      unfold NC24.cnt
      rw [hwd, hpl, hcl]
      have := hA.cl2
      omega
    tabs := ht.keep hro (fun i hi' hx => hx (.inr (.inr (.inr (.inr (.inl (inRange_self ht.rcNw hi')))))))
      (fun i hi' hx => hx (.inr (.inr (.inr (.inr (.inr (.inl (inRange_self ht.m0Nw hi'))))))))
      (fun i hi' hx => hx (.inr (.inr (.inr (.inr (.inr (.inr (.inl (inRange_self ht.m1Nw hi')))))))))
      fun i hi' hx => hx (.inr (.inr (.inr (.inr (.inr (.inr (.inr (inRange_self ht.eNw hi'))))))))
    tK := ⟨(kap hi (by decide) fun p hp => .inl (.inr (.inr (.inr (.inr (.inl hp)))))).symm,
      (kap hi (by decide) fun p hp => .inl (.inr (.inr (.inr (.inr (.inr (.inl hp))))))).symm,
      (kap hi (by decide) fun p hp => .inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl hp)))))))).symm,
      (kap hi (by decide) fun p hp => .inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr hp)))))))).symm⟩
    tP := by rw [hpp, hpl]; exact hA.tp }

/-- **The task's postcondition is its return in the family.** -/
theorem out_of (hA : At m) (hi : TaskIn fam m s e m1) (hs : s < e) (he : e ≤ nOf m) {m1' : MachineData}
    (hq : NC24.Post m1 m1') : TaskOut fam m s e m1 m1' := by
  have hpp := ppE hA hi
  have hpl := plE hA hi
  have hwd := wdE hA hi
  have hcp := cpE hA hi
  have hsN := sE hA hi hs he
  have heN := eE hA hi he
  have hro := roS hi
  obtain ⟨hd, hf, hsv⟩ := hq
  refine ⟨fun u h1 h2 j hj => ?_, hf.mono fun p hp => ?_, hsv⟩
  · have hu : 1024 * (u / 1024) + u % 1024 = u := Nat.div_add_mod u 1024
    have hw := hd (u / 1024) (by rw [hsN]; omega) (by rw [heN]; omega) (u % 1024)
      (by unfold NC24.cnt; rw [hwd, hpl]; omega) j hj
    unfold NC24.outA NC24.inA at hw
    rw [hpp, hwd, hcp, BitVec.add_assoc, ← BitVec.ofNat_add,
      show 32 * (1024 * (u / 1024) + u % 1024) + 8 * j = 32 * u + 8 * j by omega,
      show 65536 * (u / 1024) + 64 * (u % 1024) = 64 * u by omega] at hw
    have hcl := hA.cl2
    have hfa : HashMany.finalAt m1.dmem (tbl zL) (cpA m + BitVec.ofNat 64 (64 * u)) 64 =
        HashMany.finalAt m.dmem (tbl zL) (cpA m + BitVec.ofNat 64 (64 * u)) 64 :=
      HashMany.finalAt_congr hro (fun o ho hx => hx (.inr (.inr (.inr (.inl (inRange_self hA.zNw ho))))))
        fun o ho hx => hx (.inr (.inr (.inl (by
          rw [← add_ofNat_add]; exact inRange_self hA.cNw (by omega)))))
    rw [hw, hfa]
    rfl
  · rcases hp with hp | hp
    · left
      refine ⟨he, ?_⟩
      unfold NC24.outN at hp
      unfold outR
      rwa [hpp, hwd, hpl, hsN, heN] at hp
    · exact .inr hp

end

section
variable [XHostV]

/-- **`Tasks` from `NC24.R.spec`** at the closure's code pointer. -/
theorem tasks {m : MachineData} {a : Int64} (h24 : Spec a NC24.R.PreR NC24.Post) (hc : callOf m = a)
    (hA : At m) : Tasks fam m := by
  subst hc
  exact tasks_of h24 (fun _ _ _ hs he hi => pre_of hA hi hs he) fun _ _ _ _ hs he hi hq => out_of hA hi hs he hq

/-- **`dispatch`'s precondition** from the entry's stack facts. -/
theorem preF {D : Nat} {m : MachineData} (hA : At m) (hst : StackOk m (D + 3104))
    (hal : (rspOf m).toNat % 16 = 8) (hdf : m.df = false)
    (hap : ∀ p, InRange (stackWin (D + 3104) m) (D + 3104 + 8) p → ¬(fam.ro m p ∨ fam.out m 0 (nOf m) p))
    (ht : Tasks fam m) : Pre D fam m := by
  have hn := hA.pNw
  unfold NoWrap at hn
  refine ⟨hst, hal, hdf, hap, fun s e p hs he ho => ⟨⟨Nat.le_refl _, ?_⟩, out_ro hA ho.2⟩,
    fun s1 e1 s2 e2 p h1 hle h2 he ho1 ho2 => ?_, ht⟩
  · have := out_nat hA ho.2
    have := hA.n
    unfold outR
    simp only [Nat.mul_zero, Nat.sub_zero]
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, inRange_iff (by omega)]
    omega
  · have a1 := out_nat hA ho1.2
    have a2 := out_nat hA ho2.2
    omega

end

/-- **Every parent** on the join. -/
theorem parents [XHostV] {m m' : MachineData} (hA : At m) (hj : Joined fam m m') :
    ∀ u, u < plA m → ∀ j < 4, word m'.dmem (ppA m + BitVec.ofNat 64 (32 * u + 8 * j)) = parW m u j := by
  have hres := Joined.each hj (Res := fun i d => ∀ u, 1024 * i ≤ u → u < min (1024 * (i + 1)) (plA m) → ∀ j < 4,
    word d (ppA m + BitVec.ofNat 64 (32 * u + 8 * j)) = parW m u j)
    (fun s e m1 m1' _ _ _ hout i h1 h2 u hu1 hu2 => hout.1 u (by omega) (by omega))
    fun s e i d d' h1 h2 he hag hr u hu1 hu2 j hj => by
      rw [← hr u hu1 hu2 j hj]
      have hn := hA.pNw
      unfold NoWrap at hn
      refine word_congr fun b hb => hag _ ⟨he, ?_⟩
      have hsl : 1024 * s ≤ u := by omega
      have hle : u < min (1024 * e) (plA m) := by omega
      unfold outR
      have e1 : (ppA m + BitVec.ofNat 64 (32 * (1024 * s))).toNat = (ppA m).toNat + 32 * (1024 * s) :=
        toNat_add_ofNat _ _ (by omega)
      rw [inRange_iff (by rw [e1]; omega), e1, BitVec.add_assoc, ← BitVec.ofNat_add,
        toNat_add_ofNat _ _ (by omega)]
      omega
  intro u hu j hj
  have := hA.n
  exact hres (u / 1024) (by omega) u (by omega) (by omega) j hj

end

end X86.Pilot.MFam
