module

public import X86.Pilot.ReplayScDefs

/-!
# `transcript::replay_sumcheck`: what every point keeps

`RO m a n`: a range the replay only reads (the proof record, a stream scalar, a table): data memory, apart from the
transcript, the registry, the stack, the header and the entry's block. Its bytes miss `Fr` at every point whose vector
is a `VecRel` (`RO.out`): a current block's byte outside the entry's block was not data memory at the entry. `Mem m s o
chs d`: the replay's memory at a point, the sponge `s`, the offset `o`, the challenges `chs` pushed.
-/

namespace X86.Pilot.ReplaySc

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.PushLoopKit
open X86.Model.Sponge
open X86.Pilot.SpongeModel (spongeOf)
open X86.Pilot.SkipScalars (absN elemAt)
open X86.Pilot.KeccakF (rcL rhoL piL rcBytes rhoBytes piBytes tbl)

@[expose] public section

/-- A byte of a range apart from another misses a part of it. -/
theorem nin_sub {a b : BitVec 64} {n N o k i : Nat} (ha : NoWrap a n) (hb : NoWrap b N) (hA : Apart a n b N)
    (hk : o + k ≤ N) (hk0 : 0 < k) (hi : i < n) : ¬InRange (b + BitVec.ofNat 64 o) k (a + BitVec.ofNat 64 i) := by
  unfold NoWrap at ha hb
  unfold Apart at hA
  rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega),
    toNat_add_ofNat _ _ (by omega)]
  omega

theorem nin0 {a b : BitVec 64} {n N k i : Nat} (ha : NoWrap a n) (hb : NoWrap b N) (hA : Apart a n b N)
    (hk : k ≤ N) (hi : i < n) : ¬InRange b k (a + BitVec.ofNat 64 i) :=
  not_inRange_of_apart (hA.mono (Nat.le_refl _) hk) ha (hb.mono hk) hi

/-- A range inside another is apart from what that one is apart from. -/
theorem apart_in {a b c : BitVec 64} {n N k : Nat} (hA : Apart a n b N) (h1 : b.toNat ≤ c.toNat)
    (h2 : c.toNat + k ≤ b.toNat + N) : Apart a n c k := by
  unfold Apart at *
  omega

variable [AllocModel]

theorem wNw {m : MachineData} (h : Stk 1128 m) : NoWrap (W m) (stack + 1136) := by
  have := h.wNw
  unfold NoWrap at this ⊢
  unfold W
  omega

theorem wMap {m : MachineData} (h : Stk 1128 m) : Mapped m.dmem (W m) (stack + 1136) := fun i hi => h.wMap i (by omega)

theorem wG {m : MachineData} (h : Stk 1128 m) : Apart (W m) (stack + 1136) base size := by
  have := h.wG
  unfold Apart at this ⊢
  unfold W
  omega

/-- The entry's block misses what is apart from it. -/
theorem notOb {m : MachineData} {a : BitVec 64} {n : Nat} (hN : NoWrap a n)
    (hV : vOf m ≠ 0 → VecAt m.dmem (vOf m) 16)
    (hB : vOf m ≠ 0 → capM m ≠ 0 → Apart a n (ptrM m) (capM m * 16)) : ∀ i < n, ¬obR m (a + BitVec.ofNat 64 i) := by
  rintro i hi ⟨hv, h⟩
  unfold blkM at h
  rw [blkAt_eq] at h
  by_cases hc : capM m = 0
  · unfold capM at hc
    rw [hc, Nat.zero_mul] at h
    exact not_in0 h
  · obtain ⟨-, -, -, o4, -, -⟩ := (hV hv).own hc
    exact nin0 hN o4 (hB hv hc) (Nat.le_refl _) hi h

/-- **A byte of data memory at the entry** outside `Y` and the entry's block misses `Fr`. -/
theorem out_of {m : MachineData} {d : DataMem} (hv : vOf m ≠ 0 → VecRel m.dmem d (vOf m) 16 (ptrM m) (blkM m))
    {q : BitVec 64} (hs : (m.dmem.get? q).isSome) (hy : ¬Y m q) (ho : ¬obR m q) : ¬Fr m d q := by
  rintro (h | h | ⟨hv', h⟩)
  · exact hy h
  · exact ho h
  · obtain ⟨j, hj, rfl⟩ := in_split h
    rw [(hv hv').nb j hj fun h' => ho ⟨hv', h'⟩] at hs
    exact absurd hs (by decide)

/-- **A range the replay only reads.** -/
structure RO (m : MachineData) (a : BitVec 64) (n : Nat) : Prop where
  M : Mapped m.dmem a n
  N : NoWrap a n
  S : Apart a n (selfOf m) 344
  G : Apart a n base size
  W : Apart a n (W m) (stack + 1136)
  V : vOf m ≠ 0 → Apart a n (vOf m) 24
  Bk : vOf m ≠ 0 → capM m ≠ 0 → Apart a n (ptrM m) (capM m * 16)

section
variable [XHostV]

theorem RO.notY {m : MachineData} (hpre : Pre m) {a : BitVec 64} {n : Nat} (h : RO m a n) :
    ∀ i < n, ¬Y m (a + BitVec.ofNat 64 i) := by
  intro i hi hy
  rcases hy with hy | hy | hy | hy | ⟨hv, hy⟩
  · exact nin0 h.N hpre.sN h.S (by decide) hi hy
  · exact nin_sub h.N hpre.sN h.S (by decide) (by decide) hi hy
  · exact nin0 h.N base_nw h.G (Nat.le_refl _) hi hy
  · exact nin0 h.N (wNw hpre.stk) h.W (by omega) hi hy
  · exact nin0 h.N (hpre.vN hv) (h.V hv) (Nat.le_refl _) hi hy

theorem RO.out {m : MachineData} (hpre : Pre m) {a : BitVec 64} {n : Nat} (h : RO m a n) {d : DataMem}
    (hv : vOf m ≠ 0 → VecRel m.dmem d (vOf m) 16 (ptrM m) (blkM m)) : ∀ i < n, ¬Fr m d (a + BitVec.ofNat 64 i) :=
  fun i hi => out_of hv (h.M i hi) (h.notY hpre i hi) (notOb h.N hpre.vec h.Bk i hi)

theorem RO.get {m : MachineData} (hpre : Pre m) {a : BitVec 64} {n : Nat} (h : RO m a n) {d : DataMem}
    (hv : vOf m ≠ 0 → VecRel m.dmem d (vOf m) 16 (ptrM m) (blkM m)) (hf : SameOutside m.dmem d (Fr m d)) :
    ∀ i < n, d.get? (a + BitVec.ofNat 64 i) = m.dmem.get? (a + BitVec.ofNat 64 i) :=
  fun i hi => hf _ (h.out hpre hv i hi)

theorem RO.word {m : MachineData} (hpre : Pre m) {a : BitVec 64} {n : Nat} (h : RO m a n) {d : DataMem}
    (hv : vOf m ≠ 0 → VecRel m.dmem d (vOf m) 16 (ptrM m) (blkM m)) (hf : SameOutside m.dmem d (Fr m d)) {o : Nat}
    (ho : o + 8 ≤ n) : X86.word d (a + BitVec.ofNat 64 o) = X86.word m.dmem (a + BitVec.ofNat 64 o) :=
  word_congr fun i hi => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact h.get hpre hv hf (o + i) (by omega)

theorem RO.mapped {m : MachineData} (hpre : Pre m) {a : BitVec 64} {n : Nat} (h : RO m a n) {d : DataMem}
    (hk : KeptOut m.dmem d (obR m)) : Mapped d a n :=
  fun i hi => hk _ (notOb h.N hpre.vec h.Bk i hi) (h.M i hi)

theorem RO.bytes {m : MachineData} (hpre : Pre m) {a : BitVec 64} {n : Nat} (h : RO m a n) {d : DataMem}
    (hv : vOf m ≠ 0 → VecRel m.dmem d (vOf m) 16 (ptrM m) (blkM m)) (hf : SameOutside m.dmem d (Fr m d))
    {bs : List UInt8} (hb : BytesAt m.dmem a bs) (hl : bs.length = n) : BytesAt d a bs := fun i hi => by
  rw [h.get hpre hv hf i (by omega)]
  exact hb i hi

theorem ro_pr {m : MachineData} (hpre : Pre m) : RO m (prOf m) 24 :=
  ⟨hpre.pM, hpre.pN, hpre.pS, hpre.pG, hpre.pW, fun hv => (hpre.vP hv).symm, fun hv hc => (hpre.bP hv hc).symm⟩

theorem ro_el {m : MachineData} (hpre : Pre m) {i : Nat} (hi : i < lenN m) : RO m (elemAt (baseOf m) i) 16 :=
  ⟨hpre.eM i hi, hpre.eN i hi, hpre.eS i hi, hpre.eG i hi, hpre.eW i hi, fun hv => (hpre.vE hv i hi).symm,
    fun hv hc => (hpre.bE hv hc i hi).symm⟩

theorem ro_rc {m : MachineData} (hpre : Pre m) : RO m (tbl rcL) 192 :=
  ⟨fun i hi => by rw [hpre.rcAt i (by rw [KeccakF.rcBytes_length]; exact hi)]; rfl, hpre.rcNw, hpre.rcS, hpre.rcG,
    hpre.rcW, fun hv => (hpre.vRc hv).symm, fun hv hc => (hpre.bRc hv hc).symm⟩

theorem ro_rho {m : MachineData} (hpre : Pre m) : RO m (tbl rhoL) 100 :=
  ⟨fun i hi => by rw [hpre.rhoAt i (by rw [KeccakF.rhoBytes_length]; exact hi)]; rfl, hpre.rhoNw, hpre.rhoS,
    hpre.rhoG, hpre.rhoW, fun hv => (hpre.vRho hv).symm, fun hv hc => (hpre.bRho hv hc).symm⟩

theorem ro_pi {m : MachineData} (hpre : Pre m) : RO m (tbl piL) 200 :=
  ⟨fun i hi => by rw [hpre.piAt i (by rw [KeccakF.piBytes_length]; exact hi)]; rfl, hpre.piNw, hpre.piS, hpre.piG,
    hpre.piW, fun hv => (hpre.vPi hv).symm, fun hv hc => (hpre.bPi hv hc).symm⟩

/-- The transcript misses the entry's block. -/
theorem self_ob {m : MachineData} (hpre : Pre m) : ∀ i < 344, ¬obR m (selfOf m + BitVec.ofNat 64 i) :=
  notOb hpre.sN hpre.vec fun hv hc => (hpre.bS hv hc).symm

theorem w_ob {m : MachineData} (hpre : Pre m) : ∀ i < stack + 1136, ¬obR m (W m + BitVec.ofNat 64 i) :=
  notOb (wNw hpre.stk) hpre.vec fun hv hc => (hpre.bW hv hc).symm

theorem hdr_ob {m : MachineData} (hpre : Pre m) (hv : vOf m ≠ 0) : ∀ i < 24, ¬obR m (vOf m + BitVec.ofNat 64 i) := by
  intro i hi ⟨_, h⟩
  unfold blkM at h
  rw [blkAt_eq] at h
  by_cases hc : capM m = 0
  · unfold capM at hc
    rw [hc, Nat.zero_mul] at h
    exact not_in0 h
  · obtain ⟨-, -, -, o4, -, o6⟩ := (hpre.vec hv).own hc
    exact nin0 (hpre.vN hv) o4 o6.symm (Nat.le_refl _) hi h

/-- The proof record's pointer, at 328, misses `Fr`. -/
theorem pp_out {m : MachineData} (hpre : Pre m) {d : DataMem}
    (hv : vOf m ≠ 0 → VecRel m.dmem d (vOf m) 16 (ptrM m) (blkM m)) :
    ∀ i < 8, ¬Fr m d (selfOf m + BitVec.ofNat 64 328 + BitVec.ofNat 64 i) := by
  intro i hi
  have s0 := hpre.sN
  unfold NoWrap at s0
  have e : selfOf m + BitVec.ofNat 64 328 + BitVec.ofNat 64 i = selfOf m + BitVec.ofNat 64 (328 + i) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [e]
  refine out_of hv (hpre.sM _ (by omega)) ?_ (self_ob hpre _ (by omega))
  rintro (h | h | h | h | ⟨hv', h⟩)
  · rw [inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)] at h
    omega
  · rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega),
      toNat_add_ofNat _ _ (by omega)] at h
    omega
  · exact nin0 (n := 344) hpre.sN base_nw hpre.sG (Nat.le_refl _) (by omega) h
  · exact nin0 (n := 344) hpre.sN (wNw hpre.stk) hpre.sW (by omega) (by omega) h
  · exact nin0 (n := 344) hpre.sN (hpre.vN hv') (hpre.vS hv').symm (Nat.le_refl _) (by omega) h

/-- The proof record's pointer at a point. -/
theorem pr_at {m : MachineData} (hpre : Pre m) {d : DataMem}
    (hv : vOf m ≠ 0 → VecRel m.dmem d (vOf m) 16 (ptrM m) (blkM m)) (hf : SameOutside m.dmem d (Fr m d)) :
    X86.word d (selfOf m + BitVec.ofNat 64 328) = prOf m :=
  hf.word (pp_out hpre hv)

end

/-- **The replay's memory at a point**: no challenge held, the sponge `s` (at most four pending), the offset `o`; every
byte outside `Fr` the entry's, every data byte outside the entry's block still data memory; for some `challenges`, a
`VecRel` whose elements are the entry's with `chs` pushed. -/
structure Mem (m : MachineData) (s : Sponge) (o : Nat) (chs : List (List (BitVec 64))) (d : DataMem) : Prop where
  ground : X86.word d (selfOf m) = 0
  sp : spongeOf d (selfOf m) = s
  pend : s.pending.length ≤ 4
  off : X86.word d (selfOf m + BitVec.ofNat 64 336) = BitVec.ofNat 64 o
  olt : o < 2 ^ 64
  fr : SameOutside m.dmem d (Fr m d)
  ko : KeptOut m.dmem d (obR m)
  vec : vOf m ≠ 0 → VecRel m.dmem d (vOf m) 16 (ptrM m) (blkM m)
  els : vOf m ≠ 0 → elems d (ptrAt d (vOf m)) 2 (lenAt d (vOf m)) = xsOf m ++ chs

theorem Mem.len {m : MachineData} {s : Sponge} {o : Nat} {chs : List (List (BitVec 64))} {d : DataMem}
    (h : Mem m s o chs d) (hv : vOf m ≠ 0) : lenAt d (vOf m) = lenM m + chs.length := by
  have := congrArg List.length (h.els hv)
  simp only [elems, xsOf, List.length_map, List.length_range, List.length_append] at this
  exact this

end

end X86.Pilot.ReplaySc
