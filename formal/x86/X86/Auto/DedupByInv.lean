module

public import X86.Auto.DedupByDefs
public import X86.Auto.ViewFn
public import X86.Auto.ViewSlice
public import X86.Auto.ViewBytes

/-!
# `dedup_by_key`: the invariants and the views kit

`Core m d R w`: `R` indices read, `w` kept: items `[0, w)` are the kept list `Kp`, items `[R, len)` the original ones,
only `wrC` written, and the dedup the model's: `Kp ++ dedupFrom eq (last kept) (L.drop R) = out m`
(`CovModel.dedupFrom` steps one index at a time). The last kept index is an original one below `R`. Phase one
(`Inv1`..`Inv3`) has `R = w` (ghost 22), phase two (`Inv4`..`Inv8`) `R` (29) and `w` (30), `w < R`. The kit reads
`PreV`'s views: the written cells inside owned ones (`wrIn`), items and claims kept (`cur_keep`, `clB`).
-/

namespace X86.Auto.DedupBy

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.PushKit X86.Auto.V

@[expose] public section

section
variable [XHost] [AllocModel]

/-- Item `j` of the vector at `d`. -/
def cur (m d : MachineData) (j : Nat) : BitVec 64 := word d.dmem (vp m + BitVec.ofNat 64 (8 * j))
/-- The kept list at `d`. -/
def Kp (m d : MachineData) (w : Nat) : List Nat := lst (fun j => (cur m d j).toNat) w
/-- Claim `a`'s address. -/
def clA (m : MachineData) (a : Nat) : BitVec 64 := (recs (clOf m) 64 a 1).1
/-- Only the written cells changed. -/
def Wr (m : MachineData) (d : DataMem) : Prop := SameOutside m.dmem d fun a => ∃ c ∈ wrC m, In c a
/-- Byte `j` of claim `x` at the entry. -/
abbrev byM (m : MachineData) (x j : Nat) : UInt8 := (m.dmem.get? (clA m x + BitVec.ofNat 64 j)).getD 0
/-- Bytes `[0, j)` of claims `a` and `b` equal. -/
def Pfx (m : MachineData) (a b j : Nat) : Prop := bytesOf m.dmem (clA m a) j = bytesOf m.dmem (clA m b) j

structure Core (m d : MachineData) (R w : Nat) : Prop where
  wr : Wr m d.dmem
  w1 : 1 ≤ w
  wR : w ≤ R
  Rl : R ≤ vlen m
  dd : Kp m d w ++ CovModel.dedupFrom (eqK m) (cur m d (w - 1)).toNat ((L m).drop R) = out m
  tl : ∀ j, R ≤ j → j < vlen m → cur m d j = cur m m j
  lq : ∃ q < R, cur m d (w - 1) = cur m m q

def Keep (m : MachineData) (g : Nat → BitVec 64) : Prop :=
  g 18 = clOf m ∧ g 19 = reg m .rdx ∧ g 20 = BitVec.ofNat 64 (vlen m) ∧ g 21 = vp m

abbrev iN (g : Nat → BitVec 64) : Nat := (g 22).toNat
abbrev iR (g : Nat → BitVec 64) : Nat := (g 29).toNat
abbrev iW (g : Nat → BitVec 64) : Nat := (g 30).toNat

/-- The first phase's head: `w` read and kept, every item the entry's. -/
def Inv1 (m : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Keep m g ∧ Core m d (iN g) (iN g) ∧ (∀ j < vlen m, cur m d j = cur m m j) ∧ iN g < vlen m
/-- The pair `v[w - 1], v[w]` carved. -/
def Inv2 (m : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Inv1 m g d ∧ g 23 = vp m + BitVec.ofNat 64 (8 * (iN g - 1))
/-- The first byte loop: the claims of `v[w]` (27) and `v[w - 1]` (28), their first `j` (40) bytes equal. -/
def Inv3 (m : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Inv1 m g d ∧ g 27 = clA m (cur m m (iN g)).toNat ∧ g 28 = clA m (cur m m (iN g - 1)).toNat ∧
    (g 40).toNat < 64 ∧ Pfx m (cur m m (iN g)).toNat (cur m m (iN g - 1)).toNat (g 40).toNat
/-- The second phase's head: `R` read, `w` kept, `w < R`. -/
def Inv4 (m : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Keep m g ∧ Core m d (iR g) (iW g) ∧ iW g < iR g ∧ iR g < vlen m
/-- `v[R]` (31) and the pair `v[w - 1], v[w]` (32) carved. -/
def Inv5 (m : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Inv4 m g d ∧ g 31 = vp m + BitVec.ofNat 64 (8 * iR g) ∧ g 32 = vp m + BitVec.ofNat 64 (8 * (iW g - 1))
/-- The second byte loop: the claims of `v[R]` (35) and the last kept (36), their first `j` (41) bytes equal. -/
def Inv6 (m : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Inv4 m g d ∧ g 35 = clA m (cur m m (iR g)).toNat ∧ g 36 = clA m (cur m d (iW g - 1)).toNat ∧
    g 37 = cur m m (iR g) ∧ (g 41).toNat < 64 ∧ Pfx m (cur m m (iR g)).toNat (cur m d (iW g - 1)).toNat (g 41).toNat
/-- `v[R]` (37) differs from the last kept. -/
def Inv7 (m : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Inv4 m g d ∧ g 37 = cur m m (iR g) ∧ eqK m (cur m d (iW g - 1)).toNat (cur m m (iR g)).toNat = false
/-- `v[w]` (39) carved for the store. -/
def Inv8 (m : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Inv7 m g d ∧ g 39 = vp m + BitVec.ofNat 64 (8 * iW g)

def Ret (m : MachineData) (st : MachineState) : Prop :=
  st.pc = X86.retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ PostV m st.data

end

/-! ## The model -/

section
variable [XHost] [AllocModel] {m : MachineData}

omit [XHost] [AllocModel] in
theorem bv_nat (x : BitVec 64) : x = BitVec.ofNat 64 x.toNat := by simp

omit [XHost] [AllocModel] in
theorem idx_eq (m : MachineData) (j : Nat) : idx m j = (cur m m j).toNat := rfl

omit [XHost] [AllocModel] in
theorem out_cons (m : MachineData) (h : 0 < vlen m) :
    out m = idx m 0 :: CovModel.dedupFrom (eqK m) (idx m 0) ((L m).drop 1) := by
  unfold out
  rw [show L m = idx m 0 :: (L m).drop 1 by unfold L; rw [← lst_drop h]; rfl]
  rfl

omit [XHost] in
/-- Two items at different places are different indices (`L m` has no duplicates). -/
theorem idx_ne (hpre : PreV m) {i j : Nat} (hi : i < vlen m) (hj : j < vlen m) (h : i ≠ j) : idx m i ≠ idx m j := by
  have hp := List.pairwise_iff_getElem.mp hpre.nd
  have e : ∀ t (ht : t < (L m).length), (L m)[t] = idx m t := fun t ht => lst_getElem ht
  rcases Nat.lt_or_gt_of_ne h with hl | hl
  · have := hp i j (by simpa [L] using hi) (by simpa [L] using hj) hl
    rwa [e, e] at this
  · have := hp j i (by simpa [L] using hj) (by simpa [L] using hi) hl
    rw [e, e] at this
    exact fun h' => this h'.symm

/-! ## The dedup's steps -/

omit [XHost] [AllocModel] in
theorem dd_eq {eq : Nat → Nat → Bool} {a x : Nat} (t : List Nat) (h : eq a x = true) :
    CovModel.dedupFrom eq a (x :: t) = CovModel.dedupFrom eq a t := by simp [CovModel.dedupFrom, h]

omit [XHost] [AllocModel] in
theorem dd_ne {eq : Nat → Nat → Bool} {a x : Nat} (t : List Nat) (h : eq a x = false) :
    CovModel.dedupFrom eq a (x :: t) = x :: CovModel.dedupFrom eq x t := by simp [CovModel.dedupFrom, h]

omit [XHost] [AllocModel] in
/-- Claims with equal bytes. -/
theorem eqK_of {a b : Nat} (h : Pfx m a b 64) : eqK m b a = true := by
  unfold eqK key
  exact beq_iff_eq.mpr h.symm

omit [XHost] [AllocModel] in
/-- Claims with a differing byte. -/
theorem eqK_ne {a b j : Nat} (hj : j < 64)
    (h : byM m a j ≠ byM m b j) : eqK m b a = false := by
  unfold eqK key
  exact beq_eq_false_iff_ne.mpr fun e => pfx_ne hj h e.symm

omit [XHost] [AllocModel] in
/-- **`v[R]` equal to the last kept**: dropped. -/
theorem Core.skip {d : MachineData} {R w : Nat} (hC : Core m d R w) (hR : R < vlen m)
    (h : eqK m (cur m d (w - 1)).toNat (idx m R) = true) : Core m d (R + 1) w := by
  obtain ⟨q, hq, e⟩ := hC.lq
  refine ⟨hC.wr, hC.w1, by have := hC.wR; omega, hR, ?_, fun j hj => hC.tl j (by omega), ⟨q, by omega, e⟩⟩
  rw [← hC.dd, L, lst_drop hR, dd_eq _ h]

omit [XHost] [AllocModel] in
/-- **`v[R]` kept in place** (nothing dropped yet: `w = R`). -/
theorem Core.next {d : MachineData} {R : Nat} (hC : Core m d R R) (hR : R < vlen m)
    (h : eqK m (cur m d (R - 1)).toNat (idx m R) = false) : Core m d (R + 1) (R + 1) := by
  have e := hC.tl R (Nat.le_refl _) hR
  refine ⟨hC.wr, by omega, Nat.le_refl _, hR, ?_, fun j hj => hC.tl j (by omega), ⟨R, by omega, e⟩⟩
  rw [← hC.dd, L, lst_drop hR, dd_ne _ h, Kp, lst_succ, List.append_assoc, Nat.add_sub_cancel, idx_eq, e]
  rfl

omit [XHost] [AllocModel] in
/-- All read: the kept list is the dedup. -/
theorem Core.out {d : MachineData} {w : Nat} (hC : Core m d (vlen m) w) : out m = Kp m d w := by
  rw [← hC.dd, L, lst_drop_self, show CovModel.dedupFrom (eqK m) _ [] = [] from rfl, List.append_nil]

/-! ## The views kit -/

omit [XHost] in
theorem nwB (hpre : PreV m) : NoWrap (vp m) (8 * vcap m) := hpre.sep.nw (vp m, 8 * vcap m) (by simp [own])
omit [XHost] in
theorem nwC (hpre : PreV m) : NoWrap (clOf m) (64 * nOf m) := hpre.sep.nw (clOf m, 64 * nOf m) (by simp [own, ro])

omit [XHost] in
theorem vlen_lt (hpre : PreV m) : 8 * vlen m < 2 ^ 64 := by
  have h := nwB hpre
  have := hpre.le
  have hz : (vp m).toNat ≠ 0 := fun e => hpre.nz (BitVec.eq_of_toNat_eq e)
  unfold NoWrap at h
  omega

omit [XHost] in
/-- The written cells inside the frame and the block. -/
theorem wrIn (hpre : PreV m) : All2 (WIn (own m)) [0, 2] (wrC m) :=
  .cons ⟨_, rfl, Nat.le_refl _, by dsimp only; omega⟩
    (.cons ⟨_, rfl, Nat.le_refl _, by dsimp only; have := hpre.le; omega⟩ .nil)

omit [XHost] in
theorem nwL (hpre : PreV m) : NoWrap (vp m) (8 * vlen m) := by
  have h := nwB hpre
  have := hpre.le
  unfold NoWrap at h ⊢
  omega

omit [XHost] in
/-- The pushes' slots and an item apart. -/
theorem apF (hpre : PreV m) {j : Nat} (hj : j < vcap m) : Ap (W m, 24) (recs (vp m) 8 j 1) :=
  ap_wi (X := (W m, 32)) ⟨Nat.le_refl _, by dsimp only; omega⟩ (recs_wi (nwB hpre) (by omega) (by omega) (by omega))
    (hpre.sep.ap_own (i := 0) (j := 2) (x := (W m, 32)) (y := (vp m, 8 * vcap m)) rfl rfl (by decide))

omit [XHost] in
theorem nwW (hpre : PreV m) : NoWrap (W m) 24 := by
  have := hpre.sep.nw (W m, 32) (by simp [own])
  unfold NoWrap at this ⊢
  dsimp only at this
  omega

omit [XHost] in
theorem nwI (hpre : PreV m) {j : Nat} (hj : j < vcap m) : NoWrap (recs (vp m) 8 j 1).1 (recs (vp m) 8 j 1).2 :=
  nowrap_within (recs_wi (nwB hpre) (by omega) (by omega) (by omega)) (nwB hpre)

omit [XHost] in
/-- **An item outside a change's cells** is kept. -/
theorem cur_keep (hpre : PreV m) {d0 d : MachineData} {G : List Rng} {j : Nat} (hj : j < vcap m)
    (hs : SameOutside d0.dmem d.dmem fun a => ∃ c ∈ G, In c a)
    (hG : ∀ c ∈ G, Ap c (recs (vp m) 8 j 1) ∧ NoWrap c.1 c.2) : cur m d j = cur m d0 j :=
  (sameOn_ap hs hG (nwI hpre hj)).w8

omit [XHost] in
/-- An item through a change of the pushes' slots only. -/
theorem cur_fr (hpre : PreV m) {d0 d : MachineData} (hs : SameOutside d0.dmem d.dmem fun a => ∃ c ∈ [(W m, 24)], In c a)
    {j : Nat} (hj : j < vlen m) : cur m d j = cur m d0 j :=
  cur_keep hpre (by have := hpre.le; omega) hs (by simpa using ⟨apF hpre (by have := hpre.le; omega), nwW hpre⟩)

omit [XHost] in
/-- **A claim's byte** at a state that wrote only `wrC`: the entry's. -/
theorem clB (hpre : PreV m) {d : DataMem} (hw : Wr m d) {x j : Nat} (hx : x < nOf m) (hj : j < 64) :
    (d.get? (clA m x + BitVec.ofNat 64 j)).getD 0 = (m.dmem.get? (clA m x + BitVec.ofNat 64 j)).getD 0 := by
  rw [hpre.sep.keepOut (wrIn hpre) hw 3 _ rfl (by decide) (clA m x + BitVec.ofNat 64 j)
    (in_wi (recs_wi (nwC hpre) (i := x) (c := 1) (by omega) (by omega) (by omega)) (nwC hpre)
      (in_off (clA m x) (n := 64) hj))]

omit [XHost] [AllocModel] in
/-- The dedup after `v[R]` stored at `v[w]` (different from the last kept), the items below `w` kept. -/
theorem Kp_store {d d' : MachineData} {R w : Nat} (hC : Core m d R w) (hR : R < vlen m)
    (hne : eqK m (cur m d (w - 1)).toNat (idx m R) = false) (hk : ∀ j < w, cur m d' j = cur m d j)
    (hv : cur m d' w = cur m m R) :
    Kp m d' (w + 1) ++ CovModel.dedupFrom (eqK m) (cur m d' w).toNat ((L m).drop (R + 1)) = out m := by
  rw [Kp, lst_succ, lst_congr fun j hj => congrArg BitVec.toNat (hk j hj), hv, ← hC.dd, L, lst_drop hR, dd_ne _ hne,
    List.append_assoc, idx_eq]
  rfl

omit [XHost] in
/-- **`v[R]` stored at `v[w]`** (`w < R`, different from the last kept): read one, kept one more. -/
theorem Core.store {d d' : MachineData} {R w : Nat} (hC : Core m d R w) (hpre : PreV m) (hwR : w < R)
    (hR : R < vlen m) (hne : eqK m (cur m d (w - 1)).toNat (idx m R) = false)
    (hs : SameOutside d.dmem d'.dmem fun a => ∃ c ∈ [(W m, 24), recs (vp m) 8 w 1], In c a)
    (hv : cur m d' w = cur m m R) : Core m d' (R + 1) (w + 1) := by
  have := hpre.le
  have h1 := hC.w1
  have hk : ∀ j < vlen m, j ≠ w → cur m d' j = cur m d j := fun j hj hjw => cur_keep hpre (by omega) hs (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨⟨apF hpre (by omega), nwW hpre⟩, recs_ap (nwB hpre) (a := 1) (b := 1) (by omega) (by omega) (by omega),
      nwI hpre (by omega)⟩)
  refine ⟨SameOutside.cells hC.wr hs (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, wrC, exists_eq_or_imp,
        exists_eq_left]
      exact ⟨.inl ⟨wi_refl _, nwW hpre⟩, .inr ⟨recs_wi (nwL hpre) (c := 1) (by omega) (by omega) (by omega),
        nwL hpre⟩⟩), by omega, by omega, hR, ?_, fun j hj hj' => (hk j hj' (by omega)).trans (hC.tl j (by omega) hj'),
    ⟨R, by omega, hv⟩⟩
  rw [Nat.add_sub_cancel]
  exact Kp_store hC hR hne (fun j hj => hk j (by omega) (by omega)) hv

omit [XHost] in
/-- A change of the pushes' slots only keeps `Core`. -/
theorem Core.frame {d0 d : MachineData} {R w : Nat} (hC : Core m d0 R w) (hpre : PreV m)
    (hs : SameOutside d0.dmem d.dmem fun a => ∃ c ∈ [(W m, 24)], In c a) : Core m d R w := by
  have h1 := hC.w1
  have h2 := hC.wR
  have h3 := hC.Rl
  have hc : ∀ j < vlen m, cur m d j = cur m d0 j := fun j hj => cur_fr hpre hs hj
  refine ⟨SameOutside.cells hC.wr hs (by simpa [wrC] using .inl ⟨wi_refl _, nwW hpre⟩), h1, h2, h3, ?_,
    fun j hj hj' => (hc j hj').trans (hC.tl j hj hj'), ?_⟩
  · rw [Kp, lst_congr fun j hj => congrArg BitVec.toNat (hc j (by omega)), hc _ (by omega)]
    exact hC.dd
  · obtain ⟨q, hq, e⟩ := hC.lq
    exact ⟨q, hq, (hc _ (by omega)).trans e⟩

end

end

end X86.Auto.DedupBy
