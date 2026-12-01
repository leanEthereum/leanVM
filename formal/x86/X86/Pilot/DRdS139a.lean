module

public import X86.Pilot.DRdS129

/-!
# `round`'s second phase: the kit for the sample and `messages.reserve`

The sampled state from its words (`fsOf_mk`, `smp_eq`); two ranges of the entry's layout by index (`layOut`); a
byte of a range kept through the first phase (`p1_get`); `reserve`'s growth as a vector (`rsGrown`).
-/

namespace X86.Pilot.DRd.F1

open X86 X86.Sym X86.Model X86.Model.Keccak X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ADModel X86.Pilot.ADCallees X86.Pilot.SampleVecModel X86.Pilot.GrowKit
open X86.Pilot.ADCallees.RoundAD (selfOf msOf csOf uOf mOf hdrs blks msg smp)

@[expose] public section

/-- A transcript state from its words: the lanes, the held challenge's byte even, the pending count. -/
theorem fsOf_mk {d : DataMem} {p : BitVec 64} {S : KeccakState} {n : BitVec 64}
    (hl : ∀ j < 25, word d (p + BitVec.ofNat 64 (24 + 8 * j)) = (lane S j).toBitVec)
    (hg : ((d.get? p).getD 0).toNat % 2 = 0) (hn : word d (p + BitVec.ofNat 64 224) = n) :
    fsOf d p = ⟨S, none, n⟩ := by
  refine Fs.ext ?_ ?_ hn
  · refine Vector.ext fun j hj => ?_
    show (Vector.ofFn fun j : Fin 25 => UInt64.ofBitVec (word d (p + BitVec.ofNat 64 24 +
      BitVec.ofNat 64 (8 * j.val))))[j] = S[j]
    rw [Vector.getElem_ofFn, ← lane_eq hj, BitVec.add_assoc, ← BitVec.ofNat_add, hl j hj, UInt64.ofBitVec_toBitVec]
  · show (if ((d.get? p).getD 0).toNat % 2 = 1 then _ else none) = none
    exact ite_eq_right (by omega)

theorem lane_zeroRate (s : KeccakState) {j : Nat} (hj : j < 25) :
    lane (zeroRate s) j = if j < 16 then 0 else lane s j := by
  unfold zeroRate
  rw [lane_ofFn hj]

theorem pair_hi_lo (x : V) : pair (ADModel.hi x) (ADModel.lo x) = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [ADModel.lo, ADModel.hi, pair, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h : i < 64
  · simp [h]
  · simp [h, show 64 + (i - 64) = i by omega, show i - 64 < 64 by omega]

theorem inR_mono {a q : BitVec 64} {n n' : Nat} (h : InRange a n q) (hn : n ≤ n') : InRange a n' q := by
  unfold InRange at h ⊢; omega

theorem inR_self {a : BitVec 64} {n i : Nat} (hn : NoWrap a n) (hi : i < n) : InRange a n (a + BitVec.ofNat 64 i) := by
  unfold NoWrap at hn
  unfold InRange
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
  omega

/-- The address of a byte of a range as its base plus its offset. -/
theorem off_eq (a q : BitVec 64) : a + BitVec.ofNat 64 (q - a).toNat = q := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]

section
variable [AllocModel] {K : Nat} {m : MachineData}

/-- The entry layout's list. -/
abbrev LL (K : Nat) (m : MachineData) (ps : List (BitVec 64 × Nat)) : List (BitVec 64 × Nat) :=
  Fx K m ++ (base, size) :: ps

theorem layNw {d : DataMem} {ps : List (BitVec 64 × Nat)} (h : Lay K m d ps) :
    ∀ r ∈ LL K m ps, NoWrap r.1 r.2 := by
  intro r hr
  rcases List.mem_append.mp hr with hr | hr
  · exact (h.fx r hr).2
  rcases List.mem_cons.mp hr with rfl | hr
  · exact base_nw
  · exact (h.map r hr).2

/-- **Two ranges of a layout by index**: a byte of one is not in the other. -/
theorem layOut {d : DataMem} {ps : List (BitVec 64 × Nat)} (h : Lay K m d ps) {i j : Nat} (hij : i ≠ j)
    {a b : BitVec 64 × Nat} (ha : (LL K m ps)[i]? = some a) (hb : (LL K m ps)[j]? = some b) {q : BitVec 64}
    (hq : InRange a.1 a.2 q) : ¬InRange b.1 b.2 q := by
  obtain ⟨hi, ea⟩ := List.getElem?_eq_some_iff.mp ha
  obtain ⟨hj, eb⟩ := List.getElem?_eq_some_iff.mp hb
  have hma : a ∈ LL K m ps := ea ▸ List.getElem_mem hi
  have hmb : b ∈ LL K m ps := eb ▸ List.getElem_mem hj
  have hs : SepR a b := by
    rcases Nat.lt_or_gt_of_ne hij with hl | hl
    · have := List.pairwise_iff_getElem.mp h.sep i j hi hj hl
      rw [ea, eb] at this
      exact this
    · have := List.pairwise_iff_getElem.mp h.sep j i hj hi hl
      rw [ea, eb] at this
      exact sepR_symm this
  intro hq'
  have ha0 : a.2 ≠ 0 := by intro h0; unfold InRange at hq; omega
  have hb0 : b.2 ≠ 0 := by intro h0; unfold InRange at hq'; omega
  exact not_both (hs ha0 hb0) (layNw h a hma) (layNw h b hmb) hq hq'

/-- A byte the first phase keeps. -/
theorem p1_get [XHostV] {d : DataMem} (hP : P1 K m d) {q : BitVec 64} (h1 : ¬InRange (selfOf m) 232 q)
    (h2 : ¬InRange (W K m) (stack + K + 8) q) : d.get? q = m.dmem.get? q :=
  hP q fun h => h.elim h1 fun h => h2 (inR_mono h (by omega))

/-- The registry through the first phase. -/
theorem p1_live [XHostV] (hpre : Pre K m) {d : DataMem} (hP : P1 K m d) : ∀ q, live d q = live m.dmem q := by
  have hL := lay0 hpre
  intro q
  refine congrFun (live_congr fun i hi => p1_get hP ?_ ?_) q
  · exact layOut hL (i := 6) (j := 0) (by decide) rfl rfl (inR_self base_nw hi)
  · exact layOut hL (i := 6) (j := 5) (by decide) rfl rfl (inR_self base_nw hi)

end

end

end X86.Pilot.DRd.F1
