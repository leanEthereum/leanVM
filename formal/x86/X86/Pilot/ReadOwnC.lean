module

public import X86.Pilot.ReadOwnB

/-!
# `Mem::read` under `AtO`: from `at` to the store, no growth

The reads' header and block through the walk from `cA` (`keep_apart`: it writes only the cell's state byte, and the
return slot at a call), the block's facts (`blkFacts`), and `leafA1`: the edge to `cG` when the vector has room.
-/

namespace X86.Pilot.ReadOwn

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.ExecPages
  X86.Code.F.Read_e7b57311

@[expose] public section

/-- A header read through equal bytes. -/
theorem hdr_eq {d d' : DataMem} {v : BitVec 64}
    (h : ∀ i < 24, d'.get? (v + BitVec.ofNat 64 i) = d.get? (v + BitVec.ofNat 64 i)) :
    word d' v = word d v ∧ ptrAt d' v = ptrAt d v ∧
      word d' (v + BitVec.ofNat 64 16) = word d (v + BitVec.ofNat 64 16) := by
  have hw : ∀ o, o + 8 ≤ 24 → word d' (v + BitVec.ofNat 64 o) = word d (v + BitVec.ofNat 64 o) := fun o ho =>
    word_congr fun i hi => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact h _ (by omega)
  refine ⟨?_, hw 8 (by decide), hw 16 (by decide)⟩
  have := hw 0 (by decide)
  simpa only [BitVec.add_zero] using this

variable [AllocModel]

theorem rv_nat {m : MachineData} (hpre : Pre m) : (RV m).toNat = (MOf m).toNat + 104 := by
  have := hpre.mN
  unfold NoWrap at this
  exact toNat_add_ofNat _ _ (by omega)

/-- The frame is apart from `self`. -/
theorem frame_M {m : MachineData} (hpre : Pre m) :
    Apart (rspOf m - BitVec.ofNat 64 48) 56 (MOf m) 144 := by
  have h1 := hpre.stk.sp
  have h2 := hpre.stk.nat.1
  have h3 := hpre.stk.wNw
  unfold NoWrap at h3
  exact (apart_sub hpre.mW (by rw [toNat_below (by omega)]; omega) (by rw [toNat_below (by omega)]; omega)).symm

/-- The reads' block in no region of `cA`/`cG`. -/
theorem blk_notRegs {m : MachineData} (hpre : Pre m) {g : Nat → BitVec 64} (hc : capAt m.dmem (RV m) ≠ 0)
    (hbc : Apart (ptrAt m.dmem (RV m)) (capAt m.dmem (RV m) * 4) (g 18) 21) (hcN : NoWrap (g 18) 21) :
    ∀ q, InRange (ptrAt m.dmem (RV m)) (capAt m.dmem (RV m) * 4) q → ¬InRegs (rgs m g) q := by
  have h1 := hpre.stk.sp
  have h2 := hpre.stk.nat.1
  have h3 := hpre.stk.wNw
  unfold NoWrap at h3
  obtain ⟨-, -, -, bN, -, -⟩ := hpre.rv.own hc
  rintro q hq ⟨r, b, n, hb, hin⟩
  match r, hb with
  | 0, hb =>
    simp only [rgs, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    exact not_in_apart bN (by unfold NoWrap; rw [toNat_below (by omega)]; omega)
      (apart_sub (hpre.rW hc) (by rw [toNat_below (by omega)]; omega) (by rw [toNat_below (by omega)]; omega)) hq hin
  | 1, hb =>
    simp only [rgs, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    exact not_in_apart bN hpre.mN (hpre.rM hc) hq hin
  | 2, hb =>
    simp only [rgs, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    exact not_in_apart bN hcN hbc hq hin
  | r + 3, hb => simp [rgs] at hb

omit [AllocModel] in
/-- A byte of the reads' block is one of the caller's blocks. -/
theorem blk_X {m : MachineData} (hc : capAt m.dmem (RV m) ≠ 0) {q : BitVec 64}
    (hq : InRange (ptrAt m.dmem (RV m)) (capAt m.dmem (RV m) * 4) q) : (m0' m).dmem.get? q = none :=
  eraseM_none (.inr (by unfold InRd blkAt; simpa [hc] using hq))

section
variable [XHostV] {k : Nat}

/-- **Through the walk from `cA`**: the reads' header and block as at the entry, when the walk writes only in the
frame and the cell. -/
theorem keepRd {m : MachineData} (hpre : Pre m) {g : Nat → BitVec 64} {st st' : MachineState} {S : SState}
    (hA : AtO k (m0' m) 48 (allocO (m0' m) 48 328) cA (FA m) g st) (hm : Match (cA.envAt k g st.data) S st'.data)
    {lim : List (Nat × Nat × Nat)} (hlim : writesWithin S lim = true) (hfit : fits cA.toCut lim = true)
    (hl : ∀ q ∈ lim, q.1 = 0 ∨ q.1 = 2) :
    (∀ i < 24, st'.data.dmem.get? (RV m + BitVec.ofNat 64 i) = m.dmem.get? (RV m + BitVec.ofNat 64 i)) ∧
      (∀ i < blkAt m.dmem (RV m) 4, st'.data.dmem.get? (ptrAt m.dmem (RV m) + BitVec.ofNat 64 i) =
        m.dmem.get? (ptrAt m.dmem (RV m) + BitVec.ofNat 64 i)) := by
  obtain ⟨J, -, hA2⟩ := hA.at2
  have ca := ca_of hA
  have hFM := frame_M hpre
  have hrv := rv_nat hpre
  have mN := hpre.mN
  unfold NoWrap at mN
  have h1 := hpre.stk.sp
  have h2 := hpre.stk.nat.1
  have h3 := hpre.stk.wNw
  unfold NoWrap at h3
  have hreg : ∀ q ∈ lim, ∀ (b : BitVec 64) (nr : Nat), (cA.regions g)[q.1]? = some (b, nr) →
      (b = rspOf m - BitVec.ofNat 64 48 ∧ nr = 56) ∨ (b = g 18 ∧ nr = 21) := by
    intro q hq b nr hb
    rw [ca.regs] at hb
    rcases hl q hq with h | h <;> rw [h] at hb <;>
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
    · exact .inl ⟨hb.1.symm, hb.2.symm⟩
    · exact .inr ⟨hb.1.symm, hb.2.symm⟩
  refine ⟨fun i hi => (keep_apart hA2 hm hlim hfit (x := RV m) (n := 24) (by unfold NoWrap; omega)
    (fun q hq b nr hb => ?_) i hi).trans (hA.p.hd i hi), fun i hi => ?_⟩
  · rcases hreg q hq b nr hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact apart_sub hFM (by omega) (by omega)
    · exact apart_sub ca.cMA (by omega) (by omega)
  · have hc : capAt m.dmem (RV m) ≠ 0 := by intro h0; unfold blkAt at hi; simp [h0] at hi
    have hi' : i < capAt m.dmem (RV m) * 4 := by unfold blkAt at hi; simpa [hc] using hi
    obtain ⟨-, -, -, bN, -, -⟩ := hpre.rv.own hc
    refine (keep_apart hA2 hm hlim hfit bN (fun q hq b nr hb => ?_) i hi').trans (hA.p.el i hi)
    rcases hreg q hq b nr hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (apart_sub (hpre.rW hc) (by rw [toNat_below (by omega)]; omega)
        (by rw [toNat_below (by omega)]; omega)).symm
    · exact (hA.p.bc hc).symm

end

end

end X86.Pilot.ReadOwn
