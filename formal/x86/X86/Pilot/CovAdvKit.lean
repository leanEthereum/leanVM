module

public import X86.Pilot.CovSlotKit

/-!
# `coverage::sorted_firsts`: a slot written

- `adv_left`, `adv_right`: the merge's next slot from the left or the right run (`merge_succ`).
- `end_iff`: the slot's next address is the block's end exactly at its last slot.
- `pb_slot`: a walk writing the frame's nothing and the destination's slot keeps `PB`, the source's words and the
  destination's words before the slot.
-/

namespace X86.Pilot.CovPass

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.Cov X86.Pilot.CovFill

@[expose] public section

theorem drop_cons_fact {l r : List Nat} {n x : Nat} (h : l.drop n = x :: r) : l.getD n 0 = x ∧ l.drop (n + 1) = r := by
  refine ⟨?_, ?_⟩
  · have h1 : (l.drop n)[0]? = some x := by rw [h]; rfl
    rw [List.getElem?_drop, Nat.add_zero] at h1
    rw [List.getD_eq_getElem?_getD, h1, Option.getD_some]
  · rw [← List.drop_drop, h]
    rfl

/-- **The left run's head** takes the slot. -/
theorem adv_left {le : Nat → Nat → Bool} {ord p R : List Nat} {mid hi i j sl : Nat}
    (hr : p.drop sl = CovModel.merge le ord mid hi (mid - i + (hi - j)) i j ++ R) (hil : i < mid)
    (htk : j = hi ∨ (i < mid ∧ le (ord.getD i 0) (ord.getD j 0) = true)) :
    p.getD sl 0 = ord.getD i 0 ∧
      p.drop (sl + 1) = CovModel.merge le ord mid hi (mid - (i + 1) + (hi - j)) (i + 1) j ++ R := by
  rw [show mid - i + (hi - j) = (mid - (i + 1) + (hi - j)) + 1 by omega, CovModel.merge_succ,
    CovModel.iteT htk, List.cons_append] at hr
  exact drop_cons_fact hr

/-- **The right run's head** takes the slot. -/
theorem adv_right {le : Nat → Nat → Bool} {ord p R : List Nat} {mid hi i j sl : Nat}
    (hr : p.drop sl = CovModel.merge le ord mid hi (mid - i + (hi - j)) i j ++ R) (hjh : j < hi)
    (htk : ¬(j = hi ∨ (i < mid ∧ le (ord.getD i 0) (ord.getD j 0) = true))) :
    p.getD sl 0 = ord.getD j 0 ∧
      p.drop (sl + 1) = CovModel.merge le ord mid hi (mid - i + (hi - (j + 1))) i (j + 1) ++ R := by
  rw [show mid - i + (hi - j) = (mid - i + (hi - (j + 1))) + 1 by omega, CovModel.merge_succ,
    CovModel.iteF htk, List.cons_append] at hr
  exact drop_cons_fact hr

/-- **The slot's next address is the block's end** exactly at the last slot. -/
theorem end_iff {b x y : BitVec 64} {sl hi n : Nat} (hx : x.toNat = b.toNat + 8 * sl)
    (hy : y = b + BitVec.ofNat 64 (8 * hi))
    (hsl : sl < hi) (hhi : hi ≤ n) (hn : 8 * n < 2 ^ 64) :
    (BinOp.apply .add .W64 (BitVec.ofNat 64 8) x = y ↔ sl + 1 = hi) := by
  have e : BinOp.apply .add .W64 (BitVec.ofNat 64 8) x = b + BitVec.ofNat 64 (8 * (sl + 1)) := by
    simp only [BinOp.apply, low_W64, ext_W64]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_add, hx, lit_toNat (by omega), lit_toNat (by omega)]
    congr 1
    omega
  rw [e, hy]
  constructor
  · intro h
    have h1 := congrArg BitVec.toNat ((BitVec.add_right_inj b).mp h)
    rw [lit_toNat (by omega), lit_toNat (by omega)] at h1
    omega
  · intro h
    rw [h]

section
variable [XHost] [AllocModel] {k : Nat} {m0 : MachineData} {P : (Nat → BitVec 64) → MachineData → Prop}
  {g : Nat → BitVec 64} {st st' : MachineState}

/-- **A walk writing the destination's slot** (region 2, 8 bytes at slot `sl`) keeps `PB`, the source's words and the
destination's words before the slot. -/
theorem pb_slot {A : Cut2H} (hA : At2H k m0 176 (allocO m0 176 120) A P g st) (hc : A.heap = hpP)
    (h0 : A.rs[0]? = some (17, 184)) (hh0 : isH A 0 = false) (h2 : A.rs[2]? = some (46, 8)) {S : SState}
    (hm : Match (A.envAt k g st.data) S st'.data) (hlim : writesWithin S [(2, 0, 8)] = true)
    (hfit : fits A.toCut [(2, 0, 8)] = true) (hpb : PB m0 g st.data) {sl : Nat} (hsl : sl < nOf m0)
    (h46 : (g 46).toNat = (g 26).toNat + 8 * sl) {g' : Nat → BitVec 64} (he : ∀ j, 25 ≤ j → j ≤ 31 → g' j = g j) :
    PB m0 g' st'.data ∧
      (∀ (l : List Nat) (t : Nat), t ≤ nOf m0 → Words st.data (g 25) l t → Words st'.data (g 25) l t) ∧
      (∀ (l : List Nat) (t : Nat), t ≤ sl → Words st.data (g 26) l t → Words st'.data (g 26) l t) := by
  have hG := geo hA hc h0 hh0 (by have := hpb.n2; omega) hpb.nlt
  have hb2 : (A.regions g)[2]? = some (g 46, 8) := by rw [Cut.regions_get, h2]; rfl
  have hreg : ∀ q ∈ [((2 : Nat), (0 : Nat), (8 : Nat))], ∀ (b : BitVec 64) (nr : Nat),
      (A.regions g)[q.1]? = some (b, nr) → b = g 46 ∧ nr = 8 ∧ q = (2, 0, 8) := by
    intro q hq b nr hb
    obtain rfl := List.mem_singleton.mp hq
    rw [hb2, Option.some.injEq, Prod.mk.injEq] at hb
    exact ⟨hb.1.symm, hb.2.symm, rfl⟩
  have hs := hG.ns
  have ht := hG.nt
  have hst := hG.st
  have htc := hG.tc
  obtain ⟨hk, hbs, hcl⟩ := pb_keep hA hm hlim hfit hG.nc (fun q hq b nr hb => by
    obtain ⟨rfl, rfl, -⟩ := hreg q hq b nr hb
    unfold Apart
    omega) hpb.bs hpb.keep hpb.cl
  have hlv := hA.live_leaf (reg_memO m0 176 120) hm hlim hfit
  refine ⟨pb_of hpb he hk hbs ⟨(hlv _).trans hpb.bd.lv, hpb.bd.nz, hpb.bd.born⟩ hcl, fun l t ht' hw => ?_,
    fun l t ht' hw => ?_⟩
  · refine words_keep hA hm hlim (by omega) (fun q hq b nr hb s hs' => ?_) hw
    obtain ⟨rfl, rfl, rfl⟩ := hreg q hq b nr hb
    dsimp only
    omega
  · refine words_keep hA hm hlim (by omega) (fun q hq b nr hb s hs' => ?_) hw
    obtain ⟨rfl, rfl, rfl⟩ := hreg q hq b nr hb
    dsimp only
    omega

end

end

end X86.Pilot.CovPass
