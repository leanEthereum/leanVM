module

public import X86.Pilot.ADGrind15
public import X86.Pilot.ADWalks
public import X86.Code.F.Deferred_aggregate_deferred_claims_4926358f
public import X86.Sym

/-!
# `aggregate_deferred_claims`'s low weights: the kit

Extra blocks of `Heap` were not data memory at the entry (`ex_none`); a fresh block joins the extra blocks at their
head (`heap_cons`) and leaves them when freed (`heap_free`); what every cut keeps through a callee that may free a
block that was not data memory at the entry (`body_gen`); the low weights after a claim (`lw_succ`).
-/

namespace X86.Pilot.ADLow

open X86 X86.Model X86.Model.Keccak X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit
open X86.Pilot.MallocKit X86.Pilot.ADModel X86.Pilot.ADCallees X86.Pilot.ADDefs X86.Pilot.ADCuts X86.Pilot.ADKit
open X86.Pilot.ADKit2 X86.Pilot.ADCallPre X86.Pilot.ADEntry X86.Pilot.ADChild X86.Pilot.ADGrind
open X86.Pilot.SampleVecModel

@[expose] public section

/-! ## The model -/

theorem elV_take (d : DataMem) (p : BitVec 64) {n k : Nat} (h : k ≤ n) : (elV d p n).take k = elV d p k := by
  unfold elV
  rw [← List.map_take, List.take_range, Nat.min_eq_left h]

theorem elV_get {d : DataMem} {p : BitVec 64} {n t : Nat} (ht : t < n) :
    (elV d p n).getD t 0 = word128 d (p + BitVec.ofNat 64 (16 * t)) := by
  simp [elV, ht]

theorem vecV_get {d : DataMem} {v : BitVec 64} {t : Nat} (ht : t < lenAt d v) :
    (vecV d v).getD t 0 = word128 d (ptrAt d v + BitVec.ofNat 64 (16 * t)) := elV_get ht

theorem gd {l : List V} {j : Nat} (h : j < l.length) : l[j] = l.getD j 0 := by
  simp [List.getD_eq_getElem?_getD, h]

/-- **The low weights after claim `i`**: block `i` of the vector `0 + a * e[t]`, the rest as before. -/
theorem lw_succ (g : V) (I : In) (lam : V) {i : Nat} {d d' : DataMem} {v : BitVec 64}
    (hL : lenAt d v = I.sums.length) (h : vecV d v = lowWTo g I lam i)
    (hp : ptrAt d' v = ptrAt d v) (hl : lenAt d' v = lenAt d v)
    (hin : ∀ t < blk, word128 d' (ptrAt d v + BitVec.ofNat 64 (16 * (blk * i + t))) =
      word128 d (ptrAt d v + BitVec.ofNat 64 (16 * (blk * i + t))) ^^^
        mulF128 g (FieldPowers.powF g lam i) ((eqT g ((I.pt i).take 10)).getD t 0))
    (hout : ∀ j < I.sums.length, j / blk ≠ i →
      word128 d' (ptrAt d v + BitVec.ofNat 64 (16 * j)) = word128 d (ptrAt d v + BitVec.ofNat 64 (16 * j))) :
    vecV d' v = lowWTo g I lam (i + 1) := by
  have hj : ∀ j < I.sums.length, word128 d (ptrAt d v + BitVec.ofNat 64 (16 * j)) = (lowWTo g I lam i).getD j 0 :=
    fun j hj => by rw [← h, vecV_get (by omega)]
  apply List.ext_getElem
  · simp [vecV, elV, lowWTo, hl, hL]
  · intro j h1 h2
    have hjL : j < I.sums.length := by simpa [lowWTo] using h2
    rw [gd h1, gd h2, vecV_get (by rw [hl, hL]; exact hjL), hp]
    by_cases hq : j / blk = i
    · have e : j = blk * i + j % blk := by rw [← hq]; exact (Nat.div_add_mod j blk).symm
      have ht : j % blk < blk := Nat.mod_lt _ (by decide)
      rw [e, hin _ ht, ← e, hj j hjL]
      simp [lowWTo, hjL, hq]
    · rw [hout j hjL hq, hj j hjL]
      have : j / blk < i + 1 ↔ j / blk < i := by omega
      simp [lowWTo, hjL, this]

section
variable [XHostV] [AllocModel] {K Kc D : Nat} {m : MachineData}

/-! ## Extra blocks -/

/-- `sums`' header words at a cut, as at the entry. -/
theorem sums_word (hpre : Pre K Kc m) {d : DataMem} (h : SumsAt m d) {o : Nat} (ho : o ≤ 16) :
    word d (sv m + BitVec.ofNat 64 o) = word m.dmem (sv m + BitVec.ofNat 64 o) := by
  have hvn := hpre.sNw
  unfold NoWrap at hvn
  exact word_congr fun i hi => h _ (.inl (by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; unfold InRange
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]; omega))

theorem sums_blk (hpre : Pre K Kc m) {d : DataMem} (h : SumsAt m d) : blkR d (sv m) 16 = sBlk m := by
  have h0 := sums_word hpre h (o := 0) (by decide)
  rw [BitVec.add_zero] at h0
  unfold sBlk blkR blkAt capAt ptrAt
  rw [h0, sums_word hpre h (o := 8) (by decide)]

/-- **An extra block was not data memory at the entry.** -/
theorem ex_none (hpre : Pre K Kc m) {d : DataMem} {hs : List (BitVec 64)} {ex : List (BitVec 64 × Nat)}
    (hH : Heap K m d hs ex) (hsv : sv m ∈ hs) (hsm : SumsAt m d) {x : BitVec 64 × Nat} (hx : x ∈ ex)
    (hxn : NoWrap x.1 x.2) {i : Nat} (hi : i < x.2) : m.dmem.get? (x.1 + BitVec.ofNat 64 i) = none := by
  refine hH.new x (List.mem_append_right _ hx) i hi fun hin => ?_
  have h0 : (sBlk m).2 ≠ 0 := fun e => by unfold InRange at hin; rw [e] at hin; omega
  have hsep := (List.pairwise_append.mp (List.pairwise_append.mp hH.sep).1).2.2
    (blkR d (sv m) 16) (List.mem_map_of_mem hsv) x hx
  rw [sums_blk hpre hsm] at hsep
  have ha := hsep h0 (by omega)
  exact not_inRange_of_apart ha.symm hxn (wr_nw hpre (sBlk m) (by simp [wrL])) hi hin

end

end

end X86.Pilot.ADLow
