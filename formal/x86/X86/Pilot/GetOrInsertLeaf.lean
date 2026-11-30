module

public import X86.Pilot.GetOrInsertRet

/-!
# `cpu::hints::WordMap::get_or_insert`'s return leaves

`wE`'s two returns from the key's slot `jj`: empty, the entry put there and `len + 1` (`finIns`); full, its value
(`finFound`). Then `fin`: from `AtFin` through `slot` to the return.
-/

namespace X86.Pilot.GetOrInsert

open X86.Sym X86.Code.F.Get_or_insert_9a0e55ef X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.RustAllocKit
  X86.Pilot.GetOrInsertOk X86.Cfg
open X86.Pilot.WordMapSlot (stops probe hashOf)

@[expose] public section

section
variable [AllocModel]

/-- The old table's bytes miss the registry, the header and, in a rehash, the new block. -/
theorem oldMiss {m : MachineData} (hpre : Pre m) {Q : BitVec 64} {d : DataMem} (hb : Blk m d Q) (hg : grOf m)
    {i : Nat} (hi : i < 24 * nOf m) :
    ¬InRange base size (ptrW m + BitVec.ofNat 64 i) ∧ ¬InRange (selfOf m) 32 (ptrW m + BitVec.ofNat 64 i) ∧
      ¬InRange Q (24 * nnOf m) (ptrW m + BitVec.ofNat 64 i) := by
  have hn : nOf m ≠ 0 := by omega
  have T := hpre.tbl hn
  have tG := T.tG
  have th := T.th
  have tnw := T.nw
  have b0 := base_nw (self := ‹AllocModel›)
  have hnw := hpre.hNw
  obtain ⟨n2, -, n63, -⟩ := nnOf_ok hpre
  have hF := (hb.1 hg).1
  have hap := AllocZeroed.fresh_apart hF (by omega) T.map (by omega) T.nw
  have qnw := hF.1
  unfold Apart at tG th hap
  unfold NoWrap at tnw b0 hnw qnw
  have hpi : (ptrW m + BitVec.ofNat 64 i).toNat = (ptrW m).toNat + i := toNat_add_ofNat _ _ (by omega)
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [inRange_iff base_nw, hpi] at h; omega
  · rw [inRange_iff hpre.hNw, hpi] at h; omega
  · rw [inRange_iff hF.1, hpi] at h; omega

/-- The numbers a leaf needs. -/
structure NE (m : MachineData) (Q : BitVec 64) : Prop where
  geo : Geo m
  j : jj m < nnOf m
  n2 : 2 ≤ nnOf m
  n63 : 24 * nnOf m < 2 ^ 63
  qnw : Q.toNat + 24 * nnOf m ≤ 2 ^ 64
  hnw : (selfOf m).toNat + 32 ≤ 2 ^ 64
  qh : Q.toNat + 24 * nnOf m ≤ (selfOf m).toNat ∨ (selfOf m).toNat + 32 ≤ Q.toNat
  qj : (Q + BitVec.ofNat 64 (24 * jj m)).toNat = Q.toNat + 24 * jj m

theorem AtFin.ne {m : MachineData} (hpre : Pre m) {Q : BitVec 64} {d : MachineData} (hA : AtFin m Q d) : NE m Q := by
  have hj := jj_lt hpre
  obtain ⟨n2, -, n63, -⟩ := nnOf_ok hpre
  have qnw := hA.nw
  have qh := hA.qh
  have hnw := hpre.hNw
  unfold NoWrap at qnw hnw
  unfold Apart at qh
  exact ⟨hpre.geo, hj, n2, n63, qnw, hnw, qh, toNat_add_ofNat _ _ (by omega)⟩

/-- A slot other than `jj` misses the key's slot and the header. -/
theorem slotMiss {m : MachineData} {Q : BitVec 64} (N : NE m Q) {i : Nat} (hi : i < nnOf m) (hij : i ≠ jj m)
    {b : Nat} (hb : b < 24) (q : BitVec 64) (hq : q = Q + BitVec.ofNat 64 (24 * i + b)) :
    ¬(((Q + BitVec.ofNat 64 (24 * jj m)).toNat ≤ q.toNat ∧
        q.toNat < (Q + BitVec.ofNat 64 (24 * jj m)).toNat + 20) ∨
      ((selfOf m).toNat + 24 ≤ q.toNat ∧ q.toNat < (selfOf m).toNat + 32)) := by
  have qnw := N.qnw
  have qh := N.qh
  have qj := N.qj
  have hq' : q.toNat = Q.toNat + 24 * i + b := by rw [hq, toNat_add_ofNat _ _ (by omega)]; omega
  rw [hq', qj]
  omega

end

end

end X86.Pilot.GetOrInsert
