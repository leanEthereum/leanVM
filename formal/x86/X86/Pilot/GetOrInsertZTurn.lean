module

public import X86.Pilot.GetOrInsertZero

/-!
# `cpu::hints::WordMap::get_or_insert`'s zeroing loop, a turn

`wZ` from `ZH i`: slot `i`'s tag zeroed, then `ZH (i + 1)` or, after the last slot, the header written (`cap`, `ptr`,
`n` the new block's) and the rehash loop's head with no slot put back (`RC 0`).
-/

namespace X86.Pilot.GetOrInsert

open X86.Sym X86.Code.F.Get_or_insert_9a0e55ef X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.RustAllocKit
  X86.Pilot.GetOrInsertOk X86.Cfg

@[expose] public section

section
variable [AllocModel] [XHostV]

/-- A turn's environment: the frame, the header, slot `i`'s tag. -/
abbrev EZ (m : MachineData) (Q : BitVec 64) (i : Nat) (d : MachineData) : Env :=
  Env.ofMachine d [(G m, 176), (selfOf m, 32), (Q + BitVec.ofNat 64 (24 * i), 8)] (fun _ => 0) 0

omit [XHostV] in
/-- The header as at the entry, outside the rehash's writes. -/
theorem hdr_FZ {m : MachineData} (hpre : Pre m) {Q : BitVec 64} (N : NQ m Q) {d : DataMem}
    (hf : SameOutside m.dmem d (FZ m Q)) {o : Nat} (ho : o + 8 ≤ 32) :
    word d (selfOf m + BitVec.ofNat 64 o) = word m.dmem (selfOf m + BitVec.ofNat 64 o) :=
  hf.word fun b hb hx => by
    have g := N.geo
    have gw := g.w
    have hnw := N.hnw
    have qh := N.qh
    have hG := N.hG
    have hW := N.hW
    have qnw := N.qnw
    have bnw := N.bnw
    have ha : (selfOf m + BitVec.ofNat 64 o + BitVec.ofNat 64 b).toNat = (selfOf m).toNat + o + b := by
      rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)]
    rcases hx with hx | hx | hx
    · rw [inRange_iff (by omega), ha] at hx; omega
    · rw [inRange_iff (by omega), ha] at hx; omega
    · rw [inRange_iff (hpre.stk.wNw.mono (by omega)), ha] at hx; omega

theorem EZ_wf {k : Nat} {m : MachineData} (hpre : Pre m) {Q : BitVec 64} {i : Nat} {st : MachineState}
    (hZ : ZH k m Q i st) : (EZ m Q i st.data).WF := by
  have N := nq_of hpre hZ.fresh
  have g := N.geo
  have gg := g.g
  have gw := g.w
  have glo := g.lo
  have gtop := g.top
  have hi := hZ.lt
  have qnw := N.qnw
  have qW := N.qW
  have qh := N.qh
  have hW := N.hW
  have hnw := N.hnw
  have hqi : (Q + BitVec.ofNat 64 (24 * i)).toNat = Q.toNat + 24 * i := toNat_add_ofNat _ _ (by omega)
  have hk := hZ.cf.kept
  have m0 := (stk hpre hk (b := G m) (n := 176) (by omega) (by omega)).1
  have m1 := hpre.hMap.of_kept hk
  have m2 : Mapped st.data.dmem (Q + BitVec.ofNat 64 (24 * i)) 8 := hZ.fresh.2.2.1.shift (by omega)
  env_auto

theorem EZ_match {k : Nat} {m : MachineData} (hpre : Pre m) {Q : BitVec 64} {i : Nat} {st : MachineState}
    (hZ : ZH k m Q i st) : Match (EZ m Q i st.data) SZ st.data := by
  have g := hpre.geo
  have gg := g.g
  have glo := g.lo
  have gal := g.al
  match_auto using [SZ] [hZ.rsp, hZ.r14, hZ.rax]

end

end

end X86.Pilot.GetOrInsert
