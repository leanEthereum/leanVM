module

public import X86.Auto.FRFam

/-!
# `fold_reduce` for `find_first`: the entry's inputs seen from `map_collect`'s memory

`Chain`: the pointer chain of the captures read over another memory `dm` is the entry's, when `dm` agrees with the
entry on the inputs (`chain_of`). So the wrapper's read-only ranges (`ro_eq`) and its items (`RP_iff`) are the
entry's.
-/

namespace X86.Auto.FR

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.DispatchKit X86.Pilot.FoldReduce
open X86.Pilot.KeccakF (rcL rcBytes tbl lanesAt)
open X86.Pilot.PermuteAvx2 (m0L m1L maskBytes)

@[expose] public section

section
variable [XHostV] [AllocModel]

/-- The pointer chain of the captures over `dm` is `m0`'s. -/
structure Chain (m0 : MachineData) (dm : DataMem) : Prop where
  bc : word dm (pE m0) = bcE m0
  wP : word dm (pE m0 + BitVec.ofNat 64 8) = wPE m0
  w : word dm (wPE m0) = wE m0
  tpl : word dm (bcE m0) = tplE m0
  lP : word dm (bcE m0 + BitVec.ofNat 64 8) = lanePE m0
  lane : word dm (lanePE m0) = laneE m0
  fP : word dm (bcE m0 + BitVec.ofNat 64 16) = fromPE m0
  frm : word dm (fromPE m0) = fromE m0
  bP : word dm (bcE m0 + BitVec.ofNat 64 24) = bitsPE m0
  bits : wordN dm (bitsPE m0) 1 = wordN m0.dmem (bitsPE m0) 1
  lanes : lanesAt dm (tplE m0) = lanesAt m0.dmem (tplE m0)

/-- A word of an input over `dm` is the entry's. -/
theorem wag {D : Nat} {m0 : MachineData} {dm : DataMem} (h : Pre D m0)
    (ag : ∀ x ∈ insE m0, ∀ q, InRange x.1 x.2 q → dm.get? q = m0.dmem.get? q) {a : BitVec 64} {n : Nat}
    (hx : (a, n) ∈ insE m0) {o : Nat} (ho : o + 8 ≤ n) :
    word dm (a + BitVec.ofNat 64 o) = word m0.dmem (a + BitVec.ofNat 64 o) :=
  word_of_agree (h.ins _ hx).2.1 ho (ag _ hx)

theorem wag0 {D : Nat} {m0 : MachineData} {dm : DataMem} (h : Pre D m0)
    (ag : ∀ x ∈ insE m0, ∀ q, InRange x.1 x.2 q → dm.get? q = m0.dmem.get? q) {a : BitVec 64} {n : Nat}
    (hx : (a, n) ∈ insE m0) (ho : 8 ≤ n) : word dm a = word m0.dmem a :=
  wd0 (h.ins _ hx).2.1 ho (ag _ hx)

omit [AllocModel] in
theorem pI {m0 : MachineData} : (pE m0, 16) ∈ insE m0 := mem_caps (by simp [capsE])
omit [AllocModel] in
theorem bI {m0 : MachineData} : (bcE m0, 32) ∈ insE m0 := mem_caps (by simp [capsE])
omit [AllocModel] in
theorem wI {m0 : MachineData} : (wPE m0, 8) ∈ insE m0 := mem_caps (by simp [capsE])
omit [AllocModel] in
theorem lI {m0 : MachineData} : (lanePE m0, 8) ∈ insE m0 := mem_caps (by simp [capsE])
omit [AllocModel] in
theorem fI {m0 : MachineData} : (fromPE m0, 8) ∈ insE m0 := mem_caps (by simp [capsE])
omit [AllocModel] in
theorem tI {m0 : MachineData} : (tplE m0, 200) ∈ insE m0 := by simp [insE]
omit [AllocModel] in
theorem bitI {m0 : MachineData} : (bitsPE m0, 1) ∈ insE m0 := mem_caps (by simp [capsE])

/-- **The chain from the inputs' bytes**: `dm` agrees with `m0` on the entry's inputs. -/
theorem chain_of {D : Nat} {m0 : MachineData} {dm : DataMem} (h : Pre D m0)
    (ag : ∀ x ∈ insE m0, ∀ q, InRange x.1 x.2 q → dm.get? q = m0.dmem.get? q) : Chain m0 dm :=
  ⟨wag0 h ag pI (by decide), wag h ag pI (o := 8) (by decide), wag0 h ag wI (by decide), wag0 h ag bI (by decide),
    wag h ag bI (o := 8) (by decide), wag0 h ag lI (by decide), wag h ag bI (o := 16) (by decide),
    wag0 h ag fI (by decide), wag h ag bI (o := 24) (by decide),
    wordN_congr fun i hi => ag _ bitI _ (DispatchKit.inRange_self (h.ins _ bitI).2.1 hi),
    GrindTask.lanesAt_congr fun j hj => wag h ag tI (o := 8 * j) (by omega)⟩

omit [AllocModel] in
/-- The inputs over `dm` are the entry's. -/
theorem Chain.ins {m0 : MachineData} {dm : DataMem} (c : Chain m0 dm) : insP dm (pE m0) = insE m0 := by
  unfold insP capsP insE capsE
  rw [c.bc, c.wP, c.tpl, c.lP, c.fP, c.bP]

omit [XHostV] [AllocModel] in
/-- The predicate over `dm` is the entry's. -/
theorem Chain.pred {m0 : MachineData} {dm : DataMem} (c : Chain m0 dm) : predP dm (pE m0) = predE m0 := by
  funext i
  unfold predP predE predV
  rw [c.bc, c.wP, c.w, c.tpl, c.lP, c.lane, c.fP, c.frm, c.bP, c.bits, c.lanes]
  rfl

end

end

end X86.Auto.FR
