module

public import X86.Auto.FRFam2

/-!
# `fold_reduce` for `find_first`: the facts at `dispatch`'s entry

`AtD`: `dispatch`'s entry `d` under `map_collect`'s entry `m` under `fold_reduce`'s entry `m0`. The ranges of `roP m`
are as at `m` at `d` (`ROk.same`), and as at `m0` when they are the entry's inputs. The closure's words at `d` are
the frame's slots' addresses (`V`).
-/

namespace X86.Auto.FR

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.DispatchKit X86.Pilot.FoldReduce
open X86.Pilot.KeccakF (rcL rcBytes tbl lanesAt)
open X86.Pilot.PermuteAvx2 (m0L m1L maskBytes)

@[expose] public section

/-- `map_collect`'s window parameter: `D - 48` for `dispatch`, the task's 2928. -/
abbrev winC (D : Nat) : Nat := D - 48 + 2928

/-- The frame's ranges the tasks read. -/
def frR (m0 : MachineData) : List (BitVec 64 × Nat) :=
  [(B0 m0 + BitVec.ofNat 64 64, 32), (B0 m0 + BitVec.ofNat 64 16, 8), (B0 m0 + BitVec.ofNat 64 32, 8),
    (B0 m0 + BitVec.ofNat 64 24, 8)]

section
variable [XHostV] [AllocModel]

/-- **`dispatch`'s entry** `d`, `G` its buffer, under `map_collect`'s entry `m` of `fold_reduce`'s `m0`. -/
structure AtD (D : Nat) (m0 m d : MachineData) (G : BitVec 64) : Prop where
  h : FoldReduce.Pre D m0
  d192 : 192 ≤ D
  hL : Lk D m0 m
  hW : MCWin 80 (winC D) m
  hr : ROk 80 (winC D) m (roP m)
  hS : SD (Q 2928) 80 (winC D) m d G

variable {D : Nat} {m0 m d : MachineData} {G : BitVec 64}

theorem AtD.agM (a : AtD D m0 m d G) : ∀ x ∈ insE m0, ∀ q, InRange x.1 x.2 q → m.dmem.get? q = m0.dmem.get? q :=
  fun _ hx => keepIn a.h a.hL.f hx

omit [XHostV] in
theorem Lk.nInEq (hL : Lk D m0 m) (h : FoldReduce.Nums D m0) : nIn m = nb m0 := by
  unfold nIn
  rw [hL.rsi, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := h.nb128; omega)]

theorem AtD.roEq (a : AtD D m0 m d G) : roP m = frR m0 ++ insE m0 := by
  have hc := chain_of a.h a.agM
  have e : word m.dmem (rspOf m + BitVec.ofNat 64 24) = pE m0 := by rw [a.hL.rsp]; exact a.hL.w24
  unfold roP frR
  rw [e, a.hL.rsp, a.hL.rdx, hc.ins]

theorem AtD.mem (a : AtD D m0 m d G) {x : BitVec 64 × Nat} (hx : x ∈ frR m0 ++ insE m0) : x ∈ roP m := by
  rw [a.roEq]; exact hx

theorem AtD.agD (a : AtD D m0 m d G) {x : BitVec 64 × Nat} (hx : x ∈ frR m0 ++ insE m0) :
    ∀ q, InRange x.1 x.2 q → d.dmem.get? q = m.dmem.get? q :=
  fun _ hq => ROk.same a.hW a.hr a.hS.ent (a.mem hx) hq

theorem AtD.agE (a : AtD D m0 m d G) {x : BitVec 64 × Nat} (hx : x ∈ insE m0) :
    ∀ q, InRange x.1 x.2 q → d.dmem.get? q = m0.dmem.get? q :=
  fun q hq => (a.agD (List.mem_append_right _ hx) q hq).trans (a.agM x hx q hq)

end

end

end X86.Auto.FR
