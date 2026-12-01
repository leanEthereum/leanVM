module

public import X86.Pilot.NewCall0CBus

/-!
# `New_call`: the bus's depth

`szOf`: the layout's sizes once every check passed; its bus rows are `bsum 6` (`busRows_szOf`). The replay past the
root's OOD scalar is `replay_bus` then `tail` (`rpl_bus`); `replay_bus` fails at depth 64 (`bus_deep`), else is
`grind_check(grinding_bits(1 << depth))`, `skip_samples(17)`, `skip_scalars(2)`, then `busT` (`bus_eq`). The
prefix: `rp5` to `rp7`; a failed step fails the replay (`rpl_rp7`). `HB.keep8`: `HB` through writes that may also
reach frame 80 to 96.
-/

namespace X86.Pilot.NewCall0CCuts

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Model.Sponge X86.Pilot.NewCall0Model X86.Pilot.NewCall0CModel
  X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0XKit X86.Pilot.NewCall0CKit

@[expose] public section

/-- The layout's sizes once every check passed. -/
def szOf (m : MachineData) (i : Nat) : Sz :=
  ⟨annLo (cIn m i).z 0, Nat.log2 (cIn m i).bl - 4, slOf m i, (List.range 6).map (hsM (cIn m i).z)⟩

theorem busRows_szOf (m : MachineData) (i : Nat) : busRows (szOf m i) = bsum (cIn m i) 6 := by
  have e : ((pushB.zip ((List.range 6).map (hsM (cIn m i).z))).map fun p => p.1 * 2 ^ p.2).sum =
      ((List.range 6).map fun k => pushB.getD k 0 * 2 ^ hsM (cIn m i).z k).sum := rfl
  simp only [busRows, szOf, bsum]
  rw [e]
  omega

/-- `replay_bus` past `skip_scalars(2)`: the layers, `skip_scalars(5)`, the bytecode's sumcheck, `next_scalar`. -/
def busT (z : RVKc.Strm) (s : Sz) (x : WS) : Option (List E × WS) := do
  let (pt, x) ← layers z 64 (busDepth s) [] x
  let x ← skS z 5 x
  let (cs, x) ← rsc z 3 4 x
  let x ← ns z x
  some (pt.take s.lb ++ cs, x)

theorem bus_deep {z : RVKc.Strm} {s : Sz} {x : WS} (h : ¬busDepth s < 64) : bus z s x = none := by
  simp only [bus, h, not_false_eq_true, ↓reduceIte]

theorem bus_eq {z : RVKc.Strm} {s : Sz} {x : WS} (h : busDepth s < 64) :
    bus z s x = ((gr z (RVKc.grindingBits (2 ^ busDepth s)) x).bind fun x => skS z 2 (skip 17 x.1, x.2)).bind
      (busT z s) := by
  simp only [bus, h, not_true_eq_false, ↓reduceIte]
  cases gr z (RVKc.grindingBits (2 ^ busDepth s)) x with
  | none => rfl
  | some y => rfl

/-- The bus's prefix: `grind_check(grinding_bits(1 << depth))`, `skip_samples(17)`, `skip_scalars(2)`. -/
def rp5 (m : MachineData) (i : Nat) : Option WS :=
  (rp4 m i).bind (gr (cIn m i).z (RVKc.grindingBits (2 ^ busDepth (szOf m i))))
def rp6 (m : MachineData) (i : Nat) : Option WS := (rp5 m i).map fun x => (skip 17 x.1, x.2)
def rp7 (m : MachineData) (i : Nat) : Option WS := (rp6 m i).bind (skS (cIn m i).z 2)

theorem rp7_of5 {m : MachineData} {i : Nat} (h : rp5 m i = none) : rp7 m i = none := by
  simp only [rp7, rp6, h, Option.map_none, Option.bind_none]

section
variable [XHostV]

/-- What the replay does past the bus. -/
def rpT (m : MachineData) (i : Nat) (r : List E × WS) : Option Sm :=
  (tail (cIn m i) (szOf m i) (annLo (cIn m i).z 7) r.2).bind fun _ =>
    some ⟨annLo (cIn m i).z 0, (List.range 6).map fun k => annLo (cIn m i).z (k + 1), annLo (cIn m i).z 7, r.1⟩

/-- **The replay past the root's OOD scalar**: `replay_bus`, then `tail`. -/
theorem rpl_bus {m : MachineData} {i : Nat} (hL : 8 ≤ (cIn m i).z.L) (hz : ∀ k < 8, RVKc.c1 (cIn m i).z k = 0)
    (hr : 1 ≤ annLo (cIn m i).z 7 ∧ annLo (cIn m i).z 7 ≤ 4) (hp : (cIn m i).bl ≠ 0 ∧ 2 ^ Nat.log2 (cIn m i).bl =
      (cIn m i).bl)
    (hlm : 1 ≤ annLo (cIn m i).z 0 ∧ annLo (cIn m i).z 0 ≤ 30) (hck : ∀ k < 6, annLo (cIn m i).z (k + 1) ≤ 2 ^ 30)
    (hlb : 4 ≤ Nat.log2 (cIn m i).bl ∧ Nat.log2 (cIn m i).bl ≤ 34) (hsl : lc (wsum (cIn m i) 6) ≤ 30) {y : WS}
    (h : rp4 m i = some y) : rpl (cIn m i) (s0 m i) = (bus (cIn m i).z (szOf m i) y).bind (rpT m i) := by
  have e : nsN (cIn m i).z 8 (s0 m i, 0, 0) = some (rp0 m i) := nsN_absN _ _ 0 8 0 (by omega)
  have hz' : ∀ k ∈ List.range 8, RVKc.c1 (cIn m i).z k = 0 := fun k hk => hz k (List.mem_range.mp hk)
  have hn : 16 ≤ max 16 (lc (wsum (cIn m i) 6)) ∧ max 16 (lc (wsum (cIn m i) 6)) ≤ 30 := by omega
  unfold rpl
  rw [e]
  simp only [Option.bind_eq_bind, Option.bind_some, eq_true hz', eq_true hr, not_true_eq_false, ↓reduceIte,
    sizes_some hp hlm hck hlb, hn]
  unfold rp4 rp3 rp2 rp1 slOf at h
  revert h
  cases skS (cIn m i).z 2 (rp0 m i) with
  | none => intro h; cases h
  | some x1 =>
    simp only [Option.bind_some]
    cases gr (cIn m i).z 15 x1 with
    | none => intro h; cases h
    | some x2 =>
      simp only [Option.bind_some, Option.map_some]
      intro h
      rw [h]
      simp only [Option.bind_some, and_self, not_true_eq_false, ↓reduceIte]
      unfold rpT szOf slOf
      rfl

variable [AllocModel]

theorem HB.rplBus {m : MachineData} {i : Nat} {d0 : DataMem} {st : MachineState} (hs : HB m i d0 st) {y : WS}
    (h : rp4 m i = some y) : rpl (cIn m i) (s0 m i) = (bus (cIn m i).z (szOf m i) y).bind (rpT m i) :=
  rpl_bus hs.l8 hs.hi0 hs.rt hs.pw hs.lm hs.ck hs.lb hs.sl h

/-- **Depth 64**: the replay fails. -/
theorem HB.rpl_deep {m : MachineData} {i : Nat} {d0 : DataMem} {st : MachineState} (hs : HB m i d0 st) {y : WS}
    (h : rp4 m i = some y) (hd : ¬busDepth (szOf m i) < 64) : rpl (cIn m i) (s0 m i) = none := by
  rw [hs.rplBus h, bus_deep hd]
  rfl

/-- **The replay past the bus's prefix**. -/
theorem HB.rpl7 {m : MachineData} {i : Nat} {d0 : DataMem} {st : MachineState} (hs : HB m i d0 st) {y : WS}
    (h : rp4 m i = some y) (hd : busDepth (szOf m i) < 64) :
    rpl (cIn m i) (s0 m i) = (rp7 m i).bind fun x => (busT (cIn m i).z (szOf m i) x).bind (rpT m i) := by
  rw [hs.rplBus h, bus_eq hd]
  simp only [rp7, rp6, rp5, h, Option.bind_some]
  cases gr (cIn m i).z (RVKc.grindingBits (2 ^ busDepth (szOf m i))) y with
  | none => rfl
  | some y5 =>
    simp only [Option.bind_some, Option.map_some]
    cases skS (cIn m i).z 2 (skip 17 y5.1, y5.2) with
    | none => rfl
    | some y7 =>
      simp only [Option.bind_some]

/-- **A failed bus prefix fails the replay**. -/
theorem HB.rpl7_none {m : MachineData} {i : Nat} {d0 : DataMem} {st : MachineState} (hs : HB m i d0 st) {y : WS}
    (h : rp4 m i = some y) (hd : busDepth (szOf m i) < 64) (hn : rp7 m i = none) :
    rpl (cIn m i) (s0 m i) = none := by
  rw [hs.rpl7 h hd, hn]
  rfl

end

end

end X86.Pilot.NewCall0CCuts
