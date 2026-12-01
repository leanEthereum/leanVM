module

public import X86.Pilot.NewCall0XKit9
public import X86.Pilot.NewCall0SCuts2

/-!
# `__aggregate_with`'s witness task (`New_call`): `digit_hints`' vector over a layer's digits

`digS_of`: the vector `digit_hints(digits, 3)` returns over the 64 digits at `cwOf` (one byte each, `DgAt`) holds
`digS`.
-/

namespace X86.Pilot.NewCall0SKit17

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.ADCallees X86.Pilot.NewCall0Model
  X86.Pilot.NewCall0XModel X86.Pilot.NewCall0XCuts X86.Pilot.NewCall0XKit X86.Pilot.NewCall0XKit8
  X86.Pilot.NewCall0SModel X86.Pilot.NewCall0SCuts X86.Pilot.PushLoopKit

@[expose] public section

theorem dgt_lt (e : List UInt8) (i : Nat) : dgt e i < 4 := Nat.mod_lt _ (by decide)

/-- **`digit_hints`' vector** over the 64 digits in groups of 3 holds `digS`. -/
theorem digS_of [XHostV] {mc : MachineData} {d' : DataMem} {v : BitVec 64} {e : List UInt8} {dm : DataMem}
    (hc : DgAt mc.dmem (DigH.cwOf mc) e) (hl : DigH.lenOf mc = 64) (hs : DigH.szOf mc = 3)
    (hg : ∀ y, DigH.gpE mc.dmem y = DigH.gpE dm y)
    (he : elems d' (ptrAt d' v) 2 (lenAt d' v) = DigH.pre mc (DigH.nG mc)) :
    lenAt d' v = 22 ∧ vecV d' v = digS dm e := by
  have hn : DigH.nG mc = 22 := by unfold DigH.nG; rw [hl, hs]
  rw [hn] at he
  have hlen : lenAt d' v = 22 := by
    have := congrArg List.length he
    rwa [STPush.elems_len, DigH.pre, List.length_map, List.length_range] at this
  refine ⟨hlen, ?_⟩
  rw [hlen] at he
  unfold vecV
  rw [hlen, elV_of (lo := fun t => DigH.gpE mc.dmem (BitVec.ofNat 64 (DigH.idx mc t))) fun t ht => by
    have := congrArg (·[t]?) he
    simp only [elems, DigH.pre, List.getElem?_map, List.getElem?_range ht, Option.map_some,
      Option.some.injEq] at this
    exact this]
  unfold digS
  refine List.map_congr_left fun g hg' => ?_
  have hg22 := List.mem_range.mp hg'
  unfold cnt
  rw [hg]
  congr 3
  have hgl : DigH.gl mc g = min 3 (64 - 3 * g) := by unfold DigH.gl; rw [hl, hs, Nat.mul_comm]
  unfold DigH.idx
  rw [hgl]
  have hd := digN_eq (d := mc.dmem) (p := DigH.gs mc g) (n := min 3 (64 - 3 * g))
    (f := fun j => dgt e (3 * g + j)) (by omega) (fun j hj => by
      have := hc (3 * g + j) (by omega)
      unfold DigH.gs
      rw [hs, BitVec.add_assoc, ← BitVec.ofNat_add, show g * 3 + j = 3 * g + j by omega, this, Option.getD_some,
        UInt8.toNat_ofNat']
      exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (dgt_lt e _) (by decide)))
    (fun j _ => dgt_lt e _) _ (Nat.le_refl _)
  rw [hd.1]
  simp only [Nat.sub_self, Nat.zero_add]

end

end X86.Pilot.NewCall0SKit17
