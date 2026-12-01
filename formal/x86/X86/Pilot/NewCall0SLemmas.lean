module

public import X86.Pilot.NewCall0SCuts2

/-!
# `__aggregate_with`'s witness task (`New_call`): the layers' model steps

`stL_succ`: the state before layer `l + 1` is layer `l`'s on the state before it. Under a codeword the next layer
signs the root and starts from the siblings' streams (`stL_next`); after the last layer the streams are the hints
(`lsHs_some`); a counter whose digest is no codeword ends in `InvalidSignature` (`lsHs_none`).
-/

namespace X86.Pilot.NewCall0SLemmas

open X86 X86.Sym X86.Pilot.ADCallees X86.Pilot.NewCall0XModel X86.Pilot.NewCall0SModel X86.Pilot.NewCall0SCuts

@[expose] public section

variable [XHostV]

theorem stL_succ (d : DataMem) (T : BitVec 64) (l : Nat) : stL d T (l + 1) = layS d T l (stL d T l) := by
  simp only [stL, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem hsOf_zero (m : MachineData) (i : Nat) : hsOf m i 0 = hsF m.dmem (sT m i) 24 := by
  simp only [hsOf, stL, List.range_zero, List.foldl_nil, Option.getD_some]

theorem sgOf_zero (m : MachineData) (i : Nat) : sgOf m i 0 = fkey m.dmem (sT m i) := by
  simp only [sgOf, stL, List.range_zero, List.foldl_nil, Option.getD_some]

theorem stL_zero_ne (m : MachineData) (i : Nat) : stL m.dmem (sT m i) 0 ≠ none := by
  simp only [stL, List.range_zero, List.foldl_nil, ne_eq, reduceCtorEq, not_false_eq_true]

theorem hsC_zero (m : MachineData) (i l : Nat) :
    hsC m i l 0 = hsDig m.dmem (sT m i) l (enL m i l) 22 (hsOf m i l) := by
  simp only [hsC, hsCs, List.range_zero, List.foldl_nil]

omit [XHostV] in
theorem hsNode_zero (d : DataMem) (T : BitVec 64) (c : Nat) (hs : List Strm) : hsNode d T c 0 hs = hs := by
  simp only [hsNode, List.range_zero, List.foldl_nil]

omit [XHostV] in
theorem fcur_zero (d : DataMem) (T : BitVec 64) (c : Nat) : fcur d T c 0 = fleaf d T c := by
  simp only [fcur, List.range_zero, List.foldl_nil]

theorem stL_none {d : DataMem} {T : BitVec 64} {l : Nat} (h : stL d T l = none) : ∀ n, stL d T (l + n) = none
  | 0 => h
  | n + 1 => by rw [← Nat.add_assoc, stL_succ, stL_none h n]; rfl

theorem stL_eq {m : MachineData} {i l : Nat} (h : stL m.dmem (sT m i) l ≠ none) :
    stL m.dmem (sT m i) l = some (sgOf m i l, hsOf m i l) := by
  cases e : stL m.dmem (sT m i) l with
  | none => exact absurd e h
  | some p => simp only [sgOf, hsOf, e, Option.getD_some]

/-- **The next layer under a codeword**: it signs the root and starts from the siblings' streams. -/
theorem stL_next {m : MachineData} {i l : Nat} (h : stL m.dmem (sT m i) l ≠ none) (hc : dsum (enL m i l) = 128) :
    stL m.dmem (sT m i) (l + 1) = some (tcur m.dmem (sT m i) l (lfB m i l) (hL l), hsT m i l (hL l)) := by
  have hc' : dsum (encD m.dmem (sT m i) l (sgOf m i l)) = 128 := hc
  rw [stL_succ, stL_eq h]
  simp only [layS, hc', ite_true]
  rfl

theorem stL_next_ne {m : MachineData} {i l : Nat} (h : stL m.dmem (sT m i) l ≠ none)
    (hc : dsum (enL m i l) = 128) : stL m.dmem (sT m i) (l + 1) ≠ none := by
  rw [stL_next h hc]
  exact Option.some_ne_none _

theorem sgOf_next {m : MachineData} {i l : Nat} (h : stL m.dmem (sT m i) l ≠ none)
    (hc : dsum (enL m i l) = 128) : sgOf m i (l + 1) = tcur m.dmem (sT m i) l (lfB m i l) (hL l) := by
  simp only [sgOf, stL_next h hc, Option.getD_some]

theorem hsOf_next {m : MachineData} {i l : Nat} (h : stL m.dmem (sT m i) l ≠ none)
    (hc : dsum (enL m i l) = 128) : hsOf m i (l + 1) = hsT m i l (hL l) := by
  simp only [hsOf, stL_next h hc, Option.getD_some]

/-- **After the last layer**: the hints. -/
theorem lsHs_some {m : MachineData} {i : Nat} (h : stL m.dmem (sT m i) 2 ≠ none)
    (hc : dsum (enL m i 2) = 128) : lsHs m.dmem (sT m i) = some (hsT m i 2 (hL 2)) := by
  simp only [lsHs, show (3 : Nat) = 2 + 1 from rfl, stL_next h hc, Option.map_some]

/-- **A counter whose digest is no codeword**: `InvalidSignature`. -/
theorem lsHs_none {m : MachineData} {i l : Nat} (hl : l < 3) (h : stL m.dmem (sT m i) l ≠ none)
    (hc : dsum (enL m i l) ≠ 128) : lsHs m.dmem (sT m i) = none := by
  have h1 : stL m.dmem (sT m i) (l + 1) = none := by
    have hc' : ¬dsum (encD m.dmem (sT m i) l (sgOf m i l)) = 128 := hc
    rw [stL_succ, stL_eq h]
    simp only [layS, hc', ite_false]
  have h3 := stL_none h1 (3 - (l + 1))
  rw [show l + 1 + (3 - (l + 1)) = 3 by omega] at h3
  simp only [lsHs, h3, Option.map_none]

end

end X86.Pilot.NewCall0SLemmas
