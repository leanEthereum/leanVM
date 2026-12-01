module

public import X86.Pilot.CovDStep210

/-!
# `coverage::sorted_firsts`: phase two's comparison

`step228`: byte `t` of claims `order[c]` and the last kept. Equal: the next byte; after all 64 (`eq_all`)
`order[c]` dropped, the next `c` (210) or at `c + 1 = n` the kept list the result (238). Differing (`eq_diff`):
`order[a] := order[c]` kept, then the next `c` (210) or the result (238).
-/

namespace X86.Pilot.CovPass

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.Cov X86.Pilot.CovFill X86.Pilot.CovDedup


@[expose] public section

def σ228a : List (Nat × Sym) := [(55, ordAt (.bin .add .W64 (.var 60) (.lit 1))), (56, ordPrev)]
def σ228c : List (Nat × Sym) := [(47, .bin .add .W64 (.var 62) (.bin .add .W64 (.var 64) (.lit 1))),
  (48, .bin .add .W64 (.var 63) (.bin .add .W64 (.var 64) (.lit 1))), (55, ordAt (.var 54))]
def σ228d : List (Nat × Sym) := [(55, ordAt (.bin .add .W64 (.var 60) (.lit 1))),
  (56, .bin .add .W64 (ordAt (.bin .add .W64 (.var 54) (.lit 1))) (.lit 18446744073709551608))]

theorem getD_app_left {l1 l2 : List Nat} {i : Nat} (h : i < l1.length) : (l1 ++ l2).getD i 0 = l1.getD i 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_app_single {l : List Nat} {x : Nat} : (l ++ [x]).getD l.length 0 = x := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
  rfl

section
variable [XHostV] [AllocModel] {k : Nat} {m0 : MachineData} {P : (Nat → BitVec 64) → MachineData → Prop}
  {g : Nat → BitVec 64} {st : MachineState}

/-- The facts of phase two's comparison. -/
structure F228 (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) (K : List Nat) : Prop where
  db : DB m0 g d
  p2 : Ph2 m0 g d K
  t : (g 64).toNat < 64
  x : (g 61).toNat = (sorted m0).getD (g 60).toNat 0

omit [XHostV] [AllocModel] in
/-- The last kept one is below `n`, and differs from `order[c]`. -/
theorem last_facts {d : MachineData} {K : List Nat} (hk : Ph2 m0 g d K) :
    K.getD ((g 54).toNat - 1) 0 < nOf m0 ∧ (sorted m0).getD (g 60).toNat 0 ≠ K.getD ((g 54).toNat - 1) 0 := by
  obtain ⟨hsl, -, -⟩ := sorted_facts m0
  have hlast : K.getD ((g 54).toNat - 1) 0 ∈ (sorted m0).take (g 60).toNat := by
    apply hk.sub
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hk.len]; have := hk.a1; omega), Option.getD_some]
    exact List.getElem_mem _
  refine ⟨CovModel.orderByKey_lt _ _ (List.mem_of_mem_take hlast), fun he => ?_⟩
  exact getD_notin_take (CovModel.orderByKey_nodup (leK m0) (nOf m0)) (by have := hk.cn; unfold sorted at hsl; omega)
    (he ▸ hlast)

omit [XHostV] [AllocModel] in
theorem dd_move {m0 : MachineData} {K : List Nat} {a c : Nat} (hlen : K.length = a) (hc : c < (sorted m0).length)
    (hinv : CovModel.dedup (eqK m0) (sorted m0) = K ++ CovModel.dedupFrom (eqK m0) (K.getD (a - 1) 0)
      ((sorted m0).drop c)) (heq : eqK m0 (K.getD (a - 1) 0) ((sorted m0).getD c 0) = false) :
    CovModel.dedup (eqK m0) (sorted m0) = (K ++ [(sorted m0).getD c 0]) ++ CovModel.dedupFrom (eqK m0)
      ((K ++ [(sorted m0).getD c 0]).getD (a + 1 - 1) 0) ((sorted m0).drop (c + 1)) := by
  rw [hinv, CovModel.dedupFrom_step _ _ hc, heq, CovModel.iteF (by simp), Nat.add_sub_cancel, ← hlen, getD_app_single,
    List.append_assoc, List.singleton_append]

end

end

end X86.Pilot.CovPass
