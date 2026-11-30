module

public import X86.Pilot.CovDStep1

/-!
# `coverage::sorted_firsts`: the dedup's model steps and the edge to the exit

- `take_words`, `take_getD`, `take_succ`: the kept prefix of phase one as the order's words.
- `toExit`: a leaf at the exit's cut with `out` (ghost 21) the entry's RDI.
-/

namespace X86.Pilot.CovPass

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.Cov X86.Pilot.CovFill X86.Pilot.CovDedup
open X86.Code.F.Coverage_sorted_firsts (code jumps)

@[expose] public section

theorem take_getD {l : List Nat} {r s : Nat} (hs : s < r) : (l.take r).getD s 0 = l.getD s 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hs]

theorem take_words {d : MachineData} {p : BitVec 64} {l : List Nat} {r t : Nat} (ht : t ≤ r) (h : Words d p l t) :
    Words d p (l.take r) t := fun s hs => by rw [take_getD (by omega)]; exact h s hs

theorem take_succ {l : List Nat} {r : Nat} (hr : r < l.length) : l.take r ++ [l.getD r 0] = l.take (r + 1) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr, Option.getD_some, List.take_add_one,
    List.getElem?_eq_getElem hr]
  rfl

theorem take_len {l : List Nat} {r : Nat} (hr : r ≤ l.length) : (l.take r).length = r := by
  rw [List.length_take]
  omega

section
variable [XHost] [AllocModel] {k : Nat} {m0 : MachineData} {P : (Nat → BitVec 64) → MachineData → Prop}
  {g : Nat → BitVec 64} {st : MachineState}

/-- **A leaf at the exit's cut**. -/
theorem toExit {A : Cut2H} {S : SState} (hA : At2H k m0 176 (allocO m0 176 120) A P g st) (hc : A.heap = hpD)
    (hn : nOf m0 * 64 < 2 ^ 63) {st1 : MachineState} (hm : Match (A.envAt k g st.data) S st1.data)
    (hpc : st1.pc = Host.addrOf (k + 238)) {lim : List (Nat × Nat × Nat)} (hok : edgeOk2H σX A c238 1 S lim = true)
    (hal : c238.aliases.all (aliasOk (infer σX [] A.toCut c238.toCut S) [] A.toCut c238.toCut) = true)
    (h21 : (infer σX [] A.toCut c238.toCut S).lookup 21 = some (.var Reg64.rdi.idx))
    (hP : P238 m0 (At2H.g' σX A c238 S (A.envAt k g st.data)) st1.data) :
    At2H k m0 176 (allocO m0 176 120) c238 (P238 m0) (At2H.g' σX A c238 S (A.envAt k g st.data)) st1 := by
  have hH := H_D (k := k) (d := st.data) hc hA.fixed hn
  have e21 : At2H.g' σX A c238 S (A.envAt k g st.data) 21 = outOf m0 :=
    (At2H.g'_eq h21).trans (hA.fixed.regs .rdi)
  refine hA.next (B := c238) (P' := P238 m0) (p := 1) hm hpc hok (fun q hq b n hb => ?_) (pw_one (by decide))
    (At2H.aliases_of hal) hP
  simp only [c238, List.mem_singleton] at hq
  subst hq
  rw [show (c238.regions (At2H.g' σX A c238 S (A.envAt k g st.data)))[1]? =
    some (At2H.g' σX A c238 S (A.envAt k g st.data) 21, 24) from rfl, Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  refine ⟨(outOf m0, 24), by rw [hH]; rfl, ?_⟩
  unfold Within
  rw [e21]
  exact ⟨Nat.le_refl _, Nat.le_refl _⟩

end

end

end X86.Pilot.CovPass
