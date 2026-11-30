module

public import X86.Pilot.CovCmpKit
public import X86.Pilot.CovDedupWalks

/-!
# `coverage::sorted_firsts`: the dedup's common facts

- `H_D`, `geoD`: the dedup's heap (the order, the claims, `out`) and the frame, apart, none wrapping.
- `db_keep`: a walk writing nothing, or only an element region of the order, keeps `DB` and the order's other words.
- `sorted_facts`: the sorted order's entries, distinct, below `n`.
-/

namespace X86.Pilot.CovPass

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.Cov X86.Pilot.CovFill
open X86.Pilot.CovDedup

@[expose] public section

/-- The dedup's ranges and the frame. -/
structure GeoD (m0 : MachineData) (g : Nat → BitVec 64) : Prop where
  ns : (g 18).toNat + nOf m0 * 8 ≤ 2 ^ 64
  nc : (clOf m0).toNat + 64 * nOf m0 ≤ 2 ^ 64
  sc : (g 18).toNat + nOf m0 * 8 ≤ (clOf m0).toNat ∨ (clOf m0).toNat + 64 * nOf m0 ≤ (g 18).toNat
  fs : (g 17).toNat + 184 ≤ (g 18).toNat ∨ (g 18).toNat + nOf m0 * 8 ≤ (g 17).toNat

/-- The sorted order's entries. -/
theorem sorted_facts (m0 : MachineData) : (sorted m0).length = nOf m0 ∧
    (∀ i, i < nOf m0 → (sorted m0).getD i 0 < nOf m0) ∧
    ∀ i j, i < nOf m0 → j < nOf m0 → i ≠ j → (sorted m0).getD i 0 ≠ (sorted m0).getD j 0 := by
  have hl := CovModel.orderByKey_length (leK m0) (nOf m0)
  have hnd := CovModel.orderByKey_nodup (leK m0) (nOf m0)
  refine ⟨hl, fun i hi => ?_, fun i j hi hj hij => ?_⟩
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by unfold sorted; omega), Option.getD_some]
    exact CovModel.orderByKey_lt _ _ (List.getElem_mem _)
  · unfold sorted at *
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    intro he
    exact hij ((hnd.getElem_inj).mp he)

section
variable [XHost] {k : Nat} {m0 : MachineData} {O : List (BitVec 64 × Nat)} {P : (Nat → BitVec 64) → MachineData → Prop}
  {g : Nat → BitVec 64} {st st' : MachineState}

/-- **The dedup's heap** at a cut. -/
theorem H_D {c : Cut2H} (hc : c.heap = hpD) {d : MachineData} (hf : Fixed m0 176 g) (hn : nOf m0 * 64 < 2 ^ 63) :
    c.H k g d = [(g 18, nOf m0 * 8), (clOf m0, 64 * nOf m0), (outOf m0, 24)] := by
  have hN : (g Reg64.rdx.idx).toNat = nOf m0 := by rw [hf.regs .rdx]; rfl
  unfold Cut2H.H
  rw [hc]
  show [((Sym.var 18).eval _, (n8S.eval _).toNat), ((Sym.var Reg64.rsi.idx).eval _, (n64S.eval _).toNat),
    ((Sym.var Reg64.rdi.idx).eval _, ((Sym.lit 24).eval _).toNat)] = _
  rw [n8S, n64S, ev_bin, ev_bin, ev_var, ev_var, ev_var, ev_var, ev_lit, ev_lit, ev_lit, vars_env,
    mul8_toNat (by omega), mul64_toNat (by omega), hN, hf.regs .rsi, hf.regs .rdi]
  rw [Nat.mul_comm (nOf m0) 64]
  rfl

/-- **The dedup's geometry**. -/
theorem geoD {c : Cut2H} (hA : At2H k m0 176 O c P g st) (hc : c.heap = hpD) (h0 : c.rs[0]? = some (17, 184))
    (hh0 : isH c 0 = false) (hn : 1 ≤ nOf m0) (hnl : nOf m0 * 64 < 2 ^ 63) : GeoD m0 g := by
  have hH := H_D (k := k) (d := st.data) hc hA.fixed hnl
  have hb0 : (c.regions g)[0]? = some (g 17, 184) := by rw [Cut.regions_get, h0]; rfl
  have nw : ∀ x ∈ c.H k g st.data, x.1.toNat + x.2 ≤ 2 ^ 64 := fun x hx => hA.hnw x hx
  have pr := hA.hpair
  have ho : ∀ x ∈ c.H k g st.data, SepH (g 17) 184 x.1 x.2 := fun x hx => hA.hout 0 _ _ hb0 hh0 x hx
  rw [hH] at nw pr ho
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    List.Pairwise.nil, and_true] at pr
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at nw ho
  exact ⟨nw.1, nw.2.1, sep_apart pr.1.1 (by omega) (by omega), sep_apart ho.1 (by decide) (by omega)⟩

end

end

end X86.Pilot.CovPass
