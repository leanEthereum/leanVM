module

public import ProverAsm.Bus.X64.LayoutOf.DyingNext.Table

/-!
# `dying_next`: a leaf at a cut

`next_std`: `At2.next` between two of the function's cuts (no aliases, no bounds), the frame grown
by `covered`. `fresh_mk`: a cut's node region (4), new at the edge, is `count` bytes of a tree block
from `o`. `got18`: ghost 18 is `free`'s GOT slot.
-/

@[expose] public section

namespace ProverAsm.Bus.X64.LayoutOf.DyingNext

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutTables

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {fr : Front} {m0 : MachineData}
  {A B : Cut2} {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
  {st st' : MachineState}

/-- **A leaf at a cut** of the function: `B` has no aliases and no bounds; the frame grows by
`covered`. -/
theorem next_std {Out : BitVec 64 → Prop} (hA : At2 k m0 64 Out Hn A P g st) {Sy : SState}
    (hm : Match (A.envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + B.i))
    {σ : List (Nat × Sym)} {p : Nat} {lim : List (Nat × Nat × Nat)}
    (hok : edgeOk2 σ A B p Sy lim = true) (hal : B.aliases = []) (hbd : B.bounds = [])
    (hcov : (A.dirty ++ lim).all (covered σ [] A B) = true)
    (hfr : Fresh2 m0 st'.data Out B (gOf σ (A.envAt k g st.data)) p)
    (hP : P' (gOf σ (A.envAt k g st.data)) st'.data) :
    At2 k m0 64 Out Hn B P' (gOf σ (A.envAt k g st.data)) st' :=
  hA.next hm hpc hok hfr (fun q hq => by rw [hal] at hq; cases hq)
    (fun q hq => by rw [hbd] at hq; cases hq)
    (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) hcov h)) .inr) hP

/-- **Ghost 18 is `free`'s GOT slot.** -/
theorem got18 (hA : At2 k m0 64 (Out σ0 S m0 fr.blocks) Hn A P g st) (hc : Std A = true) :
    g 18 = gotAddr "free" := by
  have hl := hA.m.labels (gotLabel "free") 3 (by
    simp only [Std, Bool.and_eq_true, beq_iff_eq] at hc
    show (Cut2.S A).labels.lookup _ = _
    simp [Cut2.S, init, hc.2])
  obtain ⟨-, -, -, h3⟩ := std_regions hA hc
  rw [Env.base_eq (env := A.envAt k g st.data) h3] at hl
  exact hl

omit [Host] in
/-- A ghost `σ` does not give. -/
theorem lookup_none {σ : List (Nat × Sym)} {j : Nat} (h : ∀ q ∈ σ, q.1 ≠ j) : σ.lookup j = none := by
  induction σ with
  | nil => rfl
  | cons q t ih =>
    obtain ⟨a, b⟩ := q
    have ha : a ≠ j := h _ List.mem_cons_self
    simp only [List.lookup_cons, show (j == a) = false from beq_eq_false_iff_ne.mpr ha.symm]
    exact ih fun q hq => h q (List.mem_cons_of_mem _ hq)

/-- The kept memory at a leaf. -/
theorem kept_leaf {Out : BitVec 64 → Prop} (hA : At2 k m0 64 Out Hn A P g st) {Sy : SState}
    (hm : Match (A.envAt k g st.data) Sy st'.data) : Kept m0.dmem st'.data.dmem :=
  hA.kept.trans (hm.kept_ro hA.wf)

/-- **A node region, new at a cut** `B` whose first four regions are the standard ones, its ghosts
`g'` agreeing with the cut `A`'s on theirs: bytes `o` to `o + n` of a tree block. -/
theorem fresh_std (hpre : DyingNextPre rt S σ0 fr m0) (hS : 64 ≤ S)
    (hA : At2 k m0 64 (Out σ0 S m0 fr.blocks) Hn A P g st) (hc : Std A = true) {d : MachineData}
    (hk : Kept m0.dmem d.dmem) {g' : Nat → BitVec 64}
    (hv : ∀ j, j = 17 ∨ j = 5 ∨ j = 4 ∨ j = 18 → g' j = g j)
    (hB : Std B = true) (hlen : B.rs.length = 5) (hborn : B.born = [4])
    {b : BitVec 64 × Nat} (hb : b ∈ fr.blocks) {o n : Nat} (hn : 0 < n) (hon : o + n ≤ b.2)
    (h4 : (B.regions g')[4]? = some (b.1 + BitVec.ofNat 64 o, n)) :
    Fresh2 m0 d (Out σ0 S m0 fr.blocks) B g' 4 := by
  simp only [Std, Bool.and_eq_true, beq_iff_eq] at hB
  have hr : ∀ i < 4, (B.regions g')[i]? = (rs0.map fun p => (g p.1, p.2))[i]? := fun i hi => by
    rw [Cut.regions_get, ← List.getElem?_take_of_lt hi, hB.1]
    simp only [rs0, List.getElem?_map]
    match i, hi with
    | 0, _ => simp [hv 17 (by omega)]
    | 1, _ => simp [hv 5 (by omega)]
    | 2, _ => simp [hv 4 (by omega)]
    | 3, _ => simp [hv 18 (by omega)]
  refine fresh_node hpre hS hk ?_ ?_ ?_ ?_ hlen hborn hb hn hon h4
  · rw [hr 0 (by omega)]; simp [rs0, base17 hA]
  · rw [hr 1 (by omega)]
    simp only [rs0, List.map_cons, List.getElem?_cons_succ, List.getElem?_cons_zero]
    rw [show (5 : Nat) = Reg64.rdi.idx from rfl, hA.fixed.regs .rdi]
  · rw [hr 2 (by omega)]
    simp only [rs0, List.map_cons, List.getElem?_cons_succ, List.getElem?_cons_zero]
    rw [show (4 : Nat) = Reg64.rsi.idx from rfl, hA.fixed.regs .rsi]
  · rw [hr 3 (by omega)]; simp [rs0, got18 hA hc]

/-- **A node region, new at the edge**: bytes `o` to `o + n` of a tree block, at a cut `B` whose
first four regions are the standard ones (their ghosts untouched by `σ`). -/
theorem fresh_mk (hpre : DyingNextPre rt S σ0 fr m0) (hS : 64 ≤ S)
    (hA : At2 k m0 64 (Out σ0 S m0 fr.blocks) Hn A P g st) (hc : Std A = true) {Sy : SState}
    (hm : Match (A.envAt k g st.data) Sy st'.data) {σ : List (Nat × Sym)}
    (hσ : σ.all (fun q => q.1 != 17 && q.1 != 5 && q.1 != 4 && q.1 != 18) = true)
    (hB : Std B = true) (hlen : B.rs.length = 5) (hborn : B.born = [4])
    {b : BitVec 64 × Nat} (hb : b ∈ fr.blocks) {o n : Nat} (hn : 0 < n) (hon : o + n ≤ b.2)
    (h4 : (B.regions (gOf σ (A.envAt k g st.data)))[4]? = some (b.1 + BitVec.ofNat 64 o, n)) :
    Fresh2 m0 st'.data (Out σ0 S m0 fr.blocks) B (gOf σ (A.envAt k g st.data)) 4 := by
  refine fresh_std hpre hS hA hc (kept_leaf hA hm) (fun j hj => ?_) hB hlen hborn hb hn hon h4
  have hl : σ.lookup j = none := lookup_none fun q hq => by
    have := List.all_eq_true.mp hσ q hq
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at this
    omega
  simp only [gOf, sv, hl, Option.getD_none, Sym.eval]
  rfl

end

end ProverAsm.Bus.X64.LayoutOf.DyingNext

end
