module

public import ProverAsm.Bus.X64.Balance.LeafChk
public import Elf.X64.Sym.Cfg.At2

/-!
# `prove_balance`'s part B: an edge's step

A leaf `lf` of a walk from `A` that `leafOk A (.edge B p)` checks is at `B` (`At2.edgeStep`), given what the check
cannot decide: `B`'s new regions (`Fresh2`), its aliases and bounds, its facts, and that a byte the heap part held
or that was not data memory at the entry is still the heap part's or outer memory.
-/

namespace ProverAsm.Bus.X64.Balance

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

section
variable [Host] {k : Nat} {m0 : MachineData} {fsz : Nat} {Out : BitVec 64 → Prop}
  {H H' : (Nat → BitVec 64) → BitVec 64 → Prop} {A B : Cut2}
  {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}

/-- A byte of a born region's range: outer memory, or not data memory at the entry. -/
theorem born_byte (hA : At2 k m0 fsz Out H A P g st) {q : Nat × Nat × Nat} (hb : A.born.contains q.1 = true)
    (hs : q.2.2 ≤ sizeAt A.toCut q.1) {a : BitVec 64} (ha : InLim (A.envAt k g st.data) [q] a) :
    Out a ∨ Unm m0 a := by
  obtain ⟨q', hq', b, sz, hr, h1, h2⟩ := ha
  rw [List.mem_singleton] at hq'
  subst hq'
  have hr' : (A.regions g)[q'.1]? = some (b, sz) := hr
  have hsz := sizeAt_of hr'
  have hnw := hA.wf.noWrap _ _ _ hr
  have hidx : a = b + BitVec.ofNat 64 (a.toNat - b.toNat) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  rcases hA.born q'.1 (List.contains_iff_mem.mp hb) b sz hr' (a.toNat - b.toNat) (by omega) with h | h
  · exact .inl (hidx ▸ h)
  · right
    unfold Unm
    rw [hidx, h]
    rfl

/-- **An edge's step**: a leaf that `leafOk A (.edge B p)` checks, from `A`, is at `B`. -/
theorem At2.edgeStep (hA : At2 k m0 fsz Out H A P g st) {lf : Leaf} {p : Nat}
    (hok : leafOk A (.edge B p) lf = true) (hl : lf.Holds (A.envAt k g st.data) k st')
    (hfr : Fresh2 m0 st'.data Out B (gOf (sigmaOf A B lf.S) (A.envAt k g st.data)) p)
    (hal : ∀ q ∈ B.aliases, q.1.eval (B.envAt k (gOf (sigmaOf A B lf.S) (A.envAt k g st.data)) st'.data) =
      (B.envAt k (gOf (sigmaOf A B lf.S) (A.envAt k g st.data)) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hbd : ∀ q ∈ B.bounds,
      (q.1.eval (B.envAt k (gOf (sigmaOf A B lf.S) (A.envAt k g st.data)) st'.data)).toNat < q.2)
    (hH : ∀ a, H g a ∨ Unm m0 a → H' (gOf (sigmaOf A B lf.S) (A.envAt k g st.data)) a ∨ Out a)
    (hP : P' (gOf (sigmaOf A B lf.S) (A.envAt k g st.data)) st'.data) :
    At2 k m0 fsz Out H' B P' (gOf (sigmaOf A B lf.S) (A.envAt k g st.data)) st' := by
  unfold leafOk edgeB at hok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨hstop, hok, hcov⟩ := hok
  obtain ⟨hm, -, hpc⟩ := hl
  rw [hstop] at hpc
  have hv : GOk (sigmaOf A B lf.S) [] (A.envAt k g st.data) (gOf (sigmaOf A B lf.S) (A.envAt k g st.data)) :=
    fun _ _ => rfl
  refine hA.next_out hm hpc hok hfr hal hbd (fun a ha => ?_) hP
  rcases ha with ha | ha
  · obtain ⟨q, hq, hrest⟩ := ha
    have hc := List.all_eq_true.mp hcov q hq
    simp only [coveredB, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hc
    rcases hc with hc | ⟨hb, hs⟩
    · exact .inl (covered_spec hv hc ⟨q, List.mem_singleton_self _, hrest⟩)
    · exact .inr ((born_byte hA hb hs ⟨q, List.mem_singleton_self _, hrest⟩).elim
        (fun h => .inr h) fun h => hH a (.inr h))
  · exact .inr (hH a (.inl ha))

end

end

end ProverAsm.Bus.X64.Balance
