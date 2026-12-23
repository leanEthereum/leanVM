module

public import Elf.X64.Sym.Cfg.At2

/-!
# The fills' block closures: a leaf at a cut with the same dirty ranges

`next_same`: a walk's leaf from cut `A` at cut `B` (`At2.next`) when both have the dirty ranges `D`, the leaf writes
within `D`, each region of `D` is the same in both (its base ghost kept by the edge's ghosts `σ`) and `B` adds no
region: `B`'s facts and bounds and aliases are all that is left to give.
-/

namespace ProverAsm.Layout.FillJob.Block

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

section
variable [Host] {k : Nat} {m0 : MachineData} {fsz : Nat} {Out : BitVec 64 → Prop}
  {A B : Cut2} {P P' : (Nat → BitVec 64) → MachineData → Prop}
  {g : Nat → BitVec 64} {st st' : MachineState} {S : SState}

omit [Host] in
/-- A byte of dirty ranges `D` under `A`'s regions is one under `B`'s, when each region of `D` is the same. -/
theorem inLim_same {D : List (Nat × Nat × Nat)} {E E' : Env}
    (hr : ∀ q ∈ D, E'.regions[q.1]? = E.regions[q.1]?) {a : BitVec 64} (h : InLim E (D ++ D) a) :
    InLim E' D a := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  have hq' : q ∈ D := (List.mem_append.mp hq).elim id id
  exact ⟨q, hq', b, sz, by rw [hr q hq']; exact hb, h1, h2⟩

/-- **A leaf at a cut with `A`'s dirty ranges `D`**, `B` adding no region, each region of `D` the same in `B`. -/
theorem next_same (hA : At2 k m0 fsz Out (fun _ _ => False) A P g st) (hm : Match (A.envAt k g st.data) S st'.data)
    (hpc : st'.pc = Host.addrOf (k + B.i)) {σ : List (Nat × Sym)} {p : Nat} {D : List (Nat × Nat × Nat)}
    (hok : edgeOk2 σ A B p S D = true) (hp : B.rs.length ≤ p) (hdA : A.dirty = D) (hdB : B.dirty = D)
    (hreg : ∀ q ∈ D, ∃ x n, A.rs[q.1]? = some (x, n) ∧ B.rs[q.1]? = some (x, n) ∧ sv σ x = .var x)
    (hal : ∀ q ∈ B.aliases, q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data) =
      (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hbd : ∀ q ∈ B.bounds,
      (q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data)).toNat < q.2)
    (hP : P' (gOf σ (A.envAt k g st.data)) st'.data) :
    At2 k m0 fsz Out (fun _ _ => False) B P' (gOf σ (A.envAt k g st.data)) st' := by
  refine hA.next hm hpc hok (fresh2_none hp) hal hbd (fun a h => .inl ?_) hP
  rcases h with h | h
  · rw [hdA] at h
    rw [hdB]
    refine inLim_same (fun q hq => ?_) h
    obtain ⟨x, n, hxA, hxB, hx⟩ := hreg q hq
    show (B.regions _)[q.1]? = (A.regions g)[q.1]?
    rw [Cut.regions_get, Cut.regions_get, hxA, hxB, Option.map_some, Option.map_some]
    simp only [gOf, hx]
    rfl
  · exact h.elim

end

end

end ProverAsm.Layout.FillJob.Block
