module

public import ProverX64V3Clmul.Ntt.Transform.Facts

/-!
# `transform`'s edges: a leaf at a cut

`Call.next`: a walk's leaf at a cut `B`, both cuts with the frame as region `0` and its `624` bytes below
the return address dirty, the source as region `3`, the leaf's writes in the frame and the source: the
machine is at `B` with the heap part the source's bytes, given `B`'s new regions, aliases, bounds and
facts. The dirty bytes and the writes stay dirty; the source's are the heap part's.
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit.X64

set_option Elab.async false

@[expose] public section

/-- The ranges a walk of `transform` writes: the frame's `624` bytes below the return address and the
source's `32`. -/
def LimOk (lim : List (Nat × Nat × Nat)) : Prop := ∀ q ∈ lim, q = (0, 0, 624) ∨ q = (3, 0, 32)

/-- A cut of the walks: the frame region `0`, its `624` bytes dirty, the source region `3`. -/
structure Plain (A : Cut2) : Prop where
  r0 : A.rs[0]? = some (17, fsz + 8)
  r3 : A.rs[3]? = some (Reg64.r8.idx, 32)
  dirty : ∀ q ∈ A.dirty, q = (0, 0, 624)

section
variable [Host] {k : Nat} {c : Call}

/-- Region `r` of a cut's environment. -/
theorem regions_at {A : Cut2} {g : Nat → BitVec 64} {d : MachineData} {r j n : Nat}
    (h : A.rs[r]? = some (j, n)) : (A.envAt k g d).regions[r]? = some (g j, n) := by
  show (A.regions g)[r]? = _
  rw [Cut.regions_get, h]
  rfl

/-- **A leaf at a cut** of the walks: `B` under `σ`, given its new regions, aliases, bounds and facts. -/
theorem Call.next {A B : Cut2} {i j : Nat} {P P' : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState} {S : SState}
    (hA : At2 k c.m0 fsz c.Out (c.heap i) A P g st) (hAp : Plain A) (hBp : Plain B)
    (hBd : B.dirty = [(0, 0, 624)])
    (hm : Match (A.envAt k g st.data) S st'.data) (hpc : st'.pc = Host.addrOf (k + B.i))
    {σ : List (Nat × Sym)} {p : Nat} {lim : List (Nat × Nat × Nat)}
    (hok : edgeOk2 σ A B p S lim = true) (hlim : LimOk lim) (h3 : 291 < i ∨ (3, 0, 32) ∈ lim → 291 < j)
    (hfr : Fresh2 c.m0 st'.data c.Out B (gOf σ (A.envAt k g st.data)) p)
    (hal : ∀ q ∈ B.aliases, q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data) =
      (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hbd : ∀ q ∈ B.bounds,
      (q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data)).toNat < q.2)
    (hP : P' (gOf σ (A.envAt k g st.data)) st'.data) :
    At2 k c.m0 fsz c.Out (c.heap j) B P' (gOf σ (A.envAt k g st.data)) st' := by
  have hσ : σ.all (fun q => decide (18 ≤ q.1)) = true := by
    simp only [edgeOk2, Bool.and_eq_true] at hok
    exact hok.1.1.1.1.1.1.1.1
  have h17 : gOf σ (A.envAt k g st.data) 17 = g 17 := by
    simp only [gOf, fixed_sv hσ (show 17 < 18 by decide)]
    rfl
  have h8 : g Reg64.r8.idx = reg c.m0 .r8 := hA.fixed.regs .r8
  refine hA.next hm hpc hok hfr hal hbd (fun a h => ?_) hP
  rcases h with ⟨q, hq, b, sz, hb, h1, h2⟩ | h
  · rcases List.mem_append.mp hq with hq | hq
    · obtain rfl := hAp.dirty q hq
      rw [regions_at hAp.r0] at hb
      cases hb
      refine .inl ⟨(0, 0, 624), by rw [hBd]; exact List.mem_singleton_self _, g 17, fsz + 8, ?_, h1, h2⟩
      rw [regions_at hBp.r0, h17]
    · rcases hlim q hq with rfl | rfl
      · rw [regions_at hAp.r0] at hb
        cases hb
        refine .inl ⟨(0, 0, 624), by rw [hBd]; exact List.mem_singleton_self _, g 17, fsz + 8, ?_, h1, h2⟩
        rw [regions_at hBp.r0, h17]
      · have hj := h3 (.inr hq)
        rw [regions_at hAp.r3, h8] at hb
        cases hb
        refine .inr ?_
        show InRange (reg c.m0 .r8) (if j ≤ 291 then 8 else 32) a
        rw [ite_eq_right (by omega)]
        have hnw := hA.wf.noWrap 3 _ _ (by rw [regions_at hAp.r3, h8])
        rw [inRange_iff hnw]
        simp only at h1 h2
        omega
  · refine .inr ?_
    unfold Call.heap at h ⊢
    split at h
    · split <;> unfold InRange at * <;> omega
    · rw [ite_eq_right (by have := h3 (.inl (by omega)); omega)]
      exact h

end

end

end ProverX64V3Clmul.Ntt.Transform
