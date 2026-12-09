module

public import NativeRustcX64.XmssVerify.Fold.Cmp

/-!
# The fold (x86-64): `b52` to `b78`, then the epilogue

`b52` and `b53` (`start`) take `Run.AtFold leaf` to `AtLevel 0 leaf` at `b54`. A level (`level`:
`head`, `hash`, then the loop's end `b59`, `tail`) takes `AtLevel z cur` at `b54` to
`AtLevel (z + 1) (Run.foldStep cur z)` at `b54`, or after the last level to the node in its
places at `b60` (`AtCmp`). By induction on the levels left (`loop`), from the leaf the fold
reaches `Run.foldUpTo leaf 32`, the root (`Fold.root_eq`); `b60` to `b78` compare it with the
key's root and return the comparison through the epilogue (`cmp`). **`fold_spec`**.
-/

namespace NativeRustcX64.XmssVerifyProof.Fold

open NativeRustc NativeRustcX64.Sym NativeRustcX64.Xmss.XmssVerify

public section

variable [Host] {r : Run}

/-- **A level**: from `b54` at level `z`, on to the next level at `b54` or, after the last, to
`b60`. -/
theorem level (hp : Placed code r.k) (hc : Callees) (hpre : r.Pre) {z : Nat} {cur : List UInt8}
    {m : MachineData} (h : AtLevel r z cur m) :
    Eventually (step1 Host.exe) (fun st ↦
      (z + 1 < 32 ∧ st.pc = r.pc b54Offset ∧ AtLevel r (z + 1) (r.foldStep cur z) st.data) ∨
        (z + 1 = 32 ∧ st.pc = r.pc b60Offset ∧ AtCmp r (r.foldStep cur z) st.data))
      ⟨m, r.pc b54Offset⟩ :=
  Eventually.bind (head hp hc hpre h) fun _ h₁ ↦ pc_at h₁.1 <|
    Eventually.bind (hash hp hc hpre h₁.2) fun _ h₂ ↦ pc_at h₂.1 (tail hp hpre h₂.2)

/-- **The levels left**: from `b54` at level `z` with the fold after `z` levels, to `b60` with
the fold after all 32. -/
theorem loop (hp : Placed code r.k) (hc : Callees) (hpre : r.Pre) (leaf : List UInt8) :
    ∀ n z, z + n = 32 → ∀ m, AtLevel r z (r.foldUpTo leaf z) m →
      Eventually (step1 Host.exe) (fun st ↦ st.pc = r.pc b60Offset ∧
        AtCmp r (r.foldUpTo leaf 32) st.data) ⟨m, r.pc b54Offset⟩
  | 0, _, hn, _, h => absurd h.1 (by omega)
  | n + 1, z, hn, m, h =>
    Eventually.bind (level hp hc hpre h) fun st h' ↦ by
      rw [← foldUpTo_succ] at h'
      rcases h' with ⟨-, hpc, h'⟩ | ⟨hz1, hpc, h'⟩
      · exact pc_at hpc (loop hp hc hpre leaf n (z + 1) (by omega) st.data h')
      · rw [hz1] at h'
        exact .done _ ⟨hpc, h'⟩

end

end NativeRustcX64.XmssVerifyProof.Fold

namespace NativeRustcX64.XmssVerifyProof

open Fold in
/-- **Region 6, the fold**: from `b52` with the leaf, the machine returns the comparison of the
root with the key's. -/
public theorem fold_spec [Host] : FoldSpec := by
  intro leaf r hp hc hpre m h
  beta_reduce
  rw [root_eq]
  exact Eventually.bind (start hp hpre h) fun _ h₁ ↦ pc_at h₁.1 <|
    Eventually.bind (loop hp hc hpre leaf 32 0 rfl _ h₁.2) fun _ h₂ ↦ pc_at h₂.1 (cmp hp hpre h₂.2)

end NativeRustcX64.XmssVerifyProof
