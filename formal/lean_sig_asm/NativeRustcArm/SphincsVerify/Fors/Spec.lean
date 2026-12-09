module

public import NativeRustcArm.SphincsVerify.Fors.Lvl
public import NativeRustcArm.SphincsVerify.ForsKey.Spec
public import NativeRustcArm.SphincsVerify.Compose

/-!
# The 28 FORS trees (`b46` to `b78`)

A tree's leaf, its ten nodes and its root's store (`Fors.tree_step`), the 28 trees one after the
other (`Fors.trees_loop`), and the region's contract `fors_trees_spec` and `fors_spec`.
-/

namespace NativeRustcArm.SphincsVerifyProof.Fors

open NativeRustc NativeRustc.Keccak NativeRustc.Sphincs NativeRustcArm.Sym NativeRustcArm
  LeanVM.Protocol.KeccakHash Native.Keccak
open NativeRustcArm.Sphincs.SphincsVerify

public section

variable {r : Run} [Host]

/-- **One tree**: from its head to the next tree's head, or to the end. -/
theorem tree_step (hp : Placed code r.k) (hc : Callees) (hpre : r.Pre) {c : Nat} {m : MachineData}
    (h : Head r c m) :
    Eventually (step1 Host.exe)
      (fun st ↦ (c + 1 < 28 ∧ st.pc = r.pc b46Offset ∧ Head r (c + 1) st.data) ∨
        (c + 1 = 28 ∧ st.pc = r.pc b78Offset ∧ r.AtForsEnd st.data)) ⟨m, r.pc b46Offset⟩ := by
  refine r.stage (leaf_s1 hp hc hpre h) ?_
  intro m1 h1
  refine r.stage (leaf_s2 hp hc hpre h1) ?_
  intro m2 h2
  refine r.stage (leaf_s3 hp hc hpre h2) ?_
  intro m3 h3
  refine Eventually.bind (leaf_s4 hp hc hpre h3) ?_
  rintro ⟨m4, pc4⟩ ⟨hpc, h4, hw4⟩
  dsimp only at hpc h4 hw4
  subst hpc
  refine r.stage (leaf_s5 hp hc hpre h4 hw4) ?_
  intro m5 h5
  refine r.stage (leaf_s6 hp hpre h5) ?_
  intro m6 h6
  refine r.stage (lvl_loop hp hc hpre 10 0 m6 rfl h6) ?_
  intro m7 h7
  exact root_store hp hpre h7

/-- **The trees from `c` on.** -/
theorem trees_loop (hp : Placed code r.k) (hc : Callees) (hpre : r.Pre) :
    ∀ (n c : Nat) (m : MachineData), c + n = 28 → Head r c m →
      Eventually (step1 Host.exe)
        (fun st ↦ st.pc = r.pc b78Offset ∧ r.AtForsEnd st.data) ⟨m, r.pc b46Offset⟩ := by
  intro n
  induction n with
  | zero => intro c m hn h; have := h.hc; omega
  | succ n ih =>
    intro c m hn h
    refine Eventually.bind (tree_step hp hc hpre h) ?_
    rintro ⟨m', pc⟩ (⟨hlt, hpc, h'⟩ | ⟨heq, hpc, he⟩)
    · dsimp only at hpc h'
      subst hpc
      exact ih (c + 1) m' (by omega) h'
    · dsimp only at hpc he
      subst hpc
      exact .done _ ⟨rfl, he⟩

/-- **The 28 FORS trees**: from `AtFors` at `b46` to `AtForsEnd` at `b78`. -/
theorem fors_trees_spec : ForsTreesSpec := by
  intro r hp hAll hpre m hP
  obtain ⟨hF, hI, hW, hR, hl, h32, h48⟩ := hP
  refine trees_loop hp hAll.1 hpre 28 0 m rfl ⟨⟨hF, hI, hW⟩, ⟨by omega, h32, h48, hl, ?_⟩, by omega, hR⟩
  intro i hi
  simp at hi

/-- **FORS**: the 28 trees, then the key. -/
theorem fors_spec : ForsSpec := forsSpec_of fors_trees_spec ForsKey.fors_key_spec

end

end NativeRustcArm.SphincsVerifyProof.Fors
