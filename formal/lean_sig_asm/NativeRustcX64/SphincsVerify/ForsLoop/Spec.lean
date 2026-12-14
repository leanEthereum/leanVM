module

public import NativeRustcX64.SphincsVerify.Fors.TreeSpec
public import NativeRustcX64.SphincsVerify.ForsKey.Key

/-!
# Region 3 on x86-64, the FORS recovery: `ForsSpec`

The 16 trees by induction on the tree counter (`trees_spec`), each as `TreeSpec` gives it, from
`AtFors` (tree `0`, `Run.AtTree.of_fors`) to the end of the loop (`AtRoots` at `b68`), then the
FORS key (`ForsKey.key_spec`): `AtLayers` at `b73` (**`fors_spec_of`**, given `TreeSpec`).
-/

namespace NativeRustcX64.SphincsVerifyProof

open NativeRustcX64.Sym NativeRustcX64.Sphincs.SphincsVerify

@[expose] public section

namespace ForsLoop

variable [Host] {r : Run}

/-- A state at a known pc, then on. -/
theorem ev_at {R : MachineState → Prop} {st : MachineState} {a : Int64} (h : st.pc = a)
    (k : Eventually (step1 Host.exe) R ⟨st.data, a⟩) : Eventually (step1 Host.exe) R st := by
  obtain ⟨d, pc⟩ := st
  subst h
  exact k

/-- **The trees** from tree `c`'s head: the end of the loop, `AtRoots` at `b68`. -/
theorem trees_spec (ht : TreeSpec) (hp : Placed code r.k) (hc : Callees) (hpre : r.Pre) :
    ∀ n c, c + n = 16 → ∀ m, r.AtTree c m →
      Eventually (step1 Host.exe) (fun st ↦ st.pc = r.pc b68Offset ∧ r.AtRoots st.data)
        ⟨m, r.pc b32Offset⟩ := by
  intro n
  induction n with
  | zero => intro c hn m h; exact absurd h.1 (by omega)
  | succ n ih =>
    intro c hn m h
    refine Eventually.bind (ht r hp hc hpre c m h) fun st hst ↦ ?_
    rcases hst with ⟨-, hpc, h'⟩ | ⟨-, hpc, h'⟩
    · exact ev_at hpc (ih (c + 1) (by omega) _ h')
    · exact .done _ ⟨hpc, h'⟩

end ForsLoop

section
variable [Host]

/-- **Region 3, the FORS recovery**, given the tree loop's step. -/
theorem fors_spec_of (ht : TreeSpec) : ForsSpec := fun r hp hc _ hpre m h ↦
  Eventually.bind (ForsLoop.trees_spec ht hp hc hpre 16 0 rfl m (Run.AtTree.of_fors r h))
    fun _ hst ↦ ForsLoop.ev_at hst.1 (ForsKey.key_spec r hp hpre hc hst.2)

end

end

end NativeRustcX64.SphincsVerifyProof
