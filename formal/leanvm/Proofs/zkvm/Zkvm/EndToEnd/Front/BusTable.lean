/-
  Zkvm.EndToEnd.Front.BusTable

  What a read of the bus phase of the right shape is, and the verifier's layout determining the
  sizes.
-/

module

public import Zkvm.Verifier.Claims
public import Zkvm.EndToEnd.Front.TablePhase
public import Zkvm.EndToEnd.Front.LayoutBridgeB
public import Zkvm.EndToEnd.Front.CommitInvalid
public import Zkvm.EndToEnd.Complete.BusLayout

/-!
# The bus phase's reads and the layout's sizes

What a read of the bus phase of the right shape is (`BusWit.Shaped`), and the verifier's layout determining the sizes (`verifierLayout_injective`). The bus phase followed by the table sumcheck is specified by the generic `Snark.M3.Generic.busTableSpec` at leanVM's wire (`busTableSpec_leanIsa`).
-/

namespace LeanVM.Protocol.EndToEnd.Front

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile Iop Snark Snark.Gadgets
open Snark.M3.Generic (OracleInstance)
open LeanVM.Protocol.Verifier
open scoped NNReal ENNReal

@[expose] public section

variable (I : OracleInstance) (layout : Verifier.Layout)

/-- What a read of the bus phase of the right shape is, its share the bytecode's. -/
def BusWit.Shaped (w : BusWit) : Prop :=
  w.point.length = I.μBus ∧ w.values.length = 3 ∧ w.memory.length = 2 ∧
    w.share = shareTotal (vecOf (2 ^ 4) w.alphas)
      (slotValues layout.bytecode (w.point.take layout.logBytecode))

open Classical in
noncomputable instance (w : BusWit) : Decidable (w.Shaped I layout) := Classical.dec _

/-! ## The commitment's invalid state at the leanISA instance -/

section LeanIsa

open LeanVM.Protocol.LeanIsa

variable (prog : LeanIsaProgram) (s : Sizes) (input' : PublicInput)

/-- Every opcode table has a push block, at its row count. -/
theorem exists_pushBlock (s : Sizes) (t : Fin 6) :
    ∃ b ∈ Complete.pushBlocks s, b.owner = t.val ∧ b.rows = s.rows t := by
  obtain ⟨c, cs, hc⟩ := List.exists_cons_of_ne_nil (Complete.refSide_push_ne_nil t)
  refine ⟨⟨s.τ t, s.rows t, c, t⟩, ?_, rfl, rfl⟩
  rw [Complete.pushBlocks, List.mem_flatten]
  exact ⟨_, List.mem_ofFn.mpr ⟨t, rfl⟩, by rw [hc]; exact List.mem_map_of_mem List.mem_cons_self⟩

/-- A push block of an opcode table has the table's row count. -/
theorem rows_of_mem_pushBlocks (s : Sizes) {b : BusBlock} (hb : b ∈ Complete.pushBlocks s)
    (t : Fin 6) (ht : b.owner = t.val) : b.rows = s.rows t := by
  obtain ⟨t', he⟩ := Complete.pushBlocks_owned s b hb
  have : t' = t := Fin.ext (by rw [← ht, he])
  subst this
  rw [he]

/-- The verifier's layout determines the sizes: the memory's log-size, and each table's row count,
which its push blocks carry. -/
theorem verifierLayout_injective {s s' : Sizes}
    (h : verifierLayout prog s = verifierLayout prog s') : s = s' := by
  have hm : s.logMem = s'.logMem := congrArg Verifier.Layout.logMemory h
  have hp : Complete.pushBlocks s = Complete.pushBlocks s' := by
    rw [← Complete.layout_push prog s, ← Complete.layout_push prog s', h]
  have hr : ∀ t, s.rows t = s'.rows t := fun t ↦ by
    obtain ⟨b, hb, ho, hr⟩ := exists_pushBlock s t
    rw [← hr]
    exact rows_of_mem_pushBlocks s' (hp ▸ hb) t ho
  obtain ⟨m, hm0, r⟩ := s
  obtain ⟨m', hm0', r'⟩ := s'
  simp only at hm
  subst hm
  have : r = r' := funext hr
  subst this
  rfl

end LeanIsa

end
end LeanVM.Protocol.EndToEnd.Front
