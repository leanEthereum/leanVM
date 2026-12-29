module

public import ProverAsm.Contract.Prove.LayoutFormat
import ProverAsm.Heavy

/-!
# `verifier::layout::tables`' contract with the image

`TablesSpec` does not say all that the code of `tables` reads, and not that the call leaves the hole alone.
`TablesImageSpec` is the contract that the proof from the code gives and that the proof of `layout_of` uses. It is
internal to these two proofs. `TablesPre` and `TablesPost` are the shared ones, unchanged.
-/

namespace ProverAsm.Contract.Prove.EntryImage

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Model.Layout.Verifier (tablesRs)
open ProverAsm.Bus.X64.LayoutTables (TablesPre TablesAt NewBlocks tablesLabel)

@[expose] public section

/-- `TablesPre` with the constants of `layout_of` and of `format_inner`, off the result's 24 bytes. -/
def TablesImagePre [Host] (rt : Runtime) (S : Nat) (σ : RtState) (m : MachineData) : Prop :=
  TablesPre rt S σ m ∧ ImageRead layoutImage σ S [(reg m .rdi, 24)] m ∧
    ImageRead formatImage σ S [(reg m .rdi, 24)] m

/-- `TablesPost`, and that the call gives the runtime nothing (`NoGift`), so that the result's 24 bytes stay the
caller's, and leaves the hole alone. -/
def TablesImagePost [Host] (rt : Runtime) (S : Nat) (σ : RtState) (m m' : MachineData) : Prop :=
  ∃ σ' s, RtPost rt S σ σ' (InRange (reg m .rdi) 24) m m' ∧ NoGift σ σ' m ∧
    TablesAt m'.dmem (reg m .rdi) tablesRs s ∧ NewBlocks S σ σ' m m' s.blocks ∧ m'.df = false ∧ HoleKept m m'

/-- **`tables`' contract with the image**: a failed allocation ends at a stop entry. -/
def TablesImageSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ, SpecOrStop (Kraken.label! tablesLabel) (TablesImagePre rt S σ) (TablesImagePost rt S σ)

end

end ProverAsm.Contract.Prove.EntryImage
