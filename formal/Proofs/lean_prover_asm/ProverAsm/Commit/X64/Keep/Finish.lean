module

public import ProverAsm.Commit.X64.Keep.Tail

/-!
# `commit_keeping`'s `finish` (`cC`, `cC2` to `cX`, `cX2`)

After the windows `J (2^b)` holds the Merkle builder at `1344(%rsp)`; `memcpy` copied it to `480` (`CopyAt`).
`finish` takes the copy and leaves the tree at `240`. The bridge's `JFinish` gives the builder's state: its
`BuilderAt` and `FlagsAt`, a tree `finish` returns whose nodes are the committed word's, and its blocks live,
handed out along the fragment (new since the start or an old scratch line), off the scratches' lines and none of
the other blocks.
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.Merkle ProverAsm.Model.Merkle LeanVM.Parameters

set_option Elab.async false

@[expose] public section

section
variable [Kraken.Labels]

/-- **`J` after all `2^b` windows gives the builder `finish` takes**: at `1344(%rsp)` in a state `st` with the
batch width `lanes`, its flags some blocks done; `finish` returns a tree of `2^N` leaves cut at `cutOf N` whose
nodes are those of the committed word's tree; its regions but itself pairwise apart, and each of them with a byte
live, not live at the start or one of the start's scratch lines, of the memory the runtime could change at the
start, off the scratches' lines `lines`, and none of the other blocks `os`. -/
def JFinish (σ0 : RtState) (T : Nat) (sc : Scratches) (lanes : Nat) (m0 : MachineData) (msg : List K)
    (J : JRel) : Prop :=
  ∀ os b σ lines (d : MachineData), b ≤ 1 → J os (2 ^ b) σ lines d →
    ∃ st np up ups fp done t, BuilderAt d.dmem (frameAt m0 1344) lanes st np up ups fp ∧
      FlagsAt d.dmem st fp done ∧ st.finish = some t ∧ t.numLeaves = 2 ^ codeLogOf m0 ∧
      t.cut = cutOf (codeLogOf m0) ∧
      (∀ j i, t.cut ≤ j → j ≤ codeLogOf m0 → i < 2 ^ (codeLogOf m0 - j) →
        t.node j i = treeNode (codeLogOf m0)
          (committedWord (proveCommitLoc.logN m0) (proveCommitLoc.rate m0) msg) j i) ∧
      (builderRegions (frameAt m0 1344) np up ups fp st).tail.Pairwise (fun r r' => Apart r.1 r.2 r'.1 r'.2) ∧
      ∀ r ∈ (builderRegions (frameAt m0 1344) np up ups fp st).tail, 0 < r.2 → r ∈ σ.live ∧
        (r ∉ σ0.live ∨ r ∈ sc.blocks T) ∧ (∀ p, InRange r.1 r.2 p → RtMem σ0 T sc.lines m0.dmem p) ∧
        OffLines T lines r ∧ r ∉ os

end

end

end ProverAsm.Commit.X64.Keep
