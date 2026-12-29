module

public import ProverAsm.Bus.X64.LayoutTables.FormAdd.State

/-!
# `add`'s cuts' facts

At `post` the result's form in `self` (`MemAt` at RSI, `other`'s tree whole); in the loop the result's form at
RDI, the iterator on the frame (`itA`, `IterAt`) in the state `fr` with `j` keys freed (`Sit`), the live blocks of
`other`'s tree `fr`'s and the keys from `j` on; after `dying_next` its result (`outA`, `HandleAt`) and the step's
state; at `key` the entry `k`'s key (region 1); at `fa` the key freed. The loop ends as the entries left
(`flen fr`) decrease.
-/

namespace ProverAsm.Bus.X64.LayoutTables.FormAdd

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier ProverAsm.Bus.X64.LayoutTables.Term
open ProverAsm.Bus.X64.LayoutOf.DyingNext (Front IterAt HandleAt FrontAt count restBlocks kvAt)
open ProverAsm.Bus.X64.LayoutOf.DropForms (keysFrom)

set_option Elab.async false

@[expose] public section

/-- The iterator, at the frame's offset 8. -/
abbrev itA (m0 : MachineData) : BitVec 64 := rspOf m0 - BitVec.ofNat 64 128 + BitVec.ofNat 64 8

/-- `dying_next`'s result, at the frame's offset 80. -/
abbrev outA (m0 : MachineData) : BitVec 64 := rspOf m0 - BitVec.ofNat 64 128 + BitVec.ofNat 64 80

section
variable [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (f g : FormRs) (tf tg : Option Node)
  (m0 : MachineData)

/-- `post`: the result's form in `self`, `other`'s tree whole. -/
def PPost (_ : Nat → BitVec 64) (d : MachineData) : Prop :=
  d.df = false ∧ ∃ σ, MemAt rt S σ0 f g tf tg m0 σ (reg m0 .rsi) (formBlocks tg) d

/-- `lp`: the iterator in the state `fr`, `j` keys freed. -/
def PLp (fr : Front) (j : Nat) (_ : Nat → BitVec 64) (d : MachineData) : Prop :=
  d.df = false ∧ ∃ σ L, MemAt rt S σ0 f g tf tg m0 σ (reg m0 .rdi) L d ∧ IterAt d.dmem (itA m0) fr ∧
    Sit m0.dmem tg fr j ∧ L.Perm (fr.blocks ++ keysOf tg j)

/-- `nx`: after `dying_next` from `fr`, its result and the next state. -/
def PNx (fr : Front) (j : Nat) (_ : Nat → BitVec 64) (d : MachineData) : Prop :=
  d.df = false ∧ ∃ σ L, MemAt rt S σ0 f g tf tg m0 σ (reg m0 .rdi) L d ∧
    IterAt d.dmem (itA m0) fr.step.1 ∧ HandleAt d.dmem (outA m0) fr.step.2.1 ∧ Sit m0.dmem tg fr j ∧
    L.Perm (fr.step.1.blocks ++ keysOf tg j)

/-- `key`: the entry `k` handed out, its node (19), `3 ·` its index (21), its key (22, region 1). -/
def PKey (n : Node) (h k : Nat) (gh : Nat → BitVec 64) (d : MachineData) : Prop :=
  d.df = false ∧ ∃ σ L, MemAt rt S σ0 f g tf tg m0 σ (reg m0 .rdi) L d ∧ tg = some n ∧
    NodeAt m0.dmem h none n ∧ k < count n ∧ FrontAt m0.dmem h none n k ∧ FrontAt m0.dmem h none n (k + 1) ∧
    IterAt d.dmem (itA m0) (.edge n h (k + 1)) ∧ L.Perm (restBlocks n (k + 1) ++ keysFrom n k) ∧
    gh 19 = (kvAt n h k).1 ∧ (gh 21).toNat = 3 * (kvAt n h k).2.2 ∧ (kvAt n h k).2.2 < 11 ∧
    gh 22 = off (kvAt n h k).1 (8 + 24 * (kvAt n h k).2.2)

/-- `fa`: the entry `k`'s key freed. -/
def PFa (n : Node) (h k : Nat) (_ : Nat → BitVec 64) (d : MachineData) : Prop :=
  d.df = false ∧ ∃ σ L, MemAt rt S σ0 f g tf tg m0 σ (reg m0 .rdi) L d ∧ tg = some n ∧
    NodeAt m0.dmem h none n ∧ k < count n ∧ FrontAt m0.dmem h none n (k + 1) ∧
    IterAt d.dmem (itA m0) (.edge n h (k + 1)) ∧ L.Perm (restBlocks n (k + 1) ++ keysFrom n (k + 1))

end

section
variable [Host]

/-- Where a run of `add` ends: the return with `FormAddPost`, or a stop entry. -/
def Done (rt : Runtime) (S : Nat) (σ0 : RtState) (f g : FormRs) (tf tg : Option Node) (m0 : MachineData)
    (st : MachineState) : Prop :=
  (st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ FormAddPost rt S σ0 f g tf tg m0 st.data) ∨ AtStop st

end

end

end ProverAsm.Bus.X64.LayoutTables.FormAdd
