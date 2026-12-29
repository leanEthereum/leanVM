module

public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.DriftMain.Facts
public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.DriftMain.Size

/-!
# `driftsort_main`: the facts its cuts carry

Over the slice `xs` of `n` words at `v` (the entry's RDI), the scratch's words `rN n` (ghost 20).
The runtime goes from the entry's `σ0` to a state whose live blocks are the entry's and, above 512
words, the scratch's block (`RtAt`, `NewBlk`).

- `PMa`, `PPm`: the call of `malloc` of `8 rN n` bytes and its result (ghost 23);
- `PDs`: the call of `drift::sort` on `xs` with the scratch (`Scr`: the frame's 512 words at its
  offset 16, or the block of `rN n` words);
- `PRd`: after it, `v` sorted; `PX`: after the block's `free`, the live blocks the entry's.
-/

namespace ProverAsm.Bus.X64.LayoutOf.StackOffsets.DriftMain

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Whir
open ProverAsm.Bus.X64 (RtAt NewBlk)

@[expose] public section

/-- At the call of `malloc`: `rN n` above 512, `max(rN n, 48)` (ghost 21) is it, its bytes (ghost
22); `v` holds `xs`; the runtime as at the entry. -/
def PMa [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (xs : List Nat)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  d.df = false ∧ (g 20).toNat = rN xs.length ∧ 512 < rN xs.length ∧ (g 21).toNat = rN xs.length ∧
    (g 22).toNat = 8 * rN xs.length ∧ UsizesAt d.dmem (reg m0 .rdi) xs ∧ RtAt rt σ0 m0 σ0 d

/-- After `malloc`: RAX (ghost 23) null with the live blocks as they were, or a block of `8 rN n`
bytes handed out, now live. -/
def PPm [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (xs : List Nat)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  d.df = false ∧ (g 20).toNat = rN xs.length ∧ 512 < rN xs.length ∧ (g 21).toNat = rN xs.length ∧
    UsizesAt d.dmem (reg m0 .rdi) xs ∧ ∃ σ, RtAt rt σ0 m0 σ d ∧
      ((g 23 = 0 ∧ σ.live = σ0.live) ∨
        (g 23 ≠ 0 ∧ σ.live = (g 23, 8 * rN xs.length) :: σ0.live ∧
          NewBlk σ0 m0 σ d (g 23) (8 * rN xs.length)))

/-- The scratch at ghost 23 of `k` (ghost 21) words: up to 512 words the frame's at its offset 16,
the live blocks the entry's; above, the block of `rN n` words, live with the entry's. -/
def Scr (σ0 : RtState) (m0 : MachineData) (n : Nat) (σ : RtState) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  (rN n ≤ 512 ∧ g 23 = g 17 + BitVec.ofNat 64 16 ∧ (g 21).toNat = 512 ∧ σ.live = σ0.live) ∨
    (512 < rN n ∧ (g 21).toNat = rN n ∧ g 23 ≠ 0 ∧ σ.live = (g 23, 8 * rN n) :: σ0.live ∧
      NewBlk σ0 m0 σ d (g 23) (8 * rN n))

/-- At the call of `drift::sort`: `v` holds `xs`, the scratch. -/
def PDs [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (xs : List Nat)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  d.df = false ∧ (g 20).toNat = rN xs.length ∧ UsizesAt d.dmem (reg m0 .rdi) xs ∧
    ∃ σ, RtAt rt σ0 m0 σ d ∧ Scr σ0 m0 xs.length σ g d

/-- After `drift::sort`: `v` holds `xs` sorted, the scratch. -/
def PRd [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (sizes xs : List Nat)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  d.df = false ∧ (g 20).toNat = rN xs.length ∧ UsizesAt d.dmem (reg m0 .rdi) (keySort sizes xs) ∧
    ∃ σ, RtAt rt σ0 m0 σ d ∧ Scr σ0 m0 xs.length σ g d

/-- At the return: `v` holds `xs` sorted, the live blocks the entry's. -/
def PX [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (sizes xs : List Nat)
    (_ : Nat → BitVec 64) (d : MachineData) : Prop :=
  d.df = false ∧ UsizesAt d.dmem (reg m0 .rdi) (keySort sizes xs) ∧
    ∃ σ, RtAt rt σ0 m0 σ d ∧ σ.live = σ0.live

end

end ProverAsm.Bus.X64.LayoutOf.StackOffsets.DriftMain
