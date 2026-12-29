module

public import Bridge.ProverAsm.Statement.Commit.X64
public import Bridge.ProverAsm.Statement.RawVec

/-!
# `layout_of`'s closure `bytecode_block`: its contract

`bytecode_block(count)` builds the bytecode's `Block`: the separator, the index, `count`, and the stacked bytecode's
columns from 3 to 15. The proof is in `LayoutOf/Fn/BcBlock.lean`.
-/

namespace ProverAsm.Bus.X64.LayoutOf.Bytecode

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64

@[expose] public section

/-- `layout_of`'s closure `bytecode_block`. -/
def blockLabel : Label :=
  "_RNCNvNtNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3cpu6layout9layout_ofs0_0B7_"

variable [Kraken.Labels]

/-- `bytecode_block(count)`'s entry state, with `S` bytes of stack and the runtime at `σ`: the
`Block`'s 40 bytes at RDI, `log_bytecode` in RSI, the count's 32 bytes `cnt` at RDX (moved in),
neither the runtime's nor on the stack nor holding a byte of the runtime's GOT slots (`Regions`);
the return address not the runtime's. The GOT slot of `malloc` is `RtPre`'s (`GotSlots`,
`GotOffStack`). -/
def BlockPre (rt : Runtime) (S : Nat) (σ : RtState) (lb : Nat) (cnt : List UInt8)
    (m : MachineData) : Prop :=
  RtPre rt S σ m ∧ (∀ i < 8, ¬ σ.own (off (rspOf m) i)) ∧ (reg m .rsi).toNat = lb ∧ lb < 64 ∧
    cnt.length = 32 ∧ BytesAt m.dmem (reg m .rdx) cnt ∧ Mapped m.dmem (reg m .rdi) 40 ∧
    Mapped m.dmem (reg m .rdx) 32 ∧ Regions σ m S [(reg m .rdi, 40), (reg m .rdx, 32)] ∧
    m.df = false

/-- The coordinates `[Const(SEP_BYTECODE), Index, count, Public(3), .., Public(15)]` from `q`, 32
bytes each: a tag word, then the separator `4`, the count's bytes `cnt`, a public column's slot. -/
def BlockCoordsAt (d : DataMem) (q : BitVec 64) (cnt : List UInt8) : Prop :=
  UsizeAt d q 0 ∧ UsizeAt d (off q 8) 4 ∧ UsizeAt d (off q 32) 4 ∧ BytesAt d (off q 64) cnt ∧
    ∀ s < 13, UsizeAt d (off q (96 + 32 * s)) 5 ∧ UsizeAt d (off q (104 + 32 * s)) (3 + s)

/-- `bytecode_block(count)`'s return: memory changed only in the `Block`, the runtime's memory, the
stack and what was unmapped, the runtime given nothing, the hole left alone, the direction flag clear; the `Block` of 40
bytes at RDI holds its coordinates' `Vec` (capacity
`cap ≥ 16`, the block `q`, length `16`), `kappa = log_bytecode` and `rows = 2^log_bytecode`; the
`Vec`'s block, `32 · cap` bytes handed out during the call, is the one new live block. -/
def BlockPost (rt : Runtime) (S : Nat) (σ : RtState) (lb : Nat) (cnt : List UInt8)
    (m m' : MachineData) : Prop :=
  let a := reg m .rdi
  ∃ (σ' : RtState) (cap : Nat) (q : BitVec 64),
    RtPost rt S σ σ' (InRange a 40) m m' ∧ NoGift σ σ' m ∧ HoleKept m m' ∧ m'.df = false ∧
    σ'.live.Perm ((q, 32 * cap) :: σ.live) ∧
    Handed S σ σ' (fun _ ↦ False) m m' q (32 * cap) ∧
    UsizeAt m'.dmem a cap ∧ UsizeAt m'.dmem (off a 8) q.toNat ∧ UsizeAt m'.dmem (off a 16) 16 ∧
    16 ≤ cap ∧ 32 * cap < 2 ^ 63 ∧ q ≠ 0 ∧ q.toNat % 8 = 0 ∧
    UsizeAt m'.dmem (off a 24) lb ∧ UsizeAt m'.dmem (off a 32) (2 ^ lb) ∧ BlockCoordsAt m'.dmem q cnt

end

end ProverAsm.Bus.X64.LayoutOf.Bytecode
