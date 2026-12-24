module

public import ProverAsm.Runtime.MerkleInst.SimClaim
public import ProverAsm.Runtime.MerkleInst.WitnessLayout

/-!
# The Merkle instance simulates the model

`simulates`: each step of the instance's claims (`cstep`) on one of its own blocks that no other claim
holds represents the model's step of that task (`SimulatesL`), under `Rep` (`RepL cx … (Loc first)`,
its `Loc` the fifth conjunct, as `MerkleSinkSim` reads it), given the builder's layout (`Layout`) and
the flags' address in `Arena`. With `heldOk`, `held_l0`, `flagsAt`, `eff_kept`, `eff_blocks` and
`MerkleInst.outOk`/`flagsOk`, it discharges what `merkle_obligations` and the sink's lemmas take of
the instance; `simulates_witness` (`WitnessLayout.lean`) that its hypotheses hold together.

## The claim as one step: the assembly

`cstep` takes a claim's `OnceLock::get_or_init` (the flags' allocation when the `Once` word is not
complete) and its flag's `xchg` as one step. The lines below are those of the pinned assembly
`formal/Bridge/rustc_prover/shim/asm/prover-x86v3clmul.s` (`SHA256SUMS` `643eaaae…`), built from
`crates/prover/pcs/src/merkle.rs` (`MerkleBuilder::absorb`, `Progress::claim`). The flags are the
`OnceLock<Box<[AtomicBool]>>` at `+288` of the builder: the pointer at `+288` (`mbFlagsPtr`), the count
at `+296` (`mbFlagsLen`), the `Once` word at `+304` (`mbOnce`).

The Merkle closure's code: the pool's tasks reach the builder only through `on_rows`, whose two
entries (`whir::commit_keeping`'s closure and its `FnOnce` shim, lines 310282 and 310294) tail-jump
to `MerkleBuilder::absorb` (310286, 310298). Every directive of it, and of its callees, that touches
the flags:

- 305049–305051, `absorb`: `movl 304(%rdi)` reads the `Once` word; not `0` (complete), it jumps to
  305269–305272, which calls `OnceLock::initialize` with `288(%r15)` and comes back to 305052.
- 305312–305315, `initialize`: `movl 16(%rdi)` reads the `Once` word again (`%rdi` the lock, `+288`);
  `0`, it returns; else 305328 calls std's `Once::call`, which runs the closure once and leaves the
  word `0` (`OnceCallSpec`; `TCB-runtime.md`, "`Once::call` linearizes").
- 305630–305654, the `get_or_init` closure (`Once::call`'s initializer): `calloc(count, 1)` (305644,
  `alloc_zeroed`: `count` zero bytes, `count` the claim's `num_leaves / n`, 305047–305048), then
  305653 `movq %rax, (%r14)` and 305654 `movq %rbx, 8(%r14)` store the pointer and the count at
  `+288` and `+296`. These are `initFlags`'s writes; the `Once` word's `0` is `Once::call`'s.
- 305054, `absorb`: `movq 296(%r15)` reads the count (`assert_eq!(blocks.len(), count)`, 305056–305057);
  305063 `movq 288(%r9)` reads the pointer. Both follow the `Once` word's `0` (305049–305051, or
  `initialize`'s return at 305272), so they read the closure's stores.
- 305059–305061: the flag's index `first >> log2 n`, checked below the count.
- 305064–305065, `absorb`: `movb $1, %cl; xchgb %cl, (%rax,%rdi)` sets flag `first / n` and reads its
  old value (305066–305068: set already, it panics). This is `setFlag`.

No other directive of the claims' code reads or writes the flags. The dispatch's tasks
(`encode_lane_major`'s) hold the builder only inside `on_rows` (`whir.rs`, `commit_keeping`:
`let on_rows = |row, rows| tree.absorb(row, rows)`), so the builder's code they run is `absorb` and
its callees. `absorb`'s other accesses go to the nodes, the counters and `+8`, `+248`…`+264`,
`+312`, `+320` of the builder. A scan of every directive with a displacement `288`, `296` or `304`
off a register (`[^0-9](288|296|304)\(%r`) finds, in the functions of `pcs::merkle` (`complete`,
`LeafHasher::hash` and the rest included), only `absorb`'s above, `MerkleBuilder::new`'s (289018–289020,
before the dispatch: the `Once` word `3`, an empty lock) and `MerkleBuilder::finish`'s (289238–289252,
after the dispatch returns: `all_claimed`'s scan of the flags). The pointers to the lock that the
builder's code passes on go to `initialize` (305269) and to the drops (`finish`'s `leaq 272(%rsi)`,
289237, for `drop_glue<Progress>` from 289384, which reads the lock at `+16`…`+32` of `Progress`;
`drop_glue<OnceLock<…>>` from 305745), all after the dispatch but `initialize`.

So, in a dispatch:

- flag `g`'s byte is touched only by the `xchgb` of the claim whose block is `g`, and a tiling gives
  each block one claim, so no other claim's code reads or writes it;
- the pointer and the count are written once, inside `Once::call`, and every claim reads them only
  after reading the `Once` word `0`;
- before the `Once` word is `0`, no claim reads a flag (the `xchgb` follows the `Once` check) and no
  block is begun (`Out`, `flagsOk`).

The `Once` word is the only word of the flags that claims race on, and `Once::call` linearizes. The
allocation and the `xchgb` are therefore one step of the claim, ending with the `xchgb`, an atomic
access; the block's leaves and its nodes of the cut, up to `complete`'s first `lock xadd` on a counter,
are the next step (the task held `claimed`).
-/

namespace ProverAsm.Runtime

open NativeRustcX64 ProverAsm.Model.Merkle ProverAsm.Model.Merkle.Builder LeanVM.Parameters
  LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash ProverAsm.Statement.Commit.X64

@[expose] public section

namespace MerkleInst

open Classical

/-! ## What the sink's lemmas ask of the instance -/

section Obligations

variable {cx : Ctx} {p base : BitVec 64} {uptr : Nat → BitVec 64} {N cut : Nat} {d0 : DataMem}
  {Arena Free : BitVec 64 → Prop} {first : Nat} {fa : DataMem → BitVec 64}

/-- A claim holds only its own blocks, none at a first step. -/
theorem heldOk : MerkleHeldOk first held (Loc first) := fun _ _ hL c t hh ↦ by
  obtain ⟨pc, hpc⟩ := Option.isSome_iff_exists.mp hh
  obtain ⟨h1, h2, h3⟩ := hL.1 c t pc hpc
  exact ⟨h1, fun f rows e ↦ h3 ⟨f, rows, h2.symm.trans e⟩⟩

/-- The claims start holding nothing. -/
theorem held_l0 : ∀ c t, ¬ held (l0 c) t := fun _ _ h ↦ by simp [held, l0] at h

/-- The flags' block is the allocator's. -/
theorem flagsAt : MerkleFlagsAt cx p base uptr N cut d0 Arena Free (Out cx p d0) OutFlags (Loc first) :=
  fun _ _ _ _ hR ho ↦ by
    obtain ⟨-, -, -, hf, -⟩ := hR
    obtain ⟨hnw, har, hb⟩ := hf ho
    exact ⟨fun i hi ↦ by rw [hb i hi]; rfl, hnw, har⟩

/-- **The instance simulates the model** (`SimulatesL`): each step of a claim on one of its blocks
that no other claim holds represents the model's step of that task, given the builder's layout
(`Layout`) and the flags' address in `Arena` (`hfa`). -/
theorem simulates (hL : Layout p base uptr N cut Arena Free)
    (hfa : ∀ d, NoWrap (fa d) cx.G0 ∧ ∀ i < cx.G0, Arena (fa d + BitVec.ofNat 64 i)) :
    cx.SimulatesL (Rep cx p base uptr N cut d0 Arena Free first) held
      (cstep cx p base uptr N cut Arena fa) first := by
  intro c t ht d ls x hR hfree
  have hfree' : ∀ c', c' ≠ c → ls c' t = none := fun c' h ↦
    Option.not_isSome_iff_eq_none.mp (hfree c' h)
  cases hc : ls c t with
  | some pc => exact sim_some hL hR hc hfree'
  | none =>
    by_cases h1 : Skip cx p Arena d t
    · exact sim_skip hL hR hc hfree' h1
    · exact sim_claim hL hfa hR ht hc hfree' h1

end Obligations

end MerkleInst

end

#guard_axioms MerkleInst.heldOk
#guard_axioms MerkleInst.flagsAt
#guard_axioms MerkleInst.eff_kept
#guard_axioms MerkleInst.eff_blocks
#guard_axioms MerkleInst.simulates

end ProverAsm.Runtime
