module

public import X86.Auto.FirstNonceV
public import X86.Auto.ViewSpec
public import X86.Pilot.GrindNDefs

/-!
# `grind_from` (`Grind_from_9406dc17`, `Sequential`, `from = 0` folded in): the contract as views

`FiatShamirState::grind_from::<Sequential>(self, bits, 0)` (`crates/fiat_shamir_prover/src/lib.rs:160`), as `grind`
calls it (the binary stores `from = 0` itself and ignores RDX): RDI `self`, ESI `bits`. `0 < bits < 64` (`GrZ`
covers `bits = 0`). The frame's base copy of the state with `(0, 0)` absorbed, then the least passing nonce: batches
of 64 (`first_nonce`) below ten bits, else windows of batches (`find_first`, then the window's hit batch searched
again); the nonce absorbed into `self`, the permutation, the rate zeroed, the challenge held.

`PreV`: owned the stack below the return address down to `find_first`'s window (3488 bytes, the return slot
included) and `self`'s 232 bytes; read-only the round constants and `first_nonce`'s masks (`FirstNonce.Tabs`); the
stack aligned as at a call; no challenge held, at most four scalars pending, a passing nonce below `2 ^ 64 - 1`.
`PostV`: only those 3488 bytes and `self` written; `Some(n)` for the least passing nonce `n` and the state `Ground`
describes. With RDX zero it implies `GrindN.GFPost` (`grind`'s hypothesis on `grind_from`).
-/

namespace X86.Auto.GrindFrom

open X86 X86.Alloc X86.AllocModel X86.Pilot X86.Auto.V X86.Pilot.ProverTr X86.Pilot.GrindN
open X86.Pilot.KeccakF (rcL tbl)
open X86.Pilot.PermuteAvx2 (m0L m1L)
open X86.Pilot.AddScalar (selfOf)

@[expose] public section

section
variable [XHostV] [AllocModel]

/-- The stack the function and its callees use: down to `find_first`'s window, 3488 below the return address. -/
def S (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 3488

/-- The owned cells: the stack with the return slot, `self`. -/
def own (m : MachineData) : List Rng := [(S m, 3496), (selfOf m, 232)]
/-- The read-only cells: the round constants, the masks. -/
def ro : List Rng := [(tbl rcL, 192), (tbl m0L, 32), (tbl m1L, 32)]

/-- **The precondition as views.** -/
structure PreV (m : MachineData) : Prop where
  sep : Sep m.dmem (own m) ro
  tabs : FirstNonce.Tabs m.dmem
  sp : 3488 ≤ (rspOf m).toNat
  al : (rspOf m).toNat % 16 = 8
  df : m.df = false
  bits0 : 0 < bitsOf m
  bits : bitsOf m < 64
  ground : word m.dmem (selfOf m) = 0
  n4 : (tIn m).n ≤ 4
  ex : ∃ n, n + 1 < 2 ^ 64 ∧ passes (tIn m) (bitsOf m) n

/-- **The postcondition as views.** -/
def PostV (m m' : MachineData) : Prop :=
  PostN m m' [(S m, 3488), (selfOf m, 232)] ∧ ∃ n, IsNonce (tIn m) (bitsOf m) 0 n ∧ reg m' .rax = 1 ∧
    reg m' .rdx = BitVec.ofNat 64 n ∧ Ground m'.dmem (selfOf m) (tIn m) n

end

end

end X86.Auto.GrindFrom
