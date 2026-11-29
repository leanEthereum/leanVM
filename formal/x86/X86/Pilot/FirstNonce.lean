module

public import X86.Pilot.KeccakOutputs
public import X86.Pilot.Memcpy
public import X86.Code.F.Lanes_first_nonce
public meta import X86.Code.F.Lanes_first_nonce
public meta import X86.Sym
public meta import X86.Pilot.KeccakOutputs

/-!
# Pilot: `keccak256::lanes::first_nonce`, the prover's grinding search

`first_nonce(template, at, nonces, mask)` (`crates/keccak256/src/lanes.rs`, AVX2 lanes, the tested lane 2 fixed by the
compiler): the first nonce of the range that, written into lane `at` of the template, leaves lane 2 of the permuted
state zero under `mask`. It splats the template into four states, then for four nonces at a time copies the splat,
writes the nonces into lane `at`, runs `lanes::permute::<Avx2>` and tests lane 2 of each state.

The nonces' address depends on `at`: the walk that writes them is one per `at < 25`, decided together. The test loop
reads its state's lane by an index below 4, a bound in the walk's state.
-/

namespace X86.Pilot.FirstNonce

open X86.Sym X86.Model.Keccak X86.Code.F.Lanes_first_nonce
open X86.Pilot.KeccakF (rcL rcBytes rcBytes_length tbl lanesAt)
open X86.Pilot.PermuteAvx2 (m0L m1L maskBytes)
open X86.Pilot.KeccakOutputs (SP1 SP3 alS add_ofNat ofNat_mul_ofNat ofNat_sub_ofNat ofNat_toNat64 and_m32 permL)

@[expose] public section

/-- After the alignment: the frame from 1024 below RSP (region 0), the template (region 1). -/
def S10 : SState := (init [2752, 200] [(.rsp, .ptr 0 1024), (.rdi, .ptr 1 0)]).withAlign 0 5

/-- Back from `memset`: R13 the template, R15 zero. -/
def S20 : SState := (init [2752, 200] [(.rsp, .ptr 0 1024), (.r13, .ptr 1 0), (.r15, .lit 0)]).withAlign 0 5

/-- At the search loop's head: the work buffer at RSP + 896, the splat at RSP + 96. -/
def S39 : SState := (init [2752] [(.rsp, .ptr 0 1024), (.rdi, .ptr 0 1920), (.rsi, .ptr 0 1120)]).withAlign 0 5

/-- Back from `memcpy`, lane `a`'s address in its slot. -/
def S44 (a : Nat) : SState :=
  ((init [2752] [(.rsp, .ptr 0 1024), (.r13, .ptr 0 1920)]).withAlign 0 5).withKnownList
    [⟨0, 1040, 8, .ptr 0 (1920 + 32 * a)⟩]

/-- Back from `permute`. -/
def S62 : SState := (init [2752] [(.rsp, .ptr 0 1024), (.r13, .ptr 0 1920)]).withAlign 0 5

/-- The test loop's head: state RDX next, below 4. -/
def S75 : SState := ((init [2752] [(.rsp, .ptr 0 1024), (.r13, .ptr 0 1920)]).withAlign 0 5).withBound (.reg .rdx) 4

/-- Past an empty range. -/
def S89 : SState := init [2752] [(.rsp, .ptr 0 1024)]

-- The pushes and the alignment.
sym_walk fA := run code jumps [10] 0 SP1
-- To `memset`'s call.
sym_walk fB := run code jumps [39, 89, 106] 10 S10
-- The splat, to the loop's head, past it (an empty range) or to the bound check's trap.
sym_walk fC := run code jumps [39, 89, 106] 20 S20
-- To `memcpy`'s call.
sym_walk fD := run code jumps [39, 95] 39 S39
-- To `permute`'s call: the nonces written into lane `a`, one walk per `a`.
def fE (a : Nat) : Option (List Leaf) := run code jumps [39, 95] 44 (S44 a)
-- The tested lanes and the count, to the test loop's head.
sym_walk fF := run code jumps [75] 62 S62
-- A test: found, or the next state, or past the four to the loop's head or past it.
sym_walk fI := run code jumps [39, 75, 95] 75 S75
-- An empty range: no nonce.
sym_walk fJ := run code jumps [95] 89 S89
-- The pops and the return.
sym_walk fH := run code jumps [] 95 SP3

end

end X86.Pilot.FirstNonce
