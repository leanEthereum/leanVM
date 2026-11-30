module

public import X86.Spec.Kit
public import X86.Spec.CallStep
public import X86.Code.F.New_call_b312df2e
public meta import X86.Code.F.New_call_b312df2e
public meta import X86.Sym

/-!
# The walks of `product::polynomial`'s pool task (`New_call_3`): the item loop

`for_each`'s task over the items `s..e` of `map_collect` (`crates/stable_prover/parallel/src/lib.rs`), each item `i`
the fold of `fold_reduce` over `block(i, n_tasks, blocks)` from `(Vec::new(), vec![Acc8::ZERO; 192])`, its fold
`product::polynomial`'s closure #1 (`crates/stable_prover/keccak_gkr/src/product.rs`), written to `out[i]`.

Region 0 is the frame from `F`, 35584 bytes, RSP at offset 32 after the prologue (frame offset = RSP offset + 32),
32-byte aligned; region 1 the pushes and the return address (RBP at its offset 40). Frame words: 56 the bits' pointer,
64 their capacity, 72 `i`, 80 the sums' pointer, 88 the fold's closure, 96 the task, 112 `out`, 120 `&blocks`, 128
`&n_tasks`, 136 `e`, 144 the block's end; 448 the broadcast constant (32 bytes), 10984 `posix_memalign`'s slot. The
prologue probes the stack one page at a time (`wP`, unrolled).
-/

namespace X86.Pilot.NC3Walks

open X86.Sym X86.Code.F.New_call_b312df2e

@[expose] public section

def blockL : Label := "_RNvCs6Asrera4wPK_15stable_parallel5block"
def onesL : Label := ".LCPI.Product_block_sums_9273493d.0"

/-- The registers `qs` kept. -/
def kp (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

/-- The frame (RSP at offset 32), the pushes, then regions `rs`. -/
def fr (rs : List Nat) (known : List (Reg64 × Sym) := []) : SState :=
  (init (35584 :: 56 :: rs) ((.rsp, .ptr 0 32) :: (.rbp, .ptr 1 40) :: known)).withAlign 0 5
def frOk (S : SState) : Bool := S.reg .rsp == some (.ptr 0 32) && S.reg .rbp == some (.ptr 1 40)
def callOk (S : SState) : Bool := S.reg .rsp == some (.ptr 0 24) && S.reg .rbp == some (.ptr 1 40)
def pops : List (Reg64 × Nat) := [(.rbx, 0), (.r12, 8), (.r13, 16), (.r14, 24), (.r15, 32), (.rbp, 40)]
def exitOk (S : SState) : Bool := S.reg .rsp == some (.ptr 1 56) && popsOk S 1 pops

/-- The item's registers: RBX, R13 and R14 the fold's scratch pointers. -/
def itOk (S : SState) : Bool :=
  S.reg .rbx == some (.ptr 0 480) && S.reg .r13 == some (.ptr 0 544) && S.reg .r14 == some (.ptr 0 512)

/-! ## The prologue -/

def SE : SState := init [56] [(.rsp, .ptr 0 48)]
sym_walk wE := run code jumps [10] 0 SE

def alS : Sym := .bin .sub .W64 (.bin .and .W64 (.ptr 0 0) (.lit 18446744073709551584)) (.lit 32)

theorem wE_ret : (loadSym wE.S0.mem 0 48 8 == .load 0 48 8) = true := by decide +kernel

/-- From the aligned frame's top: the page probes, then the closure's words (region 2) and the broadcast constant
(region 3, at `onesL`). -/
def SP : SState :=
  (init [35584, 56, 40, 8] [(.rsp, .ptr 0 35552), (.rbp, .ptr 1 40), (.rdi, .ptr 2 0)] [(onesL, 3)]).withAlign 0 5
sym_walk wP := run code jumps [36, 403] 10 SP

def cP : SBool := .not (.cmp .ult .W64 (.reg .rsi) (.reg .rdx))

/-! ## An item -/

/-- The item's head: `posix_memalign(&slot, 32, 49152)` for the sums. -/
def SI : SState := fr []
sym_walk wI := run code jumps [] 36 SI

/-- Back from `posix_memalign`: the traps on failure or null, else `memset` of the sums. -/
def SQ : SState := fr []
sym_walk wA := run code jumps [] 43 SQ

/-- Back from `memset`: `block(i, n_tasks, blocks)`, `n_tasks` (region 2) and `blocks` (3) through the frame. -/
def SM : SState := ((fr [8, 8]).withAlias (.load 0 128 8) 2 0).withAlias (.load 0 120 8) 3 0
sym_walk wM := run code jumps [] 52 SM

/-- Back from `block`: the first task's head, or the output of an empty fold. -/
def SB : SState := fr []
sym_walk wB := run code jumps [67, 385] 58 SB

def cB : SBool := .not (.cmp .ult .W64 (.reg .rax) (.reg .rdx))

/-! ## The output -/

/-- `out[i]`'s address. -/
def slS : Sym :=
  .bin .add .W64 (.load 0 112 8) (.bin .shl .W64 (.bin .add .W64 (.load 0 72 8) (.bin .mul .W64 (.load 0 72 8)
    (.lit 2))) (.lit 4))

/-- The fold's end: `out[i] = (bits, sums)` (region 2), then the next item or the exit (one state). -/
def SN : SState := (fr [48]).withAlias slS 2 0
def cN : SBool := .not (.cmp .eq .W64 (.bin .add .W64 (.load 0 72 8) (.lit 1)) (.load 0 136 8))

/-- The exit: RSP from RBP, the pops, the return. -/
def SX : SState := fr []
end

end X86.Pilot.NC3Walks
