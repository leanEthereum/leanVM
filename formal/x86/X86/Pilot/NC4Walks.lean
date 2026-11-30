module

public import X86.Spec.Kit
public import X86.Spec.CallStep
public import X86.Code.F.New_call_abe710e4
public meta import X86.Code.F.New_call_abe710e4
public meta import X86.Sym

/-!
# The walks of `skip::sums`' pool task (`New_call_4`): the task loop

`for_each`'s task over the items `s..e` of `map_collect` (`crates/stable_prover/parallel/src/lib.rs`), each item `i`
the fold of `fold_reduce` over `block(i, n_tasks, blocks)` from `[F128Unreduced::ZERO; 162]`, its fold
`skip::sums`' closure #1 (`crates/stable_prover/keccak_gkr/src/skip.rs`), written to `out[i]`.

Region 0 is the frame from `F`, 92032 bytes, RSP at offset 32 after the prologue (frame offset = RSP offset + 32),
32-byte aligned; region 1 the pushes and the return address (RBP at its offset 40). Frame words: 32 the fold's closure,
40 the block's end, 48 `&blocks`, 56 `i`, 80 `&n_tasks`, 88 `out`, 96 `e`; 1568 the accumulator (5184 bytes), 6752 the
fold's scratch and the copy of the accumulator. The prologue probes the stack one page at a time (`wP`, unrolled).
-/

namespace X86.Pilot.NC4Walks

open X86.Sym X86.Code.F.New_call_abe710e4

@[expose] public section

def blockL : Label := "_RNvCs6Asrera4wPK_15stable_parallel5block"

/-- The registers `qs` kept. -/
def kp (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

/-- The frame (RSP at offset 32), the pushes, then regions `rs`. -/
def fr (rs : List Nat) (known : List (Reg64 × Sym) := []) : SState :=
  (init (92032 :: 56 :: rs) ((.rsp, .ptr 0 32) :: (.rbp, .ptr 1 40) :: known)).withAlign 0 5
def frOk (S : SState) : Bool := S.reg .rsp == some (.ptr 0 32) && S.reg .rbp == some (.ptr 1 40)
def callOk (S : SState) : Bool := S.reg .rsp == some (.ptr 0 24) && S.reg .rbp == some (.ptr 1 40)
def pops : List (Reg64 × Nat) := [(.rbx, 0), (.r12, 8), (.r13, 16), (.r14, 24), (.r15, 32), (.rbp, 40)]
def exitOk (S : SState) : Bool := S.reg .rsp == some (.ptr 1 56) && popsOk S 1 pops

/-! ## The prologue -/

def SE : SState := init [56] [(.rsp, .ptr 0 48)]
sym_walk wE := run code jumps [10] 0 SE

def alS : Sym := .bin .sub .W64 (.bin .and .W64 (.ptr 0 0) (.lit 18446744073709551584)) (.lit 32)

theorem wE_ok : (wE.S0.reg .rsp == some alS && wE.S0.reg .rbp == some (.ptr 0 40) && kp wE.S0 [.rdi, .rsi, .rdx] &&
    [0, 1, 2, 3, 4, 5].all (fun i => loadSym wE.S0.mem 0 (8 * i) 8 ==
      .reg ([Reg64.rbx, .r12, .r13, .r14, .r15, .rbp].getD i .rax)) &&
    writesWithin wE.S0 [(0, 0, 48)] && wE.S0.regions == [56]) = true := by decide +kernel

theorem wE_ret : (loadSym wE.S0.mem 0 48 8 == .load 0 48 8) = true := by decide +kernel

/-- From the aligned frame's top: the page probes, then the closure's words (region 2). -/
def SP : SState :=
  (init [92032, 56, 40] [(.rsp, .ptr 0 92000), (.rbp, .ptr 1 40), (.rdi, .ptr 2 0)]).withAlign 0 5
sym_walk wP := run code jumps [32, 516] 10 SP

def cP : SBool := .not (.cmp .ult .W64 (.reg .rsi) (.reg .rdx))

theorem wP_ok : (frOk wP.S0 && writesWithin wP.S0 [(0, 0, 92032)] && wP.S0.regions == [92032, 56, 40] &&
    frOk wP.S1 && wP.S1.reg .rbx == some (.reg .rsi) && wP.S1.reg .r12 == some (.lit 0) &&
    wP.S1.reg .r13 == some (.ptr 0 1568) && wP.S1.reg .r14 == some (.load 2 8 8) &&
    wP.S1.reg .r15 == some (.load 2 16 8) && loadSym wP.S1.mem 0 32 8 == .load 2 24 8 &&
    loadSym wP.S1.mem 0 80 8 == .load 2 8 8 && loadSym wP.S1.mem 0 88 8 == .load 2 32 8 &&
    loadSym wP.S1.mem 0 96 8 == .reg .rdx && writesWithin wP.S1 [(0, 0, 92032)] &&
    wP.S1.regions == [92032, 56, 40]) = true := by decide +kernel

/-! ## An item -/

/-- The item's head: `memset` of the accumulator. -/
def SI : SState := fr []
sym_walk wI := run code jumps [] 32 SI

theorem wI_ok : (callOk wI.S0 && wI.S0.reg .rdi == some (.reg .r13) && wI.S0.reg .rsi == some (.lit 0) &&
    wI.S0.reg .rdx == some (.lit 5184) && kp wI.S0 [.rbx, .r12, .r13, .r14, .r15] &&
    writesWithin wI.S0 [(0, 24, 32)] && wI.S0.regions == [92032, 56]) = true := by decide +kernel

/-- Back from `memset`: `block(i, n_tasks, blocks)`, `n_tasks` (region 2) and `blocks` (3) through R14 and R15. -/
def SM : SState := ((fr [8, 8]).withAlias (.reg .r14) 2 0).withAlias (.reg .r15) 3 0
sym_walk wM := run code jumps [] 37 SM

theorem wM_ok : (callOk wM.S0 && wM.S0.reg .rdi == some (.reg .rbx) && wM.S0.reg .rsi == some (.load 2 0 8) &&
    wM.S0.reg .rdx == some (.load 3 0 8) && kp wM.S0 [.rbx, .r12, .r13, .r14, .r15] &&
    writesWithin wM.S0 [(0, 24, 32)] && wM.S0.regions == [92032, 56, 8, 8]) = true := by decide +kernel

/-- Back from `block`: the first task's head, or the copies of an empty fold. -/
def SB : SState := fr []
sym_walk wB := run code jumps [48, 495] 41 SB

def cB : SBool := .not (.cmp .ult .W64 (.reg .rax) (.reg .rdx))

theorem wB_ok : (frOk wB.S0 && wB.S0.reg .r14 == some (.reg .r15) && kp wB.S0 [.rbx, .r12] && writesWithin wB.S0 [] &&
    frOk wB.S1 && wB.S1.reg .r8 == some (.reg .rax) && wB.S1.reg .r14 == some (.reg .r15) && kp wB.S1 [.rbx, .r12] &&
    loadSym wB.S1.mem 0 40 8 == .reg .rdx && loadSym wB.S1.mem 0 48 8 == .reg .r15 &&
    loadSym wB.S1.mem 0 56 8 == .reg .rbx && writesWithin wB.S1 [(0, 40, 64)] &&
    wB.S0.regions == [92032, 56] && wB.S1.regions == [92032, 56]) = true := by decide +kernel

/-! ## The output -/

/-- The fold's end: the accumulator copied to 6728. -/
def SC : SState := fr []
sym_walk wC := run code jumps [] 495 SC

def slS : Sym := .bin .add .W64 (.load 0 88 8) (.bin .mul .W64 (.reg .rbx) (.lit 5184))

theorem wC_ok : (callOk wC.S0 && wC.S0.reg .rbx == some slS && wC.S0.reg .rdi == some (.ptr 0 6752) &&
    wC.S0.reg .rsi == some (.ptr 0 1568) && wC.S0.reg .rdx == some (.lit 5184) &&
    wC.S0.reg .r13 == some (.ptr 0 1568) && wC.S0.reg .r14 == some (.bin .add .W64 (.reg .rbx) (.lit 1)) &&
    wC.S0.reg .r15 == some (.reg .r14) && kp wC.S0 [.r12] && writesWithin wC.S0 [(0, 24, 32)] &&
    wC.S0.regions == [92032, 56]) = true := by decide +kernel

/-- Back from the first copy: the copy into `out[i]`. -/
def SD : SState := fr []
sym_walk wD := run code jumps [] 507 SD

theorem wD_ok : (callOk wD.S0 && wD.S0.reg .rbx == some (.reg .r14) && wD.S0.reg .rdi == some (.reg .rbx) &&
    wD.S0.reg .rsi == some (.ptr 0 6752) && wD.S0.reg .rdx == some (.lit 5184) &&
    wD.S0.reg .r14 == some (.load 0 80 8) && kp wD.S0 [.r12, .r13, .r15] && writesWithin wD.S0 [(0, 24, 32)] &&
    wD.S0.regions == [92032, 56]) = true := by decide +kernel

/-- Back from the second copy: the next item, or the exit. -/
def SN : SState := fr []
sym_walk wN := run code jumps [32, 516] 513 SN

def cN : SBool := .not (.cmp .eq .W64 (.reg .rbx) (.load 0 96 8))

theorem wN_ok : (frOk wN.S0 && kp wN.S0 [.rbx, .r12, .r13, .r14, .r15] && writesWithin wN.S0 [] &&
    wN.S0.regions == [92032, 56]) = true := by decide +kernel

/-- The exit: RSP from RBP, the pops, the return. -/
def SX : SState := fr []
sym_walk wX := run code jumps [] 516 SX

theorem wX_ok : (exitOk wX.S0 && writesWithin wX.S0 [] && wX.S0.regions == [92032, 56]) = true := by decide +kernel

end

end X86.Pilot.NC4Walks
