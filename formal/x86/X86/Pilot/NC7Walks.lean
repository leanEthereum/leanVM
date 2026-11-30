module

public import X86.Spec.Kit
public import X86.Model.Keccak
public import X86.Pilot.Along
public import X86.Code.F.New_call_d2ffa4e2
public meta import X86.Code.F.New_call_d2ffa4e2
public meta import X86.Sym

/-!
# `New_call_7`'s walks: the pool task of `keccak_gkr::witness::run_blocks`

`parallel::map_collect(held, |g| run_block(depth, inputs, g, keep))` (`keccak_gkr/src/witness.rs`) over the task
range `s..e`: for each `g`, `run_block` with `linear` (θ, ρ, π), `along` (χ's neighbours) and ι inlined, its
`Vec<u64>` written to `out + 24 g`. The frame is 41656 bytes below the six pushes (a stack probe of ten pages): the
inputs' rows at 176, θ's `C` at 696 and `D` at 21176 (frame offsets; region offset `f + 8`).

Walks, by directive index: the prologue to the task head (58) or the exit (593); the head to the two `calloc`s; the
inputs' transposes, committed (heads 111, 121, a turn at 137, its load at 142) or by rows (183, 190, 205, 196), each
to `transpose64` and its 64 stores; the output's `calloc` (`keep`, or `24 / depth` after the `DIV` at 274); the round
head (314) to `memset`, `C` by `x` (327), `D` by `x` (366), ρ and π by lane (406), χ (446, two `along`s, 457, a
turn per word at 469, the lane's end at 477), ι by round (484), the round's end (518, 533, the `DIV`s at 544 and
589), the output's slots (548, 551, 556, 567, 578), the round loop's latch (306), the two `free`s and the task's end
(44).
-/

namespace X86.Pilot.NC7Walks

open X86.Sym X86.Model.Keccak X86.Code.F.New_call_d2ffa4e2

@[expose] public section

/-! ## The tables -/

def rcL : Label := ".Lanon.41ab8dc54bea"
def rhoL : Label := ".Lanon.3c261df934b0"
def piL : Label := ".Lanon.5422b9b06bc6"

/-- `n` little-endian bytes of `c`. -/
def leBytes (n c : Nat) : List UInt8 := (List.range n).map fun i => UInt8.ofNat (c / 2 ^ (8 * i))

def rcBytes : List UInt8 := keccakRC.flatMap fun c => leBytes 8 c.toNat
def rhoBytes : List UInt8 := keccakRho.flatMap (leBytes 4)
def piBytes : List UInt8 := (List.range 25).flatMap fun i => leBytes 8 (keccakPi i)

/-- The tables' entries as literals: round constants (region `r`), ρ's rotations, π's targets. -/
def rcKnown (r : Nat) : List Write := (List.range 24).map fun j => ⟨r, 8 * j, 8, .lit (keccakRC.getD j 0).toNat⟩
def rhoKnown (r : Nat) : List Write := (List.range 25).map fun j => ⟨r, 4 * j, 4, .lit (keccakRho.getD j 0)⟩
def piKnown (r : Nat) : List Write := (List.range 25).map fun j => ⟨r, 8 * j, 8, .lit (keccakPi j)⟩

theorem rc_ok : knownOk 2 rcBytes (rcKnown 2) = true := by decide +kernel
theorem rho_ok : knownOk 4 rhoBytes (rhoKnown 4) = true := by decide +kernel
theorem pi_ok : knownOk 3 piBytes (piKnown 3) = true := by decide +kernel

/-! ## The states -/

/-- The frame from 8 below the body's RSP (region 0): its calls' return slot, the locals, the saves and the return
address. -/
def SF : SState := init [41720] [(.rsp, .ptr 0 8)]
/-- The entry: the frame (0), the closure (1). -/
def SE : SState := init [41720, 32] [(.rsp, .ptr 0 41712), (.rdi, .ptr 1 0)]
/-- A task's head: the frame, `depth` (1), `inputs` (2), `keep` (3), at the closure's pointers. -/
def ST : SState := (((init [41720, 8, 32, 1] [(.rsp, .ptr 0 8)]).withAlias (.load 0 144 8) 1 0).withAlias
  (.load 0 136 8) 2 0).withAlias (.load 0 128 8) 3 0
/-- `rows[i]` at `rsp + rdx + 176`. -/
def rowS : Sym := .bin .add .W64 (.bin .add .W64 (.reg .rsp) (.reg .rdx)) (.lit 176)
/-- An input turn: `rows[i]` (0). -/
def SK : SState := (init [8] []).withAlias rowS 0 0
/-- A committed input's load: `rows[i]` (0), the word at `r15 + rdx` (1). -/
def SK2 : SState := ((init [8, 8] []).withAlias rowS 0 0).withAlias (.bin .add .W64 (.reg .r15) (.reg .rdx)) 1 0
/-- An instance's lane by rows: `rows[i]` (0), the word at RCX (1). -/
def SR2 : SState := ((init [8, 8] []).withAlias rowS 0 0).withAlias (.reg .rcx) 1 0
/-- The frame and a column of the state at a register (1): 64 words, 64 bytes apart. -/
def SCol (q : Reg64) : SState := (init [41720, 4040] [(.rsp, .ptr 0 8)]).withAlias (.reg q) 1 0
/-- The frame and the state (1). -/
def SS : SState := init [41720, 102400] [(.rsp, .ptr 0 8), (.r12, .ptr 1 0)]
/-- `C`'s turn `x`. -/
def SC (x : Nat) : SState :=
  init [41720, 102400] [(.rsp, .ptr 0 8), (.r12, .ptr 1 0), (.rcx, .lit x), (.rax, .ptr 1 (20512 + 4096 * x))]
/-- The magic multiplier of a division by 5. -/
def mag5 : Nat := 14757395258967641293
/-- `D`'s setup and its turn `x`. -/
def SD0 : SState := init [41720] [(.rsp, .ptr 0 8), (.rbp, .ptr 0 21216), (.rbx, .lit 0), (.r15, .lit mag5)]
def SD (x : Nat) : SState := init [41720] [(.rsp, .ptr 0 8), (.rsi, .lit x), (.rdx, .lit (x + 4)),
  (.rax, .ptr 0 (17088 + 4096 * x)), (.rcx, .ptr 0 (21216 + 4096 * x)), (.rbx, .lit 0), (.r15, .lit mag5)]
/-- ρ and π's lane `l`: the frame, the state (1), `u` (2, at frame word 32), π's (3) and ρ's (4) tables. -/
def SP (l : Nat) : SState := (((init [41720, 102400, 102400, 200, 100]
  [(.rsp, .ptr 0 8), (.rdx, .lit l), (.rax, .ptr 0 (21216 + 4096 * l)), (.rcx, .ptr 1 (32 + 4096 * l)),
    (.r12, .ptr 1 0), (.r15, .lit mag5)] [(piL, 3), (rhoL, 4)]).withKnownList [⟨0, 40, 8, .ptr 2 0⟩]).withKnownList
  (piKnown 3)).withKnownList (rhoKnown 4)
/-- χ's turn at word `rcx`: `u`'s lane (0, at RBX), its neighbours (1 at R13, 2 at RAX), the state's lane (3, at
RBP), each word at `+ rcx`. -/
def SQ : SState := ((((init [8, 8, 8, 8] []).withAlias (.bin .add .W64 (.reg .rbx) (.reg .rcx)) 0 0).withAlias
  (.bin .add .W64 (.reg .r13) (.reg .rcx)) 1 0).withAlias (.bin .add .W64 (.reg .rax) (.reg .rcx)) 2 0).withAlias
  (.bin .add .W64 (.reg .rbp) (.reg .rcx)) 3 0
/-- The address of round `r`'s constant as ι reads it. -/
def rcS (r : Nat) : Sym := .bin .add .W64 (.lit (8 * (r + 1))) (.bin .sub .W64 (.label rcL) (.lit 16))
/-- ι of round `r`: the frame, the state (1), the round constants (2). -/
def SI (r : Nat) : SState := (((init [41720, 102400, 192] [(.rsp, .ptr 0 8), (.r10, .lit r)]).withKnownList
  [⟨0, 72, 8, .ptr 1 0⟩]).withAlias (rcS r) 2 (8 * (r - 1))).withKnownList (rcKnown 2)
/-- The task's end: the frame, the output's slot `out + 8 rbx` (1). -/
def SO : SState := (init [41720, 24] [(.rsp, .ptr 0 8)]).withAlias
  (.bin .add .W64 (.load 0 120 8) (.bin .mul .W64 (.reg .rbx) (.lit 8))) 1 0

/-! ## The walks -/

sym_walk wE := run code jumps [58, 593] 0 SE
sym_walk wF2 := run code jumps [] 42 SF
sym_walk wG := run code jumps [58, 593] 44 SO
/-! ## The prologue, the exit and the task head, decided -/

/-- The saves, from region offset 41664: RBX, R12, R13, R14, R15, RBP. -/
def saves : List Reg64 := [.rbx, .r12, .r13, .r14, .r15, .rbp]

/-- The walks by an index the proof fixes: `C`'s and `D`'s `x`, ρ and π's lane, ι's round. -/
def wC (x : Nat) : Option (List Leaf) := run code jumps [327] 327 (SC x)
def wD (x : Nat) : Option (List Leaf) := run code jumps [366, 406] 366 (SD x)
def wP (l : Nat) : Option (List Leaf) := run code jumps [406, 446] 406 (SP l)
def wI (r : Nat) : Option (List Leaf) := run code jumps [518] 484 (SI r)

end

end X86.Pilot.NC7Walks
