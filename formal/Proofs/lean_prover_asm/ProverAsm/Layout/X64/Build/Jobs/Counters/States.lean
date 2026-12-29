module

public import ProverX64V3Clmul.Pool.Basic
public import Elf.X64.Sym.Walk
public import Bridge.ProverX64V3Clmul.Code.Witness.Closure5Closure3Closure0

/-!
# The bytecode counters' trampoline: its cuts (x86-64)

The trampoline of `layout::build`'s bytecode counters (`parallel::fill`'s closure,
`Closure5Closure3Closure0.code`) is run by walks of the symbolic executor (`Elf.X64.Sym.Walk`) from
cut to cut. The cuts (directive indices of `code`):

- `21` (`L2`): a task's head;
- `74` (`L9`): a slot of the task's chunk;
- the panic blocks (`panics`), which no claim reaches (`CountersBound`, a positive width): `97` (`gpow`'s index out of
  bounds), `102` (`bytecode_count`'s), `106` (a chunk width of zero).

The `div`s at `34` and `44` are `stuck` leaves, which `step_div` runs.

Each walk starts from a symbolic state with the frame as region `0`: the 56 bytes from 8 below the
five pushes (where a panic's call pushes its return address) to the return address, so that RSP
after the pushes is the region's offset `8`.
-/

namespace ProverAsm.Layout.X64.Build.Jobs.Counters

open NativeRustcX64 NativeRustcX64.Sym

@[expose] public section

/-- The panic blocks: `panic_bounds_check` (`97`, `102`) and `panic_const_div_by_zero` (`106`). -/
def panics : List Nat := [97, 102, 106]

/-- The walks' cuts. -/
def cuts : List Nat := [21, 74] ++ panics

/-- At the entry: region 0 the frame from 48 below RSP (RSP at its offset 48), region 1 the job's
data word (RDI), read-only. -/
def entryS : SState := initRo [1] [56, 8] [(.rsp, .ptr 0 48), (.rdi, .ptr 1 0)]

/-- At a task's head: the frame; region 1 the environment's two words at `e` (R11), region 2 the
view `v` (the second), region 3 the word at `e0` (the first), region 4 the two words at `f`, region
5 the word at `g`, region 6 the chunk width's word at `h`, region 7 the two words at `k`, region 8
the trace's `bytecode_count` buffer and length (`tr + 200`). -/
def taskS : SState :=
  initRo [1, 2, 3, 4, 5, 6, 7, 8] [56, 16, 24, 8, 16, 8, 8, 16, 16] [(.rsp, .ptr 0 8), (.r11, .ptr 1 0)]
    [] [] [(.load 1 8 8, 2, 0), (.load 1 0 8, 3, 0), (.load 3 0 8, 4, 0), (.load 4 0 8, 5, 0),
      (.load 4 8 8, 6, 0), (.load 5 0 8, 7, 0), (.load 7 8 8, 8, -200)]

/-- The address of `bytecode_count[i]`: its buffer plus `4·RDI`. -/
def bcAddr : Sym := .bin .add .W64 (.load 1 0 8) (.bin .mul .W64 (.reg .rdi) (.lit 4))

/-- The address of `gpow[bytecode_count[i]]`: its buffer plus `8` times the count. -/
def gAddr : Sym := .bin .add .W64 (.load 3 0 8) (.bin .mul .W64 (.load 2 0 4) (.lit 8))

/-- The slot's address: the chunk's (R12) plus the slot's offset in it (R13). -/
def slotAddr : Sym := .bin .add .W64 (.reg .r12) (.reg .r13)

/-- At a slot: the frame, `bytecode_count`'s buffer and length (region 1), the count (region 2),
`gpow`'s buffer and length (region 3), `gpow`'s word (region 4), the slot (region 5, written). -/
def slotS : SState :=
  initRo [1, 2, 3, 4] [56, 16, 4, 16, 8, 8] [(.rsp, .ptr 0 8), (.r15, .ptr 1 (-200)), (.rdx, .ptr 3 (-8))]
    [] [] [(bcAddr, 2, 0), (gAddr, 4, 0), (slotAddr, 5, 0)]

/-- Whether `S` holds each of `rs` as its atom. -/
def keepsAll (S : SState) (rs : List Reg64) : Bool := rs.all fun r ↦ S.reg r == some (.reg r)

/-- The `ret`'s pops: the callee-saved registers from the frame, the writes `ws`. -/
def popped (S : SState) (ws : List Write) : Bool :=
  S.reg .rsp == some (.ptr 0 56) && S.reg .rbx == some (.load 0 8 8) &&
    S.reg .r12 == some (.load 0 16 8) && S.reg .r13 == some (.load 0 24 8) &&
    S.reg .r14 == some (.load 0 32 8) && S.reg .r15 == some (.load 0 40 8) &&
    S.reg .rbp == some (.reg .rbp) && S.mem == ws

end

end ProverAsm.Layout.X64.Build.Jobs.Counters
