module

public import Elf.X64.Sym.Cfg.Got

/-!
# The cuts of an `ipnsort` that compares a key word

`ipnsort(v, len)` of elements of `sz` bytes compared by the word at `ko` in each (`(usize, Placement)` by `index`,
`Range<usize>` by `start`). Both compile to one shape, without a push: the frame (region 0) is the return address
alone. The cuts, with their directives:
- `entry` (0); `c0` (1): the first two elements (region 1, read only);
- `dn` (9), `up` (20): the scan of a strictly descending, or a non-descending, run at element `i` (RDX, ghost 20), its
  key's word at R8 (region 1, base ghost 22); RAX, RCX the first two keys (ghosts 18, 19), R9 the key before `i` (21);
- `fin` (33): the run is the whole slice.

A run short of the slice tail-calls the monomorph's `quicksort`; a run over the whole slice returns or reverses the
slice, as each monomorph compiles it.
-/

namespace ProverAsm.Bus.X64.Sort.IpnKey

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- The entry: the return address. -/
def entry : Cut2 := Cut2.entry 0 [] [] []

/-- The return address. -/
def retW : List Write := [⟨0, 0, 8, .var 16⟩]

/-- The callee-saved registers, which the function keeps. -/
def saved : List (Reg64 × Sym) :=
  [(.rbx, .var 1), (.rbp, .var 7), (.r12, .var 12), (.r13, .var 13), (.r14, .var 14), (.r15, .var 15)]

/-- The registers every scan cut has: RSP at the return address, the slice's length. -/
def base : List (Reg64 × Sym) := [(.rsp, .ptr 0 0), (.rsi, .var 4)] ++ saved

/-- The first two elements (region 1, at the slice). -/
def c0 (sz : Nat) : Cut2 where
  i := 1
  rs := [(17, 8), (5, 2 * sz)]
  regs := base ++ [(.rdi, .var 5)]
  words := retW
  dirty := [(0, 0, 0)]
  ro := [1]
  aliases := [(.var 5, 1, 0)]

/-- The scan's registers: the first two keys, `i`, the key before `i`, `i`'s key's word (region 1). -/
def scanR : List (Reg64 × Sym) :=
  base ++ [(.rdi, .var 5), (.rax, .var 18), (.rcx, .var 19), (.rdx, .var 20), (.r9, .var 21), (.r8, .ptr 1 0)]

/-- The scan of a strictly descending run. -/
def dn : Cut2 where
  i := 9
  rs := [(17, 8), (22, 8)]
  regs := scanR
  words := retW
  dirty := [(0, 0, 0)]
  ro := [1]

/-- The scan of a non-descending run. -/
def up : Cut2 := { dn with i := 20 }

/-- The scan's cut: a strictly descending run's, or a non-descending one's. -/
def scanCut : Bool → Cut2
  | true => dn
  | false => up

/-- The run is the whole slice: the first two keys. -/
def fin : Cut2 where
  i := 33
  rs := [(17, 8)]
  regs := base ++ [(.rdi, .var 5), (.rax, .var 18), (.rcx, .var 19)]
  words := retW
  dirty := [(0, 0, 0)]

/-! ## The edges' ghosts -/

/-- From `c0` to the scan at `2`: the first two keys, `i = 2`, the key before it, element `2`'s key's address. -/
def σ0 (sz ko : Nat) : List (Nat × Sym) :=
  [(18, .load 1 ko 8), (19, .load 1 (sz + ko) 8), (20, .lit 2), (21, .load 1 (sz + ko) 8),
    (22, .bin .add .W64 (.var 5) (.lit (2 * sz + ko)))]

/-- The scan's next step: `i + 1`, the key read, the next key's address. -/
def σ1 (sz : Nat) : List (Nat × Sym) :=
  [(20, .bin .add .W64 (.var 20) (.lit 1)), (21, .load 1 0 8), (22, .ptr 1 sz)]

/-- The quicksort's limit, as the code computes it from the length: `2 ⌊log₂ (n | 1)⌋`. -/
def limS : Sym :=
  .bin .xor .W32 (.bin .add .W32 (.un .clz .W64 (.bin .or .W64 (.var 4) (.lit 1)))
    (.un .clz .W64 (.bin .or .W64 (.var 4) (.lit 1)))) (.lit 126)

end

end ProverAsm.Bus.X64.Sort.IpnKey
