module

public import ProverX64V3Clmul.KeccakGkr.Prove.Cuts

/-!
# `Witness::prove`'s cuts after `open` (x86-64)

From `open`'s return (directive `2046`) the function drops the disabled `Opening` span (`2048`),
frees the last claim's point and weights (`2052`, `2057`), the first claim's point (`2062`) and
weights' clone (`2065`) and the segment (`2069`), and returns (`2078`). The opening (region `1`)
is written (by `open`).

The ghosts: `70`, `71` the last claim's point's capacity and buffer (code offsets `1032`, `1040`),
`72`, `73` its weights' (`1056`, `1064`); `39`, `38` the first claim's point's (`64`, R12), `43` the
weights' clone (`152`), `35`, `36` the segment's (`472`, `0`).
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- The cuts' common fields after `open`: `base`'s, the opening written. -/
def tbase (i : Nat) (regs : List (Reg64 × Sym)) (words : List Write) (ret : Nat := 0) : Cut2 :=
  let c := base i regs words ret
  { c with dirty := c.dirty ++ [(1, 0, 48)] }

/-- The blocks' words the drops read (code offset `o` is region `0`'s `o + 16`). -/
def dropWords : List Write :=
  [⟨0, 1048, 8, .var 70⟩, ⟨0, 1056, 8, .var 71⟩, ⟨0, 1072, 8, .var 72⟩, ⟨0, 1080, 8, .var 73⟩,
    ⟨0, 80, 8, .var 39⟩, ⟨0, 168, 8, .var 43⟩, ⟨0, 488, 8, .var 35⟩, ⟨0, 16, 8, .var 36⟩]

/-- `open`'s stack arguments' region (`8`, ghost `75`): the `32` bytes below the frame's region,
which hold `&eq`, `&claim`, the call's return address and `8` unused bytes (`push %rbp` writes
region `0`). A leaf names them by RSP's offsets in the frame's region (`ptr 0 (-8)` …), which the
aliases place there. -/
def argAliases : List (Sym × Nat × Int) :=
  [(.ptr 0 (-8), 8, 24), (.ptr 0 (-16), 8, 16), (.ptr 0 (-24), 8, 8)]

/-- The words `open`'s arguments are loaded from: `&out` (code `536`), `ps` (`232`), `n_log`
(`216`), `depth` (`160`), `committed`'s pointer (`464`) and length (`312`), the first claim's
point's buffer (`8`), the span's tag (`88`). -/
def openWords : List Write :=
  dropWords ++ [⟨0, 552, 8, .ptr 1 0⟩, ⟨0, 248, 8, .ptr 3 0⟩, ⟨0, 232, 8, .var 31⟩,
    ⟨0, 176, 8, .var 30⟩, ⟨0, 480, 8, .var 2⟩, ⟨0, 328, 8, .var 8⟩, ⟨0, 24, 8, .var 38⟩,
    ⟨0, 104, 8, .lit 2⟩]

/-- **Before `open`'s call** (directive `2032`): RBP the moved `AtInstance` (code `576`), RBX the
last claim (code `1032`); the arguments' region born. -/
def c2032 : Cut2 :=
  let c := tbase 2032 [(.rbp, .ptr 0 592), (.rbx, .ptr 0 1048)] openWords 2046
  let c' : Cut2 := { c with rs := c.rs ++ [(75, 32)], born := [8], dirty := c.dirty ++ [(8, 0, 32)] }
  { c' with toCut := { c'.toCut with aliases := argAliases } }

/-- **After `open`** (directive `2046`): RSP `32` below the frame's (the stack arguments and their
padding), R12 the first claim's point's buffer, the span disabled (code offset `88`: the tag
`2`). -/
def c2046 : Cut2 :=
  let c := tbase 2046 [(.r12, .var 38)] (dropWords ++ [⟨0, 104, 8, .lit 2⟩]) 2049
  { c with regs := (.rsp, .ptr 0 (-16)) :: c.regs.tail }

/-- **After the span's drop** (`2049`). -/
def c2049 : Cut2 := tbase 2049 [(.r12, .var 38)] dropWords 2053

/-- **The last claim's point dropped** (`2053`). -/
def c2053 : Cut2 := tbase 2053 [(.r12, .var 38)] dropWords 2058

/-- **Its weights dropped** (`2058`). -/
def c2058 : Cut2 := tbase 2058 [(.r12, .var 38)] dropWords 2063

/-- **The first claim's point dropped** (`2063`). -/
def c2063 : Cut2 := tbase 2063 [] dropWords 2066

/-- **The weights' clone dropped** (`2066`). -/
def c2066 : Cut2 := tbase 2066 [] dropWords 2070

/-- **The segment dropped** (`2070`): the epilogue next. -/
def c2070 : Cut2 := tbase 2070 [] dropWords

end

end ProverX64V3Clmul.KeccakGkr.Prove
