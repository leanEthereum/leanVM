module

public import ProverX64V3Clmul.KeccakGkr.Prove.TailCuts

/-!
# `Witness::prove`'s layer loop: its cuts (x86-64)

The loop (directives `1984` to `2011`) and the scratch's drops after it (`2012` to `2020`), to the
cut before `open`'s call (`c2032`). Each iteration calls `prove_layer(out, ps, self, scratch, step,
claim)` with the result at code offset `576` and the claim at `1032`, drops the claim's point and
weights (`free` through R12), moves the result into the claim (`memcpy` of `456` bytes) and counts
the step (R15).

The ghosts (code offset `o` is region `0`'s `o + 16`): `76` the step; `77`, `78` the scratch table's
capacity and buffer (code `240`, `248`, `128`); `79`, `80` the pads' (code `264`, `272`, `416`); `81`
to `89` the moved `AtInstance` (code `344`: its three `Vec`s); `51` to `53` `eq`'s `Vec` (code `496`);
`70` to `73` the claim's capacities and buffers, read back after `memcpy` rewrites them.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- The words the loop keeps: `open`'s arguments (as `openWords`, without the span tag), `self`
(code `544`), `eq`'s and the `AtInstance`'s `Vec`s, the scratch's; the claim's (`70` to `73`). -/
def loopWords : List Write :=
  [⟨0, 552, 8, .ptr 1 0⟩, ⟨0, 248, 8, .ptr 3 0⟩, ⟨0, 232, 8, .var 31⟩, ⟨0, 176, 8, .var 30⟩,
    ⟨0, 480, 8, .var 2⟩, ⟨0, 328, 8, .var 8⟩, ⟨0, 560, 8, .ptr 2 0⟩, ⟨0, 24, 8, .var 38⟩,
    ⟨0, 80, 8, .var 39⟩, ⟨0, 168, 8, .var 43⟩, ⟨0, 488, 8, .var 35⟩, ⟨0, 16, 8, .var 36⟩,
    ⟨0, 512, 8, .var 51⟩, ⟨0, 520, 8, .var 52⟩, ⟨0, 528, 8, .var 53⟩,
    ⟨0, 360, 8, .var 81⟩, ⟨0, 368, 8, .var 82⟩, ⟨0, 376, 8, .var 83⟩,
    ⟨0, 384, 8, .var 84⟩, ⟨0, 392, 8, .var 85⟩, ⟨0, 400, 8, .var 86⟩,
    ⟨0, 408, 8, .var 87⟩, ⟨0, 416, 8, .var 88⟩, ⟨0, 424, 8, .var 89⟩,
    ⟨0, 256, 8, .var 77⟩, ⟨0, 264, 8, .var 78⟩, ⟨0, 272, 8, .var 77⟩,
    ⟨0, 280, 8, .var 79⟩, ⟨0, 288, 8, .var 80⟩, ⟨0, 296, 8, .var 79⟩,
    ⟨0, 144, 8, .var 78⟩, ⟨0, 432, 8, .var 80⟩,
    ⟨0, 1048, 8, .var 70⟩, ⟨0, 1056, 8, .var 71⟩, ⟨0, 1072, 8, .var 72⟩, ⟨0, 1080, 8, .var 73⟩]

/-- The loop's registers: the result (code `576`), the scratch (`240`), the claim (`1032`), `free`,
the step, the table's capacity. -/
def loopRegs : List (Reg64 × Sym) :=
  [(.rbp, .ptr 0 592), (.r14, .ptr 0 256), (.rbx, .ptr 0 1048), (.r12, .label "free"),
    (.r15, .var 76), (.r13, .var 77)]

/-- **The loop's head** (directive `1992`). -/
def c1992 : Cut2 := tbase 1992 loopRegs loopWords 2002

/-- **After `prove_layer`** (directive `2002`). -/
def c2002 : Cut2 := tbase 2002 loopRegs loopWords 2006

/-- **After the old claim's point's `free`** (directive `2006`). -/
def c2006 : Cut2 := tbase 2006 loopRegs loopWords 2011

/-- **After its weights' `free`** (directive `2011`). -/
def c2011 : Cut2 := tbase 2011 loopRegs loopWords

/-- **Before the result's `memcpy`** (directive `1984`, `.LWitnessProve_332`): the old claim's
blocks freed. -/
def c1984 : Cut2 := tbase 1984 loopRegs loopWords 1990

/-- **After the result's `memcpy` into the claim** (directive `1990`): the step counted. -/
def c1990 : Cut2 := tbase 1990 loopRegs loopWords 2017

/-- **After the table's `free`** (directive `2017`). -/
def c2017 : Cut2 := tbase 2017 loopRegs loopWords 2020

/-- **After the pads' `free`** (directive `2020`). -/
def c2020 : Cut2 := tbase 2020 [(.rbp, .ptr 0 592), (.rbx, .ptr 0 1048)] loopWords

end

end ProverX64V3Clmul.KeccakGkr.Prove
