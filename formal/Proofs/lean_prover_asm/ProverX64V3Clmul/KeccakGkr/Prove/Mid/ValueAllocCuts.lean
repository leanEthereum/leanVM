module

public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.ValueCuts
public import Bridge.ProverAsm.Statement.Runtime.Pool

/-!
# `AtInstance::value`'s dispatch: the accumulators' buffer, its cuts (x86-64)

From `TOPOLOGY`'s read (`c1272`) the code reads `TOPOLOGY`'s `Once` word (`1272`, not `0`: its
initialization at `.LBB220_387`, `2295`), its two counts (`1277`, `1278`, `T` their sum in R14),
checks `128 T` for overflow (else `handle_error`, a stop) and calls
`posix_memalign(&1032(%rsp), 128, 128 T)` (`1302`–`1308`).

- `c1272T`: `c1272` with two more read-only label regions: `TOPOLOGY`'s `20` bytes (region `8`,
  ghost `125`) and `posix_memalign`'s GOT slot (region `9`, ghost `126`).

Ghosts: `125`, `126` those regions' bases, `127` `TOPOLOGY`'s first count (code `40`, `1299`).
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- `posix_memalign`'s GOT slot's label. -/
def pmGot : Label := gotLabel "posix_memalign"

/-- The two label regions the buffer's stretch reads: `TOPOLOGY` (region `8`), `posix_memalign`'s
GOT slot (region `9`). -/
def topoRs : List (Nat × Nat) := [(125, ProverX64V3Clmul.Runtime.topoBytes), (126, 8)]

/-- `base` with `topoRs`, read-only, without their labels: the edge into the stretch adds the
regions (`At2.next` inherits only labels), then their labels and the slot's word. -/
def topoCut0 (i : Nat) (regs : List (Reg64 × Sym)) (words : List Write) (ret : Nat := 0) : Cut2 :=
  let c := base i regs words ret
  { c with rs := rs0 ++ topoRs, ro := c.ro ++ [8, 9] }

/-- The two regions' labels. -/
def topoLabs : List (Label × Nat) := [(ProverAsm.Runtime.topologyLabel, 8), (pmGot, 9)]

/-- `posix_memalign`'s GOT slot's word. -/
def pmWord : Write := ⟨9, 0, 8, .label "posix_memalign"⟩

/-- A cut of the buffer's stretch: `topoCut0` with the labels and the GOT slot's word. -/
def topoCut (i : Nat) (regs : List (Reg64 × Sym)) (words : List Write) (ret : Nat := 0) : Cut2 :=
  let c := topoCut0 i regs words ret
  { c with labels := c.labels ++ topoLabs, words := c.words ++ [pmWord] }

/-- **At `TOPOLOGY`'s read** (directive `1272`), its region and `posix_memalign`'s slot added. -/
def c1272T0 : Cut2 := topoCut0 1272 [] (wChunk ++ closureWords) 1309
def c1272T : Cut2 := topoCut 1272 [] (wChunk ++ closureWords) 1309

/-- `T`, `TOPOLOGY`'s two counts' sum (`1277`–`1279`). -/
def topoT : Sym := .bin .add .W64 (.load 8 0 8) (.load 8 8 8)

/-- The words from `posix_memalign`'s call on: `TOPOLOGY`'s first count at code `40` (ghost `129`,
`1299`), the buffer's address at code `1032` (ghost `131`, written by the call). -/
def pmWords : List Write := wChunk ++ closureWords ++ [⟨0, 56, 8, .var 129⟩, ⟨0, 1048, 8, .var 131⟩]

/-- **`posix_memalign` returned** (directive `1309`): RAX its result (ghost `130`), RBX `TOPOLOGY`'s
second count (`128`), R14 `T` (`127`), R15 `128 T`, RBP `128`, R13 the size check's constant. -/
def c1309 : Cut2 :=
  topoCut 1309 [(.rax, .var 130), (.rbx, .var 128), (.rbp, .lit 128),
    (.r13, .lit 144115188075855868), (.r14, .var 127), (.r15, .bin .shl .W64 (.var 127) (.lit 7))]
    pmWords

/-- The call's ghosts: `T`, the second count, the first count. -/
def σPm : List (Nat × Sym) := [(127, topoT), (128, .load 8 8 8), (129, .load 8 0 8)]

/-- The call's ranges: its stack's slot and the buffer's address. -/
def pmClim : List (Nat × Nat × Nat) := [cstk, (0, 1048, 1056)]

/-- The edge from `c1272`: the two regions at their labels. -/
def σTopo : List (Nat × Sym) :=
  [(125, .label ProverAsm.Runtime.topologyLabel), (126, .label pmGot)]

end

end ProverX64V3Clmul.KeccakGkr.Prove
