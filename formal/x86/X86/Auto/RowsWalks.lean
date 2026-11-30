module

public import X86.Auto.RowsCuts
public import X86.Auto.Align
public import X86.Pilot.VecBytes
public meta import X86.Auto.RowsCuts
public meta import X86.Pilot.VecBytes
public meta import X86.Sym

/-!
# `PackFold::rows`: the walks and every decision over them

Each walk starts with the frame's base 16-byte aligned (`At2H.walkAl`). Decided: each edge (the entry adds `out` as a
heap range; the calls write `transpose_bytes`' output or `out`'s chunk, the callee's return slot at the frame's base
and the stack below; the back edge; the return), each leaf's writes off the heap, and where each byte of `bytes` comes
from after the copy of chunk `k` (`copyOk`).
-/

namespace X86.Auto.Rows

open X86 X86.Sym X86.Cfg X86.Code.F.Rows_f717d37b X86.Pilot.VecBytes

@[expose] public section

auto_walk wE := run code jumps rowStops 0 (cE.toCut2.S.withAlign 0 4)
auto_walk wH := run code jumps rowStops cH.i (cH.toCut2.S.withAlign 0 4)
auto_walk wT0 := run code jumps rowStops (cT 0).i ((cT 0).toCut2.S.withAlign 0 4)
auto_walk wT1 := run code jumps rowStops (cT 1).i ((cT 1).toCut2.S.withAlign 0 4)
auto_walk wT2 := run code jumps rowStops (cT 2).i ((cT 2).toCut2.S.withAlign 0 4)
auto_walk wT3 := run code jumps rowStops (carved (cT 3)).i ((carved (cT 3)).toCut2.S.withAlign 0 4)
auto_walk wM0 := run code jumps rowStops (carved (cM 0)).i ((carved (cM 0)).toCut2.S.withAlign 0 4)
auto_walk wM1 := run code jumps rowStops (cM 1).i ((cM 1).toCut2.S.withAlign 0 4)

/-- What `transpose_bytes` writes: its output, its return slot; what `map_sums` writes: `out`'s chunk, its return
slot. -/
def climT : List (Nat × Nat × Nat) := [(0, 4192, 5216), (0, 0, 8)]
def climM : List (Nat × Nat × Nat) := [(1, 0, 1024), (0, 0, 8)]

/-- Byte `p` of `bytes[c]` after chunk `k`'s copy: from `bytes` for the chunks before, else from `transpose_bytes`'
output. -/
def srcOf (k c p : Nat) : Nat := if p < 16 * k then 64 + 64 * c + p else 4192 + 16 * c + (p - 16 * k)

/-- Bytes `p < n` of each `bytes[c]` moved from `srcOf k c p`. -/
noncomputable def copyOk (k n : Nat) (S : SState) : Bool := (List.range 64).all fun c => (List.range n).all fun p =>
  (List.range 8).all fun t =>
    symBit 16 (loadSym S.mem 0 (64 + 64 * c + p) 1) t == some ⟨false, [.bit 0 (srcOf k c p) t]⟩

theorem eOk : addOk named cE cH wE.S0 = true := by decide +kernel
theorem hOk : callOkN fsz cH (cT 0) wH.S0 climT = true := by decide +kernel
theorem hOff : offHeap cH (limOf wH.S0) = true := by decide +kernel
theorem t0Ok : callOkN fsz (cT 0) (cT 1) wT0.S0 climT = true := by decide +kernel
theorem t1Ok : callOkN fsz (cT 1) (cT 2) wT1.S0 climT = true := by decide +kernel
theorem t2Ok : callOkN fsz (cT 2) (cT 3) wT2.S0 climT = true := by decide +kernel
theorem t0Off : offHeap (cT 0) (limOf wT0.S0) = true := by decide +kernel
theorem t1Off : offHeap (cT 1) (limOf wT1.S0) = true := by decide +kernel
theorem t2Off : offHeap (cT 2) (limOf wT2.S0) = true := by decide +kernel
theorem t0Copy : copyOk 0 16 wT0.S0 = true := by decide +kernel
theorem t1Copy : copyOk 1 32 wT1.S0 = true := by decide +kernel
theorem t2Copy : copyOk 2 48 wT2.S0 = true := by decide +kernel
theorem c3Ok : carveOk (cT 3) (carved (cT 3)) 27 1024 0 (chunkX 0) = true := by decide +kernel
theorem cMOk : carveOk (cM 0) (carved (cM 0)) 27 1024 0 (chunkX 1) = true := by decide +kernel

theorem t3Ok : callOkN fsz (carved (cT 3)) (cM 0) wT3.S2 climM = true := by decide +kernel
theorem t3Off : offHeap (carved (cT 3)) (limOf wT3.S2) = true := by decide +kernel
theorem t3Copy : copyOk 3 64 wT3.S2 = true := by decide +kernel
theorem m0Ok : callOkN fsz (carved (cM 0)) (cM 1) wM0.S2 climM = true := by decide +kernel
theorem m0Off : offHeap (carved (cM 0)) (limOf wM0.S2) = true := by decide +kernel
theorem m0Keep : copyOk 4 64 wM0.S2 = true := by decide +kernel
theorem backOk : nextOk [] (cM 1) cH wM1.S0 = true := by decide +kernel
theorem retOk1 : retOk fsz (cM 1) wM1.S1 (.var 16) = true := by decide +kernel


end

end X86.Auto.Rows
