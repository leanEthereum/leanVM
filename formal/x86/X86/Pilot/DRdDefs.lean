module

public import X86.Pilot.ADCallees
public import X86.Pilot.ADAbsorb
public import X86.Pilot.ADKit
public import X86.Pilot.Permute
public import X86.Pilot.GrowNNReserve
public import X86.Pilot.GrowNNOne
public import X86.Pilot.MlFoldArith
public import X86.Pilot.Block
public import X86.Pilot.EqTableSerialLanes
public import X86.Cfg.Tac
public import X86.Cfg.Tac2Kit

/-!
# `aggregation::deferred::round`: the contract

`round(transcript, messages, challenges, u, m)` (`Deferred_round`, `crates/aggregation/src/deferred.rs`): the state at
RDI, the four vectors' headers in RSI, RDX, RCX, R8. The loop over `u`'s pairs (bounds-checked against `m`), the two
words observed (`absorb`, tag 1), the inlined `sample` (`keccak_f`, the rate zeroed), `messages.reserve(2)` and the two
words, `reserve(0)` (the empty nonce), `challenges.push`, then each table folded (`multilinear::fold`), the old block
freed and the new header stored.

The present code has a frame of 224 bytes (with the return address of its calls), calls `grind_from` (at 0 bits, its
560-byte frame the deepest callee: `kLo` covers 784 bytes below the return address) and multiplies through
`lanes::x86::mul`. `X86.Auto.DRdA` proves it against this contract.

`Pre` is `ADCallees.RoundAD.Pre` with six more facts the binary needs: the held challenge's whole tag word zero
(`absorb` traps on any nonzero word, `fsOf` reads its low bit), `u` at least two long (`fold`'s precondition on a
non-dangling block), the stack, Keccak's round constants not wrapping (`absorb`'s and `keccak_f`'s preconditions),
`fold`'s table and the headers apart from the registry. `Post` is `RoundAD.Post` with each new block's bytes in any
old block or not data memory (the allocator may reuse a block freed or moved earlier in the call), and the new layout
separated.
-/

namespace X86.Pilot.DRd

open X86 X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.ADModel
open X86.Pilot.ADCallees X86.Pilot.SampleVecModel
open X86.Pilot.ADCallees.RoundAD (selfOf msOf csOf uOf mOf hdrs blks msg smp)

@[expose] public section

/-- Region 0 of the walks: 152 bytes below the return address, which it includes (160 bytes). -/
def B (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 152

/-- `u`'s length word at the entry. -/
def nuW (m : MachineData) : BitVec 64 := word m.dmem (uOf m + BitVec.ofNat 64 16)

/-- The frame's words the function keeps: the arguments it spills, the saves, the return address. -/
def ws (m : MachineData) : List (Nat × BitVec 64) :=
  [(32, reg m .rdi), (40, reg m .rsi), (48, reg m .rdx), (56, nuW m), (64, reg m .rcx), (72, reg m .r8),
    (104, reg m .rbx), (112, reg m .r12), (120, reg m .r13), (128, reg m .r14), (136, reg m .r15), (144, reg m .rbp),
    (152, word m.dmem (rspOf m))]

section
variable [AllocModel]

/-- The entry's layout: the state, the headers, the blocks, the stack, the registry. -/
def L0 (K : Nat) (m : MachineData) : List (BitVec 64 × Nat) :=
  [(selfOf m, 232), (msOf m, 24), (csOf m, 24), (uOf m, 24), (mOf m, 24), blkR m.dmem (msOf m) 16,
    blkR m.dmem (csOf m) 16, blkR m.dmem (uOf m) 16, blkR m.dmem (mOf m) 16, (W K m, stack + K + 8), (base, size)]

/-- The bytes that may differ at the return. -/
def Dty (K : Nat) (m : MachineData) (q : BitVec 64) : Prop :=
  InRange (selfOf m) 232 q ∨ InAny ((hdrs m).map fun v => (v, 24)) q ∨ InAny (blks m) q ∨ InRange base size q ∨
    InRange (W K m) (stack + K) q ∨ m.dmem.get? q = none

/-- A block each byte of which was in an old block or not data memory. -/
def NewB (m : MachineData) (r : BitVec 64 × Nat) : Prop :=
  ∀ i < r.2, InAny (blks m) (r.1 + BitVec.ofNat 64 i) ∨ m.dmem.get? (r.1 + BitVec.ofNat 64 i) = none

variable [XHostV]

/-- **`round`'s precondition**: `RoundAD.Pre`; no challenge held as a whole word; `u` at least two long; `K` covers
the frame and the deepest callee. -/
structure Pre (K : Nat) (m : MachineData) : Prop where
  rd : RoundAD.Pre K m
  g0 : word m.dmem (selfOf m) = 0
  u2 : 2 ≤ lenAt m.dmem (uOf m)
  kLo : 784 ≤ K
  /-- Keccak's round constants do not wrap (`absorb` and `keccak_f` ask it). -/
  rcNw : NoWrap (KeccakF.tbl KeccakF.rcL) 192
  /-- `fold`'s table `G_SPILL` apart from the registry (`fold`'s precondition). -/
  tG : Apart (Labels.label ".LCPI.Leaves_4f5325c5.5").toBitVec 16 base size
  /-- The headers apart from the registry (`reserve`'s and `grow_one`'s preconditions). -/
  hG : ∀ v ∈ hdrs m, Apart v 24 base size
  /-- The state apart from the registry. -/
  sG : Apart (selfOf m) 232 base size

/-- **`round`'s postcondition**: `RoundAD.Post` with each vector's block new (`NewB`) and the new layout separated;
no challenge held as a whole word; every registry entry at a byte of data memory outside the old blocks kept. -/
def Post (K : Nat) (m m' : MachineData) : Prop :=
  (fsOf m'.dmem (selfOf m) = (smp m).1 ∧
    (∀ v ∈ hdrs m, VecAt m'.dmem v 16 ∧ NewB m (blkR m'.dmem v 16)) ∧
    vecV m'.dmem (msOf m) = vecV m.dmem (msOf m) ++ [(msg m).1, (msg m).2] ∧
    vecV m'.dmem (csOf m) = vecV m.dmem (csOf m) ++ [(smp m).2] ∧
    vecV m'.dmem (uOf m) = foldT gS (vecV m.dmem (uOf m)) (smp m).2 ∧
    vecV m'.dmem (mOf m) = foldT gS (vecV m.dmem (mOf m)) (smp m).2 ∧
    Sep ((selfOf m, 232) :: (hdrs m).map (fun v => (v, 24)) ++ (hdrs m).map (fun v => blkR m'.dmem v 16) ++
      [(W K m, stack + K + 8), (base, size)]) ∧
    SameOutside m.dmem m'.dmem (Dty K m) ∧
    SavedOut m m' (InAny (blks m))) ∧
    word m'.dmem (selfOf m) = 0 ∧
    ∀ q, (m.dmem.get? q).isSome → ¬InAny (blks m) q → live m'.dmem q = live m.dmem q

theorem sep0 {K : Nat} {m : MachineData} (hpre : Pre K m) : Sep (L0 K m) := hpre.rd.sep

end

end

end X86.Pilot.DRd
