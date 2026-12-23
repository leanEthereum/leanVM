module

public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.AddCuts
public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.AddRed
public import NativeRustcProverX64.Transcript.Proof.ObserveExec
public meta import ProverX64V3Clmul.KeccakGkr.Prove.Mid.AddRed
public meta import NativeRustcProverX64.Transcript.Proof.ObserveExec
public import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.EdgeFast
public meta import ProverX64V3Clmul.KeccakGkr.Prove.Mid.AddCuts
public meta import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.EdgeFast
public import ProverAsm.Heavy
public meta import ProverAsm.Heavy
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.WitnessProve

/-!
# `Witness::prove`'s walks from the accumulators' XOR to the segment's `eq_table` (x86-64)

The walks of `Mid.AddCuts`, with the checks of their leaves against the cuts they reach. A walk's
leaves, in order:

- `w1590`: no worker (to `1598`), `free` of the accumulators;
- `w1597`: to `1598`;
- `w1598`: a grind's challenge waiting (the stop at `2424`), fewer than four scalars waiting (to
  `1610`), `duplex`;
- `w1608`: to `1610`;
- `w1610 k`, the count `k < 4`: `do_reserve_and_handle` (no room), to `1651`;
- `w2431`: to `1651`;
- `w1651`: to `1658`.

`.LBB220_291` is reached with the count a ghost (`c1610`); the walks from it start from the count
`k` (`c1610k k`), so that the slot's store lands at a known offset (`32 + 32 k` of the transcript).
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.KeccakGkr.WitnessProve

set_option Elab.async false

public section

/-- The stretch's cuts. -/
@[expose] def addCuts : List Nat := [1597, 1598, 1608, 1610, 1651, 1658, 2431]

sym_walk w1590 := run code jt (addCuts ++ stopSites) c1590.i c1590.S
sym_walk w1597 := run code jt (addCuts ++ stopSites) c1597.i c1597.S
sym_walk w1598 := run code jt (addCuts ++ stopSites) c1598.i c1598.S
sym_walk w1608 := run code jt (addCuts ++ stopSites) c1608.i c1608.S
sym_walk w1610a := run code jt (addCuts ++ stopSites) (c1610k 0).i (c1610k 0).S
sym_walk w1610b := run code jt (addCuts ++ stopSites) (c1610k 1).i (c1610k 1).S
sym_walk w1610c := run code jt (addCuts ++ stopSites) (c1610k 2).i (c1610k 2).S
sym_walk w1610d := run code jt (addCuts ++ stopSites) (c1610k 3).i (c1610k 3).S
sym_walk w2431 := run code jt (addCuts ++ stopSites) c2431.i c2431.S
sym_walk w1651 := run code jt (addCuts ++ stopSites) c1651.i c1651.S

end

public section

/-- The value a walk's state wrote at offset `o` of region `r`, if a write starts there. -/
@[expose] def wOfA (S : SState) (r o : Nat) : Sym :=
  match findWrite r o S.mem with
  | some (v, 0) => v
  | _ => .lit 0

/-- The reduction table's address. -/
@[expose] def σTab : List (Nat × Sym) := [(93, .label redLabel)]

/-- The count at `.LBB220_291`: RDI as the walk leaves it. -/
@[expose] def σCount (S : SState) : List (Nat × Sym) := [(124, regOf S .rdi)]

/-- The reduced scalar: its low limbs at code `416`, its `c2` in RBX. -/
@[expose] def σCv (S : SState) : List (Nat × Sym) :=
  [(64, wOfA S 0 432), (65, wOfA S 0 440), (66, regOf S .rbx)]

/-- The proof's slot: the buffer plus the length, the length. -/
@[expose] def σSlot : List (Nat × Sym) :=
  [(122, .bin .add .W64 (.load 3 248 8) (.load 3 256 8)), (123, .load 3 256 8)]

/-- The transcript's ranges `duplex` writes: its state. -/
@[expose] def duplexLim : List (Nat × Nat × Nat) := [cstk, (0, 592, 616), (3, 0, 240)]

/-- The ranges `do_reserve_and_handle` writes: the proof's `Vec`. -/
@[expose] def reserveLim : List (Nat × Nat × Nat) := [cstk, (3, 240, 264)]

/-- The walks' writes: the frame and the transcript. -/
@[expose] def limA : List (Nat × Nat × Nat) := lim0 ++ [(3, 0, 288)]

/-! ### `1590` -/

theorem e1598a : edgeOkF 18 σTab c1590 c1598 8 w1590.S0 lim0 = true := by decide +kernel
theorem e1598a_cov : (c1590.dirty ++ lim0).all (covered σTab [] c1590 c1598) = true := by
  decide +kernel
theorem e1597 : callOk2 [] [] [] c1590 c1597 8 w1590.S1 lim0 [cstk] [] = true := by decide +kernel
theorem e1597_cov : (c1590.dirty ++ lim0 ++ [cstk]).all (covered [] (exOf [] []) c1590 c1597) =
    true := by
  decide +kernel
theorem w1590_ok : w1590.S1.reg .rsp = some (.ptr 0 8) ∧ w1590.S1.reg .rdi = some (.var 114) ∧
    writesWithin w1590.S0 lim0 = true ∧ writesWithin w1590.S1 lim0 = true := by
  decide +kernel
/-- Both leaves' writes stay below the first claim's `mu` (code `1560`). -/
theorem w1590_mu : writesWithin w1590.S1 [(0, 8, 1576)] = true ∧
    writesWithin w1590.S0 [(0, 8, 1576)] = true := by
  decide +kernel

/-! ### `1597` -/

theorem e1598b : edgeOkF 18 σTab c1597 c1598 8 w1597.S0 lim0 = true := by decide +kernel
theorem e1598b_cov : (c1597.dirty ++ lim0).all (covered σTab [] c1597 c1598) = true := by
  decide +kernel
theorem w1597_ok : writesWithin w1597.S0 lim0 = true ∧
    writesWithin w1597.S0 [(0, 8, 1576)] = true := by
  decide +kernel

/-! ### `1598` -/

theorem e1610a : edgeOkF 18 (σCount w1598.S1) c1598 c1610 9 w1598.S1 lim0 = true := by
  decide +kernel
theorem e1610a_cov : (c1598.dirty ++ lim0).all (covered (σCount w1598.S1) [] c1598 c1610) =
    true := by
  decide +kernel
theorem e1608 : callOk2 [] [] [] c1598 c1608 9 w1598.S2 lim0 duplexLim [] = true := by
  decide +kernel
theorem e1608_cov : (c1598.dirty ++ lim0 ++ duplexLim).all
    (covered [] (exOf [] []) c1598 c1608) = true := by
  decide +kernel
theorem w1598_ok : w1598.S2.reg .rsp = some (.ptr 0 8) ∧ w1598.S2.reg .rdi = some (.ptr 0 592) ∧
    w1598.S2.reg .rsi = some (.ptr 3 0) ∧ writesWithin w1598.S1 lim0 = true ∧
    writesWithin w1598.S2 lim0 = true := by
  decide +kernel
/-- The panic's leaf at RSP `16` into the frame; the other two leaves' writes below `mu`. -/
theorem w1598_mu : w1598.S0.reg .rsp = some (.ptr 0 16) ∧
    writesWithin w1598.S1 [(0, 8, 1576)] = true ∧ writesWithin w1598.S2 [(0, 8, 1576)] = true := by
  decide +kernel

/-! ### `1608` -/

theorem e1610b : edgeOkF 18 (σCount w1608.S0) c1608 c1610 9 w1608.S0 lim0 = true := by
  decide +kernel
theorem e1610b_cov : (c1608.dirty ++ lim0).all (covered (σCount w1608.S0) [] c1608 c1610) =
    true := by
  decide +kernel
theorem w1608_ok : writesWithin w1608.S0 lim0 = true ∧
    writesWithin w1608.S0 [(0, 8, 1576)] = true := by
  decide +kernel
/-- The sponge's count, RDI at `.LBB220_291`: its word at the transcript's `232`. -/
theorem w1610_rdi : regOf w1598.S1 .rdi = .load 3 232 8 ∧ regOf w1608.S0 .rdi = .load 3 232 8 := by
  decide +kernel

/-! ### `1610`, the count `k` -/

/-- The leaves of the walk from `.LBB220_291` at the count `k`: `0` the call, `1` to `1651`. -/
@[expose] def w1610S : Nat → Nat → SState
  | 0, 0 => w1610a.S0
  | 0, _ => w1610a.S1
  | 1, 0 => w1610b.S0
  | 1, _ => w1610b.S1
  | 2, 0 => w1610c.S0
  | 2, _ => w1610c.S1
  | _, 0 => w1610d.S0
  | _, _ => w1610d.S1

theorem e2431 : ∀ k < 4, callOk2 (σCv (w1610S k 0)) [] [] (c1610k k) c2431 8 (w1610S k 0) limA
    reserveLim [] = true := by
  decide +kernel
theorem e2431_cov : ∀ k < 4, ((c1610k k).dirty ++ limA ++ reserveLim).all
    (covered (σCv (w1610S k 0)) (exOf [] []) (c1610k k) c2431) = true := by
  decide +kernel
theorem e1651a : ∀ k < 4, edgeOkF 18 (σCv (w1610S k 1) ++ σSlot) (c1610k k) c1651 8 (w1610S k 1)
    limA = true := by
  decide +kernel
theorem e1651a_cov : ∀ k < 4, ((c1610k k).dirty ++ limA).all
    (covered (σCv (w1610S k 1) ++ σSlot) [] (c1610k k) c1651) = true := by
  decide +kernel
/-- The walks' writes from `.LBB220_291`: the frame below the first claim's `mu`, the sponge's
state. -/
@[expose] def limSlot : List (Nat × Nat × Nat) := [(0, 8, 1576), (3, 0, 240)]

/-- **The slot's store**: the reduced scalar (`cA 0`, `cA 1`, `c2A`) and its tag at lane `4 k` of
the sponge's state, the count incremented (`stored`); `c_0`, `c_1` at code `416`, `c_2` in RBX;
the writes within `limSlot`. -/
theorem w1610_store : ∀ k < 4, ∀ i < 2, (∀ j < 240, findWrite 3 j (w1610S k i).mem =
      NativeRustcProverX64.Transcript.Observe.stored cntA (cA 0) (cA 1) c2A k j) ∧
    wOfA (w1610S k i) 0 432 = cA 0 ∧ wOfA (w1610S k i) 0 440 = cA 1 ∧
    regOf (w1610S k i) .rbx = c2A ∧ writesWithin (w1610S k i) limSlot = true := by
  decide +kernel

/-- The room's test, on the proof's capacity and length (the leaves' condition). -/
@[expose] def roomC : SBool :=
  (SBool.cmp .ult .W64 (.bin .sub .W64 (.load 3 240 8) (.load 3 256 8)) (.lit 23)).or
    (SBool.cmp .eq .W64 (.bin .sub .W64 (.load 3 240 8) (.load 3 256 8)) (.lit 23))

theorem w1610_ok : ∀ k < 4, (w1610S k 0).reg .rsp = some (.ptr 0 8) ∧
    (w1610S k 0).reg .rdi = some (.ptr 3 240) ∧ (w1610S k 0).reg .rdx = some (.lit 24) ∧
    (w1610S k 0).reg .rsi = some (.load 3 256 8) ∧
    writesWithin (w1610S k 0) limA = true ∧ writesWithin (w1610S k 1) limA = true := by
  decide +kernel

/-! ### `2431` -/

theorem e1651b : edgeOkF 18 σSlot c2431 c1651 8 w2431.S0 lim0 = true := by decide +kernel
theorem e1651b_cov : (c2431.dirty ++ lim0).all (covered σSlot [] c2431 c1651) = true := by
  decide +kernel
/-- The walk's writes: the frame, below the first claim's `mu`. -/
theorem w2431_ok : writesWithin w2431.S0 lim0 = true ∧
    writesWithin w2431.S0 [(0, 8, 1576)] = true := by
  decide +kernel

/-! ### `1651` -/

/-- `segments - 1`, R15 at `1658`. -/
@[expose] def σ1658 : List (Nat × Sym) := [(67, segm1S)]

theorem e1658 : edgeOkF 18 σ1658 c1651 c1658 8 w1651.S0 (lim0 ++ [(3, 256, 264), (8, 0, 24)]) =
    true := by
  decide +kernel
/-- The frame's and the transcript's ranges are `c1658`'s; region `8` (the proof's new bytes) is
none of `c1658`'s regions: they are outer memory (`OutT`). -/
theorem e1658_cov :
    ((c1651.dirty.filter fun d : Nat × Nat × Nat ↦ d.1 != 8) ++ lim0 ++ [(3, 256, 264)]).all
    (covered σ1658 [] c1651 c1658) = true := by
  decide +kernel

/-- The scalar's limbs stored after the proof's bytes (region `8`). -/
theorem w1651_slot : ∀ j < 24, findWrite 8 j w1651.S0.mem = some (.var (64 + j / 8), j % 8) := by
  decide +kernel
/-- The proof's new length, `24` past the old (ghost `123`), at the transcript's `256`. -/
theorem w1651_len : ∀ j < 8, findWrite 3 (256 + j) w1651.S0.mem =
    some (.bin .add .W64 (.lit 24) (.var 123), j) := by
  decide +kernel
/-- The walk's writes: the frame below the first claim's `mu`, the proof's length and new bytes. -/
theorem w1651_ok : writesWithin w1651.S0 [(0, 8, 1576), (3, 256, 264), (8, 0, 24)] = true := by
  decide +kernel

end

end ProverX64V3Clmul.KeccakGkr.Prove
