module

public import ProverAsm.Bus.X64.BalanceCallees.FoldHalves.Cuts
public import ProverAsm.Bus.X64.ProductsInto.Kernel.Norm
public import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.Call2
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.BalanceCallees.FoldHalves.Cuts
public meta import ProverAsm.Bus.X64.ProductsInto.Kernel.Norm
public meta import Bridge.ProverX64V3Clmul.Code.Bus.Closure7Closure0FromIter

/-!
# `from_iter<F192>`: the walks and their edges

The five walks (`wEntry`, `wPm`, `wRc`, `wHd`, `wRq`) and the checks of their edges, each a decision on the
walk's leaves: the ghosts each edge gives (`σCall`, `σRc`, `σHd`, `σRq`, `σBack`), the product's networks
(`netOk`: each unreduced coefficient's lane is `net k` of `r`'s limbs and `s = lo + hi`'s, `Kernel.sameNet`),
and the output's words (`outOk`: each the template `w01` or `w2` of `lo`'s limb, the coefficient's words and the
table lookup).
-/

namespace ProverAsm.Bus.X64.BalanceCallees.FoldHalves

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Field.Lanes
open ProverX64V3Clmul.Bus.Closure7Closure0FromIter (code)
open ProverAsm.Bus.X64.ProductsInto.Kernel (sameNet net cl ch xo shr60 zS)

set_option Elab.async false

@[expose] public section

/-- `n = (end - ptr) / 48`, as the code computes it. -/
def nS : Sym :=
  .bin .shr .W64 (.bin .mulhi .W64 (.lit 12297829382473034411) (.bin .sub .W64 (.load 2 8 8) (.load 2 0 8))) (.lit 5)

/-- `24 n`, as the code computes it. -/
def n24S : Sym := .bin .add .W64 (.bin .mul .W64 nS (.lit 8)) (.bin .mul .W64 (.bin .mul .W64 nS (.lit 8)) (.lit 2))

/-- The call of `malloc`: the pairs (20), `n` (22), `24 n` (23). -/
def σCall : List (Nat × Sym) := [(20, .load 2 0 8), (22, nS), (23, n24S)]

/-- To `rc`: `r`'s address. -/
def σRc : List (Nat × Sym) := [(21, .load 2 16 8)]

/-- To the loop's head: `r`'s limbs, `i = 0`, the pair and the slot. -/
def σHd : List (Nat × Sym) :=
  [(30, .load 5 0 8), (31, .load 5 8 8), (34, .load 5 16 8), (27, .lit 0), (28, .var 22), (40, .var 20),
    (41, .var 25)]

/-- `s`'s limb `m`: `lo`'s and `hi`'s. -/
def sL (m : Nat) : Sym := xo (.load 5 (8 * m) 8) (.load 5 (24 + 8 * m) 8)

/-- `r`'s limb `m`. -/
def rL (m : Nat) : Sym := [Sym.var 30, .var 31, .var 34].getD m (.lit 0)

/-- The lane a leaf `S` holds in vector register `v`, lane `j`. -/
def laneOf (S : SState) (v : RegMm) (j : Nat) : Sym := vlaneAt ((S.vreg v).getD []) j

/-- To the reduction: `lo`'s limbs (50, 51, 52) and the unreduced coefficients (60 to 65). -/
def σRq (S : SState) : List (Nat × Sym) :=
  [(50, laneOf S .mm4 0), (51, laneOf S .mm4 1), (52, (S.reg .rsi).getD (.lit 0)), (60, laneOf S .mm8 0),
    (61, laneOf S .mm8 1), (62, laneOf S .mm5 0), (63, laneOf S .mm5 1), (64, laneOf S .mm6 0),
    (65, laneOf S .mm6 1)]

/-- The coefficients' networks: `c0` in XMM8, `c1` in XMM5, `c2` in XMM6, the low word then the high. -/
def netOk (S : SState) : Bool :=
  [(RegMm.mm8, 0), (.mm5, 1), (.mm6, 2)].all fun p =>
    sameNet (laneOf S p.1 0) (net p.2 cl rL sL) && sameNet (laneOf S p.1 1) (net p.2 ch rL sL)

/-- The back edge: `i + 1`, the next pair and slot. -/
def σBack : List (Nat × Sym) :=
  [(27, .bin .add .W64 (.lit 24) (.var 27)), (28, .bin .sub .W64 (.var 28) (.lit 1)),
    (40, .bin .add .W64 (.var 20) (.bin .mul .W64 (.bin .add .W64 (.lit 24) (.var 27)) (.lit 2))),
    (41, .bin .add .W64 (.var 25) (.bin .add .W64 (.lit 24) (.var 27)))]

/-- The top nibble of `h` in both dwords of a lane (`vpshufd $238`), as the executor computes it. -/
def nibS (h : Sym) : Sym :=
  .bin .or .W64 (.un .trunc .W32 (shr60 h)) (.bin .shl .W64 (.bin .shr .W64 (shr60 h) (.lit 32)) (.lit 32))

/-- An output's low limb `k < 2`: `lo`'s limb and `red l h`, `sh` the table's lane. -/
def w01 (lo l h sh : Sym) : Sym := xo (xo (.bin .shl .W64 (zS h) (.lit 3)) (xo sh l)) (xo (zS h) lo)

/-- The output's limb 2. -/
def w2 (lo l h sh : Sym) : Sym := xo (xo (zS h) lo) (xo (xo l sh) (.bin .mul .W64 (zS h) (.lit 8)))

/-- The first lookup's nibbles: of `c0`'s and `c1`'s high words. -/
def mask01 : List Sym := [shr60 (.var 61), shr60 (.var 63)]

/-- The second's: of `c2`'s high word, in both lanes. -/
def mask2 : List Sym := [nibS (.var 65), nibS (.var 65)]

/-- The output's three words. -/
def outW : List (Nat × Sym) :=
  [(0, w01 (.var 50) (.var 60) (.var 61) (shufLaneSym tabV mask01 0)),
    (8, w01 (.var 51) (.var 62) (.var 63) (shufLaneSym tabV mask01 1)),
    (16, w2 (.var 52) (.var 64) (.var 65) (shufLaneSym tabV mask2 0))]

/-- The word a leaf `S` wrote at byte `o` of region `r`, all 8 bytes of it. -/
def wordIn (S : SState) (r o : Nat) : Option Sym :=
  match findWrite r o S.mem with
  | some (v, 0) => if (List.range 8).all (fun t => findWrite r (o + t) S.mem == some (v, t)) then some v else none
  | _ => none

/-- The output's words, in the slot (region 6). -/
def outOk (S : SState) : Bool := outW.all fun p => wordIn S 6 p.1 == some p.2

/-- The `Vec`'s three words, in the result (region 1): capacity, pointer, length. -/
def resOk (S : SState) (c p l : Sym) : Bool :=
  wordIn S 1 0 == some c && wordIn S 1 8 == some p && wordIn S 1 16 == some l

end

sym_walk wEntry := run code jt cuts entry.i entry.S
sym_walk wPm := run code jt cuts pm.i pm.S
sym_walk wRc := run code jt cuts rc.i rc.S
sym_walk wHd := run code jt cuts hd.i hd.S
sym_walk wRq := run code jt cuts rq.i rq.S

public section

theorem okEntryRet : exitOk 48 entry.toCut wEntry.S0 (.var 16) [(0, 0, 48), (1, 0, 24)] = true := by
  decide +kernel
theorem okCall : callOk2 σCall [(.rax, 25)] [] entry pm 5 wEntry.S1 [(0, 0, 48)] [] [] = true := by
  decide +kernel
theorem okPmRc : edgeOk2 σRc pm rc 5 wPm.S1 [] = true := by decide +kernel
theorem okRcHd : edgeOk2 σHd rc hd 5 wRc.S0 [] = true := by decide +kernel
theorem okHdRq : edgeOk2 (σRq wHd.S0) hd rq 7 wHd.S0 [] = true := by decide +kernel
theorem netHd : netOk wHd.S0 = true := by decide +kernel
theorem okBack : edgeOk2 σBack rq hd 5 wRq.S0 [(6, 0, 24)] = true := by decide +kernel
theorem outBack : outOk wRq.S0 = true := by decide +kernel
theorem okRqRet : exitOk 48 rq.toCut wRq.S1 (.var 16) [(1, 0, 24), (6, 0, 24)] = true := by decide +kernel
theorem outRet : outOk wRq.S1 = true := by decide +kernel
theorem resEntry : resOk wEntry.S0 (.lit 0) (.lit 8) (.lit 0) = true := by decide +kernel
theorem resRet : resOk wRq.S1 (.var 22) (.var 25) (.var 22) = true := by decide +kernel

/-- The leaves' writes. -/
theorem wwCall : writesWithin wEntry.S1 [(0, 0, 48)] = true := by decide +kernel
theorem wwPm : writesWithin wPm.S1 [] = true := by decide +kernel
theorem wwRc : writesWithin wRc.S0 [] = true := by decide +kernel
theorem wwHd : writesWithin wHd.S0 [] = true := by decide +kernel
theorem wwBack : writesWithin wRq.S0 [(6, 0, 24)] = true := by decide +kernel

/-- `malloc`'s size and the stack at its call. -/
theorem regCall : wEntry.S1.reg .rdi = some n24S ∧ wEntry.S1.reg .rsp = some (.ptr 0 0) := by
  decide +kernel

/-- `lo`'s limbs at the reduction: the pair's first scalar. -/
theorem loRq : sv (σRq wHd.S0) 50 = .load 5 0 8 ∧ sv (σRq wHd.S0) 51 = .load 5 8 8 ∧
    sv (σRq wHd.S0) 52 = .load 5 16 8 := by
  decide +kernel

end

end ProverAsm.Bus.X64.BalanceCallees.FoldHalves
