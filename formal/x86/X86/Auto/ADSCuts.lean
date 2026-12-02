module

public import X86.Auto.Cuts
public import X86.Auto.BornInfer
public import X86.Code.F.Deferred_aggregate_deferred_claims_4926358f
public import X86.Code.Loc.Deferred_aggregate_deferred_claims_4926358f
public meta import X86.Code.F.Deferred_aggregate_deferred_claims_4926358f
public meta import X86.Code.Loc.Deferred_aggregate_deferred_claims_4926358f
public meta import X86.Sym
public meta import X86.Auto.Cuts
public meta import X86.Auto.BornInfer

/-!
# `aggregate_deferred_claims` (`Deferred_aggregate_deferred_claims_4926358f`): the skeleton

The frame: six pushes, `subq $744`, the calls' return slot (800 bytes below the return address; frame offset `o` is
`o - 8` from RSP after the prologue). Regions: the result's slot (RDI, 64 bytes), the stack arguments (ghost 18: the
claims' count, `sums`' header pointer). Named values: the claims' count (19), `sums`' header (20). Cuts: every call's
return, every loop head, and the interface's joins (`.L_14`, `.L_27`, after the low rounds, `.L_49`, `.L_53`).
-/

namespace X86.Auto.ADS

open X86 X86.Sym X86.Cfg X86.Code.F.Deferred_aggregate_deferred_claims_4926358f

@[expose] public section

/-- The result's slot (RDI), the stack arguments. -/
def regs : List (Nat × Nat) := [(5, 64), (18, 16)]

/-- The claims' count and `sums`' header pointer, the stack arguments' words. -/
def named : List (Nat × Sym) := [(19, .load 2 0 8), (20, .load 2 8 8)]


/-- The `n`th call in code order's return. -/
def cl (n : Nat) : Nat := callAt code locFiles locs "" "" 0 n

/-- The interface's joins: after the children (`.L_14`), after the low weights (`.L_27`), after the low rounds,
before the high rounds (`.L_49`), after them (`.L_53`). -/
def jC : Nat := labelAt code ".LDeferred_aggregate_deferred_claims_4926358f_14"
def jW : Nat := labelAt code ".LDeferred_aggregate_deferred_claims_4926358f_27"
def jR : Nat := labelAt code ".LDeferred_aggregate_deferred_claims_4926358f_30" + 9
def jH : Nat := labelAt code ".LDeferred_aggregate_deferred_claims_4926358f_49"
def jX : Nat := labelAt code ".LDeferred_aggregate_deferred_claims_4926358f_53"
/-- The rows' `DIV`. -/
def jD : Nat := labelAt code ".LDeferred_aggregate_deferred_claims_4926358f_34" + 20
/-- Before `sums`' drop. -/
def jF : Nat := labelAt code ".LDeferred_aggregate_deferred_claims_4926358f_63" + 2
/-- After `sums`' header pointer is loaded for its length. -/
def jS : Nat := labelAt code ".LDeferred_aggregate_deferred_claims_4926358f_18" + 2

/-- `sums`' header, read through the stack argument. -/
def hS : Sym × Sym := (.var 20, .lit 24)

def cE : Cut2H := entryCutS code jumps 800 regs 18 2 [jC, jS, jW, jR, jD]

def sk : Skel where
  code := code
  jumps := jumps
  fsz := 800
  entry := cE
  named := named
  regions := regs
  stack := some (18, 2)
  heap := [hS]
  known := defsOf cE named
  dirty := [(0, 80, 176), (0, 192, 752)]
  cuts := [.heapAdd 0 hS,
    .callRet (cl 0) [], .callRet (cl 1) [], .callRet (cl 2) [], .callRet (cl 3) [(.rax, 21)], .callRet (cl 4) [],
    .head 0 (init := [(25, .lit 3)]) (stepped := some [25]), .callRet (cl 5) [],
    .head 1 (init := [(26, .lit 0)]) (stepped := some [26]), .callRet (cl 6) [], .callRet (cl 7) [], .head 2,
    .head 3, .callRet (cl 8) [], .callRet (cl 9) [], .head 4, .callRet (cl 10) [],
    .stop jC, .callRet (cl 11) [(.rax, 22), (.rdx, 23)], .callRet (cl 12) [], .callRet (cl 13) [],
    .stop jS, .carve 22 30 (.var 20) 24 0, .callRet (cl 14) [], .callRet (cl 15) [],
    .head 5, .callRet (cl 16) [], .callRet (cl 17) [], .callRet (cl 18) [],
    .stop jW, .callRet (cl 19) [],
    .head 6 (init := [(27, .lit 10)]) (stepped := some [27]), .callRet (cl 20) [],
    .stop jR, .callRet (cl 21) [], .callRet (cl 22) [], .callRet (cl 23) [], .callRet (cl 24) [], .stop jD]

auto_cuts [k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14, k15, k16, k17, k18, k19, k20, k21, k22, k23,
  k24, k25, k26, k27, k28, k29, k30, k31, k32, k33, k34, k35, k36, k37, k38, k39] := sk

/-- The rows' quotient and remainder after the `DIV` (32, 33). -/
def cD : Cut2H :=
  { k39 with i := jD + 1, regs := (k39.regs.filter fun p => p.1 != .rax && p.1 != .rdx) ++
      [(.rax, .var 32), (.rdx, .var 33)] }

/-- The named values over a cut's own environment. -/
def ids (a n : Nat) : List (Nat × Sym) := (List.range n).map fun j => (a + j, .var (a + j))

/-- From the `DIV` to the return. -/
def sk2 : Skel where
  code := code
  jumps := jumps
  fsz := 800
  entry := cD
  named := ids 19 15
  regions := regs
  stack := some (18, 2)
  heap := [hS]
  dirty := [(0, 80, 176), (0, 192, 752)]
  cuts := [.callRet (cl 25) [], .head 7, .callRet (cl 26) [], .callRet (cl 27) [],
    .head 8, .callRet (cl 28) [], .callRet (cl 29) [], .callRet (cl 30) [],
    .stop jH, .head 9 (init := [(34, .bin .add .W64 (.load 0 48 8) (.lit 18446744073709551606))])
      (stepped := some [34]), .callRet (cl 31) [],
    .stop jX, .callRet (cl 32) [], .callRet (cl 33) [(.rax, 35)], .callRet (cl 34) [],
    .callRet (cl 35) [], .callRet (cl 36) [], .callRet (cl 37) [], .callRet (cl 38) [],
    .stop jF, .carve 20 36 (.var 20) 24 0, .callRet (cl 39) []]

auto_cuts [q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, q21, q22] := sk2

end

end X86.Auto.ADS
