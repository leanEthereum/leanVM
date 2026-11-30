module

public import X86.Spec.Kit
public import X86.Code.F.Stack_open_open_f2283302
public meta import X86.Code.F.Stack_open_open_f2283302
public meta import X86.Sym
public import X86.Pilot.StackOpenWalksK
public meta import X86.Pilot.StackOpenWalksK

/-!
# `stack_open::open`: the claims' rows' walks (479 to 547)

Cuts 479, 486 (after `lambda_c`'s load), 496, 508, 519, 525, 530, 547, 733. `w479`: `lambda_c` (region 1, the powers'
element at `frame 128 + 16 c`); `w486c`/`w486o`: claim `c`'s slot (region 1) and its `StackClaim` (region 2, or for the
OOD claim frame 1056, aliased in region 0), to `eq_part`; `w508`: lane `l` (region 1 at RBP) and `a[c + l n_terms]`
(region 2 at `R13 - 8`), to `field::mul`; `w519`: the product stored (region 1 at `R13 - 8`).
-/

namespace X86.Pilot.StackOpenWalksO

open X86.Sym X86.Code.F.Stack_open_open_f2283302 X86.Pilot.StackOpenWalksK

@[expose] public section

def S479 : SState := ((init [5456, 16] [(.rsp, .ptr 0 32)]).withAlign 0 4).withAlias
  (.bin .add .W64 (.load 0 160 8) (.bin .shl .W64 (.reg .rdx) (.lit 4))) 1 0
def S486c : SState := (((init [5456, 8, 32] [(.rsp, .ptr 0 32)]).withAlign 0 4).withAlias
  (.bin .add .W64 (.load 0 328 8) (.bin .mul .W64 (.reg .rdx) (.lit 8))) 1 0).withAlias (.load 1 0 8) 2 0
def S486o : SState := (((init [5456, 8] [(.rsp, .ptr 0 32)]).withAlign 0 4).withAlias
  (.bin .add .W64 (.load 0 328 8) (.bin .mul .W64 (.reg .rdx) (.lit 8))) 1 0).withAlias (.load 1 0 8) 0 1088
def S508 : SState := (((init [5456, 16, 16] [(.rsp, .ptr 0 32)]).withAlign 0 4).withAlias (.reg .rbp) 1 0).withAlias
  (.reg .r13) 2 8
def S519 : SState := ((init [5456, 16] [(.rsp, .ptr 0 32)]).withAlign 0 4).withAlias (.reg .r13) 1 8

end

end X86.Pilot.StackOpenWalksO
