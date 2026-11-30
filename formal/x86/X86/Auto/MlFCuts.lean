module

public import X86.Auto.Cuts
public import X86.Code.F.Multilinear_fold_85cb3a14
public import X86.Code.Loc.Multilinear_fold_85cb3a14
public meta import X86.Code.F.Multilinear_fold_85cb3a14
public meta import X86.Code.Loc.Multilinear_fold_85cb3a14
public meta import X86.Sym
public meta import X86.Auto.Cuts

/-!
# `multilinear::fold` (`Multilinear_fold_85cb3a14`): the skeleton

Named values: the table (18), `n` (19), `width` (20), `out` (21), the challenge (22, 23), the block (24, `malloc`'s
result). The entry's frame: six pushes, 120 bytes, the callees' return slot (176 bytes below the return address).
-/

namespace X86.Auto.MlF

open X86 X86.Sym X86.Cfg X86.Code.F.Multilinear_fold_85cb3a14

@[expose] public section

def named : List (Nat × Sym) := [(18, .var 4), (19, .var 3), (20, .var 2), (21, .var 5), (22, .var 8),
  (23, .var 9)]

def cE : Cut2H :=
  { toCut2 := Cut2.entry 176 [(5, 24)] [] [] (retOf code jumps (heads code jumps)
      { toCut2 := Cut2.entry 176 [(5, 24)] [] [] }) }

/-- The table, `16 n` bytes; the block, `16 (n >> 1)` bytes; over the entry's registers (fixed at every cut). -/
def tabH : Sym × Sym := (.var 4, .bin .mul .W64 (.var 3) (.lit 16))
def blkH : Sym × Sym := (.var 24, .bin .shl .W64 (.bin .shr .W64 (.var 3) (.lit 1)) (.lit 4))

/-- The table a heap range, back from `malloc`. -/
def sk : Skel where
  code := code
  jumps := jumps
  fsz := 176
  entry := cE
  named := named
  regions := [(5, 24)]
  cuts := [.heapAdd 0 tabH, .call 1 [(.rax, 24)] (some [tabH, blkH]), .stop 42 (some [tabH, blkH]),
    .stop 47 (some [tabH, blkH])]

auto_cuts [cT, cA, c42, c47] := sk

/-- After the division (`.L_8`, both `DIV`s' join): `n % 2 width` (25) in RDX. -/
def c48 : Cut2H :=
  { c42 with i := 48, regs := (c42.regs.filter fun p => p.1 != .rax && p.1 != .rcx && p.1 != .rdx) ++
      [(.rdx, .var 25)], heap := [tabH, blkH] }

/-- `len` (26), the low row (27), the rows' count left (28), the column `j` (29). -/
def loX : Sym := .bin .add .W64 (.var 27) (.bin .mul .W64 (.var 29) (.lit 16))
def hiX : Sym := .bin .add .W64 loX (.bin .mul .W64 (.var 20) (.lit 16))
def outX : Sym := .bin .add .W64 (.var 24) (.bin .mul .W64 (.bin .add .W64 (.var 26) (.var 29)) (.lit 16))

/-- The named values over a cut's own environment. -/
def ids (n : Nat) : List (Nat × Sym) := (List.range n).map fun j => (18 + j, .var (18 + j))

/-- From the join: the pairs' loop (`.L_12`, `.L_16`) and the columns' loop (`.L_17`). -/
def sk2 : Skel where
  code := code
  jumps := jumps
  fsz := 176
  entry := c48
  named := ids 8
  regions := [(5, 24)]
  heap := [tabH, blkH]
  cuts := [.head 0 none [(26, .lit 0), (27, .var 18), (28, .bin .sub .W64 (.var 19) (.var 25))] [] [] []
      (some [26, 27, 28]),
    .head 1 none [] [] [] [] (some [26, 27, 28]),
    .head 2 none [(29, .lit 0)] [] [.bin .add .W64 (.lit 8) (.bin .mul .W64 (.var 29) (.lit 16)),
      .bin .sub .W64 (.var 20) (.var 29)] [] (some [29])]

auto_cuts [c65r, c72r, c85r] := sk2

/-- `32 width` at `64(%rsp)`, from the join on. -/
def w72 : Write := ⟨0, 72, 8, .bin .shl .W64 (.var 20) (.lit 5)⟩
/-- A template without registers `rs` (located at the first edge only). -/
def dropRegs (c : Cut2H) (rs : List Reg64) : Cut2H := { c with regs := c.regs.filter fun p => !rs.contains p.1 }
/-- A template with word `o` of the frame written as the code computes it. -/
def setW (c : Cut2H) (o : Nat) (v : Sym) : Cut2H :=
  { c with words := c.words.map fun w => if w.r == 0 && w.off == o then { w with v := v } else w }

/-- The pairs' heads: RBX (`out`, then the high row) and RDX (`n % 2 width`, then `mul`'s) dropped. -/
def w104 : Write := ⟨0, 104, 8, .bin .sub .W64 (.var 28) (.bin .mul .W64 (.var 20) (.lit 2))⟩
def c65 : Cut2H := { dropRegs c65r [.rbx, .rdx] with words := c65r.words ++ [w72] }
def c72 : Cut2H := setW (dropRegs c72r [.rbx, .rdx]) 72 w72.v

/-- The columns' head with the registers the back edge keeps (R13 is `width` at the first edge, the challenge's low half
on the back edge). -/
def c85 : Cut2H :=
  setW (setW (setW (dropRegs c85r [.rax, .rbx, .rdx, .rdi, .r13]) 72 w72.v) 120
    (.bin .add .W64 (.var 24) (.bin .shl .W64 (.var 26) (.lit 4))))
    104 w104.v

/-- Column `j`'s low and high elements carved. -/
def sk3 : Skel where
  code := code
  jumps := jumps
  fsz := 176
  entry := c85
  named := ids 12
  regions := [(5, 24)]
  heap := [tabH, blkH]
  cuts := [.carve 0 30 loX 16 0, .carve 1 31 hiX 16 0]

auto_cuts [cL, cHr] := sk3

/-- Both elements carved at once (`carveOk2`), with their aliases; its walk returns from `mul` at 98. -/
def cH : Cut2H := { cHr with aliases := cL.aliases ++ cHr.aliases, hregs := [(2, 0), (3, 0)], ret := 98 }

/-- Back from `mul`: the low element's words kept in R12 and RBP (35, 36). -/
def sk4 : Skel where
  code := code
  jumps := jumps
  fsz := 176
  entry := cH
  named := ids 14
  regions := [(5, 24)]
  heap := [tabH, blkH]
  cuts := [.call 0 [(.rax, 32), (.rdx, 33)] none [(35, .load 2 0 8), (36, .load 2 8 8)]]

auto_cuts [cCr] := sk4

/-- The output's address at `112(%rsp)`. -/
def w120 : Write := ⟨0, 120, 8, .bin .add .W64 (.var 24) (.bin .shl .W64 (.var 26) (.lit 4))⟩
/-- Back from `mul`, the frame words the call's inference drops (terms with a shift or a subtraction). -/
def cC : Cut2H := { cCr with words := cCr.words ++ [w72, w120, w104] }

/-- The output element carved. -/
def sk5 : Skel where
  code := code
  jumps := jumps
  fsz := 176
  entry := cC
  named := ids 19
  regions := [(5, 24)]
  heap := [tabH, blkH]
  cuts := [.carve 0 34 outX 16 1]

auto_cuts [cOr] := sk5

/-- The output element's aliases: `112(%rsp)` plus R14, `8` past the element. -/
def rsiX : Sym := .bin .add .W64 (.var 24) (.bin .shl .W64 (.var 26) (.lit 4))
def r14X : Sym := .bin .add .W64 (.bin .mul .W64 (.var 29) (.lit 16)) (.lit 8)
def cO : Cut2H := { cOr with aliases := [(.bin .add .W64 rsiX r14X, 2, 8), (.bin .add .W64 r14X rsiX, 2, 8)] }

end

end X86.Auto.MlF
