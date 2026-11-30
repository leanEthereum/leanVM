module

public import X86.Auto.Cuts
public import X86.Code.F.Multilinear_eq_table_serial_5b3c2f89
public import X86.Code.Loc.Multilinear_eq_table_serial_5b3c2f89
public meta import X86.Code.F.Multilinear_eq_table_serial_5b3c2f89
public meta import X86.Code.Loc.Multilinear_eq_table_serial_5b3c2f89
public meta import X86.Sym
public meta import X86.Auto.Cuts

/-!
# `multilinear::eq_table_serial` (`Multilinear_eq_table_serial_5b3c2f89`): the skeleton

Named values: the output (18), `r` (19), `n` (20), the table's bytes `16 << n` (21) and length `1 << n` (22), the
table `q` (23, `calloc`'s), `eq[0]` (24), the level `i` (25, born at the outer head), `r[i]` (26), `r_i`'s words
(27, 28) and `2^i`, `16 · 2^i` (29, 30), born at the inner head with the turn `t` (31), `eq[t]` (32, 36), `mul`'s
product (33, 34), `eq[2^i + t]` (35). Heap ranges: `r`, from the entry; the table, from `calloc`. Region: the
output's header. Walks stop at the outer head (`.L5`), the inner head (`.L9`) and the first XOR into `eq[t]` (the
stores into `eq[2^i + t]` and `eq[t]` need one element each, and a cut carves one).
-/

namespace X86.Auto.ETS

open X86 X86.Sym X86.Cfg X86.Code.F.Multilinear_eq_table_serial_5b3c2f89

@[expose] public section

/-- `n & 63` as the code computes it. -/
def nM (x : Sym) : Sym := .bin .and .W32 (.un .trunc .W32 x) (.lit 63)

def named : List (Nat × Sym) := [(18, .var 5), (19, .var 4), (20, .var 3), (21, .bin .shl .W64 (.lit 16) (nM (.var 3))),
  (22, .bin .shl .W64 (.lit 1) (nM (.var 3)))]

def x16 (x : Sym) : Sym := .bin .shl .W64 x (.lit 4)

/-- `r`, the table. -/
def rH : Sym × Sym := (.var 19, x16 (.var 20))
def tH : Sym × Sym := (.var 23, .var 21)

/-- `r[i]`, `eq[t]`, `eq[2^i + t]`. -/
def riX : Sym := .bin .add .W64 (.var 19) (.bin .mul .W64 (.var 25) (.lit 16))
def tX : Sym := .bin .mul .W64 (.var 31) (.lit 16)
/-- `q + 16 t`, `q + 16 · 2^i + 16 t`, over `q + 8` (37, the frame word the inner loop reads). -/
def etX : Sym := .bin .add .W64 (.var 37) (.bin .add .W64 (.lit 18446744073709551608) tX)
/-- `16 · 2^i` and `max(2^i, 1)` as the code computes them, at `r[i]`'s carve. -/
def pT : Sym := .bin .shl .W64 (.lit 16) (.var 25)
def cT : Sym := .bin .add .W64 (.bin .shr .W64 pT (.lit 4))
  (.ite (.cmp .ult .W64 (.bin .shr .W64 pT (.lit 4)) (.lit 1)) (.lit 1) (.lit 0))

def ehX : Sym := .bin .add .W64 (.var 37) (.bin .add .W64 (.lit 18446744073709551608) (.bin .add .W64 pT tX))

/-- `eq[t]`'s address plus 8, R14 in the inner loop. -/
def r14X : Sym := .bin .add .W64 (.var 37) tX

def oL : Nat := labelAt code ".LMultilinear_eq_table_serial_5b3c2f89_5"
def iL : Nat := labelAt code ".LMultilinear_eq_table_serial_5b3c2f89_9"
/-- The first XOR into `eq[t]`, after `mul`'s call and the two stores. -/
def xL : Nat := iL + 8

def stops : List Nat := [oL, iL, xL]

def cE : Cut2H := { entryCut code jumps 96 [(5, 24)] [] (some stops) with heap := [(.var 4, x16 (.var 3))] }

def sk : Skel where
  code := code
  jumps := jumps
  fsz := 96
  entry := cE
  named := named
  heap := [rH, tH]
  regions := [(5, 24)]
  dirty := [(1, 0, 24)]
  stepped := some [25, 31]
  stopList := some stops
  cuts := [.callRet (callAt code locFiles locs "calloc") [(.rax, 23)] (some [rH, tH]),
    .carve 1 24 (.var 23) 16 1,
    .stop oL none [(25, .lit 0), (37, .bin .add .W64 (.lit 8) (.var 23)),
      (38, .bin .add .W64 (.var 19) (x16 (.var 20)))] [] [riX] [2, 10],
    .carve 3 26 riX 16 0,
    .stop iL none [(27, .load 2 0 8), (28, .load 2 8 8), (29, cT), (31, .lit 0)] []
      [r14X, .bin .sub .W64 (.var 29) (.var 31), pT] [4, 10],
    .carve 5 32 etX 16 1,
    .call 6 [(.rax, 33), (.rdx, 34)],
    .carve 7 35 ehX 16 1,
    .stop xL none [] [] [r14X] [8],
    .carve 9 36 etX 16 1]

/-- The values a head's back edge steps: the level at the outer head, the turn at the inner one. -/
def stepsAt : Nat → List Nat
  | 2 => [25]
  | 4 => [31]
  | _ => []

/-- On an edge after the entry into head `j`, every named value but `stepsAt j` kept as it is (`2^i`, born at the
inner head's first edge, is located only with the turn in RBX: `Skel.keepσ` would solve it). -/
def keepσ (j s : Nat) : List (Nat × Sym) :=
  if sk.isEntry s then [] else Skel.idσ ((sk.kept.map (·.1)).filter fun v => !(stepsAt j).contains v)

/-- Each head's defining edge: the first in its `srcs` (`Skel.defSrc` takes the one locating the most values, here
the back edge). -/
def defAt (j : Nat) : Option Nat := match sk.cuts[j]? with
  | some (.stop _ _ _ _ _ (s :: _) _) => some s
  | _ => none

/-- `Skel.inferHead` from `defAt`. -/
def inferHead (cs : List Cut2H) (j hd : Nat) (heap : Option (List (Sym × Sym))) (init : List (Nat × Sym))
    (elems : List (Nat × Nat × Nat)) (forms : List Sym) : Option Cut2H := do
  let s ← defAt j
  let A ← cs[s]?
  let lf ← (sk.leaves A).find? (·.stop == .at hd)
  let nm := init ++ (if sk.isEntry s then sk.live else sk.kept)
  let c := sk.withRegions (inferAt hd sk.fsz nm lf.S (heap := heap.getD sk.heap)) elems
  let c := Skel.withForms nm forms lf.S (Skel.unPtrs nm forms A lf.S (Skel.fixPtrs A lf.S c))
  some { c with ret := retOf sk.code sk.jumps sk.stops c sk.align }

/-- `Skel.infer1` with `inferHead`. -/
def infer1 (cs : List Cut2H) (j : Nat) : CutKind → Option Cut2H
  | .stop i heap init elems forms _ _ => inferHead cs j i heap init elems forms
  | c => sk.infer1 cs j c

/-- `Skel.prune1` with `keepσ`, every edge pruning (the heads' `srcs` are the feasible edges). -/
def prune1 (cs : List Cut2H) (j : Nat) (B : Cut2H) : Cut2H :=
  let d := defAt j
  (List.range cs.length).foldl (fun B s =>
    if !sk.feasible j s then B else match cs[s]? with
      | some A => (sk.leaves A).foldl (fun B lf =>
        if lf.stop == .at B.i then
          prune (sk.σE s ++ (if d == some s then sk.initOf j else []) ++ keepσ j s) A B lf.S else B) B
      | none => B) B

/-- `Skel.round` with `prune1`. -/
def round (cs : List Cut2H) : List Cut2H :=
  let cs1 := sk.cuts.zipIdx.foldl (fun acc q => acc.set (q.2 + 1) ((infer1 acc q.2 q.1).getD sk.entry)) cs
  let cs2 := sk.cuts.zipIdx.foldl (fun acc q => match q.1 with
    | .head .. | .stop .. => acc.set (q.2 + 1) (prune1 cs1 q.2 (acc[q.2 + 1]?.getD sk.entry))
    | _ => acc) cs1
  sk.cuts.zipIdx.foldl (fun acc q => match q.1 with
    | .head .. | .stop .. => acc
    | _ => acc.set (q.2 + 1) ((infer1 acc q.2 q.1).getD sk.entry)) cs2

def fix : Nat → List Cut2H → List Cut2H
  | 0, cs => cs
  | n + 1, cs => let cs' := round cs; if (cs'.zip cs).all fun p => Skel.cutEq p.1 p.2 then cs else fix n cs'

#eval show Lean.Elab.Command.CommandElabM Unit from X86.Auto.addCuts [`cA, `cZ, `cO, `cR, `cI, `cS, `cK, `cH, `cX,
  `cL] ((fix 8 (sk.entry :: sk.cuts.map fun _ => sk.entry)).drop 1)

end

end X86.Auto.ETS
