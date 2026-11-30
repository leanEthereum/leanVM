module

public import X86.Auto.WrInfer
public import X86.Code.F.Write_125463c8
public meta import X86.Code.F.Write_125463c8
public meta import X86.Sym
public meta import X86.Auto.WrInfer

/-!
# `Source::write` (`Write_125463c8`): the skeleton, frame `824` (entry RSP `24 mod 32`)

The result's slot (`Option<[F128; 2]>`) and `source` are regions by their entry registers (RDI, RSI). Named values:
`p` (20), `rows` (21) and its length (22), the table (23) and its length (24), `rows.len() / BITS` as the binary
computes it (25), the pair `r` (26, born at the pair head), the chunk `e` (27, born at the chunk head), the carved
chunks (28 both table rows', 30 `rows`'); `Witness`: the layer (31, carved 32 and 35), its header (33, carved 34), the
result of `Layer::state` (36), the padding (38, its length 39), `56 segment` (40), its element (carved 41, 42). Heap
ranges: `rows`; the table (`Table`); the layer, its header, the padding (`Witness`).
-/

namespace X86.Auto.Wr824

open X86 X86.Sym X86.Cfg X86.Code.F.Write_125463c8

@[expose] public section

def fsz : Nat := 824

def named : List (Nat × Sym) := [(20, .var 3), (21, .var 2), (22, .var 8),
  (23, .load 2 8 8), (24, .load 2 16 8),
  (25, .bin .mulhi .W64 (.lit 737869762948382065) (.bin .shr .W64 (.var 8) (.lit 6)))]

def x16 (x : Sym) : Sym := .bin .shl .W64 x (.lit 4)
def rowsH : Sym × Sym := (.var 21, x16 (.var 22))
def tblH : Sym × Sym := (.var 23, x16 (.var 24))

def add (a b : Sym) : Sym := .bin .add .W64 a b
def mulc (a : Sym) (c : Nat) : Sym := .bin .mul .W64 a (.lit c)

/-- The low row's chunk `table + 102400 p + 51200 r + 128 e`, the high row's `+ 25600`, `rows`' `rows + 25600 r + 128
e`. -/
def loX : Sym := add (.var 23) (add (mulc (.var 20) 102400) (add (mulc (.var 26) 51200) (mulc (.var 27) 128)))
def hiX : Sym := add loX (.lit 25600)
def rwX : Sym := add (.var 21) (add (mulc (.var 26) 25600) (mulc (.var 27) 128))

def iO : Nat := labelAt code ".LWrite_125463c8_13"
def iI : Nat := labelAt code ".LWrite_125463c8_14"
/-- `Witness`: the layer's pointer loaded, its first word loaded, before `layer.state`, the padding's element read. -/
def iL : Nat := labelAt code ".LWrite_125463c8_5" + 2
def iH : Nat := iL + 1
def iS : Nat := iL + 16
def iP : Nat := labelAt code ".LWrite_125463c8_18" + 5

/-- `Table`: the table's pointer loaded (`movq 8(%rsi), %rcx`). -/
def iB : Nat := 23

def stops : List Nat := [10, iB, iO, iI, iL, iH, iS, iP]

def cE : Cut2H := { entryCut code jumps fsz [(5, 40), (4, 160)] (stops := some stops) (align := 5) with
  heap := [(.var 2, x16 (.var 8))] }

/-- The layer's two words (31 its address), the layer's header (33 its address), the padding (38, 39 its length). -/
def layH : Sym × Sym := (.var 31, .lit 16)
def hdrH : Sym × Sym := (.var 33, .lit 56)
def padH : Sym × Sym := (.var 38, mulc (.var 39) 56)

def sk0 (cuts : List CutKind) : Skel where
  code := code
  jumps := jumps
  fsz := fsz
  entry := cE
  named := named ++ [(38, .load 2 32 8), (39, .load 2 40 8)]
  heap := [rowsH]
  regions := [(5, 40), (4, 160)]
  stopList := some stops
  align := 5
  stepped := some [26, 27]
  cuts := cuts

/-- Cuts 1 to 21: the realigned frame, `Table` (the table's pointer loaded, the table a heap range, the pair's head,
the chunk's head, the table's chunks carved, back from `mul_unreduced` and `reduce`, `rows`' chunk carved), `Witness`
(the layer's pointer loaded, `rows` given to the outer ranges, the layer a heap range and carved, its header likewise,
back from `memset`, the written block's path, the layer carved again, back from `Layer::state` and
`PackFold::rows`). -/
def sk : Skel := sk0 [.stop 10,
    .stop iB none [(23, .load 2 8 8)],
    .heapAdd 2 tblH,
    .stop iO (some [rowsH, tblH]) [(26, .lit 0)] [] [add (.var 23) (add (mulc (.var 20) 102400)
      (add (mulc (.var 26) 51200) (.lit 25696))), add (.var 21) (add (mulc (.var 26) 25600) (.lit 96))],
    .stop iI (some [rowsH, tblH]) [(27, .lit 0)] [] [mulc (.var 27) 128],
    .carve 5 28 loX 25728 1,
    .call 6 [],
    .call 7 [],
    .carve 8 30 rwX 128 0,
    .stop iL none [(31, .load 2 8 8)],
    .heapDrop 10,
    .heapAdd 11 layH,
    .carve 12 32 (.var 31) 16 0,
    .stop iH (some [layH]) [(33, .load 3 0 8)],
    .heapAdd 14 hdrH,
    .carve 15 34 (.var 33) 56 1,
    .call 16 [],
    .stop iS (some [layH, hdrH]),
    .carve 18 35 (.var 31) 16 0,
    .call 19 [(.rax, 36)],
    .call 20 []]


auto_cutsW [cF, cB, cT, cO, cI, cIL, cMu, cRd, cRC, cL, cW, cLA, cLC, cH, cHA, cHC, cMs, cS, cSC, cSt, cRw] := sk

end

end X86.Auto.Wr824
