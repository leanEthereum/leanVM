module

public import ProverAsm.Bus.X64.Products.R.Cuts

/-!
# `gkr::prove_products_with`'s cuts: `BIN`, the layers' loop's head and the binary layer

From `bin` (`.LBB384_176`, directive 1401, `LH`'s exit with more than one leaf) the code sets the
loop's words (the `ones`' slices, `600(%rsp)` the ground's value `ps + 8`, the point empty) and
enters the layers' loop at `lp` (`.LBB384_177`, 1435; `CH`'s exit with a layer left): RAX, R15,
`80(%rsp)` the point's cap, pointer and length, R14 the layer. At `BIN.hd` (`.LBB384_179`, 1457;
from `BIN.nx`, `.LBB384_178`, 1447, after a binary layer) it samples `λ` (the ground taken, else
`duplex`, back at `BIN.dl`), then an even layer goes to `Q` (`qs`, `.LBB384_242`, 2039) and an
odd one is the binary layer: per tree the layer below's `Vec` (`ptr_t + 24 (layer - 1)`, regions
11 to 13, read-only; `layer - 1 < len` else `.LBB384_1088`, 8932), its left node and its right
one (its second node, or `F192::ONE` at `.Lanon…51` when it has one; else `.LBB384_1055`, 8764),
at `BIN.t0`, `BIN.t1`, `BIN.t2` (regions 14 and 15, read-only); the six nodes added
(`ps.add_scalars`, inlined as in `R`: the ground's tag zero else `.LBB384_1047`, 8742; `duplex`;
the lane bound, else `.LBB384_1045`, 8733; the push, through `do_reserve_and_handle`), the
challenge sampled (`BIN.ch`, `.LBB384_227`, 1810: at 672), the values folded (at 2944), the point
`vec![challenge]` (`malloc(24)`, `BIN.ml`, null at `.LBB384_1057`, 8780; `BIN.mk` its block,
region 11, born), the old point freed (`BIN.fr`), then `BIN.nx`; at layer 0 `RET`'s `res`.

Ghosts: 150 to 153 the point's cap, pointer, the layer, the point's length (at `lp`, `BIN.hd`),
154 `24 layer - 8` (R12), 155 `layer - 1`; 129 to 131 the layer below's `Vec`s; 132 to 137 the
nodes (left, right per tree); 160 to 177 the nodes' lanes (`160 + 6 t + 3 s + j`); 144 the count,
145 the proof's length, 146 the push's 24 bytes; 178 to 180 the challenge; 181 the new point's
block.
-/

namespace ProverAsm.Bus.X64.Products

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

namespace BIN

open R

def v (j : Nat) : Sym := .var j

/-- The loop's words: `ps` and its ground's value and proof's bytes, `D`, the result, the layers'
`Vec`s' copy. -/
def wLoop : List Write :=
  [⟨8, 64, 8, v 3⟩, ⟨8, 600, 8, .bin .add .W64 (v 3) (.lit 8)⟩,
    ⟨8, 592, 8, .bin .add .W64 (v 3) (.lit 240)⟩, ⟨8, 120, 8, v 26⟩, ⟨8, 2912, 8, v 5⟩] ++ wCp

/-- In the binary layer: the point's cap and pointer, the layer below. -/
def wBin : List Write := wLoop ++ [⟨8, 80, 8, v 150⟩, ⟨8, 32, 8, v 151⟩]

def wBin1 : List Write := wBin ++ [⟨8, 128, 8, v 155⟩]

/-- Tree 0's nodes' lanes in the frame: the left node, the right's third. -/
def wT0 : List Write := [⟨8, 96, 8, v 160⟩, ⟨8, 160, 8, v 161⟩, ⟨8, 224, 8, v 162⟩, ⟨8, 48, 8, v 165⟩]

/-- Tree 1's: the left node, the right's first and third. -/
def wT1 : List Write :=
  [⟨8, 1440, 8, v 166⟩, ⟨8, 56, 8, v 167⟩, ⟨8, 40, 8, v 168⟩, ⟨8, 336, 8, v 169⟩, ⟨8, 464, 8, v 171⟩]

/-- Tree 2's: the left node, the right. -/
def wT2 : List Write :=
  [⟨8, 384, 8, v 172⟩, ⟨8, 392, 8, v 173⟩, ⟨8, 304, 8, v 174⟩, ⟨8, 352, 8, v 175⟩,
    ⟨8, 360, 8, v 176⟩, ⟨8, 512, 8, v 177⟩]

/-- The words through the six pushes. -/
def wAll : List Write := wBin1 ++ wT0 ++ wT1 ++ wT2

/-- The registers through the pushes: R12, the right node of tree 0's first two lanes in RBX,
R14, tree 1's second in R15. -/
def keep : List (Reg64 × Sym) := [(.r12, v 154), (.rbx, v 163), (.r14, v 164), (.r15, v 170)]

/-- The layer below's `Vec` of tree `t`: `ptr_t + 24 layer - 8`, its length at 16. -/
def below (t : Nat) : Sym := .bin .add .W64 (v (121 + 3 * t)) (v 154)

/-- The layer below's `Vec`s (regions 11 to 13). -/
def hdR : List (Nat × Nat) := psR ++ [(129, 24), (130, 24), (131, 24)]
def hdA : List (Sym × Nat × Int) := psA ++ [(below 0, 11, 16), (below 1, 12, 16), (below 2, 13, 16)]

/-- A tree's nodes: RAX the left (region 14), RCX the right (region 15), read-only. -/
def nodes (i t : Nat) (regs : List (Reg64 × Sym)) (w : List Write) : Cut2 :=
  cut2 i ((.rax, .ptr 14 0) :: (.rcx, .ptr 15 0) :: regs) w
    (rs := hdR ++ [(132 + 2 * t, 24), (133 + 2 * t, 24)]) (al := hdA) (ro := [11, 12, 13, 14, 15])

/-- The loop's head after a layer: RAX, R15 the point's cap and pointer, R14 the layer; the
point's length at 80. -/
def lpC : Cut2 :=
  cut2 1435 [(.rax, v 150), (.r15, v 151), (.r14, v 152)] (wLoop ++ [⟨8, 80, 8, v 153⟩]) (rs := psR)
    (al := psA)

/-- `.LBB384_178` (1447), after the binary layer: R12, R15 the new point's block; the layer below
at 128. -/
def nx : Cut2 := cut2 1447 [(.r12, v 154), (.r15, v 151)] (wLoop ++ [⟨8, 128, 8, v 152⟩]) (rs := psR) (al := psA)

/-- `.LBB384_179` (1457): R12, R14 the layer, RBX the point's length. -/
def hd : Cut2 := cut2 1457 [(.r12, v 154), (.r14, v 152), (.rbx, v 153)] wBin (rs := psR) (al := psA)

/-- After `λ`'s `duplex` (1476). -/
def dl : Cut2 := cut2 1476 [(.r12, v 154), (.r14, v 152), (.rbx, v 153)] wBin (rs := psR) (al := psA)

/-- `.LBB384_182` (1478), the binary layer: the layer below's `Vec`s. -/
def lb : Cut2 :=
  cut2 1478 [(.r12, v 154), (.r14, v 152)] wBin (rs := hdR) (al := hdA) (ro := [11, 12, 13])

/-- Tree 0's nodes (`.LBB384_186`, 1497). -/
def t0 : Cut2 := nodes 1497 0 [(.r12, v 154)] wBin1

/-- Tree 1's (`.LBB384_190`, 1523): RBX, R14 tree 0's right node's first lanes. -/
def t1 : Cut2 := nodes 1523 1 [(.r12, v 154), (.rbx, v 163), (.r14, v 164)] (wBin1 ++ wT0)

/-- Tree 2's (`.LBB384_194`, 1552): R15 tree 1's right node's second lane. -/
def t2 : Cut2 := nodes 1552 2 keep (wBin1 ++ wT0 ++ wT1)

/-- A push: the directives of `duplex`'s return, of the lane store, of `do_reserve_and_handle`'s
return and of the push's head. -/
structure Push where
  dx : Nat
  ln : Nat
  rv : Nat
  hd : Nat

/-- After `duplex`: R13 `ps`. -/
def Push.dxC (p : Push) : Cut2 := cut2 p.dx ((.r13, v 3) :: keep) wAll (rs := psR) (al := psA)

/-- The lane store: RDI the count, `4 c < 13`. -/
def Push.lnC (p : Push) : Cut2 :=
  { cut2 p.ln ((.rdi, v 144) :: keep) wAll (rs := psR) (al := psA) with
    bounds := alignB ++ [(.bin .shl .W64 (v 144) (.lit 2), 13)] }

/-- After `do_reserve_and_handle`. -/
def Push.rvC (p : Push) : Cut2 := cut2 p.rv keep wAll (rs := psR) (al := psA)

/-- The push's head: RSI the proof's length, its 24 bytes after (region 11). -/
def Push.hdC (p : Push) : Cut2 :=
  cut2 p.hd ((.rsi, v 145) :: keep) wAll (rs := psR ++ [(146, 24)]) (al := psA ++ [(tail, 11, 0)])

/-- The six pushes: tree 0's left and right nodes, tree 1's, tree 2's. -/
def pushes : List Push :=
  [⟨1572, 1574, 1996, 1592⟩, ⟨1613, 1615, 2004, 1631⟩, ⟨1650, 1652, 2012, 1670⟩,
    ⟨1691, 1693, 2020, 1710⟩, ⟨1730, 1732, 2028, 1748⟩, ⟨1767, 1769, 2036, 1785⟩]

/-- The challenge (`.LBB384_227`, 1810), at 672. -/
def wCh : List Write := wAll ++ [⟨8, 672, 8, v 178⟩, ⟨8, 680, 8, v 179⟩, ⟨8, 688, 8, v 180⟩]

def ch : Cut2 := cut2 1810 keep wCh (rs := psR) (al := psA)

/-- After `malloc(24)` (1979): RAX the block (ghost 181). -/
def ml : Cut2 := cut2 1979 [(.r12, v 154), (.rax, v 181)] wCh (rs := psR) (al := psA)

/-- The block not null (1981): region 11, born. -/
def mk : Cut2 :=
  cut2 1981 [(.r12, v 154), (.rax, .ptr 11 0)] wCh (rs := psR ++ [(181, 24)]) (born := [11])

/-- After the old point's `free` (1990): R15 the new point's block. -/
def fr : Cut2 := cut2 1990 [(.r12, v 154), (.r15, v 181)] (wLoop ++ [⟨8, 128, 8, v 155⟩]) (rs := psR) (al := psA)

/-- `BIN`'s walks' stops: its cuts, `qs` (2039), `res` (1358), the panics. -/
def stops : List Nat :=
  [1435, 1447, 1457, 1476, 1478, 1497, 1523, 1552] ++
    pushes.flatMap (fun p => [p.dx, p.ln, p.rv, p.hd]) ++
    [1810, 1979, 1981, 1990, 2039, 1358, 8733, 8742, 8764, 8780, 8932]

end BIN

open BIN in
/-- **`BIN`'s entry** (`.LBB384_176`, directive 1401), `LH`'s exit: RDX `ps`. -/
def bin : Cut2 :=
  cut2 1401 [(.rdx, v 3)] ([⟨8, 64, 8, v 3⟩, ⟨8, 592, 8, .bin .add .W64 (v 3) (.lit 240)⟩,
    ⟨8, 120, 8, v 26⟩, ⟨8, 2912, 8, v 5⟩] ++ R.wCp) (rs := R.psR) (al := R.psA)

/-- **The layers' loop's head** (`.LBB384_177`, directive 1435), `CH`'s exit. -/
def lp : Cut2 := BIN.lpC

end

end ProverAsm.Bus.X64.Products
