module

public import ProverAsm.Bus.X64.Products.BIN.Cuts

/-!
# `gkr::prove_products_with`'s cuts: `CH`, the quaternary layer's children

From `ch` (`.LBB384_335`, directive 2689, `Q`'s exit after the last round) the code adds each
tree's four children (`tree.children()`, the trees' children `Vec`s at `1808 + 104 t`, their
length at least 4, else `.LBB384_1063`, directive 8818) by `ProverState::add_scalar`, samples the
low and the high challenge (at 1472 and 672, inlined: the ground taken, `duplex`), folds the
values (at `2944 + 24 t`), builds the new point (`malloc(48)`, else `.LBB384_1087`, 8927), frees
the old, extends it by the round point (`2184`: its cap, pointer, length; a nonempty one through
`RL`'s `.LBB384_1034`, 8643, back at `ch368` or `ch369`), frees the round point's block
(`ch368`, `.LBB384_368`, 3028) and the trees' twelve `Vec`s (from `ch369`, `.LBB384_369`, 3031),
then the layer `layer - 2` (`2584`) again (`BIN`'s `.LBB384_177`, 1435) or the result (`RET`'s
`.LBB384_169`, 1358).

The cuts state the live registers over ghosts (an edge's check rewrites no load), the loop's words
(`BIN.wLoop`) and the `ProverState` (own region 0, ghost 3); what else the local area holds is the
invariants'. Inside: `CH.kid t` (2694, 2718, 2742), tree `t`'s children (own region 1, read-only,
ghost `195 + t`); the returns of the twelve `add_scalar` calls (`CH.asRets`), of the two `duplex`
calls (2815, 2829), the second's block (`.LBB384_359`, 2825); the fold loop's head
(`.LBB384_361`, 2848) and exit (2998); `malloc(48)`'s return (3000) and its block (3002, own
region 1, born, ghost 192); the old point's `free` (3015); the twelve `Vec`s' frees (`CH.frees`). Each turn of the fold loop is cut after each of its three
products' carry-less multiplications (`CH.lp1`, `CH.lp2`, `CH.lp3`) and between the products
(`CH.lmA`, `CH.lm`), so that no edge's ghost is a product's whole reduction.

Ghosts: 150, 151 the round point's pointer and the new point's length (`ch368`, `ch369`); 151 to
153 at the frees the new point's pointer, the layer, the point's length; 192 the new point's
block; 195 to 197 the children; 198 to 249 the fold loop's (`CH.turnRegs`, `CH.lp1`).
-/

namespace ProverAsm.Bus.X64.Products

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- **`CH`'s entry** (`.LBB384_335`, directive 2689), `Q`'s exit: R13 `2^59`; the loop's
words, the `ProverState`. -/
def ch : Cut2 := BIN.cutB 2689 [] BIN.wLoop (rs := R.psR) (al := R.psA)

/-- **`.LBB384_368`** (directive 3028), the round point's block to free: RBX its pointer
(`2192(%rsp)`, ghost 150), R12 the new point's length (`504(%rsp)`, ghost 151). -/
def ch368 : Cut2 :=
  BIN.cutB 3028 [(.rbx, .var 150), (.r12, .var 151)] BIN.wLoop (rs := R.psR) (al := R.psA) (ret := 3031)

/-- **`.LBB384_369`** (directive 3031): R12 the new point's length (`504(%rsp)`, ghost 151). -/
def ch369 : Cut2 := BIN.cutB 3031 [(.r12, .var 151)] BIN.wLoop (rs := R.psR) (al := R.psA) (ret := 3037)

namespace CH

open BIN R

/-- A cut of `CH` over the loop's words and the `ProverState`. -/
def cutC (i : Nat) (regs : List (Reg64 × Sym)) (rs : List (Nat × Nat) := []) (ro born : List Nat := [])
    (ret : Nat := 0) : Cut2 :=
  cutB i regs wLoop (rs := psR ++ rs) (al := psA) (ro := ro) (born := born) (ret := ret)

/-- Tree `t`'s children (after their length's check): RAX their pointer, own region 1. -/
def kid (t : Nat) : Cut2 :=
  cutC ([2694, 2718, 2742].getD t 0) [(.rax, .ptr (own 1) 0)] [(195 + t, 96)] [own 1] [own 1] (ret := [2705, 2729, 2753].getD t 0)

/-- The returns of `add_scalar`: RBX `ps`. Each calls the next `add_scalar` (3 directives on) but
the last of a tree's; the last calls the low challenge's `duplex`. -/
def asRets : List Nat := [2705, 2708, 2711, 2714, 2729, 2732, 2735, 2738, 2753, 2756, 2759, 2762]

def asRet (i : Nat) : Cut2 := cutC i [(.rbx, v 3)] (ret := if i = 2762 then 2815 else i + 3)

/-- The returns of the two `duplex`: RBX `ps`; between them `.LBB384_359` (2825), the high
challenge's `duplex` (the low one's taken from the ground, or after its `duplex`). -/
def dx1 : Cut2 := cutC 2815 [(.rbx, v 3)]
def dl2 : Cut2 := cutC 2825 [(.rbx, v 3)] (ret := 2829)
def dx2 : Cut2 := cutC 2829 []

/-- The returns of `malloc(48)` (RAX the block, ghost 192) and the block (own region 1, born). -/
def ml : Cut2 := cutC 3000 [(.rax, v 192)]
def mk : Cut2 := cutC 3002 [(.rax, .ptr (own 1) 0)] [(192, 48)] [] [own 1] (ret := 3015)

/-- After the old point's `free`: R15 the new point's block. -/
def fr : Cut2 := cutC 3015 [(.r15, v 192)]

/-- The returns of the twelve `Vec`s' frees: R12 the point's length, R14 the layer, R15 the new
point's block; the last (3093) the point's length at 80 too (stored at 3088), as `lp` has it. -/
def frees : List Nat := [3037, 3042, 3047, 3052, 3057, 3062, 3067, 3072, 3077, 3082, 3087, 3093]

def freeRet (i : Nat) : Cut2 :=
  cutB i [(.r12, v 153), (.r14, v 152), (.r15, v 151)] (wLoop ++ if i = 3093 then [⟨8, 80, 8, v 153⟩] else [])
    (rs := psR) (al := psA) (ret := ((frees.zip frees.tail).lookup i).getD 0)

/-- The fold loop's turn: RAX `8 k` (`k = 2 + 13 i`, ghost 198, below 29: RAX indexes the trees'
children `Vec`s at `1808 + 104 i`), RCX `2960 + 24 i` in the local area (ghost 199 `i`, below 3:
the folded value's slot), XMM0 to XMM5 the challenges' forms (ghosts 202 to 213). -/
def turnRegs : List (Reg64 × Sym) :=
  [(.rax, .bin .mul .W64 (v 198) (.lit 8)), (.rcx, .bin .add .W64 (.ptr 8 2960) (.bin .mul .W64 (v 199) (.lit 24)))]

def turnV : List (RegMm × List Sym) :=
  [.mm0, .mm1, .mm2, .mm3, .mm4, .mm5].zipIdx.map fun (r, j) => (r, [v (202 + 2 * j), v (203 + 2 * j)])

def turnB : List (Sym × Nat) := [(v 198, 29), (v 199, 3)]

/-- A cut in the fold loop's turn: `regs` and the turn's registers, the challenges' forms and
`vr`; the turn's tree's children (own region 1, ghost 200, read-only) when `kid`. -/
def turnCut (i : Nat) (regs : List (Reg64 × Sym)) (vr : List (RegMm × List Sym)) (kid : Bool := false) :
    Cut2 :=
  let c := if kid then cutC i ((.rdi, .ptr (own 1) 0) :: regs ++ turnRegs) [(200, 96)] [own 1] [own 1]
    else cutC i (regs ++ turnRegs)
  { c with vregs := turnV ++ vr, bounds := c.bounds ++ turnB }

/-- XMM register `r`'s lanes, ghosts `g` and `g + 1`. -/
def vg (r : RegMm) (g : Nat) : RegMm × List Sym := (r, [v g, v (g + 1)])

/-- The fold loop's head (`.LBB384_361`, 2848). -/
def lh : Cut2 := turnCut 2848 [] []

/-- The turn's tree's children (2853): RDI their pointer, own region 1 (ghost 200). -/
def lk : Cut2 := turnCut 2853 [] [] true

/-- After the first product's carry-less multiplications (2881), before its reduction: R8 the
children's third word (ghost 227), RSI and R9 the second pair's words (225, 226), XMM6 their first
two (228, 229), XMM7 R9 broadcast, XMM8, XMM9, XMM11 the products (230 to 235). -/
def lp1 : Cut2 :=
  turnCut 2881 [(.r8, v 227), (.rsi, v 225), (.r9, v 226)]
    [vg .mm6 228, (.mm7, [v 226, v 226]), vg .mm8 230, vg .mm9 232, vg .mm11 234] true

/-- The turn's middle (directive 2906, between the first two products): RDI the children (own
region 1), RDX the first product's high word (ghost 222), RSI and R9 the second pair's words (225,
226), XMM6 the first product (223, 224), XMM7 R9 broadcast, XMM15 the reduction table (218, 219). -/
def lmA : Cut2 :=
  turnCut 2906 [(.rdx, v 222), (.rsi, v 225), (.r9, v 226)]
    [vg .mm6 223, (.mm7, [v 226, v 226]), vg .mm15 218] true

/-- After the second product's carry-less multiplications (2924): RDX, RSI as at `lmA`, XMM6 the
first product, XMM7, XMM8, XMM9, XMM11 the second's terms (236 to 243), XMM15 the table. -/
def lp2 : Cut2 :=
  turnCut 2924 [(.rdx, v 222), (.rsi, v 225)]
    [vg .mm6 223, vg .mm7 236, vg .mm8 238, vg .mm9 240, vg .mm11 242, vg .mm15 218]

/-- The turn's last product (directive 2950): XMM6 the sum so far (ghosts 214, 215), XMM7 the last
factor (216, 217), XMM15 the reduction table (218, 219), RDX, R10 the high words (220, 221). -/
def lm : Cut2 :=
  turnCut 2950 [(.rdx, v 220), (.r10, v 221)] [vg .mm6 214, vg .mm7 216, vg .mm15 218]

/-- After the last product's carry-less multiplications (2968): RDX the high word, XMM6 the sum,
XMM7, XMM8, XMM9 the last product's terms (244 to 249), XMM15 the table. -/
def lp3 : Cut2 :=
  turnCut 2968 [(.rdx, v 220)] [vg .mm6 214, vg .mm7 244, vg .mm8 246, vg .mm9 248, vg .mm15 218]

/-- The fold loop's exit (2998). -/
def ex : Cut2 := cutC 2998 [] (ret := 3000)

/-- `CH`'s walks' stops: its cuts, `RL`'s `.LBB384_1034` (8643), `lp` (1435), `res` (1358), the
panics' calls of stop entries. -/
def stops : List Nat :=
  [2689, 2694, 2718, 2742] ++ asRets ++
    [2815, 2825, 2829, 2848, 2853, 2881, 2906, 2924, 2950, 2968, 2998, 3000, 3002, 3015, 3028, 3031] ++
    frees ++ [8643, 1435, 1358, 8823, 8925, 8930]

end CH

end

end ProverAsm.Bus.X64.Products
