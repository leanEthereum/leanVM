module

public import ProverAsm.Bus.X64.Products.E.Cuts

/-!
# `gkr::prove_products_with`'s cuts: `R`, the roots, and `LH`, their two pushes

From `rt` (`.LBB384_148`, directive 1207, the layers' loop's exit after the third tree) the code
copies the three layers' `Vec`s (`672 + 24 t`, the cap, the pointer, the length) to 2624, checks
each tree's `D < len` (else `.LBB384_1116`, directive 9052) and its root layer's length nonzero
(else `.LBB384_1105`, 9055), copies the roots `layers[t][D][0]` to 672 and to 2720, asserts
`roots[0] = roots[1]` (else `.LBB384_1061`, 8805), then `ps.add_scalar(roots[0])` and
`ps.add_scalar(roots[2])`, inlined: the ground's tag zero (else `.LBB384_1062`, 8811), with four
scalars waiting the call of `duplex`, the lane bound (else `.LBB384_1058`, 8787), the scalar's
three lanes and a `1` at lane `4 c` (an indexed store, the count `c < 4` a bound), the count
incremented, then the scalar's 24 bytes pushed on the proof's bytes (`240(ps)`), with less than 24
bytes of room after `do_reserve_and_handle` (`.LBB384_1067`, `_1069`, directives 8836, 8844).

The cuts:

- `rt` (1207): `R`'s entry (`BL`'s exit), the words of `bl` but the tree 3 at 128, and the layers'
  `Vec`s;
- `R.hd` (1221): the root layers' `Vec`s (own regions 0 to 2, read-only, at `ptr_t + 24 D`; born, as
  every region in a layer's block: the runtime's at the entry, or a `Leaves`' block);
- `R.hd2` (1223): the roots too (own regions 3 to 5, read-only, at their pointers);
- `R.cp` (1259): the roots copied (ghosts 135 to 143), the `ProverState` (own region 0, ghost 3, at
  `64(%rsp)`);
- `R.dx0`, `R.dx2` (1280, 1319): after `duplex`;
- `R.ln0`, `R.ln2` (1281, `.LBB384_160`; 1320, `.LBB384_165`): RDI the count `c` (`232(ps)`,
  ghost 144), bounded by `4 c < 13`;
- `push0`, `push2` (1298, `.LBB384_162`; 1335, `.LBB384_167`): `LH`'s heads, the 24 bytes after the
  proof's bytes (own region 1, ghosts 146 and 147), RSI the proof's length (`256(ps)`, ghost 145);
- `R.rv0`, `R.rv2` (8841, 8849): after `do_reserve_and_handle`.

Ghosts (beyond `E`'s): 120 to 128 the layers' `Vec`s (`120 + 3 t`, its cap, pointer, length); 129
to 131 the root layers' `Vec`s; 132 to 134 the roots; 135 to 143 the roots' lanes (`135 + 3 t + j`);
144 the count, 145 the proof's length, 146, 147 the pushes' 24 bytes. A cut's registers and words
are over ghosts (an edge's check rewrites no load), its aliases and bounds may load.
-/

namespace ProverAsm.Bus.X64.Products

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

namespace R

open E

/-- `bl`'s words over ghosts (not the `Leaves`' loads at 328, 1200, 1208, 2304: a cut's words are
checked over ghosts) but the tree, 3 after the layers' loop. -/
def wR : List Write :=
  wB.filter (fun w => w.off ∉ [128, 328, 1200, 1208, 2304]) ++ [⟨8, 128, 8, .lit 3⟩]

/-- The nine words from `o` over the ghosts from `g`. -/
def nine (o g : Nat) : List Write := (List.range 9).map fun k => ⟨8, o + 8 * k, 8, .var (g + k)⟩

/-- The layers' `Vec`s' copy at 2624. -/
def wCp : List Write := nine 2624 120

/-- The roots' copy at 2720. -/
def wRoots : List Write := nine 2720 135

/-- `3 D`, the root layer's index times 3, at 576. -/
def d3 : Sym := .bin .add .W64 (.var 26) (.bin .mul .W64 (.var 26) (.lit 2))

/-- Tree `t`'s root layer's `Vec`: `ptr_t + 24 D`. -/
def hdr (t : Nat) : Sym := .bin .add .W64 (.var (121 + 3 * t)) (.bin .mul .W64 d3 (.lit 8))

/-- The constant `2^59` the code keeps in R15, then R13. -/
def c59 : Sym := .lit 576460752303423488

/-- The root layers' `Vec`s (own regions 0 to 2, at `hdr t`, new: their bases are ghost sums at
the edge from `rt`). -/
def hdR : List (Nat × Nat) := [(129, 24), (130, 24), (131, 24)]

def hdA : List (Sym × Nat × Int) := [(hdr 0, own 0, 0), (hdr 1, own 1, 0), (hdr 2, own 2, 0)]

def hd : Cut2 :=
  cut3 1221 [(.r15, c59), (.rcx, .var 121), (.rdi, d3)] (wR ++ nine 672 120 ++ wCp) (rs := hdR)
    (al := hdA) (ro := [own 0, own 1, own 2]) (born := [own 0, own 1, own 2])

/-- The roots too (own regions 3 to 5, at the `Vec`s' pointers, new: their bases are loads from
`hd`'s regions at the edge). -/
def hd2 : Cut2 :=
  cut3 1223 [(.r15, c59), (.rcx, .var 121), (.rdi, d3)] (wR ++ nine 672 120 ++ wCp)
    (rs := hdR ++ [(132, 24), (133, 24), (134, 24)])
    (al := hdA ++ [(.load (own 0) 8 8, own 3, 0), (.load (own 1) 8 8, own 4, 0),
      (.load (own 2) 8 8, own 5, 0)])
    (ro := [own 0, own 1, own 2, own 3, own 4, own 5]) (born := [own 0, own 1, own 2, own 3, own 4, own 5])

/-- The `ProverState` (own region 0, ghost 3), `64(%rsp)` its pointer. -/
def psR : List (Nat × Nat) := [(3, 288)]

def psA : List (Sym × Nat × Int) := [(.var 3, own 0, 0)]

/-- The roots copied (at 672 all but tree 2's last lane, at 2720 all). -/
def cp : Cut2 :=
  cut3 1259 [(.r15, c59)] (wR ++ (nine 672 135).take 8 ++ wCp ++ wRoots) (rs := psR) (al := psA)
    (ret := 1280)

/-- The first push's lanes: the root of tree 0 in RBX, R14, R15. -/
def lanes0 : List (Reg64 × Sym) := [(.r13, c59), (.rbx, .var 135), (.r14, .var 136), (.r15, .var 137)]

/-- The second's: the root of tree 2 in R15, RBX, R14. -/
def lanes2 : List (Reg64 × Sym) := [(.r13, c59), (.r15, .var 141), (.rbx, .var 142), (.r14, .var 143)]

/-- The words from the first push on: `592(%rsp)` the proof's bytes' `Vec`, `240(ps)`. -/
def wPush : List Write := wR ++ wCp ++ wRoots ++ [⟨8, 592, 8, .bin .add .W64 (.var 3) (.lit 240)⟩]

/-- The count of the scalars waiting (`232(ps)`, ghost 144). -/
def cnt : Sym := .var 144

/-- After `duplex`: R12 the `ProverState`. -/
def dx (i : Nat) (lanes : List (Reg64 × Sym)) (w : List Write) : Cut2 :=
  cut3 i ((.r12, .var 3) :: lanes) w (rs := psR) (al := psA)

/-- The lane store: RDI the count, `4 c < 13`; `ret` the return of `do_reserve_and_handle`. -/
def ln (i : Nat) (lanes : List (Reg64 × Sym)) (w : List Write) (ret : Nat) : Cut2 :=
  let c := cut3 i ((.rdi, cnt) :: lanes) w (rs := psR) (al := psA) (ret := ret)
  { c with bounds := c.bounds ++ [(.bin .shl .W64 cnt (.lit 2), 13)] }

def dx0 : Cut2 := dx 1280 lanes0 (wR ++ wCp ++ wRoots)
def ln0 : Cut2 := ln 1281 lanes0 (wR ++ wCp ++ wRoots) 8841
def dx2 : Cut2 := dx 1319 lanes2 wPush
def ln2 : Cut2 := ln 1320 lanes2 wPush 8849

/-- The proof's bytes' end, `ptr + len` of `240(ps)`, the length ghost 145. -/
def tail : Sym := .bin .add .W64 (.load (own 0) 248 8) (.var 145)

/-- After `do_reserve_and_handle` (the call at `i - 1`). -/
def rv (i : Nat) (lanes : List (Reg64 × Sym)) : Cut2 := cut3 i lanes wPush (rs := psR) (al := psA)

def rv0 : Cut2 := rv 8841 lanes0
def rv2 : Cut2 := rv 8849 lanes2

/-- A push's head: RSI the proof's length, the 24 bytes at its end (own region 1, ghost `g`, born:
in the proof's block, the caller's or one `do_reserve_and_handle` handed out); `ret` the return of
the next push's `duplex`. -/
def push (i g : Nat) (lanes : List (Reg64 × Sym)) (ret : Nat := 0) : Cut2 :=
  cut3 i ((.rsi, .var 145) :: lanes) wPush (rs := psR ++ [(g, 24)]) (al := psA ++ [(tail, own 1, 0)])
    (born := [own 1]) (ret := ret)

/-- `R`'s and `LH`'s walks' stops: the cuts, `BIN`'s entry (1401), `RET`'s (1358), the panics'
calls of stop entries (`panicSites`). -/
def stops : List Nat :=
  [1221, 1223, 1259, 1281, 1298, 1320, 1335, 1358, 1401, 8841, 8849,
    8792, 8809, 8816, 9061]

end R

open R in
/-- **`R`'s entry** (`.LBB384_148`, directive 1207), `BL`'s exit: `bl`'s words, the tree 3 at
128, the three layers' `Vec`s at `672 + 24 t` (ghosts `120 + 3 t` on: cap, pointer, length);
R15 `2^59`. -/
def rt : Cut2 := cut3 1207 [(.r15, c59)] (wR ++ nine 672 120)

open R in
/-- **`LH`'s first head** (`.LBB384_162`, directive 1298): the root of tree 0's push. -/
def push0 : Cut2 := push 1298 146 lanes0 1319

open R in
/-- **`LH`'s second head** (`.LBB384_167`, directive 1335): the root of tree 2's push. -/
def push2 : Cut2 := push 1335 147 lanes2

end

end ProverAsm.Bus.X64.Products
