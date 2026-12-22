module

public import ProverAsm.Bus.X64.LayoutTables.Tables.Cuts
public meta import ProverAsm.Bus.X64.LayoutTables.Tables.Cuts

/-!
# `tables`' phase G: the cuts

Phase G (directives 2848 to 3527) is `flushes_jump`, inlined: `named(JUMP_COLUMNS)` into the frame's 872, the two
`cols`, `Flushes::default` at 280, then `state_derived`, `bytecode`, three `memory_cols` and `constraints`, the forms
they take built by `prod`, `col`, `<Form as Add>::add` and inline: a key's buffer (`malloc(8)` or `malloc(16)`) and
a leaf (`malloc(544)`) for each one-term form, `E::ONE` (`.Lanon….51`) its value, `.LCPI1172_22` (32-byte aligned)
a `constant` leaf's first words, `.Lanon….106` the value `8`. It ends at `dPair`, after `Flushes::pair`.

Every cut of G has phase H's regions 0 to 6 (`rsH`: the frame, the result, the GOT slots, the result's buffer) and
the read-only label regions 7 to 9 (ghosts 45 to 47): `E::ONE`, `.LCPI1172_22`, `.Lanon….106`; then the blocks
the code fills (from 10 on, born). The cuts are at each call's return and, after a `malloc`, at its null test's
other side (`cutsG`).

Ghosts: those of `Tables.Cuts`; 31 to 39 `cols`' first nine columns (`pc`, `fp`, `o_c`, `o_d`, `o_f`, `v_cond`,
`v_pc`, `v_fp`, `b`), 40 to 44 its other five (`cnt_c`, `cnt_d`, `cnt_f`, `cnt_bc`, `w`); 45 to 47 the label
regions; from 48 on the blocks and the words the code computes.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Statement.Bus

set_option Elab.async false

@[expose] public section

/-- `.LCPI1172_22`: a `constant` leaf's first 32 bytes (parent `0`, the empty key). -/
abbrev constLabel : Label := ".LCPI1172_22"

/-- `.Lanon….106`: the value `8`. -/
abbrev eightLabel : Label := ".Lanon.94652743c5a109e45c8ff487e7f2c5e1.106"

/-- Phase G's cut directives: each call's return, each `malloc`'s null test's other side, and `dPair`. -/
def cutsG : List Nat :=
  [2848, 2853, 2885, 2919, 2938, 2940, 2951, 2953, 2969, 2973, 2977, 2981, 2983, 2985, 2996, 2998, 3009, 3011, 3013, 3023,
    3025, 3037, 3041, 3043, 3045, 3049, 3051, 3062, 3066, 3072, 3075, 3077, 3080, 3082, 3086, 3088, 3101, 3103, 3108, 3110, 3123,
    3125, 3130, 3132, 3145, 3147, 3159, 3161, 3196, 3199, 3201, 3210, 3212, 3231, 3234, 3236, 3246, 3248, 3267, 3270,
    3272, 3282, 3284, 3303, 3306, 3308, 3311, 3313, 3317, 3319, 3332, 3334, 3345, 3347, 3362, 3364, 3366, 3375, 3377,
    3390, 3392, 3396, 3398, 3413, 3426, 3428, 3441, 3443, 3450, 3465, 3467, 3470, 3472, 3493, 3495, 3497, 3500, 3502,
    3523, 3527]

/-- The regions every cut of G has: phase H's, then the label regions `E::ONE`, `.LCPI1172_22`, `.Lanon….106`. -/
def rsG : List (Nat × Nat) := rsH ++ [(45, 24), (46, 32), (47, 24)]

/-- The label regions: the GOT slots, then G's three. -/
def labsG : List (Label × Nat) := labsH ++ [(oneLabel, 7), (constLabel, 8), (eightLabel, 9)]

/-- The label regions' words: `E::ONE`, a `constant` leaf's first words, `8`. -/
def labWG : List Write :=
  [⟨7, 0, 8, .lit 1⟩, ⟨7, 8, 8, .lit 0⟩, ⟨7, 16, 8, .lit 0⟩, ⟨8, 0, 8, .lit 0⟩, ⟨8, 8, 8, .lit 0⟩,
    ⟨8, 16, 8, .lit 8⟩, ⟨8, 24, 8, .lit 0⟩, ⟨9, 0, 8, .lit 8⟩, ⟨9, 8, 8, .lit 0⟩, ⟨9, 16, 8, .lit 0⟩]

/-- RSP 8 into the frame 16-aligned, `.LCPI1172_22` 32-aligned. -/
def alignedG : List (Sym × Nat) := alignedH ++ [alignFactAt 8 0 32]

/-- A range of a cut's list (`dirty`, a leaf's or a call's) that `B` keeps (`covered`), or one in a region from `p`
on, which `B` drops. -/
def coveredP (σs : List (Nat × Sym)) (ex : List Nat) (A B : Cut2) (p : Nat) (q : Nat × Nat × Nat) : Bool :=
  (decide (p ≤ q.1) && decide (q.2.2 ≤ (A.rs.getD q.1 (0, 0)).2)) || covered σs ex A B q

/-- A cut of phase G at `i`, with the registers `regs` besides RSP, the words `words` besides phase H's and the
label regions', the blocks `blks` (base ghost, bytes; regions from 10 on, born); its walk's call returns to
`ret`. -/
def cutG (i : Nat) (regs : List (Reg64 × Sym)) (words : List Write) (blks : List (Nat × Nat) := []) (ret : Nat := 0) :
    Cut2 where
  i := i
  ret := ret
  rs := rsG ++ blks
  regs := (.rsp, .ptr 0 8) :: regs
  words := wordsH ++ labWG ++ words
  labels := labsG
  ro := [2, 3, 4, 5, 7, 8, 9]
  dirty := [(0, 0, 2064), (6, 0, 624)] ++ blks.zipIdx.map fun (q, j) => (10 + j, 0, q.2)
  born := 6 :: blks.zipIdx.map fun (_, j) => 10 + j
  bounds := alignedG

/-! ## `named` and `cols` -/

/-- `cols`' first nine columns at the frame's 200 (ghosts 31 to 39). -/
def cols9W : List Write := (List.range 9).map fun i => ⟨0, 200 + 8 * i, 8, .var (31 + i)⟩

/-- `cols`' last five columns at the frame's 200 (ghosts 40 to 44). -/
def cols5W : List Write := (List.range 5).map fun i => ⟨0, 200 + 8 * i, 8, .var (40 + i)⟩

/-- The first `cols`' columns the code keeps on the frame: `o_d`, `o_f`, `v_cond`, `v_pc`, `v_fp`. -/
def kept9W : List Write :=
  [⟨0, 328, 8, .var 34⟩, ⟨0, 360, 8, .var 35⟩, ⟨0, 368, 8, .var 36⟩, ⟨0, 344, 8, .var 37⟩, ⟨0, 48, 8, .var 38⟩]

/-- The second `cols`' columns on the frame: `cnt_c`, `cnt_d`, `cnt_f`, `cnt_bc`, `w`. -/
def kept5W : List Write :=
  [⟨0, 376, 8, .var 40⟩, ⟨0, 352, 8, .var 41⟩, ⟨0, 912, 8, .var 42⟩, ⟨0, 384, 8, .var 43⟩, ⟨0, 904, 8, .var 44⟩]

/-- The registers the first `cols`' columns are kept in: `pc` (RBX), `fp` (R12), `o_c` (R13), `b` (R14). -/
def regs9 : List (Reg64 × Sym) := [(.rbx, .var 31), (.r12, .var 32), (.r13, .var 33), (.r14, .var 39)]

/-- `Flushes::default()` at the frame's 280: two empty `Vec<Vec<Form>>`s (capacity `0`, the dangling pointer
`8`). -/
def flW : List Write :=
  [⟨0, 280, 8, .lit 0⟩, ⟨0, 288, 8, .lit 8⟩, ⟨0, 296, 8, .lit 0⟩, ⟨0, 304, 8, .lit 0⟩, ⟨0, 312, 8, .lit 8⟩,
    ⟨0, 320, 8, .lit 0⟩]

/-- `fEnd`: phase F done, DEREF's table at the frame's 88; `named` returns to 2853. -/
def gF : Cut2 := cutG 2848 [] [] (ret := 2853)

/-- After `named`: JUMP's columns at the frame's 872; `cols` returns to 2885. -/
def gN : Cut2 := cutG 2853 [] [] (ret := 2885)

/-- After the first `cols`: its nine columns at the frame's 200; the second `cols` returns to 2919. -/
def gC9 : Cut2 := cutG 2885 [] cols9W (ret := 2919)

/-- After the second `cols`: its five columns at the frame's 200, the first's kept; `malloc` returns to 2938. -/
def gC5 : Cut2 := cutG 2919 regs9 (kept9W ++ cols5W) (ret := 2938)

/-! ## `prod(b, dest, 0)`, inline -/

/-- The words every cut has from `Flushes::default()` until `state_derived`. -/
def jumpW : List Write := kept9W ++ kept5W ++ flW

/-- After `malloc(16)`, its result RAX (ghost 48), RBP the size; `handle_alloc_error` returns to 3773. -/
def gM1 : Cut2 := cutG 2938 (regs9 ++ [(.rbp, .lit 16), (.rax, .var 48)]) jumpW (ret := 3773)

/-- The key's buffer (region 10); `malloc` returns to 2951. -/
def gB1 : Cut2 := cutG 2940 (regs9 ++ [(.rax, .ptr 10 0)]) jumpW [(48, 16)] (ret := 2951)

/-- The key `[min(b, v_pc), max(b, v_pc)]` (ghosts 50, 51), in its buffer (R15). -/
def keyBdW : List Write := [⟨10, 0, 8, .var 50⟩, ⟨10, 8, 8, .var 51⟩]

/-- After `malloc(544)`, its result RAX (ghost 49); `handle_alloc_error` returns to 4075. -/
def gM2 : Cut2 := cutG 2951 (regs9 ++ [(.r15, .ptr 10 0), (.rax, .var 49)]) (jumpW ++ keyBdW) [(48, 16)] (ret := 4075)

/-- The leaf (region 11); `prod` returns to 2969. -/
def gB2 : Cut2 := cutG 2953 (regs9 ++ [(.r15, .ptr 10 0), (.rax, .ptr 11 0)]) (jumpW ++ keyBdW) [(48, 16), (49, 544)]
  (ret := 2969)

/-- A one-key leaf's words in region `r`, its key's buffer region `key` of `n` columns: parent `0`, the key
(capacity and length `n`), the value `E::ONE`, the length `1`. -/
def leafW (r key n : Nat) : List Write :=
  [⟨r, 0, 8, .lit 0⟩, ⟨r, 8, 8, .lit n⟩, ⟨r, 16, 8, .ptr key 0⟩, ⟨r, 24, 8, .lit n⟩, ⟨r, 272, 8, .lit 1⟩,
    ⟨r, 280, 8, .lit 0⟩, ⟨r, 288, 8, .lit 0⟩, ⟨r, 538, 2, .lit 1⟩]

/-- A one-entry `Form`'s 24 bytes at the frame's `o`: the root (the leaf, region `leaf`), height `0`, length `1`. -/
def formW (o leaf : Nat) : List Write := [⟨0, o, 8, .ptr leaf 0⟩, ⟨0, o + 8, 8, .lit 0⟩, ⟨0, o + 16, 8, .lit 1⟩]

/-- After `prod(b, pc, 1)` into the frame's 408, `prod(b, v_pc, 0)` a record at the frame's 200 (its two blocks no
longer regions); `<Form as Add>::add` returns to 2973. -/
def gP : Cut2 := cutG 2969 regs9 jumpW (ret := 2973)

/-! ## `prod(b, v_pc, 0) + prod(b, pc, 1)` and on -/

/-- After `<Form as Add>::add` into the frame's 24; `col(pc, 1)` returns to 2977. -/
def gA1 : Cut2 := cutG 2973 regs9 jumpW (ret := 2977)

/-- After `col(pc, 1)` into the frame's 408; `<Form as Add>::add` returns to 2981. -/
def gL1 : Cut2 := cutG 2977 regs9 jumpW (ret := 2981)

/-- After `<Form as Add>::add` into the frame's 56: `state_derived`'s next `pc`; `malloc(16)` returns to 2983. -/
def gA2 : Cut2 := cutG 2981 regs9 jumpW (ret := 2983)

/-! ## `prod(b, v_fp, 0) + prod(b, fp, 0)`, both inline

Each inline form reuses the ghosts 48 to 51 (its key's buffer, its leaf, its key) and the regions 10 and 11: once
its form is written, an edge to a cut without them makes it a record (`gD1`, `gD2`). -/

/-- After `malloc(16)` for `prod(b, v_fp, 0)`'s key; `handle_alloc_error` returns to 4080. -/
def gM3 : Cut2 := cutG 2983 (regs9 ++ [(.rax, .var 48)]) jumpW (ret := 4080)

/-- The key's buffer (region 10); `malloc` returns to 2996. -/
def gB3 : Cut2 := cutG 2985 (regs9 ++ [(.rax, .ptr 10 0)]) jumpW [(48, 16)] (ret := 2996)

/-- After `malloc(544)` for the leaf, the key `[min(b, v_fp), max(b, v_fp)]` (ghosts 50, 51) in its buffer;
`handle_alloc_error` returns to 4085. -/
def gM4 : Cut2 := cutG 2996 (regs9 ++ [(.r15, .ptr 10 0), (.rax, .var 49)]) (jumpW ++ keyBdW) [(48, 16)] (ret := 4085)

/-- The leaf (region 11). -/
def gB4 : Cut2 := cutG 2998 (regs9 ++ [(.r15, .ptr 10 0), (.rax, .ptr 11 0)]) (jumpW ++ keyBdW) [(48, 16), (49, 544)]

/-- `prod(b, v_fp, 0)` a record at the frame's 200; `malloc(16)` returns to 3011. -/
def gD1 : Cut2 := cutG 3009 regs9 jumpW (ret := 3011)

/-- After `malloc(16)` for `prod(b, fp, 0)`'s key; `handle_alloc_error` returns to 4090. -/
def gM5 : Cut2 := cutG 3011 (regs9 ++ [(.rax, .var 48)]) jumpW (ret := 4090)

/-- The key's buffer (region 10); `malloc` returns to 3023. -/
def gB5 : Cut2 := cutG 3013 (regs9 ++ [(.rax, .ptr 10 0)]) jumpW [(48, 16)] (ret := 3023)

/-- After `malloc(544)`, the key `[min(b, fp), max(b, fp)]` in its buffer; `handle_alloc_error` returns to 4095. -/
def gM6 : Cut2 := cutG 3023 (regs9 ++ [(.r15, .ptr 10 0), (.rax, .var 49)]) (jumpW ++ keyBdW) [(48, 16)] (ret := 4095)

/-- The leaf (region 11). -/
def gB6 : Cut2 := cutG 3025 (regs9 ++ [(.r15, .ptr 10 0), (.rax, .ptr 11 0)]) (jumpW ++ keyBdW) [(48, 16), (49, 544)]

/-- `pc` kept at the frame's 336, `state_derived`'s argument. -/
def pcW : List Write := [⟨0, 336, 8, .var 31⟩]

/-- `prod(b, fp, 0)` a record at the frame's 408; `<Form as Add>::add` returns to 3041. -/
def gD2 : Cut2 := cutG 3037 regs9 (jumpW ++ pcW) (ret := 3041)

/-- After `<Form as Add>::add` into the frame's 24: `prod(b, v_fp, 0) + prod(b, fp, 0)`; `malloc(8)` returns to
3043. -/
def gA3 : Cut2 := cutG 3041 regs9 (jumpW ++ pcW) (ret := 3043)

/-! ## `prod(b, v_fp, 0) + prod(b, fp, 0) + col(fp, 0)` -/

/-- The registers from 3046 on, RBX reused: `fp` (R12), `o_c` (R13), `b` (R14). -/
def regs3 : List (Reg64 × Sym) := [(.r12, .var 32), (.r13, .var 33), (.r14, .var 39)]

/-- After `malloc(8)` for `col(fp, 0)`'s key; `handle_alloc_error` returns to 4100. -/
def gM7 : Cut2 := cutG 3043 (regs9 ++ [(.rax, .var 48)]) (jumpW ++ pcW) (ret := 4100)

/-- The key's buffer (region 10); `malloc` returns to 3049. -/
def gB7 : Cut2 := cutG 3045 (regs9 ++ [(.rax, .ptr 10 0)]) (jumpW ++ pcW) [(48, 8)] (ret := 3049)

/-- After `malloc(544)`, the key `[fp]` in its buffer (RBX); `handle_alloc_error` returns to 4105. -/
def gM8 : Cut2 := cutG 3049 (regs3 ++ [(.rbx, .ptr 10 0), (.rax, .var 49)]) (jumpW ++ pcW ++ [⟨10, 0, 8, .var 32⟩])
  [(48, 8)] (ret := 4105)

/-- The leaf (region 11). -/
def gB8 : Cut2 := cutG 3051 (regs3 ++ [(.rbx, .ptr 10 0), (.rax, .ptr 11 0)])
  (jumpW ++ pcW ++ [⟨10, 0, 8, .var 32⟩]) [(48, 8), (49, 544)]

/-- `col(fp, 0)` a record at the frame's 408; `<Form as Add>::add` returns to 3066. -/
def gD3 : Cut2 := cutG 3062 regs3 (jumpW ++ pcW) (ret := 3066)

/-- After `<Form as Add>::add` into the frame's 200: `state_derived`'s next `fp`; `state_derived` returns to 3072. -/
def gA4 : Cut2 := cutG 3066 regs3 (jumpW ++ pcW) (ret := 3072)

/-! ## `state_derived` -/

/-- After `state_derived(pc, fp, next pc, next fp)`: JUMP's `Flushes` its first row; `malloc(120)` returns to 3075. -/
def gS : Cut2 := cutG 3072 regs3 (kept9W ++ kept5W ++ pcW) (ret := 3075)

end

end ProverAsm.Bus.X64.LayoutTables.Tables
