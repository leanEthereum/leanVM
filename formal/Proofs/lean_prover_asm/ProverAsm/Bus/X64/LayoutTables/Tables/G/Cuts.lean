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
  [2848, 2853, 2885, 2919, 2938, 2940, 2951, 2953, 2969, 2973, 2977, 2981, 2983, 2985, 2996, 2998, 3009, 3011, 3013,
    3023, 3025, 3037, 3041, 3043, 3045, 3049, 3051, 3062, 3066, 3072, 3075, 3077, 3080, 3082, 3086, 3088, 3099, 3101,
    3103, 3108, 3110, 3121, 3123, 3125, 3130, 3132, 3143, 3145, 3147, 3156, 3159, 3161, 3189, 3196, 3199, 3201, 3210,
    3212, 3223, 3231, 3234, 3236, 3246, 3248, 3259, 3267, 3270, 3272, 3282, 3284, 3295, 3303, 3306, 3308, 3311, 3313,
    3317, 3319, 3330, 3332, 3334, 3345, 3347, 3358, 3362, 3364, 3366, 3375, 3377, 3388, 3390, 3392, 3396, 3398, 3409,
    3413, 3424, 3426, 3428, 3438, 3441, 3443, 3450, 3463, 3465, 3467, 3470, 3472, 3488, 3493, 3495, 3497, 3500, 3502,
    3518, 3523, 3527]

/-- The result's buffer's bytes at a cut: 624 once `malloc(624)` (directive 1542) has run (`buf`), none before. -/
def rbSize : Bool → Nat
  | true => 624
  | false => 0

/-- The regions every cut has: the frame, the result, the GOT slots, the result's buffer (region 6, `rbSize buf`
bytes), then the label regions `E::ONE`, `.LCPI1172_22`, `.Lanon….106`. -/
def rsGb (buf : Bool) : List (Nat × Nat) :=
  [(17, 2072), (5, 24), (18, 8), (19, 8), (20, 8), (21, 8), (22, rbSize buf), (45, 24), (46, 32), (47, 24)]

/-- The regions every cut from phase D's `malloc(624)` on has: phase H's, then the label regions. -/
abbrev rsG : List (Nat × Nat) := rsGb true

/-- The label regions: the GOT slots, then G's three. -/
def labsG : List (Label × Nat) := labsH ++ [(oneLabel, 7), (constLabel, 8), (eightLabel, 9)]

/-- The label regions' words: `E::ONE`, a `constant` leaf's first words, `8`. -/
def labWG : List Write :=
  [⟨7, 0, 8, .lit 1⟩, ⟨7, 8, 8, .lit 0⟩, ⟨7, 16, 8, .lit 0⟩, ⟨8, 0, 8, .lit 0⟩, ⟨8, 8, 8, .lit 0⟩,
    ⟨8, 16, 8, .lit 8⟩, ⟨8, 24, 8, .lit 0⟩, ⟨9, 0, 8, .lit 8⟩, ⟨9, 8, 8, .lit 0⟩, ⟨9, 16, 8, .lit 0⟩]

/-- RSP 8 into the frame 16-aligned, `.LCPI1172_22` 32-aligned. -/
def alignedG : List (Sym × Nat) := alignedH ++ [alignFactAt 8 0 32]

/-- A range of a cut's list (`dirty`, a leaf's or a call's) that `B` keeps (`covered`), or one in a born region from
`p` on, which `B` drops. -/
def coveredP (σs : List (Nat × Sym)) (ex : List Nat) (A B : Cut2) (p : Nat) (q : Nat × Nat × Nat) : Bool :=
  (decide (p ≤ q.1) && A.born.contains q.1 && decide (q.2.2 ≤ (A.rs.getD q.1 (0, 0)).2)) || covered σs ex A B q

/-- **A cut's label regions**: G's three first (`labsG`), then from region 10 on `cutG`'s `labs`, each read-only
data at its label: a table of `tablesRodata` or a prefix of `KECCAK_HEAD`'s table of `&str`s. -/
def LabsOk (c : Cut2) : Bool :=
  c.labels.take 7 == labsG && (c.labels.drop 7).all fun q =>
    c.labels.lookup q.1 == some q.2 && decide (10 ≤ q.2) &&
      ((tablesRodata.any fun t => t.1 == q.1 && decide ((c.rs.getD q.2 (0, 0)).2 ≤ t.2.length)) ||
        (q.1 == keccakHeadLabel && decide ((c.rs.getD q.2 (0, 0)).2 ≤ 16 * keccakHeadNames.length)))

/-- A label region of a cut: G's three (7 to 9) or one of `labs`. -/
def LabReg (c : Cut2) (r : Nat) : Bool :=
  (decide (7 ≤ r) && decide (r < 10)) || (c.labels.drop 7).any fun q => q.2 == r

theorem lookup_of_labsG {L : List (Label × Nat)} (h : L.take 7 = labsG) {l : Label} {r : Nat}
    (hl : labsG.lookup l = some r) : L.lookup l = some r := by
  rw [← List.take_append_drop 7 L, h, List.lookup_append, hl]
  rfl

theorem LabsOk.take {c : Cut2} (h : LabsOk c = true) : c.labels.take 7 = labsG := by
  simp only [LabsOk, Bool.and_eq_true, beq_iff_eq] at h
  exact h.1

/-- A label of G's three, looked up in a cut's labels. -/
theorem LabsOk.lookup {c : Cut2} (h : LabsOk c = true) {l : Label} {r : Nat} (hl : labsG.lookup l = some r) :
    c.S.labels.lookup l = some r := by
  simp only [Cut2.S, init]
  exact lookup_of_labsG (LabsOk.take h) hl

/-- Phase H's words with the result's buffer's address on the frame (`buf`), or without it (before phase D's
`malloc(624)`). -/
def wordsGb : Bool → List Write
  | true => wordsH
  | false => wordsH.filter (·.off != 392)

/-- A cut of phases B to G at `i`, with the registers `regs` besides RSP, the words `words` besides phase H's and
the label regions', the blocks `blks` (base ghost, bytes; born, the last regions); its walk's call returns to
`ret`. Before phase D's `malloc(624)` (`buf = false`) the result's buffer, region 6, has no bytes and its address
is not on the frame. Phases A to C read more read-only data: the label regions `labs` (label, base ghost, bytes),
read-only, regions from 10 on, before the blocks (a block `malloc` hands out is the last region); and their loops'
cuts bound an index (`bnds`, besides `alignedG`). With `labs` and `bnds` empty every field is the one without
them. -/
def cutG (i : Nat) (regs : List (Reg64 × Sym)) (words : List Write) (blks : List (Nat × Nat) := []) (ret : Nat := 0)
    (buf : Bool := true) (labs : List (Label × Nat × Nat) := []) (bnds : List (Sym × Nat) := []) : Cut2 where
  i := i
  ret := ret
  rs := match labs with
    | [] => rsGb buf ++ blks
    | _ => rsGb buf ++ labs.map (fun q => (q.2.1, q.2.2)) ++ blks
  regs := (.rsp, .ptr 0 8) :: regs
  words := wordsGb buf ++ labWG ++ words
  labels := match labs with
    | [] => labsG
    | _ => labsG ++ labs.zipIdx.map fun (q, j) => (q.1, 10 + j)
  ro := match labs with
    | [] => [2, 3, 4, 5, 7, 8, 9]
    | _ => [2, 3, 4, 5, 7, 8, 9] ++ labs.zipIdx.map fun (_, j) => 10 + j
  dirty := match labs with
    | [] => [(0, 0, 2064), (6, 0, rbSize buf)] ++ blks.zipIdx.map fun (q, j) => (10 + j, 0, q.2)
    | _ => [(0, 0, 2064), (6, 0, rbSize buf)] ++ blks.zipIdx.map fun (q, j) => (10 + labs.length + j, 0, q.2)
  born := match labs with
    | [] => 6 :: blks.zipIdx.map fun (_, j) => 10 + j
    | _ => 6 :: blks.zipIdx.map fun (_, j) => 10 + labs.length + j
  bounds := match bnds with
    | [] => alignedG
    | _ => alignedG ++ bnds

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

/-- A one-entry `Form`'s 24 bytes at offset `o` of region `rf`: the root (the leaf, region `leaf`), height `0`,
length `1`. -/
def formWr (rf o leaf : Nat) : List Write :=
  [⟨rf, o, 8, .ptr leaf 0⟩, ⟨rf, o + 8, 8, .lit 0⟩, ⟨rf, o + 16, 8, .lit 1⟩]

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

/-! ## The operand vector and `bytecode`

`bytecode`'s operands `[col(o_c, 0), col(o_d, 0), col(o_f, 0), constant(E::ZERO), constant(E::ZERO)]`: their
buffer from `malloc(120)` (ghost 52, region 10, R15), the three `col`s built inline as above (their key's buffer
region 11, their leaf region 12) and records at the frame's 56, 24 and 200, the first constant's leaf (region 11)
a record at the frame's 408; each record's height word `0` kept on the frame (`htW`), which the leaf from `gB17`
copies into the buffer with the forms. That leaf writes the second constant into the buffer and the vector's
header at the frame's 1144 (`gV`). -/

/-- The words every cut has from `state_derived` until `bytecode`. -/
def opW : List Write := kept9W ++ kept5W ++ pcW

/-- The height words `0` of the forms at the frame's offsets `os`. -/
def htW (os : List Nat) : List Write := os.map fun o => ⟨0, o + 8, 8, .lit 0⟩

/-- The registers while the operands' buffer is filled: `fp`, `o_c`, `b`, the buffer (R15). -/
def regsV : List (Reg64 × Sym) := regs3 ++ [(.r15, .ptr 10 0)]

/-- After `malloc(120)` for the operands' buffer; `handle_alloc_error` returns to 3773. -/
def gM9 : Cut2 := cutG 3075 (regs3 ++ [(.rax, .var 52)]) opW (ret := 3773)

/-- The buffer (region 10); `malloc(8)` returns to 3080. -/
def gB9 : Cut2 := cutG 3077 (regs3 ++ [(.rax, .ptr 10 0)]) opW [(52, 120)] (ret := 3080)

/-- After `malloc(8)` for `col(o_c, 0)`'s key; `handle_alloc_error` returns to 4110. -/
def gM10 : Cut2 := cutG 3080 (regsV ++ [(.rax, .var 48)]) opW [(52, 120)] (ret := 4110)

/-- The key's buffer (region 11); `malloc(544)` returns to 3086. -/
def gB10 : Cut2 := cutG 3082 (regsV ++ [(.rax, .ptr 11 0)]) opW [(52, 120), (48, 8)] (ret := 3086)

/-- After `malloc(544)`, the key `[o_c]` in its buffer (RBX); `handle_alloc_error` returns to 4115. -/
def gM11 : Cut2 := cutG 3086 (regsV ++ [(.rbx, .ptr 11 0), (.rax, .var 49)]) (opW ++ [⟨11, 0, 8, .var 33⟩])
  [(52, 120), (48, 8)] (ret := 4115)

/-- The leaf (region 12). -/
def gB11 : Cut2 := cutG 3088 (regsV ++ [(.rbx, .ptr 11 0), (.rax, .ptr 12 0)]) (opW ++ [⟨11, 0, 8, .var 33⟩])
  [(52, 120), (48, 8), (49, 544)]

/-- `col(o_c, 0)` a record at the frame's 56; `malloc(8)` returns to 3101. -/
def gD4 : Cut2 := cutG 3099 regsV (opW ++ htW [56]) [(52, 120)] (ret := 3101)

/-- After `malloc(8)` for `col(o_d, 0)`'s key; `handle_alloc_error` returns to 4120. -/
def gM12 : Cut2 := cutG 3101 (regsV ++ [(.rax, .var 48)]) (opW ++ htW [56]) [(52, 120)] (ret := 4120)

/-- The key's buffer (region 11); `malloc(544)` returns to 3108. -/
def gB12 : Cut2 := cutG 3103 (regsV ++ [(.rax, .ptr 11 0)]) (opW ++ htW [56]) [(52, 120), (48, 8)] (ret := 3108)

/-- After `malloc(544)`, the key `[o_d]` in its buffer; `handle_alloc_error` returns to 4125. -/
def gM13 : Cut2 := cutG 3108 (regsV ++ [(.rbx, .ptr 11 0), (.rax, .var 49)])
  (opW ++ htW [56] ++ [⟨11, 0, 8, .var 34⟩]) [(52, 120), (48, 8)] (ret := 4125)

/-- The leaf (region 12). -/
def gB13 : Cut2 := cutG 3110 (regsV ++ [(.rbx, .ptr 11 0), (.rax, .ptr 12 0)])
  (opW ++ htW [56] ++ [⟨11, 0, 8, .var 34⟩]) [(52, 120), (48, 8), (49, 544)]

/-- `col(o_d, 0)` a record at the frame's 24; `malloc(8)` returns to 3123. -/
def gD5 : Cut2 := cutG 3121 regsV (opW ++ htW [56, 24]) [(52, 120)] (ret := 3123)

/-- After `malloc(8)` for `col(o_f, 0)`'s key; `handle_alloc_error` returns to 4130. -/
def gM14 : Cut2 := cutG 3123 (regsV ++ [(.rax, .var 48)]) (opW ++ htW [56, 24]) [(52, 120)] (ret := 4130)

/-- The key's buffer (region 11); `malloc(544)` returns to 3130. -/
def gB14 : Cut2 := cutG 3125 (regsV ++ [(.rax, .ptr 11 0)]) (opW ++ htW [56, 24]) [(52, 120), (48, 8)] (ret := 3130)

/-- After `malloc(544)`, the key `[o_f]` in its buffer; `handle_alloc_error` returns to 4135. -/
def gM15 : Cut2 := cutG 3130 (regsV ++ [(.rbx, .ptr 11 0), (.rax, .var 49)])
  (opW ++ htW [56, 24] ++ [⟨11, 0, 8, .var 35⟩]) [(52, 120), (48, 8)] (ret := 4135)

/-- The leaf (region 12). -/
def gB15 : Cut2 := cutG 3132 (regsV ++ [(.rbx, .ptr 11 0), (.rax, .ptr 12 0)])
  (opW ++ htW [56, 24] ++ [⟨11, 0, 8, .var 35⟩]) [(52, 120), (48, 8), (49, 544)]

/-- `col(o_f, 0)` a record at the frame's 200; `malloc(544)` returns to 3145. -/
def gD6 : Cut2 := cutG 3143 regsV (opW ++ htW [56, 24, 200]) [(52, 120)] (ret := 3145)

/-- After `malloc(544)` for the first constant's leaf; `handle_alloc_error` returns to 4140. -/
def gM16 : Cut2 := cutG 3145 (regsV ++ [(.rax, .var 49)]) (opW ++ htW [56, 24, 200]) [(52, 120)] (ret := 4140)

/-- The leaf (region 11). -/
def gB16 : Cut2 := cutG 3147 (regsV ++ [(.rax, .ptr 11 0)]) (opW ++ htW [56, 24, 200]) [(52, 120), (49, 544)]

/-- `constant(E::ZERO)` a record at the frame's 408; `malloc(544)` returns to 3159. -/
def gD7 : Cut2 := cutG 3156 regsV (opW ++ htW [56, 24, 200, 408]) [(52, 120)] (ret := 3159)

/-- After `malloc(544)` for the second constant's leaf; `handle_alloc_error` returns to 4145. -/
def gM17 : Cut2 := cutG 3159 (regsV ++ [(.rax, .var 49)]) (opW ++ htW [56, 24, 200, 408]) [(52, 120)] (ret := 4145)

/-- The leaf (region 11). -/
def gB17 : Cut2 := cutG 3161 (regsV ++ [(.rax, .ptr 11 0)]) (opW ++ htW [56, 24, 200, 408]) [(52, 120), (49, 544)]

/-- The operands a record at the frame's 1144; `bytecode` returns to 3196. -/
def gV : Cut2 := cutG 3189 regs3 opW (ret := 3196)

/-- After `bytecode(pc, cnt_bc, OP_JUMP, operands)`: JUMP's `Flushes` its second row; `malloc(16)` returns to
3199. -/
def gBC : Cut2 := cutG 3196 regs3 opW (ret := 3199)

/-! ## The three `memory_cols`

Each `memory_cols(prod(fp, o, 0), cnt, &[v])` builds its address inline (a key's buffer, region 10, the key
`[min(fp, o), max(fp, o)]` the ghosts 50 and 51, and a leaf, region 11), makes it a record at the frame's 408
(`gD8`, `gD9`, `gD10`, its height word `0` known), writes the column `v` at the frame's 200 and calls
`memory_cols`, which takes the address. -/

/-- The registers until the second `memory_cols`' key: `fp` (R12), `b` (R14). -/
def regs2 : List (Reg64 × Sym) := [(.r12, .var 32), (.r14, .var 39)]

/-- After `malloc(16)` for `prod(fp, o_c, 0)`'s key; `handle_alloc_error` returns to 3773. -/
def gM18 : Cut2 := cutG 3199 (regs3 ++ [(.rax, .var 48)]) opW (ret := 3773)

/-- The key's buffer (region 10); `malloc(544)` returns to 3210. -/
def gB18 : Cut2 := cutG 3201 (regs3 ++ [(.rax, .ptr 10 0)]) opW [(48, 16)] (ret := 3210)

/-- After `malloc(544)`, the key in its buffer (R15); `handle_alloc_error` returns to 4150. -/
def gM19 : Cut2 := cutG 3210 (regs2 ++ [(.r15, .ptr 10 0), (.rax, .var 49)]) (opW ++ keyBdW) [(48, 16)]
  (ret := 4150)

/-- The leaf (region 11). -/
def gB19 : Cut2 := cutG 3212 (regs2 ++ [(.r15, .ptr 10 0), (.rax, .ptr 11 0)]) (opW ++ keyBdW) [(48, 16), (49, 544)]

/-- `prod(fp, o_c, 0)` a record at the frame's 408; `memory_cols` returns to 3231. -/
def gD8 : Cut2 := cutG 3223 regs2 (opW ++ [⟨0, 416, 8, .lit 0⟩]) (ret := 3231)

/-- After the first `memory_cols`; `malloc(16)` returns to 3234. -/
def gMC1 : Cut2 := cutG 3231 regs2 opW (ret := 3234)

/-- After `malloc(16)` for `prod(fp, o_d, 0)`'s key; `handle_alloc_error` returns to 3773. -/
def gM20 : Cut2 := cutG 3234 (regs2 ++ [(.rax, .var 48)]) opW (ret := 3773)

/-- The key's buffer (region 10); `malloc(544)` returns to 3246. -/
def gB20 : Cut2 := cutG 3236 (regs2 ++ [(.rax, .ptr 10 0)]) opW [(48, 16)] (ret := 3246)

/-- After `malloc(544)`, the key in its buffer; `handle_alloc_error` returns to 4155. -/
def gM21 : Cut2 := cutG 3246 (regs2 ++ [(.r15, .ptr 10 0), (.rax, .var 49)]) (opW ++ keyBdW) [(48, 16)]
  (ret := 4155)

/-- The leaf (region 11). -/
def gB21 : Cut2 := cutG 3248 (regs2 ++ [(.r15, .ptr 10 0), (.rax, .ptr 11 0)]) (opW ++ keyBdW) [(48, 16), (49, 544)]

/-- `prod(fp, o_d, 0)` a record at the frame's 408; `memory_cols` returns to 3267. -/
def gD9 : Cut2 := cutG 3259 regs2 (opW ++ [⟨0, 416, 8, .lit 0⟩]) (ret := 3267)

/-- After the second `memory_cols`; `malloc(16)` returns to 3270. -/
def gMC2 : Cut2 := cutG 3267 regs2 opW (ret := 3270)

/-- After `malloc(16)` for `prod(fp, o_f, 0)`'s key; `handle_alloc_error` returns to 3773. -/
def gM22 : Cut2 := cutG 3270 (regs2 ++ [(.rax, .var 48)]) opW (ret := 3773)

/-- The key's buffer (region 10); `malloc(544)` returns to 3282. -/
def gB22 : Cut2 := cutG 3272 (regs2 ++ [(.rax, .ptr 10 0)]) opW [(48, 16)] (ret := 3282)

/-- After `malloc(544)`, the key in its buffer, R12 reused; `handle_alloc_error` returns to 4160. -/
def gM23 : Cut2 := cutG 3282 [(.r14, .var 39), (.r15, .ptr 10 0), (.rax, .var 49)] (opW ++ keyBdW) [(48, 16)]
  (ret := 4160)

/-- The leaf (region 11). -/
def gB23 : Cut2 := cutG 3284 [(.r14, .var 39), (.r15, .ptr 10 0), (.rax, .ptr 11 0)] (opW ++ keyBdW)
  [(48, 16), (49, 544)]

/-- `prod(fp, o_f, 0)` a record at the frame's 408; `memory_cols` returns to 3303. -/
def gD10 : Cut2 := cutG 3295 [(.r14, .var 39)] (opW ++ [⟨0, 416, 8, .lit 0⟩]) (ret := 3303)

/-- After the third `memory_cols`: JUMP's `Flushes` its fifth row; `malloc(48)` returns to 3306. -/
def gMC3 : Cut2 := cutG 3303 [(.r14, .var 39)] opW (ret := 3306)

/-! ## `constraints`' two forms

`constraints(vec![col(b, 0) + prod(cond, w, 0), prod(cond, b, 0) + col(cond, 0)])`, inlined: the vector's buffer
from `malloc(48)` (ghost 52, region 10, R15), each one-term form built inline (its key's buffer region 11, its leaf
region 12) and made a record at the frame's 200 or 408, the two sums at the frame's 56 and 24. -/

/-- The registers while the constraints' buffer is filled: `b` (R14), the buffer (R15). -/
def regsC : List (Reg64 × Sym) := [(.r14, .var 39), (.r15, .ptr 10 0)]

/-- A two-column key's words in region 11 (ghosts 50, 51). -/
def keyBdW11 : List Write := [⟨11, 0, 8, .var 50⟩, ⟨11, 8, 8, .var 51⟩]

/-- After `malloc(48)` for the constraints' buffer; `handle_alloc_error` returns to 3773. -/
def gM24 : Cut2 := cutG 3306 [(.r14, .var 39), (.rax, .var 52)] opW (ret := 3773)

/-- The buffer (region 10); `malloc(8)` returns to 3311. -/
def gB24 : Cut2 := cutG 3308 [(.r14, .var 39), (.rax, .ptr 10 0)] opW [(52, 48)] (ret := 3311)

/-- After `malloc(8)` for `col(b, 0)`'s key; `handle_alloc_error` returns to 4165. -/
def gM25 : Cut2 := cutG 3311 (regsC ++ [(.rax, .var 48)]) opW [(52, 48)] (ret := 4165)

/-- The key's buffer (region 11); `malloc(544)` returns to 3317. -/
def gB25 : Cut2 := cutG 3313 (regsC ++ [(.rax, .ptr 11 0)]) opW [(52, 48), (48, 8)] (ret := 3317)

/-- After `malloc(544)`, the key `[b]` in its buffer (RBX); `handle_alloc_error` returns to 4170. -/
def gM26 : Cut2 := cutG 3317 (regsC ++ [(.rbx, .ptr 11 0), (.rax, .var 49)]) (opW ++ [⟨11, 0, 8, .var 39⟩])
  [(52, 48), (48, 8)] (ret := 4170)

/-- The leaf (region 12). -/
def gB26 : Cut2 := cutG 3319 (regsC ++ [(.rbx, .ptr 11 0), (.rax, .ptr 12 0)]) (opW ++ [⟨11, 0, 8, .var 39⟩])
  [(52, 48), (48, 8), (49, 544)]

/-- `col(b, 0)` a record at the frame's 200; `malloc(16)` returns to 3332. -/
def gD11 : Cut2 := cutG 3330 regsC opW [(52, 48)] (ret := 3332)

/-- After `malloc(16)` for `prod(cond, w, 0)`'s key; `handle_alloc_error` returns to 4175. -/
def gM27 : Cut2 := cutG 3332 (regsC ++ [(.rax, .var 48)]) opW [(52, 48)] (ret := 4175)

/-- The key's buffer (region 11); `malloc(544)` returns to 3345. -/
def gB27 : Cut2 := cutG 3334 (regsC ++ [(.rax, .ptr 11 0)]) opW [(52, 48), (48, 16)] (ret := 3345)

/-- After `malloc(544)`, the key `[min(w, cond), max(w, cond)]` (ghosts 50, 51) in its buffer (R12), `cond` in
R13; `handle_alloc_error` returns to 4180. -/
def gM28 : Cut2 := cutG 3345 (regsC ++ [(.r13, .var 36), (.r12, .ptr 11 0), (.rax, .var 49)]) (opW ++ keyBdW11)
  [(52, 48), (48, 16)] (ret := 4180)

/-- The leaf (region 12). -/
def gB28 : Cut2 := cutG 3347 (regsC ++ [(.r13, .var 36), (.r12, .ptr 11 0), (.rax, .ptr 12 0)]) (opW ++ keyBdW11)
  [(52, 48), (48, 16), (49, 544)]

/-- `prod(cond, w, 0)` a record at the frame's 408; `<Form as Add>::add` returns to 3362. -/
def gD12 : Cut2 := cutG 3358 (regsC ++ [(.r13, .var 36)]) opW [(52, 48)] (ret := 3362)

/-- After `<Form as Add>::add` into the frame's 56: `col(b, 0) + prod(cond, w, 0)`; `malloc(16)` returns to 3364. -/
def gA5 : Cut2 := cutG 3362 (regsC ++ [(.r13, .var 36)]) opW [(52, 48)] (ret := 3364)

/-- After `malloc(16)` for `prod(cond, b, 0)`'s key; `handle_alloc_error` returns to 4185. -/
def gM29 : Cut2 := cutG 3364 (regsC ++ [(.r13, .var 36), (.rax, .var 48)]) opW [(52, 48)] (ret := 4185)

/-- The key's buffer (region 11); `malloc(544)` returns to 3375. -/
def gB29 : Cut2 := cutG 3366 (regsC ++ [(.r13, .var 36), (.rax, .ptr 11 0)]) opW [(52, 48), (48, 16)] (ret := 3375)

/-- The registers from 3371 on, R14 reused: `cond` (R13), the buffer (R15). -/
def regsC2 : List (Reg64 × Sym) := [(.r13, .var 36), (.r15, .ptr 10 0)]

/-- After `malloc(544)`, the key `[min(b, cond), max(b, cond)]` in its buffer (R12); `handle_alloc_error` returns to
4190. -/
def gM30 : Cut2 := cutG 3375 (regsC2 ++ [(.r12, .ptr 11 0), (.rax, .var 49)]) (opW ++ keyBdW11)
  [(52, 48), (48, 16)] (ret := 4190)

/-- The leaf (region 12). -/
def gB30 : Cut2 := cutG 3377 (regsC2 ++ [(.r12, .ptr 11 0), (.rax, .ptr 12 0)]) (opW ++ keyBdW11)
  [(52, 48), (48, 16), (49, 544)]

/-- `prod(cond, b, 0)` a record at the frame's 200; `malloc(8)` returns to 3390. -/
def gD13 : Cut2 := cutG 3388 regsC2 opW [(52, 48)] (ret := 3390)

/-- After `malloc(8)` for `col(cond, 0)`'s key; `handle_alloc_error` returns to 4195. -/
def gM31 : Cut2 := cutG 3390 (regsC2 ++ [(.rax, .var 48)]) opW [(52, 48)] (ret := 4195)

/-- The key's buffer (region 11); `malloc(544)` returns to 3396. -/
def gB31 : Cut2 := cutG 3392 (regsC2 ++ [(.rax, .ptr 11 0)]) opW [(52, 48), (48, 8)] (ret := 3396)

/-- After `malloc(544)`, the key `[cond]` in its buffer (RBX); `handle_alloc_error` returns to 4200. -/
def gM32 : Cut2 := cutG 3396 (regsC2 ++ [(.rbx, .ptr 11 0), (.rax, .var 49)]) (opW ++ [⟨11, 0, 8, .var 36⟩])
  [(52, 48), (48, 8)] (ret := 4200)

/-- The leaf (region 12). -/
def gB32 : Cut2 := cutG 3398 (regsC2 ++ [(.rbx, .ptr 11 0), (.rax, .ptr 12 0)]) (opW ++ [⟨11, 0, 8, .var 36⟩])
  [(52, 48), (48, 8), (49, 544)]

/-- `col(cond, 0)` a record at the frame's 408; `<Form as Add>::add` returns to 3413. -/
def gD14 : Cut2 := cutG 3409 [(.r15, .ptr 10 0)] opW [(52, 48)] (ret := 3413)

/-- After `<Form as Add>::add` into the frame's 24: `prod(cond, b, 0) + col(cond, 0)`. -/
def gA6 : Cut2 := cutG 3413 [(.r15, .ptr 10 0)] opW [(52, 48)]

/-! ## The rest of `constraints`, inline, and `pair`

`constraints(f, cs)` is `f.pair([constant(SEP_CONSTRAINT)] ++ cs, [constant(SEP_CONSTRAINT)] ++ zeros)`, `zeros`
`vec![constant(E::ZERO); 2]`: one leaf built inline (region 10) and a record at the frame's 56, its buffer from
`malloc(48)` (ghost 52), its clone from `clone_subtree` at the frame's 408; each `[constant(SEP_CONSTRAINT)]` a
buffer from `malloc(24)` (ghost 52, then 53) and a leaf (`.Lanon….106` its first value words); the two `concat`s
into the frame's 56 and 24, then `Flushes::pair`. -/

/-- The two forms a record at the frame's 848 (a `Vec<Form>`); `malloc(544)` returns to 3426. -/
def gV2 : Cut2 := cutG 3424 [] [] (ret := 3426)

/-- After `malloc(544)` for `constant(E::ZERO)`'s leaf; `handle_alloc_error` returns to 4205. -/
def gM33 : Cut2 := cutG 3426 [(.rax, .var 49)] [] (ret := 4205)

/-- The leaf (region 10). -/
def gB33 : Cut2 := cutG 3428 [(.rax, .ptr 10 0)] [] [(49, 544)]

/-- The constant's root and height `0` at the frame's 56. -/
def zeroW : List Write := [⟨0, 56, 8, .var 49⟩, ⟨0, 64, 8, .lit 0⟩]

/-- `constant(E::ZERO)` a record at the frame's 56, its leaf in RBX; `malloc(48)` returns to 3441. -/
def gD15 : Cut2 := cutG 3438 [(.rbx, .var 49)] zeroW (ret := 3441)

/-- After `malloc(48)` for `zeros`' buffer; `handle_error` returns to 4254. -/
def gM34 : Cut2 := cutG 3441 [(.rbx, .var 49), (.rax, .var 52)] zeroW (ret := 4254)

/-- The buffer (region 10); `clone_subtree` returns to 3450. -/
def gB34 : Cut2 := cutG 3443 [(.rbx, .var 49), (.rax, .ptr 10 0)] zeroW [(52, 48)] (ret := 3450)

/-- `zeros`' capacity `2` and buffer at the frame's 24. -/
def zerosW : List Write := [⟨0, 24, 8, .lit 2⟩, ⟨0, 32, 8, .ptr 10 0⟩]

/-- After `clone_subtree`: the clone a record at the frame's 408, the buffer in R14, `zeros`' first words. -/
def gK : Cut2 := cutG 3450 [(.r14, .ptr 10 0)] zerosW [(52, 48)]

/-- `zeros` a record at the frame's 824; `malloc(24)` returns to 3465. -/
def gV3 : Cut2 := cutG 3463 [] [] (ret := 3465)

/-- After `malloc(24)` for `[constant(SEP_CONSTRAINT)]`'s buffer (ghost 28, as at `dPair`); `handle_alloc_error`
returns to 4210. -/
def gM35 : Cut2 := cutG 3465 [(.rax, .var 28)] [] (ret := 4210)

/-- The buffer (region 10); `malloc(544)` returns to 3470. -/
def gB35 : Cut2 := cutG 3467 [(.rax, .ptr 10 0)] [] [(28, 24)] (ret := 3470)

/-- After `malloc(544)` for the leaf; `handle_alloc_error` returns to 4215. -/
def gM36 : Cut2 := cutG 3470 [(.r14, .ptr 10 0), (.rax, .var 49)] [] [(28, 24)] (ret := 4215)

/-- The leaf (region 11). -/
def gB36 : Cut2 := cutG 3472 [(.r14, .ptr 10 0), (.rax, .ptr 11 0)] [] [(28, 24), (49, 544)]

/-- The first `[constant(SEP_CONSTRAINT)]`'s buffer, ghost 28, in its header at the frame's 200 (`dPair`'s R14). -/
def sepW28 : List Write := [⟨0, 208, 8, .var 28⟩]

/-- Both `[constant(SEP_CONSTRAINT)]`s' buffers in their headers: ghost 28 at the frame's 200, ghost 27 at 408
(`dPair`'s R14 and R12). -/
def sepW : List Write := [⟨0, 208, 8, .var 28⟩, ⟨0, 416, 8, .var 27⟩]

/-- `[constant(SEP_CONSTRAINT)]` a record at the frame's 200, the two forms' header moved to the frame's 224, the
buffer in R14; `concat` returns to 3493. -/
def gV4 : Cut2 := cutG 3488 [(.r14, .var 28)] sepW28 (ret := 3493)

/-- After the first `concat` into the frame's 56; `malloc(24)` returns to 3495. -/
def gC1 : Cut2 := cutG 3493 [(.r14, .var 28)] sepW28 (ret := 3495)

/-- After `malloc(24)` for the second `[constant(SEP_CONSTRAINT)]`'s buffer (ghost 27, as at `dPair`);
`handle_alloc_error` returns to 4220. -/
def gM37 : Cut2 := cutG 3495 [(.r14, .var 28), (.rax, .var 27)] sepW28 (ret := 4220)

/-- The buffer (region 10); `malloc(544)` returns to 3500. -/
def gB37 : Cut2 := cutG 3497 [(.r14, .var 28), (.rax, .ptr 10 0)] sepW28 [(27, 24)] (ret := 3500)

/-- After `malloc(544)` for the leaf; `handle_alloc_error` returns to 4225. -/
def gM38 : Cut2 :=
  cutG 3500 [(.r14, .var 28), (.r12, .ptr 10 0), (.rax, .var 49)] sepW28 [(27, 24)] (ret := 4225)

/-- The leaf (region 11). -/
def gB38 : Cut2 := cutG 3502 [(.r14, .var 28), (.r12, .ptr 10 0), (.rax, .ptr 11 0)] sepW28 [(27, 24), (49, 544)]

/-- `[constant(SEP_CONSTRAINT)]` a record at the frame's 408, `zeros`' header moved to the frame's 432, the buffer
in R12; `concat` returns to 3523. -/
def gV5 : Cut2 := cutG 3518 [(.r14, .var 28), (.r12, .var 27)] sepW (ret := 3523)

/-- After the second `concat` into the frame's 24; `Flushes::pair` returns to 3527. -/
def gC2 : Cut2 := cutG 3523 [(.r14, .var 28), (.r12, .var 27)] sepW (ret := 3527)

/-- After `Flushes::pair`: JUMP's `Flushes` done, the four temporaries at the frame's 408, 432, 200 and 224, R12
and R14 the first and the third's buffers: `dPair` with G's regions. -/
def gPr : Cut2 := cutG 3527 [(.r12, .var 27), (.r14, .var 28)] sepW

end

end ProverAsm.Bus.X64.LayoutTables.Tables
