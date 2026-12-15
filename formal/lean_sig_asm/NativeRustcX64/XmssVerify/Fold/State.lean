module

public import NativeRustcX64.XmssVerify.Blocks

/-!
# The fold's places and symbolic start states (x86-64)

Between the levels the fold keeps the node's 20 bytes in single bytes: eight in the frame's bytes
`48`, `40`, `32`, `24`, `16`, `64`, `56`, `12`, twelve in registers' low bytes (`nodeLocs`); the
comparison with the root keeps them in other places (`cmpLocs`). A place (`Loc`) is a frame byte
or a register's low byte. A block moves a byte from a place to another (`moves`: a load into a
register zero-extended, a register's low byte stored, a place kept), the symbolic value it reads
at a place being `srcSym`.

The symbolic start states: the loop head `b53` (`levelS`: R13 the path's node `z`, `r13Sym`, R12
the level `z` below `32`), the blocks between the level's calls (`hashS`), and the others
(`plainS`). The values `b53` writes: the bit test (`bitC`), the children (`childSym`, the current
node assembled from its single bytes, `nodeW`, or the path's node), the node's address words
(`levelWord`, `indexWord`).
-/

namespace NativeRustcX64.XmssVerifyProof.Fold

open NativeRustc NativeRustcX64.Sym

@[expose] public section

/-! ## Places -/

/-- A place holding a byte: a frame byte (`inl`, its offset) or a register's low byte (`inr`). -/
abbrev Loc := Nat ⊕ Reg64

/-- The symbolic value a block reads at a place: the frame byte zero-extended (`movzbl`), or the
register. -/
def srcSym : Loc → Sym
  | .inl o => .un (.zext .W8) .W32 (.load 0 o 1)
  | .inr x => .reg x

/-- Where the loop keeps the node's bytes (`b52`, `b58`; `b53` reads them). -/
def nodeLocs : List Loc :=
  [.inl 48, .inl 40, .inl 32, .inl 24, .inl 16, .inl 64, .inl 56, .inl 12, .inr .rdi, .inr .rsi,
    .inr .rcx, .inr .rax, .inr .r8, .inr .rbx, .inr .r14, .inr .r15, .inr .r11, .inr .rdx,
    .inr .r9, .inr .r10]

/-- Where the comparison with the root reads the node's bytes (after `b59`). -/
def cmpLocs : List Loc :=
  [.inr .r13, .inr .r12, .inr .rbp, .inl 24, .inl 16, .inl 64, .inl 56, .inl 12, .inr .rdi,
    .inr .rsi, .inr .rcx, .inr .rax, .inr .r8, .inr .rbx, .inr .r14, .inr .r15, .inr .r11,
    .inr .rdx, .inr .r9, .inr .r10]

/-- The 20 frame bytes from `o`. -/
def memLocs (o : Nat) : List Loc := (List.range 20).map fun k ↦ .inl (o + k)

/-- Whether a block (its symbolic end state `S`) leaves at `dst` the byte that was at `src`: a
frame byte below the saved registers kept or stored from `src`, a register kept or loaded from
`src` (possibly truncated to 32 bits). -/
def moves (S : SState) (src dst : Loc) : Bool :=
  match dst with
  | .inl o => decide (o < 6600) &&
      ((decide (src = .inl o) && Run.noWriteIn S o 1) ||
        covers S.mem 0 o 1 (.un .trunc .W8 (srcSym src)))
  | .inr x => S.reg x == some (srcSym src) || S.reg x == some (.un .trunc .W32 (srcSym src))

/-- Whether a block moves the bytes at `srcs` to `dsts`, from byte `i` on. -/
def movesFrom (S : SState) (srcs dsts : List Loc) (i : Nat) : Bool :=
  (List.range 20).all fun k ↦ decide (k < i) || moves S (srcs.getD k (.inl 0)) (dsts.getD k (.inl 0))

/-! ## Symbolic start states -/

/-- R13 at level `z` (R12): the path's node `z`, at `4336 + 20 z`. -/
def r13Sym : Sym := .bin .add .W64 (.ptr 0 4336) (.bin .mul .W64 (.reg .r12) (.lit 20))

/-- The loop head `b53` at level `z` (R12, below `32`). -/
def levelS : SState := Run.frameState [(.r13, r13Sym)] [] [(.reg .r12, 32)]

/-- Between the level's calls: RBX the hasher. -/
def hashS : SState := Run.frameState [(.rbx, .ptr 0 2736)]

/-- The other blocks. -/
def plainS : SState := Run.frameState []

/-! ## What `b53` writes -/

/-- The node's single-byte stores at `440` (`b53`, newest first). -/
def nodeW : List Write :=
  ((List.range 20).map fun k ↦
    (⟨0, 440 + k, 1, .un .trunc .W8 (srcSym (nodeLocs.getD k (.inl 0)))⟩ : Write)).reverse

/-- `b53`'s bit test: bit `z` (R12) of the leaf index (the word at `152`) is `0`. -/
def bitC : SBool :=
  .cmp .eq .W32 (.bin .and .W32 (.bin .shl .W64 (.lit 1) (.un .trunc .W32 (.reg .r12)))
    (.load 0 152 8)) (.lit 0)

/-- The path's node's index in the path's bytes, `20 z`. -/
def idxSym : Sym := .bin .mul .W64 (.reg .r12) (.lit 20)

/-- The `n` bytes from byte `o` of the current node (`cur`) or of the path's node. -/
def partSym (cur : Bool) (o n : Nat) : Sym :=
  if cur then assemble nodeW 0 (440 + o) n else .loadx 0 (4336 + o) idxSym n

/-- What `b53` stores at byte `o < 20` of the first child (`first`) or the second: `n` bytes of
the current node if bit `z` is `0` and the child is the first, else of the path's node; two bytes
through `movzwl`. -/
def childSym (first : Bool) (o n : Nat) : Sym :=
  let v := Sym.ite bitC (partSym first o n) (partSym (!first) o n)
  if n = 2 then .un .trunc .W16 (.un (.zext .W16) .W32 v) else v

/-- The node address's level word, `bswap(z + 1)`. -/
def levelWord : Sym :=
  .un .trunc .W32 (.un .bswap .W32 (.un .trunc .W32 (.bin .add .W64 (.reg .r12) (.lit 1))))

/-- The node address's index word, `bswap((e >> z) >> 1)`. -/
def indexWord : Sym :=
  .un .trunc .W32 (.un .bswap .W32
    (.bin .shr .W32 (.bin .shr .W64 (.load 0 152 8) (.un .trunc .W32 (.reg .r12))) (.lit 1)))

end

end NativeRustcX64.XmssVerifyProof.Fold
