module

public import ProverAsm.Bus.X64.Rms.Cuts
public import ProverAsm.Bus.X64.Products.Closure.KitAbs

/-!
# `round_message_scalar`'s window: the cuts outside the pair's body

The setup (directives 0 to 82), the runs' loop (84 to 141), the blocks' loop (142 to 180 and 715
to 922), the final store (923) and the panics (937 to 958).

The setup's cuts (`mkS`) have the entry's regions and, from region 4 on, the read-only objects the
next walk reads, each new at its cut with its base a ghost:

- `s11` (directive 11): the window width's word (region 4, ghost 22) in RAX, the full pairs' (5,
  ghost 23) in RCX;
- `c18` (18): the identity's runs' header (4, ghost 24) in RCX, the window's start in RDX (ghost
  25) and its end in R10 (26);
- `l39` (39), in the runs' binary search: the run at the probe (4, ghost 27), at the runs'
  address (ghost 28) plus sixteen times the probe (ghost 53, R9); the search's base in RBX (50), the
  base before in RDI (51), the half in R8 (52), the size in RCX (54), the runs' count in R11 (29);
- `e47` (47), the search's last test: the run at the base (4, ghost 27), at the runs' address plus
  RCX (ghost 53);
- `n63` (63): the summand's environment's word (4, ghost 56) in RSI, the `SplitEq`'s `lo` and `hi`
  (5, ghost 57) in RCX and its low bits (6, ghost 58, at RCX plus 72: the header's `lo8` between
  them is not read), the runs' cursor (55) in RBX, the runs' end at 16; the totals zero.

The loops' cuts (`mkL`, `mkR`) have the loops' regions (`loopRs`):

- `r103` (103), the runs' head: the cursor in RBX (100), the flag in R9 (101), the pair in RDX
  (102), the peeked run in RAX (103), the runs' end in RCX and the window's end in R10 (their
  locals' ghosts); the totals in YMM2, YMM1, YMM0 (`totV`);
- `q116` (116): the peeked run (region 5, ghost 104) in RAX and at 136, the cursor in RSI;
- `k142` (142), the blocks' head: the pair in RDX, the run's end in RDI, the scalars' count in RSI,
  the run's sums in YMM4, YMM3, YMM5 (`runV`);
- `e715` (715), the block's end: its accumulators, the scalars' count in RSI;
- `x802` (802): the block's sums reduced (ghosts 150 to 161) in the low lanes of YMM0 to YMM5, the
  nibbles in YMM15, three times the block in RAX, `hi[block]` (region 5, ghost 105), the scalars'
  count in RSI and the run flag in R9 (as at `c834` and `c875`);
- `f923` (923): the totals, the message's address at 104 (the entry's regions only).

The panics' cuts (`pnc`, with the call's return slot): `p937`, `p942`, `p948` from the pair loop's
bounds checks, `p953` from the block's `hi` check.

`σE` is an edge's `σ`: each region new at the target, its base ghost the value its pointer (a
register, a word or an alias) has in the leaf (`σNew`), then `σAt`'s ghosts.
-/

namespace ProverAsm.Bus.X64.Rms

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.Products.Closure
open ProverAsm.Field.Lanes (tab0 tab1)

@[expose] public section

/-- The entry's regions: the frame, the message, the environment, the nibbles. -/
def baseRs : List (Nat × Nat) := [(17, 736), (5, 96), (4, 40), (18, 32)]

/-- The setup's words: the pushes, the nibbles, the message's address at 104. -/
def setupW : List Write := pushW ++ labW ++ [⟨0, 104, 8, .ptr 1 0⟩]

/-- A cut of the setup at `i`: the entry's regions and those `rs` (read-only), the registers
`regs`, the vector registers `vr`, the words `ws` and the setup's, the aliases `al`. -/
def mkS (i : Nat) (rs : List (Nat × Nat)) (regs : List (Reg64 × Sym))
    (vr : List (RegMm × List Sym) := []) (ws : List Write := []) (al : List (Sym × Nat × Int) := []) :
    Cut2 where
  i := i
  rs := baseRs ++ rs
  regs := (.rsp, .ptr 0 0) :: regs
  vregs := vr
  words := setupW ++ ws
  labels := labs
  aliases := al
  bounds := alignB
  ro := [2, 3] ++ (List.range rs.length).map (4 + ·)
  dirty := dirtyB

/-- The window width's and the full pairs' words. -/
def s11 : Cut2 :=
  mkS 11 [(22, 8), (23, 8)] [(.rax, .ptr 4 0), (.rcx, .ptr 5 0), (.rdx, .var 3), (.rsi, .ptr 2 0)]

/-- The identity's runs' header. -/
def c18 : Cut2 :=
  mkS 18 [(24, 24)] [(.rcx, .ptr 4 0), (.rdx, .var 25), (.rsi, .ptr 2 0), (.r10, .var 26)]

/-- The run at the runs' address plus `off`. -/
def runAt (off : Sym) : Sym := .bin .add .W64 (.var 28) off

/-- The binary search's probe. -/
def l39 : Cut2 :=
  mkS 39 [(27, 16)]
    [(.rax, .var 28), (.rbx, .var 50), (.rcx, .var 54), (.rdx, .var 25), (.rdi, .var 51),
      (.r8, .var 52), (.r9, .var 53), (.r10, .var 26), (.r11, .var 29), (.rsi, .ptr 2 0)]
    (al := [(runAt (.var 53), 4, 0)])

/-- The binary search's last test. -/
def e47 : Cut2 :=
  mkS 47 [(27, 16)]
    [(.rax, .var 28), (.rbx, .var 50), (.rcx, .var 53), (.rdx, .var 25), (.r10, .var 26),
      (.r11, .var 29), (.rsi, .ptr 2 0)]
    (al := [(runAt (.var 53), 4, 0)])

/-- The summand's environment and the `SplitEq`'s words. -/
def n63 : Cut2 :=
  mkS 63 [(56, 8), (57, 48), (58, 8)]
    [(.rbx, .var 55), (.rcx, .ptr 5 0), (.rdx, .var 25), (.rsi, .ptr 4 0), (.r10, .var 26)]
    [(.mm0, []), (.mm1, []), (.mm2, [])] [⟨0, 16, 8, .var 30⟩] [(.ptr 5 72, 6, 0)]

/-- The runs' loop's words: the locals the setup writes, the message's and the rows' `Vec`'s
addresses. -/
def runW : List Write :=
  ((loopG.filter fun p => [16, 24, 32, 112, 152, 160, 200, 208].contains p.1).map
    fun p => ⟨0, p.1, 8, .var p.2⟩) ++ [⟨0, 104, 8, .ptr 1 0⟩, ⟨0, 120, 8, .ptr 4 0⟩]

/-- Four lanes of ghosts from `j`. -/
def lanes4 (j : Nat) : List Sym := (List.range 4).map fun q => .var (j + q)

/-- The totals: the words at 416, 448, 480 (ghosts 120 to 131) in YMM2, YMM1, YMM0. -/
def totV : List (RegMm × List Sym) := [(.mm2, lanes4 120), (.mm1, lanes4 124), (.mm0, lanes4 128)]

/-- The run's sums: the words at 512, 544, 576 (ghosts 132 to 143) in YMM4, YMM3, YMM5. -/
def runV : List (RegMm × List Sym) := [(.mm4, lanes4 132), (.mm3, lanes4 136), (.mm5, lanes4 140)]

/-- A cut of the runs' loop: `mkL` with the words `runW` and those `ws`. -/
def mkR (i : Nat) (rs : List (Nat × Nat)) (regs : List (Reg64 × Sym)) (ws : List Write) : Cut2 :=
  { mkL i rs regs totV [] with words := pushW ++ labW ++ runW ++ ws }

/-- The runs' head. -/
def r103 : Cut2 :=
  mkR 103 [] [(.rax, .var 103), (.rbx, .var 100), (.rcx, .var 30), (.rdx, .var 102), (.r9, .var 101),
    (.r10, .var 35)] []

/-- The peeked run. -/
def q116 : Cut2 :=
  mkR 116 [(104, 16)] [(.rax, .ptr 5 0), (.rcx, .var 30), (.rdx, .var 102), (.rsi, .var 100),
    (.r9, .var 101), (.r10, .var 35)] [⟨0, 136, 8, .ptr 5 0⟩, ⟨0, 11, 1, .var 48⟩]

/-- The blocks' head: `loopW` but the block's words (40, 184, 192) and the run's sums. -/
def k142 : Cut2 :=
  { mkL 142 [] [(.rdx, .var 60), (.rdi, .var 42), (.rsi, .var 62)] runV [] with
    words := pushW ++ labW ++ loopW.filter fun w => ![40, 184, 192].contains w.off && w.off < 512 }

/-- The block's end: its accumulators, those in general registers moved to YMM14, YMM11, YMM0. -/
def e715 : Cut2 :=
  mkL 715 [] [(.rsi, .var 62)] (accV ++ [(.mm14, [.var 72, .var 70]), (.mm11, [.var 73, .var 71]),
    (.mm0, [.var 76, .var 77, .var 78, .var 79])]) accW

/-- `hi[block]`: at `hi`'s address plus 24 times the block, as the code computes it. -/
def hiAt : Sym :=
  .bin .add .W64 (.var 40) (.bin .mul .W64 (.bin .add .W64 (.var 45) (.bin .mul .W64 (.var 45) (.lit 2))) (.lit 8))

/-- The block's sums reduced, `hi[block]` (region 5, ghost 105). -/
def x802 : Cut2 :=
  mkL 802 [(105, 24)] [(.rax, .bin .add .W64 (.var 45) (.bin .mul .W64 (.var 45) (.lit 2))), (.rsi, .var 62),
    (.r9, .var 43)]
    ([RegMm.mm0, .mm1, .mm2, .mm3, .mm4, .mm5].zipIdx.map (fun (r, j) => (r, [.var (150 + 2 * j), .var (151 + 2 * j)])) ++
      [(.mm15, [.lit tab0, .lit tab1, .lit tab0, .lit tab1])]) [] [(hiAt, 5, 0)]

/-- The final store: the totals, the message's address. -/
def f923 : Cut2 where
  i := 923
  rs := baseRs
  regs := [(.rsp, .ptr 0 0)]
  vregs := totV
  words := setupW
  labels := labs
  bounds := alignB
  ro := [2, 3]
  dirty := dirtyB

/-- A panic's call: the block before the call at directive `i`, returning at `r`; the call's
return slot below the frame (region 4, ghost 106, born). -/
def pnc (i r : Nat) : Cut2 where
  i := i
  rs := baseRs ++ [(106, 8)]
  regs := [(.rsp, .ptr 0 0)]
  words := []
  labels := labs
  aliases := [(.ptr 0 (-8), 4, 0)]
  ro := [2, 3]
  born := [4]
  dirty := dirtyB ++ [(4, 0, 8)]
  ret := r

/-- The pair loop's bounds checks' panics, and `hi`'s. -/
def p937 : Cut2 := pnc 937 942
def p942 : Cut2 := pnc 942 948
def p948 : Cut2 := pnc 948 953
def p953 : Cut2 := pnc 953 958

/-- `s` with the ghosts `σ` gives replaced. -/
def substS (σ : List (Nat × Sym)) : Sym → Sym
  | .var j => (σ.lookup j).getD (.var j)
  | .bin op w a b => .bin op w (substS σ a) (substS σ b)
  | .un op w a => .un op w (substS σ a)
  | s => s

/-- The bases of `B`'s regions from `p` on, from the leaf `S`: the value of the register or word
that points to the region, or of the alias, its ghosts `σ`'s (an alias at an offset of a new
region: that region's register plus the offset; an alias at offset `o` of the region: its value less
`o`). -/
def σNew (S : SState) (B : Cut2) (p : Nat) (σ : List (Nat × Sym)) : List (Nat × Sym) :=
  (B.rs.drop p).zipIdx.filterMap fun (q, j) =>
    let r := p + j
    match B.regs.find? (·.2 == .ptr r 0) with
    | some (rg, _) => (S.reg rg).map (q.1, ·)
    | none => match B.words.find? (·.v == .ptr r 0) with
      | some w => match findWrite w.r w.off (S.mem ++ S.known) with
        | some (v, 0) => some (q.1, v)
        | _ => none
      | none => match B.aliases.find? (·.2 == (r, 0)) with
        | some (.ptr r' o, _) =>
          if p ≤ r' then match B.regs.find? (·.2 == .ptr r' 0) with
            | some (rg, _) => (S.reg rg).map fun v => (q.1, .bin .add .W64 v (.lit o.toNat))
            | none => none
          else some (q.1, substS σ (.ptr r' o))
        | some (x, _) => some (q.1, substS σ x)
        | none => match B.aliases.find? (·.2.1 == r) with
          | some (x, _, o) => some (q.1, .bin .sub .W64 (substS σ x) (.lit o.toNat))
          | none => none

/-- **An edge's `σ`**: the new regions' bases, then the ghosts from `fresh` on. -/
def σE (S : SState) (B : Cut2) (p fresh : Nat) : List (Nat × Sym) :=
  let σ := σAt S B fresh
  σNew S B p σ ++ σ

/-! ## The runs' iterator's values -/

/-- The peek's flag `x` or'ed with the done byte `c`, its low byte. -/
def orS (x c : Sym) : Sym := .bin .merge .W8 x (.bin .or .W8 x (.un (.bytes 0 1) .W64 c))

/-- The cursor `cur` moved past the run read unless `x`'s or `c`'s low bit is set. -/
def advS (x c cur : Sym) : Sym :=
  .bin .add .W64 (.bin .shl .W32 (.bin .and .W32 (.un (.zext .W8) .W32
    (.bin .merge .W8 (orS x c) (.un .not .W8 (orS x c)))) (.lit 1)) (.lit 4)) cur

/-- The run `next()` gives at the runs' head: the peeked one if the peek's flag is set, else the
cursor's unless it is at the runs' end (`0`). -/
def peekS : Sym :=
  .ite (.not (.cmp .eq .W8 (.bin .and .W8 (.var 101) (.lit 1)) (.lit 0))) (.var 103)
    (.ite (.not (.cmp .eq .W64 (.var 100) (.var 30))) (.var 100) (.lit 0))

/-- The cursor at the runs' end. -/
def doneS : Sym := .ite (.cmp .eq .W64 (.var 100) (.var 30)) (.lit 1) (.lit 0)

/-- The peek's flag set (R8's high bytes arbitrary). -/
def flag1S : Sym := .un .trunc .W32 (.bin .merge .W8 (.reg .r8) (.lit 1))

/-- `min x y`, as the code's `cmovb`. -/
def minS (x y : Sym) : Sym := .ite (.cmp .ult .W64 x y) x y

/-- The block's index `p >> loBits`, its end `min(((block + 1) << loBits), runEnd)`. -/
def blkS : Sym := .bin .shr .W64 (.var 60) (.var 41)
def nextS : Sym := .bin .shl .W64 (.bin .add .W64 blkS (.lit 1)) (.var 41)
def bendS : Sym := minS nextS (.var 42)

/-! ## Checks of an edge's `σ` -/

/-- `σ` gives each `(j, T)` of `l`. -/
def lkAll (σ : List (Nat × Sym)) (l : List (Nat × Sym)) : Bool := l.all fun q => σ.lookup q.1 == some q.2

/-- `σ` keeps each ghost of `js`. -/
def keeps (σ : List (Nat × Sym)) (js : List Nat) : Bool :=
  js.all fun j => match σ.lookup j with
    | none => true
    | some T => T == .var j

/-- The loops' words the setup stores. -/
def lbG : List Nat := [19, 30, 31, 32, 35, 40, 41, 46, 47]

/-- The totals' and the run's sums' ghosts. -/
def totG : List Nat := (List.range 12).map (120 + ·)
def runG : List Nat := (List.range 12).map (132 + ·)

/-- The run's iterator's words and the run's end. -/
def itG : List Nat := [37, 38, 42, 43, 48, 49]

/-- The block's words, the rows' buffer plus 184 and the scalars' count. -/
def blkG : List Nat := [33, 39, 44, 45, 62]

end

public section

variable [Kraken.Labels] {σ : List (Nat × Sym)} {env : Env}

theorem lkAll_eval {l : List (Nat × Sym)} (h : lkAll σ l = true) {j : Nat} {T : Sym} (hj : (j, T) ∈ l) :
    gOf σ env j = T.eval env := by
  have := List.all_eq_true.mp h _ hj
  simp only [beq_iff_eq] at this
  exact gOf_some this

omit [Kraken.Labels] in
theorem keeps_sub {js js' : List Nat} (h : keeps σ js = true) (hs : ∀ j ∈ js', j ∈ js) : keeps σ js' = true :=
  List.all_eq_true.mpr fun j hj => List.all_eq_true.mp h j (hs j hj)

theorem keeps_eval {js : List Nat} (h : keeps σ js = true) {j : Nat} (hj : j ∈ js) :
    gOf σ env j = env.vars j := by
  have := List.all_eq_true.mp h _ hj
  split at this
  · rename_i hn; exact gOf_none hn
  · rename_i T hT
    simp only [beq_iff_eq] at this
    subst this
    rw [gOf_some hT]; rfl

end

end ProverAsm.Bus.X64.Rms
