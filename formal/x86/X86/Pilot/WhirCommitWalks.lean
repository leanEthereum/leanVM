module

public import X86.Spec.Kit
public import X86.Code.F.Whir_commit_words_41efdcb8
public import X86.Code.F.New_call_2d27f094
public import X86.Code.F.New_call_9b5348ec
public import X86.Code.F.New_call_7e7516b8
public import X86.Code.F.New_call_5cc2dc65
public import X86.Code.F.New_call_de135192
public meta import X86.Code.F.Whir_commit_words_41efdcb8
public meta import X86.Sym

/-!
# `stable_pcs::whir::commit_words`: the walks from the entry to the twiddles' last turn

Drafted by `scripts/walkgen.py Whir_commit_words` with region 0 grown by the two stack arguments above the
return address: 1168 bytes from 16 below the body's RSP (offset 16), the return address at 1144,
`log_inv_rate` at 1152, `lane_major` at 1160. Walk `wI` starts at directive `I`; the cuts are the loop
heads and the divisions. Further regions are the aliases each walk's accesses need.
-/

namespace X86.Pilot.WhirCommitWalks

open X86.Sym X86.Code.F.Whir_commit_words_41efdcb8

@[expose] public section

/-- The registers a state leaves as they were. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

/-- The pool tasks: `filled`, `written`, `top_layers`, `transform`, `from_leaves`. -/
def t34L : Label := X86.Code.F.New_call_2d27f094.sym
def t30L : Label := X86.Code.F.New_call_9b5348ec.sym
def t26L : Label := X86.Code.F.New_call_7e7516b8.sym
def t27L : Label := X86.Code.F.New_call_5cc2dc65.sym
def t24L : Label := X86.Code.F.New_call_de135192.sym

/-- Walk `w0` from directive 0, the entry. -/
def S0 : SState := (init [1168] [(.rsp, .ptr 0 1144)]).withAlign 0 4
/-- Walk `w36` from directive 36, `.LWhir_commit_words_41efdcb8_3:`. -/
def S36 : SState := (init [1168] [(.rbx, .ptr 0 352), (.rsp, .ptr 0 16)]).withAlign 0 4
/-- Walk `w40` from directive 40, `decq %r12`. -/
def S40 : SState := (init [1168] [(.rbx, .ptr 0 352), (.rsp, .ptr 0 16)]).withAlign 0 4
/-- Walk `w50` from directive 50, `imulq $-136, %r13, %rax`. -/
def S50 : SState := (init [1168] [(.r12, .ptr 0 352), (.rbx, .ptr 0 880), (.rsp, .ptr 0 16)]).withAlign 0 4
/-- Walk `w70` from directive 70, `testq %rax, %rax`. -/
def S70 : SState := (init [1168] [(.r12, .ptr 0 352), (.rbx, .ptr 0 880), (.rsp, .ptr 0 16)]).withAlign 0 4
/-- Walk `w81` from directive 81, `movq %rbx, 288(%rsp)`. -/
def S81 : SState := (init [1168] [(.r12, .ptr 0 352), (.rbx, .ptr 0 880), (.rsp, .ptr 0 16)]).withAlign 0 4
/-- Walk `w96` from directive 96, `leaq 336(%rsp), %rdi`. -/
def S96 : SState := (init [1168] [(.r12, .ptr 0 352), (.rsp, .ptr 0 16)]).withAlign 0 4
/-- Walk `w101` from directive 101, `movl $1, %eax`. -/
def S101 : SState := (init [1168] [(.r12, .ptr 0 352), (.rsp, .ptr 0 16)]).withAlign 0 4
/-- Walk `w102` from directive 102, `.LWhir_commit_words_41efdcb8_8:`; regions 1 at `.bin .add .W64 (.ptr 0 16) (.bin .mul
.W64 (.reg .rbx) (.lit 8))`. -/
def S102 : SState := ((init [1168, 344] [(.r12, .ptr 0 352), (.rsp, .ptr 0 16)]).withAlign 0 4).withAlias (.bin .add
    .W64 (.ptr 0 16) (.bin .mul .W64 (.reg .rbx) (.lit 8))) 1 0
/-- Walk `w120` from directive 120, `.LWhir_commit_words_41efdcb8_13:`; regions 1 at `.bin .add .W64 (.ptr 0 16) (.bin .mul
.W64 (.reg .r13) (.lit 8))`. -/
def S120 : SState := ((init [1168, 344] [(.rsp, .ptr 0 16)]).withAlign 0 4).withAlias (.bin .add .W64 (.ptr 0 16)
    (.bin .mul .W64 (.reg .r13) (.lit 8))) 1 0
/-- Walk `w125` from directive 125, `movq 8(%rsp), %r10`. -/
def S125 : SState := (init [1168] [(.rsp, .ptr 0 16)]).withAlign 0 4
/-- Walk `w138` from directive 138, `.LWhir_commit_words_41efdcb8_16:`; regions 1 at `.bin .add .W64 (.reg .r12) (.bin .mul
.W64 (.reg .rax) (.lit 8))`, 2 at `.bin .add .W64 (.reg .rcx) (.bin .mul .W64 (.reg .rax) (.lit 8))`. -/
def S138 : SState := (((init [1168, 8, 8] [(.rsp, .ptr 0 16)]).withAlign 0 4).withAlias (.bin .add .W64 (.reg .r12)
    (.bin .mul .W64 (.reg .rax) (.lit 8))) 1 0).withAlias (.bin .add .W64 (.reg .rcx) (.bin .mul .W64 (.reg .rax)
    (.lit 8))) 2 0

sym_walk w0 := run code jumps [36, 102, 120, 138, 206, 281, 308, 351, 385, 434, 474, 538, 610, 626, 657, 678, 686] 0
    S0
sym_walk w36 := run code jumps [36, 102, 120, 138, 206, 281, 308, 351, 385, 434, 474, 538, 610, 626, 657, 678, 686] 36
    S36
sym_walk w40 := run code jumps [36, 102, 120, 138, 206, 281, 308, 351, 385, 434, 474, 538, 610, 626, 657, 678, 686] 40
    S40
sym_walk w50 := run code jumps [36, 102, 120, 138, 206, 281, 308, 351, 385, 434, 474, 538, 610, 626, 657, 678, 686] 50
    S50
sym_walk w70 := run code jumps [36, 102, 120, 138, 206, 281, 308, 351, 385, 434, 474, 538, 610, 626, 657, 678, 686] 70
    S70
sym_walk w81 := run code jumps [36, 102, 120, 138, 206, 281, 308, 351, 385, 434, 474, 538, 610, 626, 657, 678, 686] 81
    S81
sym_walk w96 := run code jumps [36, 102, 120, 138, 206, 281, 308, 351, 385, 434, 474, 538, 610, 626, 657, 678, 686] 96
    S96
sym_walk w101 := run code jumps [36, 102, 120, 138, 206, 281, 308, 351, 385, 434, 474, 538, 610, 626, 657, 678, 686]
    101 S101
sym_walk w102 := run code jumps [36, 102, 120, 138, 206, 281, 308, 351, 385, 434, 474, 538, 610, 626, 657, 678, 686]
    102 S102
sym_walk w120 := run code jumps [36, 102, 120, 138, 206, 281, 308, 351, 385, 434, 474, 538, 610, 626, 657, 678, 686]
    120 S120
sym_walk w125 := run code jumps [36, 102, 120, 138, 206, 281, 308, 351, 385, 434, 474, 538, 610, 626, 657, 678, 686]
    125 S125
sym_walk w138 := run code jumps [36, 102, 120, 138, 206, 281, 308, 351, 385, 434, 474, 538, 610, 626, 657, 678, 686]
    138 S138

theorem w36_ok : (keeps w36.S0 [.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w36.S0.reg .rbx == some (.ptr 0 352) && w36.S0.reg .rdi == some (.ptr 0 352) &&
    w36.S0.reg .rsp == some (.ptr 0 8) && loadSym w36.S0.mem 0 8 8 == .retAddr && writesWithin w36.S0 [(0, 8, 16)] &&
    w36.S0.regions == [1168]) = true := by
  decide +kernel

/-! ## Compact facts of the entry's and the keccak loop's walks -/

/-- `zb` as the walks compute it: `(8 leaf_words - 8 row_words) / 136` by a magic multiplication. -/
def zbS : Sym := .bin .shr .W64 (.bin .mulhi .W64 (.lit 17361641481138401521) (.bin .sub .W64 (.bin .mul .W64
  (.reg .r8) (.lit 8)) (.bin .mul .W64 (.reg .rcx) (.lit 8)))) (.lit 7)

/-- The entry's stores (region offsets): the zeroed state, the arguments, the saves; the return address kept. -/
def entryMem (S : SState) : Bool :=
  (List.range 25).all (fun l => loadSym S.mem 0 (352 + 8 * l) 8 == .lit 0) &&
    ([(24, Reg64.r9), (72, .rsi), (88, .rdx), (208, .rcx), (296, .rdi), (1096, .rbx), (1104, .r12), (1112, .r13),
      (1120, .r14), (1128, .r15), (1136, .rbp)] : List (Nat × Reg64)).all
      (fun p => loadSym S.mem 0 p.1 8 == .reg p.2) &&
    loadSym S.mem 0 1144 8 == .load 0 1144 8 && S.regions == [1168]

end

end X86.Pilot.WhirCommitWalks
