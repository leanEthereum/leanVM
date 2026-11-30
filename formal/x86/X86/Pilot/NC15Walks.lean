module

public import X86.Spec.Kit
public import X86.Spec.CallFrame
public import X86.Code.F.New_call_28e09140
public meta import X86.Code.F.New_call_28e09140
public meta import X86.Sym

/-!
# `combine_rows`' fold block task: the walks

`New_call_15`, the pool task of `fold_reduce`'s `map_collect` in `StableProver::combine_rows`. Region 0 is the frame,
240 bytes up to the return address's end (`G`, 232 below the entry's RSP). Walks: the entry (`w0`), the block head to
`from_elem` (`w25`), back from it to `block` (`w31`), back from `block` (`w38`), the row head (`w48`, its bounds
traps), a slot turn (`w74`, both products of a row word), the row's end (`w103`), the store of `out[b]` (`w107`).
-/

namespace X86.Pilot.NC15Walks

open X86.Sym X86.Code.F.New_call_28e09140

@[expose] public section

def blockL : Label := "_RNvCs6Asrera4wPK_15stable_parallel5block"

def regsAre (S : SState) (l : List (Reg64 × Sym)) : Bool := l.all fun p => S.reg p.1 == some p.2
def memIs (S : SState) (r : Nat) (l : List (Nat × Sym)) : Bool := l.all fun p => loadSym S.mem r p.1 8 == p.2
def kp (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

/-- The three frame pointers every walk past the entry keeps. -/
def ptrs : List (Reg64 × Sym) := [(.r13, .ptr 0 160), (.r14, .ptr 0 112), (.r15, .ptr 0 128), (.rsp, .ptr 0 16)]

/-- The entry: the frame, the closure (1). -/
def S0 : SState := ((init [240, 40] [(.rsp, .ptr 0 232)]).withAlign 0 4).withAlias (.reg .rdi) 1 0
/-- The block head: the init closure's word (1), `width`'s cell (2). -/
def S25 : SState := (((init [240, 8, 8] [(.r13, .ptr 0 160), (.r14, .ptr 0 112), (.r15, .ptr 0 128), (.rsp, .ptr 0
    16)]).withAlign 0 4).withAlias (.load 0 48 8) 1 0).withAlias (.load 1 0 8) 2 0
/-- Back from `from_elem`: `n` (1), `blocks` (2). -/
def S31 : SState := (((init [240, 8, 8] [(.r13, .ptr 0 160), (.r14, .ptr 0 112), (.r15, .ptr 0 128), (.rsp, .ptr 0
    16)]).withAlign 0 4).withAlias (.load 0 40 8) 1 0).withAlias (.load 0 32 8) 2 0
/-- Back from `block`: the fold closure (1). -/
def S38 : SState := ((init [240, 16] [(.r13, .ptr 0 160), (.r14, .ptr 0 112), (.r15, .ptr 0 128), (.rsp, .ptr 0
    16)]).withAlign 0 4).withAlias (.load 0 16 8) 1 0
/-- Weight `i`'s address. -/
def wtS : Sym := .bin .add .W64 (.load 1 0 8) (.bin .shl .W64 (.reg .rax) (.lit 4))
/-- The row head: the fold closure (1), `width`'s cell (2), weight `i` (3). -/
def S48 : SState := ((((init [240, 40, 8, 16] [(.r13, .ptr 0 160), (.r14, .ptr 0 112), (.r15, .ptr 0 128), (.rsp,
    .ptr 0 16)]).withAlign 0 4).withAlias (.load 0 16 8) 1 0).withAlias (.load 1 32 8) 2 0).withAlias wtS 3 0
/-- Row word `t` and accumulator slot `t`. -/
def rwS : Sym := .bin .add .W64 (.reg .r9) (.bin .mul .W64 (.reg .r12) (.lit 8))
def acS : Sym := .bin .add .W64 (.reg .rsi) (.bin .shl .W64 (.reg .r12) (.lit 5))
/-- A slot turn: the row word (1), the slot (2, 16-aligned). -/
def S74 : SState := ((((init [240, 8, 32] [(.r13, .ptr 0 160), (.r14, .ptr 0 112), (.r15, .ptr 0 128), (.rsp, .ptr 0
    16)]).withAlign 0 4).withAlias rwS 1 0).withAlias acS 2 0).withAlign 2 4
/-- The row's end. -/
def S103 : SState := (init [240] [(.r13, .ptr 0 160), (.r14, .ptr 0 112), (.r15, .ptr 0 128), (.rsp, .ptr 0
    16)]).withAlign 0 4
/-- `out[b]`'s address. -/
def outS : Sym := .bin .add .W64 (.load 0 24 8) (.bin .mul .W64 (.bin .add .W64 (.load 0 64 8) (.bin .mul .W64
  (.load 0 64 8) (.lit 2))) (.lit 8))
/-- The store: `out[b]` (1). -/
def S107 : SState := ((init [240, 24] [(.r13, .ptr 0 160), (.r14, .ptr 0 112), (.r15, .ptr 0 128), (.rsp, .ptr 0
    16)]).withAlign 0 4).withAlias outS 1 0

sym_walk w0 := run code jumps [25, 48, 74, 103, 107] 0 S0
sym_walk w25 := run code jumps [25, 48, 74, 103, 107] 25 S25
sym_walk w31 := run code jumps [25, 48, 74, 103, 107] 31 S31
sym_walk w38 := run code jumps [25, 48, 74, 103, 107] 38 S38
sym_walk w48 := run code jumps [25, 48, 74, 103, 107] 48 S48
sym_walk w74 := run code jumps [25, 48, 74, 103, 107] 74 S74
sym_walk w103 := run code jumps [25, 48, 74, 103, 107] 103 S103
sym_walk w107 := run code jumps [25, 48, 74, 103, 107] 107 S107

/-- The pushes' slots. -/
def pushL : List (Reg64 × Nat) := [(.rbx, 184), (.r12, 192), (.r13, 200), (.r14, 208), (.r15, 216), (.rbp, 224)]

theorem w0_0 : (w0.S0.reg .rsp == some (.ptr 0 240) && csOk w0.S0 &&
    writesWithin w0.S0 [(0, 56, 64), (0, 184, 232)] && w0.S0.regions == [240, 40]) = true := by decide +kernel

theorem w0_1 : (regsAre w0.S1 [(.rbx, .reg .rsi)] && regsAre w0.S1 ptrs &&
    memIs w0.S1 0 [(16, .load 1 24 8), (24, .load 1 32 8), (32, .load 1 16 8), (40, .load 1 8 8),
      (48, .load 1 0 8), (56, .reg .rdx)] && pushL.all (fun p => loadSym w0.S1.mem 0 p.2 8 == .reg p.1) &&
    writesWithin w0.S1 [(0, 16, 64), (0, 184, 232)] && w0.S1.regions == [240, 40]) = true := by decide +kernel

theorem w25_0 : (kp w25.S0 [.rbx, .r12, .rbp] && regsAre w25.S0 (ptrs.take 3) &&
    regsAre w25.S0 [(.rsi, .load 2 0 8), (.rdi, .ptr 0 88), (.rsp, .ptr 0 8)] &&
    writesWithin w25.S0 [(0, 8, 16)] && w25.S0.regions == [240, 8, 8]) = true := by decide +kernel

theorem w31_0 : (kp w31.S0 [.rbx, .r12, .rbp] && regsAre w31.S0 (ptrs.take 3) &&
    regsAre w31.S0 [(.rsi, .load 1 0 8), (.rdx, .load 2 0 8), (.rdi, .reg .rbx), (.rsp, .ptr 0 8)] &&
    memIs w31.S0 0 [(64, .reg .rbx)] && writesWithin w31.S0 [(0, 8, 16), (0, 64, 72)] &&
    w31.S0.regions == [240, 8, 8]) = true := by decide +kernel

/-- `max(lo, weights.len())`. -/
def mxS : Sym := .ite (.and (.not (.cmp .ult .W64 (.reg .rax) (.load 1 8 8))) (.not (.cmp .eq .W64 (.reg .rax)
  (.load 1 8 8)))) (.reg .rax) (.load 1 8 8)

theorem w38_0 : (kp w38.S0 [.rax, .rbx, .rdx, .r12, .rbp] && regsAre w38.S0 ptrs && memIs w38.S0 0 [(80, .reg .rdx)] &&
    writesWithin w38.S0 [(0, 80, 88)] && w38.S0.regions == [240, 16]) = true := by decide +kernel

theorem w38_1 : (kp w38.S1 [.rax, .rbx, .rdx, .r12, .rbp] && regsAre w38.S1 ptrs &&
    regsAre w38.S1 [(.rsi, .load 0 96 8), (.rdi, .load 0 104 8)] && memIs w38.S1 0 [(72, mxS), (80, .reg .rdx)] &&
    writesWithin w38.S1 [(0, 72, 88)] && w38.S1.regions == [240, 16]) = true := by decide +kernel

/-- `min(width, acc.len())`, the slots a row updates. -/
def mnS : Sym := .ite (.cmp .ult .W64 (.reg .rdi) (.load 2 0 8)) (.reg .rdi) (.load 2 0 8)
/-- `width * i`. -/
def wiS : Sym := .bin .mul .W64 (.load 2 0 8) (.reg .rax)

theorem w48_3 : (kp w48.S3 [.rax, .rbx, .rsi, .rdi, .r12, .rbp] && regsAre w48.S3 ptrs && regsAre w48.S3 [(.r8, mnS)] &&
    w48.S3.mem == [] && w48.S3.regions == [240, 40, 8, 16]) = true := by decide +kernel

theorem w48_4 : (kp w48.S4 [.rax, .rbx, .rsi, .rdi, .rbp] && regsAre w48.S4 ptrs &&
    regsAre w48.S4 [(.r8, mnS), (.r9, .bin .add .W64 (.load 1 16 8) (.bin .shl .W64 wiS (.lit 3))),
      (.r10, .load 3 0 8), (.r11, .load 3 8 8), (.r12, .lit 0)] &&
    w48.S4.mem == [] && w48.S4.regions == [240, 40, 8, 16]) = true := by decide +kernel

/-- A product of a weight limb by the row word, as the turn stages it. -/
def cS (a : Sym) : VSym :=
  .un .low .W128 (.bin (.clmul 0) .W128 (.lanes4 a (.lit 0) (.lit 0) (.lit 0)) (.lanes4 (.load 1 0 8) (.lit 0) (.lit 0)
    (.lit 0)))
/-- Word `q` of a slot's half at `o` after the turn: the half XOR the product by limb `a`. -/
def slotS (a : Sym) (o q : Nat) : Sym :=
  .vlane (.un .low .W128 (.bin .xor .W128 (.lanes4 (.vlane (cS a) 0) (.vlane (cS a) 1) (.lit 0) (.lit 0))
    (.lanes4 (.load 2 o 8) (.load 2 (o + 8) 8) (.lit 0) (.lit 0)))) q

theorem w74_0 : (kp w74.S0 [.rax, .rsi, .rdi, .r8, .r9, .r10, .r11] && regsAre w74.S0 ptrs &&
    regsAre w74.S0 [(.r12, .bin .add .W64 (.reg .r12) (.lit 1))] &&
    memIs w74.S0 2 [(0, slotS (.reg .r10) 0 0), (8, slotS (.reg .r10) 0 1), (16, slotS (.reg .r11) 16 0),
      (24, slotS (.reg .r11) 16 1)] &&
    writesWithin w74.S0 [(0, 112, 144), (0, 160, 176), (2, 0, 32)] && w74.S0.regions == [240, 8, 32]) = true := by
  decide +kernel

theorem w103_0 : (kp w103.S0 [.rbx, .rsi, .rdi, .r12, .rbp] && regsAre w103.S0 ptrs &&
    regsAre w103.S0 [(.rax, .bin .add .W64 (.reg .rax) (.lit 1))] && w103.S0.mem == [] &&
    w103.S0.regions == [240]) = true := by decide +kernel

theorem w107_0 : (regsAre w107.S0 ptrs && kp w107.S0 [.r12, .rbp] &&
    regsAre w107.S0 [(.rbx, .bin .add .W64 (.load 0 64 8) (.lit 1))] &&
    memIs w107.S0 1 [(0, .load 0 88 8), (8, .load 0 96 8), (16, .load 0 104 8)] &&
    writesWithin w107.S0 [(0, 128, 152), (1, 0, 24)] && w107.S0.regions == [240, 24]) = true := by decide +kernel

theorem w107_1 : (w107.S1.reg .rsp == some (.ptr 0 240) && popsOk w107.S1 0 pushL &&
    memIs w107.S1 1 [(0, .load 0 88 8), (8, .load 0 96 8), (16, .load 0 104 8)] &&
    writesWithin w107.S1 [(0, 128, 152), (1, 0, 24)] && w107.S1.regions == [240, 24]) = true := by decide +kernel

/-- The flag test of a turn's first product. -/
def flagC : SBool :=
  (SBool.cmp .eq .W8 (.bin .and .W8 (.un .trunc .W32 (.bin .merge .W8 (.reg .rcx) (.lit 1))) (.lit 1)) (.lit 0)).not

theorem flag_set [Labels] (E : Env) : flagC.eval E = true := by
  show (!(low .W8 (BinOp.apply .and .W8 (UnOp.apply .trunc .W32 (BinOp.apply .merge .W8 (E.regs .rcx)
    (BitVec.ofNat 64 1))) (BitVec.ofNat 64 1)) == low .W8 (BitVec.ofNat 64 0))) = true
  rw [Bool.not_eq_true', beq_eq_false_iff_ne]
  intro h
  have := congrArg (fun v => v.getLsbD 0) h
  simp [BinOp.apply, UnOp.apply, low, ext, BitVec.replaceLow, Width.bits] at this
  rw [BitVec.getElem_append] at this
  simp at this

end

end X86.Pilot.NC15Walks
