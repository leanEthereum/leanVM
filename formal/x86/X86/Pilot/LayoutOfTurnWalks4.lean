module

public import X86.Pilot.LayoutOfTurnWalks3
public meta import X86.Code.F.Layout_layout_of
public meta import X86.Pilot.LayoutOfTurnWalks3
public meta import X86.Sym

/-!
# `cpu::layout::layout_of`: the count columns' walks

After the last flush (185, `.L54`), the table `t` known (its frame word 24 recorded as known bytes, the switch tables
as known lists): the swap (push side's header to frame 32, pulled side's to 80) and `__rust_alloc(24 n, 8)` (`t185`).
Back from it (`t227`, R12, R15, RBP and RBX literal): the count `Vec`'s header at frame 504, the base column plus the
first count column at 16, to the columns' head. A column's `malloc(32)` (`u242`), its store (`u245`: region 1 the
block at RAX, region 2 the slot at R14 - 16), the first `table_blocks` (`t262`: region 1 `rows`).
-/

namespace X86.Pilot.LayoutOfTurnWalks

open X86.Sym X86.Code.F.Layout_layout_of

@[expose] public section

def ralL : Label := "_RNvCseLJZi906U4A_7___rustc12___rust_alloc"
def tbL : Label := "_RNvNtNtCsadhuIQTyA0g_19stable_lean_vm_core3cpu6layout12table_blocks"

/-- **A decided family of one-leaf walks** (as `fam`, its matcher this module's). -/
theorem famW {n : Nat} {f : Nat → Option (List Leaf)} {P : Nat → Leaf → Bool}
    (h : (List.range n).all (fun t => match f t with | some [l] => P t l | _ => false) = true) {t : Nat}
    (ht : t < n) : ∃ l, f t = some [l] ∧ P t l = true := by
  have := List.all_eq_true.mp h t (List.mem_range.mpr ht)
  revert this
  rcases f t with _ | _ | ⟨l, _ | _⟩ <;> simp

/-- **A decided family of walks** (as `famL`, its matcher this module's). -/
theorem famLW {n : Nat} {f : Nat → Option (List Leaf)} {P : Nat → List Leaf → Bool}
    (h : (List.range n).all (fun a => match f a with | some ls => P a ls | none => false) = true) {a : Nat}
    (ha : a < n) : ∃ ls, f a = some ls ∧ P a ls = true := by
  have := List.all_eq_true.mp h a (List.mem_range.mpr ha)
  revert this
  rcases f a with _ | ls <;> simp

/-- The count columns' number, start and end. -/
def nCc (t : Nat) : Nat := LayoutOf.ccEnd.getD t 0 - LayoutOf.ccStart.getD t 0
def ccE (t : Nat) : Nat := LayoutOf.ccEnd.getD t 0
def ccS (t : Nat) : Nat := LayoutOf.ccStart.getD t 0

/-- The switch tables as known lists (regions 1 and 2). -/
def kE : List Write := (List.range 6).map fun j => ⟨1, j, 1, .lit (LayoutOf.ccEnd.getD j 0)⟩
def kS : List Write := (List.range 6).map fun j => ⟨2, j, 1, .lit (LayoutOf.ccStart.getD j 0)⟩

theorem kE_ok : knownOk 1 LayoutOf.swEndBytes kE = true := by decide
theorem kS_ok : knownOk 2 LayoutOf.swStartBytes kS = true := by decide

/-- After the last flush at table `t`: regions 1 and 2 the switch tables. -/
def T185 (t : Nat) : SState :=
  ((((init [960, 6, 6] [(.r13, .ptr 0 176), (.rsp, .ptr 0 16)] [(LayoutOf.swEndL, 1), (LayoutOf.swStartL, 2)]).withAlign
    0 4).withKnownBytes 0 40 8 (.lit t)).withKnownList kE).withKnownList kS

def ok185 (t : Nat) (l : Leaf) : Bool :=
  l.conds == [] && l.stop == .call ralL 227 && l.S.reg .rbx == some (.lit (nCc t)) &&
    l.S.reg .rbp == some (.lit (nCc t)) && l.S.reg .rdi == some (.lit (24 * nCc t)) && l.S.reg .rsi == some (.lit 8) &&
    l.S.reg .rsp == some (.ptr 0 8) && l.S.reg .r12 == some (.lit (ccE t)) && l.S.reg .r13 == some (.ptr 0 176) &&
    l.S.reg .r15 == some (.lit (ccS t)) && loadSym l.S.mem 0 8 8 == .retAddr &&
    loadSym l.S.mem 0 48 8 == .load 0 120 8 && loadSym l.S.mem 0 56 8 == .load 0 128 8 &&
    loadSym l.S.mem 0 64 8 == .load 0 136 8 && loadSym l.S.mem 0 96 8 == .load 0 48 8 &&
    loadSym l.S.mem 0 104 8 == .load 0 56 8 && loadSym l.S.mem 0 112 8 == .load 0 64 8 &&
    writesWithin l.S [(0, 8, 16), (0, 48, 72), (0, 96, 120), (0, 384, 432)] && l.S.regions == [960, 6, 6]

theorem t185_ok : (List.range 6).all (fun t => match run code jumps tc3 185 (T185 t) with
    | some [l] => ok185 t l | _ => false) = true := by decide +kernel

/-- Back from `__rust_alloc`: R12 the end, R15 the start, RBP and RBX the count. -/
def T227 (t : Nat) : SState := (init [960] [(.r13, .ptr 0 176), (.rsp, .ptr 0 16), (.r12, .lit (ccE t)),
  (.r15, .lit (ccS t)), (.rbp, .lit (nCc t)), (.rbx, .lit (nCc t))]).withAlign 0 4

/-- `test rax, rax` found zero. -/
def raxZ : SBool := .cmp .eq .W64 (.bin .and .W64 (.reg .rax) (.reg .rax)) (.lit 0)

def ok227 (t : Nat) (ls : List Leaf) : Bool :=
  match ls with
  | [l0, l1] => l0.conds == [(raxZ, true)] && l0.stop == .stuck 412 && l1.conds == [(raxZ, false)] &&
      l1.stop == .at 242 && l1.S.reg .rbx == some (.lit (nCc t)) && l1.S.reg .rbp == some (.load 0 80 8) &&
      l1.S.reg .rsp == some (.ptr 0 16) && l1.S.reg .r12 == some (.lit 1) && l1.S.reg .r13 == some (.ptr 0 176) &&
      l1.S.reg .r14 == some (.bin .add .W64 (.lit 16) (.reg .rax)) && l1.S.reg .r15 == some (.lit 0) &&
      loadSym l1.S.mem 0 32 8 == .bin .add .W64 (.lit (ccS t)) (.load 0 32 8) &&
      loadSym l1.S.mem 0 520 8 == .lit (nCc t) && loadSym l1.S.mem 0 528 8 == .reg .rax &&
      loadSym l1.S.mem 0 536 8 == .lit 0 && writesWithin l1.S [(0, 32, 40), (0, 520, 544)] &&
      l1.S.regions == [960]
  | _ => false

theorem t227_ok : (List.range 6).all (fun t => match run code jumps tc3 227 (T227 t) with
    | some ls => ok227 t ls | none => false) = true := by decide +kernel

/-- A column's store: region 1 the block at RAX, region 2 the slot at R14 - 16. -/
def U245 : SState := (((init [960, 32, 24] [(.r13, .ptr 0 176), (.rsp, .ptr 0 16)]).withAlign 0 4).withAlias
  (.reg .rax) 1 0).withAlias (.reg .r14) 2 16

/-- The last column stored. -/
def lastC : SBool := .not (.cmp .eq .W64 (.reg .rbx) (.bin .add .W64 (.reg .r15) (.lit 1)))

sym_walk u242 := run code jumps tc3 242 VF
sym_walk u245 := run code jumps tc3 245 U245

theorem u242_ok : (kps u242.S0 [.rbx, .rbp, .r12, .r14, .r15] && u242.S0.reg .rdi == some (.lit 32) &&
    u242.S0.reg .rsp == some (.ptr 0 8) && u242.S0.reg .r13 == some (.ptr 0 176) &&
    loadSym u242.S0.mem 0 8 8 == .retAddr && writesWithin u242.S0 [(0, 8, 16)] && u242.S0.regions == [960]) =
    true := by
  decide +kernel

/-- The store's state, either way out. -/
def st245 (S : SState) : Bool :=
  kps S [.rbx, .rbp, .r12] && S.reg .rsp == some (.ptr 0 16) && S.reg .r13 == some (.ptr 0 176) &&
    S.reg .r14 == some (.bin .add .W64 (.lit 24) (.reg .r14)) &&
    S.reg .r15 == some (.bin .add .W64 (.reg .r15) (.lit 1)) && loadSym S.mem 1 0 4 == .lit 1 &&
    loadSym S.mem 1 8 8 == .bin .add .W64 (.reg .r15) (.load 0 32 8) && loadSym S.mem 2 0 8 == .reg .r12 &&
    loadSym S.mem 2 8 8 == .reg .rax && loadSym S.mem 2 16 8 == .reg .r12 &&
    writesWithin S [(1, 0, 4), (1, 8, 16), (2, 0, 24)] && S.regions == [960, 32, 24]

theorem u245_ok : st245 u245.S1 = true := by
  decide +kernel

/-- Before the first `table_blocks`, RBP `t`: region 1 `rows`. -/
def T262 (t : Nat) : SState := ((init [960, 48] [(.r13, .ptr 0 176), (.rsp, .ptr 0 16), (.rbp, .lit t)]).withAlign
  0 4).withAlias (.load 0 144 8) 1 0

def ok262 (t : Nat) (l : Leaf) : Bool :=
  l.conds == [] && l.stop == .call tbL 280 && l.S.reg .rbx == some (.load 1 (8 * t) 8) &&
    l.S.reg .rcx == some (.load 1 (8 * t) 8) && l.S.reg .rdx == some (.load 0 (472 + 8 * t) 8) &&
    l.S.reg .r12 == some (.load 0 (472 + 8 * t) 8) && l.S.reg .rsi == some (.lit t) &&
    l.S.reg .rbp == some (.lit t) && l.S.reg .rdi == some (.ptr 0 288) && l.S.reg .rsp == some (.ptr 0 8) &&
    l.S.reg .r8 == some (.load 0 368 8) && l.S.reg .r9 == some (.load 0 376 8) &&
    l.S.reg .r14 == some (.load 0 368 8) && l.S.reg .r15 == some (.load 0 376 8) &&
    l.S.reg .r13 == some (.ptr 0 176) && loadSym l.S.mem 0 8 8 == .retAddr &&
    loadSym l.S.mem 0 16 8 == .ptr 0 48 && loadSym l.S.mem 0 160 8 == .load 0 520 8 &&
    loadSym l.S.mem 0 168 8 == .load 0 528 8 && loadSym l.S.mem 0 176 8 == .reg .r15 &&
    writesWithin l.S [(0, 8, 24), (0, 160, 184)] && l.S.regions == [960, 48]

theorem t262_ok : (List.range 6).all (fun t => match run code jumps tc3 262 (T262 t) with
    | some [l] => ok262 t l | _ => false) = true := by decide +kernel

end

end X86.Pilot.LayoutOfTurnWalks
