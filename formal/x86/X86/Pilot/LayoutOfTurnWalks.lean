module

public import X86.Pilot.LayoutOfDefs
public import X86.Spec.Kit
public import X86.Code.F.Layout_layout_of
public meta import X86.Code.F.Layout_layout_of
public meta import X86.Sym

/-!
# `cpu::layout::layout_of`: the turn's walks, from the head to the pull loop

Region 0 is the frame from 16 below RSP inside the body (frame offset `o` is region offset `o + 16`), R13 its word
160. Walks reading frame or table words at the table `t` are families over `t` (`tN t`, RBP and RBX the literal `t`,
so every access is at a constant offset), decided for `t < 6` at once (`fam`): to `Table::padding` (`t50`), back from
it to the first flush's head (`t55`: region 1 `GLOBAL_COLUMN_BASES`); a flush's `memcpy` (`t94`), back from it to the
pull loop (`t101`: region 1 the flush).
-/

namespace X86.Pilot.LayoutOfTurnWalks

open X86.Sym X86.Code.F.Layout_layout_of

@[expose] public section

/-- The turn's cuts. -/
def tc : List Nat := [50, 55, 94, 101, 107, 115, 141, 145, 169, 174, 185, 227, 242, 245, 262, 280, 289, 298, 302, 306]

/-- The registers a state leaves as they were. -/
def kps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

/-- **A decided family of one-leaf walks**: each member's leaf, with its property. -/
theorem fam {n : Nat} {f : Nat → Option (List Leaf)} {P : Nat → Leaf → Bool}
    (h : (List.range n).all (fun t => match f t with | some [l] => P t l | _ => false) = true) {t : Nat}
    (ht : t < n) : ∃ l, f t = some [l] ∧ P t l = true := by
  have := List.all_eq_true.mp h t (List.mem_range.mpr ht)
  revert this
  rcases f t with _ | _ | ⟨l, _ | _⟩ <;> simp

def padL : Label := "_RNvMs0_NtCsadhuIQTyA0g_19stable_lean_vm_core6tablesNtB5_5Table7padding"
def basesL : Label := ".Lanon.d2f9437bc0fe25e7dea6e2f592fd4de7.8"

/-- At the head, RBP `t`. -/
def T50 (t : Nat) : SState := (init [960] [(.r13, .ptr 0 176), (.rsp, .ptr 0 16), (.rbp, .lit t)]).withAlign 0 4
/-- Back from `Table::padding`, RBX and RBP `t`, region 1 `GLOBAL_COLUMN_BASES`. -/
def T55 (t : Nat) : SState :=
  (init [960, 48] [(.r13, .ptr 0 176), (.rsp, .ptr 0 16), (.rbp, .lit t), (.rbx, .lit t)] [(basesL, 1)]).withAlign 0 4
/-- The frame. -/
def TF : SState := (init [960] [(.r13, .ptr 0 176), (.rsp, .ptr 0 16)]).withAlign 0 4
/-- Back from `memcpy`: region 1 the flush at R12. -/
def T101 : SState := ((init [960, 456] [(.r13, .ptr 0 176), (.rsp, .ptr 0 16)]).withAlign 0 4).withAlias (.reg .r12) 1 0

/-- The order byte `t` as the walk loads it. -/
def ordS (t : Nat) : Sym := .un (.zext .W8) .W32 (.load 0 (456 + t) 1)

def ok50 (t : Nat) (l : Leaf) : Bool :=
  l.conds == [] && l.stop == .call padL 55 && kps l.S [.r12, .r14, .r15] && l.S.reg .rbx == some (ordS t) &&
    l.S.reg .rsi == some (ordS t) && l.S.reg .rdi == some (.ptr 0 360) && l.S.reg .rbp == some (.lit t) &&
    l.S.reg .rsp == some (.ptr 0 8) && l.S.reg .r13 == some (.ptr 0 176) && loadSym l.S.mem 0 8 8 == .retAddr &&
    writesWithin l.S [(0, 8, 16)] && l.S.regions == [960]

theorem t50_ok : (List.range 6).all (fun t => match run code jumps tc 50 (T50 t) with
    | some [l] => ok50 t l | _ => false) = true := by decide +kernel

/-- The first flush, as R14 holds it. -/
def flS (t : Nat) : Sym := if t = 5 then .un .trunc .W32 (.label (LayoutOf.flL 5)) else .label (LayoutOf.flL t)

def ok55 (t : Nat) (l : Leaf) : Bool :=
  l.conds == [] && l.stop == .at 94 && kps l.S [.r12] && l.S.reg .rax == some (.lit 0) &&
    l.S.reg .rbx == some (.lit 8) && l.S.reg .rbp == some (.lit 0) && l.S.reg .rsp == some (.ptr 0 16) &&
    l.S.reg .r13 == some (.ptr 0 176) && l.S.reg .r14 == some (flS t) &&
    l.S.reg .r15 == some (.bin .add .W64 (flS t) (.lit (456 * LayoutOf.flN.getD t 0))) &&
    loadSym l.S.mem 0 32 8 == .load 1 (8 * t) 8 && loadSym l.S.mem 0 152 8 == .load 1 (8 * t) 8 &&
    loadSym l.S.mem 0 40 8 == .lit t && loadSym l.S.mem 0 80 8 == .lit t &&
    loadSym l.S.mem 0 48 8 == .lit 0 && loadSym l.S.mem 0 56 8 == .lit 8 && loadSym l.S.mem 0 64 8 == .lit 0 &&
    loadSym l.S.mem 0 120 8 == .lit 0 && loadSym l.S.mem 0 128 8 == .lit 8 && loadSym l.S.mem 0 136 8 == .lit 0 &&
    writesWithin l.S [(0, 32, 72), (0, 80, 88), (0, 120, 144), (0, 152, 160), (0, 520, 600)] && l.S.regions == [960, 48]

theorem t55_ok : (List.range 6).all (fun t => match run code jumps tc 55 (T55 t) with
    | some [l] => ok55 t l | _ => false) = true := by decide +kernel

sym_walk t94 := run code jumps tc 94 TF
sym_walk t101 := run code jumps tc 101 T101

theorem t94_ok : (kps t94.S0 [.rax, .rbx, .rcx, .rbp, .r15] && t94.S0.reg .rdx == some (.lit 384) &&
    t94.S0.reg .rsi == some (.reg .r14) && t94.S0.reg .rdi == some (.ptr 0 520) &&
    t94.S0.reg .rsp == some (.ptr 0 8) && t94.S0.reg .r12 == some (.reg .r14) &&
    t94.S0.reg .r13 == some (.ptr 0 176) && t94.S0.reg .r14 == some (.bin .add .W64 (.lit 456) (.reg .r14)) &&
    loadSym t94.S0.mem 0 8 8 == .retAddr && writesWithin t94.S0 [(0, 8, 16)] && t94.S0.regions == [960]) = true := by
  decide +kernel

theorem t101_ok : (kps t101.S0 [.rbx, .rbp, .r12, .r14, .r15] && t101.S0.reg .rax == some (.lit 0) &&
    t101.S0.reg .rcx == some (.lit 0) && t101.S0.reg .rsp == some (.ptr 0 16) &&
    t101.S0.reg .r13 == some (.ptr 0 176) &&
    ((List.range 8).all fun w => loadSym t101.S0.mem 0 (176 + 8 * w) 8 == .load 1 (384 + 8 * w) 8) &&
    writesWithin t101.S0 [(0, 176, 240)] && t101.S0.regions == [960, 456]) = true := by
  decide +kernel

end

end X86.Pilot.LayoutOfTurnWalks
