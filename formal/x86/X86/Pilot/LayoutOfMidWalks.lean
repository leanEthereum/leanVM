module

public import X86.Pilot.LayoutOfTurnWalks4
public meta import X86.Code.F.Layout_layout_of
public meta import X86.Pilot.LayoutOfTurnWalks4
public meta import X86.Sym

/-!
# `cpu::layout::layout_of`: the walks between and after the `table_blocks` calls

Back from the first (280) and the second (289) call to the next call (`mid_ok`, a family over the two: `&flushes`
at the frame's 0, `out` the next side's header); back from the third (298): `free` of the row, or past it when its
capacity is zero (`u298_ok`); after the row (302, RBP `t` known): the next table's head or block 42 (`t302_ok`).
-/

namespace X86.Pilot.LayoutOfTurnWalks

open X86.Sym X86.Code.F.Layout_layout_of

@[expose] public section

/-- **A decided family of one-leaf walks** (as `famW`, its matcher this module's). -/
theorem famM {n : Nat} {f : Nat → Option (List Leaf)} {P : Nat → Leaf → Bool}
    (h : (List.range n).all (fun t => match f t with | some [l] => P t l | _ => false) = true) {t : Nat}
    (ht : t < n) : ∃ l, f t = some [l] ∧ P t l = true := by
  have := List.all_eq_true.mp h t (List.mem_range.mpr ht)
  revert this
  rcases f t with _ | _ | ⟨l, _ | _⟩ <;> simp

/-- The pc back from call `j + 1`, and after call `j + 2`. -/
def mpc (j : Nat) : Nat := if j = 0 then 280 else 289
def npc (j : Nat) : Nat := if j = 0 then 289 else 298

/-- Back from call `j + 1` (`j < 2`): the next call, its `out` at frame `296 + 24 j`, `&flushes` frame `80 + 64 j`. -/
def okMid (j : Nat) (l : Leaf) : Bool :=
  l.conds == [] && l.stop == .call tbL (npc j) && kps l.S [.rbx, .rbp, .r12, .r14, .r15] &&
    l.S.reg .rdi == some (.ptr 0 (312 + 24 * j)) && l.S.reg .rsi == some (.reg .rbp) &&
    l.S.reg .rdx == some (.reg .r12) && l.S.reg .rcx == some (.reg .rbx) && l.S.reg .r8 == some (.reg .r14) &&
    l.S.reg .r9 == some (.reg .r15) && l.S.reg .rsp == some (.ptr 0 8) && l.S.reg .r13 == some (.ptr 0 176) &&
    loadSym l.S.mem 0 8 8 == .retAddr && loadSym l.S.mem 0 16 8 == .ptr 0 (96 + 64 * j) &&
    writesWithin l.S [(0, 8, 24)] && l.S.regions == [960]

theorem mid_ok : (List.range 2).all (fun j => match run code jumps tc3 (mpc j) VF with
    | some [l] => okMid j l | _ => false) = true := by decide +kernel

sym_walk u298 := run code jumps tc3 298 VF

/-- The row's capacity is zero. -/
def capZ : SBool := .cmp .eq .W64 (.load 0 360 8) (.lit 0)

theorem u298_ok : (u298.S0.reg .rsp == some (.ptr 0 16) && u298.S0.reg .r13 == some (.ptr 0 176) &&
    kps u298.S0 [.rbp] && writesWithin u298.S0 [] && u298.S0.regions == [960] &&
    kps u298.S1 [.rbx, .rbp, .r12, .r14, .r15] && u298.S1.reg .rdi == some (.reg .r14) &&
    u298.S1.reg .rsp == some (.ptr 0 8) && u298.S1.reg .r13 == some (.ptr 0 176) &&
    loadSym u298.S1.mem 0 8 8 == .retAddr && writesWithin u298.S1 [(0, 8, 16)] && u298.S1.regions == [960]) =
    true := by
  decide +kernel

/-- After the row, RBP `t`. -/
def T302 (t : Nat) : SState := (init [960] [(.r13, .ptr 0 176), (.rsp, .ptr 0 16), (.rbp, .lit t)]).withAlign 0 4

def ok302 (t : Nat) (l : Leaf) : Bool :=
  l.conds == [] && l.stop == .at (if t + 1 = 6 then 306 else 50) && l.S.reg .rbp == some (.lit (t + 1)) &&
    l.S.reg .rsp == some (.ptr 0 16) && l.S.reg .r13 == some (.ptr 0 176) && writesWithin l.S [] &&
    l.S.regions == [960]

theorem t302_ok : (List.range 6).all (fun t => match run code jumps tc3 302 (T302 t) with
    | some [l] => ok302 t l | _ => false) = true := by decide +kernel

end

end X86.Pilot.LayoutOfTurnWalks
