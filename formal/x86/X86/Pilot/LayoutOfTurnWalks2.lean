module

public import X86.Pilot.LayoutOfTurnWalks
public import X86.Pilot.NewCall0XCopy

/-!
# `cpu::layout::layout_of`: the pull loop's walks

At the pull loop's head (107) at entry `j` with the entry's `at` known (`a`, its frame word recorded as known bytes),
every slot access is at a constant offset: for `j = 0` back to the head (`p0 a`), for `j = 1` to the push side's
`from_iter` (`p1 a`); the leaves on a `None` tag (`-1`) or a slice longer than 16 trap or call early.
-/

namespace X86.Pilot.LayoutOfTurnWalks

open X86.Sym X86.Code.F.Layout_layout_of

@[expose] public section

/-- The cuts without the slot store's. -/
def tc2 : List Nat := [50, 55, 94, 101, 107, 141, 145, 169, 174, 185, 227, 242, 245, 262, 280, 289, 298, 302, 306]

def fiL : Label := "_RNvXs_NtNtCsaWpKMZoDXGk_5alloc3vec21spec_from_iter_nestedINtB6_3VecNtNtCsadhuIQTyA0g_\
  19stable_lean_vm_core4leaf5CoordEINtB4_18SpecFromIterNestedB13_INtNtNtNtCseszRub6T7n2_4core4iter8adapters3map3\
  MapINtNtNtB2v_5slice4iter4IterNtNtB17_6tables1CENCNCNvMs0_B3D_NtB3D_5Table7flushes00EE9from_iterB17_"

/-- The pull loop at entry `j`, its `at` `a`: region 1 the flush at R12. -/
def T107 (j a : Nat) : SState := (((init [960, 456] [(.r13, .ptr 0 176), (.rsp, .ptr 0 16), (.rcx, .lit j),
  (.rax, .lit j)]).withAlign 0 4).withAlias (.reg .r12) 1 0).withKnownBytes 0 (176 + 32 * j) 8 (.lit a)

/-- The entry's tag is `None` (`-1`). -/
def tagN (j : Nat) : SBool := .cmp .eq .W32 (.load 0 (184 + 32 * j) 4) (.lit 18446744073709551615)
/-- The slice is longer than 16. -/
def lenL : SBool := .not (.cmp .ult .W64 (.load 1 448 8) (.lit 17))

/-- The slot store of entry `j` at `a`: the entry's `C` (24 bytes from frame 168 + 32 j) to slot `a`. -/
def slotOk (S : SState) (j a : Nat) : Bool :=
  NewCall0XCopy.copyX S.mem 0 (520 + 24 * a) 0 (184 + 32 * j) 24

/-- The call to `from_iter` over the push slice. -/
def callOk (S : SState) : Bool :=
  S.reg .rdi == some (.ptr 0 96) && S.reg .rsi == some (.ptr 0 160) && S.reg .rsp == some (.ptr 0 8) &&
    loadSym S.mem 0 8 8 == .retAddr && loadSym S.mem 0 160 8 == .reg .r12 &&
    loadSym S.mem 0 168 8 == .bin .add .W64 (.reg .r12)
      (.bin .mul .W64 (.bin .add .W64 (.load 1 448 8) (.bin .mul .W64 (.load 1 448 8) (.lit 2))) (.lit 8)) &&
    loadSym S.mem 0 176 8 == .ptr 0 152

/-- Entry 0: two leaves on a `None` tag, then back to the head with the slot stored. -/
def ok0 (a : Nat) (ls : List Leaf) : Bool :=
  match ls with
  | [l0, l1, l2] => l0.conds.contains (tagN 0, true) && l1.conds.contains (tagN 0, true) &&
      l0.stop == .stuck 412 && l1.stop == .call fiL 141 &&
      l2.conds == [(tagN 0, false)] && l2.stop == .at 107 &&
      kps l2.S [.rbx, .rbp, .r12, .r14, .r15] && l2.S.reg .rax == some (.lit 1) &&
      l2.S.reg .rcx == some (.lit 1) && l2.S.reg .rsp == some (.ptr 0 16) && l2.S.reg .r13 == some (.ptr 0 176) &&
      slotOk l2.S 0 a && writesWithin l2.S [(0, 520 + 24 * a, 544 + 24 * a)] && l2.S.regions == [960, 456]
  | _ => false

/-- Entry 1: two leaves on a `None` tag, a trap on a long slice, then the call. -/
def ok1 (a : Nat) (ls : List Leaf) : Bool :=
  match ls with
  | [l0, l1, l2, l3] => l0.conds.contains (tagN 1, true) && l1.conds.contains (tagN 1, true) &&
      l2.conds.contains (lenL, true) && l0.stop == .stuck 412 && l1.stop == .call fiL 141 &&
      l2.stop == .stuck 412 &&
      l3.conds == [(lenL, false), (tagN 1, false)] && l3.stop == .call fiL 141 &&
      kps l3.S [.rbx, .rbp, .r12, .r14, .r15] && l3.S.reg .r13 == some (.ptr 0 176) && callOk l3.S &&
      slotOk l3.S 1 a && writesWithin l3.S [(0, 8, 16), (0, 160, 184), (0, 520 + 24 * a, 544 + 24 * a)] &&
      l3.S.regions == [960, 456]
  | _ => false

theorem p0_ok : (List.range 16).all (fun a => match run code jumps tc2 107 (T107 0 a) with
    | some ls => ok0 a ls | none => false) = true := by decide +kernel

theorem p1_ok : (List.range 16).all (fun a => match run code jumps tc2 107 (T107 1 a) with
    | some ls => ok1 a ls | none => false) = true := by decide +kernel

/-- **A decided family of walks**: each member's leaves, with their property. -/
theorem famL {n : Nat} {f : Nat → Option (List Leaf)} {P : Nat → List Leaf → Bool}
    (h : (List.range n).all (fun a => match f a with | some ls => P a ls | none => false) = true) {a : Nat}
    (ha : a < n) : ∃ ls, f a = some ls ∧ P a ls = true := by
  have := List.all_eq_true.mp h a (List.mem_range.mpr ha)
  revert this
  rcases f a with _ | ls <;> simp

end

end X86.Pilot.LayoutOfTurnWalks
