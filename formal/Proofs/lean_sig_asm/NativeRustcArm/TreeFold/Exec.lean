module

public import Elf.Arm.Sym
public import Bridge.NativeRustcArm.Code.Sphincs.TreeFold
public meta import Bridge.NativeRustcArm.Code.Sphincs.TreeFold

namespace NativeRustcArm.TreeFold

open NativeRustcArm.Sym NativeRustcArm.Sphincs.TreeFold

@[expose] public section

def after (ds : List Directive) (S : SState) : SState :=
  match exec ds S with
  | some (S', _) => S'
  | none => S

theorem after_eq {ds : List Directive} {S S₁ : SState} {x : Exit} (h : exec ds S = some (S₁, x)) :
    after ds S = S₁ := by
  rw [after, h]

/-- At the entry: the frame (region 0), the leaf (1) and the key (2). -/
def entryS : SState := init [(624, true), (18, false), (24, false)] (.ptr 0 624)
  [(.X3, .ptr 1 0), (.X2, .ptr 2 0)]

/-- At the loop head: the frame (0), the sibling (1). -/
def loopS : SState := init [(624, true), (18, false)] (.ptr 0 0)
  [(.X19, .ptr 0 40), (.X25, .ptr 0 80), (.X21, .ptr 1 0), (.X29, .ptr 0 528), (.X28, .lit 2)]

/-- After a call: the frame. -/
def callS : SState := init [(624, true)] (.ptr 0 0)
  [(.X19, .ptr 0 40), (.X25, .ptr 0 80), (.X29, .ptr 0 528), (.X28, .lit 2)]

/-- At the epilogue: the frame (0), the output (1). -/
def exitS : SState := init [(624, true), (18, false)] (.ptr 0 0) [(.X29, .ptr 0 528)]
  [] [] [(.load 0 8 8, (1, 0))]

/-- The frame's slots of the callee-saved registers (and X30). -/
def slotList : List (Nat × XReg) :=
  [(528, .X29), (536, .X30), (544, .X28), (552, .X27), (560, .X26), (568, .X25), (576, .X24),
    (584, .X23), (592, .X22), (600, .X21), (608, .X20), (616, .X19)]

/-- The test of bit `z` of the leaf in `b1`. -/
def cnd : SBool := .cmp .eq .W64 (.bin .and .W64 (.bin .lslv .W64 (.lit 1) (.reg .X23)) (.reg .X24)) (.lit 0)

/-- The values `b1` writes into the children (from byte 80) and the address (from byte 120). -/
def vK1a : Sym := .ite cnd (.load 0 16 8) (.load 1 0 8)
def vK1b : Sym := .ite cnd (.load 0 24 8) (.load 1 8 8)
def vK1c : Sym := .ite cnd (.un (.bytes 0 2) .W64 (.load 0 32 2)) (.load 1 16 2)
def vK2a : Sym := .ite cnd (.load 1 0 8) (.load 0 16 8)
def vK2b : Sym := .ite cnd (.load 1 8 8) (.load 0 24 8)
def vK2c : Sym := .ite cnd (.load 1 16 2) (.un (.bytes 0 2) .W64 (.load 0 32 2))
def vA5 : Sym := .un .rev .W32 (.bin .add .W64 (.reg .X23) (.lit 1))
def vA6 : Sym := .un .rev .W32 (.un (.ubfm 1 63) .W64 (.bin .lsrv .W64 (.reg .X24) (.reg .X23)))

end

set_option Elab.async false

sym_block run_b0 := exec b0 entryS
sym_block run_b1 := exec b1 loopS
sym_block run_b2 := exec b2 callS
sym_block run_b3 := exec b3 callS
sym_block run_b4 := exec b4 callS
sym_block run_b5 := exec b5 callS
sym_block run_b6 := exec b6 callS
sym_block run_b7 := exec b7 exitS


public theorem b1_mem : ∀ w ∈ (after b1 loopS).mem, w.r = 0 ∧ 40 ≤ w.off ∧ w.off + w.n ≤ 142 := by
  decide +kernel

public theorem b1_kids :
    (∀ i < 8, findWrite 0 (80 + i) (after b1 loopS).mem = some (vK1a, i)) ∧
    (∀ i < 8, findWrite 0 (88 + i) (after b1 loopS).mem = some (vK1b, i)) ∧
    (∀ i < 2, findWrite 0 (96 + i) (after b1 loopS).mem = some (vK1c, i)) ∧
    (∀ i < 8, findWrite 0 (98 + i) (after b1 loopS).mem = some (vK2a, i)) ∧
    (∀ i < 8, findWrite 0 (106 + i) (after b1 loopS).mem = some (vK2b, i)) ∧
    (∀ i < 2, findWrite 0 (114 + i) (after b1 loopS).mem = some (vK2c, i)) := by
  decide +kernel

public theorem b1_adrs :
    (∀ i < 1, findWrite 0 (120 + i) (after b1 loopS).mem = some (.reg .X26, i)) ∧
    (∀ i < 8, findWrite 0 (121 + i) (after b1 loopS).mem = some (.reg .X27, i)) ∧
    (∀ i < 1, findWrite 0 (129 + i) (after b1 loopS).mem = some (.lit 2, i)) ∧
    (∀ i < 4, findWrite 0 (130 + i) (after b1 loopS).mem = some (.lit 0, i)) ∧
    (∀ i < 4, findWrite 0 (134 + i) (after b1 loopS).mem = some (vA5, i)) ∧
    (∀ i < 4, findWrite 0 (138 + i) (after b1 loopS).mem = some (vA6, i)) := by
  decide +kernel


public theorem b6_mem : ∀ w ∈ (after b6 callS).mem, w.r = 0 ∧ 16 ≤ w.off ∧ w.off + w.n ≤ 34 := by
  decide +kernel

public theorem b6_find :
    (∀ i < 8, findWrite 0 (16 + i) (after b6 callS).mem = some (.load 0 144 8, i)) ∧
    (∀ i < 8, findWrite 0 (24 + i) (after b6 callS).mem = some (.load 0 152 8, i)) ∧
    (∀ i < 2, findWrite 0 (32 + i) (after b6 callS).mem = some (.load 0 160 2, i)) := by
  decide +kernel


public theorem b0_mem : ∀ w ∈ (after b0 entryS).mem, w.r = 0 ∧ 8 ≤ w.off ∧ w.off + w.n ≤ 624 := by
  decide +kernel

public theorem b0_out : ∀ i < 8, findWrite 0 (8 + i) (after b0 entryS).mem = some (.reg .X0, i) := by
  decide +kernel

public theorem b0_slots : ∀ p ∈ slotList, ∀ i < 8,
    findWrite 0 (p.1 + i) (after b0 entryS).mem = some (.reg p.2, i) := by
  decide +kernel

public theorem b0_cur :
    (∀ i < 8, findWrite 0 (16 + i) (after b0 entryS).mem = some (.load 1 0 8, i)) ∧
    (∀ i < 8, findWrite 0 (24 + i) (after b0 entryS).mem = some (.load 1 8 8, i)) ∧
    (∀ i < 2, findWrite 0 (32 + i) (after b0 entryS).mem = some (.load 1 16 2, i)) := by
  decide +kernel

public theorem b7_mem : ∀ w ∈ (after b7 exitS).mem, w.r = 1 ∧ w.off + w.n ≤ 18 := by
  decide +kernel

public theorem b7_out :
    (∀ i < 8, findWrite 1 (0 + i) (after b7 exitS).mem = some (.load 0 16 8, i)) ∧
    (∀ i < 8, findWrite 1 (8 + i) (after b7 exitS).mem = some (.load 0 24 8, i)) ∧
    (∀ i < 2, findWrite 1 (16 + i) (after b7 exitS).mem = some (.load 0 32 2, i)) := by
  decide +kernel

public theorem b7_slots : ∀ p ∈ slotList, (after b7 exitS).reg p.2 = some (.load 0 p.1 8) := by
  decide +kernel

public theorem b7_sp : (after b7 exitS).sp = .ptr 0 624 := by decide +kernel

end NativeRustcArm.TreeFold
