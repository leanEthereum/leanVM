/-
  LeanVM.Guest.B1.KeccakGkr.LayerPlainChk

  Where `keccak_layer`'s body and its two loops' bodies read, by the kernel: their loads by pointer and offset, no
  heap hint, no `frameAddr` run.
-/

module

public import LeanVM.Guest.B1.KeccakGkr.LayerCLift1
public import LeanVM.Guest.B1.KeccakGkr.PackLoop
public import LeanVM.Guest.B2C.ShareFacts
public import LeanVM.Guest.CoreMode.Fam.RefKindsDefs
public import LeanVM.Guest.Memory.HintsCheck
public import LeanVM.Guest.Bridge.PairDefs
import Mathlib.Tactic.IntervalCases

/-!
# The layer's and its loops' reads, by the kernel

`layer_atomsOk`: every load of the layer's body but a token load reads through a pointer other than its records'
(`layOff + 658`) and its last record's (`layOff + 676`), or through those at an offset in `11 ..< 23` (the records'
cursor and claim columns); it has no heap hint and no `frameAddr` run. `layer_ptrAtoms`: the products giving its last
record's pointer and its one-round loop's challenges' pointer are on its spine. `pack8_atomsOk`, `rem_atomsOk`: each
loop iteration's loads but its token loads read its record's cursor and claim columns (pointer `6`, offsets `11`,
`12`, `22`, `23`), the point and the challenges (eight words each in the eight-round loop, one in the one-round loop)
and the stream through the record's cursor.
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.EndExec

@[expose] public section

/-- An atom of the layer's body reading only off its records' token cells. -/
noncomputable def layerAtomOk (first : ℕ) : Atom → Bool
  | .load d p off => guestTk (layerName first) d ||
      (!(p == .n (layOff first + 658)) && !(p == .n (layOff first + 676))) || (Nat.ble 11 off && Nat.blt off 23)
  | .hint h => ((hintDest? h).bind destHeap?).isNone
  | .frameAddr .. => false
  | _ => true

theorem layer_atomsOk {first : ℕ} (hf : first < 2) : (B2C.lAtoms (layerT first)).all (layerAtomOk first) = true := by
  interval_cases first <;> decide +kernel

/-- The atoms giving the layer's last record's pointer (`layOff + 676`, from `layOff + 664`) and its one-round
loop's challenges' pointer (`layOff + 672`). -/
def layerPtrAtoms (first : ℕ) : List Atom :=
  [.mul (.n (layOff first + 664)) (.n (layOff first + 658)) (.n 5),
    .mul (.n (layOff first + 676)) (.n (layOff first + 664)) (.n 6),
    .mul (.n (layOff first + 669)) (.n 5) (.n 5),
    .mul (.n (layOff first + 670)) (.n (layOff first + 669)) (.n (layOff first + 669)),
    .mul (.n (layOff first + 671)) (.n (layOff first + 670)) (.n (layOff first + 670)),
    .mul (.n (layOff first + 672)) (.n (layOff first + 657)) (.n (layOff first + 671))]

theorem layer_ptrAtoms {first : ℕ} (hf : first < 2) :
    (layerPtrAtoms first).all (fun a ↦ (Bridge.spine (layerT first)).contains a) = true := by
  interval_cases first <;> decide +kernel

/-- An atom of the eight-round loop's body: its loads but its token loads through the record (`6`) at `11`, `12`,
`22`, `23`, the point (`10`) and the challenges (`14`) below `8`, the stream (`16`) below `16`. -/
def pack8AtomOk (tkf : V → Bool) : Atom → Bool
  | .load d p off => tkf d || (p == .n 6 && (off == 11 || off == 12 || off == 22 || off == 23)) ||
      (p == .n 10 && Nat.blt off 8) || (p == .n 14 && Nat.blt off 8) || (p == .n 16 && Nat.blt off 16)
  | .hint _ | .frameAddr .. => false
  | _ => true

theorem pack8_atomsOk {first : ℕ} (hf : first < 2) :
    (B2C.lAtoms (pack8T (packLoopName first))).all (pack8AtomOk (guestTk (packLoopName first))) = true := by
  interval_cases first <;> decide +kernel

/-- An atom of the one-round loop's body: its loads but its token loads through the record (`6`) at `11`, `12`,
`22`, `23`, the point (`7`) and the challenges (`23`) at `0`, the stream (`10`) below `2`. -/
def remAtomOk (tkf : V → Bool) : Atom → Bool
  | .load d p off => tkf d || (p == .n 6 && (off == 11 || off == 12 || off == 22 || off == 23)) ||
      (p == .n 7 && off == 0) || (p == .n 23 && off == 0) || (p == .n 10 && Nat.blt off 2)
  | .hint _ | .frameAddr .. => false
  | _ => true

theorem rem_atomsOk {first : ℕ} (hf : first < 2) :
    (B2C.lAtoms (packRemT (remLoopName first))).all (remAtomOk (guestTk (remLoopName first))) = true := by
  interval_cases first <;> decide +kernel

end
end LeanVM.Guest.B1.VerifySub
