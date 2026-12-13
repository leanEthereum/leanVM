/-
  Guest.Bridge.AllocFast

  The allocation hints' check on the code over the code's jumps listed once, for the kernel: equal to
  `curCode`, which walks the code to the next jump at every frame hint it reads.
-/

module

public import Guest.Bridge.AllocDefs
public import Guest.BytecodeLevel.KernelList
import Mathlib.Util.CompileInductive
import Mathlib.Order.Basic
import Mathlib.Data.Nat.Basic

/-!
# The allocation hints' check by the code's jumps

`curCode` reads each frame hint's next jump (`nextJump`, a walk of the code from the hint) and the
instruction there, in each of its conjuncts, and scans the whole code for its jumps three times.
`curCodeJ` lists the code's jumps once (`jumpsFrom`), each frame hint with its next jump once (`nextJ`,
from the list), and reads both from those lists; `curCode_eq_curCodeJ` equates the two, so that the
generated checks (`Bridge/AllocChk/`) run `curCodeJ` (`allocRest_of_fast`), and `curBody`'s `match` targets likewise
(`curBodyJ`, `curBody_of_fast`).

The generated checks decide kernel forms (`allocShapeK`, `curBodyK`, `allocRestK`): the advice's allocation
hints in one walk by the recursor (`allocHintsK`), the code walked for the buffer hints' jumps only up to the
last buffer hint (`bufsJumpsK`) and for the frame hints only when there are any, the body's walks by the
recursor (`noAllocS`, `retFreeS`), `allocShape` in one pass that tests a statement for `ret` only when an allocation
atom follows it (`shapeStep`). The top-level allocations and the code's jumps are listed by the recursors with each
case closed (`topAllocsK`, `jumpsK`), so that the kernel's step instantiates only the case it takes, not a match
over every constructor. The frame hints' pending offsets and the next jumps two of them share are the bits of one
number each, built once (`pendMask`, `jumpMasks`), where `curCodeJ` scans the hints at every jump. `curBodyK` leaves
out `curBody`'s count of the body's allocation atoms, which follows from `allocShape` and `allocRest`'s pairing
(`cntL_of_shape`, `pairsA_length`).
-/

namespace LeanVM.Guest.Bridge

open LeanVM.Guest.Core
open LeanVM.Guest.Check (getF)

@[expose] public section

/-- The jumps of a code from offset `i`: each one's offset and operands. -/
def jumpsFrom : ℕ → List OffsetInstruction → List (ℕ × ℕ × ℕ × ℕ)
  | _, [] => []
  | i, ins :: rest => match ins with
    | .jump oc od of => (i, oc, od, of) :: jumpsFrom (i + 1) rest
    | _ => jumpsFrom (i + 1) rest

/-- A listed jump as its instruction. -/
def jumpIns (j : ℕ × ℕ × ℕ × ℕ) : OffsetInstruction := .jump j.2.1 j.2.2.1 j.2.2.2

/-- The first of the jumps `js` at or after offset `a`. -/
def jumpAt (js : List (ℕ × ℕ × ℕ × ℕ)) (a : ℕ) : Option (ℕ × ℕ × ℕ × ℕ) :=
  js.find? fun j ↦ Nat.ble a j.1

/-- `nextJump` from the jumps `js` of a code of length `len`. -/
def nextJ (js : List (ℕ × ℕ × ℕ × ℕ)) (len a : ℕ) : ℕ :=
  match jumpAt js a with
  | some j => j.1
  | none => max a len

/-- `frameOk` from the jumps `js`. -/
noncomputable def frameOkJ (X : AlignCtx) (js : List (ℕ × ℕ × ℕ × ℕ)) (a : ℕ) (h : Prover.Exec.Hint) : Bool :=
  (match h with
    | .alloc .. | .allocArm .. | .allocFrames .. => true
    | _ => false) &&
  match jumpAt js a, allocPtr h with
  | some (_, oc, od, q), some p => Nat.beq q p && !X.zeroAt oc && !X.selfAt q && !X.nextAt q &&
      !(Nat.beq od 0 && Nat.beq q 1)
  | _, _ => false

/-- `pendIn` over the frame hints with their next jumps. -/
noncomputable def pendJ (frJ : List (ℕ × ℕ × Prover.Exec.Hint)) (off : ℕ) : Bool :=
  ListK.anyK frJ (fun r ↦ Nat.blt r.2.1 off && Nat.ble off r.1)

/-- `sitesOk`'s test of the jump at offset `i` through `q`, over the frame hints with their next jumps. -/
noncomputable def siteJ (X : AlignCtx) (frJ : List (ℕ × ℕ × Prover.Exec.Hint)) (i q : ℕ) : Bool :=
  (!(getF X.sites q).isSome || frJ.any (fun r ↦ allocPtr r.2.2 == some q && Nat.beq r.1 i)) &&
    Nat.ble (frJ.filter fun r ↦ Nat.beq r.1 i).length 1

/-- `targetsOk`'s test of a jump to `od`, over the frame hints with their next jumps. -/
noncomputable def targetJ (X : AlignCtx) (frJ : List (ℕ × ℕ × Prover.Exec.Hint)) (od : ℕ) : Bool :=
  match X.pcAt od with
  | some t => !pendJ frJ (t - X.entry)
  | none => true

/-- The offsets at which some frame hint is pending (`pendJ`), as the bits of one number. -/
def pendMask (frJ : List (ℕ × ℕ × Prover.Exec.Hint)) : ℕ :=
  frJ.foldr (fun r m ↦ m ||| (2 ^ (r.1 - r.2.1) - 1) <<< (r.2.1 + 1)) 0

/-- `jumpMasks`' step at a frame hint `r`, from the masks of the hints after it. -/
def jmStep (r : ℕ × ℕ × Prover.Exec.Hint) (m : ℕ × ℕ) : ℕ × ℕ :=
  Prod.rec (motive := fun _ ↦ ℕ × ℕ) (fun s d ↦ Exec.natSeq s fun s ↦ (s ||| 2 ^ r.1, d ||| (s &&& 2 ^ r.1))) m

/-- The frame hints' next jumps as bits: `.1` those of some hint, `.2` those of two or more. -/
def jumpMasks (frJ : List (ℕ × ℕ × Prover.Exec.Hint)) : ℕ × ℕ := frJ.foldr jmStep (0, 0)

/-- A frame hint whose next jump is at `i` reserves through `q`: its offset tested first, by the
recursors. -/
def frAt (i q : ℕ) (r : ℕ × ℕ × Prover.Exec.Hint) : Bool :=
  Bool.rec false (Option.rec (motive := fun _ ↦ Bool) false (Nat.beq q) (allocPtr r.2.2))
    (Nat.beq r.1 i)

/-- `siteJ` with the next jumps of two or more frame hints as the bits of `d` (`jumpMasks`). -/
noncomputable def siteM (X : AlignCtx) (frJ : List (ℕ × ℕ × Prover.Exec.Hint)) (d i q : ℕ) : Bool :=
  (!(getF X.sites q).isSome || frJ.any (frAt i q)) && !d.testBit i

/-- `targetJ` from the pending offsets' bits `m` (`pendMask`). -/
noncomputable def targetM (X : AlignCtx) (m od : ℕ) : Bool :=
  match X.pcAt od with
  | some t => !m.testBit (t - X.entry)
  | none => true

/-- `bufsJumps`'s test of the jump at offset `i`. -/
noncomputable def bufJumpJ (X : AlignCtx) (bs : List (ℕ × Prover.Exec.Hint)) (i oc od of : ℕ) : Bool :=
  !(bs.any fun q ↦ decide (i < q.1)) || bufJumpOk X bs i oc od of

/-- **`curCode` over the code's jumps listed once**, each frame hint with its next jump. -/
noncomputable def curCodeJ (X : AlignCtx) (fs : ℕ) (loop : Bool) (P : BytecodeLevel.Plumb) (code : List OffsetInstruction)
    (d : ℕ × ℕ × List (ℕ × List Prover.Exec.Hint)) : Bool :=
  d.2.2.all (fun p ↦ p.2.all (addrOk X fs loop)) &&
  let js := jumpsFrom 0 code
  Exec.listSeq (allocHints d) fun hs ↦
    Exec.listSeq ((hs.filter fun q ↦ isFrame X q.2).map fun q ↦ (nextJ js code.length q.1, q)) fun frJ ↦
    Exec.listSeq (hs.filter fun q ↦ isBuf X q.2) fun bs ↦
  js.all (fun j ↦ bufJumpJ X bs j.1 j.2.1 j.2.2.1 j.2.2.2) && bufsFirst X false hs &&
    frJ.all (fun r ↦ frameOkJ X js r.2.1 r.2.2) &&
    ((frJ.isEmpty && P.sites.isEmpty) ||
      (js.all (fun j ↦ siteJ X frJ j.1 j.2.2.2) && js.all (fun j ↦ targetJ X frJ j.2.2.1))) &&
    P.sites.all (fun s ↦ !pendJ frJ (s.r - X.entry))

/-- `armTgtsOk` over the frame hints with their next jumps. -/
noncomputable def armTgtsJ (X : AlignCtx) (P : BytecodeLevel.Plumb) (frJ : List (ℕ × ℕ × Prover.Exec.Hint)) (x : V) (n : ℕ) :
    Bool :=
  (armsOf P).all fun a ↦ !(Nat.beq a.2.1 x.idx) || (List.range n).all fun k ↦ match getF X.jt (a.2.2 + k) with
    | some t => !pendJ frJ (t - X.entry)
    | none => true

/-- **`curBody` over the code's jumps listed once**, each frame hint with its next jump. -/
noncomputable def curBodyJ (X : AlignCtx) (P : BytecodeLevel.Plumb) (body : List Stmt) (code : List OffsetInstruction)
    (d : ℕ × ℕ × List (ℕ × List Prover.Exec.Hint)) : Bool :=
  let js := jumpsFrom 0 code
  Exec.listSeq (allocHints d) fun hs ↦
    Exec.listSeq ((hs.filter fun q ↦ isFrame X q.2).map fun q ↦ (nextJ js code.length q.1, q)) fun frJ ↦
  decide (cntL body ≤ (hs.filter fun q ↦ isBuf X q.2).length) && (frJ.isEmpty || blockM (armTgtsJ X P frJ) body)

/-- `allocRest` with `curCodeJ`. -/
noncomputable def allocRestJ (X : AlignCtx) (fs : ℕ) (loop : Bool) (P : BytecodeLevel.Plumb) (body : List Stmt)
    (code : List OffsetInstruction) (d : ℕ × ℕ × List (ℕ × List Prover.Exec.Hint)) : Bool :=
  pairsA X fs (topAllocs body) (((allocHints d).filter fun q ↦ isBuf X q.2).map (·.2)) && curCodeJ X fs loop P code d


/-! ## Kernel forms -/

/-- `allocHints`' step at hint `h` of offset `o`: kept when an allocation. -/
def ahStep (o : ℕ) (h : Prover.Exec.Hint) (r : List (ℕ × Prover.Exec.Hint)) : List (ℕ × Prover.Exec.Hint) :=
  Option.rec (motive := fun _ ↦ List (ℕ × Prover.Exec.Hint)) r (fun _ ↦ (o, h) :: r) (allocPtr h)

/-- `allocHints`' step at the hints `hs` of offset `o`. -/
noncomputable def ahAt (o : ℕ) (hs : List Prover.Exec.Hint) (r : List (ℕ × Prover.Exec.Hint)) :
    List (ℕ × Prover.Exec.Hint) :=
  List.rec (motive := fun _ ↦ List (ℕ × Prover.Exec.Hint)) r (fun h _ ih ↦ ahStep o h ih) hs

/-- `allocHints`' step at the hints of pc `p.1`, the entry `e`. -/
noncomputable def ahPc (e : ℕ) (p : ℕ × List Prover.Exec.Hint) (r : List (ℕ × Prover.Exec.Hint)) :
    List (ℕ × Prover.Exec.Hint) :=
  Exec.natSeq (Nat.sub p.1 e) fun o ↦ ahAt o p.2 r

/-- **`allocHints` by the recursor.** -/
noncomputable def allocHintsK (d : ℕ × ℕ × List (ℕ × List Prover.Exec.Hint)) : List (ℕ × Prover.Exec.Hint) :=
  Exec.natSeq d.1 fun e ↦ List.rec (motive := fun _ ↦ List (ℕ × Prover.Exec.Hint)) [] (fun p _ ih ↦ ahPc e p ih) d.2.2

/-- Every hint of the advice passes `addrOk`, by the recursor. -/
noncomputable def addrAllK (X : AlignCtx) (fs : ℕ) (loop : Bool) (d : ℕ × ℕ × List (ℕ × List Prover.Exec.Hint)) :
    Bool :=
  ListK.allK d.2.2 (fun p ↦ ListK.allK p.2 (addrOk X fs loop))

/-- `topAllocs`' step at a hint: kept when an allocation. Each case is closed, so that the kernel's
step instantiates only the case it takes. -/
noncomputable def topHintK (h : Core.Hint) : List Core.Hint → List Core.Hint :=
  Core.Hint.rec (motive := fun _ ↦ List Core.Hint → List Core.Hint) (fun _ _ r ↦ r) (fun _ _ _ _ r ↦ r)
    (fun _ _ _ r ↦ r) (fun _ _ _ _ _ _ _ r ↦ r) (fun _ _ _ _ _ r ↦ r) (fun _ _ r ↦ r) (fun _ _ _ _ r ↦ r)
    (fun _ _ r ↦ r) (fun d n r ↦ .alloc d n :: r) (fun d n r ↦ .allocDyn d n :: r) h

/-- `topAllocs`' step at an atom. -/
noncomputable def topAtomK (a : Atom) : List Core.Hint → List Core.Hint :=
  Atom.rec (motive := fun _ ↦ List Core.Hint → List Core.Hint) (fun _ _ r ↦ r) (fun _ _ _ r ↦ r)
    (fun _ _ _ r ↦ r) (fun _ _ r ↦ r) (fun _ _ _ r ↦ r) (fun _ _ r ↦ r) (fun _ _ _ r ↦ r)
    (fun _ _ _ _ _ r ↦ r) (fun _ _ r ↦ r) (fun _ _ _ r ↦ r) (fun _ _ r ↦ r)
    topHintK (fun _ _ r ↦ r) a

/-- `topAllocs`' step at a statement. -/
noncomputable def topStmtK (s : Stmt) : List Core.Hint → List Core.Hint :=
  Stmt.rec (motive_1 := fun _ ↦ List Core.Hint → List Core.Hint) (motive_2 := fun _ ↦ Unit)
    (motive_3 := fun _ ↦ Unit) topAtomK (fun _ _ _ _ _ r ↦ r) (fun _ _ _ r ↦ r) (fun _ _ _ r ↦ r)
    (fun _ _ _ r ↦ r) (fun _ _ _ _ r ↦ r) (fun _ r ↦ r) () (fun _ _ _ _ ↦ ()) () (fun _ _ _ _ ↦ ()) s

/-- **`topAllocs` by the recursors** (`topAllocsK_eq`). -/
noncomputable def topAllocsK (ss : List Stmt) : List Core.Hint :=
  List.rec (motive := fun _ ↦ List Core.Hint) [] (fun s _ r ↦ topStmtK s r) ss

/-- `jumpsFrom`'s step at instruction `ins` of offset `i`, `r` the jumps after it. Each case is closed, so that the
kernel's step instantiates only the case it takes. -/
noncomputable def jumpStep (ins : OffsetInstruction) : (ℕ → List (ℕ × ℕ × ℕ × ℕ)) → ℕ → List (ℕ × ℕ × ℕ × ℕ) :=
  OffsetInstruction.rec (motive := fun _ ↦ (ℕ → List (ℕ × ℕ × ℕ × ℕ)) → ℕ → List (ℕ × ℕ × ℕ × ℕ))
    (fun _ _ _ r i ↦ Exec.natSeq (Nat.succ i) r) (fun _ _ _ r i ↦ Exec.natSeq (Nat.succ i) r)
    (fun _ _ _ r i ↦ Exec.natSeq (Nat.succ i) r) (fun _ _ _ _ r i ↦ Exec.natSeq (Nat.succ i) r)
    (fun oc od of r i ↦ (i, oc, od, of) :: Exec.natSeq (Nat.succ i) r)
    (fun _ _ _ _ _ _ _ _ _ _ _ r i ↦ Exec.natSeq (Nat.succ i) r) ins

/-- **`jumpsFrom` by the recursors** (`jumpsK_eq`). -/
noncomputable def jumpsK (code : List OffsetInstruction) : ℕ → List (ℕ × ℕ × ℕ × ℕ) :=
  List.rec (motive := fun _ ↦ ℕ → List (ℕ × ℕ × ℕ × ℕ)) (fun _ ↦ []) (fun ins _ r ↦ jumpStep ins r) code

/-- `bufsJumps`' step at instruction `ins` of offset `i`. -/
noncomputable def bufIns (X : AlignCtx) (bs : List (ℕ × Prover.Exec.Hint)) (i : ℕ) : OffsetInstruction → Bool
  | .jump oc od of => !(bs.any fun q ↦ decide (i < q.1)) || bufJumpOk X bs i oc od of
  | _ => true

/-- The offsets of the hints `bs` are below `bufEnd bs`. -/
def bufEnd (bs : List (ℕ × Prover.Exec.Hint)) : ℕ := bs.foldr (fun q m ↦ max q.1 m) 0

/-- **`bufsJumps` from offset `i`, stopping at offset `mb`**, past every buffer hint (`bufEnd`). -/
noncomputable def bufsJumpsK (X : AlignCtx) (bs : List (ℕ × Prover.Exec.Hint)) (mb : ℕ)
    (code : List OffsetInstruction) : ℕ → Bool :=
  List.rec (motive := fun _ ↦ ℕ → Bool) (fun _ ↦ true)
    (fun ins _ ih i ↦ Nat.ble mb i || (bufIns X bs i ins && ih (Nat.succ i))) code

/-- `curCodeJ`'s checks of the frame hints, from the allocation hints `hs`. -/
noncomputable def frCodeK (X : AlignCtx) (P : BytecodeLevel.Plumb) (code : List OffsetInstruction)
    (hs : List (ℕ × Prover.Exec.Hint)) : Bool :=
  let js := jumpsK code 0
  Exec.listSeq ((hs.filter fun q ↦ isFrame X q.2).map fun q ↦ (nextJ js code.length q.1, q)) fun frJ ↦
  Exec.natSeq (pendMask frJ) fun m ↦ Exec.natSeq (jumpMasks frJ).2 fun d ↦
    frJ.all (fun r ↦ frameOkJ X js r.2.1 r.2.2) &&
    ((frJ.isEmpty && P.sites.isEmpty) ||
      (js.all (fun j ↦ siteM X frJ d j.1 j.2.2.2) && js.all (fun j ↦ targetM X m j.2.2.1))) &&
    P.sites.all (fun s ↦ !m.testBit (s.r - X.entry))

/-- **`allocRest`'s kernel form.** -/
noncomputable def allocRestK (X : AlignCtx) (fs : ℕ) (loop : Bool) (P : BytecodeLevel.Plumb) (body : List Stmt)
    (code : List OffsetInstruction) (d : ℕ × ℕ × List (ℕ × List Prover.Exec.Hint)) : Bool :=
  addrAllK X fs loop d &&
  Exec.listSeq (allocHintsK d) fun hs ↦
  Exec.listSeq (hs.filter fun q ↦ isBuf X q.2) fun bs ↦
  pairsA X fs (topAllocsK body) (bs.map (·.2)) && bufsJumpsK X bs (bufEnd bs) code 0 && bufsFirst X false hs &&
    frCodeK X P code hs

/-- **`curBody`'s kernel form**, without the count of the body's allocation atoms. -/
noncomputable def curBodyK (X : AlignCtx) (P : BytecodeLevel.Plumb) (body : List Stmt) (code : List OffsetInstruction)
    (d : ℕ × ℕ × List (ℕ × List Prover.Exec.Hint)) : Bool :=
  let js := jumpsK code 0
  Exec.listSeq (allocHintsK d) fun hs ↦
    Exec.listSeq ((hs.filter fun q ↦ isFrame X q.2).map fun q ↦ (nextJ js code.length q.1, q)) fun frJ ↦
  frJ.isEmpty || blockM (armTgtsJ X P frJ) body

/-- `allocAtom` of a hint atom, by the recursor. -/
noncomputable def allocHintK (h : Core.Hint) : Bool :=
  Core.Hint.rec (motive := fun _ ↦ Bool) (fun _ _ ↦ false) (fun _ _ _ _ ↦ false) (fun _ _ _ ↦ false)
    (fun _ _ _ _ _ _ _ ↦ false) (fun _ _ _ _ _ ↦ false) (fun _ _ ↦ false) (fun _ _ _ _ ↦ false) (fun _ _ ↦ false)
    (fun _ _ ↦ true) (fun _ _ ↦ true) h

/-- `allocAtom`, by the recursor. -/
noncomputable def allocAtomK (a : Atom) : Bool :=
  Atom.rec (motive := fun _ ↦ Bool) (fun _ _ ↦ false) (fun _ _ _ ↦ false) (fun _ _ _ ↦ false) (fun _ _ ↦ false)
    (fun _ _ _ ↦ false) (fun _ _ ↦ false) (fun _ _ _ ↦ false) (fun _ _ _ _ _ ↦ false) (fun _ _ ↦ false)
    (fun _ _ _ ↦ false) (fun _ _ ↦ false) allocHintK (fun _ _ ↦ false) a

/-- `Stmt.noAlloc`, by the recursor. -/
noncomputable def noAllocS : Stmt → Bool :=
  Stmt.rec (motive_1 := fun _ ↦ Bool) (motive_2 := fun _ ↦ Bool) (motive_3 := fun _ ↦ Bool)
    (fun a ↦ Bool.rec true false (allocAtomK a)) (fun _ _ _ hz hn ↦ Bool.rec false hn hz) (fun _ _ ha ↦ ha)
    (fun _ _ _ ↦ true) (fun _ _ _ ↦ true) (fun _ _ _ _ ↦ true) (fun _ ↦ true) true
    (fun _ _ hs hss ↦ Bool.rec false hss hs) true (fun _ _ ha has ↦ Bool.rec false has ha)

/-- `Stmt.noAllocList`, by the recursor. -/
noncomputable def noAllocLS : List Stmt → Bool :=
  Stmt.rec_1 (motive_1 := fun _ ↦ Bool) (motive_2 := fun _ ↦ Bool) (motive_3 := fun _ ↦ Bool)
    (fun a ↦ Bool.rec true false (allocAtomK a)) (fun _ _ _ hz hn ↦ Bool.rec false hn hz) (fun _ _ ha ↦ ha)
    (fun _ _ _ ↦ true) (fun _ _ _ ↦ true) (fun _ _ _ _ ↦ true) (fun _ ↦ true) true
    (fun _ _ hs hss ↦ Bool.rec false hss hs) true (fun _ _ ha has ↦ Bool.rec false has ha)

/-- `Stmt.noAllocArms`, by the recursor. -/
noncomputable def noAllocAS : List (List Stmt) → Bool :=
  Stmt.rec_2 (motive_1 := fun _ ↦ Bool) (motive_2 := fun _ ↦ Bool) (motive_3 := fun _ ↦ Bool)
    (fun a ↦ Bool.rec true false (allocAtomK a)) (fun _ _ _ hz hn ↦ Bool.rec false hn hz) (fun _ _ ha ↦ ha)
    (fun _ _ _ ↦ true) (fun _ _ _ ↦ true) (fun _ _ _ _ ↦ true) (fun _ ↦ true) true
    (fun _ _ hs hss ↦ Bool.rec false hss hs) true (fun _ _ ha has ↦ Bool.rec false has ha)

/-- `Stmt.retFree`, by the recursor. -/
noncomputable def retFreeS : Stmt → Bool :=
  Stmt.rec (motive_1 := fun _ ↦ Bool) (motive_2 := fun _ ↦ Bool) (motive_3 := fun _ ↦ Bool)
    (fun _ ↦ true) (fun _ _ _ hz hn ↦ Bool.rec false hn hz) (fun _ _ ha ↦ ha)
    (fun _ _ _ ↦ true) (fun _ _ _ ↦ true) (fun _ _ _ _ ↦ true) (fun _ ↦ false) true
    (fun _ _ hs hss ↦ Bool.rec false hss hs) true (fun _ _ ha has ↦ Bool.rec false has ha)

/-- `Stmt.retFreeList`, by the recursor. -/
noncomputable def retFreeLS : List Stmt → Bool :=
  Stmt.rec_1 (motive_1 := fun _ ↦ Bool) (motive_2 := fun _ ↦ Bool) (motive_3 := fun _ ↦ Bool)
    (fun _ ↦ true) (fun _ _ _ hz hn ↦ Bool.rec false hn hz) (fun _ _ ha ↦ ha)
    (fun _ _ _ ↦ true) (fun _ _ _ ↦ true) (fun _ _ _ _ ↦ true) (fun _ ↦ false) true
    (fun _ _ hs hss ↦ Bool.rec false hss hs) true (fun _ _ ha has ↦ Bool.rec false has ha)

/-- `Stmt.retFreeArms`, by the recursor. -/
noncomputable def retFreeAS : List (List Stmt) → Bool :=
  Stmt.rec_2 (motive_1 := fun _ ↦ Bool) (motive_2 := fun _ ↦ Bool) (motive_3 := fun _ ↦ Bool)
    (fun _ ↦ true) (fun _ _ _ hz hn ↦ Bool.rec false hn hz) (fun _ _ ha ↦ ha)
    (fun _ _ _ ↦ true) (fun _ _ _ ↦ true) (fun _ _ _ _ ↦ true) (fun _ ↦ false) true
    (fun _ _ hs hss ↦ Bool.rec false hss hs) true (fun _ _ ha has ↦ Bool.rec false has ha)

/-- `allocShape`'s step at statement `s`, `r` the walk of the statements after it, `p` the statements before it
not yet known to be free of `ret`: an allocation atom needs them so. -/
noncomputable def shapeStep (s : Stmt) (r : List Stmt → Bool) (p : List Stmt) : Bool :=
  match s with
  | .atom a => Bool.rec (r p) (ListK.allK p retFreeS && r []) (allocAtomK a)
  | s => noAllocS s && r (s :: p)

/-- `allocShape`'s walk, `p` the statements before not yet known to be free of `ret` (`shapeStep`). -/
noncomputable def shapeWalk (ss : List Stmt) : List Stmt → Bool :=
  List.rec (motive := fun _ ↦ List Stmt → Bool) (fun _ ↦ true) (fun s _ r p ↦ shapeStep s r p) ss

/-- **`allocShape` by the recursor**, in one pass: every statement before an allocation atom is free of `ret`,
each tested only when an allocation atom follows it (`allocShape_of_K`). -/
noncomputable def allocShapeK (ss : List Stmt) : Bool := shapeWalk ss []

end

/-! ## `curCodeJ` is `curCode` -/

public section

variable {X : AlignCtx}

/-- A scan of a code testing each jump is a test of each entry of `jumpsFrom`. -/
private theorem scan_eq (f : ℕ → ℕ → ℕ → ℕ → Bool) (g : ℕ → List OffsetInstruction → Bool)
    (hnil : ∀ i, g i [] = true)
    (hcons : ∀ i ins rest, g i (ins :: rest) =
      ((match ins with
        | .jump oc od of => f i oc od of
        | _ => true) && g (i + 1) rest)) :
    ∀ i l, g i l = (jumpsFrom i l).all fun j ↦ f j.1 j.2.1 j.2.2.1 j.2.2.2
  | i, [] => hnil i
  | i, ins :: rest => by
    rw [hcons, scan_eq f g hnil hcons (i + 1) rest]
    cases ins <;> simp [jumpsFrom]

private theorem jumpsFrom_ge : ∀ (i : ℕ) (l : List OffsetInstruction), ∀ j ∈ jumpsFrom i l, i ≤ j.1
  | _, [] => by simp [jumpsFrom]
  | i, ins :: rest => by
    have ih := fun j hj ↦ Nat.le_of_succ_le (jumpsFrom_ge (i + 1) rest j hj)
    cases ins <;> simp only [jumpsFrom, List.forall_mem_cons] <;> first | exact ih | exact ⟨le_rfl, ih⟩

private theorem jumpAt_succ {js : List (ℕ × ℕ × ℕ × ℕ)} {a : ℕ} (h : ∀ j ∈ js, a + 1 ≤ j.1) :
    jumpAt js a = jumpAt js (a + 1) := by
  cases js with
  | nil => rfl
  | cons j js =>
    have := h j List.mem_cons_self
    simp [jumpAt, Nat.ble_eq, show a ≤ j.1 by omega, this]

private theorem nextJ_succ {js : List (ℕ × ℕ × ℕ × ℕ)} {len a : ℕ} (h : ∀ j ∈ js, a + 1 ≤ j.1)
    (hl : a + 1 ≤ len) : nextJ js len a = nextJ js len (a + 1) := by
  unfold nextJ
  rw [jumpAt_succ h]
  split <;> omega

private theorem nextJ_spec : ∀ (l : List OffsetInstruction) (i d : ℕ),
    i + d + (l.drop d).findIdx OffsetInstruction.isJump = nextJ (jumpsFrom i l) (i + l.length) (i + d) ∧
      l[d + (l.drop d).findIdx OffsetInstruction.isJump]? = (jumpAt (jumpsFrom i l) (i + d)).map jumpIns
  | [], i, d => by simp [jumpsFrom, nextJ, jumpAt]
  | ins :: rest, i, d + 1 => by
    obtain ⟨h1, h2⟩ := nextJ_spec rest (i + 1) d
    have hb : Nat.ble (i + 1 + d) i = false :=
      Bool.eq_false_iff.mpr fun h ↦ absurd (Nat.le_of_ble_eq_true h) (by omega)
    have hskip : jumpAt (jumpsFrom i (ins :: rest)) (i + 1 + d) = jumpAt (jumpsFrom (i + 1) rest) (i + 1 + d) := by
      cases ins <;> simp [jumpsFrom, jumpAt, hb]
    rw [show i + (d + 1) = i + 1 + d by omega, List.drop_succ_cons, List.length_cons,
      show i + (rest.length + 1) = i + 1 + rest.length by omega]
    refine ⟨?_, ?_⟩
    · unfold nextJ at h1 ⊢
      rw [hskip, ← h1]
    · rw [hskip, show d + 1 + (rest.drop d).findIdx OffsetInstruction.isJump =
        (d + (rest.drop d).findIdx OffsetInstruction.isJump) + 1 by omega, List.getElem?_cons_succ]
      exact h2
  | ins :: rest, i, 0 => by
    obtain ⟨h1, h2⟩ := nextJ_spec rest (i + 1) 0
    simp only [Nat.add_zero, List.drop_zero, Nat.zero_add] at h1 h2 ⊢
    by_cases hj : ins.isJump = true
    · obtain ⟨oc, od, of, rfl⟩ : ∃ oc od of, ins = .jump oc od of := by
        cases ins <;> first | exact ⟨_, _, _, rfl⟩ | simp [OffsetInstruction.isJump] at hj
      simp [jumpsFrom, nextJ, jumpAt, jumpIns, List.findIdx_cons, OffsetInstruction.isJump]
    · have hjs : jumpsFrom i (ins :: rest) = jumpsFrom (i + 1) rest := by
        cases ins <;> first | rfl | simp [OffsetInstruction.isJump] at hj
      have hge := jumpsFrom_ge (i + 1) rest
      simp only [List.findIdx_cons, hj, Bool.false_eq_true, ↓reduceIte, hjs, List.length_cons]
      refine ⟨?_, ?_⟩
      · rw [nextJ_succ hge (by omega), show i + (rest.length + 1) = i + 1 + rest.length by omega, ← h1]
        omega
      · rw [jumpAt_succ hge, List.getElem?_cons_succ, h2]

private theorem nextJump_eq_nextJ (code : List OffsetInstruction) :
    nextJump code = nextJ (jumpsFrom 0 code) code.length :=
  funext fun a ↦ by simpa only [nextJump, Nat.zero_add] using (nextJ_spec code 0 a).1

private theorem frameOk_eq_frameOkJ (code : List OffsetInstruction) (a : ℕ) (h : Prover.Exec.Hint) :
    frameOk X code a h = frameOkJ X (jumpsFrom 0 code) a h := by
  have hj : code[nextJump code a]? = (jumpAt (jumpsFrom 0 code) a).map jumpIns := by
    simpa only [nextJump, Nat.zero_add] using (nextJ_spec code 0 a).2
  unfold frameOk frameOkJ
  rw [hj]
  rcases jumpAt (jumpsFrom 0 code) a with _ | ⟨_, oc, od, q⟩ <;> cases allocPtr h <;> rfl

private theorem blt_dec (a b : ℕ) : Nat.blt a b = decide (a < b) :=
  Bool.eq_iff_iff.mpr (by simp [Nat.blt_eq])

private theorem ble_dec (a b : ℕ) : Nat.ble a b = decide (a ≤ b) :=
  Bool.eq_iff_iff.mpr (by simp [Nat.ble_eq])

/-- `bufsJumps` is a test of each listed jump. -/
theorem bufsJumps_eq (bs : List (ℕ × Prover.Exec.Hint)) (code : List OffsetInstruction) :
    bufsJumps X bs 0 code = (jumpsFrom 0 code).all fun j ↦ bufJumpJ X bs j.1 j.2.1 j.2.2.1 j.2.2.2 :=
  scan_eq _ (bufsJumps X bs) (fun _ ↦ rfl) (fun i ins rest ↦ by cases ins <;> rfl) 0 code

/-- **`curCodeJ` is `curCode`.** -/
theorem curCode_eq_curCodeJ (fs : ℕ) (loop : Bool) (P : BytecodeLevel.Plumb) (code : List OffsetInstruction)
    (d : ℕ × ℕ × List (ℕ × List Prover.Exec.Hint)) : curCode X fs loop P code d = curCodeJ X fs loop P code d := by
  simp only [curCode, curCodeJ, Exec.listSeq_eq, ← nextJump_eq_nextJ]
  have hpend : ∀ (fr : List (ℕ × Prover.Exec.Hint)) off,
      pendIn code fr off = pendJ (fr.map fun q ↦ (nextJump code q.1, q)) off := fun fr off ↦ by
    simp [pendIn, pendJ, ListK.anyK_eq, blt_dec, ble_dec, List.any_map, Function.comp_def]
  have hb : ∀ bs, bufsJumps X bs 0 code = (jumpsFrom 0 code).all fun j ↦ bufJumpJ X bs j.1 j.2.1 j.2.2.1 j.2.2.2 :=
    fun bs ↦ bufsJumps_eq bs code
  have hs : ∀ fr, sitesOk X code fr 0 code = (jumpsFrom 0 code).all fun j ↦
      siteJ X (fr.map fun q ↦ (nextJump code q.1, q)) j.1 j.2.2.2 := fun fr ↦
    scan_eq (fun i _ _ q ↦ siteJ X (fr.map fun q ↦ (nextJump code q.1, q)) i q) (sitesOk X code fr) (fun _ ↦ rfl)
      (fun i ins rest ↦ by
        cases ins <;> simp [sitesOk, siteJ, ble_dec, List.any_map, List.filter_map, Function.comp_def]) 0 code
  have ht : ∀ fr, targetsOk X code fr code = (jumpsFrom 0 code).all fun j ↦
      targetJ X (fr.map fun q ↦ (nextJump code q.1, q)) j.2.2.1 := fun fr ↦
    scan_eq (fun _ _ od _ ↦ targetJ X (fr.map fun q ↦ (nextJump code q.1, q)) od) (fun _ l ↦ targetsOk X code fr l)
      (fun _ ↦ rfl) (fun i ins rest ↦ by
        cases ins with
        | jump oc od of =>
          simp only [targetsOk, targetJ]
          cases X.pcAt od <;> simp [hpend]
        | _ => rfl) 0 code
  rw [hb, hs, ht]
  simp [frameOk_eq_frameOkJ, hpend, List.all_map, Function.comp_def]

/-- **`curBody` from the check over the code's jumps.** -/
theorem curBody_of_fast {P : BytecodeLevel.Plumb} {body : List Stmt} {code : List OffsetInstruction}
    {d : ℕ × ℕ × List (ℕ × List Prover.Exec.Hint)} (h : curBodyJ X P body code d = true) :
    curBody X P body code d = true := by
  rw [← h]
  simp only [curBody, curBodyJ, Exec.listSeq_eq, ← nextJump_eq_nextJ, List.isEmpty_map]
  have hpend : ∀ off, pendIn code ((allocHints d).filter fun q ↦ isFrame X q.2) off =
      pendJ (((allocHints d).filter fun q ↦ isFrame X q.2).map fun q ↦ (nextJump code q.1, q)) off := fun off ↦ by
    simp [pendIn, pendJ, ListK.anyK_eq, blt_dec, ble_dec, List.any_map, Function.comp_def]
  have : armTgtsOk X P code ((allocHints d).filter fun q ↦ isFrame X q.2) =
      armTgtsJ X P (((allocHints d).filter fun q ↦ isFrame X q.2).map fun q ↦ (nextJump code q.1, q)) := by
    funext x n
    simp only [armTgtsOk, armTgtsJ, hpend]
    rfl
  rw [this]

/-- **`allocRest` from the check over the code's jumps.** -/
theorem allocRest_of_fast {fs : ℕ} {loop : Bool} {P : BytecodeLevel.Plumb} {body : List Stmt} {code : List OffsetInstruction}
    {d : ℕ × ℕ × List (ℕ × List Prover.Exec.Hint)} (h : allocRestJ X fs loop P body code d = true) :
    allocRest X fs loop P body code d = true := by
  rwa [allocRest, curCode_eq_curCodeJ]

end


/-! ## The kernel forms are the checks -/

public section

variable {X : AlignCtx}

private theorem ahAt_eq (o : ℕ) (r : List (ℕ × Prover.Exec.Hint)) : ∀ hs : List Prover.Exec.Hint,
    ahAt o hs r = ((hs.map fun h ↦ (o, h)).filter fun q ↦ (allocPtr q.2).isSome) ++ r
  | [] => rfl
  | h :: hs => by
    show ahStep o h (ahAt o hs r) = _
    rw [ahAt_eq o r hs, ahStep]
    rcases hp : allocPtr h with _ | p <;> simp [hp]

theorem allocHintsK_eq (d : ℕ × ℕ × List (ℕ × List Prover.Exec.Hint)) : allocHintsK d = allocHints d := by
  obtain ⟨e, n, l⟩ := d
  simp only [allocHintsK, Exec.natSeq_eq, allocHints, hintsOff]
  induction l with
  | nil => rfl
  | cons p l ih =>
    show ahPc e p _ = _
    rw [ahPc, Exec.natSeq_eq, ahAt_eq, ih, List.flatMap_cons, List.filter_append]
    rfl

theorem addrAllK_eq (fs : ℕ) (loop : Bool) (d : ℕ × ℕ × List (ℕ × List Prover.Exec.Hint)) :
    addrAllK X fs loop d = d.2.2.all fun p ↦ p.2.all (addrOk X fs loop) := by
  simp only [addrAllK, ListK.allK_eq]

private theorem lt_bufEnd {bs : List (ℕ × Prover.Exec.Hint)} {i : ℕ} (h : (bs.any fun q ↦ decide (i < q.1)) = true) :
    i < bufEnd bs := by
  induction bs with
  | nil => simp at h
  | cons q bs ih =>
    show i < max q.1 (bufEnd bs)
    simp only [List.any_cons, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with h | h
    · exact Nat.lt_of_lt_of_le h (Nat.le_max_left _ _)
    · exact Nat.lt_of_lt_of_le (ih h) (Nat.le_max_right _ _)

private theorem bufsJumps_past (bs : List (ℕ × Prover.Exec.Hint)) :
    ∀ (l : List OffsetInstruction) (i : ℕ), bufEnd bs ≤ i → bufsJumps X bs i l = true
  | [], _, _ => rfl
  | ins :: rest, i, h => by
    have hn : (bs.any fun q ↦ decide (i < q.1)) = false :=
      Bool.eq_false_iff.mpr fun h' ↦ absurd (lt_bufEnd h') (Nat.not_lt.mpr h)
    simp only [bufsJumps, bufsJumps_past bs rest (i + 1) (by omega), Bool.and_true]
    cases ins <;> simp [hn]

private theorem bufsJumps_of_K (bs : List (ℕ × Prover.Exec.Hint)) :
    ∀ (l : List OffsetInstruction) (i : ℕ), bufsJumpsK X bs (bufEnd bs) l i = true → bufsJumps X bs i l = true
  | [], _, _ => rfl
  | ins :: rest, i, h => by
    change (Nat.ble (bufEnd bs) i || (bufIns X bs i ins && bufsJumpsK X bs (bufEnd bs) rest (Nat.succ i))) = true at h
    cases hb : Nat.ble (bufEnd bs) i
    · rw [hb, Bool.false_or, Bool.and_eq_true] at h
      simp only [bufsJumps, Bool.and_eq_true]
      exact ⟨by cases ins <;> exact h.1, bufsJumps_of_K bs rest (i + 1) h.2⟩
    · exact bufsJumps_past bs _ _ (Nat.le_of_ble_eq_true hb)

theorem jumpsK_eq : ∀ (code : List OffsetInstruction) (i : ℕ), jumpsK code i = jumpsFrom i code
  | [], _ => rfl
  | ins :: rest, i => by
    show jumpStep ins (jumpsK rest) i = _
    cases ins <;> simp only [jumpStep, Exec.natSeq_eq, jumpsK_eq rest, jumpsFrom]

theorem topAllocsK_eq : ∀ ss : List Stmt, topAllocsK ss = topAllocs ss
  | [] => rfl
  | s :: ss => by
    show topStmtK s (topAllocsK ss) = _
    rw [topAllocsK_eq ss]
    cases s with
    | atom a =>
      cases a with
      | hint h => cases h <;> rfl
      | _ => rfl
    | _ => rfl

/-- `pendJ` reads the bits of `pendMask`. -/
theorem pendJ_eq_mask : ∀ (frJ : List (ℕ × ℕ × Prover.Exec.Hint)) (off : ℕ), pendJ frJ off = (pendMask frJ).testBit off
  | [], _ => by simp [pendJ, pendMask, ListK.anyK_eq]
  | r :: frJ, off => by
    have ih := pendJ_eq_mask frJ off
    simp only [pendJ, ListK.anyK_eq] at ih
    simp only [pendJ, ListK.anyK_eq, List.any_cons, ih, pendMask, List.foldr_cons, Nat.testBit_or,
      Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one, Bool.or_comm]
    congr 1
    simp only [blt_dec, ble_dec, ← Bool.decide_and, decide_eq_decide]
    omega

private theorem jumpMasks_spec (i : ℕ) : ∀ frJ : List (ℕ × ℕ × Prover.Exec.Hint),
    (jumpMasks frJ).1.testBit i = decide (1 ≤ (frJ.filter fun r ↦ Nat.beq r.1 i).length) ∧
      (jumpMasks frJ).2.testBit i = decide (2 ≤ (frJ.filter fun r ↦ Nat.beq r.1 i).length)
  | [] => by simp [jumpMasks]
  | r :: frJ => by
    have ih := jumpMasks_spec i frJ
    show (jmStep r (jumpMasks frJ)).1.testBit i = _ ∧ (jmStep r (jumpMasks frJ)).2.testBit i = _
    generalize jumpMasks frJ = m at ih
    obtain ⟨s, d⟩ := m
    simp only [jmStep, Exec.natSeq_eq, Nat.testBit_or, Nat.testBit_and, Nat.testBit_two_pow, ih.1, ih.2,
      List.filter_cons]
    by_cases h : r.1 = i
    · simp [h]; omega
    · simp [h]

theorem frAt_eq (i q : ℕ) : frAt i q = fun r ↦ allocPtr r.2.2 == some q && Nat.beq r.1 i := by
  funext r
  unfold frAt
  cases Nat.beq r.1 i
  · simp
  · rcases allocPtr r.2.2 with _ | a
    · rfl
    · show Nat.beq q a = (some a == some q && true)
      cases h : Nat.beq q a
      · rw [Bool.and_true]
        exact (beq_eq_false_iff_ne.mpr (Ne.symm (Nat.ne_of_beq_eq_false h))).symm
      · rw [Nat.eq_of_beq_eq_true h]
        simp

theorem siteM_eq (frJ : List (ℕ × ℕ × Prover.Exec.Hint)) : siteM X frJ (jumpMasks frJ).2 = siteJ X frJ := by
  funext i q
  simp only [siteM, siteJ, (jumpMasks_spec i frJ).2, ble_dec, frAt_eq]
  congr 1
  by_cases h : 2 ≤ (frJ.filter fun r ↦ Nat.beq r.1 i).length <;> simp [h] <;> omega

theorem targetM_eq (frJ : List (ℕ × ℕ × Prover.Exec.Hint)) : targetM X (pendMask frJ) = targetJ X frJ := by
  funext od
  simp only [targetM, targetJ, pendJ_eq_mask]

/-- **`allocRest` from its kernel form.** -/
theorem allocRest_of_K {fs : ℕ} {loop : Bool} {P : BytecodeLevel.Plumb} {body : List Stmt} {code : List OffsetInstruction}
    {d : ℕ × ℕ × List (ℕ × List Prover.Exec.Hint)} (h : allocRestK X fs loop P body code d = true) :
    allocRest X fs loop P body code d = true := by
  apply allocRest_of_fast
  simp only [allocRestK, frCodeK, Exec.listSeq_eq, Exec.natSeq_eq, siteM_eq, targetM_eq, ← pendJ_eq_mask,
    allocHintsK_eq, addrAllK_eq, topAllocsK_eq, jumpsK_eq, Bool.and_eq_true] at h
  obtain ⟨ha, ⟨⟨⟨hp, hbk⟩, hf⟩, hfr⟩⟩ := h
  have hb := bufsJumps_of_K _ code 0 hbk
  rw [bufsJumps_eq] at hb
  simp only [allocRestJ, curCodeJ, Exec.listSeq_eq, Bool.and_eq_true]
  exact ⟨hp, ha, ⟨⟨⟨hb, hf⟩, hfr.1.1⟩, hfr.1.2⟩, hfr.2⟩

/-- `allocAtomK` is `allocAtom`. -/
theorem allocAtomK_eq (a : Atom) : allocAtomK a = allocAtom a := by
  cases a <;> try rfl
  rename_i h
  cases h <;> rfl

mutual
private theorem noAllocS_eq : ∀ s : Stmt, noAllocS s = Stmt.noAlloc s
  | .atom a => by
    show Bool.rec (motive := fun _ ↦ Bool) true false (allocAtomK a) = !allocAtom a
    rw [allocAtomK_eq]
    cases allocAtom a <;> rfl
  | .ite c z n => by
    show Bool.rec (motive := fun _ ↦ Bool) false (noAllocLS n) (noAllocLS z) = _
    rw [noAllocL_eq z, noAllocL_eq n]
    simp only [Stmt.noAlloc]
    cases Stmt.noAllocList z <;> rfl
  | .match_ x arms => by
    show noAllocAS arms = _
    rw [noAllocA_eq arms]
    simp only [Stmt.noAlloc]
  | .call .. | .callIf .. | .dispatch .. | .ret _ => by simp only [Stmt.noAlloc]; rfl

private theorem noAllocL_eq : ∀ ss : List Stmt, noAllocLS ss = Stmt.noAllocList ss
  | [] => rfl
  | s :: ss => by
    show Bool.rec (motive := fun _ ↦ Bool) false (noAllocLS ss) (noAllocS s) = _
    rw [noAllocS_eq s, noAllocL_eq ss]
    simp only [Stmt.noAllocList]
    cases Stmt.noAlloc s <;> rfl

private theorem noAllocA_eq : ∀ as : List (List Stmt), noAllocAS as = Stmt.noAllocArms as
  | [] => rfl
  | a :: as => by
    show Bool.rec (motive := fun _ ↦ Bool) false (noAllocAS as) (noAllocLS a) = _
    rw [noAllocL_eq a, noAllocA_eq as]
    simp only [Stmt.noAllocArms]
    cases Stmt.noAllocList a <;> rfl
end

mutual
private theorem retFreeS_eq : ∀ s : Stmt, retFreeS s = Stmt.retFree s
  | .ite c z n => by
    show Bool.rec (motive := fun _ ↦ Bool) false (retFreeLS n) (retFreeLS z) = _
    rw [retFreeL_eq z, retFreeL_eq n]
    simp only [Stmt.retFree]
    cases Stmt.retFreeList z <;> rfl
  | .match_ x arms => by
    show retFreeAS arms = _
    rw [retFreeA_eq arms]
    simp only [Stmt.retFree]
  | .atom _ | .call .. | .callIf .. | .dispatch .. | .ret _ => by simp only [Stmt.retFree]; rfl

private theorem retFreeL_eq : ∀ ss : List Stmt, retFreeLS ss = Stmt.retFreeList ss
  | [] => rfl
  | s :: ss => by
    show Bool.rec (motive := fun _ ↦ Bool) false (retFreeLS ss) (retFreeS s) = _
    rw [retFreeS_eq s, retFreeL_eq ss]
    simp only [Stmt.retFreeList]
    cases Stmt.retFree s <;> rfl

private theorem retFreeA_eq : ∀ as : List (List Stmt), retFreeAS as = Stmt.retFreeArms as
  | [] => rfl
  | a :: as => by
    show Bool.rec (motive := fun _ ↦ Bool) false (retFreeAS as) (retFreeLS a) = _
    rw [retFreeL_eq a, retFreeA_eq as]
    simp only [Stmt.retFreeArms]
    cases Stmt.retFreeList a <;> rfl
end

private theorem shapeStep_ne {s : Stmt} (h : ∀ a, s ≠ .atom a) (r : List Stmt → Bool) (p : List Stmt) :
    shapeStep s r p = (Stmt.noAlloc s && r (s :: p)) := by
  rw [← noAllocS_eq]
  cases s <;> first | rfl | exact absurd rfl (h _)

private theorem allocShape_ne {s : Stmt} (h : ∀ a, s ≠ .atom a) (ss : List Stmt) :
    allocShape (s :: ss) = (Stmt.noAlloc s && ((topAllocs ss).isEmpty || Stmt.retFree s) && allocShape ss) := by
  cases s <;> first | rfl | exact absurd rfl (h _)

private theorem topAllocs_ne {s : Stmt} (h : ∀ a, s ≠ .atom a) (ss : List Stmt) : topAllocs (s :: ss) = topAllocs ss := by
  cases s <;> first | rfl | exact absurd rfl (h _)

/-- `allocShapeK`'s walk, the statements `p` pending: `allocShape`, and those free of `ret` when an allocation atom
follows at the top level. -/
private theorem shapeWalk_eq : ∀ (ss p : List Stmt),
    shapeWalk ss p = (allocShape ss && (p.all Stmt.retFree || (topAllocs ss).isEmpty))
  | [], p => by simp [shapeWalk, allocShape, topAllocs]
  | s :: ss, p => by
    show shapeStep s (shapeWalk ss) p = _
    have hw : ∀ p', shapeWalk ss p' = (allocShape ss && (p'.all Stmt.retFree || (topAllocs ss).isEmpty)) :=
      shapeWalk_eq ss
    generalize shapeWalk ss = w at hw
    have hr : ListK.allK p retFreeS = p.all Stmt.retFree := by
      rw [ListK.allK_eq]; congr 1; funext s; exact retFreeS_eq s
    by_cases ha : ∃ a, s = .atom a
    · obtain ⟨a, rfl⟩ := ha
      simp only [shapeStep, allocAtomK_eq, hw, hr, allocShape]
      cases a with
      | hint h => cases h <;> simp [allocAtom, coreFlow, topAllocs, Bool.and_comm]
      | _ => simp [allocAtom, topAllocs]
    · have h : ∀ a, s ≠ .atom a := fun a e ↦ ha ⟨a, e⟩
      rw [shapeStep_ne h, allocShape_ne h, topAllocs_ne h, hw, List.all_cons]
      cases Stmt.noAlloc s <;> cases Stmt.retFree s <;> cases p.all Stmt.retFree <;> cases allocShape ss <;>
        cases (topAllocs ss).isEmpty <;> rfl

/-- **`allocShape` from its kernel form.** -/
theorem allocShape_of_K {ss : List Stmt} (h : allocShapeK ss = true) : allocShape ss = true := by
  rw [allocShapeK, shapeWalk_eq] at h
  simpa using h

mutual
private theorem cntS_of_noAlloc : ∀ s : Stmt, Stmt.noAlloc s = true → cntS s = 0
  | .atom a, h => by
    change (bif allocAtom a then 1 else 0) = 0
    simp only [Stmt.noAlloc, Bool.not_eq_true'] at h
    rw [h]
    rfl
  | .ite c z n, h => by
    change cntL z + cntL n = 0
    simp only [Stmt.noAlloc, Bool.and_eq_true] at h
    rw [cntL_of_noAlloc z h.1, cntL_of_noAlloc n h.2]
  | .match_ x arms, h => cntA_of_noAlloc arms (by simpa only [Stmt.noAlloc] using h)
  | .call .., _ | .callIf .., _ | .dispatch .., _ | .ret _, _ => rfl

private theorem cntL_of_noAlloc : ∀ ss : List Stmt, Stmt.noAllocList ss = true → cntL ss = 0
  | [], _ => rfl
  | s :: ss, h => by
    change cntS s + cntL ss = 0
    simp only [Stmt.noAllocList, Bool.and_eq_true] at h
    rw [cntS_of_noAlloc s h.1, cntL_of_noAlloc ss h.2]

private theorem cntA_of_noAlloc : ∀ as : List (List Stmt), Stmt.noAllocArms as = true → cntA as = 0
  | [], _ => rfl
  | a :: as, h => by
    change cntL a + cntA as = 0
    simp only [Stmt.noAllocArms, Bool.and_eq_true] at h
    rw [cntL_of_noAlloc a h.1, cntA_of_noAlloc as h.2]
end

/-- The allocation atoms of a block passing `allocShape` are its top-level ones. -/
theorem cntL_of_shape : ∀ ss : List Stmt, allocShape ss = true → cntL ss = (topAllocs ss).length
  | [], _ => rfl
  | s :: ss, h => by
    change cntS s + cntL ss = _
    cases s with
    | atom a =>
      simp only [allocShape] at h
      change (bif allocAtom a then 1 else 0) + cntL ss = _
      rw [cntL_of_shape ss h]
      cases a with
      | hint hh => cases hh <;> simp [allocAtom, coreFlow, topAllocs] <;> omega
      | _ => simp [allocAtom, topAllocs]
    | _ =>
      simp only [allocShape, Bool.and_eq_true] at h
      rw [cntS_of_noAlloc _ h.1.1, cntL_of_shape ss h.2, Nat.zero_add]
      rfl

theorem pairsA_length {fs : ℕ} : ∀ (as : List Core.Hint) (bs : List Prover.Exec.Hint), pairsA X fs as bs = true →
    as.length = bs.length
  | [], [], _ => rfl
  | a :: as, b :: bs, h => by
    simp only [pairsA, Bool.and_eq_true] at h
    simp [pairsA_length as bs h.2]
  | [], _ :: _, h => by simp [pairsA] at h
  | _ :: _, [], h => by simp [pairsA] at h

/-- **`curBody` from its kernel form**, the count of allocation atoms from `allocShape` and `allocRest`. -/
theorem curBody_of_K {fs : ℕ} {loop : Bool} {P : BytecodeLevel.Plumb} {body : List Stmt} {code : List OffsetInstruction}
    {d : ℕ × ℕ × List (ℕ × List Prover.Exec.Hint)} (hs : allocShape body = true)
    (hr : allocRest X fs loop P body code d = true) (h : curBodyK X P body code d = true) :
    curBody X P body code d = true := by
  apply curBody_of_fast
  have hc : cntL body ≤ ((allocHints d).filter fun q ↦ isBuf X q.2).length := by
    rw [allocRest, Bool.and_eq_true] at hr
    rw [cntL_of_shape body hs, pairsA_length _ _ hr.1, List.length_map]
  simp only [curBodyK, curBodyJ, Exec.listSeq_eq, allocHintsK_eq, jumpsK_eq] at h ⊢
  rw [h, Bool.and_true]
  exact decide_eq_true hc

end

end LeanVM.Guest.Bridge
