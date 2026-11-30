/-
  Guest.BytecodeLevel.CompletenessCerts.Seg

  The segments against the code: each runs straight through justified instructions to its exit,
  a jump whose cells say where it goes.
-/

module

public import Guest.BytecodeLevel.CompletenessCerts.Skel

/-!
# The segments against the code

The skeleton follows the segments (`Local.SegRec`) by their records; `segOk` streams the code, its
lanes and the segments together (both in code order) and checks each record against the code:

* every offset in `[start, stop)` has a rule (tag `≠ 0`, so `pcOk` justified it), its lane's block
  (`bid`) the segment's, and is no `JUMP` but one whose condition cell holds `0` (an
  `assert_in_k`, which falls through);
* a segment's counts are its instructions', the exit's `JUMP` included; each segment starts at or
  after the offset past the previous one's exit, at most at its own stop;
* a fall ends where the next segment starts, at its target; every other exit is the `JUMP` at
  `stop` (with a rule), whose cells say where it goes: `oc` holds a word other than `0` (or is the
  branch's condition cell), `od` holds `g^(entry + t)` (a goto or branch to `t`), a callee's entry,
  or is the target cell of a table read, a dispatch or a return (`0`), `of` holds `fp` (the fixed
  cell `fp·g^0`), or is a call's callee frame cell, the header's cell `1`, or a self cell of the
  next frame (a loop's tail call);
* the control statements whose code ends a segment (all but chained `match`es) come in the order
  of their exits, each at its anchor, and none is left at the end; a chained `match`'s arms end in a
  table jump through their block's chained read's target cell, a segment whose `sUsed` is clear,
  where a `match`'s own table jump sets it.

A cell's word is known from a `SET` into it earlier in the segment (`ev`, the segment's `SET`s,
each justified by its lane) or from a fixed constant cell (`stat`).
-/

namespace LeanVM.Guest.BytecodeLevel.CompletenessCerts

open LeanVM.Guest LeanVM.Guest.Exec LeanVM.Guest.Packed

@[expose] public section

/-- Cell `o`'s word `+ 1` (`0`: unknown): a `SET` of the segment `ev` (`(cell, word + 1)`, the
latest first), or a fixed constant. -/
noncomputable def kOf (D : CD) (ev : List (ℕ × ℕ)) (o : ℕ) : ℕ :=
  List.rec (motive := fun _ ↦ ℕ)
    (let s := statC D o; bif Nat.beq (Nat.land s 3) 2 then Nat.add (Nat.shiftRight s 2) 1 else 0)
    (fun p _ r ↦ bif Nat.beq p.1 o then p.2 else r) ev

/-- Cell `o` holds `g^e`. -/
noncomputable def gw (D : CD) (P : PowTree) (ev : List (ℕ × ℕ)) (o e : ℕ) : Bool :=
  let w := kOf D ev o
  !Nat.beq w 0 && Nat.blt (Nat.sub w 1) (Nat.pow 2 64) && gpEq P (Nat.sub w 1) e

/-- Cell `o` holds a word other than `0` (of one limb, so that it names one). -/
noncomputable def nz (D : CD) (ev : List (ℕ × ℕ)) (o : ℕ) : Bool :=
  let k := kOf D ev o
  Nat.blt 1 k && Nat.ble k (Nat.pow 2 64)

/-- Cell `o` holds `fp`: the fixed cell `fp·g^0`, or in `main` (at `fp = 0`) a cell holding `1`. -/
noncomputable def fpc (D : CD) (ev : List (ℕ × ℕ)) (o : ℕ) : Bool :=
  Nat.beq (statC D o) 1 || (D.main && Nat.beq (kOf D ev o) 2)

/-- **The exit of segment `x` by the `JUMP` `oc od of`**, against the control statement `r` (or,
a chained arm's table jump, `sUsed` clear, its block's chained read), the segment's `SET`s `ev`:
whether it is `r`'s (the control statement cursor moves on). -/
noncomputable def exitOk (D : CD) (P : PowTree) (fs : ℕ) (ev : List (ℕ × ℕ)) (x r oc od of : ℕ) : Option Bool :=
  natSeq (sExit x) fun k ↦
  natSeq (cKind r) fun kr ↦
  boolSeq (Nat.beq (bits r 20 20) (sStop x)) fun at_ ↦
  bif Nat.beq k Local.exGoto then
    (bif nz D ev oc && gw D P ev od (Nat.add D.entry (sTgt x)) && fpc D ev of then some false else none)
  else bif Nat.beq k Local.exBr then
    (bif at_ && Nat.beq kr ctlIte && Nat.beq oc (cSel r) && gw D P ev od (Nat.add D.entry (sTgt x)) && fpc D ev of then
      some true else none)
  else bif Nat.beq k Local.exCall then
    (bif at_ && ((Nat.beq kr ctlCall && nz D ev oc) || (Nat.beq kr ctlCallIf && Nat.beq oc (cSel r))) &&
        gw D P ev od (cTgt r) && Nat.beq of (cQ r) then some true else none)
  else bif Nat.beq k Local.exTCall then
    (bif at_ && Nat.beq kr ctlDispatch && nz D ev oc && Nat.beq od (cTgt r) && Nat.beq of (cQ r) then some true else none)
  else bif Nat.beq k Local.exTbl then
    (bif Nat.beq (sUsed x) 0 then
      let c := gv wChain D.chain (sBlk x)
      bif !Nat.beq c 0 && nz D ev oc && Nat.beq od (bits c 0 16) && fpc D ev of then some false else none
     else
      bif at_ && Nat.beq kr ctlMatch && nz D ev oc && Nat.beq od (cTgt r) && fpc D ev of then some true else none)
  else bif Nat.beq k Local.exRet then
    (bif at_ && Nat.beq kr ctlRet && !D.main && nz D ev oc && Nat.beq od 0 && Nat.beq of 1 then some true else none)
  else bif Nat.beq k Local.exFinal then
    (bif at_ && Nat.beq kr ctlRet && D.main && nz D ev oc && gw D P ev od 524287 && Nat.beq (kOf D ev of) 2 then
      some true else none)
  else bif Nat.beq k Local.exTail then
    (bif at_ && Nat.beq kr ctlTail && Nat.beq oc (cSel r) && gw D P ev od D.entry && Nat.ble fs of &&
        Nat.beq (nxC D (Nat.sub of fs)) 3 then some true else none)
  else none

/-- The control statement record at or after `ci` whose code ends a segment (not a chained
`match`), and its index. -/
noncomputable def ctlNext (D : CD) (fuel ci : ℕ) : ℕ × ℕ :=
  Nat.rec (motive := fun _ ↦ ℕ → ℕ × ℕ) (fun ci ↦ (ci, 0))
    (fun _ r ci ↦
      let x := gv Local.ctlW D.T.ctls ci
      bif Nat.beq (cKind x) ctlChained then r (Nat.add ci 1) else (ci, x)) fuel ci

/-- An instruction's opcode in `Opcode`'s order, as a count of one in its `20`-bit field. -/
def opOne : OffsetInstruction → ℕ
  | .xor .. => 1
  | .mul .. => Nat.pow 2 20
  | .set .. => Nat.pow 2 40
  | .deref .. => Nat.pow 2 60
  | .jump .. => Nat.pow 2 80
  | .keccak .. => Nat.pow 2 100

/-- A `SET`'s cell and word `+ 1`, added to `ev`. -/
def evAdd (ev : List (ℕ × ℕ)) : OffsetInstruction → List (ℕ × ℕ)
  | .set o k0 k1 => (o, Nat.add (Nat.add k0 (Nat.mul (Nat.pow 2 64) k1)) 1) :: ev
  | _ => ev

/-- A `JUMP` whose condition cell holds `0` (it falls through: an `assert_in_k`). -/
noncomputable def zc (D : CD) (ev : List (ℕ × ℕ)) : OffsetInstruction → Bool
  | .jump oc _ _ => Nat.beq (kOf D ev oc) 1
  | _ => false

/-- A `JUMP`. -/
def isJ : OffsetInstruction → Bool
  | .jump .. => true
  | _ => false

/-- The walk's state between offsets: the current segment `si` (its record `x`), its counts so
far `acc`, its `SET`s `ev`, the control statement cursor `ci`, the block of the segment's last
offset passed `lb + 1` (`0`: none). -/
structure SgSt where
  si : ℕ
  x : ℕ
  acc : ℕ
  ev : List (ℕ × ℕ)
  ci : ℕ
  lb : ℕ

/-- Segment `si + 1` comes next, starting at or after offset `p`: the current one ended with counts
`acc` and last block `lb + 1`; `none` if they are not its record's. -/
noncomputable def nextSeg (D : CD) (st : SgSt) (p acc lb ci : ℕ) : Option SgSt :=
  bif Nat.beq (bits st.x 80 120) acc && (Nat.beq lb 0 || Nat.beq (Nat.sub lb 1) (sBlk st.x)) then
    natSeq (Nat.add st.si 1) fun si ↦ let x := segR D si; natSeq ci fun ci ↦
    bif !Nat.blt si D.T.nseg || Nat.ble p (sStart x) then some ⟨si, x, 0, [], ci, 0⟩ else none
  else none

/-- Falls ending at `pc` end (`n` at most): each at its target, where the next segment starts. -/
noncomputable def falls (D : CD) (pc : ℕ) : ℕ → SgSt → Option SgSt :=
  Nat.rec (motive := fun _ ↦ SgSt → Option SgSt) (fun st ↦ some st)
    (fun _ r st ↦ bif Nat.blt st.si D.T.nseg && Nat.beq (sExit st.x) Local.exFall && Nat.beq (sStop st.x) pc then
        (bif Nat.beq (sTgt st.x) pc && Nat.ble (sStart st.x) pc then
          Local.bindO (nextSeg D st pc st.acc st.lb st.ci) fun st' ↦
          bif Nat.blt st'.si D.T.nseg && !Nat.beq (sStart st'.x) pc then none else r st'
         else none)
      else some st)

/-- **Offset `pc`** (instruction `ins`, lane `l`) against the segments from `st`. -/
noncomputable def segStep (D : CD) (P : PowTree) (fs pc : ℕ) (ins : OffsetInstruction) (l : ℕ) (st : SgSt) :
    Option SgSt :=
  Local.bindO (falls D pc 4 st) fun st ↦
  bif !Nat.blt st.si D.T.nseg || Nat.blt pc (sStart st.x) then some st
  else natSeq (bits l 16 6) fun t ↦
  bif Nat.beq t 0 || Nat.blt (sStop st.x) pc || !Nat.beq (bits l 0 16) (sBlk st.x) then none
  else
  let acc := Nat.add st.acc (opOne ins)
  bif Nat.blt pc (sStop st.x) then
    (bif isJ ins && !zc D st.ev ins then none else
      natSeq (Nat.add (bits l 0 16) 1) fun lb ↦ listSeq' (evAdd st.ev ins) fun ev ↦
      some ⟨st.si, st.x, acc, ev, st.ci, lb⟩)
  else
    OffsetInstruction.rec (motive := fun _ ↦ Option SgSt) (fun _ _ _ ↦ none) (fun _ _ _ ↦ none) (fun _ _ _ ↦ none)
      (fun _ _ _ _ ↦ none)
      (fun oc od of ↦
        Prod.rec (motive := fun _ ↦ Option SgSt) (fun c1 c2 ↦ natSeq c1 fun c1 ↦
          Option.rec (motive := fun _ ↦ Option SgSt) none
            (fun used ↦ nextSeg D st (Nat.add pc 1) acc (Nat.add (bits l 0 16) 1) (bif used then Nat.add c1 1 else st.ci))
            (exitOk D P fs st.ev st.x c2 oc od of)) (ctlNext D 256 st.ci))
      (fun _ _ _ _ _ _ _ _ _ _ _ ↦ none) ins

/-- The offsets of `code` from `pc`, their lanes (the current chunk `cur` with `k` lanes left, the
chunks `cs`), against the segments from `st`; at the end, `out`. -/
noncomputable def segRun (D : CD) (P : PowTree) (fs : ℕ) (out : ℕ → SgSt → Bool) (code : List OffsetInstruction) :
    ℕ → ℕ → ℕ → List ℕ → SgSt → Bool :=
  List.rec (motive := fun _ ↦ ℕ → ℕ → ℕ → List ℕ → SgSt → Bool) (fun pc _ _ _ st ↦ out pc st)
    (fun ins _ r pc cur k cs st ↦
      bif Nat.beq k 0 then
        List.rec (motive := fun _ ↦ Bool) false
          (fun c cs' _ ↦
            Option.rec (motive := fun _ ↦ Bool) false (fun st ↦ r (Nat.add pc 1) (Nat.shiftRight c 64) 63 cs' st)
              (segStep D P fs pc ins (Nat.land c 18446744073709551615) st)) cs
      else
        Option.rec (motive := fun _ ↦ Bool) false (fun st ↦ r (Nat.add pc 1) (Nat.shiftRight cur 64) (Nat.sub k 1) cs st)
          (segStep D P fs pc ins (Nat.land cur 18446744073709551615) st)) code

/-- The walk's end: every segment read (a last fall ends at the code's end), no control statement
record past the cursor. -/
noncomputable def segEnd (D : CD) (pc : ℕ) (st : SgSt) : Bool :=
  Option.rec (motive := fun _ ↦ Bool) false
    (fun st ↦ !Nat.blt st.si D.T.nseg && ptBelow Local.ctlW D.T.ctls st.ci) (falls D pc 4 st)

/-- The first segment's state. -/
noncomputable def segInit (D : CD) : SgSt := ⟨0, segR D 0, 0, [], 0, 0⟩

/-- **The segments against the code** of function `f`, of frame size `fs`. -/
noncomputable def segOk (D : CD) (P : PowTree) (fs : ℕ) (f : CompiledFunction) : Bool :=
  segRun D P fs (segEnd D) f.chunks.flatten 0 0 0 D.T.pcs (segInit D)

/-- A range's end: the state the next range starts from. -/
def segAt (si acc ci lb : ℕ) (ev : List (ℕ × ℕ)) (_ : ℕ) (st : SgSt) : Bool :=
  Nat.beq st.si si && Nat.beq st.acc acc && Nat.beq st.ci ci && Nat.beq st.lb lb && st.ev == ev

/-- **The segments against the offsets `[a, a + n)`** of a large function (`a` a multiple of
`64`), from the state `(si, acc, ev, ci, lb)` at `a`, to `out`. -/
noncomputable def segRange (D : CD) (P : PowTree) (fs : ℕ) (f : CompiledFunction) (a n si acc ci lb : ℕ)
    (ev : List (ℕ × ℕ)) (out : ℕ → SgSt → Bool) : Bool :=
  segRun D P fs out (codeRange f a n) a 0 0 (D.T.pcs.drop (Nat.div a 64))
    ⟨si, segR D si, acc, ev, ci, lb⟩

end
end LeanVM.Guest.BytecodeLevel.CompletenessCerts
