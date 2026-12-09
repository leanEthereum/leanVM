/-
  LeanVM.Guest.CoreMode.PairPinDefs

  The pairing pass with each hinted value's hint pinned to its `KECCAK` (`pairGoP`): at an offset whose instruction
  is a `KECCAK` taking a hinted value, the last flow atom its hints consume is followed by such a `KECCAK` atom.
-/

module

public import LeanVM.Guest.CoreMode.PairSlice
public import LeanVM.Guest.Bridge.AlignSpec

/-!
# The pinned pairing pass

`pinPos pos n`: the position `pos` is atoms whose `n`-th flow atom a `KECCAK` atom taking a hinted value follows
at once. `pinStep P ins st o`: an instruction other than a `KECCAK` whose pc's last hint is a hinted value's, or
one at a position `o` recorded pinned after the flow hints at its pc (`flowN`). `pairGoP` is the pairing's pass (`pairGoK`, step by
step `stepK`) failing at a step that is not; `winPinHS` its window over slices (`winOkHS`), `ChainPHS` a chain of
them (`ChainHS`). `PairPin.lean` proves what they give.
-/

namespace LeanVM.Guest.CoreMode

open LeanVM.Guest.Bridge
open LeanVM.Guest.Core (Stmt Atom)
open LeanVM.Guest.Exec (Trie)

@[expose] public section

/-- The flow hints among `hs`, counted. -/
def flowN (hs : List Prover.Exec.Hint) : ℕ := (hs.filter isaFlowHint).length

/-- **A position pinned after `n` flow atoms**: atoms, the `n`-th flow atom among them followed at once by a
`KECCAK` atom taking a hinted value. -/
def pinPos : List Stmt → ℕ → Bool
  | .atom a :: rest, n =>
    bif flowAtom a then
      (bif Nat.beq n 1 then
        (match rest with
          | .atom κ :: _ => freeKAtom κ
          | _ => false)
      else pinPos rest (n - 1))
    else pinPos rest n
  | _, _ => false

/-- **The pin at a step**: an instruction other than a `KECCAK` whose pc's last hint is a hinted value's, or one at
a position `o` recorded pinned after the flow hints at its pc. -/
def pinStep (P : PairCtx) (ins : OffsetInstruction) (st : St) (o : Option (ℕ × Zip)) : Bool :=
  !isKeccak ins || !lastKf (hintsAt (Nat.add P.X.entry st.i) st.hs).1 ||
    match o with
    | some e => pinPos e.2.pos (flowN (hintsAt (Nat.add P.X.entry st.i) st.hs).1)
    | none => true

/-- One offset of the pinned pass: the pass's step, failing where it is not pinned. -/
noncomputable def goP (P : PairCtx) (ins : OffsetInstruction) (r : St → List (ℕ × Zip) → Option (St × List (ℕ × Zip)))
    (st : St) (acc : List (ℕ × Zip)) : Option (St × List (ℕ × Zip)) :=
  Option.rec (motive := fun _ ↦ Option (St × List (ℕ × Zip))) none
    (fun p ↦ Prod.rec (motive := fun _ ↦ Option (St × List (ℕ × Zip)))
      (fun st' o ↦ Bool.rec none (r st' (Option.rec (motive := fun _ ↦ List (ℕ × Zip)) acc (fun x ↦ x :: acc) o))
        (pinStep P ins st o)) p) (stepK P ins st)

/-- **The pinned pass**: the pairing's pass (`pairGoK`), each step pinned (`pinStep`). -/
noncomputable def pairGoP (P : PairCtx) (code : List OffsetInstruction) :
    St → List (ℕ × Zip) → Option (St × List (ℕ × Zip)) :=
  List.rec (motive := fun _ ↦ St → List (ℕ × Zip) → Option (St × List (ℕ × Zip))) (fun st acc ↦ some (st, acc))
    (fun ins _ r ↦ goP P ins r) code

/-- **A window of the pinned pass over a slice** (`winOkHS`, by `pairGoP`). -/
noncomputable def winPinHS (X : AlignCtx) (H : HCert) (O S OT ST : Trie Unit) (body : List Stmt)
    (C : List (List OffsetInstruction)) (A : List (List (ℕ × List Prover.Exec.Hint))) (a b ha hb : PCut)
    (Ka Kb : KSt) : Bool :=
  sliceOkK C a b && sliceOkK A ha hb && (PairCtx.ofH X H O S OT ST).seq fun P ↦
    (pairGoP P (sliceK C a b) (stOfK body (sliceK A ha hb) Ka) []).any fun p ↦
      p.1.hs.isEmpty && kstEqK (keyOfSt p.1) Kb

/-- **A chain of windows of the pinned pass** (`ChainHS`, by `winPinHS`). -/
def ChainPHS (X : AlignCtx) (H : HCert) (O S OT ST : Trie Unit) (body : List Stmt) (C : List (List OffsetInstruction))
    (A : List (List (ℕ × List Prover.Exec.Hint))) : PCut × PCut × KSt → List (PCut × PCut × KSt) → Prop
  | (c, h, K), [] => chainEndS C A c h K = true
  | (c, h, K), (c', h', K') :: ks =>
    winPinHS X H O S OT ST body C A c c' h h' K K' = true ∧ ChainPHS X H O S OT ST body C A (c', h', K') ks

end

end LeanVM.Guest.CoreMode
