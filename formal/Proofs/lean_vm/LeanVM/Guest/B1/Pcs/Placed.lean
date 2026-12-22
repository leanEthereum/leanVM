/-
  LeanVM.Guest.B1.Pcs.Placed

  The form of the placed completeness of the leanPCS verifier's functions: a tree of the function's
  shape, popping its hints, exact at every node, within its shape's words.
-/

module

public import LeanVM.Guest.B1.Pcs.InterfaceC
public import LeanVM.Guest.Budget.PcsShape
public import LeanVM.Guest.Memory.GuestWords
public import LeanVM.Guest.Budget.BoundedE
public import LeanVM.Guest.B1.KeccakGkr.FlatGB
public import LeanVM.Guest.Hints
public import LeanVM.Guest.Pcs.Streams
import LeanVM.Protocol.Pcs.Claim

/-!
# Placed completeness of the leanPCS verifier's functions: the form

`verify_lean_pcs_statement`'s completeness (`PcsCompleteW`) is assembled from one placed lemma a
function, all of one form, `PlacedAt f Lin args Out S ps`:

* `S : Budget.Shp` is the function's shape in `Budget/PcsShape.lean`, at the honest numbers: a
  `node` for the functions counted by their trees, a `leaf` or a `loop` for the others;
* `ps : List Pop` are the entries the call pops, in the order of `Spec/Guest/Prover.lean`'s honest
  pushes; the tree's pops agree with them stream by stream (`SameStreams`);
* every node of the tree is exact (`ExactAt`);
* the call takes at most the words of its shape (`Shp.eval true wcertOf B2C.fs`), at the deployed
  frame sizes and certificates, on memories defined below `2^16`.

`PlacedT S ps` is the tree's predicate, the one of `PcsCompleteW` at a shape. `PlacedAtF` is the
same with the caller's words and the output read at the callee's frame pointer.

* `CompleteAtDTBR.placedLeaf`, `placedLoop`: a leaf's or a loop's lemma, from its completeness with
  its pops and its exactness: the shape follows from the call's words;
* `pcsSizes`, `pcsT`, `pcsB`, `pcsHints`: the instance of `PcsCompleteW`: the statement's shape at
  its claims' sizes, its words, and its honest pushes; `pcsSizes_bounds`: the sizes of accepted
  openings are leanPCS's;
* `pcsCompleteW_of_placed`: `PcsCompleteW` at them from `PlacedAt` of
  `verify_lean_pcs_statement`.
-/

namespace LeanVM.Guest.B1.Pcs

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
open LeanVM.Guest.B1 LeanVM.Guest.Budget LeanVM.Guest.Count
open LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier (gen)
open LeanVM.Protocol.Compile (Bytes Proof)
open LeanVM.Guest.B1.Main (Layout MemL RegionL)

@[expose] public section

/-- **The tree of a placed lemma**, on a memory: it has the shape `S`, pops `ps` stream by stream
and is exact at every node. -/
def PlacedT (S : Shp) (ps : List Pop) (rd : Reader) (t : Tree) : Prop :=
  (S.Holds coreProgram t ∧ SameStreams (t.pops coreProgram rd) ps) ∧
    t.Every (ExactAt coreProgram rd)

/-- **`f` is complete placed at `args`**, reading `Lin`, by a tree of the shape `S` popping `ps`,
exact at every node, within the shape's words. -/
def PlacedAt (f : FnId) (Lin : Layout) (args : List E) (Out : List E → Layout → Prop) (S : Shp)
    (ps : List Pop) : Prop :=
  ∃ v, S.eval true wcertOf LeanVM.Guest.B2C.fs = some v ∧
    CompleteAtDTBR LeanVM.Guest.B2C.fs LeanVM.Guest.B2C.cert 16 f Lin args Out (PlacedT S ps) v

/-- **`PlacedAt`, the caller's words and the output read at the callee's frame pointer**
(`CompleteAtFBT`): for a function that leaves, in the caller's memory, pointers into its own block
(`pcs_level`, whose record holds its sponge's, its queries' and its out-of-domain point's). `Lin fp`
is what the call reads and writes of the caller's memory when its frame is at `fp`, `Out fp` what it
returns then. -/
def PlacedAtF (f : FnId) (Lin : ℕ → Layout) (args : List E) (Out : ℕ → List E → Layout → Prop)
    (S : Shp) (ps : List Pop) : Prop :=
  ∃ v, S.eval true wcertOf LeanVM.Guest.B2C.fs = some v ∧
    CompleteAtFBT LeanVM.Guest.B2C.fs LeanVM.Guest.B2C.cert 16 f Lin args Out (PlacedT S ps) v

/-- `PlacedAt` is `PlacedAtF` at words and an output fixed before the frame pointer. -/
theorem PlacedAt.toF {f : FnId} {Lin : Layout} {args : List E} {Out : List E → Layout → Prop}
    {S : Shp} {ps : List Pop} (h : PlacedAt f Lin args Out S ps) :
    PlacedAtF f (fun _ ↦ Lin) args (fun _ ↦ Out) S ps :=
  let ⟨v, hv, hc⟩ := h
  ⟨v, hv, hc⟩

/-- **A leaf's placed lemma from its completeness with its pops and its exactness**: its shape
holds of every valid tree at its words, whose arguments the shape's exponents name. -/
theorem CompleteAtDTBR.placedLeaf {fs : FnId → ℕ} {cert : FnId → V → ℕ} {k : ℕ} {f : FnId}
    {Lin : Layout} {args : List E} {Out : List E → Layout → Prop} {ps : List Pop} {B : ℕ}
    (h : CompleteAtDTBR fs cert k f Lin args Out
      (fun rd t ↦ SameStreams (t.pops coreProgram rd) ps ∧ t.Every (ExactAt coreProgram rd)) B)
    (es : List (ℕ × ℕ)) (ha : ∀ q ∈ es, args.getD q.1 0 = ofK (addressOfIndex q.2)) :
    CompleteAtDTBR fs cert k f Lin args Out (PlacedT (.leaf f es) ps) B := fun fp ↦
  let ⟨n, Lown, rets, Lout, hn, ho, hw, hd, hr⟩ := h fp
  ⟨n, Lown, rets, Lout, hn, ho, hw, hd, fun rd hl hm ↦
    let ⟨t, ht, hT⟩ := hr rd hl hm
    ⟨t, ht, ⟨⟨ht.1, ArgsAt.of_valid ht.2.1 ha⟩, hT.1⟩, hT.2⟩⟩

/-- **A loop's placed lemma**, likewise, from `g^a` to `g^e`. -/
theorem CompleteAtDTBR.placedLoop {fs : FnId → ℕ} {cert : FnId → V → ℕ} {k : ℕ} {f : FnId}
    {Lin : Layout} {args : List E} {Out : List E → Layout → Prop} {ps : List Pop} {B : ℕ}
    (h : CompleteAtDTBR fs cert k f Lin args Out
      (fun rd t ↦ SameStreams (t.pops coreProgram rd) ps ∧ t.Every (ExactAt coreProgram rd)) B)
    (a e : ℕ) (ha : args.getD 0 0 = ofK (addressOfIndex a))
    (he : args.getD 1 0 = ofK (addressOfIndex e)) :
    CompleteAtDTBR fs cert k f Lin args Out (PlacedT (.loop f a e) ps) B := fun fp ↦
  let ⟨n, Lown, rets, Lout, hn, ho, hw, hd, hr⟩ := h fp
  ⟨n, Lown, rets, Lout, hn, ho, hw, hd, fun rd hl hm ↦
    let ⟨t, ht, hT⟩ := hr rd hl hm
    ⟨t, ht, ⟨⟨ht.1, ArgsAt.of_valid ht.2.1 fun q hq ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact ha
      · exact he⟩, hT.1⟩, hT.2⟩⟩

/-! ## The statement's instance -/

/-- The sizes of the claims of a statement, in order: `Budget.claimSizes`, each one's variables as
the second byte of its bytes. -/
abbrev pcsSizes (w : List (Bytes × Proof)) : List ℕ := claimSizes w

/-- **The shape of a statement's check**, at its claims' sizes: `PcsCompleteW`'s `T`. -/
def pcsT (w : List (Bytes × Proof)) (t : Tree) : Prop :=
  (statementShp (pcsSizes w)).Holds coreProgram t

/-- **The words of a statement's check**, its shape's: `PcsCompleteW`'s `B`. -/
noncomputable def pcsB (w : List (Bytes × Proof)) : ℕ :=
  ((statementShp (pcsSizes w)).eval true wcertOf LeanVM.Guest.B2C.fs).getD 0

/-- **The honest pushes of a raw statement**: `PcsCompleteW`'s `hints`. -/
def pcsHints (_st : LeanPcs.Statement) (w : List (Bytes × Proof)) : List Pop :=
  LeanVM.Guest.Prover.pcsStatementHints w

/-- The sizes of accepted openings are leanPCS's. -/
theorem pcsSizes_bounds {w : List (Bytes × Proof)} (hv : ∀ o ∈ w, LeanPcs.verify o.1 o.2 = true) :
    ∀ n ∈ pcsSizes w, 16 ≤ n ∧ n ≤ 32 := by
  intro n hn
  obtain ⟨o, ho, rfl⟩ := List.mem_map.mp (show n ∈ w.map fun o ↦ claimSize o.1 from hn)
  have hs := LeanPcs.pcsRead_isSome o.1 o.2
  rw [hv o ho] at hs
  obtain ⟨⟨m, read⟩, hr⟩ := Option.isSome_iff_exists.mp hs
  obtain ⟨commitment, claim, -, -, h16, h32, hb, -⟩ := LeanPcs.pcsRead_eq_some hr
  rw [claimSize, ← hb, LeanPcs.claimBytes_eq]
  have hm : m.toUInt8.toNat = m := by
    rw [Nat.toUInt8, UInt8.toNat_ofNat']
    exact Nat.mod_eq_of_lt (by omega)
  simp only [List.getD_cons_succ, List.getD_cons_zero]
  rw [hm]
  exact ⟨h16, h32⟩

/-- **`PcsCompleteW` from the placed lemma of `verify_lean_pcs_statement`.** -/
theorem pcsCompleteW_of_placed
    (h : ∀ (st : LeanPcs.Statement) (w : List (Bytes × Proof)),
      LeanPcs.statement (w.map (·.1)) = some st → (∀ o ∈ w, LeanPcs.verify o.1 o.2 = true) →
      ∀ (sqE slotE : ℕ) (Lin : Layout), (sqE, expTabAllWords) ∈ Lin →
        (slotE, LeanVM.Guest.Prover.pcsStatementCells st) ∈ Lin →
        PlacedAt fn_idx% «verify_lean_pcs_statement» Lin (pcsCallArgs slotE sqE)
          (Returns (pcsRets w)) (statementShp (pcsSizes w)) (pcsHints st w)) :
    PcsCompleteW LeanVM.Guest.B2C.fs LeanVM.Guest.B2C.cert pcsHints pcsT pcsB := by
  intro st w hst hv sqE slotE Lin hsq hslot
  obtain ⟨v, hev, hc⟩ := h st w hst hv sqE slotE Lin hsq hslot
  rw [pcsB, hev, Option.getD_some]
  exact hc

end
end LeanVM.Guest.B1.Pcs
