/-
  LeanVM.Guest.B1.LeanPcs.Placed

  The form of the placed completeness of the leanPCS verifier's functions: a tree of the function's
  shape, popping its hints, exact at every node, within its shape's words.
-/

module

public import LeanVM.Guest.B1.LeanPcs.InterfaceC
public import LeanVM.Guest.Budget.LeanPcsShape
public import LeanVM.Guest.Memory.GuestWords
public import LeanVM.Guest.Budget.BoundedE
public import LeanVM.Guest.B1.KeccakGkr.FlatGB
public import LeanVM.Guest.Hints
public import LeanVM.Guest.LeanPcs.Streams
import LeanVM.Protocol.LeanPcs.Claim

/-!
# Placed completeness of the leanPCS verifier's functions: the form

`verify_lean_pcs_statement`'s completeness (`LeanPcsCompleteW`) is assembled from one placed lemma a
function, all of one form, `PlacedAt f Lin args Out S ps`:

* `S : Budget.Shp` is the function's shape in `Budget/LeanPcsShape.lean`, at the honest numbers: a
  `node` for the functions counted by their trees, a `leaf` or a `loop` for the others;
* `ps : List Pop` are the entries the call pops, in the order of `Spec/Guest/Prover.lean`'s honest
  pushes; the tree's pops agree with them stream by stream (`SameStreams`);
* every node of the tree is exact (`ExactAt`);
* the call takes at most the words of its shape (`Shp.eval true wcertOf Deployed.fs`), at the deployed
  frame sizes and certificates, on memories defined below `2^16`.

`PlacedT S ps` is the tree's predicate, the one of `LeanPcsCompleteW` at a shape. `PlacedAtF` is the
same with the caller's words and the output read at the callee's frame pointer.

* `Shp.evalL_cons_some`, `Shp.eval_node_some`: a node's bound has its callees' bounds, for a
  callee's bound read off its caller's;
* `CompleteAtDTBR.placedLeaf`, `placedLoop`: a leaf's or a loop's lemma, from its completeness with
  its pops and its exactness: the shape follows from the call's words;
* `leanPcsSizes`, `leanPcsT`, `leanPcsB`: the instance of `LeanPcsCompleteW`: the statement's shape at
  its claims' sizes and its words; `leanPcsSizes_bounds`: the sizes of accepted
  opening proofs are leanPCS's;
* `leanPcsCompleteW_of_placed`: `LeanPcsCompleteW` at them from `PlacedAt` of
  `verify_lean_pcs_statement`.
-/

namespace LeanVM.Guest.Budget

open LeanVM.Core LeanVM.Core.Memory LeanVM.Guest.Memory

public section

/-- **A list of shapes with a bound**: its head's and its tail's, summed. -/
theorem Shp.evalL_cons_some {α : Bool} {cert : FnId → Cert} {ω : FnId → ℕ} {s : Shp}
    {ss : List Shp} {v : ℕ} (h : Shp.evalL α cert ω (s :: ss) = some v) :
    ∃ a b, s.eval α cert ω = some a ∧ Shp.evalL α cert ω ss = some b ∧ v = a + b := by
  rw [Shp.evalL] at h
  rcases ha : s.eval α cert ω with _ | a
  · rw [ha] at h
    cases h
  · rcases hb : Shp.evalL α cert ω ss with _ | b
    · rw [ha, hb] at h
      cases h
    · rw [ha, hb] at h
      exact ⟨a, b, rfl, rfl, (Option.some.inj h).symm⟩

/-- **A node with a bound**: its callees have one, and the node's is its frame, its `HeapBuf`s when
words are counted, and theirs. -/
theorem Shp.eval_node_some {α : Bool} {cert : FnId → Cert} {ω : FnId → ℕ} {f : FnId} {heap : ℕ}
    {kids : List Shp} {v : ℕ} (h : (Shp.node f heap kids).eval α cert ω = some v) :
    ∃ n, Shp.evalL α cert ω kids = some n ∧ v = ω f + (bif α then heap else 0) + n := by
  rw [Shp.eval] at h
  obtain ⟨n, hn, hv⟩ := Option.map_eq_some_iff.mp h
  exact ⟨n, hn, hv.symm⟩

end

end LeanVM.Guest.Budget

namespace LeanVM.Guest.B1.LeanPcs

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Core.Memory LeanVM.Guest.Memory
open LeanVM.Guest.B1 LeanVM.Guest.Budget LeanVM.Guest.Count
open LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier (gen)
open LeanVM.Node (OpenedLeanPcsClaim)
open LeanVM.Guest.B1.Main (Layout MemL RegionL)

@[expose] public section

variable {cert : FnId → V → ℕ}

/-- **The tree of a placed lemma**, on a memory: it has the shape `S`, pops `ps` stream by stream
and is exact at every node. -/
def PlacedT (S : Shp) (ps : List Pop) (rd : Reader) (t : Tree) : Prop :=
  (S.Holds coreProgram t ∧ SameStreams (t.pops coreProgram rd) ps) ∧
    t.Every (ExactAt coreProgram rd)

/-- **`f` is complete placed at `args`**, reading `Lin`, by a tree of the shape `S` popping `ps`,
exact at every node, within the shape's words. -/
def PlacedAt (cert : FnId → V → ℕ) (f : FnId) (Lin : Layout) (args : List E) (Out : List E → Layout → Prop)
    (S : Shp) (ps : List Pop) : Prop :=
  ∃ v, S.eval true wcertOf LeanVM.Guest.Deployed.fs = some v ∧
    CompleteAtDTBR LeanVM.Guest.Deployed.fs cert 16 f Lin args Out (PlacedT S ps) v

/-- **`PlacedAt`, the caller's words and the output read at the callee's frame pointer**
(`CompleteAtFBT`): for a function that leaves, in the caller's memory, pointers into its own block
(`lean_pcs_level`, whose record holds its sponge's, its queries' and its out-of-domain point's). `Lin fp`
is what the call reads and writes of the caller's memory when its frame is at `fp`, `Out fp` what it
returns then. -/
def PlacedAtF (cert : FnId → V → ℕ) (f : FnId) (Lin : ℕ → Layout) (args : List E)
    (Out : ℕ → List E → Layout → Prop) (S : Shp) (ps : List Pop) : Prop :=
  ∃ v, S.eval true wcertOf LeanVM.Guest.Deployed.fs = some v ∧
    CompleteAtFBT LeanVM.Guest.Deployed.fs cert 16 f Lin args Out (PlacedT S ps) v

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
abbrev leanPcsSizes (w : List OpenedLeanPcsClaim) : List ℕ := claimSizes (w.map (·.claim))

/-- **The shape of a statement's check**, at its claims' sizes: `LeanPcsCompleteW`'s `T`. -/
def leanPcsT (w : List OpenedLeanPcsClaim) (t : Tree) : Prop :=
  (statementShp (leanPcsSizes w)).Holds coreProgram t

/-- **The words of a statement's check**, its shape's: `LeanPcsCompleteW`'s `B`. -/
noncomputable def leanPcsB (w : List OpenedLeanPcsClaim) : ℕ :=
  ((statementShp (leanPcsSizes w)).eval true wcertOf LeanVM.Guest.Deployed.fs).getD 0

/-- The sizes of accepted opening proofs are leanPCS's. -/
theorem leanPcsSizes_bounds {w : List OpenedLeanPcsClaim} (hv : ∀ o ∈ w, LeanPcs.verify o.1 o.2 = true) :
    ∀ n ∈ leanPcsSizes w, leanPcsMinVars ≤ n ∧ n ≤ leanPcsMaxVars := by
  intro n hn
  obtain ⟨_, hc, rfl⟩ := List.mem_map.mp (show n ∈ (w.map (·.claim)).map claimSize from hn)
  obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hc
  have hs := LeanPcs.leanPcsRead_isSome o.1 o.2
  rw [hv o ho] at hs
  obtain ⟨⟨m, read⟩, hr⟩ := Option.isSome_iff_exists.mp hs
  obtain ⟨claim, -, -, hsz, h16, h32, hb, -⟩ := LeanPcs.leanPcsRead_eq_some hr
  rw [claimSize, ← hb, claim.encode_eq, hsz]
  have hm : m.toUInt8.toNat = m := by
    rw [Nat.toUInt8, UInt8.toNat_ofNat']
    exact Nat.mod_eq_of_lt (by omega)
  simp only [List.getD_cons_succ, List.getD_cons_zero]
  rw [hm]
  exact ⟨h16, h32⟩

/-- **`LeanPcsCompleteW` from the placed lemma of `verify_lean_pcs_statement`.** -/
theorem leanPcsCompleteW_of_placed
    (h : ∀ (st : LeanPcs.Statement) (w : List OpenedLeanPcsClaim),
      LeanPcs.statement (w.map (·.1)) = some st → (∀ o ∈ w, LeanPcs.verify o.1 o.2 = true) →
      ∀ (sqE slotE : ℕ) (Lin : Layout), (sqE, expTabAllWords) ∈ Lin →
        (slotE, leanPcsWritten st) ∈ Lin →
        PlacedAt cert fn_idx% «verify_lean_pcs_statement» Lin (leanPcsCallArgs slotE sqE)
          (Returns []) (statementShp (leanPcsSizes w))
          (LeanVM.Guest.Prover.leanPcsStatementHints w)) :
    LeanPcsCompleteW LeanVM.Guest.Deployed.fs cert LeanVM.Guest.Prover.leanPcsStatementHints leanPcsT leanPcsB := by
  intro st w hst hv sqE slotE Lin hsq hslot
  obtain ⟨v, hev, hc⟩ := h st w hst hv sqE slotE Lin hsq hslot
  rw [leanPcsB, hev, Option.getD_some]
  exact hc

end
end LeanVM.Guest.B1.LeanPcs
