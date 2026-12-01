module

public import X86Bridge.WitMatchIn2
public import X86Bridge.WitPick

/-!
# `Match`'s DA, carried-claim, leaf and pick fields

* `da_fields`: the children's DA digests (`das_of`) are those of the statements' children.
* `SumsPin`, `carried_facts`: the model's `bytecode_sums` and `from_sums` are `formal/`'s on a point of the table's
  number of variables; the carried claims are then `claimFromSums` at each child's point, so `dcells_of` gives
  `Match.defer`.
* `pick_field`: the binary's `da_pick` is `formal/`'s `daPick` (`daPick_of`, under `hnz`).
-/

@[expose] public section

namespace X86Bridge.Wit

open X86 LeanVM LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.FvEntry LeanVM.Node
open LeanVM.Protocol.Verifier LeanVM.Guest.Prover
open X86.Pilot.NodeAggModel (Fns In Region Defer ChildV cells h2s cSums cClaims)
open X86.Pilot.FvPModel (nodeIn childV)
open X86Bridge.BatchAD (vE)

theorem getElem_map_eq {α β γ : Type} {l1 : List α} {l2 : List β} {f : α → γ} {g : β → γ}
    (h : l1.map f = l2.map g) {k : ℕ} (h1 : k < l1.length) (h2 : k < l2.length) : f l1[k] = g l2[k] := by
  have e := List.getElem_of_eq h (i := k) (by simpa using h1)
  simpa using e

theorem vE_toV_toE (x : BitVec 64 × BitVec 64) : vE (X86.Pilot.FvPModel.toV x) = Decode.toE x := by
  show vE (X86.Model.pair x.2 x.1) = _
  rw [BatchAD.vE_pair]
  rfl

/-! ## The DA digests -/

/-- **`Match.da`**: the children's DA digests are `formal/`'s `daDigest` of their roots. -/
theorem da_fields {F : Fns} (hp : X86Bridge.Digest.DaPin F) {I : In} {das : List (List UInt8)}
    (hd : I.children.mapM (fun c => F.daDigest c.da) = some das) {w : NodeWitness}
    {roots : List (Option Digest)}
    (hw : w.children.map (·.statement.claims.daDigest) = roots.map daDigest)
    (hr : roots = I.children.map fun c => c.da.map digestOfBytes) :
    ∀ k (hk : k < w.children.length),
      eV (h2s (das.getD k [])) = digestCells w.children[k].statement.claims.daDigest := by
  intro k hk
  have hI : k < I.children.length := by
    have := congrArg List.length hw
    have := congrArg List.length hr
    simp only [List.length_map] at *
    omega
  rw [das_of hp hd hI]
  have e := getElem_map_eq (l2 := roots) hw hk (by
    have := congrArg List.length hw
    simp only [List.length_map] at this
    omega)
  rw [e]
  subst hr
  simp

/-! ## The carried claims -/

/-- **The model's `bytecode_sums` and `from_sums` are `formal/`'s** on a point of the table's number of variables. -/
def SumsPin (F : Fns) (table : Array K) : Prop :=
  ∀ pt : List X86.Model.V, pt.length = Nat.log2 table.size → ∃ s v,
    F.sums (table.toList.map (·.toBitVec)) pt = some s ∧ F.value pt s = some v ∧
    s.map vE = (Batch.bytecodeSums table (pt.map vE)).toList ∧
    vE v = (Batch.claimFromSums (pt.map vE) (Batch.bytecodeSums table (pt.map vE))).bytecodeValue

theorem mapM_forall₂ {α β : Type} {f : α → Option β} :
    ∀ {l : List α} {r : List β}, l.mapM f = some r → List.Forall₂ (fun a b => f a = some b) l r
  | [], r, h => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h
    exact .nil
  | a :: l, r, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨b, hb, bs, hbs, rfl⟩ := h
    exact .cons hb (mapM_forall₂ hbs)

/-- **The carried claims**: child `k`'s sums are `bytecodeSums` at its point, and its carried claim is its point and the
value of `claimFromSums` there. -/
theorem carried_facts {F : Fns} {table : Array K} (hs : SumsPin F table) {I : In}
    (hI : I.table = table.toList.map (·.toBitVec)) (hpts : ∀ c ∈ I.children, c.point.length = Nat.log2 table.size)
    {csums : List (List X86.Model.V)} {carried : List Defer} (hcs : cSums F I = some csums)
    (hcl : cClaims F I csums = some carried) :
    csums.length = I.children.length ∧ carried.length = I.children.length ∧
      ∀ k (hk : k < I.children.length), ∃ v, carried.getD k ([], 0) = (I.children[k].point, v) ∧
        (csums.getD k []).map vE = (Batch.bytecodeSums table (I.children[k].point.map vE)).toList ∧
        vE v = (Batch.claimFromSums (I.children[k].point.map vE)
          (Batch.bytecodeSums table (I.children[k].point.map vE))).bytecodeValue := by
  have h1 := mapM_forall₂ hcs
  have h2 := mapM_forall₂ hcl
  have l1 := h1.length_eq
  have l2 := h2.length_eq
  simp only [List.length_zip] at l2
  refine ⟨l1.symm, by omega, fun k hk => ?_⟩
  have hk1 : k < csums.length := by omega
  have hk2 : k < carried.length := by omega
  have e1 := List.forall₂_iff_get.mp h1
  have e2 := List.forall₂_iff_get.mp h2
  have a1 := e1.2 k hk hk1
  have a2 := e2.2 k (by simp only [List.length_zip]; omega) hk2
  simp only [List.get_eq_getElem, List.getElem_zip] at a1 a2
  obtain ⟨s, v, hsum, hval, hsm, hv⟩ := hs I.children[k].point (hpts _ (List.getElem_mem hk))
  rw [hI] at a1
  rw [hsum] at a1
  have hse := Option.some.inj a1
  rw [← hse] at a2
  rw [hval] at a2
  simp only [Option.map_some, Option.some.injEq] at a2
  refine ⟨v, ?_, ?_, hv⟩
  · rw [List.getD_eq_getElem _ _ hk2, ← a2]
  · rw [List.getD_eq_getElem _ _ hk1, ← hse]
    exact hsm

/-- **`Match.defer`**: a carried claim's cells are its statement's deferred claim's. -/
theorem defer_fields {F : Fns} (hDc : DcellsPin F) {table : Array K} (hs : SumsPin F table) {I : In}
    (hI : I.table = table.toList.map (·.toBitVec)) (hpts : ∀ c ∈ I.children, c.point.length = Nat.log2 table.size)
    {csums : List (List X86.Model.V)} {carried : List Defer} (hcs : cSums F I = some csums)
    (hcl : cClaims F I csums = some carried) {w : NodeWitness} {d : Input}
    (hwd : w.children.map (·.statement.deferredClaim) =
      d.children.map fun ch => Batch.claimFromSums ch.2.bytecodePoint (Batch.bytecodeSums table ch.2.bytecodePoint))
    (hpt : d.children.map (·.2.bytecodePoint) = I.children.map fun c => c.point.map vE) :
    ∀ k (hk : k < w.children.length),
      eV (F.dcells (carried.getD k ([], 0))) = w.children[k].statement.deferredClaim.cells := by
  intro k hk
  obtain ⟨-, -, hf⟩ := carried_facts hs hI hpts hcs hcl
  have lw := congrArg List.length hwd
  have lp := congrArg List.length hpt
  simp only [List.length_map] at lw lp
  have hkI : k < I.children.length := by omega
  obtain ⟨v, hc, -, hv⟩ := hf k hkI
  have e1 := getElem_map_eq hwd hk (by omega)
  have e2 := getElem_map_eq hpt (by omega : k < d.children.length) hkI
  rw [e1]
  rw [hc]
  exact dcells_of hDc _ _ (by rw [← e2]; rfl) (by rw [hv, ← e2])

theorem find_map_bind {α β : Type} (f : α → Option β) :
    ∀ l : List α, ((l.map f).find? Option.isSome).bind id = (l.find? fun x => (f x).isSome).bind f
  | [] => rfl
  | a :: l => by
    have ih := find_map_bind f l
    cases h : f a with
    | none => simpa [List.find?_cons, h] using ih
    | some b => simp [h]

/-- **`Match.pick`**: the binary's `da_pick` (the first child with a root, else the children's count) is `formal/`'s
`daPick`, where that root's DA digest is not zeros (`hnz`). -/
theorem pick_field {s : NodeStatement} {w : NodeWitness} {d : Input} {I : In} (hm : w.daMatrix = none)
    (hch : w.children.map (·.statement.claims.daDigest) = d.children.map (daDigest ·.1.daCommitment))
    (hs : s.claims.daDigest = daDigest ((d.children.find? fun x => x.1.daCommitment.isSome).bind fun a =>
      a.1.daCommitment))
    (hnz : ∀ r, (d.children.find? fun x => x.1.daCommitment.isSome).bind (fun a => a.1.daCommitment) = some r →
      daDigest (some r) ≠ zeroDigest)
    (hI : d.children.map (·.1.daCommitment) = I.children.map fun c => c.da.map digestOfBytes) :
    (I.children.findIdx? (·.da.isSome)).getD I.children.length = daPick s w := by
  have hch' : w.children.map (·.statement.claims.daDigest) =
      (d.children.map (·.1.daCommitment)).map daDigest := by
    rw [hch, List.map_map]
    rfl
  have hs' : s.claims.daDigest = daDigest (((d.children.map (·.1.daCommitment)).find? Option.isSome).bind id) := by
    rw [hs, find_map_bind]
  have hnz' : ∀ r, ((d.children.map (·.1.daCommitment)).find? Option.isSome).bind id = some r →
      daDigest (some r) ≠ zeroDigest := fun r hr => hnz r (by rw [find_map_bind] at hr; exact hr)
  rw [daPick_of _ hm hch' hs' hnz', hI, List.findIdx?_map, List.length_map]
  have e : (Option.isSome ∘ fun c : ChildV => c.da.map digestOfBytes) = fun x => x.da.isSome := by
    funext c
    simp
  rw [e]

end X86Bridge.Wit

end
