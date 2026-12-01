module

public import X86Bridge.WitMatchIn8
public import X86Bridge.WitBatch

/-!
# The batching call's shape

`flatMap_idx`: `flatMap` over lists related pointwise. `batch_shape`: where the children's digests, the fresh and
carried claims and the claims' sums are `formal/`'s, pointwise, the model's batching arguments have `BatchShape`; then
`BatchPin` gives the streams and the reduced claim (`batch_of`).
-/

@[expose] public section

namespace X86Bridge.Wit

open X86 LeanVM LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.FvEntry LeanVM.Node
open LeanVM.Protocol.Verifier LeanVM.Guest.Prover
open X86.Pilot.NodeAggModel (Fns In Region Defer)
open X86Bridge.BatchAD (vE)

theorem flatMap_idx {α β γ : Type} (g : α → List γ) (h : β → List γ) :
    ∀ (A : List α) (B : List β) (hl : A.length = B.length),
      (∀ k (hk : k < A.length), g A[k] = h (B[k]'(hl ▸ hk))) → A.flatMap g = B.flatMap h
  | [], [], _, _ => rfl
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl
  | a :: A, b :: B, hl, he => by
    simp only [List.flatMap_cons]
    have h0 := he 0 (by simp)
    simp only [List.getElem_cons_zero] at h0
    rw [h0, flatMap_idx g h A B (by simpa using hl) fun k hk => by
      have := he (k + 1) (by simpa using hk)
      simpa using this]

/-- **`BatchShape` of the node's batching call**, from pointwise facts about the children. -/
theorem batch_shape {chs : List (Child × Array E × Array E)} {seed : Digest} {pis : List (List X86.Model.V)}
    {fresh carried : List Defer} {fsums csums : List (List X86.Model.V)}
    (hpl : pis.length = chs.length)
    (hp : ∀ k (hk : k < chs.length), eV (pis.getD k []) = digestCells (statementDigest seed chs[k].1.statement))
    (hfl : fresh.length = chs.length) (hcl : carried.length = chs.length)
    (hf : ∀ k (hk : k < chs.length), (fresh.getD k ([], 0)).1.map vE = chs[k].1.freshClaim.bytecodePoint ∧
      vE (fresh.getD k ([], 0)).2 = chs[k].1.freshClaim.bytecodeValue)
    (hc : ∀ k (hk : k < chs.length), (carried.getD k ([], 0)).1.map vE =
        chs[k].1.statement.deferredClaim.bytecodePoint ∧
      vE (carried.getD k ([], 0)).2 = chs[k].1.statement.deferredClaim.bytecodeValue)
    (hfsl : fsums.length = chs.length) (hcsl : csums.length = chs.length)
    (hfs : ∀ k (hk : k < chs.length), (fsums.getD k []).map vE = chs[k].2.1.toList)
    (hcs : ∀ k (hk : k < chs.length), (csums.getD k []).map vE = chs[k].2.2.toList) :
    BatchShape (chs.map fun x => ⟨statementDigest seed x.1.statement, x.1.freshClaim, x.1.statement.deferredClaim⟩)
      (chs.flatMap fun x => [x.2.1, x.2.2]) pis ((fresh.zip carried).flatMap fun (f, c) => [f, c])
      ((fsums.zip csums).flatMap fun (f, c) => f ++ c) where
  pis := by
    apply List.ext_getElem
    · simp [hpl]
    · intro k h1 h2
      have hk : k < chs.length := by simpa [hpl] using h1
      simp only [List.getElem_map]
      have := hp k hk
      rw [List.getD_eq_getElem _ _ (by omega)] at this
      exact this
  claims := by
    rw [List.map_flatMap, List.flatMap_map]
    refine flatMap_idx _ _ _ _ (by simp [hfl, hcl]) fun k hk => ?_
    have hk' : k < chs.length := by simpa [hfl, hcl] using hk
    obtain ⟨a1, a2⟩ := hf k hk'
    obtain ⟨b1, b2⟩ := hc k hk'
    rw [List.getD_eq_getElem _ _ (by omega)] at a1 a2 b1 b2
    simp only [List.getElem_zip, List.map_cons, List.map_nil, a1, a2, b1, b2]
  sums := by
    rw [List.map_flatMap, List.flatMap_assoc]
    refine flatMap_idx _ _ _ _ (by simp [hfsl, hcsl]) fun k hk => ?_
    have hk' : k < chs.length := by simpa [hfsl, hcsl] using hk
    have e1 := hfs k hk'
    have e2 := hcs k hk'
    rw [List.getD_eq_getElem _ _ (by omega)] at e1 e2
    simp only [List.getElem_zip, List.map_append, e1, e2, List.flatMap_cons, List.flatMap_nil, List.append_nil]

end X86Bridge.Wit

end
