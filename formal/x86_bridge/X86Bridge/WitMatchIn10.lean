module

public import X86Bridge.WitMatchIn9

/-!
# The fresh and carried claims and sums, pointwise

`fresh_facts`: where the pool's child results are `formal/`'s (`witc_fields`) and the model's `bytecode_sums` and
`from_sums` are (`SumsPin`), the node's fresh claims and sums (`F.sums`, `F.value` at each fresh point) are
`formal/`'s `freshClaim` and its sums, pointwise.
-/

@[expose] public section

namespace X86Bridge.Wit

open X86 LeanVM LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.FvEntry LeanVM.Node
open LeanVM.Protocol.Verifier LeanVM.Guest.Prover
open X86.Pilot.NodeAggModel (Fns In Region Defer)
open X86Bridge.BatchAD (vE)

theorem fresh_facts {F : Fns} {table : Array K} (hs : SumsPin F table) {I : In}
    (hI : I.table = table.toList.map (·.toBitVec)) {seed : Digest} {d : Input}
    {chs : List (Child × Array E × Array E)} (R : ChRel I d table seed chs)
    {ws : List (List X86.Model.V × List X86.Pilot.ADCallees.Strm)}
    (hw : ∀ k (hk : k < chs.length), (ws.getD k ([], [])).1.map vE = chs[k].1.freshClaim.bytecodePoint ∧
      (ws.getD k ([], [])).1.length = Nat.log2 table.size)
    (hn : chs.length = I.children.length) (hwl : chs.length ≤ ws.length)
    {fsums : List (List X86.Model.V)} {fresh : List Defer}
    (hfs : ((ws.take I.children.length).mapM fun w => F.sums I.table w.1) = some fsums)
    (hfr : (((ws.take I.children.length).zip fsums).mapM fun (w, s) => (F.value w.1 s).map fun v => (w.1, v)) =
      some fresh) :
    fsums.length = chs.length ∧ fresh.length = chs.length ∧
      (∀ k (hk : k < chs.length), (fresh.getD k ([], 0)).1.map vE = chs[k].1.freshClaim.bytecodePoint ∧
        vE (fresh.getD k ([], 0)).2 = chs[k].1.freshClaim.bytecodeValue) ∧
      (∀ k (hk : k < chs.length), (fsums.getD k []).map vE = chs[k].2.1.toList) := by
  have h1 := mapM_forall₂ hfs
  have h2 := mapM_forall₂ hfr
  have l1 := h1.length_eq
  have l2 := h2.length_eq
  simp only [List.length_take, List.length_zip] at l1 l2
  have hfl : fsums.length = chs.length := by omega
  have hrl : fresh.length = chs.length := by omega
  obtain ⟨hcl1, -⟩ := chs_length R
  have key : ∀ k (hk : k < chs.length), ((fresh.getD k ([], 0)).1.map vE = chs[k].1.freshClaim.bytecodePoint ∧
        vE (fresh.getD k ([], 0)).2 = chs[k].1.freshClaim.bytecodeValue) ∧
      (fsums.getD k []).map vE = chs[k].2.1.toList := by
    intro k hk
    have hkn : k < I.children.length := by omega
    have e1 := (List.forall₂_iff_get.mp h1).2 k (by simp only [List.length_take]; omega) (by omega)
    have e2 := (List.forall₂_iff_get.mp h2).2 k (by simp only [List.length_zip, List.length_take]; omega) (by omega)
    simp only [List.get_eq_getElem, List.getElem_take, List.getElem_zip] at e1 e2
    obtain ⟨hp, hlen⟩ := hw k hk
    have hwk : ws.getD k ([], []) = ws[k]'(by omega) := List.getD_eq_getElem _ _ _
    rw [hwk] at hp hlen
    obtain ⟨s, v, hsum, hval, hsm, hv⟩ := hs ws[k].1 hlen
    rw [hI] at e1
    rw [hsum] at e1
    have hse := Option.some.inj e1
    rw [← hse, hval] at e2
    simp only [Option.map_some, Option.some.injEq] at e2
    obtain ⟨-, -, -, -, -, -, fr, hfc, hs1⟩ := childOf_ok
      (((List.forall₂_iff_get.mp R.fa).2 k (by omega) hk))
    simp only [List.get_eq_getElem] at hfc hs1
    have hfp : chs[k].1.freshClaim.bytecodePoint = fr := by rw [hfc]; rfl
    have hp' := hp
    rw [hfp] at hp'
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [List.getD_eq_getElem _ _ (by omega), ← e2]
      exact hp
    · rw [List.getD_eq_getElem _ _ (by omega), ← e2]
      show vE v = _
      rw [hv, hfc, hp']
    · rw [List.getD_eq_getElem _ _ (by omega), ← hse, hsm, hs1, hp']
  exact ⟨hfl, hrl, fun k hk => (key k hk).1, fun k hk => (key k hk).2⟩

end X86Bridge.Wit

end
