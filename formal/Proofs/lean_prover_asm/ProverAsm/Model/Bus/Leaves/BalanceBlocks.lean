module

public import ProverAsm.Model.Bus.Leaves.Witness

/-!
# The Balance model's blocks are the Layout model's

The Balance model builds `prove_balance`'s blocks itself (`Balance.frameworkPush`, `tableBlock`).
As this model's blocks (`ofBalanceBlock`) its framework blocks are this model's
(`ofBalance_frameworkPush`, `ofBalance_frameworkPull`), and its table blocks take each form's
coordinate as `coordOf` does on the form's terms as given (`ofBalance_tableBlock`), so they meet
`TableHyp` too. So `build_leaves` on the blocks `prove_balance` reads computes the leaves
`proveBalance_eq_busFast_witness` takes as `specLeaves` (`buildLeaves_balance_witness`).

`layout_of` takes the forms' terms in key order (the Layout model's `blockOf`), `tableBlock` as
given: the coordinates differ as terms of a `Sum`, not in value.
-/

@[expose] public section

namespace ProverAsm.Model.Bus.Leaves

open LeanVM LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Prover LeanVM.Semantics
  LeanVM.Arithmetization

/-- The Balance model's coordinates and blocks. -/
abbrev BCoord := ProverAsm.Model.Bus.Balance.Coord
abbrev BBlock := ProverAsm.Model.Bus.Balance.Block

mutual
/-- A Balance model coordinate as this model's. -/
def ofBalance : BCoord → Coord
  | .const c => .const c
  | .col i => .col i
  | .scaled i c => .scaled i c
  | .prod i j c => .prod i j c
  | .index => .index
  | .publicCol s => .publicCol s
  | .sum cs => .sum (ofBalanceList cs)

/-- `ofBalance` on a list. -/
def ofBalanceList : List BCoord → List Coord
  | [] => []
  | c :: cs => ofBalance c :: ofBalanceList cs
end

theorem ofBalanceList_eq : ∀ cs : List BCoord, ofBalanceList cs = cs.map ofBalance
  | [] => rfl
  | c :: cs => by rw [ofBalanceList, ofBalanceList_eq cs, List.map_cons]

/-- A Balance model block as this model's. -/
def ofBalanceBlock (b : BBlock) : Block := ⟨b.kappa, b.rows, b.coords.map ofBalance⟩

/-- `coordOfForm`'s coordinate of one term. -/
def termB (t : List Nat × E) : BCoord :=
  match t.1 with
  | [] => .const t.2.c0
  | [i] => if (t.2.c0 == 1) = true then .col i else .scaled i t.2.c0
  | [i, j] => .prod i j t.2.c0
  | _ => .const 0

theorem ofBalance_coordOfForm (base : Nat) (f : Form) (hf : ProverAsm.Model.Layout.Shaped f) :
    ofBalance (ProverAsm.Model.Bus.Balance.offsetCoord base (ProverAsm.Model.Bus.Balance.coordOfForm f)) =
      ofLayout (ProverAsm.Model.Layout.offsetCoord base (ProverAsm.Model.Layout.coordOf f)) := by
  have hs : ∀ t ∈ f.terms.filter (fun t ↦ t.2 != 0), t.1.length ≤ 2 := fun t ht ↦
    (hf t (List.mem_filter.mp ht).1).1
  unfold ProverAsm.Model.Bus.Balance.coordOfForm ProverAsm.Model.Layout.coordOf
  generalize f.terms.filter (fun t ↦ t.2 != 0) = ts at hs ⊢
  dsimp only
  change ofBalance (ProverAsm.Model.Bus.Balance.offsetCoord base (match ts.map termB with
    | [t] => t
    | _ => .sum (ts.map termB))) = _
  -- one term: the two coordinates agree, and `coordOfForm`'s is no sum
  have one : ∀ x ∈ ts, ofBalance (ProverAsm.Model.Bus.Balance.offsetAtom base (termB x)) =
        ofLayout (ProverAsm.Model.Layout.offsetCoord base (ProverAsm.Model.Layout.coordTerm x)) ∧
      ProverAsm.Model.Bus.Balance.offsetCoord base (termB x) =
        ProverAsm.Model.Bus.Balance.offsetAtom base (termB x) := by
    intro x hx
    obtain ⟨m, c⟩ := x
    have hl := hs _ hx
    simp only at hl
    refine ⟨?_, ?_⟩
    all_goals match m, hl with
    | [], _ => simp [termB, ProverAsm.Model.Bus.Balance.offsetAtom, ProverAsm.Model.Bus.Balance.offsetCoord,
        ProverAsm.Model.Layout.offsetCoord, ProverAsm.Model.Layout.coordTerm, ofBalance, ofLayout]
    | [i], _ =>
      simp only [termB, ProverAsm.Model.Layout.coordTerm, beq_iff_eq]
      split <;> simp [ProverAsm.Model.Bus.Balance.offsetAtom, ProverAsm.Model.Bus.Balance.offsetCoord,
        ProverAsm.Model.Layout.offsetCoord, ofBalance, ofLayout]
    | [i, j], _ => simp [termB, ProverAsm.Model.Bus.Balance.offsetAtom, ProverAsm.Model.Bus.Balance.offsetCoord,
        ProverAsm.Model.Layout.offsetCoord, ProverAsm.Model.Layout.coordTerm, ofBalance, ofLayout]
  match ts, one with
  | [], _ => simp [ProverAsm.Model.Bus.Balance.offsetCoord,
      ProverAsm.Model.Layout.offsetCoord, ofBalance, ofLayout, ofBalanceList, ofLayoutList]
  | [x], one =>
    simp only [List.map_cons, List.map_nil]
    rw [(one x List.mem_cons_self).2, (one x List.mem_cons_self).1]
  | x :: y :: rest, one =>
    have hmap : (x :: y :: rest).map (fun z ↦ ofBalance (ProverAsm.Model.Bus.Balance.offsetAtom base (termB z))) =
        (x :: y :: rest).map (fun z ↦ ofLayout (ProverAsm.Model.Layout.offsetCoord base
          (ProverAsm.Model.Layout.coordTerm z))) :=
      List.map_congr_left fun z hz ↦ (one z hz).1
    simp only [List.map_cons, ProverAsm.Model.Bus.Balance.offsetCoord, ProverAsm.Model.Layout.offsetCoord, ofBalance,
      ofLayout, ofBalanceList_eq, ofLayoutList_eq, List.map_map, Function.comp_def] at hmap ⊢
    rw [hmap]

/-- **The Balance model's table block** takes each form's coordinate as `coordOf` does on the terms
as given. -/
theorem ofBalance_tableBlock {heights rows : List Nat} {b : BusBlock}
    (hb : b ∈ (busBlocks heights rows).1 ++ (busBlocks heights rows).2.1 ++ (busBlocks heights rows).2.2) :
    ofBalanceBlock (ProverAsm.Model.Bus.Balance.tableBlock b) = blockWith layoutCoord b := by
  simp only [ofBalanceBlock, ProverAsm.Model.Bus.Balance.tableBlock, blockWith, List.map_map, Block.mk.injEq,
    true_and]
  apply List.map_congr_left
  intro f hf
  exact ofBalance_coordOfForm _ f (ProverAsm.Model.Layout.busBlocks_shaped heights rows b hb f hf)

theorem ofBalance_bytecodeBlock (lb : Nat) (count : BCoord) :
    ofBalanceBlock (ProverAsm.Model.Bus.Balance.bytecodeBlock lb count) = bytecodeBlock lb (ofBalance count) := by
  simp only [ofBalanceBlock, ProverAsm.Model.Bus.Balance.bytecodeBlock, ProverAsm.Model.Bus.Balance.Block.full,
    bytecodeBlock, List.map_append, List.map_cons, List.map_nil, List.map_map, ofBalance, Block.mk.injEq, true_and]
  congr 1

theorem sepStateK_eq : ProverAsm.Model.Bus.Balance.sepStateK = sepStateK := rfl
theorem sepMemK_eq : ProverAsm.Model.Bus.Balance.sepMemK = sepMemK := rfl

theorem ofBalance_frameworkPush (lm lb : Nat) :
    (ProverAsm.Model.Bus.Balance.frameworkPush lm lb).map ofBalanceBlock = pushFramework lm lb := by
  simp only [ProverAsm.Model.Bus.Balance.frameworkPush, List.map_cons, List.map_nil, ofBalance_bytecodeBlock]
  simp only [pushFramework, ofBalanceBlock, ProverAsm.Model.Bus.Balance.Block.full, ofBalance, stateBlock, memBlock,
    Nat.pow_zero, List.map_cons, List.map_nil, sepStateK_eq, sepMemK_eq]

theorem ofBalance_frameworkPull (lm lb : Nat) :
    (ProverAsm.Model.Bus.Balance.frameworkPull lm lb).map ofBalanceBlock = pullFramework lm lb := by
  simp only [ProverAsm.Model.Bus.Balance.frameworkPull, List.map_cons, List.map_nil, ofBalance_bytecodeBlock]
  simp only [pullFramework, ofBalanceBlock, ProverAsm.Model.Bus.Balance.Block.full, ofBalance, stateBlock, memBlock,
    Nat.pow_zero, List.map_cons, List.map_nil, sepStateK_eq, sepMemK_eq]

/-- `busLeaves` is the Balance model's `specLeaves`, as a list. -/
theorem busLeaves_specLeaves (layout : Layout) (cols : Array (Array K)) (w : List E) (β : E) :
    busLeaves layout cols w β = [(ProverAsm.Model.Bus.Balance.specLeaves layout cols w β).1,
      (ProverAsm.Model.Bus.Balance.specLeaves layout cols w β).2.1,
      (ProverAsm.Model.Bus.Balance.specLeaves layout cols w β).2.2] := rfl

/-- **`build_leaves` on `prove_balance`'s blocks computes `specLeaves`**: for `witness? prog input t
= some W`, at any fingerprint, tree `s` of `build_leaves` on the Balance model's sides of `W` (as
this model's blocks) holds side `s` of `specLeaves W.layout W.cols w β`, the leaves
`proveBalance_eq_busFast_witness` takes. -/
theorem buildLeaves_balance_witness {prog : LeanIsaProgram} {input : PublicInput} {t : Execution prog}
    {W : Witness} (h : witness? prog input t = some W) (w : List E) (β : E) {s : Nat} (hs : s < 3) :
    let L := (busLeaves W.layout W.cols w β).getD s #[]
    let out := buildLeaves (busSides
      ((ProverAsm.Model.Bus.Balance.frameworkPush W.layout.logMemory W.layout.logBytecode ++
        W.layout.push.map ProverAsm.Model.Bus.Balance.tableBlock).map ofBalanceBlock)
      ((ProverAsm.Model.Bus.Balance.frameworkPull W.layout.logMemory W.layout.logBytecode ++
        W.layout.pull.map ProverAsm.Model.Bus.Balance.tableBlock).map ofBalanceBlock)
      ((W.layout.count.map ProverAsm.Model.Bus.Balance.tableBlock).map ofBalanceBlock) w.toArray β)
      W.cols (publicCols W.layout.bytecode.toArray) s
    let n := out.values.size
    (∀ p < n, out.values[p]? = some (some (L.getD p 1))) ∧ (∀ p, n ≤ p → L.getD p 1 = 1) ∧
      out.fours.size = (n + 3) / 4 ∧
      (∀ q < (n + 3) / 4, out.fours[q]? = some (some (target4 (fun p ↦ L.getD p 1) q))) ∧
      out.sixteens.size = (n + 15) / 16 ∧
      (∀ q < (n + 15) / 16, out.sixteens[q]? = some (some (target4 (target4 (fun p ↦ L.getD p 1)) q))) ∧
      (∀ r ∈ out.ones, ∀ p, r.1 ≤ p → p < r.2 → L.getD p 1 = 1) ∧ out.ones.Pairwise (fun a b ↦ a.1 ≤ b.1) := by
  obtain ⟨⟨logMemory, hbl⟩, hsize⟩ := witness_build h
  obtain ⟨-, -, -, hB, -⟩ := ProverAsm.Model.Layout.buildLayout_some hbl
  have hmem : ∀ b ∈ W.layout.push ++ W.layout.pull ++ W.layout.count,
      b ∈ (busBlocks W.layout.tableLogHeights W.rows).1 ++ (busBlocks W.layout.tableLogHeights W.rows).2.1 ++
        (busBlocks W.layout.tableLogHeights W.rows).2.2 := by
    rw [hB]; exact fun b hb ↦ hb
  have conv : ∀ l : List BusBlock, (∀ b ∈ l, b ∈ W.layout.push ++ W.layout.pull ++ W.layout.count) →
      (l.map ProverAsm.Model.Bus.Balance.tableBlock).map ofBalanceBlock = l.map (blockWith layoutCoord) := by
    intro l hl
    rw [List.map_map]
    exact List.map_congr_left fun b hb ↦ ofBalance_tableBlock (hmem b (hl b hb))
  have hyp := fun b hb ↦
    tableHyp_blockWith layoutCoord_ok W.cols (publicCols W.layout.bytecode.toArray) hsize (hmem b hb)
  rw [List.map_append, List.map_append, ofBalance_frameworkPush, ofBalance_frameworkPull,
    conv _ (fun b hb ↦ by simp [hb]), conv _ (fun b hb ↦ by simp [hb]), conv _ (fun b hb ↦ by simp [hb])]
  exact buildLeaves_busFast W.layout W.cols w β _ _ _ (by omega)
    (by rw [Bus.Balance.witness_bytecode_length h, Nat.mul_comm]) (Bus.Balance.witness_bytecode_zero h)
    (forall₂_map_self _ _ fun b hb ↦ hyp b (by simp [hb]))
    (forall₂_map_self _ _ fun b hb ↦ hyp b (by simp [hb]))
    (forall₂_map_self _ _ fun b hb ↦ hyp b (by simp [hb])) hs

end ProverAsm.Model.Bus.Leaves

end
