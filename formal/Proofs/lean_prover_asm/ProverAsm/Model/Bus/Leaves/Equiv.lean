module

public import ProverAsm.Model.Bus.Leaves.SpecLeaf

/-!
# `build_leaves` computes `busFast`'s leaves

`buildLeaves_busFast`: on the bus sides `prove_balance` builds (the framework blocks of `layout_of`,
then the tables' blocks, each as the specification's `BusBlock` by `TableHyp`; the count side at
`count_weights` and `β = 0`), tree `s` of `build_leaves` holds `busFast`'s leaves `L_s` (`busLeaves`):
its `values` are `L_s`'s first cells, the rest of `L_s` ones; its `fours` and `sixteens` the products
of four and of sixteen of `L_s`; its `ones` runs of ones of `L_s`.

This is the interface to `prove_balance`'s model: the leaves are the specification's arrays, and
the GKR model reads its levels from them.
-/

@[expose] public section

namespace ProverAsm.Model.Bus.Leaves

open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Prover

/-- `busFast`'s three leaf arrays, `L₀`, `L₁`, `L₂`, at the fingerprint `(w, β)`. -/
def busLeaves (layout : Layout) (cols : Array (Array K)) (w : List E) (β : E) : List (Array E) :=
  let fw := [0, layout.logMemory, layout.logBytecode]
  let D := (busLayout fw layout.push).depth
  let pows := powsA gen (2 ^ max layout.logMemory layout.logBytecode)
  [stackA (sideLogs fw layout.push) (pushTabA cols layout pows β w) D,
    stackA (sideLogs fw layout.pull) (pullTabA cols layout pows β w) D,
    stackA (sideLogs [] layout.count) (countTabA cols layout) D]

/-- The sides `prove_balance` hands `build_leaves`: the framework blocks, then the tables'. -/
def balanceSides (layout : Layout) (tp tl tc : List Block) (w : List E) (β : E) : List Side :=
  busSides (pushFramework layout.logMemory layout.logBytecode ++ tp)
    (pullFramework layout.logMemory layout.logBytecode ++ tl) tc w.toArray β

/-- **A side's trees are `stackA`'s**, when each block's leaves are its table. -/
theorem buildLeaves_stackA (sides : List Side) (cols pub : Array (Array K))
    (hlay : ∀ (s : Nat) (hs : s < sides.length), sides[s].2.1.offsets = (stackOffsets (kappas sides[s])).1)
    {s : Nat} (hs : s < sides.length) (bl : List Block) (lay : StackLayout) (wr : Array E) (βr : E)
    (hside : sides[s] = (bl, lay, wr, βr)) (ks : List Nat) (hks : bl.map (·.kappa) = ks)
    (tab : Nat → Array E) (D : Nat) (hsz : ∀ b < ks.length, (tab b).size = 2 ^ kOf ks b)
    (hleaf : ∀ (b : Nat) (hb : b < bl.length), ∀ z < 2 ^ bl[b].kappa,
      (leafBlock cols.size s (off ks b) wr βr bl[b]).leafAt (cols ++ pub) z = (tab b).getD z 1) :
    let L := stackA ks tab D
    let out := buildLeaves sides cols pub s
    let n := out.values.size
    (∀ p < n, out.values[p]? = some (some (L.getD p 1))) ∧ (∀ p, n ≤ p → L.getD p 1 = 1) ∧
      out.fours.size = (n + 3) / 4 ∧
      (∀ q < (n + 3) / 4, out.fours[q]? = some (some (target4 (fun p ↦ L.getD p 1) q))) ∧
      out.sixteens.size = (n + 15) / 16 ∧
      (∀ q < (n + 15) / 16, out.sixteens[q]? = some (some (target4 (target4 (fun p ↦ L.getD p 1)) q))) ∧
      (∀ r ∈ out.ones, ∀ p, r.1 ≤ p → p < r.2 → L.getD p 1 = 1) ∧ out.ones.Pairwise (fun a b ↦ a.1 ≤ b.1) := by
  intro L out n
  have hk : kappas sides[s] = ks := by unfold kappas; rw [hside]; exact hks
  have hleaf' : ∀ (b : Nat) (hb : b < sides[s].1.length), ∀ z < 2 ^ sides[s].1[b].kappa,
      (leafBlock cols.size s (off (kappas sides[s]) b) sides[s].2.2.1 sides[s].2.2.2 sides[s].1[b]).leafAt
        (cols ++ pub) z = (tab b).getD z 1 := by
    rw [hk]
    revert hleaf
    generalize sides[s] = sd at hside ⊢
    subst hside
    exact id
  have hT : ∀ p, target (leafBlocks sides cols.size) (cols ++ pub) s p = L.getD p 1 := by
    have := target_stackA sides cols.size (cols ++ pub) hlay hs tab D (by rw [hk]; exact hsz) hleaf'
    rw [hk] at this
    exact this
  have hTf : target (leafBlocks sides cols.size) (cols ++ pub) s = fun p ↦ L.getD p 1 := funext hT
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := buildLeaves_target sides cols pub hlay s
  simp only [F4, F16, hTf] at h2 h3 h5 h7 h8
  rw [← h1] at h2 h3 h4 h5 h6 h7
  exact ⟨h2, h3, h4, h5, h6, h7, h8, h9⟩

section

variable {layout : Layout} {cols : Array (Array K)} {tp tl tc : List Block}

theorem kappas_tables {bs : List Block} {Bs : List BusBlock} {pub : Array (Array K)}
    (h : List.Forall₂ (TableHyp cols pub) bs Bs) : bs.map (·.kappa) = Bs.map (·.logRows) := by
  induction h with
  | nil => rfl
  | cons hab _ ih => rw [List.map_cons, List.map_cons, hab.kappa, ih]

theorem forall₂_get {bs : List Block} {Bs : List BusBlock} {pub : Array (Array K)}
    (h : List.Forall₂ (TableHyp cols pub) bs Bs) {k : Nat} (hk : k < bs.length) :
    ∃ hk' : k < Bs.length, TableHyp cols pub bs[k] Bs[k] := by
  have hl := h.length_eq
  exact ⟨hl ▸ hk, List.forall₂_iff_get.mp h |>.2 k hk (hl ▸ hk)⟩

theorem tableTabA_size (β : E) (w : List E) (b : BusBlock) : (tableTabA cols β w b).size = 2 ^ b.logRows := by
  simp [tableTabA]

theorem kOf_tables (fw : List Nat) {Bs : List BusBlock} {k : Nat} (hk : k < Bs.length) :
    kOf (fw ++ Bs.map (·.logRows)) (k + fw.length) = (Bs.getD k default).logRows := by
  simp [kOf, List.getD_eq_getElem?_getD, hk, Nat.add_comm k]

end

/-- **`build_leaves` computes `busFast`'s leaves**: tree `s` of the bus sides `prove_balance`
builds holds `busFast`'s `L_s` (`busLeaves`): its values are `L_s`'s first cells and the rest of
`L_s` ones, its fours and sixteens the products of four and sixteen of `L_s`, its runs of ones
cells of `L_s` that are `1`, sorted. The tables' blocks are the layout's by `TableHyp`; the
committed columns include the framework's, and the stacked bytecode is `2^busBits` slots of
`2^logBytecode` words, the first three zero. -/
theorem buildLeaves_busFast (layout : Layout) (cols : Array (Array K)) (w : List E) (β : E)
    (tp tl tc : List Block) (hcols : 5 ≤ cols.size)
    (hbc : layout.bytecode.length = 2 ^ busBits * 2 ^ layout.logBytecode)
    (hzero : ∀ i < 3 * 2 ^ layout.logBytecode, layout.bytecode.getD i 0 = 0)
    (htp : List.Forall₂ (TableHyp cols (publicCols layout.bytecode.toArray)) tp layout.push)
    (htl : List.Forall₂ (TableHyp cols (publicCols layout.bytecode.toArray)) tl layout.pull)
    (htc : List.Forall₂ (TableHyp cols (publicCols layout.bytecode.toArray)) tc layout.count)
    {s : Nat} (hs : s < 3) :
    let L := (busLeaves layout cols w β).getD s #[]
    let out := buildLeaves (balanceSides layout tp tl tc w β) cols (publicCols layout.bytecode.toArray) s
    let n := out.values.size
    (∀ p < n, out.values[p]? = some (some (L.getD p 1))) ∧ (∀ p, n ≤ p → L.getD p 1 = 1) ∧
      out.fours.size = (n + 3) / 4 ∧
      (∀ q < (n + 3) / 4, out.fours[q]? = some (some (target4 (fun p ↦ L.getD p 1) q))) ∧
      out.sixteens.size = (n + 15) / 16 ∧
      (∀ q < (n + 15) / 16, out.sixteens[q]? = some (some (target4 (target4 (fun p ↦ L.getD p 1)) q))) ∧
      (∀ r ∈ out.ones, ∀ p, r.1 ≤ p → p < r.2 → L.getD p 1 = 1) ∧ out.ones.Pairwise (fun a b ↦ a.1 ≤ b.1) := by
  have hlay : ∀ (s : Nat) (hs : s < (balanceSides layout tp tl tc w β).length),
      (balanceSides layout tp tl tc w β)[s].2.1.offsets =
        (stackOffsets (kappas (balanceSides layout tp tl tc w β)[s])).1 := by
    intro s hs
    match s, hs with
    | 0, _ => rfl
    | 1, _ => rfl
    | 2, _ => rfl
  have hbcA : layout.bytecode.toArray.size = 2 ^ busBits * 2 ^ layout.logBytecode := by simpa using hbc
  have hzA : ∀ i < 3 * 2 ^ layout.logBytecode, layout.bytecode.toArray.getD i 0 = 0 := fun i hi ↦ by
    have := hzero i hi
    simpa [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD] using this
  have hpows : ∀ z < 2 ^ max layout.logMemory layout.logBytecode,
      (powsA gen (2 ^ max layout.logMemory layout.logBytecode)).getD z 0 = gpow z :=
    fun z hz ↦ powsA_getD gen _ hz
  have hlm : 2 ^ layout.logMemory ≤ 2 ^ max layout.logMemory layout.logBytecode :=
    Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _)
  have hlb : 2 ^ layout.logBytecode ≤ 2 ^ max layout.logMemory layout.logBytecode :=
    Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _)
  have hw : ∀ i, w.toArray.getD i 0 = w.getD i 0 := fun i ↦ by
    simp [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]
  have hfw : ∀ (fw : List Nat) (Bs : List BusBlock) (bs : List Block) (fb : List Block),
      fb.map (·.kappa) = fw → bs.map (·.kappa) = Bs.map (·.logRows) →
      (fb ++ bs).map (·.kappa) = sideLogs fw Bs := fun fw Bs bs fb h1 h2 ↦ by
    rw [List.map_append, h1, h2]; rfl
  have hsz_tab : ∀ (fw : List Nat) (Bs : List BusBlock) (β' : E) (w' : List E) (k : Nat),
      k < Bs.length → (tableTabA cols β' w' (Bs.getD k default)).size = 2 ^ kOf (sideLogs fw Bs) (k + fw.length) :=
    fun fw Bs β' w' k hk ↦ by rw [tableTabA_size]; unfold sideLogs; rw [kOf_tables _ hk]
  match s, hs with
  | 0, _ =>
    refine buildLeaves_stackA _ cols _ hlay (s := 0) (by simp [balanceSides, busSides])
      (pushFramework layout.logMemory layout.logBytecode ++ tp) _ w.toArray β rfl
      (sideLogs [0, layout.logMemory, layout.logBytecode] layout.push) (hfw _ _ _ _ rfl (kappas_tables htp))
      _ _ ?_ ?_
    · intro b hb
      match b with
      | 0 => rfl
      | 1 => simp [pushTabA, memTabA, kOf, sideLogs]
      | 2 => simp [pushTabA, bcTabA, kOf, sideLogs]
      | k + 3 =>
        have hk : k < layout.push.length := by simp [sideLogs] at hb; omega
        exact hsz_tab [0, layout.logMemory, layout.logBytecode] _ β w k hk
    · intro b hb z hz
      match b with
      | 0 =>
        have : z < 2 ^ 0 := hz
        obtain rfl : z = 0 := by omega
        show (leafBlock cols.size 0 _ w.toArray β (stateBlock 1)).leafAt (cols ++ publicCols layout.bytecode.toArray) 0 = (stateTabA β w (gpow 0)).getD 0 1
        exact state_leaf cols _ w β _ _ (by rw [← pow_zero g, ofK_g_pow])
      | 1 =>
        have hz' : z < 2 ^ layout.logMemory := hz
        show (leafBlock cols.size 0 _ w.toArray β (memBlock layout.logMemory (.const 1))).leafAt (cols ++ publicCols layout.bytecode.toArray) z =
          (memTabA cols layout.logMemory (powsA gen (2 ^ max layout.logMemory layout.logBytecode)) β w fun _ ↦ 1).getD z 1
        exact mem_leaf cols _ w β _ _ _ _ _ _ (by omega) hz' (Coord.val_const ..) (hpows z (by omega))
      | 2 =>
        have hz' : z < 2 ^ layout.logBytecode := hz
        show (leafBlock cols.size 0 _ w.toArray β (bytecodeBlock layout.logBytecode (.const 1))).leafAt (cols ++ publicCols layout.bytecode.toArray) z =
          (bcTabA layout.bytecode.toArray layout.logBytecode (powsA gen (2 ^ max layout.logMemory layout.logBytecode)) β w fun _ ↦ 1).getD z 1
        exact bc_leaf cols _ w β _ _ _ _ _ _ hbcA hzA hz' (Coord.val_const ..) (hpows z (by omega))
      | k + 3 =>
        have hk : k < tp.length := by simp [pushFramework] at hb; omega
        obtain ⟨hk', hT⟩ := forall₂_get htp hk
        show (leafBlock _ _ _ _ _ tp[k]).leafAt _ z = (tableTabA cols β w (layout.push.getD k default)).getD z 1
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk', Option.getD_some]
        exact table_leaf cols _ w.toArray w β _ _ _ _ hT hw (by rw [← hT.kappa]; exact hz)
  | 1, _ =>
    refine buildLeaves_stackA _ cols _ hlay (s := 1) (by simp [balanceSides, busSides])
      (pullFramework layout.logMemory layout.logBytecode ++ tl) _ w.toArray β rfl
      (sideLogs [0, layout.logMemory, layout.logBytecode] layout.pull) (hfw _ _ _ _ rfl (kappas_tables htl))
      _ _ ?_ ?_
    · intro b hb
      match b with
      | 0 => rfl
      | 1 => simp [pullTabA, memTabA, kOf, sideLogs]
      | 2 => simp [pullTabA, bcTabA, kOf, sideLogs]
      | k + 3 =>
        have hk : k < layout.pull.length := by simp [sideLogs] at hb; omega
        exact hsz_tab [0, layout.logMemory, layout.logBytecode] _ β w k hk
    · intro b hb z hz
      match b with
      | 0 =>
        have : z < 2 ^ 0 := hz
        obtain rfl : z = 0 := by omega
        show (leafBlock cols.size 1 _ w.toArray β (stateBlock (g ^ (2 ^ layout.logBytecode - 1)))).leafAt (cols ++ publicCols layout.bytecode.toArray) 0 =
          (stateTabA β w (gpow (2 ^ layout.logBytecode - 1))).getD 0 1
        exact state_leaf cols _ w β _ _ (ofK_g_pow _)
      | 1 =>
        have hz' : z < 2 ^ layout.logMemory := hz
        show (leafBlock cols.size 1 _ w.toArray β (memBlock layout.logMemory (.col memoryFinalCounters))).leafAt
          (cols ++ publicCols layout.bytecode.toArray) z = (memTabA cols layout.logMemory (powsA gen (2 ^ max layout.logMemory layout.logBytecode)) β w fun y ↦
            ofK ((cols.getD memoryFinalCounters #[]).getD y 0)).getD z 1
        exact mem_leaf cols _ w β _ _ _ _ _ _ (by omega) hz'
          ((Coord.val_col ..).trans (by rw [colAt_append _ _ (by unfold memoryFinalCounters; omega)]; rfl))
          (hpows z (by omega))
      | 2 =>
        have hz' : z < 2 ^ layout.logBytecode := hz
        show (leafBlock cols.size 1 _ w.toArray β (bytecodeBlock layout.logBytecode (.col bytecodeFinalCounters))).leafAt
          (cols ++ publicCols layout.bytecode.toArray) z = (bcTabA layout.bytecode.toArray layout.logBytecode (powsA gen (2 ^ max layout.logMemory layout.logBytecode)) β w fun y ↦
            ofK ((cols.getD bytecodeFinalCounters #[]).getD y 0)).getD z 1
        exact bc_leaf cols _ w β _ _ _ _ _ _ hbcA hzA hz'
          ((Coord.val_col ..).trans (by rw [colAt_append _ _ (by unfold bytecodeFinalCounters; omega)]; rfl))
          (hpows z (by omega))
      | k + 3 =>
        have hk : k < tl.length := by simp [pullFramework] at hb; omega
        obtain ⟨hk', hT⟩ := forall₂_get htl hk
        show (leafBlock _ _ _ _ _ tl[k]).leafAt _ z = (tableTabA cols β w (layout.pull.getD k default)).getD z 1
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk', Option.getD_some]
        exact table_leaf cols _ w.toArray w β _ _ _ _ hT hw (by rw [← hT.kappa]; exact hz)
  | 2, _ =>
    refine buildLeaves_stackA _ cols _ hlay (s := 2) (by simp [balanceSides, busSides])
      tc _ countWeights 0 rfl (sideLogs [] layout.count) (kappas_tables htc) _ _ ?_ ?_
    · intro b hb
      have hk : b < layout.count.length := by simpa [sideLogs] using hb
      exact hsz_tab [] layout.count 0 [1] b hk
    · intro b hb z hz
      obtain ⟨hk', hT⟩ := forall₂_get htc hb
      show (leafBlock _ _ _ _ _ tc[b]).leafAt _ z = (tableTabA cols 0 [1] (layout.count.getD b default)).getD z 1
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk', Option.getD_some]
      exact table_leaf cols _ countWeights [1] 0 _ _ _ _ hT (fun i ↦ by
        simp only [countWeights, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, List.getD_eq_getElem?_getD]
        rcases i with _ | i
        · simp [busBits]
        · by_cases h : i + 1 < 2 ^ busBits <;> simp [h]) (by rw [← hT.kappa]; exact hz)

end ProverAsm.Model.Bus.Leaves

end
