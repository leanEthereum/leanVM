/-
  Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.BfShareM

  **The forms' monomials through the block loop of `verify_bus_balance`** (wave B2, parts B33 and B34): which
  monomials a form holds, and so its terms' count and the cost `add_scaled` charges for it, depend on no coefficient
  and no weight (`partition_point` compares monomials only). So the forms the code builds (`blocksTo`, from the
  side's starting forms) and the forms the budget prices (`blockStep`, from `fcAt` with weight `0`) hold the same
  monomials, and a block's form (`blockFormRust`) the same as `blockBuildP`'s.

  ## Main definitions

  * `Mn`: a form's monomials; `addMn`: `addTermRust` on monomials
  * `FMn`: two lists of rows of forms with the same monomials
  * `CapOk`: each capacity within twice its form's length

  ## Main results

  * `mn_addScaled`, `addScaledP_congr`, `len_addScaled`: `add_scaled` on monomials
  * `mn_blockForm`, `mn_partialForm`: a block's form against `blockBuildP`'s chain
  * `fmn_getD`, `fmn_modify`, `fmn_sidesTo`, `fmn_blocks`: the forms against `fcAt` and `blockStep`
  * `forms_succ`, `caps_succ`, `asP_eq`: one block's `add_scaled`, in the code's forms and the budget's
  * `CapOk`, `capOk_fcAt`, `capOk_steps`, `caps_lt`: the capacities within twice their forms' lengths, so they
    fit a word
-/

import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.BlkModel

namespace Rv64mc.ProofF.Bus.VerifyBusBalance.Bf

open LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts
open Rv64mc.ProofF.Bus.VerifyBusBalance Rv64mc.ProofF.Bus.VerifyBusBalance.Blk

/-! ## `partition_point` through a map -/

theorem predAt_map {α β : Type} (l : List α) (f : α → β) (q : β → Bool) (i : Nat) :
    Model.predAt (l.map f) q i = Model.predAt l (q ∘ f) i := by
  simp only [Model.predAt, List.getElem?_map, Option.map_map]

theorem partitionLoop_map {α β : Type} (l : List α) (f : α → β) (q : β → Bool) :
    ∀ size base, Model.partitionLoop (l.map f) q size base = Model.partitionLoop l (q ∘ f) size base := by
  intro size
  induction size using Nat.strong_induction_on with
  | _ size ih =>
    intro base
    rw [Model.partitionLoop.eq_def (l.map f), Model.partitionLoop.eq_def l]
    by_cases hs : 1 < size
    · simp only [hs, ite_true, predAt_map]; exact ih _ (by omega) _
    · simp only [hs, ite_false]

theorem partitionPoint_map {α β : Type} (l : List α) (f : α → β) (q : β → Bool) :
    Model.partitionPointRust (l.map f) q = Model.partitionPointRust l (q ∘ f) := by
  simp only [Model.partitionPointRust, List.length_map, partitionLoop_map, predAt_map]

/-! ## Monomials -/

/-- **A form's monomials.** -/
def Mn (f : Form) : List (List Nat) := f.terms.map Prod.fst

/-- **`addTermRust` on monomials**: where the monomial goes, inserted unless already there. -/
def addMn (ms : List (List Nat)) (m : List Nat) : List (List Nat) :=
  let idx := Model.partitionPointRust ms fun x => decide (x < m)
  match ms[idx]? with
  | some m' => if m' = m then ms else ms.insertIdx idx m
  | none => ms.insertIdx idx m

theorem mn_addTerm (ts : List (List Nat × E)) (m : List Nat) (c : E) :
    (Model.addTermRust ts m c).map Prod.fst = addMn (ts.map Prod.fst) m := by
  have hi : Model.partitionPointRust (ts.map Prod.fst) (fun x => decide (x < m)) =
      Model.partitionPointRust ts (fun t => decide (t.1 < m)) := partitionPoint_map _ _ _
  unfold Model.addTermRust addMn
  simp only [hi, List.getElem?_map]
  generalize Model.partitionPointRust ts (fun t => decide (t.1 < m)) = idx
  rcases h : ts[idx]? with _ | ⟨m', c'⟩
  · simp [List.map_insertIdx]
  · simp only [Option.map_some]
    split
    · subst_vars
      have hl : idx < ts.length := (List.getElem?_eq_some_iff.1 h).1
      apply List.ext_getElem?
      intro n
      rw [List.map_set, List.getElem?_set]
      split
      · subst_vars; rw [List.getElem?_eq_getElem hl] at h; simp [hl, Option.some.inj h]
      · rfl
    · simp [List.map_insertIdx]

theorem mn_fold_addTerm (w : E) :
    ∀ (gs ts : List (List Nat × E)), (gs.foldl (fun terms t => Model.addTermRust terms t.1 (w * t.2)) ts).map
      Prod.fst = (gs.map Prod.fst).foldl addMn (ts.map Prod.fst)
  | [], _ => rfl
  | g :: gs, ts => by
    rw [List.foldl_cons, mn_fold_addTerm w gs, mn_addTerm, List.map_cons, List.foldl_cons]

/-- **`add_scaled`'s monomials**: `other`'s added into `self`'s, whatever the coefficients and the weight. -/
theorem mn_addScaled (f g : Form) (w : E) : Mn (Model.addScaledRust f g w) = (Mn g).foldl addMn (Mn f) :=
  mn_fold_addTerm w g.terms f.terms

theorem mn_addScaled_congr {f f' g g' : Form} (hf : Mn f = Mn f') (hg : Mn g = Mn g') (w w' : E) :
    Mn (Model.addScaledRust f g w) = Mn (Model.addScaledRust f' g' w') := by
  rw [mn_addScaled, mn_addScaled, hf, hg]

theorem len_mn (f : Form) : f.terms.length = (Mn f).length := by simp [Mn]

theorem monoCost_mn (g : Form) : monoCost g = ((Mn g).map fun m => bufCost 8 m.length).sum := by
  simp [monoCost, Mn, List.map_map, Function.comp_def]

/-- **`add_scaled`'s cost depends on the monomials only.** -/
theorem addScaledP_congr {f f' g g' : Form} (hf : Mn f = Mn f') (hg : Mn g = Mn g') (c : Nat) :
    addScaledP f g c = addScaledP f' g' c := by
  simp only [addScaledP, len_mn, monoCost_mn, hf, hg]

theorem len_addScaled {f f' g g' : Form} (hf : Mn f = Mn f') (hg : Mn g = Mn g') (w w' : E) :
    (Model.addScaledRust f g w).terms.length = (Model.addScaledRust f' g' w').terms.length := by
  rw [len_mn, len_mn (Model.addScaledRust f' g' w'), mn_addScaled_congr hf hg]

/-! ## A block's form -/

/-- `add_scaled` of the forms `cs` from `F`, weight `0`. -/
abbrev zchain (cs : List Form) (F : Form) : Form := cs.foldl (fun f c => Model.addScaledRust f c 0) F

theorem mn_zip_fold (W : Nat → E) :
    ∀ (zs : List (Form × Nat)) (F F' : Form), Mn F = Mn F' →
      Mn (zs.foldl (fun form (cs : Form × Nat) => Model.addScaledRust form cs.1 (W cs.2)) F) =
        Mn (zchain (zs.map Prod.fst) F')
  | [], _, _, h => h
  | _ :: zs, _, _, h => mn_zip_fold W zs _ _ (mn_addScaled_congr h rfl _ _)

theorem blockBuildP_form_aux (cs : List Form) :
    ∀ (acc : Nat × Form × Nat), (cs.foldl (fun acc c => (acc.1 + addScaledP acc.2.1 c acc.2.2,
      Model.addScaledRust acc.2.1 c 0, capTo acc.2.2 (Model.addScaledRust acc.2.1 c 0).terms.length)) acc).2.1 =
        zchain cs acc.2.1 := by
  induction cs with
  | nil => intro _; rfl
  | cons c cs ih => intro acc; rw [List.foldl_cons, ih]; rfl

/-- **A block's form holds `blockBuildP`'s monomials.** -/
theorem mn_blockForm (b : BusBlock) (sw : List E) (sb : E) :
    Mn (Model.blockFormRust b sw sb) = Mn (blockBuildP b).2.1 := by
  have e := mn_zip_fold (fun s => sw.getD s 0) b.coordinates.zipIdx (Model.constantRust sb) (Model.constantRust 0) rfl
  rw [List.zipIdx_map_fst] at e
  rw [blockBuildP, blockBuildP_form_aux]
  exact e

/-- **A block's form after its first `n` coordinates** holds the monomials of the chain of weight `0`. -/
theorem mn_partialForm (b : BusBlock) (sw : List E) (sb : E) (n : Nat) :
    Mn (partialForm b sw sb n) = Mn (zchain (b.coordinates.take n) (Model.constantRust 0)) := by
  have e := mn_zip_fold (fun s => sw.getD s 0) (b.coordinates.zipIdx.take n) (Model.constantRust sb)
    (Model.constantRust 0) rfl
  rw [List.map_take, List.zipIdx_map_fst] at e
  exact e

/-! ## Rows of forms -/

/-- **The same monomials, form by form.** -/
def FMn (F G : List (List Form)) : Prop := F.map (·.map Mn) = G.map (·.map Mn)

theorem fmn_getD {F G : List (List Form)} (h : FMn F G) (o k : Nat) :
    Mn ((F.getD o []).getD k {}) = Mn ((G.getD o []).getD k {}) := by
  have e : ∀ H : List (List Form), Mn ((H.getD o []).getD k {}) = ((H.map (·.map Mn)).getD o []).getD k [] := by
    intro H
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    rcases H[o]? with _ | row
    · rfl
    · simp only [Option.map_some, Option.getD_some, List.getElem?_map]
      rcases row[k]? with _ | f <;> rfl
  rw [e, e, h]

theorem fmn_len {F G : List (List Form)} (h : FMn F G) : F.length = G.length := by
  simpa using congrArg List.length h

theorem fmn_modify {F G : List (List Form)} (h : FMn F G) (o k : Nat) (f f' : Form)
    (hf : Mn f = Mn f') :
    FMn (F.modify o fun row => row.modify k fun _ => f) (G.modify o fun row => row.modify k fun _ => f') := by
  unfold FMn at h ⊢
  have hl : F.length = G.length := fmn_len h
  apply List.ext_getElem (by simp [hl])
  intro i h1 h2
  simp only [List.getElem_map, List.getElem_modify]
  have hi := congrArg (fun L => L[i]?) h
  simp only [List.getElem?_map, List.getElem?_eq_getElem (show i < F.length by simpa using h1),
    List.getElem?_eq_getElem (show i < G.length by simpa using h2), Option.map_some, Option.some.injEq] at hi
  split
  · apply List.ext_getElem (by simpa using congrArg List.length hi)
    intro j g1 g2
    simp only [List.getElem_map, List.getElem_modify]
    have hj := congrArg (fun L => L[j]?) hi
    simp only [List.getElem?_map, List.length_map, List.length_modify] at hj g1 g2
    simp only [List.getElem?_eq_getElem g1, List.getElem?_eq_getElem g2, Option.map_some,
      Option.some.injEq] at hj
    split
    · exact hf
    · exact hj
  · exact hi

/-- `modify` with a function of the element, as `modify` with its value there. -/
theorem modify_const {α : Type} (l : List α) (k : Nat) (φ : α → α) (d : α) :
    l.modify k φ = l.modify k fun _ => φ (l.getD k d) := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.getElem_modify]
  split
  · subst_vars
    rw [List.getD_eq_getElem _ _ (by simpa using h1)]
  · rfl

/-- One block in the code against one in the budget: `sideStepRust`'s forms and `blockStep`'s. -/
theorem fmn_step {tables : List Model.TableRust} {pt : List E} {k : Nat} {sw : List E} {sb : E}
    {F G : List (List Form)} (h : FMn F G) (x : E) (C : List (List Nat)) (acc : E) (b : BusBlock) :
    FMn (Model.sideStepRust tables pt k sw sb (F, acc) (x, b)).1 (blockStep k (G, C) b).1 := by
  simp only [Model.sideStepRust, blockStep]
  rw [modify_const F b.owner _ [], modify_const (F.getD b.owner []) k _ {}]
  have e : (F.modify b.owner fun _ => (F.getD b.owner []).modify k fun _ =>
      Model.addScaledRust ((F.getD b.owner []).getD k {}) (Model.blockFormRust b sw sb) x) =
      F.modify b.owner fun row => row.modify k fun _ =>
        Model.addScaledRust ((F.getD b.owner []).getD k {}) (Model.blockFormRust b sw sb) x := by
    rw [modify_const F b.owner (fun row => row.modify k _) []]
  rw [e]
  exact fmn_modify h _ _ _ _ (mn_addScaled_congr (fmn_getD h _ _) (mn_blockForm b sw sb) _ _)

theorem fmn_fold {tables : List Model.TableRust} {pt : List E} {k : Nat} {sw : List E} {sb : E} :
    ∀ (zs : List (E × BusBlock)) (F G : List (List Form)) (acc : E) (C : List (List Nat)), FMn F G →
      FMn (zs.foldl (Model.sideStepRust tables pt k sw sb) (F, acc)).1
        ((zs.map Prod.snd).foldl (blockStep k) (G, C)).1
  | [], _, _, _, _, h => h
  | (x, b) :: zs, F, G, acc, C, h => by
    rw [List.foldl_cons, List.map_cons, List.foldl_cons]
    exact fmn_fold zs _ _ _ _ (fmn_step (tables := tables) (pt := pt) h x C acc b)

/-- **The forms after `j` blocks of side `k`** against the budget's, from forms with the same monomials. -/
theorem fmn_blocksTo {l : Model.LayoutRust} {pt : List E} {k : Nat} {sw : List E} {sb : E} {S : SideVals}
    {f : List (List Form)} {fc : List (List Form) × List (List Nat)} (h : FMn f fc.1) {j : Nat}
    (hj : j ≤ S.tsel.length) :
    FMn (blocksTo l pt k sw sb S (sideBlocks l k) f j).1 (((sideBlocks l k).take j).foldl (blockStep k) fc).1 := by
  have e : ((S.tsel.zip (sideBlocks l k)).take j).map Prod.snd = (sideBlocks l k).take j := by
    rw [List.zip_eq_zipWith, List.take_zipWith, ← List.zip_eq_zipWith, List.map_snd_zip]
    simp only [List.length_take]; omega
  unfold blocksTo
  rw [← e]
  exact fmn_fold _ _ _ _ _ h

/-- **The forms after `k` sides hold `fcAt`'s monomials.** -/
theorem fmn_sidesTo {l : Model.LayoutRust} {pt tv w : List E} {b : E} {fp0 fp1 : List E} :
    ∀ {k : Nat} {fs : List (List Form)} {ts : List E}, sidesTo l pt tv w b fp0 fp1 k = some (fs, ts) →
      FMn fs (fcAt l k).1
  | 0, fs, ts, h => by
    simp only [sidesTo, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  | k + 1, fs, ts, h => by
    simp only [sidesTo] at h
    obtain ⟨⟨f, ts0⟩, h0, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨⟨f', tot⟩, h1, h⟩ := Option.bind_eq_some_iff.1 h
    simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have ih := fmn_sidesTo h0
    rw [fcAt_succ]
    have hbl := sideArgs_blocks l w b fp0 fp1 k
    have hL := sideArgs_layout l w b fp0 fp1 k
    generalize sideArgs l w b fp0 fp1 k = A at h1 hbl hL
    obtain ⟨bl, L, fp, sw, sb⟩ := A
    simp only at hbl hL h1
    subst hbl hL
    unfold Model.sideRust at h1
    obtain ⟨fsel, -, h1⟩ := Option.bind_eq_some_iff.1 h1
    obtain ⟨tsel, ht, h1⟩ := Option.bind_eq_some_iff.1 h1
    obtain ⟨known, -, h1⟩ := Option.bind_eq_some_iff.1 h1
    simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h1
    rw [← h1.1]
    have hlen : tsel.length = (sideBlocks l k).length := by rw [Blk.mapM_len _ ht, busLayout_tables_len]
    have e : (tsel.zip (sideBlocks l k)).map Prod.snd = sideBlocks l k := List.map_snd_zip (by omega)
    have := fmn_fold (tables := l.tables) (pt := pt) (k := k) (sw := sw) (sb := sb) (tsel.zip (sideBlocks l k))
      f (fcAt l k).1 0 (fcAt l k).2 ih
    rwa [e] at this

/-- **The forms in side `k`'s block loop at block `j`** hold the budget's monomials. -/
theorem fmn_blocks {l : Model.LayoutRust} {bc : Model.BytecodeRust} {t : Model.TState} {V : Bcv}
    {tb : Model.TState} {fp0 fp1 : List E} {k : Nat} {fs : List (List Form)} {ts : List E} {S : SideVals} {j : Nat}
    {fj : List (List Form)} {pr : E} (hm : BlocksModel l bc t V tb fp0 fp1 k fs ts S j fj pr)
    (hj : j ≤ S.tsel.length) : FMn fj (((sideBlocks l k).take j).foldl (blockStep k) (fcAt l k)).1 := by
  obtain ⟨hs, -, -, hb⟩ := hm
  have h := fmn_blocksTo (l := l) (pt := V.mid.pt) (k := k) (sw := (sideArgs l V.mid.w V.mid.b fp0 fp1 k).2.2.2.1)
    (sb := (sideArgs l V.mid.w V.mid.b fp0 fp1 k).2.2.2.2) (S := S) (fmn_sidesTo hs.2.2.2) (fc := fcAt l k) hj
  have hb' : (blocksTo l V.mid.pt k (sideArgs l V.mid.w V.mid.b fp0 fp1 k).2.2.2.1
      (sideArgs l V.mid.w V.mid.b fp0 fp1 k).2.2.2.2 S (sideArgs l V.mid.w V.mid.b fp0 fp1 k).1 fs j).1 = fj :=
    congrArg Prod.fst hb
  rw [sideArgs_blocks] at hb'
  rwa [hb'] at h

/-! ## One block's `add_scaled` -/

/-- **The forms after block `j`** (`b`): `forms[owner][side]` gains the block's form times its selector. -/
theorem forms_succ {l : Model.LayoutRust} {pt : List E} {k : Nat} {sw : List E} {sb : E} {S : SideVals}
    {f fj : List (List Form)} {pr : E} {j : Nat} {b : BusBlock} (hb : (sideBlocks l k)[j]? = some b)
    (hj : j < S.tsel.length) (hm : blocksTo l pt k sw sb S (sideBlocks l k) f j = (fj, pr)) :
    (blocksTo l pt k sw sb S (sideBlocks l k) f (j + 1)).1 = fj.modify b.owner fun row => row.modify k fun _ =>
      Model.addScaledRust ((fj.getD b.owner []).getD k {}) (Model.blockFormRust b sw sb) (S.tsel.getD j 0) := by
  rw [blocksTo_succ hb hj, hm]
  simp only [Model.sideStepRust]
  rw [modify_const fj b.owner _ [], modify_const (fj.getD b.owner []) k _ {},
    modify_const fj b.owner (fun row => row.modify k _) []]

/-- **The capacities after block `j`** (`b`): `forms[owner][side]`'s follows `capTo` to the length the code's
`add_scaled` leaves, from forms with the budget's monomials. -/
theorem caps_succ {l : Model.LayoutRust} {k j : Nat} {b : BusBlock} (hb : (sideBlocks l k)[j]? = some b)
    {fj : List (List Form)} (hf : FMn fj (((sideBlocks l k).take j).foldl (blockStep k) (fcAt l k)).1)
    (g : Form) (hg : Mn g = Mn (blockBuildP b).2.1) (w : E) :
    capsTo l k (j + 1) = (capsTo l k j).modify b.owner fun row => row.modify k fun _ =>
      capTo (((capsTo l k j).getD b.owner []).getD k 0)
        (Model.addScaledRust ((fj.getD b.owner []).getD k {}) g w).terms.length := by
  rw [capsTo, capsTo_succ hb, capsTo]
  simp only [blockStep]
  rw [len_addScaled (fmn_getD hf b.owner k) hg w 0]

/-- **`asFormP`'s first summand is the code's `add_scaled`'s cost**, from forms with the budget's monomials. -/
theorem asP_eq {l : Model.LayoutRust} {k j : Nat} {b : BusBlock} {fj : List (List Form)}
    (hf : FMn fj (((sideBlocks l k).take j).foldl (blockStep k) (fcAt l k)).1) (g : Form)
    (hg : Mn g = Mn (blockBuildP b).2.1) (c : Nat) :
    addScaledP ((fj.getD b.owner []).getD k {}) g c =
      addScaledP (((((sideBlocks l k).take j).foldl (blockStep k) (fcAt l k)).1.getD b.owner []).getD k {})
        (blockBuildP b).2.1 c :=
  addScaledP_congr (fmn_getD hf b.owner k) hg c

/-- **`asFormP` splits** into the block's `add_scaled` and the budget after the block. -/
theorem asFormP_split {l : Model.LayoutRust} {k j : Nat} {b : BusBlock} (hb : (sideBlocks l k)[j]? = some b) :
    asFormP k (((sideBlocks l k).take j).foldl (blockStep k) (fcAt l k)) b ((sideBlocks l k).drop (j + 1)) =
      addScaledP (((((sideBlocks l k).take j).foldl (blockStep k) (fcAt l k)).1.getD b.owner []).getD k {})
        (blockBuildP b).2.1 (((capsTo l k j).getD b.owner []).getD k 0) +
      blocksP k (((sideBlocks l k).take (j + 1)).foldl (blockStep k) (fcAt l k)) ((sideBlocks l k).drop (j + 1)) := by
  rw [asFormP, capsTo_succ hb, capsTo]

/-! ## The capacities within twice their forms' lengths -/

theorem capTo_le (c n : Nat) : capTo c n ≤ max c (max (2 * n) 4) := by
  induction h : n - c using Nat.strong_induction_on generalizing c with
  | _ d ih =>
    rw [capTo]
    split
    · omega
    · have := ih (n - max (2 * c) 4) (by omega) (max (2 * c) 4) rfl
      omega

theorem addMn_len (ms : List (List Nat)) (m : List Nat) : ms.length ≤ (addMn ms m).length := by
  have hle := Model.partitionPointRust_le ms fun x => decide (x < m)
  unfold addMn
  dsimp only
  split
  · split
    · exact Nat.le_refl _
    · rw [List.length_insertIdx_of_le_length hle]; omega
  · rw [List.length_insertIdx_of_le_length hle]; omega

theorem len_le_addScaled (f g : Form) (w : E) : f.terms.length ≤ (Model.addScaledRust f g w).terms.length := by
  rw [len_mn, len_mn (Model.addScaledRust f g w), mn_addScaled]
  generalize Mn f = ms
  induction Mn g generalizing ms with
  | nil => exact Nat.le_refl _
  | cons m gs ih => exact (addMn_len ms m).trans (ih _)

theorem getD_modify {α : Type} (xs : List α) (o i : Nat) (φ : α → α) (d : α) :
    (xs.modify o φ).getD i d = if o = i ∧ i < xs.length then φ (xs.getD i d) else xs.getD i d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_modify]
  by_cases hi : i < xs.length
  · rw [List.getElem?_eq_getElem hi]
    by_cases ho : o = i <;> simp [ho, hi]
  · rw [List.getElem?_eq_none (by omega)]
    simp [hi]

/-- **Each capacity within twice its form's length**, at least `4`, both on the tables' shape. -/
def CapOk (n : Nat) (fc : List (List Form) × List (List Nat)) : Prop :=
  Shp n fc.1 ∧ Shp n fc.2 ∧
    ∀ o s, (fc.2.getD o []).getD s 0 ≤ max 4 (2 * ((fc.1.getD o []).getD s {}).terms.length)

theorem capOk_step {n side : Nat} {fc : List (List Form) × List (List Nat)} (h : CapOk n fc) (b : BusBlock) :
    CapOk n (blockStep side fc b) := by
  obtain ⟨h1, h2, h3⟩ := h
  have s := shp_blockStep (side := side) ⟨h1, h2⟩ b
  refine ⟨s.1, s.2, fun o s' => ?_⟩
  simp only [blockStep]
  rw [getD_modify, getD_modify]
  have hl : fc.2.length = fc.1.length := h2.1.trans h1.1.symm
  have hr : ∀ o, (fc.2.getD o []).length = (fc.1.getD o []).length := fun o => by
    by_cases ho : o < fc.1.length
    · rw [List.getD_eq_getElem _ _ ho, List.getD_eq_getElem _ _ (by omega), h1.2 o ho, h2.2 o (by omega)]
    · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]; rfl
  rw [hl]
  split
  · rename_i ho
    obtain ⟨rfl, -⟩ := ho
    rw [getD_modify, getD_modify, hr]
    split
    · rename_i hs
      obtain ⟨rfl, -⟩ := hs
      have := capTo_le ((fc.2.getD b.owner []).getD side 0)
        (Model.addScaledRust ((fc.1.getD b.owner []).getD side {}) (blockBuildP b).2.1 0).terms.length
      have := h3 b.owner side
      have := len_le_addScaled ((fc.1.getD b.owner []).getD side {}) (blockBuildP b).2.1 0
      omega
    · exact h3 _ _
  · exact h3 _ _

theorem capOk_steps {n side : Nat} :
    ∀ (bl : List BusBlock) (fc : List (List Form) × List (List Nat)), CapOk n fc →
      CapOk n (bl.foldl (blockStep side) fc)
  | [], _, h => h
  | b :: bl, _, h => capOk_steps bl _ (capOk_step h b)

theorem capOk_fcAt (l : Model.LayoutRust) (k : Nat) : CapOk l.tables.length (fcAt l k) := by
  unfold fcAt
  generalize List.range k = r
  induction r using List.reverseRecOn with
  | nil =>
    refine ⟨shp_rep _ _, shp_rep _ _, fun o s => Nat.le_trans ?_ (Nat.le_max_left _ _)⟩
    simp only [List.foldl_nil, List.getD_eq_getElem?_getD, List.getElem?_replicate]
    split
    · simp only [Option.getD_some, List.getElem?_replicate]
      split <;> simp
    · simp
  | append_singleton r s ih =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact capOk_steps _ _ ih

section

open RiscvZkvm.Rv64 Rv64mc.Heap Rv64mc.Heap.Llff

/-- **A capacity of `capsTo` fits a word**, its form in memory. -/
theorem caps_lt {l : Model.LayoutRust} {k j : Nat} {fj : List (List Form)}
    (hf : FMn fj (((sideBlocks l k).take j).foldl (blockStep k) (fcAt l k)).1) (o s : Nat) {M : MachineState}
    {a : Word} {own : List Hole} (h : FormAtH M a ((fj.getD o []).getD s {}) own) :
    ((capsTo l k j).getD o []).getD s 0 < 2 ^ 64 := by
  have hc := (capOk_steps (side := k) ((sideBlocks l k).take j) _ (capOk_fcAt l k)).2.2 o s
  rw [len_mn, ← fmn_getD hf o s, ← len_mn] at hc
  obtain ⟨cap, ptr, buf, ebs, -, -, -, hle, -, hp, -⟩ := h
  simp only [GenF.Layouts.VecUsizeE.byteSize] at hp
  unfold capsTo
  omega

end

end Rv64mc.ProofF.Bus.VerifyBusBalance.Bf
