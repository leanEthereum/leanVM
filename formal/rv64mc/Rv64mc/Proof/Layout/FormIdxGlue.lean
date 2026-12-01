/-
  Rv64mc.Proof.Layout.FormIdxGlue

  What `table_sumcheck` (54) needs to meet `Form::evaluate`'s ghost-free no-abort precondition
  (`FormEvaluateBG.PreG`) from facts that exist, in three steps:

  * memory to `ESumFormB.IdxOk`: a `Form` in memory (`FormIn` with its buffers below `NEXT`, so `LiveFormAt`) holds
    `ESumFormModel.termsW f` (`termDataE_of_formIn`, with the length word), and `LayoutOkB.FormIdxOk w f` gives
    `IdxOk (termsW f) cs` for a column of at least `w` elements (`idxOk_termsW`); with the caller's `PreT`, column
    and length facts, `FormEvaluateB.PreB` (`preB_of_formIn`) and `PreG` (`preG_of_formIn`);
  * Model: `FormIdxOk w` is kept by `constant`, `add_scaled` and `+` (`formIdxOk_constant`, `formIdxOk_addScaled`,
    `formIdxOk_add`), so by a block's form (`formIdxOk_blockForm`), and row-wise by `verify_bus_balance`'s side
    steps (`rowsIdxOk_sideStep`, `rowsIdxOk_foldl_sideStep`); every bus block of `build_layout`'s value reads only
    its owner's columns (`busBlocksRust_idxOk`, `buildLayoutRust_idxOk`);
  * memory over a `Vec<Form>`: each element of a `FormsAt` is a `LiveFormAt` (`formsAt_get`), so `PreG` holds at
    each (`preG_of_formsAt`).

  ## Main results

  * `termDataE_of_formIn`, `idxOk_termsW`, `preB_of_formIn`, `preG_of_formIn`, `formsAt_get`, `preG_of_formsAt`
  * `formIdxOk_constant`, `formIdxOk_addTerm`, `formIdxOk_addScaled`, `formIdxOk_add`, `formIdxOk_blockForm`,
    `rowsIdxOk_sideStep`, `rowsIdxOk_foldl_sideStep`, `busBlocksRust_idxOk`, `buildLayoutRust_idxOk`
-/

import Rv64mc.Proof.Layout.FormEvaluateBG
import Rv64mc.Proof.Field.ESumFormModel
import Rv64mc.Proof.Layout.LayoutOkB
import Rv64mc.Spec.Bus.Repr

namespace Rv64mc.Proof.Layout.FormIdxGlue

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Layout Rv64mc.Spec.Bus
open Rv64mc.Proof.Field.ESumFormWE (TermDataE)
open Rv64mc.Proof.Field.ESumFormB (IdxOk)
open Rv64mc.Proof.Field.ESumFormModel (termsW)
open Rv64mc.Proof.Layout.LayoutOkB (FormIdxOk)
open LeanVM.Protocol.Verifier (Form BusBlock)
open LeanVM.Parameters (E)

/-! ## Memory to `IdxOk` -/

/-- **A `Form` in memory holds `termsW f`** for `Form::evaluate`'s sum, its buffers below `NEXT`, and its length
    word is the terms' count. -/
theorem termDataE_of_formIn {env : Env} {top lo hi a : Word} {m : MachineState} {f : Form}
    (h : FormIn lo hi m a f) (hhi : hi.toNat ≤ (env.next m).toNat) :
    TermDataE env top m (vecPtr m a) (termsW f) ∧ (vecLen m a).toNat = (termsW f).length := by
  obtain ⟨q, cap, hv, -⟩ := h
  have hel := hv.elems
  have hlen : (termsW f).length = f.terms.length := List.length_map ..
  have hL : (vecLen m a).toNat = (termsW f).length := by
    rw [hv.len_eq, hlen, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by have := hv.len_le; have := hv.cap_lt; omega)
  rw [hv.ptr_eq]
  have hnx := (env.next m).isLt
  refine ⟨⟨by rw [hlen]; exact hel.1, fun j hj => ?_, fun j hj => ?_, fun j hj => ?_, fun j hj => ?_,
    fun j hj => ?_⟩, hL⟩
  all_goals
    rw [hlen] at hj
    obtain ⟨q', cap', hv', hb', he'⟩ := hel.2 j hj
    simp only [termsW, List.getElem_map]
  · have hw := hv'.elems
    rw [← hv'.ptr_eq] at hw
    exact hw
  · rw [List.length_map]
    exact hv'.len_eq
  · rw [List.length_map]
    have hp : vecPtr m (q + BitVec.ofNat 64 (40 * j)) = q' := hv'.ptr_eq
    unfold vecPtr at hp
    rw [hp]
    have hl := hv'.len_le
    rcases hb' with h0 | ⟨-, h2⟩
    · left; omega
    · right; exact ⟨.inl (by omega), by omega⟩
  · have e := he'.1
    simp only [Layouts.VecUsizeE.f1, Layouts.E.c0, BitVec.add_zero] at e
    exact e
  · have e := he'.2
    rw [BitVec.add_assoc] at e
    exact e

/-- **A form reading only the first `w` columns indexes a column of at least `w` elements.** -/
theorem idxOk_termsW {w : Nat} {f : Form} {cs : List Model.Limbs} (h : FormIdxOk w f) (hw : w ≤ cs.length) :
    IdxOk (termsW f) cs := by
  intro j hj x hx
  simp only [termsW, List.getElem_map, List.mem_map] at hx
  obtain ⟨i, hi, rfl⟩ := hx
  have hj' : j < f.terms.length := by simpa [termsW] using hj
  have := h _ (List.getElem_mem hj') i hi
  rw [BitVec.toNat_ofNat]
  exact lt_of_le_of_lt (Nat.mod_le _ _) (by omega)

/-- **`Form::evaluate`'s no-abort precondition at a form in memory**: the safety precondition `PreT`, the form's
    pointer and length in `a0`, `a1`, a column of at least `w` elements in `a2`, `a3`, owned by the caller. -/
theorem preB_of_formIn {env : Env} {regs : Reg → Word} {m : MachineState} {lo hi a : Word} {f : Form} {w : Nat}
    {cs : List Model.Limbs} (hT : FormEvaluateT.PreT env regs m) (hp : regs .x10 = vecPtr m a)
    (hl : regs .x11 = vecLen m a) (hf : FormIn lo hi m a f) (hhi : hi.toNat ≤ (env.next m).toNat)
    (hidx : FormIdxOk w f) (hcs : EListAt m (regs .x12) cs) (hlen : regs .x13 = BitVec.ofNat 64 cs.length)
    (hw : w ≤ cs.length) (ho : env.Owned m (regs .x2) (regs .x12) (16 * cs.length)) :
    FormEvaluateB.PreB env (termsW f) cs regs m := by
  obtain ⟨htd, hn⟩ := termDataE_of_formIn (top := regs .x2) hf hhi
  rw [← hp] at htd
  rw [← hl] at hn
  exact ⟨⟨hT, hn, htd, hcs, hlen, ho⟩, idxOk_termsW hidx hw⟩

/-- `preB_of_formIn`, as the ghost-free precondition. -/
theorem preG_of_formIn {env : Env} {regs : Reg → Word} {m : MachineState} {lo hi a : Word} {f : Form} {w : Nat}
    {cs : List Model.Limbs} (hT : FormEvaluateT.PreT env regs m) (hp : regs .x10 = vecPtr m a)
    (hl : regs .x11 = vecLen m a) (hf : FormIn lo hi m a f) (hhi : hi.toNat ≤ (env.next m).toNat)
    (hidx : FormIdxOk w f) (hcs : EListAt m (regs .x12) cs) (hlen : regs .x13 = BitVec.ofNat 64 cs.length)
    (hw : w ≤ cs.length) (ho : env.Owned m (regs .x2) (regs .x12) (16 * cs.length)) :
    FormEvaluateBG.PreG env regs m :=
  FormEvaluateBG.preG_iff.2 ⟨_, _, preB_of_formIn hT hp hl hf hhi hidx hcs hlen hw ho⟩

/-! ## Over a `Vec<Form>` -/

/-- **Each element of a `Vec<Form>` of live forms is a live form**, at its 24-byte slot of the buffer. -/
theorem formsAt_get {env : Env} {m : MachineState} {a : Word} {fs : List Form} (h : FormsAt env m a fs) {k : Nat}
    (hk : k < fs.length) : LiveFormAt env m (vecPtr m a + BitVec.ofNat 64 (24 * k)) fs[k] := by
  obtain ⟨ptr, cap, hv, -⟩ := h
  rw [hv.ptr_eq]
  exact hv.elems k hk

/-- **`Form::evaluate`'s no-abort precondition at the `k`-th form of a `Vec<Form>`** whose forms all read only the
    first `w` columns. -/
theorem preG_of_formsAt {env : Env} {regs : Reg → Word} {m : MachineState} {a : Word} {fs : List Form} {k w : Nat}
    {cs : List Model.Limbs} (hfs : FormsAt env m a fs) (hk : k < fs.length) (hidx : ∀ f ∈ fs, FormIdxOk w f)
    (hT : FormEvaluateT.PreT env regs m) (hp : regs .x10 = vecPtr m (vecPtr m a + BitVec.ofNat 64 (24 * k)))
    (hl : regs .x11 = vecLen m (vecPtr m a + BitVec.ofNat 64 (24 * k))) (hcs : EListAt m (regs .x12) cs)
    (hlen : regs .x13 = BitVec.ofNat 64 cs.length) (hw : w ≤ cs.length)
    (ho : env.Owned m (regs .x2) (regs .x12) (16 * cs.length)) :
    FormEvaluateBG.PreG env regs m :=
  preG_of_formIn hT hp hl (formsAt_get hfs hk) (Nat.le_refl _) (hidx _ (List.getElem_mem hk)) hcs hlen hw ho

/-! ## The Model's form builders keep `FormIdxOk` -/

theorem formIdxOk_constant (w : Nat) (v : E) : FormIdxOk w (Model.constantRust v) := by
  intro t ht i hi
  simp only [Model.constantRust, List.mem_singleton] at ht
  subst ht
  simp at hi

/-- One term of `add_scaled`: the terms' monomials and the new one. -/
theorem formIdxOk_addTerm {w : Nat} {terms : List (List Nat × E)} {mono : List Nat} {c : E}
    (h : ∀ t ∈ terms, ∀ i ∈ t.1, i < w) (hm : ∀ i ∈ mono, i < w) :
    ∀ t ∈ Model.addTermRust terms mono c, ∀ i ∈ t.1, i < w := by
  have hle := Model.partitionPointRust_le terms fun t ↦ decide (t.1 < mono)
  have hins : ∀ t ∈ terms.insertIdx (Model.partitionPointRust terms fun t ↦ decide (t.1 < mono)) (mono, c),
      ∀ i ∈ t.1, i < w := by
    intro t ht
    rcases (List.mem_insertIdx hle).1 ht with rfl | ht
    · exact hm
    · exact h t ht
  unfold Model.addTermRust
  dsimp only
  split
  · next m c' hget =>
    split
    · intro t ht
      rcases List.mem_or_eq_of_mem_set ht with ht | rfl
      · exact h t ht
      · exact fun i hi => h _ (List.mem_of_getElem? hget) i hi
    · exact hins
  · exact hins

/-- **`add_scaled` keeps `FormIdxOk`.** -/
theorem formIdxOk_addScaled {w : Nat} {f g : Form} (hf : FormIdxOk w f) (hg : FormIdxOk w g) (x : E) :
    FormIdxOk w (Model.addScaledRust f g x) := by
  unfold Model.addScaledRust FormIdxOk
  dsimp only
  have key : ∀ (os : List (List Nat × E)), (∀ t ∈ os, ∀ i ∈ t.1, i < w) →
      ∀ acc : List (List Nat × E), (∀ t ∈ acc, ∀ i ∈ t.1, i < w) →
      ∀ t ∈ os.foldl (fun terms t ↦ Model.addTermRust terms t.1 (x * t.2)) acc, ∀ i ∈ t.1, i < w := by
    intro os
    induction os with
    | nil => intro _ acc h; exact h
    | cons o os ih =>
      intro hos acc hacc
      exact ih (fun t ht => hos t (List.mem_cons_of_mem _ ht)) _
        (formIdxOk_addTerm hacc (hos o (List.mem_cons_self ..)))
  exact key g.terms hg f.terms hf

theorem formIdxOk_add {w : Nat} {f g : Form} (hf : FormIdxOk w f) (hg : FormIdxOk w g) :
    FormIdxOk w (Model.addRust f g) :=
  formIdxOk_addScaled hf hg 1

/-- **A block's form reads only the columns its coordinates read.** -/
theorem formIdxOk_blockForm {w : Nat} {b : BusBlock} (h : ∀ c ∈ b.coordinates, FormIdxOk w c)
    (sw : List E) (sb : E) : FormIdxOk w (Model.blockFormRust b sw sb) := by
  unfold Model.blockFormRust
  have key : ∀ (cs : List (Form × Nat)), (∀ p ∈ cs, FormIdxOk w p.1) → ∀ acc, FormIdxOk w acc →
      FormIdxOk w (cs.foldl (fun form (cs : Form × Nat) ↦ Model.addScaledRust form cs.1 (sw.getD cs.2 0)) acc) := by
    intro cs
    induction cs with
    | nil => intro _ acc h; exact h
    | cons p cs ih =>
      intro hcs acc hacc
      exact ih (fun q hq => hcs q (List.mem_cons_of_mem _ hq)) _
        (formIdxOk_addScaled hacc (hcs p (List.mem_cons_self ..)) _)
  exact key _ (fun p hp => h p.1 (List.fst_mem_of_mem_zipIdx hp)) _ (formIdxOk_constant w sb)

/-- **`verify_bus_balance`'s side step keeps every row's forms reading only that row's columns** (`W k` for row
    `k`), for a block reading only its owner's columns. -/
theorem rowsIdxOk_sideStep {W : Nat → Nat} {tables : List Model.TableRust} {point : List E} {side : Nat}
    {sw : List E} {beta : E} {acc : List (List Form) × E} {sb : E × BusBlock}
    (h : ∀ k (hk : k < acc.1.length), ∀ f ∈ acc.1[k], FormIdxOk (W k) f)
    (hb : ∀ c ∈ sb.2.coordinates, FormIdxOk (W sb.2.owner) c) :
    ∀ k (hk : k < (Model.sideStepRust tables point side sw beta acc sb).1.length),
      ∀ f ∈ (Model.sideStepRust tables point side sw beta acc sb).1[k], FormIdxOk (W k) f := by
  intro k hk f hf
  simp only [Model.sideStepRust, List.length_modify] at hk hf
  rw [List.getElem_modify] at hf
  split at hf
  · next he =>
    subst he
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hf
    rw [List.getElem_modify]
    split
    · exact formIdxOk_addScaled (h _ hk _ (List.getElem_mem _)) (formIdxOk_blockForm hb _ _) _
    · exact h _ hk _ (List.getElem_mem _)
  · exact h k hk f hf

/-- `rowsIdxOk_sideStep` over a side's blocks. -/
theorem rowsIdxOk_foldl_sideStep {W : Nat → Nat} {tables : List Model.TableRust} {point : List E} {side : Nat}
    {sw : List E} {beta : E} (sbs : List (E × BusBlock))
    (hb : ∀ sb ∈ sbs, ∀ c ∈ sb.2.coordinates, FormIdxOk (W sb.2.owner) c) :
    ∀ acc : List (List Form) × E, (∀ k (hk : k < acc.1.length), ∀ f ∈ acc.1[k], FormIdxOk (W k) f) →
      ∀ k (hk : k < (sbs.foldl (Model.sideStepRust tables point side sw beta) acc).1.length),
        ∀ f ∈ (sbs.foldl (Model.sideStepRust tables point side sw beta) acc).1[k], FormIdxOk (W k) f := by
  induction sbs with
  | nil => intro acc h; exact h
  | cons sb sbs ih =>
    intro acc hacc
    exact ih (fun s hs => hb s (List.mem_cons_of_mem _ hs)) _
      (rowsIdxOk_sideStep hacc (hb sb (List.mem_cons_self ..)))

/-! ## The layout's blocks -/

theorem foldl_inv {α β : Type} (P : α → Prop) (f : α → β → α) (Z : List β)
    (hz : ∀ acc, ∀ x ∈ Z, P acc → P (f acc x)) : ∀ acc, P acc → P (Z.foldl f acc) := by
  induction Z with
  | nil => intro acc h; exact h
  | cons x Z ih =>
    intro acc h
    exact ih (fun acc y hy ↦ hz acc y (List.mem_cons_of_mem _ hy)) _ (hz acc x (List.mem_cons_self ..) h)

theorem tablesRust_getD_opcode :
    ∀ t ∈ Model.tablesRust, (Model.tablesRust.getD t.opcode default).width = t.width := by
  decide +kernel

/-- **Every bus block of `tablesRust` reads only its owner's columns**: a flush of the owner's, or one count
    column. -/
theorem busBlocksRust_idxOk (hs : List Nat) (rows : List (BitVec 64)) :
    ∀ b ∈ (Model.busBlocksRust Model.tablesRust hs rows).1 ++ (Model.busBlocksRust Model.tablesRust hs rows).2.1 ++
      (Model.busBlocksRust Model.tablesRust hs rows).2.2,
      ∀ c ∈ b.coordinates, FormIdxOk (Model.tablesRust.getD b.owner default).width c := by
  intro b hb
  unfold Model.busBlocksRust at hb
  refine foldl_inv (fun acc : List BusBlock × List BusBlock × List BusBlock ↦ ∀ b ∈ acc.1 ++ acc.2.1 ++ acc.2.2,
      ∀ c ∈ b.coordinates, FormIdxOk (Model.tablesRust.getD b.owner default).width c)
    _ _ ?_ ([], [], []) (by simp) b hb
  rintro acc ⟨⟨t, h⟩, r⟩ hx hP b hb c hc
  have ht : t ∈ Model.tablesRust := (List.of_mem_zip (List.of_mem_zip hx).1).1
  have hw := tablesRust_getD_opcode _ ht
  simp only [List.mem_append, List.mem_map] at hb
  rcases hb with ((hb | ⟨cs, hcs, rfl⟩) | hb | ⟨cs, hcs, rfl⟩) | hb | ⟨l, hl, rfl⟩
  · exact hP b (by simp [hb]) c hc
  · rw [hw]; exact LayoutOkB.tablesRust_idxOk _ ht cs (by simp [hcs]) c hc
  · exact hP b (by simp [hb]) c hc
  · rw [hw]; exact LayoutOkB.tablesRust_idxOk _ ht cs (by simp [hcs]) c hc
  · exact hP b (by simp [hb]) c hc
  · rw [hw]
    simp only [List.mem_singleton] at hc
    subst hc
    intro t' htm i hi
    simp only [Model.colRust, List.mem_singleton] at htm
    subst htm
    simp only [List.mem_singleton] at hi
    subst hi
    exact LayoutOkB.tablesRust_countColumns _ ht _ hl

/-- **Every bus block of `build_layout`'s value reads only its owner table's columns.** -/
theorem buildLayoutRust_idxOk {len : Nat} {lm : BitVec 64} {rows : List (BitVec 64)} {l : Model.LayoutRust}
    (h : Model.buildLayoutRust len lm rows = some l) :
    ∀ b ∈ l.push ++ l.pull ++ l.count, ∀ c ∈ b.coordinates,
      FormIdxOk (l.tables.getD b.owner default).width c := by
  unfold Model.buildLayoutRust at h
  cases hs : Model.log2StrictRust (BitVec.ofNat 64 len) with
  | none => rw [hs] at h; cases h
  | some logLength =>
    rw [hs] at h
    simp only [Option.bind_eq_bind, Option.bind_some] at h
    split_ifs at h with hc
    simp only [Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨ps, -, rfl⟩ := h
    exact busBlocksRust_idxOk _ _

end Rv64mc.Proof.Layout.FormIdxGlue

/-- info: 'Rv64mc.Proof.Layout.FormIdxGlue.preG_of_formsAt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Layout.FormIdxGlue.preG_of_formsAt

/-- info: 'Rv64mc.Proof.Layout.FormIdxGlue.rowsIdxOk_foldl_sideStep' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Layout.FormIdxGlue.rowsIdxOk_foldl_sideStep

/-- info: 'Rv64mc.Proof.Layout.FormIdxGlue.buildLayoutRust_idxOk' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Layout.FormIdxGlue.buildLayoutRust_idxOk
