/-
  Rv64mc.Proof.Bus.BusBalB.PCInv

  The side loop's invariants with no abort (`BusBalB.PartC`) beyond `BusBalT`'s, and the Model and budget steps a
  block takes, with no executor run.

  * The facts the loop needs that `LInvB0` does not carry (`SideX`, `RowsOk`): side `j`'s fingerprints as many as
    its framework's placements (`3`, `3`, `0`: `dot`'s lengths agree), its weights at least its blocks' coordinates
    (`16`, `16`, `1`: `side_weights[slot]`), every `pull` and `count` block's `log_rows` at most the point's length
    (the `push` depth: `point[..log_rows]` and those blocks' placements' `eq_above`). Without them `dot`'s length
    assertion, `panic_bounds_check` at label 917 and `slice_index_fail` at label 913 are reachable from `LInvB0`.
  * The block form (`BFM`): after `i` coordinates of `cs`, at most `CT cs i` terms (`bf_const`, `bf_step`); the
    owner's form after the block (`form_step`): at most `FB k (j + 1)` terms.
  * The budget: a block's `constant`, sixteen `add_scaled`s at `asB 81 5 2`, one at `asB 258 81 2` (`blkB`); a
    side's head and tail (`headB`, `tailB`); three sides within `cS` each (`side_fit`).
  * `LInvB k`: `LInv k`, `TXB` within `cA + cB + k cS`, `ValLenW`, `DepthW`, `PtLenW`, `LayM`, `SideX`, the forms
    `FormsM` at `FB k 0` and their count `6`.

  ## Main definitions

  * `SideX`, `RowsOk`, `BFM`, `blkB`, `headB`, `tailB`, `FormsH`, `LInvB`

  ## Main results

  * `coord_ok`, `bf_const`, `bf_step`, `form_step`, `inner_le`, `outer_le`, `ct_le`, `side_fit`, `linvB_zero`,
    `oinvB_of`
-/

import Rv64mc.Proof.Bus.BusBalB.PCForms

namespace Rv64mc.Proof.Bus.BusBalB.PC

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Spec.Layout
open Rv64mc.Proof.Layout.AddScaledVals (SelfV)
open Rv64mc.Proof.Layout.AddScaledBG (asB asB_mono length_addScaled mono_addScaled)
open Rv64mc.Proof.Layout.LayoutOkB (FormIdxOk LayoutOkI blockShape shapeTerms)
open Rv64mc.Proof.Layout.FormIdxGlue (formIdxOk_addScaled formIdxOk_constant)
open Rv64mc.Proof.Bus.BusBalT (LInv OInv FSep BusFormsT)
open LeanVM.Protocol.Verifier (Form BusBlock)
open LeanVM.Parameters (E)

variable {env : Env}

/-! ## A block's Model steps -/

/-- **A coordinate of block `j` of side `k`**: at most `5` terms, monomials at most `2` long, reading only the
    owner's `TABLE_WIDTHS` columns. -/
theorem coord_ok {l : Model.LayoutRust} (h : LayoutOkI l) {k j : Nat} (hk : k < 3) (hj : j < (sideBl l k).length)
    {c : Form} (hc : c ∈ (sideBl l k)[j].coordinates) :
    c.terms.length ≤ 5 ∧ (∀ t ∈ c.terms, t.1.length ≤ 2) ∧ FormIdxOk (wOf (sideBl l k)[j].owner) c := by
  obtain ⟨-, -, hcs⟩ := blk_bounds h hj
  have hb : (sideBl l k)[j] ∈ l.push ++ l.pull ++ l.count := by
    have hm := List.getElem_mem hj
    match k, hk with
    | 0, _ => exact List.mem_append_left _ (List.mem_append_left _ hm)
    | 1, _ => exact List.mem_append_left _ (List.mem_append_right _ hm)
    | 2, _ => exact List.mem_append_right _ hm
  have hi := h.idx _ hb c hc
  rw [h.tables_width hb] at hi
  exact ⟨(hcs c hc).1, (hcs c hc).2, hi⟩

/-- **The block form**, at `a`: a `self` value over `[Nc, NEXT)` with at most `CT cs i` terms, monomials at most
    `2` long, reading only the first `w` columns. -/
def BFM (env : Env) (Nc a : Word) (M : MachineState) (w : Nat) (cs : List Form) (i : Nat) : Prop :=
  ∃ bf : Form, SelfV env Nc a M bf.terms ∧ bf.terms.length ≤ CT cs i ∧
    (∀ x ∈ bf.terms, x.1.length ≤ 2) ∧
    FormIdxOk w bf

/-- **After `constant`**: the constant form, one term with no column. -/
theorem bf_const {Nc a : Word} {M : MachineState} {w : Nat} {cs : List Form} {v : E}
    (h : FormIn Nc (env.next M) M a (Model.constantRust v)) : BFM env Nc a M w cs 0 := by
  refine ⟨Model.constantRust v, ⟨h, fun t ht => ?_⟩, by simp [CT, Model.constantRust], ?_,
    formIdxOk_constant w v⟩
  · simp only [Model.constantRust, List.length_cons, List.length_nil] at ht
    obtain rfl : t = 0 := by omega
    exact ⟨by simp [Model.constantRust], .inl (by simp [Model.constantRust])⟩
  · intro x hx; simp only [Model.constantRust, List.mem_singleton] at hx; subst hx; simp

/-- **One coordinate added** to the block form: its bounds at `i + 1`. -/
theorem bf_step {f : Form} {w i : Nat} {cs : List Form} (hi : i < cs.length) (hf : f.terms.length ≤ CT cs i)
    (hm : ∀ x ∈ f.terms, x.1.length ≤ 2) (hx : FormIdxOk w f) (hcm : ∀ t ∈ cs[i].terms, t.1.length ≤ 2)
    (hcx : FormIdxOk w cs[i]) (wt : E) :
    (Model.addScaledRust f ⟨cs[i].terms⟩ wt).terms.length ≤ CT cs (i + 1) ∧
      (∀ x ∈ (Model.addScaledRust f ⟨cs[i].terms⟩ wt).terms, x.1.length ≤ 2) ∧
      FormIdxOk w (Model.addScaledRust f ⟨cs[i].terms⟩ wt) := by
  refine ⟨?_, mono_addScaled wt hm hcm, formIdxOk_addScaled hx hcx wt⟩
  have := length_addScaled f cs[i].terms wt
  rw [CT_succ hi]; omega

/-- **The block form added to its owner's form** of side `k`: its bounds at block `j + 1`. -/
theorem form_step {f bf : Form} {k j o w : Nat} {cs : List Form} (hj : j < (shp k).length)
    (hsh : (cs, o) = (shp k)[j]) (hf : f.terms.length ≤ FB k j o k) (hbf : bf.terms.length ≤ CT cs cs.length)
    (hm : ∀ x ∈ f.terms, x.1.length ≤ 2) (hbm : ∀ x ∈ bf.terms, x.1.length ≤ 2) (hx : FormIdxOk w f)
    (hbx : FormIdxOk w bf) (sel : E) :
    (Model.addScaledRust f ⟨bf.terms⟩ sel).terms.length ≤ FB k (j + 1) o k ∧
      (∀ x ∈ (Model.addScaledRust f ⟨bf.terms⟩ sel).terms, x.1.length ≤ 2) ∧
      FormIdxOk w (Model.addScaledRust f ⟨bf.terms⟩ sel) := by
  refine ⟨?_, mono_addScaled sel hm hbm, formIdxOk_addScaled hx hbx sel⟩
  have hl := length_addScaled f bf.terms sel
  have e := FB_step (k := k) (j := j) (o := o) (s := k) hj
  have h2 : (shp k)[j].2 = o := by rw [← hsh]
  have e' : FB k (j + 1) o k = FB k j o k + CT cs cs.length := by
    rw [e, CT_full cs o, hsh]; simp [h2]
  omega

/-- **The other forms' bounds** do not drop at the next block. -/
theorem fb_le_succ {k j o s : Nat} (hj : j < (shp k).length) : FB k j o s ≤ FB k (j + 1) o s := by
  rw [FB_step hj]; omega

/-! ## The budget -/

/-- **A block's heap**: `constant`, sixteen `add_scaled`s into the block form, one into the owner's form. -/
def blkB : Nat := 47 + 16 * asB 81 5 2 + asB 258 81 2

/-- **A side's head**: the three tables' `alloc` and `reserve`, an `eq_above` per placement. -/
def headB : Nat :=
  2 * (16 * 3 + 7) + 2 * ((3 * 3 + 8) * 16 + 7) + 3 * 4192 + (16 * 51 + 7) + ((3 * 51 + 8) * 16 + 7) + 51 * 4192

/-- **A side's tail**: `grow_one` of the totals, at most two pushed. -/
def tailB : Nat := (3 * 2 + 9) * 16 + 7

/-- **Each side within `cS`**: its head, `51` blocks and its tail. -/
theorem side_fit : headB + 51 * blkB + tailB ≤ cS := by
  unfold headB blkB tailB cS asB; norm_num

/-- `add_scaled` into the block form, within `asB 81 5 2`. -/
theorem inner_le {F O : Nat} (hF : F ≤ 81) (hO : O ≤ 5) : asB F O 2 ≤ asB 81 5 2 := asB_mono hF hO (Nat.le_refl _)

/-- `add_scaled` into the owner's form, within `asB 258 81 2`. -/
theorem outer_le {F O : Nat} (hF : F ≤ 258) (hO : O ≤ 81) : asB F O 2 ≤ asB 258 81 2 :=
  asB_mono hF hO (Nat.le_refl _)

/-- The block form's terms at most `81`, every coordinate at most `5` terms and at most `16` of them. -/
theorem ct_le {cs : List Form} (h : ∀ c ∈ cs, c.terms.length ≤ 5) {i : Nat} (hi : i ≤ 16) : CT cs i ≤ 81 := by
  have := CT_le h i; omega

/-! ## The side loop's head with no abort -/

/-- The forms' header (`sp + 0x298`). -/
abbrev FHt (top : Word) : Word := top + 18446744073709551128#64

/-- **The forms at the side loop's head, side `k`**: six of them, as Model values at the bounds `FB k 0`, at or
    above `NEXT` at the entry. -/
def FormsH (env : Env) (top : Word) (m M : MachineState) (k : Nat) : Prop :=
  (vecLen M (FHt top)).toNat = 6 ∧ FormsM env (env.next m) (env.next M) M (vecPtr M (FHt top)) (FB k 0)

/-- **`OInvB` from `OInv`**, `TXB` within `bbB` and the forms as Model values. -/
theorem oinvB_of {ret top : Word} {regs : Reg → Word} {m : MachineState} {R : Reg → Word} {M : MachineState}
    {lo W : Word} {B : Nat → Nat → Nat} (h : OInv env ret top regs m R M) (hT : TXB env regs m bbB M)
    (h6 : (vecLen M (FHt top)).toNat = 6) (hF : FormsM env lo W M (vecPtr M (FHt top)) B) :
    OInvB env ret top regs m R M := by
  have hBF := h.2.2.2.2.2.2.2.1
  rw [h6] at hBF
  exact ⟨h, hT, formsOut_of h6 hBF hF⟩

end Rv64mc.Proof.Bus.BusBalB.PC


/-- info: 'Rv64mc.Proof.Bus.BusBalB.PC.form_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.BusBalB.PC.form_step

/-- info: 'Rv64mc.Proof.Bus.BusBalB.PC.side_fit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.BusBalB.PC.side_fit
