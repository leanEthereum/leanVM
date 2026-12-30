/-
  LeanVM.Compiler.Complete.OfCheck

  A compiled program is checked if every function passes the completeness checks.
-/

module

public import LeanVM.Compiler.Complete.Checked
public import LeanVM.Compiler.Check.Complete.Frame.Final

/-!
# The conditions of completeness, from the completeness check

`fnConds_of_check`: a function of a compiled program satisfies `FnConds` if it passes the completeness checks
(`CplChecked`): its temporaries' cells are apart (`tmpsApartB`), and the walk accepts its placed function
(`CheckC.Checked`), given what is right for the program's loop table and the tables its slots hold (`CheckC.GivenOk`).
`cplChecked_of` and `cplChecked_of_check` take the places and the defining instructions as the generated tables have
them (`givenOf`).
-/

namespace LeanVM.Compiler.Complete

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Memory
open LeanVM.Compiler.CheckC (Checked Given GivenOk Tabs checkC)

@[expose] public section

/-- **The completeness checks of a placed function**: its temporaries' cells apart, and the walk, rightly given. -/
def CplChecked (loops : Loops) (slots : Array KVal) (tables : Tables) (tf : TracedFn) (pf : Placed) : Prop :=
  tmpsApartB tf pf = true ∧ ∃ G, GivenOk loops slots tables tf pf G ∧ Checked G tf.core tf.rets pf.fn

variable {κ₀ : ℕ} {W : World κ₀} {tables : Tables}

/-- **A checked function of a compiled program satisfies `FnConds`**, if it is a loop helper exactly when named one and
its index is below the tail keys'. -/
theorem fnConds_of_check (hW : W.Compiled) (hsh : SharedIn W.slots.vals tables) {tf : TracedFn} (htf : tf ∈ W.p)
    (hl : isLoopName tf.name = tf.core.loop) (hs : tf.core.id < 2048)
    (hc : ∀ pf, World.PlacedAs W tf pf → CplChecked (loopTable W.p) W.slots.vals tables tf pf) : FnConds W tf where
  loopNamed := hl
  short := hs
  tmps := fun pf hpa => (hc pf hpa).1
  tmpIn := fun pf hpa _ ht _ hn =>
    let ⟨_, _, hG, hck⟩ := hc pf hpa
    let ⟨_, _, hT, _⟩ := hck.walk
    let ⟨h1, h2, _⟩ := hT.cell hG.places ht hn
    ⟨h1, h2⟩
  runs := fun pf hpa p run ha => by
    obtain ⟨-, G, hG, hck⟩ := hc pf hpa
    obtain ⟨b, -, hne, hr, l, hl, hsh⟩ := CheckC.addrL_ok hG.places _ hck.addr ha
    refine ⟨⟨b, fun k hk => (hr k hk).1, l, hl, fun n e he => ⟨(hsh n e he).1, hne⟩⟩, fun n e he => ?_⟩
    obtain ⟨rfl, h2, hn⟩ := hsh n e (Option.some.inj (hl.symm.trans he))
    have := (hr 0 (List.length_pos_iff.mpr hne)).2
    exact ⟨h2, hn, this⟩
  frame := fun pf hpa fp hfp kfps hdr => by
    obtain ⟨hta, G, hG, hck⟩ := hc pf hpa
    exact CheckC.consistent_of_check (CheckC.emitted_of_placedAs hW htf hpa) hta hG hsh hck fp hfp kfps hdr

/-! ## From the generated tables -/

/-- What the check is given of the function `g`: its places `t`, its defining instructions `tb`, and all that the
program's loop table and jump tables say of it. -/
def givenOf (loops : Loops) (slots : Array KVal) (tables : Tables) (g : FnId) (t : PlaceTable) (tb : Tabs) : Given where
  P := t
  tb := tb
  reg f := (loops[f]?).any (·.registered)
  shared := tables.shared
  kcs := (constsOf loops g).map fun y => (y.1, limbsOf y.2)
  tabs := bif Nat.beq g 1 then slots.toList else []

variable {loops : Loops} {slots : Array KVal} {tf : TracedFn} {pf : Placed} {t : PlaceTable} {tb : Tabs}

/-- **The completeness checks of a function whose places are the table `t`.** -/
theorem cplChecked_of (hta : tmpsApartB tf pf = true) (hl : pf.locs = t.locs)
    (h : Checked (givenOf loops slots tables tf.core.id t tb) tf.core tf.rets pf.fn) :
    CplChecked loops slots tables tf pf :=
  ⟨hta, _, ⟨fun v l h => by rw [hl, t.locs_get]; exact h, fun _ h => h, fun _ h => h, fun _ h => h,
    fun s k h => by
      simp only [givenOf] at h
      cases hm : Nat.beq tf.core.id 1 with
      | true => rw [hm] at h; exact ⟨Nat.eq_of_beq_eq_true hm, by simpa using h⟩
      | false => rw [hm] at h; simp at h⟩, h⟩

/-- The same, by one evaluation. -/
theorem cplChecked_of_check (hta : tmpsApartB tf pf = true) (hl : pf.locs = t.locs)
    (h : checkC (givenOf loops slots tables tf.core.id t tb) tf.core tf.rets pf.fn = true) :
    CplChecked loops slots tables tf pf :=
  cplChecked_of hta hl (CheckC.checked_of_check h)

end
end LeanVM.Compiler.Complete

/-- info: 'LeanVM.Compiler.Complete.fnConds_of_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Compiler.Complete.fnConds_of_check

/-- info: 'LeanVM.Compiler.Complete.cplChecked_of_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Compiler.Complete.cplChecked_of_check
