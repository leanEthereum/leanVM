/-
  LeanVM.Compiler.Complete.OfCheck

  A compiled program is checked if every function passes the completeness checks.
-/

module

public import LeanVM.Compiler.Complete.Checked
public import LeanVM.Compiler.Check.Complete.Frame.Addr

/-!
# The conditions of completeness, from `checkC`

`fnConds_of_check`: a function of a compiled program satisfies `FnConds` if `checkC` accepts its placed function and its
temporaries' cells are apart (`tmpsApartB`). Beside the function, `checkC` is given its places, the registered loop
helpers, shared jump tables and constant parameters (`CheckC.Given`): `CheckC.GivenOk` is what is asked of them, for the
program's loop table and the tables its slots hold (`SharedIn`).
-/

namespace LeanVM.Compiler.Complete

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Memory
open LeanVM.Compiler.CheckC (GivenOk checkC)

@[expose] public section

/-- **The completeness checks of a placed function**: its temporaries' cells apart, and `checkC`, rightly given. -/
def CplChecked (loops : Loops) (tables : Tables) (tf : TracedFn) (pf : Placed) : Prop :=
  tmpsApartB tf pf = true ∧ ∃ G, GivenOk loops tables tf pf G ∧ checkC G tf.core pf.fn = true

variable {κ₀ : ℕ} {W : World κ₀} {tables : Tables}

/-- **A checked function of a compiled program satisfies `FnConds`**, if it is a loop helper exactly when named one and
its index is below the tail keys'. -/
theorem fnConds_of_check (hW : W.Compiled) (hsh : SharedIn W.slots tables) {tf : TracedFn} (htf : tf ∈ W.p)
    (hl : isLoopName tf.name = tf.core.loop) (hs : tf.core.id < 2048)
    (hc : ∀ pf, World.PlacedAs W tf pf → CplChecked (loopTable W.p) tables tf pf) : FnConds W tf where
  loopNamed := hl
  short := hs
  tmps := fun pf hpa => (hc pf hpa).1
  tmpIn := fun pf hpa _ ht _ hn =>
    let ⟨_, _, hG, hck⟩ := hc pf hpa
    CheckC.tmp_of_check hck hG.places ht hn
  runs := fun pf hpa p run ha => by
    obtain ⟨-, G, hG, hck⟩ := hc pf hpa
    obtain ⟨b, -, hne, hr, l, hl, hsh⟩ := CheckC.addrPl_of_check hck hG.places ha
    refine ⟨⟨b, fun k hk => (hr k hk).1, l, hl, fun n e he => ⟨(hsh n e he).1, hne⟩⟩, fun n e he => ?_⟩
    obtain ⟨rfl, h2, hn⟩ := hsh n e (Option.some.inj (hl.symm.trans he))
    have := (hr 0 (List.length_pos_iff.mpr hne)).2
    exact ⟨h2, hn, this⟩
  frame := fun pf hpa fp hfp kfps hdr => by
    obtain ⟨hta, G, hG, hck⟩ := hc pf hpa
    exact CheckC.consistent_of_check (CheckC.emitted_of_placedAs hW htf hpa) hta hG hsh hck fp hfp kfps hdr

end
end LeanVM.Compiler.Complete

/-- info: 'LeanVM.Compiler.Complete.fnConds_of_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Compiler.Complete.fnConds_of_check
