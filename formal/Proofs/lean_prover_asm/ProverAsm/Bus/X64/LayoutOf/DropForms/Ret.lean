module

public import ProverAsm.Bus.X64.LayoutOf.DropForms.Edge

/-!
# `drop_glue::<[Form]>`: the return

`ret_done`: a `ret` leaf from a cut with no tree block live is `DropFormsPost`: memory outside the
runtime's, the scratch stack and the trees' blocks is as at the entry; the runtime took the blocks
back (its live blocks the entry's others).
-/

namespace ProverAsm.Bus.X64.LayoutOf.DropForms

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutTables ProverAsm.Bus.X64.LayoutTables.Frame
open ProverAsm.Model.Layout.Verifier (FormRs)

set_option Elab.async false

@[expose] public section

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {fs : List FormRs}
  {ns : List (Option Node)} {m0 : MachineData} {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
  {g : Nat → BitVec 64} {st st' : MachineState}

/-- **The return**, every tree block freed. -/
theorem ret_done (hpre : DropFormsPre rt S σ0 fs ns m0) (hS : 80 ≤ S)
    (hA : At2 k m0 80 (Out 80 (treeBlocks ns) σ0 S m0) (Hp σ0 m0) c P g st (dRel σ0 ns)) (hc : Std0 c = true)
    {Sy : SState} (hm : Match (c.envAt k g st.data) Sy st'.data) {a : Sym}
    (hpc : st'.pc = Int64.ofBitVec (a.eval (c.envAt k g st.data))) {lim : List (Nat × Nat × Nat)}
    (hok : exitOk 80 c.toCut Sy a lim = true) (hl : LimF (c.dirty ++ lim) = true)
    (hM : MemL rt σ0 m0 ns [] st.data) : Done rt S σ0 ns m0 st' := by
  have hC := ctx hpre hS
  obtain ⟨hS0, hS1⟩ := hC.stack
  obtain ⟨e1, e2, e3, e4⟩ := hA.exit hm hpc hok
  have hw : writesWithin Sy lim = true := by
    simp only [exitOk, Bool.and_eq_true] at hok; exact hok.2
  have hl2 : LimF lim = true := by
    simp only [LimF, List.all_append, Bool.and_eq_true] at hl ⊢; exact hl.2
  obtain ⟨F, hdf, hp, ⟨σ, σr, ⟨⟨hinv, hla, hgot⟩, hown, hth⟩, h0, h1⟩, -, hhole⟩ :=
    memL_leaf hpre hS hA hc hm hw hl2 hM
  refine ⟨e1, e2, σ, ⟨rtPostFree_saved e3 fun _ h => h, hinv, hla, e4.mono fun p h => ?_, fun p ho => ?_, hgot, hth⟩,
    h0.trans (List.Perm.append_left _ (by simpa using h1.symm)), hdf, hhole⟩
  · rcases h with h | h | h | h
    · exact .inr (.inl (lim_frame hpre hS hA hc hl h).2.2.2.2)
    · exact h.elim .inl fun h => .inr (.inr (.inr h))
    · rcases out_scratch hC h with h | h | h
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr h))
  · rcases hown p ho with h | h | ⟨f, hf, hin⟩
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr ⟨f, live_tree hp (.inr hf), hin⟩)

end

end

end ProverAsm.Bus.X64.LayoutOf.DropForms
