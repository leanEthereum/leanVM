module

public import ProverAsm.Bus.X64.LayoutOf.Tail.TableDrop.VecForms.Table
public import ProverAsm.Bus.X64.LayoutOf.DropForms.Desc
public import ProverAsm.Heavy

/-!
# `drop_glue::<Vec<Form>>`: a step of a descent

`desc_step`: a walk of one leaf that loads a descent's node's first child, as in `DropForms/Desc.lean`.
-/

namespace ProverAsm.Bus.X64.LayoutOf.Tail.VecForms

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutTables ProverAsm.Bus.X64.LayoutTables.Frame
open ProverAsm.Bus.X64.LayoutOf.DyingNext (NodeD Live nodeD_succ gOf_some gOf_none gOf_cut lookup_none)
open ProverAsm.Bus.X64.LayoutOf.DropForms
open ProverAsm.Model.Layout.Verifier (FormRs)
open ProverX64V3Clmul.Verifier.LayoutFormVec4

set_option Elab.async false

@[expose] public section

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {fs : List FormRs}
  {ns : List (Option Node)} {m0 : MachineData} {A B : Cut2} {P P' : (Nat → BitVec 64) → MachineData → Prop}
  {g : Nat → BitVec 64} {st st' : MachineState}

/-- **One step of a descent** whose walk is the one leaf. -/
theorem desc_step (hp : Placed code k) (hpre : DropFormsPre rt S σ0 fs ns m0) (hS : 80 ≤ S)
    (hA : At2 k m0 80 (Out 80 (treeBlocks ns) σ0 S m0) (Hp σ0 m0) A P g st (dRel σ0 ns)) (hA0 : Std0 A = true)
    {Sy : SState} (hw : run code (jumpTable code) cuts A.i A.S = some [⟨[], Sy, .at B.i⟩])
    (hok : edgeOk2 [(19, .load 2 544 8)] A B 2 Sy [] = true)
    (hcov : (A.dirty ++ []).all (covered [(19, .load 2 544 8)] [] A B) = true)
    (hww : writesWithin Sy [] = true) (hA2 : (A.regions g)[2]? = some (g 19, 552)) {nB : Nat}
    (hBrs : B.rs = [(17, 88), (18, 8), (19, nB)]) (hBb : B.born = [2]) (hBro : B.ro = [1, 2])
    (hal : B.aliases = []) (hbd : B.bounds = []) (hnB : 0 < nB ∧ nB ≤ 552)
    {bs F L : List (BitVec 64 × Nat)} {tgt : BitVec 64 × Nat} {r : Nat}
    (hND : NodeD m0.dmem bs F tgt (r + 1) (g 19)) (hn0 : r = 0 → nB ≤ 544)
    (hM : MemL rt σ0 m0 ns L st.data) (hL : ∀ b, Live bs F b → b ∈ L)
    (hP' : ∀ (g' : Nat → BitVec 64) (d' : MachineData),
      (∀ L', MemL rt σ0 m0 ns L' st.data → MemL rt σ0 m0 ns L' d') →
      (∀ j, j ≠ 19 → g' j = g j) → NodeD m0.dmem bs F tgt r (g' 19) → P' g' d') :
    Eventually (step1 Host.exe) (fun st' => ∃ g', At2 k m0 80 (Out 80 (treeBlocks ns) σ0 S m0) (Hp σ0 m0) B P'
      g' st' (dRel σ0 ns) ∧ ∀ j, j ≠ 19 → g' j = g j) st := by
  have hg : ∀ j, j ≠ 19 → gOf [(19, .load 2 544 8)] (A.envAt k g st.data) j = g j := fun j hj =>
    gOf_cut (lookup_none (by simp; omega))
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) hw ⟨trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, _, hpc⟩ => .done _ ⟨_, ?_, hg⟩, trivial⟩
  exact desc_leaf hpre hS hA hA0 hm hpc (by simp) (by simp) hok hcov hww hA2 hBrs hBb hBro hal hbd hnB hND
    hn0 hM hL fun hM' hN => hP' _ _ hM' hg hN

end

end

end ProverAsm.Bus.X64.LayoutOf.Tail.VecForms
