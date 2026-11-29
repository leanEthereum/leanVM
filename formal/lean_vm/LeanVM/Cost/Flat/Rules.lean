module

public import LeanVM.Cost.Rules
public meta import LeanVM.Cost.Compiler
public meta import Lean.Elab.Command

/-!
# A compiler rule for the flat encoders: the layers of a leanSPHINCS signature

A signature's layers are a dependent function of the layer
(`(layer : Sphincs.Layer) → Sphincs.LayerSignature layer`), encoded as the array of their values
(`Cost/Machine.lean`). The compiler reads a function of `Fin n` held as data at an index only when
its values' type does not depend on the index (`Rule.finFunApp`), so a layer is read through
`layerAt`, a function of its own whose body is that entry (`layerAtBody`, `layerAt_runs`):
`cost_layer_at name` registers it as compiled function `name` at the next free index, and
`layers_eq_layerAt` (registered with `cost_rewrite` by the module that compiles it) sends
`σ.layers i` there.
-/

namespace LeanVM.Cost.Flat

open LeanVM.Cost

@[expose] public section

/-- Layer `i` of a leanSPHINCS signature. -/
def layerAt (σ : Sphincs.Signature) (i : Sphincs.Layer) : Sphincs.LayerSignature i := σ.layers i

theorem layers_eq_layerAt (σ : Sphincs.Signature) (i : Sphincs.Layer) :
    σ.layers i = layerAt σ i := rfl

/-- `layerAt`'s code: entry `i` of the signature's layers, its field `2`. -/
def layerAtBody : Term :=
  .primitive .arrayGet [.field 2 (.position 0), .position 1, .literal (.constructor 0 [])]

/-- **`layerAt`'s run**, as function `j` of a program holding its body: price `5`. -/
theorem layerAt_runs (P : MachineProgram) (j : ℕ) (hP : Includes P [(j, layerAtBody)])
    (σ : Sphincs.Signature) (i : Sphincs.Layer) :
    RunsBody P j [encodeValue σ, encodeValue i] (encodeValue (layerAt σ i)) 5 := by
  refine RunsBody.intro (hP.get (List.mem_singleton_self _)) ?_
  have h0 : Runs P [encodeValue σ, encodeValue i] (.field 2 (.position 0))
      (.array (Array.ofFn fun l ↦ encodeValue (σ.layers l))) 2 :=
    Runs.field (Runs.var rfl) rfl
  refine (Runs.op (RunsList.cons h0 (RunsList.cons (Runs.var rfl)
    (RunsList.cons (Runs.val _) RunsList.nil))) (o := .arrayGet) (v := encodeValue (layerAt σ i))
    (d := 1) ?_).cost_eq rfl
  show PrimitiveOperation.apply .arrayGet [_, .nat i.val, _] = _
  simp [PrimitiveOperation.apply, layerAt]

end

end LeanVM.Cost.Flat

public meta section

namespace LeanVM.Cost.Flat

open Lean Meta Elab LeanVM.Cost.Compiler

/-- `cost_layer_at name`: register `layerAt` as compiled function `name` at the next free index:
`name.costBody` (`layerAtBody`), `name.costIdx`, `name.costDeps`, `name.costSpec` (`layerAt_runs`
there, at price `5`). -/
elab "cost_layer_at " id:ident : command => Command.liftTermElabM do
  let name := (← getCurrNamespace) ++ id.getId
  let idx ← nextIndex
  let body := name.str "costBody"
  addExposedDef body (mkConst ``LeanVM.Cost.Term) (mkConst ``layerAtBody)
  addExposedDef (name.str "costIdx") (mkConst ``Nat) (mkNatLit idx)
  let deps ← depsExpr #[(idx, body)]
  let depsTy ← mkAppM ``List #[← mkAppM ``Prod #[mkConst ``Nat, mkConst ``LeanVM.Cost.Term]]
  addExposedDef (name.str "costDeps") depsTy deps
  let (ty, val) ← withLocalDeclD `P (mkConst ``MachineProgram) fun P ↦ do
    withLocalDeclD `hP (mkAppN (mkConst ``Includes) #[P, deps]) fun hP ↦ do
      let v := mkAppN (mkConst ``layerAt_runs) #[P, mkNatLit idx, hP]
      let vty ← inferType v
      pure (← mkForallFVars #[P, hP] vty, ← mkLambdaFVars #[P, hP] v)
  let spec := name.str "costSpec"
  addDecl <| .thmDecl { name := spec, levelParams := [], type := ty, value := val }
  modifyEnv (compiledExt.addEntry · {
    head := ``layerAt, static := #[], params := #[.enc, .enc], index := idx, body := body,
    spec := spec, deps := #[(idx, body)] })

end LeanVM.Cost.Flat

end
