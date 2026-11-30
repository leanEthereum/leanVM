module

public import X86.Pilot.Prove2Exec0
public import X86.Pilot.XiFormBase
public import X86.Pilot.GrindZero
public import X86.Pilot.Sample
public import X86.Pilot.FieldPowers
public import X86.Pilot.SweepFCDefs
public import X86.Pilot.Permute
public import X86.Pilot.AddScalarDefs
public import X86.Pilot.Memcpy
public import X86.Pilot.RustAlloc
public import X86.Pilot.GrowNNOne
public import X86.Pilot.GrowNNAmortized
public import X86.Pilot.DropFields
public import X86.Pilot.DropCall2Program
public import X86.Pilot.FieldMul
public import X86.Pilot.AddTermDefs
public import X86.Pilot.AddProdDefs
public import X86.Code.F.Cpu_xi_form_base
public import X86.Code.F.Grind
public import X86.Code.F.Sample
public import X86.Code.F.Field_powers
public import X86.Code.F.Cpu_finish_claims
public import X86.Code.F.Keccak256_keccak_f
public import X86.Code.F.Add_scalar
public import X86.Code.F.Rustc_rust_alloc
public import X86.Code.F.Grow_one_12
public import X86.Code.F.Grow_amortized_2
public import X86.Code.F.Ptr_drop_glue_11
public import X86.Code.F.Ptr_drop_glue_12
public import X86.Code.F.Field_mul
public import X86.Code.F.Constraints_add_term
public import X86.Code.F.Add_product

/-!
# `StableProver::prove`: the proved callees' contracts, and the steps restated over them

`Calls`: the contracts of `prove`'s callees that have program theorems, at their labels, as those theorems state them
(`SweepProve2Program.prove2Calls` discharges them). `StepsC`: the eleven steps, each over `Calls` (a step's other
callees, without a contract yet, are its own hypotheses where it is proved), the first as the call's step
`ExecCallOk` (the rest of `ExecOk` is `Prove2Exec0.w0Step`). `specC`: the contract from them.
-/

namespace X86.Pilot.Prove2Calls

open X86 X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.Prove2Model X86.Pilot.Prove2Defs
  X86.Pilot.Prove2Cuts X86.Pilot.Prove2Exec0

@[expose] public section

section
variable [XHost] [AllocModel]

/-- **The proved callees' contracts**: `xi_form_base`, `grind` at zero bits, `sample`, `powers`, `finish_claims`,
`keccak_f`, `add_scalar`, `memcpy`, `__rust_alloc`, `grow_one` (alignment 8, size 16), `grow_amortized`, the drop glue
of `Trace` and of `Layout` (any placement count `N`), `field::mul`, `add_term`, `add_product`, libc's `malloc` and
`free`. -/
structure Calls : Prop where
  xfb : Spec (Labels.label X86.Code.F.Cpu_xi_form_base.sym) XiFormBase.Pre XiFormBase.Post
  g0 : Spec (Labels.label X86.Code.F.Grind.sym) GrindZero.Pre GrindZero.Post
  smp : Spec (Labels.label X86.Code.F.Sample.sym) Sample.Pre Sample.Post
  pow : Spec (Labels.label X86.Code.F.Field_powers.sym) FieldPowers.Pre FieldPowers.Post
  fc : Spec (Labels.label X86.Code.F.Cpu_finish_claims.sym) SweepFC.Pre SweepFC.Post
  kf : Spec (Labels.label X86.Code.F.Keccak256_keccak_f.sym) Permute.Pre Permute.Post
  ads : Spec (Labels.label X86.Code.F.Add_scalar.sym) AddScalar.Pre AddScalar.Post
  mc : Spec (Labels.label "memcpy") Memcpy.Pre Memcpy.Post
  ra : Spec (Labels.label X86.Code.F.Rustc_rust_alloc.sym) RustAlloc.Pre (NonNull RustAlloc.Post)
  g12 : Spec (Labels.label X86.Code.F.Grow_one_12.sym) (GrowOne.PreNN 8 16) (GrowOne.Post 8 16)
  ga : Spec (Labels.label X86.Code.F.Grow_amortized_2.sym) GrowAmortized.PreNN GrowAmortized.PostNN
  dt : Spec (Labels.label X86.Code.F.Ptr_drop_glue_11.sym) (DropFields.Pre DropFields.trace)
    (DropFields.Post DropFields.trace)
  dl : ∀ N, Spec (Labels.label X86.Code.F.Ptr_drop_glue_12.sym)
    (DropCallSeq.Pre (DropCallSeq.layout (layoutD N)) (layoutC N))
    (DropCallSeq.Post (DropCallSeq.layout (layoutD N)) (layoutC N))
  mul : Spec (Labels.label X86.Code.F.Field_mul.sym) FieldMul.Pre FieldMul.Post
  at_ : Spec (Labels.label X86.Code.F.Constraints_add_term.sym) AddTerm.Pre AddTerm.Post
  ap : Spec (Labels.label X86.Code.F.Add_product.sym) AddProd.Pre AddProd.Post
  ml : Spec (Labels.label "malloc") MallocPre (Success MallocPost)
  fr : Spec (Labels.label "free") FreePre FreePost

/-- **The eleven steps over the proved callees' contracts**; the first is `execute_scalars`' call alone. -/
structure StepsC (C : Callees) (R : Rep C) (K k : Nat) : Prop where
  exec : ExecCallOk C R K k
  layout : Calls → LayoutOk C R K k
  build : Calls → BuildOk C R K k
  commit : Calls → CommitOk C R K k
  balance : Calls → BalanceOk C R K k
  xi : Calls → XiOk C R K k
  table : Calls → TableOk C R K k
  claims : Calls → ClaimsOk C R K k
  keccak : Calls → KeccakOk C R K k
  open_ : Calls → OpenOk C R K k
  fin : Calls → FinOk C R K k

/-- **`prove`'s contract** from the restated steps and the proved callees' contracts. -/
theorem specC {C : Callees} {R : Rep C} {K k : Nat} (hp : Placed X86.Code.F.Prove_2.code k) (hK : 16 ≤ K)
    (hc : Calls) (hs : StepsC C R K k) : Spec (Host.addrOf k) (Pre C R K) (Post C R K) :=
  Prove2Spec.spec ⟨execOk_of hp hK hs.exec, hs.layout hc, hs.build hc, hs.commit hc, hs.balance hc, hs.xi hc,
    hs.table hc, hs.claims hc, hs.keccak hc, hs.open_ hc, hs.fin hc⟩

end

end

end X86.Pilot.Prove2Calls
