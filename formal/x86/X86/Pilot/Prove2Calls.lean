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
public import X86.Code.F.Cpu_xi_form_base_9c3ce6d9
public import X86.Code.F.Grind_ce796b59
public import X86.Code.F.Sample_373eccbb
public import X86.Code.F.Field_powers_c14b1e57
public import X86.Code.F.Cpu_finish_claims_232c408a
public import X86.Code.F.Keccak256_keccak_f_eceb2b89
public import X86.Code.F.Add_scalar_364b598d
public import X86.Code.F.Rustc_rust_alloc_f38707ec
public import X86.Code.F.Grow_one_24935e26
public import X86.Code.F.Grow_amortized_85c4b444
public import X86.Code.F.Ptr_drop_glue_72617f71
public import X86.Code.F.Ptr_drop_glue_ef5d1057
public import X86.Code.F.Field_mul_34eb0621
public import X86.Code.F.Constraints_add_term_8066f1a7
public import X86.Code.F.Add_product_c8be44e2

/-!
# `StableProver::prove`: the proved callees' contracts

`Calls`: the contracts of `prove`'s callees that have program theorems, at their labels, as those theorems state them
(`SweepProve2Program.prove2Calls` discharges them).
-/

namespace X86.Pilot.Prove2Calls

open X86 X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.Prove2Model X86.Pilot.Prove2Defs
  X86.Pilot.Prove2Cuts X86.Pilot.Prove2Exec0

@[expose] public section

section
variable [XHostV] [AllocModel]

/-- **The proved callees' contracts**: `xi_form_base`, `grind` at zero bits, `sample`, `powers`, `finish_claims`,
`keccak_f`, `add_scalar`, `memcpy`, `__rust_alloc`, `grow_one` (alignment 8, size 16), `grow_amortized`, the drop glue
of `Trace` and of `Layout` (any placement count `N`), `field::mul`, `add_term`, `add_product`, libc's `malloc` and
`free`. -/
structure Calls : Prop where
  xfb : Spec (Labels.label X86.Code.F.Cpu_xi_form_base_9c3ce6d9.sym) XiFormBase.Pre XiFormBase.Post
  g0 : Spec (Labels.label X86.Code.F.Grind_ce796b59.sym) GrindZero.Pre GrindZero.Post
  smp : Spec (Labels.label X86.Code.F.Sample_373eccbb.sym) Sample.Pre Sample.Post
  pow : Spec (Labels.label X86.Code.F.Field_powers_c14b1e57.sym) FieldPowers.Pre FieldPowers.Post
  fc : Spec (Labels.label X86.Code.F.Cpu_finish_claims_232c408a.sym) SweepFC.Pre SweepFC.Post
  kf : Spec (Labels.label X86.Code.F.Keccak256_keccak_f_eceb2b89.sym) Permute.Pre Permute.Post
  ads : Spec (Labels.label X86.Code.F.Add_scalar_364b598d.sym) AddScalar.Pre AddScalar.Post
  mc : Spec (Labels.label "memcpy") Memcpy.Pre Memcpy.Post
  ra : Spec (Labels.label X86.Code.F.Rustc_rust_alloc_f38707ec.sym) RustAlloc.Pre (NonNull RustAlloc.Post)
  g12 : Spec (Labels.label X86.Code.F.Grow_one_24935e26.sym) (GrowOne.PreNN 8 16) (GrowOne.Post 8 16)
  ga : Spec (Labels.label X86.Code.F.Grow_amortized_85c4b444.sym) GrowAmortized.PreNN GrowAmortized.PostNN
  dt : Spec (Labels.label X86.Code.F.Ptr_drop_glue_72617f71.sym) (DropFields.Pre DropFields.trace)
    (DropFields.Post DropFields.trace)
  dl : ∀ N, Spec (Labels.label X86.Code.F.Ptr_drop_glue_ef5d1057.sym)
    (DropCallSeq.Pre (DropCallSeq.layout (layoutD N)) (layoutC N))
    (DropCallSeq.Post (DropCallSeq.layout (layoutD N)) (layoutC N))
  mul : Spec (Labels.label X86.Code.F.Field_mul_34eb0621.sym) FieldMul.Pre FieldMul.Post
  at_ : Spec (Labels.label X86.Code.F.Constraints_add_term_8066f1a7.sym) AddTerm.Pre AddTerm.Post
  ap : Spec (Labels.label X86.Code.F.Add_product_c8be44e2.sym) AddProd.Pre AddProd.Post
  ml : Spec (Labels.label "malloc") MallocPre (Success MallocPost)
  fr : Spec (Labels.label "free") FreePre FreePost

end

end

end X86.Pilot.Prove2Calls
