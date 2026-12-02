module

public import X86.Auto.ADSDefs
public import X86.Auto.GrindFromDefs
public import X86.Auto.MCDotRows

/-!
# `aggregate_deferred_claims`: the callees' contracts each step takes

One hypothesis per callee, so that a step takes only its callees' (`ADSO*`) and a callee's contract changes only the
steps that call it. The classic ones are `ADCuts.Calls`' fields; `grind_from` at two bits is `GrindFrom`'s view
contract; `map_collect` for `dot_rows` is its wrapper's (`AutoMCDotRowsProgram`), for every standard family.
-/

namespace X86.Auto.ADS

open X86 X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.MallocKit X86.Pilot.ADCallees X86.Pilot.ADCuts

@[expose] public section

section
variable [XHostV] [AllocModel]

abbrev Hhfs : Prop := Spec (Labels.label hfsL) HashFromState.Pre HashFromState.Post
abbrev Hkf : Prop := Spec (Labels.label kfL) Permute.Pre Permute.Post
abbrev Hmc : Prop := Spec (Labels.label "memcpy") Memcpy.Pre Memcpy.Post
abbrev Hgp : Prop := Spec (Labels.label gpL) GPow.Pre GPow.Post
abbrev Hab : Prop := Spec (Labels.label abL) FsAbsorb.Pre FsAbsorb.Post
abbrev Hgf : Prop :=
  Spec (Labels.label X86.Code.F.Grind_from_9406dc17.sym) X86.Auto.GrindFrom.PreV X86.Auto.GrindFrom.PostV
abbrev Hrs : Prop := Spec (Labels.label rsL) (Reserve.PreNN 8 16) (Reserve.Post 8 16)
abbrev Hfe : Prop := Spec (Labels.label feL) FromElemF128.Pre FeLv
abbrev Hpw : Prop := Spec (Labels.label pwL) FieldPowers.Pre FieldPowers.Post
abbrev Heq : Prop := Spec (Labels.label eqL) (EqT.Pre 48) (EqT.Post 48)
abbrev Hax : Prop := Spec (Labels.label axL) FieldAxpy.Pre FieldAxpy.Post
abbrev Hrd (Kc : Nat) : Prop := Spec (Labels.label rdL) (ADRound.Pre Kc) (ADRound.Post Kc)
abbrev Hfi : Prop := Spec (Labels.label fiL) FromIter4.Pre FromIter4.Post
open X86.Auto X86.Auto.MCDotRows in
abbrev Hdr : Prop := ∀ {D S : Nat} {ro : MachineData → List (BitVec 64 × Nat)}
  {Rd R : MachineData → Nat → DataMem → BitVec 64 → Prop}, 144 ≤ D → W.StdFam 16 32 task D S ro Rd R →
  Spec (Labels.label X86.Code.F.Stable_parallel_map_collect_079eed4b.sym)
    (MCPreI W (SlotsFam.std S 16 32 task ro Rd R) D) (MCPostL 16 8 80 (D + S) R)
abbrev Hhp (Kc : Nat) : Prop := ∀ hs, Spec (Labels.label hpL) (HPush.Pre Kc hs) (HPush.Post Kc hs)
abbrev Hmal : Prop := Spec (Labels.label "malloc") MallocPre (NonNull MallocPost)
abbrev Hfr : Prop := Spec (Labels.label "free") FreePre FreePost

end

end

end X86.Auto.ADS
