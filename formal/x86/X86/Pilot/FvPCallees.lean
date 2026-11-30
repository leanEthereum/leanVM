module

public import X86.Pilot.FvPTail
public import X86.Pilot.FvPPgm
public import X86.Pilot.DropCall2Program

/-!
# `leanvm_fv_prove`'s drops as callees

`freeC`: `free` of a live block at RDI as a drop callee (`free_spec`: libc's contract gives its `CPost`). `chC`: the
drop of the children's elements (`<Vec<(AggregateClaims, AggregateProof)> as Drop>::drop`); `apC`, `clC`: the drop
glues of `AggregateProof` and `AggregateClaims`; `FvPPgm.pgmC`: `Program`'s. `Specs`: their contracts as callees',
from `FvPCalls.Calls`.
-/

namespace X86.Pilot.FvPOwn

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.DropKit X86.Pilot.DropCall
open X86.Pilot.DropCoord (szOf)

@[expose] public section

section
variable [AllocModel]

/-- `free`'s argument: a live block at RDI, nonnull. -/
def freeQ (d : MachineData) : Prop := Base d ∧ reg d .rdi ≠ 0 ∧ Owned d (reg d .rdi) (szOf d.dmem (reg d .rdi))

/-- The block it frees. -/
def freeB (d : MachineData) : List (BitVec 64 × Nat) := [(reg d .rdi, szOf d.dmem (reg d .rdi))]

theorem free_stable {d d' : MachineData} (hq : freeQ d) (hr : rspOf d' = rspOf d)
    (ha : ∀ r ∈ [Reg64.rdi], reg d' r = reg d r) (hdf : d'.df = d.df)
    (hf : ∀ x ∈ freeB d, ∀ i < x.2, d'.dmem.get? (x.1 + BitVec.ofNat 64 i) = d.dmem.get? (x.1 + BitVec.ofNat 64 i))
    (hl : ∀ b ∈ freeB d, live d'.dmem b.1 = live d.dmem b.1)
    (hw : Mapped d'.dmem (rspOf d - BitVec.ofNat 64 stack) (stack + 8)) :
    freeQ d' ∧ freeB d' = freeB d ∧ freeB d' = freeB d := by
  have hp : reg d' .rdi = reg d .rdi := ha .rdi (List.mem_singleton_self _)
  have hl0 := hl _ (List.mem_singleton_self _)
  have hf0 := hf _ (List.mem_singleton_self _)
  have hsz : szOf d'.dmem (reg d .rdi) = szOf d.dmem (reg d .rdi) := by unfold szOf; rw [hl0]
  have hB : freeB d' = freeB d := by unfold freeB; rw [hp, hsz]
  have hwin : win d' = win d := by unfold win; rw [hr]
  obtain ⟨hb, h0, hlv, hm, hnw, hg, hw'⟩ := hq
  refine ⟨⟨⟨hr ▸ hb.sp, hwin ▸ hw, hwin ▸ hb.wNw, hwin ▸ hb.wG, hdf.trans hb.df⟩, hp ▸ h0, ?_⟩, hB, hB⟩
  rw [hp, hsz]
  exact ⟨hl0.trans hlv, fun i hi => by rw [hf0 i hi]; exact hm i hi, hnw, hg, hwin ▸ hw'⟩

/-- **`free` as a drop callee.** -/
def freeC : Callee where
  K := stack
  args := [.rdi]
  Q := freeQ
  blk := freeB
  foot := freeB
  stable := fun hq hr ha hdf hf hl hw => free_stable hq hr ha hdf hf hl hw

theorem free_spec [XHost] (h : Spec (Labels.label "free") FreePre FreePost) :
    Spec (Labels.label "free") freeC.Q (CPost freeC.K freeC.blk) := fun m hm =>
  Eventually.mono (h m ⟨hm.1, .inr ⟨_, hm.2.2⟩⟩) fun _ ⟨h1, h2, h3⟩ => ⟨h1, h2, by
    obtain ⟨hn, hli, hot, hfr, hso⟩ := h3.2 _ hm.2.2.1 hm.2.1
    refine ⟨⟨fun b hb => ?_, fun q hq => hot q (hq _ (List.mem_singleton_self _)), ?_, fun q hq => ?_, hso.2.2⟩,
      hso.1⟩
    · rw [List.mem_singleton.mp hb]; exact ⟨hn, hli⟩
    · refine hfr.mono fun q hq => ?_
      rcases hq with hq | hq | hq
      · exact .inl ⟨_, List.mem_singleton_self _, hq⟩
      · exact .inr (.inl hq)
      · exact .inr (.inr hq)
    · exact hso.2.1 q fun hin => hq ⟨_, List.mem_singleton_self _, hin⟩⟩

omit [AllocModel] in
theorem pairs3_off : DropCallLoop.offOk DropCallLoop.pairs3 = true := by decide
omit [AllocModel] in
theorem pairs3_ao : DropCallLoop.argsOff DropCallLoop.pairs3 = true := by decide

theorem pairs3_hC : ∀ v < DropCallLoop.pairs3.steps.length, ∀ l xs,
    DropCallLoop.stepAt DropCallLoop.pairs3 v = .call l xs →
      (pairsC v).K ≤ AllocModel.stack + DropCallLoop.pairs3.D ∧ ∀ r ∈ (pairsC v).args, r ∈ xs.map Prod.fst := by
  intro v hv l xs hs
  rcases pairs_step hv hs with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact ⟨show AllocModel.stack + 16 ≤ AllocModel.stack + 96 by omega, fun r hr => hr⟩
  · exact ⟨show AllocModel.stack + 64 + 24 + 8 ≤ AllocModel.stack + 96 by omega, fun r hr => hr⟩

/-- The drop of the children's elements. -/
def chC : Callee := DropCallLoop.loopCallee2 DropCallLoop.pairs3 pairsC pairs3_off pairs3_ao pairs3_hC

/-- `AggregateProof`'s drop glue. -/
def apC : Callee :=
  DropCallSeq.seqCallee2 DropCallSeq.aggProof aggProofC aggProof_off aggProof_ao aggProof_hC

/-- `AggregateClaims`'s drop glue. -/
def clC : Callee := DropVec2.vec2C

/-- **The drops' contracts** as callees'. -/
structure Specs [XHost] : Prop where
  fr : Spec (Labels.label "free") freeC.Q (CPost freeC.K freeC.blk)
  ch : Spec (Labels.label X86.Code.F.Drop_3.sym) chC.Q (CPost chC.K chC.blk)
  ap : Spec (Labels.label X86.Code.F.Ptr_drop_glue_8.sym) apC.Q (CPost apC.K apC.blk)
  cl : Spec (Labels.label X86.Code.F.Ptr_drop_glue_7.sym) clC.Q (CPost clC.K clC.blk)
  pg : Spec (Labels.label X86.Code.F.Ptr_drop_glue_9.sym) FvPPgm.pgmC.Q (CPost FvPPgm.pgmC.K FvPPgm.pgmC.blk)

theorem specs [XHost] {M : FvPModel.Ms} {Kn Kc : Nat} (hc : FvPCalls.Calls M Kn Kc) : Specs where
  fr := free_spec hc.fr
  ch := DropCallLoop.loop_spec2 pairs3_off pairs3_ao pairs3_hC hc.dChildren
  ap := DropCallSeq.seq_spec2 aggProof_off aggProof_ao aggProof_hC hc.dProof
  cl := DropVec2.vec2_spec hc.dClaims
  pg := hc.dProg

end

end

end X86.Pilot.FvPOwn
