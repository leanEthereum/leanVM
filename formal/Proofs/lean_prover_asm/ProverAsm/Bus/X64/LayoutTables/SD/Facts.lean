module

public import ProverAsm.Bus.X64.LayoutTables.SD.Cuts
public import ProverAsm.Bus.X64.LayoutTables.Term.Alloc
public import Elf.X64.Sym.Cfg.RtKeep

/-!
# `state_derived`: the entry state

What `StateDerivedPre` gives, unpacked (`Pre`): the frame context with the old buffers as the regions only
`pair` writes (`ctx`), the regions every cut has (`Std`, `std_cut`) and the entry cut (`entry_at`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.SD

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier ProverAsm.Bus.X64.LayoutTables.Term
open ProverAsm.Statement.TranscriptTier (BlocksLive NotOwned stackRegion)

set_option Elab.async false

@[expose] public section

/-- The old buffers, which only `pair` writes. -/
def old (bP bL : Buf) : List (BitVec 64 × Nat) := bP.block 24 ++ bL.block 24

/-- The moved forms' words, which `blk2`'s leaf reads into the ghosts 29 to 34: `npc`'s (RCX), then
`nfp`'s (R8). -/
def mvFix (m0 : MachineData) : List (Nat × BitVec 64) :=
  [(29, word m0.dmem (off (reg m0 .rcx) 0)), (30, word m0.dmem (off (reg m0 .rcx) 8)),
    (31, word m0.dmem (off (reg m0 .rcx) 16)), (32, word m0.dmem (off (reg m0 .r8) 0)),
    (33, word m0.dmem (off (reg m0 .r8) 8)), (34, word m0.dmem (off (reg m0 .r8) 16))]

theorem mvFix_ids (m0 : MachineData) : (mvFix m0).map (·.1) = [29, 30, 31, 32, 33, 34] := rfl

/-- `.LCPI1181_0`'s address. -/
abbrev lcpiAddr [Kraken.Labels] : BitVec 64 := (Kraken.Labels.label! lcpi).toBitVec

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {bP bL : Buf} {lP lL : Nat} {fP fF : FormRs}
  {tP tF : Option Node} {m0 : MachineData}

/-- The regions the function reads, from RDI, RCX, R8. -/
abbrev rsA (m0 : MachineData) : List (BitVec 64 × Nat) := [(reg m0 .rdi, 48), (reg m0 .rcx, 24), (reg m0 .r8, 24)]

theorem pre_rt (h : StateDerivedPre rt S σ0 bP bL lP lL fP fF tP tF m0) : RtPre rt S σ0 m0 := h.1

/-- The pairwise apart regions of the precondition. -/
theorem pre_disj (h : StateDerivedPre rt S σ0 bP bL lP lL fP fF tP tF m0) :
    Statement.TranscriptTier.Disjoint (rsA m0 ++ stackRegion m0 S ::
      (old bP bL ++ formBlocks tP ++ formBlocks tF)) :=
  h.2.2.2.2.2.2.2.2.2.2.2.1

/-- **The blocks of the precondition**: live, mapped, not wrapping, apart from the `Flushes`, the moved forms
and the stack. -/
theorem pre_blk (h : StateDerivedPre rt S σ0 bP bL lP lL fP fF tP tF m0) {b : BitVec 64 × Nat}
    (hb : b ∈ old bP bL ++ formBlocks tP ++ formBlocks tF) :
    b ∈ σ0.live ∧ Mapped m0.dmem b.1 b.2 ∧ NoWrap b.1 b.2 ∧ (∀ r ∈ rsA m0, Apart r.1 r.2 b.1 b.2) ∧
      Apart b.1 b.2 (rspOf m0 - BitVec.ofNat 64 S) (S + 8) := by
  have hlive := h.2.2.2.2.2.2.2.2.1 b (by simpa only [old, List.append_assoc] using hb)
  have hd := (pre_disj h).2
  simp only [rsA, List.cons_append, List.nil_append, List.pairwise_cons, List.mem_cons] at hd
  obtain ⟨h1, ⟨h2, ⟨h3, ⟨h4, -⟩⟩⟩⟩ := hd
  refine ⟨hlive.1, hlive.2.1, hlive.2.2, fun r hr => ?_, ?_⟩
  · simp only [rsA, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact h1 b (.inr (.inr (.inr hb)))
    · exact h2 b (.inr (.inr hb))
    · exact h3 b (.inr hb)
  · have := h4 b hb
    simp only [Statement.TranscriptTier.stackRegion] at this
    unfold Apart at this ⊢
    omega

/-- **An old buffer's byte**: data memory, none of the runtime's, off the stack. -/
theorem old_mine (h : StateDerivedPre rt S σ0 bP bL lP lL fP fF tP tF m0) {a : BitVec 64}
    (ha : InRegions (old bP bL) a) : (m0.dmem.get? a).isSome ∧ ¬σ0.own a ∧ ¬scratchRet m0 S a := by
  obtain ⟨b, hb, i, hi, rfl⟩ := InRegions.cases ha
  obtain ⟨hl, hm, hnw, -, hap⟩ := pre_blk h (b := b) (List.mem_append_left _ (List.mem_append_left _ hb))
  exact ⟨hm i hi, (pre_rt h).2.2.1.1 b hl i hi,
    not_scratchRet_of_apart hnw hap (pre_rt h).1.1 (pre_rt h).1.2.1 hi⟩

/-- **The frame's context**: the old buffers only `pair` writes. -/
theorem ctx (h : StateDerivedPre rt S σ0 bP bL lP lL fP fF tP tF m0) (hS : 128 ≤ S) :
    Ctx 128 S (old bP bL) σ0 m0 :=
  Ctx.of_pre (pre_rt h) hS fun _ ha => old_mine h ha

end

end

end ProverAsm.Bus.X64.LayoutTables.SD
