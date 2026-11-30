/-
  Rv64mc.Proof.Bus.BusLayoutBF

  `bus_layout` (150) with no abort and its value: `BusLayoutB`'s no-abort contract with its heap use, and the
  placements and depth of `Model.busLayoutRust fw bs` (`BusLayoutW.PostF`'s values) for the framework sizes `fw` and
  blocks `bs` the entry's memory holds (`BusLayoutW.Ent`). Built at every lower heap end `e₀.lowerHeap h` from
  `BusLayoutB`'s contract with its heap use there and `BusLayoutW.SpecF` at `e₀` (`HoldsT.of_holds_lower`), as
  `AddScaledBG.specBG_of` does for `add_scaled`. The precondition adds the stack pointer at or above the stack's
  limit, which raises the framework sizes' `WordsT` to `e₀`.

  ## Main definitions

  * `PostV`, `PreBF`, `PostBF`, `SpecBF`

  ## Main results

  * `preT_raise`, `specBF_of`
-/

import Rv64mc.Proof.Bus.BusLayoutB
import Rv64mc.Proof.Bus.BusLayoutW
import Rv64mc.Proof.Runtime.RaiseB

namespace Rv64mc.Proof.Bus.BusLayoutBF

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime LeanVM.Protocol.Verifier
open Rv64mc.Proof.Bus.BusLayoutW (Ent PlW)

/-- **The value at the result**: `Model.busLayoutRust fw bs`'s framework and tables' placements and its depth. -/
def PostV (fw : List Nat) (bs : List BusBlock) (regs : Reg → Word) (_m : MachineState) (_r' : Reg → Word)
    (m' : MachineState) : Prop :=
  PlW m' (vecPtr m' (regs .x10)) (Model.busLayoutRust fw bs).framework ∧
    PlW m' (vecPtr m' (regs .x10 + 24#64)) (Model.busLayoutRust fw bs).tables ∧
    m'.getMem (regs .x10 + 48#64) = BitVec.ofNat 64 (Model.busLayoutRust fw bs).depth

/-- The precondition: `BusLayoutB.PreB`, the entry's values `Ent`, the stack pointer at or above the stack's
    limit. -/
def PreBF (env : Env) (fw : List Nat) (bs : List BusBlock) (regs : Reg → Word) (m : MachineState) : Prop :=
  BusLayoutB.PreB env regs m ∧ Ent env m regs fw bs ∧ env.stackLimit.toNat ≤ (regs .x2).toNat

/-- The postcondition: `BusLayoutT.PostT`, `NEXT` at most `blBudget` higher, the value `PostV`. -/
def PostBF (env : Env) (fw : List Nat) (bs : List BusBlock) (regs : Reg → Word) (m : MachineState)
    (r' : Reg → Word) (m' : MachineState) : Prop :=
  (BusLayoutT.PostT env regs m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + BusLayoutB.blBudget regs m) ∧
    PostV fw bs regs m r' m'

/-- **`bus_layout` with no abort and its value.** -/
def SpecBF (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ fw bs, HoldsT env p i need (PreBF env fw bs) (PostBF env fw bs) (Spec.Whir.SretOut 56)

/-- `BusLayoutT.PreT` at the higher end, the framework sizes on the stack or below `NEXT` (`Ent`). -/
theorem preT_raise {e₀ : Env} {h : Word} {fw : List Nat} {bs : List BusBlock} {regs : Reg → Word}
    {m : MachineState} (hT : BusLayoutT.PreT (e₀.lowerHeap h) regs m)
    (hE : Ent (e₀.lowerHeap h) m regs fw bs) (hsp : e₀.stackLimit.toNat ≤ (regs .x2).toNat) :
    BusLayoutT.PreT e₀ regs m := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hT
  have hl := e₀.layout
  refine ⟨h1, h2.raise, h3, ?_, h5⟩
  obtain ⟨hl1, hl2, -⟩ := hE
  rcases hl2 with hz | ⟨-, hz⟩
  · exact .inl (by rw [← hl1, hz])
  · rcases h4 with h4 | ⟨w1, w2, -⟩
    · exact .inl h4
    · refine .inr ⟨w1, w2, ?_⟩
      rcases hz with hz | hz
      · exact .inr (by omega)
      · exact .inl (by rw [← hl1]; exact hz)

/-- **The contract at a lower heap end**, from `bus_layout`'s no-abort contract with its heap use there and its
    functional total contract at the higher end. -/
theorem specBF_of {e₀ : Env} {h : Word} {p : Lprog (Op Reg) Reg} {i need : Nat}
    (he : e₀.heapEnd.toNat ≤ 0x78000000)
    (hW : HoldsT (e₀.lowerHeap h) p i need (BusLayoutB.PreB (e₀.lowerHeap h))
      (fun regs m r' m' => BusLayoutT.PostT (e₀.lowerHeap h) regs m r' m' ∧
        ((e₀.lowerHeap h).next m').toNat ≤ ((e₀.lowerHeap h).next m).toNat + BusLayoutB.blBudget regs m)
      (Spec.Whir.SretOut 56))
    (hF : BusLayoutW.SpecF e₀ p i need) : SpecBF (e₀.lowerHeap h) p i need := by
  intro fw bs
  have hW' : HoldsT (e₀.lowerHeap h) p i need (PreBF (e₀.lowerHeap h) fw bs)
      (fun regs m r' m' => BusLayoutT.PostT (e₀.lowerHeap h) regs m r' m' ∧
        ((e₀.lowerHeap h).next m').toNat ≤ ((e₀.lowerHeap h).next m).toNat + BusLayoutB.blBudget regs m)
      (Spec.Whir.SretOut 56) :=
    Isa.TContract.mono hW
      (fun _ _ _ _ ⟨⟨he', hs, hst, hn, hP, hal⟩, hw⟩ => ⟨⟨he', hs, hst, hn, hP.1, hal⟩, hw⟩)
      (fun _ _ _ _ _ _ _ h => h) fun _ _ _ _ _ _ _ h => h
  have hb := HoldsT.of_holds_lower hW' (hF fw bs).holds_abort
    (fun regs m ⟨hP, hE, hsp⟩ hw => ⟨⟨preT_raise hP.1 hE hsp, hE⟩, hw.raise he⟩)
  exact Isa.TContract.mono hb (fun _ _ _ _ h => h)
    (fun _ _ _ _ _ _ _ ⟨⟨ha, hf, hs, hP, hV⟩, hc⟩ => ⟨⟨ha, hf, hs, hP, hV.2⟩, hc⟩)
    fun _ _ _ _ _ _ _ h => h

end Rv64mc.Proof.Bus.BusLayoutBF

/-- info: 'Rv64mc.Proof.Bus.BusLayoutBF.specBF_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.BusLayoutBF.specBF_of
