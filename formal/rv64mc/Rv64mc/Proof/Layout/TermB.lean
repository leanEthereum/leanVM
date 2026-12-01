/-
  Rv64mc.Proof.Layout.TermB

  `Form::term` (167) never aborts where the heap at entry holds its one 40-byte term and `alloc`'s rounding
  (`specB`): `alloc` is called under `Fits` (`AllocB`), so its block is not null and `panic_nounwind_fmt` is reached
  on no path. The proof is `TermT.total`'s, with `alloc` through `AllocSpecB`. The monomial is moved, not cloned, so
  nothing else is allocated.

  ## Main definitions

  * `termBudget`, `PreB`, `specB`

  ## Main results

  * `total`, `preB_lower`, `within`
-/

import Rv64mc.Proof.Layout.TermT
import Rv64mc.Proof.Runtime.AllocB
import Rv64mc.Proof.Runtime.WinB
import Rv64mc.Proof.Multilinear.OwnSliceB

namespace Rv64mc.Proof.Layout.TermB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Layout Rv64mc.Spec.Layout.Term
open Rv64mc.Proof.Layout.Term
open Rv64mc.Spec.Runtime (AllocPre AllocPost)
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.AllocB (AllocSpecB allocBudget)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Layout.TermT (TermWin)
open Rv64mc.Gen.Verifier.Layout.Form.Term (Link tmpl)

/-- `Form::term`'s budget: the block of one 40-byte term and `alloc`'s rounding. -/
def termBudget (_regs : Reg → Word) (_m : MachineState) : Nat := 47

/-- The precondition with no abort: the total one and `Fits`. -/
def PreB (env : Env) (ms : List Nat) (c : E) (lo q : Word) (cap : Nat) (regs : Reg → Word) (m : MachineState) :
    Prop :=
  (Pre env ms c lo q cap regs m ∧ TermWin env regs m) ∧ Fits env termBudget regs m

/-- **`Form::term` with no abort.** -/
def specB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) : Prop :=
  ∀ ms c lo q cap, HoldsT env p i need (PreB env ms c lo q cap) (Post env ms c lo) Out

set_option rv_sym.heap true in
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    (halloc : AllocSpecB env p L.alloc.idx 0)
    (hpanic : Aborts env p L.panicNounwindFmt.idx 0) : specB env p i := by
  intro ms c lo q cap
  rv_autoT hp with [hL] using [halloc, hpanic]
  have hlay := env.layout
  have hstk : env.stackLimit.toNat + 48 ≤ top.toNat := hpre_3
  have htop : env.stackLimit.toNat ≤ top.toNat := by omega
  rw [hpre_2] at hpre_11 hpre_13
  have hn1 := hret1_14.2.1
  rw [show (40#64 : Word).toNat = 40 from rfl] at hret1_18
  have hHS : env.heapEnd.toNat ≤ env.stackLimit.toNat := by omega
  have hP : Place env (r1 .x10) (regs .x10) top :=
    ⟨by omega, by simp only [Layouts.Form.byteSize] at hpre_13; omega, hpre_14⟩
  have hF : env.Frame top Tactic.F m m1 := Tactic.frame_call
    (Tactic.frame_store (Tactic.frame_store (Tactic.frame_store (Tactic.frame_store (Tactic.frame_store
      (Tactic.frame_refl hpre_5) (Tactic.slot_ge hpre_3 (by decide)) (Tactic.slot_lt hpre_3 (by decide)))
      (Tactic.slot_ge hpre_3 (by decide)) (Tactic.slot_lt hpre_3 (by decide))) (Tactic.slot_ge hpre_3 (by decide))
      (Tactic.slot_lt hpre_3 (by decide))) (Tactic.slot_ge hpre_3 (by decide)) (Tactic.slot_lt hpre_3 (by decide)))
      (Tactic.slot_ge hpre_3 (by decide)) (Tactic.slot_lt hpre_3 (by decide))) hret1_14
      (Tactic.slot_le hpre_3 (by decide))
  have hn := hF.1
  have hk : Keeps m m1 (regs .x11) Layouts.Vec.byteSize := by
    rcases hpre_11 with h1 | h1
    · exact Env.Frame.keeps_live hF hpre_5 h1 fun _ _ h => h
    · exact Env.Frame.keeps_above hF htop h1 fun _ _ h => h
  have hx := hpre_12
  simp only [Layouts.Vec.byteSize] at hk hx
  rw [← hk (regs .x11) ⟨Nat.le_refl _, by omega⟩,
    ← hk (regs .x11 + 8#64) ⟨by rw [toNat_add_ofNat (by omega)]; omega, by rw [toNat_add_ofNat (by omega)]; omega⟩,
    ← hk (regs .x11 + 16#64) ⟨by rw [toNat_add_ofNat (by omega)]; omega, by rw [toNat_add_ofNat (by omega)]; omega⟩]
  refine chain_post hP (vec_keep hF hpre_5 htop hpre_6 hpre_7 ⟨hpre_11, hpre_12⟩) ?_ ?_ ?_ (by omega) (by omega) htop
  · exact hpre_7.imp id fun ⟨h1, h2⟩ => ⟨h1, by omega⟩
  · exact hpre_7.imp id fun ⟨_, h2⟩ => by omega
  · simp only [Layouts.Form.byteSize] at hpre_15
    exact hpre_7.imp id fun ⟨_, h2⟩ => by omega


/-- `PreB` at the heap end `hE = NEXT + 47`: the monomial's header and the result's slot `Owned`, so `Placed`. -/
theorem preB_lower {env : Env} {need : Nat} {ms : List Nat} {c : E} {lo q : Word} {cap : Nat} {ret top : Word}
    {regs : Reg → Word} {m : MachineState} {hE : Word}
    (h : HoldsT.pre env need (PreB env ms c lo q cap) ret top regs m)
    (hle : (env.next m).toNat + termBudget regs m = hE.toNat) : PreB (env.lowerHeap hE) ms c lo q cap regs m := by
  obtain ⟨⟨⟨-, ht⟩, hs, -, hn, ⟨⟨hP, hw1, ha1, hw0, ha0⟩, hf⟩, -⟩, -⟩ := h
  have hhE : hE.toNat ≤ env.heapEnd.toNat := by unfold Fits at hf; omega
  have hge : (env.next m).toNat ≤ hE.toNat := by omega
  have hlim : env.stackLimit.toNat ≤ (regs .x2).toNat := by rw [ht]; omega
  refine ⟨⟨hP, Multilinear.OwnSliceB.inWin_lower hw1 hP.2.2.2.2.2.1 hlim hn hge, ha1,
    Multilinear.OwnSliceB.inWin_lower hw0 hP.2.2.2.2.2.2.1 hlim hn hge, ha0⟩, ?_⟩
  unfold Fits
  rw [Env.lowerHeap_heapEnd hhE]
  exact Nat.le_of_eq hle

/-- **`Form::term`'s heap use**: `NEXT` at most `47` bytes higher (`HoldsT.within`). -/
theorem within {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} (h : specB env p i)
    (hl : ∀ hE, specB (env.lowerHeap hE) p i) (ms : List Nat) (c : E) (lo q : Word) (cap : Nat) :
    HoldsT env p i need (PreB env ms c lo q cap)
      (fun regs m r' m' => Post env ms c lo regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + termBudget regs m) Out :=
  HoldsT.within (Pre := fun e => PreB e ms c lo q cap) (h ms c lo q cap) (fun hE => hl hE ms c lo q cap)
    fun _ _ _ _ _ h hE => preB_lower h hE

end Rv64mc.Proof.Layout.TermB

/-- info: 'Rv64mc.Proof.Layout.TermB.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Layout.TermB.total
