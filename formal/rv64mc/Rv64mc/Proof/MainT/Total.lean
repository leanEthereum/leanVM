/-
  Rv64mc.Proof.MainT.Total

  **`main` is total given its parts** (`total`, `MainSpecT`'s statement): the prologue (the frame and the thirteen
  saved registers), then the parts of `Cuts.lean`, each handing its end cuts to the next, the phase loop by induction
  on the phases left (`goes_up`), within it the path loop by induction on the paths left, within that the siblings
  loop by induction on the siblings left (`goes_down`), and the epilogue (`ret_ok`). The parts are hypotheses here;
  each is proved in its own module against the cut invariants.

  ## Main results

  * `goes_up`, `goes_down`, `total`
-/

import Rv64mc.Proof.MainT.Exit
import Rv64mc.Proof.WalkT.Total

namespace Rv64mc.Proof.MainT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.WalkT (Inv Goes goes1 goes2)
open Rv64mc.Gen.Main (Link tmpl)

variable {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame} {regs : Reg → Word} {m : MachineState}

/-- **A loop counted up**: total from every `I k` if from `I (k + 1)` it is total from `I k`, and `I k` asks
    `k < 2^64`. -/
theorem goes_up {pc : Nat} {I : Nat → Inv} (hb : ∀ k R M, I k env ret top regs m R M → k < 2 ^ 64)
    (h : ∀ k, Goes env p i Q ret top rest regs m pc (I (k + 1)) → Goes env p i Q ret top rest regs m pc (I k)) :
    ∀ k, Goes env p i Q ret top rest regs m pc (I k) := by
  suffices ∀ n k, 2 ^ 64 - k = n → Goes env p i Q ret top rest regs m pc (I k) from fun k => this _ k rfl
  intro n
  induction n with
  | zero => exact fun k hk R M hI => absurd (hb k R M hI) (by omega)
  | succ n ih => exact fun k hk => h k (ih (k + 1) (by omega))

/-- **A loop counted down**: total from every `I j` if from `I 0`, and from `I (j + 1)` given `I j`. -/
theorem goes_down {pc : Nat} {I : Nat → Inv} (h0 : Goes env p i Q ret top rest regs m pc (I 0))
    (h : ∀ j, Goes env p i Q ret top rest regs m pc (I j) → Goes env p i Q ret top rest regs m pc (I (j + 1))) :
    ∀ j, Goes env p i Q ret top rest regs m pc (I j)
  | 0 => h0
  | j + 1 => h j (goes_down h0 h j)

/-- `IPh k` asks `k < 2^64`. -/
theorem iPh_lt {k : Nat} {R : Reg → Word} {M : MachineState} (h : IPh k env ret top regs m R M) : k < 2 ^ 64 := by
  obtain ⟨-, -, -, -, hk, -⟩ := h
  exact hk.trans (BitVec.isLt _)

/-- `IPa k i` asks `i < 2^64`. -/
theorem iPa_lt {k j : Nat} {R : Reg → Word} {M : MachineState} (h : IPa k j env ret top regs m R M) :
    j < 2 ^ 64 := by
  obtain ⟨-, -, -, -, -, -, -, -, hj, -⟩ := h
  exact hj.trans (BitVec.isLt _)

/-- No state is at the siblings loop's head with none left. -/
theorem iSb_zero {k j : Nat} : Goes env p i Q ret top rest regs m 438 (ISb k j 0) := by
  rintro R M ⟨-, -, -, -, -, -, -, h0, h, -⟩
  exact absurd (BitVec.toNat_eq.2 (by simpa using h0)) h

/-- **`main` is total**, given its parts. -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} (hn : 416 ≤ need) (hend : env.heapEnd = 0x78000000#64)
    (h14 : S14 env p i need) (h28 : S28 env p i need) (h64 : S64 env p i need) (hCp : SCp env p i need)
    (h93 : S93 env p i need) (hPh : SPh env p i need) (hPa : SPa env p i need) (hLf : SLf env p i need)
    (hLe : SLe env p i need) (hSb : SSb env p i need) (hPs : SPs env p i need) (hPe : SPe env p i need)
    (hFin : SFin env p i need) :
    MainSpecT env p i need := by
  intro words _
  rv_autoT hp stop [28] with [(by omega : env.stackLimit.toNat + 416 ≤ top.toNat)]
  have hC : MCtx env regs m := ⟨words, ⟨hpre_6, hpre_7, hpre_8, hpre_9⟩, hend⟩
  have g254 := ret_ok env p i L hp hk hpre_3 hn hpre_10 hpre_11
  have gFin := hFin hstop hpre_3 hpre_10 hpre_11 hpre_2 hC (goes1 g254)
  have gPh : ∀ k, Goes env p i Q ret top rest regs m 262 (IPh k) := goes_up (fun _ _ _ h => iPh_lt h) fun k gk => by
    have gPe := hPe k hstop hpre_3 hpre_10 hpre_11 hpre_2 hC (goes2 gk gFin)
    have gPa : ∀ j, Goes env p i Q ret top rest regs m 336 (IPa k j) := goes_up (fun _ _ _ h => iPa_lt h)
      fun j gj => by
        have gPs := hPs k j hstop hpre_3 hpre_10 hpre_11 hpre_2 hC (goes2 gj gPe)
        have gSb : ∀ s, Goes env p i Q ret top rest regs m 438 (ISb k j s) := goes_down iSb_zero
          fun s gs => hSb k j s hstop hpre_3 hpre_10 hpre_11 hpre_2 hC (goes2 gs gPs)
        have gSbA : Goes env p i Q ret top rest regs m 438 (ISbA k j) := fun R M ⟨s, h⟩ => gSb s R M h
        have gLe := hLe k j hstop hpre_3 hpre_10 hpre_11 hpre_2 hC (goes2 gSbA gPs)
        have gLf := hLf k j hstop hpre_3 hpre_10 hpre_11 hpre_2 hC (goes1 gLe)
        exact hPa k j hstop hpre_3 hpre_10 hpre_11 hpre_2 hC (goes2 gLf gLe)
    exact hPh k hstop hpre_3 hpre_10 hpre_11 hpre_2 hC (goes2 (gPa 0) gPe)
  have g93 := h93 hstop hpre_3 hpre_10 hpre_11 hpre_2 hC (goes2 (gPh 0) gFin)
  have gCp := hCp hstop hpre_3 hpre_10 hpre_11 hpre_2 hC (goes1 g93)
  have g64 := h64 hstop hpre_3 hpre_10 hpre_11 hpre_2 hC (goes2 gCp g93)
  have g28 := h28 hstop hpre_3 hpre_10 hpre_11 hpre_2 hC (goes2 g64 g254)
  have g14 := h14 hstop hpre_3 hpre_10 hpre_11 hpre_2 hC (goes1 g28)
  refine g14 _ _ ⟨rfl, hpre_6.symm, ?_, ?_, ?_, ?_⟩
  clear g14 g28 g64 gCp g93 gPh gFin g254 h14 h28 h64 hCp h93 hPh hPa hLf hLe hSb hPs hPe hFin hk hstop
  iterate 3 · rv_closeT
  · simp only [Runtime.SavedT.Saved]
    simp (disch := decide) only [Transcript.getMem_setMem_off, MachineState.getMem_setMem_eq, and_true]

end Rv64mc.Proof.MainT

/-- info: 'Rv64mc.Proof.MainT.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.MainT.total
