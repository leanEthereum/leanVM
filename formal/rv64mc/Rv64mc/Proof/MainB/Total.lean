/-
  Rv64mc.Proof.MainB.Total

  **`main` never aborts on an input that decodes, given its parts** (`totalB`): `MainT.total`'s composition over the
  cuts of `Cuts.lean`, for a fixed input `words` with `decodeInput words ≠ none`, with no stopping set. The parts are
  hypotheses here; each is proved in its own module. `mainSpecB_of` joins it with `MainSpecT` on the inputs that do
  not decode.

  ## Main results

  * `totalB`, `mainSpecB_of`
-/

import Rv64mc.Proof.MainB.Cuts
import Rv64mc.Proof.MainT.Total
import Rv64mc.Final.MainSpecB

namespace Rv64mc.Proof.MainB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.WalkT (Inv Goes goes1 goes2)
open Rv64mc.Proof.MainT (goes_up goes_down ret_ok)
open Rv64mc.Gen.Main (Link tmpl)

variable {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame} {regs : Reg → Word} {m : MachineState} {words : List Word}

theorem iPhB_lt {k : Nat} {R : Reg → Word} {M : MachineState} (h : IPhB words k env ret top regs m R M) :
    k < 2 ^ 64 := by
  obtain ⟨-, ⟨-, -, -, hk, -⟩, -⟩ := h
  exact hk.trans (BitVec.isLt _)

theorem iPaB_lt {k j : Nat} {R : Reg → Word} {M : MachineState} (h : IPaB words k j env ret top regs m R M) :
    j < 2 ^ 64 := by
  obtain ⟨-, -, -, ⟨-, -, -, -, -, hj, -⟩, -⟩ := h
  exact hj.trans (BitVec.isLt _)

theorem iSbB_zero {k j : Nat} : Goes env p i Q ret top rest regs m 438 (ISbB words k j 0) := by
  rintro R M ⟨-, -, -, ⟨-, -, -, -, h0, h, -⟩, -⟩
  exact absurd (BitVec.toNat_eq.2 (by simpa using h0)) h

/-- **`main` never aborts on an input that decodes**, given its parts. -/
theorem totalB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} (hn : 416 ≤ need) (hend : env.heapEnd = 0x78000000#64) (words : List Word)
    (hw : words.length < maxInputWords) (hd : decodeInput words ≠ none)
    (h14 : S14B env words p i need) (h28 : S28B env words p i need) (h64 : S64B env words p i need)
    (hCp : SCpB env words p i need) (h93 : S93B env words p i need) (hPh : SPhB env words p i need)
    (hPa : SPaB env words p i need) (hLf : SLfB env words p i need) (hLe : SLeB env words p i need)
    (hSb : SSbB env words p i need) (hPs : SPsB env words p i need) (hPe : SPeB env words p i need)
    (hFin : SFinB env words p i need) :
    HoldsT env p i need (MainPre env words) MainPostT (Stop := fun _ _ _ _ => False) := by
  rv_autoT hp stop [28] with [(by omega : env.stackLimit.toNat + 416 ≤ top.toNat)]
  have hC : MCtxB env words regs m := ⟨⟨hpre_6, hpre_7, hpre_8, hpre_9⟩, hw, hd, hend⟩
  have g254 := ret_ok env p i L hp hk hpre_3 hn hpre_10 hpre_11
  have gFin := hFin hpre_3 hpre_10 hpre_11 hpre_2 hC (goes1 g254)
  have gPh : ∀ k, Goes env p i Q ret top rest regs m 262 (IPhB words k) :=
    goes_up (fun _ _ _ h => iPhB_lt h) fun k gk => by
      have gPe := hPe k hpre_3 hpre_10 hpre_11 hpre_2 hC (goes2 gk gFin)
      have gPa : ∀ j, Goes env p i Q ret top rest regs m 336 (IPaB words k j) :=
        goes_up (fun _ _ _ h => iPaB_lt h) fun j gj => by
          have gPs := hPs k j hpre_3 hpre_10 hpre_11 hpre_2 hC (goes2 gj gPe)
          have gSb : ∀ s, Goes env p i Q ret top rest regs m 438 (ISbB words k j s) := goes_down iSbB_zero
            fun s gs => hSb k j s hpre_3 hpre_10 hpre_11 hpre_2 hC (goes2 gs gPs)
          have gSbA : Goes env p i Q ret top rest regs m 438 (ISbAB words k j) := fun R M ⟨s, h⟩ => gSb s R M h
          have gLe := hLe k j hpre_3 hpre_10 hpre_11 hpre_2 hC (goes2 gSbA gPs)
          have gLf := hLf k j hpre_3 hpre_10 hpre_11 hpre_2 hC (goes1 gLe)
          exact hPa k j hpre_3 hpre_10 hpre_11 hpre_2 hC (goes2 gLf gLe)
      exact hPh k hpre_3 hpre_10 hpre_11 hpre_2 hC (goes2 (gPa 0) gPe)
  have g93 := h93 hpre_3 hpre_10 hpre_11 hpre_2 hC (goes2 (gPh 0) gFin)
  have gCp := hCp hpre_3 hpre_10 hpre_11 hpre_2 hC (goes1 g93)
  have g64 := h64 hpre_3 hpre_10 hpre_11 hpre_2 hC (goes2 gCp g93)
  have g28 := h28 hpre_3 hpre_10 hpre_11 hpre_2 hC (goes2 g64 g254)
  have g14 := h14 hpre_3 hpre_10 hpre_11 hpre_2 hC (goes1 g28)
  refine g14 _ _ ⟨⟨rfl, hpre_6.symm, ?_, ?_, ?_, ?_⟩, ?_⟩
  clear g14 g28 g64 gCp g93 gPh gFin g254 h14 h28 h64 hCp h93 hPh hPa hLf hLe hSb hPs hPe hFin hk hstop
  iterate 3 · rv_closeT
  · simp only [Runtime.SavedT.Saved]
    simp (disch := decide) only [Transcript.getMem_setMem_off, MachineState.getMem_setMem_eq, and_true]
  · have hlay := env.layout
    have hne : ∀ c : Word, 2 ^ 64 - 416 ≤ c.toNat → top + c ≠ env.nextAddr := fun c hc =>
      Tactic.ne_of_toNat (by rw [BitVec.toNat_add]; omega)
    simp (disch := exact hne _ (by decide)) only [Tactic.next_setMem]

/-- **`MainSpecB` from the two cases of the input**: `MainSpecT` where it does not decode (an abort is then in
    `MainStopB`), and a contract with no stopping set where it does. -/
theorem mainSpecB_of {need : Nat} (ht : MainSpecT env p i need)
    (hb : ∀ words : List Word, words.length < maxInputWords → decodeInput words ≠ none →
      HoldsT env p i need (MainPre env words) MainPostT (Stop := fun _ _ _ _ => False)) :
    MainSpecB env p i need := fun words hw => by
  by_cases hd : decodeInput words = none
  · exact (ht words hw).mono_stop fun _ _ _ _ _ hs => ⟨hs, hd⟩
  · exact (hb words hw hd).mono_stop fun _ _ _ _ _ hs => hs.elim

end Rv64mc.Proof.MainB

/-- info: 'Rv64mc.Proof.MainB.totalB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.MainB.totalB

/-- info: 'Rv64mc.Proof.MainB.mainSpecB_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.MainB.mainSpecB_of
