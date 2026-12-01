/-
  Rv64mc.Proof.MainWR.Total

  **`main` is functionally correct and never aborts on an input of fewer than `maxInputWords` words that decodes,
  given its combined parts** (`totalWR`): `MainB.totalB`'s composition over the combined cuts, ending at `MainW`'s
  epilogue `ret_okW` (`MainPostW`: `a0` is `0` or `1`, and `0` exactly where `MainAcc words`). `mainSpecWR_of` joins it
  with `MainW`'s total functional contract on the inputs that do not decode (aborts allowed there) into `MainSpecWR`.

  ## Main results

  * `totalWR`, `mainSpecWR_of`
-/

import Rv64mc.Proof.MainWR.Defs
import Rv64mc.Proof.MainW.Total
import Rv64mc.Proof.MainB.Total
import Rv64mc.Final.MainSpecWR

namespace Rv64mc.Proof.MainWR

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.WalkT (Inv Goes goes1 goes2)
open Rv64mc.Proof.MainT (goes_up goes_down)
open Rv64mc.Proof.MainB (MCtxB)
open Rv64mc.Proof.MainW (MainPostW ret_okW iPhW_lt iPaW_lt)
open Rv64mc.Gen.Main (Link tmpl)

variable {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame} {regs : Reg → Word} {m : MachineState} {words : List Word}

theorem iSbWR_zero {k j : Nat} : Goes env p i Q ret top rest regs m 438 (ISbWR words k j 0) :=
  fun R M h => MainB.iSbB_zero R M h.2

/-- **`main` is functionally correct and never aborts on an input of fewer than `maxInputWords` words that
    decodes**, given its combined parts. -/
theorem totalWR (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} (hn : 416 ≤ need) (hend : env.heapEnd = 0x78000000#64) (words : List Word)
    (hw : words.length < maxInputWords) (hd : decodeInput words ≠ none)
    (h14 : S14WR env words p i need) (h28 : S28WR env words p i need) (h64 : S64WR env words p i need)
    (hCp : SCpWR env words p i need) (h93 : S93WR env words p i need) (hPh : SPhWR env words p i need)
    (hPa : SPaWR env words p i need) (hLf : SLfWR env words p i need) (hLe : SLeWR env words p i need)
    (hSb : SSbWR env words p i need) (hPs : SPsWR env words p i need) (hPe : SPeWR env words p i need)
    (hFin : SFinWR env words p i need) :
    HoldsT env p i need (MainPre env words) (MainPostW words) (Stop := fun _ _ _ _ => False) := by
  rv_autoT hp stop [28] with [(by omega : env.stackLimit.toNat + 416 ≤ top.toNat)]
  have hC : MCtxB env words regs m := ⟨⟨hpre_6, hpre_7, hpre_8, hpre_9⟩, hw, hd, hend⟩
  have g254 := ret_okW env p i L hp hk hpre_3 hn hpre_10 hpre_11
  have gFin := hFin hpre_3 hpre_10 hpre_11 hpre_2 hC (goes1 g254)
  have gPh : ∀ k, Goes env p i Q ret top rest regs m 262 (IPhWR words k) :=
    goes_up (fun _ _ _ h => iPhW_lt h.1) fun k gk => by
      have gPe := hPe k hpre_3 hpre_10 hpre_11 hpre_2 hC (goes2 gk gFin)
      have gPa : ∀ j, Goes env p i Q ret top rest regs m 336 (IPaWR words k j) :=
        goes_up (fun _ _ _ h => iPaW_lt h.1) fun j gj => by
          have gPs := hPs k j hpre_3 hpre_10 hpre_11 hpre_2 hC (goes2 gj gPe)
          have gSb : ∀ s, Goes env p i Q ret top rest regs m 438 (ISbWR words k j s) := goes_down iSbWR_zero
            fun s gs => hSb k j s hpre_3 hpre_10 hpre_11 hpre_2 hC (goes2 gs gPs)
          have gSbA : Goes env p i Q ret top rest regs m 438 (ISbAWR words k j) := fun R M ⟨s, h⟩ => gSb s R M h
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

/-- **`MainSpecWR` from the two cases of the input**: where it decodes, a functional contract with no stopping set;
    where it does not, one with the guest's aborts (`a0 = 2 ≠ 0`) as its stopping set. -/
theorem mainSpecWR_of {need : Nat}
    (hd : ∀ words : List Word, words.length < maxInputWords → decodeInput words ≠ none →
      HoldsT env p i need (MainPre env words) (MainPostW words) (Stop := fun _ _ _ _ => False))
    (hn : ∀ words : List Word, words.length < maxInputWords → decodeInput words = none →
      HoldsT env p i need (MainPre env words) (MainPostW words) (Stop := AbortStop)) :
    MainSpecWR env p i need := fun words hw => by
  have h : HoldsT env p i need (MainPre env words) (MainPostW words) (Stop := AbortStop) := by
    by_cases hdec : decodeInput words = none
    · exact hn words hw hdec
    · exact (hd words hw hdec).mono_stop fun _ _ _ _ _ hs => hs.elim
  exact h.holds_abort_code.mono (fun _ _ h => h)
    (fun _ _ _ _ _ h => fun h0 => MainW.verdict_of_mainAcc (h.1.2.1 h0)) fun _ _ _ _ h => h

end Rv64mc.Proof.MainWR

/-- info: 'Rv64mc.Proof.MainWR.totalWR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.MainWR.totalWR

/-- info: 'Rv64mc.Proof.MainWR.mainSpecWR_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.MainWR.mainSpecWR_of
