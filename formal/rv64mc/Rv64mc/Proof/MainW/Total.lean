/-
  Rv64mc.Proof.MainW.Total

  **`main` is functionally correct, given its parts** (`totalW`): `MainT.total`'s composition over the cuts of
  `Cuts.lean`, for a fixed input `words`, with the guest's aborts as `AbortStop` and the postcondition `MainPostW`
  (`a0` is `0` or `1`, and `0` exactly where `MainAcc words`). The epilogue (`ret_okW`) is `MainT.ret_ok`'s with
  `X254W`. `mainSpecW_of` turns `totalW` on every input into `MainSpecW`: an abort has `a0 = 2 ≠ 0`, so the total
  contract gives the windowed partial one (`HoldsT.holds_stop_code`), and `MainAcc` gives `Verdict`.

  ## Main results

  * `ret_okW`, `totalW`, `mainSpecW_of`
-/

import Rv64mc.Proof.MainW.Cuts
import Rv64mc.Proof.MainT.Total
import Rv64mc.Final.MainSpecW

namespace Rv64mc.Proof.MainW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.WalkT (Inv Goes goes1 goes2)
open Rv64mc.Proof.MainT (goes_up goes_down)
open Rv64mc.Gen.Main (Link tmpl)

variable {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame} {regs : Reg → Word} {m : MachineState} {words : List Word}

/-- **The epilogue**: from `X254W` at pc 508, the run returns with `MainPostW`. -/
theorem ret_okW (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} {words : List Word}
    (hk : ∀ r' m', HoldsT.post env (MainPostW words) (fun _ _ _ => False) ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 416 ≤ need) (hal : top.toNat % 16 = 0)
    (hW : Windows env top m) :
    Goes env p i Q ret top rest regs m 508 (X254W words) := by
  intro R M hI
  have hlim : env.stackLimit.toNat + 416 ≤ top.toNat := by omega
  obtain ⟨⟨hR, ⟨hF, hc, hst, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, -⟩, hv⟩, hacc⟩ := hI
  have hR' : R .x2 = top + 18446744073709551200#64 := hR
  clear hR
  rv_introT hR'
  rv_symT hp with [hlim]

theorem iPhW_lt {k : Nat} {R : Reg → Word} {M : MachineState} (h : IPhW words k env ret top regs m R M) :
    k < 2 ^ 64 := by
  obtain ⟨-, ⟨-, -, -, hk, -⟩, -⟩ := h
  exact hk.trans (BitVec.isLt _)

theorem iPaW_lt {k j : Nat} {R : Reg → Word} {M : MachineState} (h : IPaW words k j env ret top regs m R M) :
    j < 2 ^ 64 := by
  obtain ⟨-, -, -, ⟨-, -, -, -, -, hj, -⟩, -⟩ := h
  exact hj.trans (BitVec.isLt _)

theorem iSbW_zero {k j : Nat} : Goes env p i Q ret top rest regs m 438 (ISbW words k j 0) := by
  rintro R M ⟨-, -, -, ⟨-, -, -, -, h0, h, -⟩, -⟩
  exact absurd (BitVec.toNat_eq.2 (by simpa using h0)) h

/-- **`main` is functionally correct on `words`**, given its parts. -/
theorem totalW (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} (hn : 416 ≤ need) (hend : env.heapEnd = 0x78000000#64) (words : List Word)
    (h14 : S14W env words p i need) (h28 : S28W env words p i need) (h64 : S64W env words p i need)
    (hCp : SCpW env words p i need) (h93 : S93W env words p i need) (hPh : SPhW env words p i need)
    (hPa : SPaW env words p i need) (hLf : SLfW env words p i need) (hLe : SLeW env words p i need)
    (hSb : SSbW env words p i need) (hPs : SPsW env words p i need) (hPe : SPeW env words p i need)
    (hFin : SFinW env words p i need) :
    HoldsT env p i need (MainPre env words) (MainPostW words) (Stop := AbortStop) := by
  rv_autoT hp stop [28] with [(by omega : env.stackLimit.toNat + 416 ≤ top.toNat)]
  have hC : MCtxW env words regs m := ⟨⟨hpre_6, hpre_7, hpre_8, hpre_9⟩, hend⟩
  have g254 := ret_okW env p i L hp hk hpre_3 hn hpre_10 hpre_11
  have gFin := hFin hstop hpre_3 hpre_10 hpre_11 hpre_2 hC (goes1 g254)
  have gPh : ∀ k, Goes env p i Q ret top rest regs m 262 (IPhW words k) :=
    goes_up (fun _ _ _ h => iPhW_lt h) fun k gk => by
      have gPe := hPe k hstop hpre_3 hpre_10 hpre_11 hpre_2 hC (goes2 gk gFin)
      have gPa : ∀ j, Goes env p i Q ret top rest regs m 336 (IPaW words k j) :=
        goes_up (fun _ _ _ h => iPaW_lt h) fun j gj => by
          have gPs := hPs k j hstop hpre_3 hpre_10 hpre_11 hpre_2 hC (goes2 gj gPe)
          have gSb : ∀ s, Goes env p i Q ret top rest regs m 438 (ISbW words k j s) := goes_down iSbW_zero
            fun s gs => hSb k j s hstop hpre_3 hpre_10 hpre_11 hpre_2 hC (goes2 gs gPs)
          have gSbA : Goes env p i Q ret top rest regs m 438 (ISbAW words k j) := fun R M ⟨s, h⟩ => gSb s R M h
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

/-- **`MainSpecW` from `main`'s functional total contract on every input.** -/
theorem mainSpecW_of {need : Nat}
    (h : ∀ words, HoldsT env p i need (MainPre env words) (MainPostW words) (Stop := AbortStop)) :
    MainSpecW env p i need := fun words =>
  (h words).holds_abort_code.mono (fun _ _ h => h) (fun _ _ _ _ _ h => fun h0 => verdict_of_mainAcc (h.1.2.1 h0))
    fun _ _ _ _ h => h

end Rv64mc.Proof.MainW

/-- info: 'Rv64mc.Proof.MainW.ret_okW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.MainW.ret_okW

/-- info: 'Rv64mc.Proof.MainW.totalW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.MainW.totalW

/-- info: 'Rv64mc.Proof.MainW.mainSpecW_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.MainW.mainSpecW_of
