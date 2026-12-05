/-
  Rv64mcFaithful.FinalF.Start

  `_start` of the faithful image is total from a total contract of `main` over `EnvH` (`HoldsTH`), and the loaded
  faithful image halts: the counterparts of `Start.totalPost` and `halts_of_main_post` (`Final/Complete.lean`).

  `Start.totalPostH`: over `_start`'s template (`GenF.Start.tmpl`, the same as the legacy image's), from `HoldsTH` of
  `main` on the input `words` with postcondition `Post` and stopping set `Stop`, every run from `_start`'s entry ends
  inside the program with `a0` in `V`, where `V` holds of `a0` wherever `main` returns (`hPV`) or may stop (`hSV`).
  `MainPreH` reads only `a0` and memory, which `_start`'s sets of `gp`, `sp` and `ra` keep; `main`'s windows are the
  ones at `sp = 0xbffffff0`.

  `halts_of_mainH`: from `Start.totalPostH`, `halts_of_lift` (`Final/Transfer.lean`) gives a halting run of the
  statement's machine on the loaded faithful image (`Loaded GenF.image words`). The image's facts (its functions,
  `_start` at the entry, `main` its callee) come from the kernel's checks (`GenF.wordsIn`, `GenF.entry_check`) and
  the link step's (`GenF.Start.tmpl_eq`, `GenF.Start.wf`); what is left is about `env`: the static data in place
  gives `env.Static`, the image's code gives `WindowsH`, and the stack fits.

  ## Main results

  * `Start.totalPostH`, `halts_of_mainH`
-/

import Rv64mc.Final.Transfer
import Rv64mc.Final.Image
import Rv64mcFaithful.Image
import Rv64mcFaithful.ProofF.Main.DecodeStmt

namespace Rv64mc.FinalF

open RiscvZkvm.Rv64 MachineChecked.RiscV MachineChecked.RiscV.Lift Lprog Lprog.RiscV Tools.ToLean
open Rv64mc.ProofF.Main (MainPreH)

namespace Start

/-- **`_start` is total**, at Lprog, from a total contract of `main` over `EnvH` on the input `words` with
    postcondition `Post` and stopping set `Stop`: the run ends inside the program with `a0` in `V`, where `V` holds of
    `a0` wherever `main` returns (`hPV`) or may stop (`hSV`). -/
theorem totalPostH (env : EnvH) (p : Lprog (Op Reg) Reg) (i : Nat) (L : GenF.Start.Link)
    (hp : p[i]? = some (GenF.Start.tmpl L)) (hL : GenF.Start.Link.WF p L) {need : Nat}
    (hstack : env.stackLimit.toNat + need ≤ 0xbffffff0) {words : List Word}
    {Post Stop : (Reg → Word) → MachineState → (Reg → Word) → MachineState → Prop}
    {W : (Reg → Word) → MachineState → Word → Prop} {V : Word → Prop}
    (hPV : ∀ regs m r' m', Post regs m r' m' → V (r' .x10))
    (hSV : ∀ regs m r' m', Stop regs m r' m' → V (r' .x10))
    (hmain : HoldsTH env p L.main.idx need (MainPreH words) Post W Stop)
    {regs : Reg → Word} {m : MachineState} (hst : env.Static m) (hpre : MainPreH words regs m)
    (hwin : WindowsH env 0xbffffff0#64 m) {ret top : Word} :
    rvIsa.Total p stmtCtx (WinOk p) (fun s => s.stack ≠ [] ∧ V (s.regs .x10))
      ⟨[⟨i, 0, ret, top⟩], regs, m⟩ := by
  obtain ⟨h10, hcap, hin⟩ := hpre
  refine Total.label hp rfl (WinOk.of_ne hp rfl nofun) ?_
  refine Total.set hp rfl (WinOk.of_set hp rfl) ?_
  refine Total.label hp rfl (WinOk.of_ne hp rfl nofun) ?_
  refine Total.set hp rfl (WinOk.of_set hp rfl) ?_
  refine Total.label hp rfl (WinOk.of_ne hp rfl nofun) ?_
  refine Total.set hp rfl (WinOk.of_set hp rfl) ?_
  refine Total.label hp rfl (WinOk.of_ne hp rfl nofun) ?_
  refine Total.set hp rfl (WinOk.of_set hp rfl) ?_
  refine Total.label hp rfl (WinOk.of_ne hp rfl nofun) ?_
  refine Total.set hp rfl (WinOk.of_set hp rfl) ?_
  refine Total.label hp rfl (WinOk.of_ne hp rfl nofun) ?_
  refine Total.set hp rfl (WinOk.of_set hp rfl) ?_
  refine Total.label hp rfl (WinOk.of_ne hp rfl nofun) ?_
  refine HoldsTH.call hmain hp rfl (callee_site hL.main hL.s0 (by simp [updReg_apply, Expr.eval]))
    ?_ hst ⟨by simpa [updReg_apply] using h10, hcap, hin⟩ ?_ ?_
    (fun _ _ _ _ hs _ => ⟨nofun, hSV _ _ _ _ hs⟩) ?_
  · simp only [lsym_simp]
    exact hstack
  · simp only [lsym_simp]
    decide
  · simp only [lsym_simp]
    exact hwin
  · intro r' m' _ _ _ _ hret
    refine Total.label hp rfl (WinOk.of_ne hp rfl nofun) ?_
    refine Total.set hp rfl (WinOk.of_set hp rfl) ?_
    refine Total.label hp rfl (WinOk.of_ne hp rfl nofun) ?_
    refine Total.ext_done hp rfl (by simp [stmtCtx, updReg_apply, Expr.eval, BinOp.eval])
      (WinOk.of_ne hp rfl nofun) ⟨nofun, ?_⟩
    simpa [updReg_apply] using hPV _ _ _ _ hret

end Start

/-- **The faithful image's run on `words` ends with `a0` in `V`**, if `main` keeps a total contract over `env` on
    `words` whose postcondition and stopping set fix `V` of `a0`, where the image's static data gives `env.Static`,
    its code gives the windows at `_start`'s stack top, and `main`'s stack fits below it. -/
theorem halts_of_mainH {env : EnvH} {need : Nat} {words : List Word}
    {Post Stop : (Reg → Word) → MachineState → (Reg → Word) → MachineState → Prop}
    {W : (Reg → Word) → MachineState → Word → Prop} {V : Word → Prop}
    (hstatic : ∀ m : MachineState, (∀ p ∈ GenF.image.data, m.getMem p.1 = p.2) → env.Static m)
    (hwin : ∀ m : MachineState, m.code = GenF.image.codeAt → WindowsH env 0xbffffff0#64 m)
    (hstack : env.stackLimit.toNat + need ≤ 0xbffffff0)
    (hPV : ∀ regs m r' m', Post regs m r' m' → V (r' .x10))
    (hSV : ∀ regs m r' m', Stop regs m r' m' → V (r' .x10))
    (hmain : HoldsTH env (liftProg GenF.fns) GenF.Idx.Main need (MainPreH words) Post W Stop)
    {s : MachineState} (hl : Loaded GenF.image words s) :
    ∃ n v, Halts s n v ∧ V v := by
  have ⟨hpc, hc, hdata, hin, h10, hcap⟩ := hl
  have hfns : GenF.fns = fnsOf GenF.words := rfl
  have hstart := GenF.Start.tmpl_eq
  have := hstart
  simp only [liftProg, List.getElem?_map, Option.map_eq_some_iff] at this
  obtain ⟨fn, hg, -⟩ := this
  have hbase : fn.base = GenF.Start.link.base := by
    rw [getElem?_liftProg hg] at hstart
    exact congrArg Lfundef.addr (Option.some.inj hstart)
  have hentry : GenF.Start.link.base = GenF.image.entry := by simpa using GenF.entry_check
  exact halts_of_lift (hfns ▸ progOk_of_wordsIn GenF.wordsIn) hg (by rw [hpc, hbase, hentry])
    (codeAt_of_loaded (hfns ▸ fnsIn_of_wordsIn GenF.wordsIn) hl) (fun _ h => h)
    (Start.totalPostH env (liftProg GenF.fns) GenF.Idx.Start GenF.Start.link hstart GenF.Start.wf hstack hPV hSV
      hmain (hstatic s hdata) ⟨h10, hcap, hin⟩ (hwin s hc))

end Rv64mc.FinalF

/-- info: 'Rv64mc.FinalF.Start.totalPostH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.FinalF.Start.totalPostH

/-- info: 'Rv64mc.FinalF.halts_of_mainH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.FinalF.halts_of_mainH
