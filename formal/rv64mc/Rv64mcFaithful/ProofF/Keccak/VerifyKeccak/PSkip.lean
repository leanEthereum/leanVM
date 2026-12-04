/-
  Rv64mcFaithful.ProofF.Keccak.VerifyKeccak.PSkip

  **Part K of `verify_keccak`, the unchecked side** (labels 1094 to 1096): on an unchecked transcript the inputs'
  check is skipped (`whenChecked`), so the Model's run from the slices on is `some` of the openings at `t10`; the
  code sets `x26` to the hole list and reloads the result's pointer from `0x60`, and joins the `Ok` side at 1096.

  ## Main results

  * `Heap.mono`, `In.mono`, `In.regs`: the heap's bound raised, the registers `In` reads moved
  * `kFinish_skip`, `kFinish_run`: the rest from the slices on, skipped or run
  * `skip_proof`: `SkipGoal`
-/

import Rv64mcFaithful.ProofF.Keccak.VerifyKeccak.PDrops

namespace Rv64mc.ProofF.Keccak.VerifyKeccak

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Keccak.Pending Rv64mc.ProofF.Heap
open Rv64mc.GenF.Verifier.Keccak.VerifyKeccak (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {n : Needs} {need : Nat}

/-- The heap's bound raised. -/
theorem Heap.mono {X : Ctx} {bs : List Hole} {δ δ' : Nat} {M : MachineState} (h : Heap X bs δ M) (hd : δ ≤ δ') :
    Heap X bs δ' M := by
  obtain ⟨⟨g, hat, hhi⟩, hnd, hbs, hlv⟩ := h
  exact ⟨⟨g, hat, by omega⟩, hnd,
    fun b hb => ⟨(hbs b hb).1, by have := (hbs b hb).2.1; omega, (hbs b hb).2.2⟩, hlv⟩

/-- **`Tl` reads `x2`, `x9`, `x20`, `x23`, `x27`.** -/
theorem Tl.regs {X : Ctx} {V : Vals} {bS bL bF bC : List Hole} {r r' : Reg → Word} {M : MachineState}
    (h : Tl X V bS bL bF bC r M) (h2 : r' .x2 = r .x2) (h9 : r' .x9 = r .x9) (h20 : r' .x20 = r .x20)
    (h23 : r' .x23 = r .x23) (h27 : r' .x27 = r .x27) : Tl X V bS bL bF bC r' M := by
  obtain ⟨⟨hEnt, hx2, hr⟩, a1, a2, a3, a4, a5, a6, a7, a8, a20, a9, a23, a27⟩ := h
  exact ⟨⟨hEnt, h2.trans hx2, hr⟩, a1, a2, a3, a4, a5, a6, a7, a8, h20.trans a20, h9.trans a9, h23.trans a23,
    h27.trans a27⟩

/-- **`In` reads `Tl`'s registers and `x8`, `x18`, `x19`, `x21`, `x24`.** -/
theorem In.regs {X : Ctx} {V : Vals} {bs : List Hole} {δ : Nat} {t10 : Model.TState} {r r' : Reg → Word}
    {M : MachineState} (h : In X V bs δ t10 r M) (h2 : r' .x2 = r .x2) (h8 : r' .x8 = r .x8) (h9 : r' .x9 = r .x9)
    (h18 : r' .x18 = r .x18) (h19 : r' .x19 = r .x19) (h20 : r' .x20 = r .x20) (h21 : r' .x21 = r .x21)
    (h23 : r' .x23 = r .x23) (h24 : r' .x24 = r .x24) (h27 : r' .x27 = r .x27) : In X V bs δ t10 r' M := by
  obtain ⟨bS, bL, bF, bC, bO, bLow, bIs, bSl, hTl, hbs, hH, hR, hTr, hO, h40, h38, hLow, hIs, hRow, hSl, h10⟩ := h
  refine ⟨bS, bL, bF, bC, bO, bLow, bIs, bSl, hTl.regs h2 h9 h20 h23 h27, hbs, hH, hR, hTr, hO, h40, h38, ?_, ?_,
    hRow, ?_, h10⟩
  · rw [h18, h21]; exact hLow
  · rw [h19, h8]; exact hIs
  · rw [h24]; exact hSl

/-- `In`'s bound raised. -/
theorem In.mono {X : Ctx} {V : Vals} {bs : List Hole} {δ δ' : Nat} {t10 : Model.TState} {r : Reg → Word}
    {M : MachineState} (h : In X V bs δ t10 r M) (hd : δ ≤ δ') : In X V bs δ' t10 r M := by
  obtain ⟨bS, bL, bF, bC, bO, bLow, bIs, bSl, hTl, hbs, hH, rest⟩ := h
  exact ⟨bS, bL, bF, bC, bO, bLow, bIs, bSl, hTl, hbs, hH.mono hd, rest⟩

theorem vkS892_le_1174 (ls : Nat) : vkS892 ls ≤ vkS1174 ls := by
  show vkS 24 ls ≤ vkS (24 + 1) ls
  rw [vkS_succ 24]; omega

/-- **The openings, once the check is past**: the rest from the slices on is `some` of them at `t`. -/
theorem kFinish_run {shape : Model.KeccakShape} {claim : KeccakClaim} {outs : Option (List E × E)} {low : List E}
    {is : List E × List E × E} {slices : List E} {t : Model.TState}
    (h : (Model.TM.whenChecked (do
      let atLow ← Model.TM.ofOption (Model.multilinearEvalRust claim.mu low)
      let d ← Model.TM.ofOption (Model.dotRust is.2.1 slices)
      Model.TM.require (atLow * d = is.2.2))).run t = some ((), t)) :
    (kFinish shape claim outs low is slices).run t =
      some (⟨outs, (low ++ claim.point.take shape.packBits ++ is.1, slices)⟩, t) := by
  unfold kFinish
  simp only [StateT.run_bind, h]
  rfl

theorem whenChecked_skip' {t : Model.TState} (h : t.checked = false) (x : Model.TM Unit) :
    (Model.TM.whenChecked x).run t = some ((), t) := by
  change (if t.checked = true then x else pure ()) t = _
  simp [h]; rfl

/-- **On an unchecked transcript** the check is skipped. -/
theorem kFinish_skip {shape : Model.KeccakShape} {claim : KeccakClaim} {outs : Option (List E × E)} {low : List E}
    {is : List E × List E × E} {slices : List E} {t : Model.TState} (h : ¬ t.checked) :
    (kFinish shape claim outs low is slices).run t =
      some (⟨outs, (low ++ claim.point.take shape.packBits ++ is.1, slices)⟩, t) := by
  refine kFinish_run (whenChecked_skip' (by simpa using h) _)

/-- **The `Ok` join's Model facts** from `ContF` and the rest's value. -/
theorem ok_of_cont {X : Ctx} {V : Vals} {t10 : Model.TState} (hK : ContF X V t10)
    (h : (kFinish X.shape V.cl (V.outs X) V.low V.is V.sl).run t10 = some (V.opening X, t10)) :
    (Model.verifyKeccakRust X.shape X.inst X.output).run X.t = some (V.opening X, t10) ∧
      ¬ vkFail X.shape X.inst X.output X.t :=
  ⟨hK.1.trans h, fun hf => hK.2.1 hf⟩

set_option rv_sym.heap true in
/-- **K, the unchecked side**: labels 1094 and 1095, to the `Ok` join. -/
theorem skip_proof : SkipGoal env p i L n need := by
  intro X Q ret rest V t10 r M he F hE hst hC k
  obtain ⟨⟨bs, hIn⟩, hck, hK⟩ := hC
  have hOk := ok_of_cont hK (kFinish_skip hck)
  have htop : 0xa50 ≤ X.top.toNat := top_ge F
  have hp := F.hp
  have hwin : WindowsH X.env X.top X.m := he ▸ F.win
  have hwf := hwin.winFacts
  unfold WinFacts at hwf
  have hroom := F.room 80 (by simp [Needs.all])
  rw [← he] at hroom
  have hal : X.top.toNat % 16 = 0 := F.al
  obtain ⟨bS, bL, bF, bC, bO, bLow, bIs, bSl, hTl, -⟩ := id hIn
  have h2 : r .x2 = X.sp := hTl.1.2.1
  have h23 : r .x23 = allocA := hTl.2.2.2.2.2.2.2.2.2.2.2.1
  have h60 : M.getMem (X.at_ 0x60) = X.res := hTl.2.1.1
  have hcode : M.code = X.m.code := hTl.1.2.2.2.2.2
  have hR := And.intro h2 h23
  replace hIn : True → In X V bs (vkS892 X.ls) t10 r M := fun _ => hIn
  clear hTl
  unfold AtO
  rv_introT hR
  rv_symTH hp stop [2192]
  any_goals fr_side htop hwin hcode
  refine k _ _ ⟨⟨bs, ((hIn trivial).regs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_).mono (vkS892_le_1174 X.ls)⟩, hOk.1, hOk.2,
    ?_, ?_⟩
  all_goals dsimp only [Tactic.rf]
  · exact h2.symm
  · exact h23.symm
  · exact h60
  · rfl

end Rv64mc.ProofF.Keccak.VerifyKeccak

/-- info: 'Rv64mc.ProofF.Keccak.VerifyKeccak.skip_proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Keccak.VerifyKeccak.skip_proof
