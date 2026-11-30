/-
  Rv64mc.Proof.WalkC.S5TFJ

  The joins of the tail of `walk`'s combined part `S5C` (template labels 382 to 524) and what they need.

  * **The functional fact of the tail** (`FT`): from the loop's first state `Ms` (`Sep5`), the transcript `tk` after
    `sample` at the memory `M1` just after it (with `BaseM`), `KF` to both, the rest of the run `kKec` of the bus
    claims, the tables' claims and the public input's two claims at the challenge `ch` and length `nn`; the first
    `k` public claims pushed, all of them robust to frame words and the spare capacity (`CCsN`); facts `P` of the
    registers.
  * **The joins** `J416C`, `J440C`, `J473C`, `J494C`: `WalkB`'s (`J416B` ...) with `FT`.
  * **Helpers**: `placement0_le` (`committed(0)` of `build_layout`'s value at most `30` variables), `trAt_keepK`,
    `digest_keep` (the public input's digest at a state with `BaseM`), `retW_err3J`, `rpub_some`, `rpub_none`.

  ## Main definitions

  * `FT`, `J416C`

  ## Main results

  * `placement0_le`, `trAt_keepK`, `digest_keep`, `retW_err3J`, `rpub_some`, `rpub_none`
-/

import Rv64mc.Proof.WalkC.S5TFK
import Rv64mc.Proof.Layout.LayoutOkModel

namespace Rv64mc.Proof.WalkC

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.WalkT (Ctx BaseM tr)
open Rv64mc.Spec.Walk.Execution (PreAl)
open Rv64mc.Proof.WalkW (InvW Gh GhOk RunEq Sep5 kKec kPub kAnn t0 RetW)
open Rv64mc.Proof.WalkB (J416B)

variable {env : Env}

/-! ## The Model -/

theorem srcOf_zero : (Layout.LayoutOkModel.srcOf Model.tablesRust)[0]? = some .mem := by decide +kernel

/-- **`committed(0)` of a layout `build_layout` built has at most `30` variables** (`log_memory`). -/
theorem placement0_le {len : ℕ} {lm : BitVec 64} {rows : List (BitVec 64)} {l : Model.LayoutRust}
    (h : Model.buildLayoutRust len lm rows = some l) {p : Model.PlacementRust} (hp : l.committed 0 = some p) :
    p.variableCount ≤ 30 := by
  unfold Model.buildLayoutRust at h
  cases hs : Model.log2StrictRust (BitVec.ofNat 64 len) with
  | none => rw [hs] at h; cases h
  | some logLength =>
    rw [hs] at h
    simp only [Option.bind_eq_bind, Option.bind_some] at h
    split_ifs at h with hc
    simp only [Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨ps, hps, rfl⟩ := h
    obtain ⟨h1, h2, -⟩ := hc
    rw [Layout.LayoutOkModel.columnKappasRust_src] at hps
    obtain ⟨t, ht⟩ : ∃ t, Layout.LayoutOkModel.srcOf Model.tablesRust = .mem :: t := by
      cases e : Layout.LayoutOkModel.srcOf Model.tablesRust with
      | nil => have := srcOf_zero; rw [e] at this; cases this
      | cons a t => have := srcOf_zero; rw [e] at this; cases this; exact ⟨t, rfl⟩
    rw [ht] at hps
    simp only [List.map_cons, List.zipIdx_cons, List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at hps
    obtain ⟨b, hb, rest, -, rfl⟩ := hps
    unfold Model.LayoutRust.committed at hp
    simp only [List.getD_cons_zero] at hp
    subst hp
    unfold Model.placementRust at hb
    have hq : Model.qkeccakSlotRust 0 = none := by decide
    have ho : Model.isOutputLaneRust 0 = false := by decide
    simp only [hq, ho] at hb
    simp only [Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff, Option.some.injEq] at hb
    obtain ⟨o, -, ho'⟩ := hb
    rw [← ho']
    rw [BitVec.le_def] at h2
    simpa [Layout.LayoutOkModel.Src.eval] using h2

/-- **`kPub` runs on**: `committed(0)` some placement, the rest `kKec` with the public claims, the sponge sampled. -/
theorem rpub_some {bc : Model.BytecodeRust} {pi : List (BitVec 8)} {pf : Proof} {g : Gh}
    {bus : Model.BusResultRust} {evs : List (List E × List E)} {tk : Model.TState} {p : Model.PlacementRust}
    (h : RunEq bc pi pf (kPub pi g.layout g.rows g.rate g.root g.oodPoint g.oodValue bus evs) tk)
    (hc : g.layout.committed 0 = some p) (hp : 0 < p.variableCount) :
    RunEq bc pi pf (kKec g.layout g.rows g.rate g.root g.oodPoint g.oodValue bus
      (bus.claims ++ Model.tableClaimsRust evs ++ pubC pi tk.sponge.sample.1 p.variableCount) evs)
      { tk with sponge := tk.sponge.sample.2 } :=
  RunEq.bind_some (x := Model.publicInputRust g.layout pi) h (pub_run _ _ _ _ hc hp)

/-- **`kPub` fails**: `committed(0)` refuses column `0`. -/
theorem rpub_none {bc : Model.BytecodeRust} {pi : List (BitVec 8)} {pf : Proof} {g : Gh}
    {bus : Model.BusResultRust} {evs : List (List E × List E)} {tk : Model.TState}
    (h : RunEq bc pi pf (kPub pi g.layout g.rows g.rate g.root g.oodPoint g.oodValue bus evs) tk)
    (hc : g.layout.committed 0 = none) : ((kAnn bc pi).run (t0 bc pi pf)).isSome = false :=
  RunEq.bind_none (x := Model.publicInputRust g.layout pi) h (pub_none _ _ _ hc)

private theorem add_ofNat_zero (x : Word) : x + BitVec.ofNat 64 0 = x := BitVec.add_zero x

/-- **An `Err` in three stores at the result `a`**: the result's tag. -/
theorem retW_err3J {bc : Model.BytecodeRust} {pi : List (BitVec 8)} {pf : Proof} {regs : Reg → Word}
    {M : MachineState} {a v w : Word} (ha : regs .x10 = a) (h : ((kAnn bc pi).run (t0 bc pi pf)).isSome = false) :
    RetW bc pi pf regs (((M.setMem a 18446744073709551615#64).setMem (a + 8#64) v).setMem (a + 16#64) w) := by
  refine WalkW.RetW.of_err h ?_
  rw [ha, show Layouts.ResultSummary.tagOffset = 0 from rfl, add_ofNat_zero,
    MachineState.getMem_setMem_ne (by bv_omega), MachineState.getMem_setMem_ne (by bv_omega),
    MachineState.getMem_setMem_eq]

/-! ## Memory -/

/-- **The transcript kept**, as `trAt_keepE`, from a memory agreeing with the entry below its `NEXT` and at and above
    `top` outside the result, the transcript's proof the argument. -/
theorem trAt_keepK {top : Word} {regs : Reg → Word} {m M X : MachineState} {bc : Model.BytecodeRust}
    {pi : List (BitVec 8)} {pf : Proof} {t : Model.TState} (hC : Ctx env top regs m)
    (hAl : PreAl env bc pi pf regs m) (h328 : M.getMem (tr top + 328#64) = regs .x13)
    (hMm : ∀ b : Word, b.toNat < (env.next m).toNat → M.getMem b = m.getMem b)
    (hMt : ∀ b : Word, top.toNat ≤ b.toNat → ¬ WalkT.Out regs m b → M.getMem b = m.getMem b)
    (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat)
    (hT : TranscriptAt env M (tr top) t) (hn : (env.next M).toNat ≤ (env.next X).toNat)
    (hlo : ∀ b : Word, b.toNat < (env.next m).toNat → X.getMem b = M.getMem b)
    (hhi : ∀ b : Word, top.toNat ≤ b.toNat → ¬ WalkT.Out regs m b → X.getMem b = M.getMem b)
    (htr : ∀ b : Word, top.toNat ≤ b.toNat + 1112 → b.toNat + 752 < top.toNat → X.getMem b = M.getMem b) :
    TranscriptAt env X (tr top) t := by
  have hlay := env.layout
  have hS := hC.hS
  have etr : (tr top).toNat = top.toNat - 1112 := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hpO := hC.pO
  unfold Env.Owned at hpO
  simp only [Layouts.Proof.byteSize] at hpO
  obtain ⟨hPre, -⟩ := hAl
  obtain ⟨-, -, -, -, -, -, -, hPB, -, -, hAp⟩ := hPre
  have hRA : ∀ b, InRange (regs .x13) Layouts.Proof.byteSize b → ¬ WalkT.Out regs m b := fun b h1 h2 => by
    unfold WalkT.Out InRange at h2
    unfold InRange at h1
    unfold Apart at hAp
    simp only [Layouts.Proof.byteSize, Layouts.ResultSummary.byteSize] at h1 h2 hAp
    omega
  have hKq : Keeps m M (regs .x13) Layouts.Proof.byteSize := fun b hb => by
    unfold InRange at hb
    simp only [Layouts.Proof.byteSize] at hb
    rcases hpO.1 with h | h
    · exact hMm b (by omega)
    · exact hMt b (by omega) (hRA b ⟨by omega, by simp only [Layouts.Proof.byteSize]; omega⟩)
  have hKX : Keeps M X (regs .x13) Layouts.Proof.byteSize := fun b hb => by
    unfold InRange at hb
    simp only [Layouts.Proof.byteSize] at hb
    rcases hpO.1 with h | h
    · exact hlo b (by omega)
    · exact hhi b (by omega) (hRA b ⟨by omega, by simp only [Layouts.Proof.byteSize]; omega⟩)
  have hPA : ProofAt env m (regs .x13) pf := ⟨by simp only [Layouts.Proof.byteSize]; omega, hPB.1, hPB.2⟩
  have hBl : Below env m M X := ⟨hMm, hlo, hn⟩
  have e328 : tr top + BitVec.ofNat 64 Layouts.Transcript.proof = tr top + 328#64 := rfl
  have hP := hT.proof
  rw [e328, h328] at hP
  refine trAt_keepP hT (by simp only [Layouts.Transcript.byteSize]; omega) (fun b hb => htr b ?_ ?_) ?_
  · unfold InRange at hb; rw [etr] at hb; omega
  · unfold InRange at hb; simp only [Layouts.Transcript.byteSize] at hb; rw [etr] at hb; omega
  · rw [e328, h328]
    exact ProofAt.keep2 hBl hPA hP hKq hKX


/-- **The public input's digest at a state with `BaseM`**: owned at the entry, apart from the result. -/
theorem digest_keep {ret top : Word} {regs : Reg → Word} {m M : MachineState} {bc : Model.BytecodeRust}
    {pi : List (BitVec 8)} {pf : Proof} (hC : Ctx env top regs m) (hAl : PreAl env bc pi pf regs m)
    (h2 : regs .x2 = top) (hB : BaseM env ret top regs m M) (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat)
    (hal : top.toNat % 16 = 0) : DigestAt M (regs .x12) pi := by
  have hlay := env.layout
  have hS := hC.hS
  have haS := hC.aS
  obtain ⟨-, -, -, -, hO, hD, -, -, -, hAp, -⟩ := hAl.1
  rw [h2] at hO
  unfold Env.Owned at hO
  unfold Apart at hAp
  simp only [Layouts.Digest.byteSize, Layouts.ResultSummary.byteSize] at hO hAp
  have hl := hD.1
  simp only [Layouts.Digest.byteSize] at hl
  refine ⟨hD.1, hD.2.keep fun k hk => getByte_congr ?_⟩
  have ek : (regs .x12 + BitVec.ofNat 64 k).toNat = (regs .x12).toNat + k := toNat_add_ofNat (by omega)
  have ea := toNat_alignToDword (regs .x12 + BitVec.ofNat 64 k)
  rw [ek] at ea
  rcases hO.1 with h | h
  · exact base_below hB hC hlim _ (by omega)
  · refine base_above hB hlim _ (by omega) fun ho => ?_
    unfold WalkT.Out InRange at ho
    simp only [Layouts.ResultSummary.byteSize] at ho
    omega

/-! ## The functional fact of the tail -/

/-- **The tail's functional fact** at `M`: see the module docstring. The claims' header is at `sp + 0x3c8`. -/
def FT (env : Env) (bc : Model.BytecodeRust) (pi : List (BitVec 8)) (pf : Proof) (ret top : Word)
    (regs : Reg → Word) (m Ms : MachineState) (c0 q0 rq rn : Word) (k : Nat) (P : E → Nat → Prop)
    (M : MachineState) : Prop :=
  ∃ (g : Gh) (bus : Model.BusResultRust) (evs : List (List E × List E)) (tk : Model.TState) (M1 : MachineState)
    (ch : E) (nn : Nat),
    RunEq bc pi pf (kKec g.layout g.rows g.rate g.root g.oodPoint g.oodValue bus
      (bus.claims ++ Model.tableClaimsRust evs ++ pubC pi ch nn) evs) tk ∧
      GhOk bc g ∧ Sep5 env bc top Ms c0 q0 rq rn g bus evs ∧ TranscriptAt env M1 (tr top) tk ∧
      BaseM env ret top regs m M1 ∧ (env.next M1).toNat ≤ (env.next M).toNat ∧ KF top Ms M1 M ∧
      CCsN env top M (M.getMem (top + 18446744073709551320#64)) (M.getMem (top + 18446744073709551328#64))
        (M.getMem (top + 18446744073709551336#64))
        (bus.claims ++ Model.tableClaimsRust evs ++ (pubC pi ch nn).take k) ∧ P ch nn

/-- **After `committed(0)`'s `Ok`** (label 416): `J416B` with `FT`, no public claim pushed, the challenge's limbs in
    `s8`, `s9`, the halves' words in `s10`, `s4`, `s3`, `s5`, the public point's length in `a2`. -/
def J416C (Ms : MachineState) (c0 q0 rq rn : Word) (La : Model.LayoutRust) : InvW :=
  fun bc pi pf env ret top regs m R M => J416B Ms c0 q0 rq rn La env ret top regs m R M ∧
    FT env bc pi pf ret top regs m Ms c0 q0 rq rn 0 (fun ch nn =>
      R .x24 = (Model.limbs ch).1 ∧ R .x25 = (Model.limbs ch).2 ∧
      R .x26 = (Model.digestHalvesRust pi).1.1 ∧ R .x20 = (Model.digestHalvesRust pi).1.2 ∧
      R .x19 = (Model.digestHalvesRust pi).2.1 ∧ R .x21 = (Model.digestHalvesRust pi).2.2 ∧ (R .x12).toNat = nn) M

end Rv64mc.Proof.WalkC

/-- info: 'Rv64mc.Proof.WalkC.placement0_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.WalkC.placement0_le

/-- info: 'Rv64mc.Proof.WalkC.trAt_keepK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.WalkC.trAt_keepK
