/-
  Rv64mc.Proof.WalkC.S5TFDefs

  What the tail of `walk`'s combined part `S5C` (template labels 382 to 524, the public input's two claims) carries
  besides `WalkB`'s no-abort cuts.

  * **The Model's step** (`pubPt`, `pubC`, `pub_run`, `pub_none`): `publicInputRust` samples the challenge, reads
    `committed(0)`, and returns the two public claims at the point `vec![0; n]` with the challenge at `0`.
  * **The claims robust to frame words** (`Keep5N`, `CCsN`): `CCsS` asks a memory to keep `PW`, which holds the
    transcript, and `Sponge::sample` writes the transcript. The claims read no frame word, so `CCsS` gives the same
    statement without `PW` (`CCsS.toN`, a memory that takes `PW` from the state); `CCsN` gives `CCsS` back
    (`CCsN.toS`), and is kept by a store into the spare capacity or a call (`CCsN.keep`), a push (`CCsN.push`) and a
    grow (`CCsN.grow`).
  * **The frame words the end reads** (`KF`): `W5F` kept since the loop's first state `Ms` (for `Sep5`) and the
    transcript's bytes since the state after `sample` (for `trAt_keepE`).

  ## Main definitions

  * `pubPt`, `pubC`, `Keep5N`, `CCsN`, `TW`, `KF`

  ## Main results

  * `pub_run`, `pub_none`, `CCsS.toN`, `CCsN.toS`, `CCsN.keep`, `CCsN.push`, `CCsN.grow`, `KF.set`, `KF.frame`
-/

import Rv64mc.Proof.WalkC.S524Defs
import Rv64mc.Proof.WalkC.TrKeep
import Rv64mc.Proof.WalkC.S5Loop
import Rv64mc.Proof.Multilinear.MultilinearEvalKW

namespace Rv64mc.Proof.WalkC

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.WalkW (CCs W5F)
open Rv64mc.Proof.WalkW.S5P (PW)
open Rv64mc.Spec.Bus (ColumnClaimAt)

variable {env : Env}

/-! ## The Model's step -/

/-- The public point: `n` zeros, the challenge at `0`. -/
def pubPt (ch : E) (n : Nat) : List E := (List.replicate n (0 : E)).set 0 ch

/-- The line through the two `K`s at the challenge. -/
def pubV (a b : BitVec 64) (ch : E) : E := (Model.multilinearEvalRust [Model.eNew a, Model.eNew b] [ch]).getD 0

/-- **The public input's two claims**: columns `0` and `1` at the public point, the halves' lines at the challenge. -/
def pubC (pi : List (BitVec 8)) (ch : E) (n : Nat) : List ColumnClaim :=
  [⟨0, pubPt ch n, pubV (Model.digestHalvesRust pi).1.1 (Model.digestHalvesRust pi).2.1 ch⟩,
    ⟨1, pubPt ch n, pubV (Model.digestHalvesRust pi).1.2 (Model.digestHalvesRust pi).2.2 ch⟩]

theorem pubV_eq (a b : BitVec 64) (ch : E) :
    Model.multilinearEvalRust [Model.eNew a, Model.eNew b] [ch] = some (pubV a b ch) := by
  unfold pubV
  rw [Multilinear.MultilinearEvalKW.eval_eq]
  rfl

/-- **`publicInputRust` succeeds** where `committed(0)` is some placement of at least one variable. -/
theorem pub_run (l : Model.LayoutRust) (pi : List (BitVec 8)) (t : Model.TState) (p : Model.PlacementRust)
    (hc : l.committed 0 = some p) (hp : 0 < p.variableCount) :
    (Model.publicInputRust l pi).run t =
      some (pubC pi t.sponge.sample.1 p.variableCount, { t with sponge := t.sponge.sample.2 }) := by
  unfold Model.publicInputRust
  simp only [hc, pubV_eq, Model.TM.ofOption, pure_bind, hp, ite_true]
  rfl

/-- **`publicInputRust` fails** where `committed(0)` refuses column `0`. -/
theorem pub_none (l : Model.LayoutRust) (pi : List (BitVec 8)) (t : Model.TState) (hc : l.committed 0 = none) :
    (Model.publicInputRust l pi).run t = none := by
  unfold Model.publicInputRust
  simp only [hc, Model.TM.ofOption]
  simp [Model.TM.sample, Model.TM.fail, StateT.run, bind, StateT.bind]

/-! ## The claims robust to frame words -/

/-- **`X` agrees with `M` below `NEXT M` outside `[lo, hi)` and at and above `top`**, `NEXT` no lower: `Keep5`
    without the frame words. -/
def Keep5N (env : Env) (top : Word) (M X : MachineState) (lo hi : Nat) : Prop :=
  (env.next M).toNat ≤ (env.next X).toNat ∧
    (∀ b : Word, b.toNat < (env.next M).toNat → (b.toNat < lo ∨ hi ≤ b.toNat) → X.getMem b = M.getMem b) ∧
    ∀ b : Word, top.toNat ≤ b.toNat → X.getMem b = M.getMem b

theorem Keep5N.refl {top : Word} {M : MachineState} {lo hi : Nat} : Keep5N env top M M lo hi :=
  ⟨Nat.le_refl _, fun _ _ _ => rfl, fun _ _ => rfl⟩

theorem Keep5N.trans {top : Word} {M X Y : MachineState} {lo hi : Nat} (h1 : Keep5N env top M X lo hi)
    (h2 : Keep5N env top X Y lo hi) : Keep5N env top M Y lo hi :=
  ⟨h1.1.trans h2.1, fun b hb ho => (h2.2.1 b (by have := h1.1; omega) ho).trans (h1.2.1 b hb ho),
    fun b hb => (h2.2.2 b hb).trans (h1.2.2 b hb)⟩

theorem Keep5N.widen {top : Word} {M X : MachineState} {lo hi lo' hi' : Nat} (h : Keep5N env top M X lo' hi')
    (h1 : lo ≤ lo') (h2 : hi' ≤ hi) : Keep5N env top M X lo hi :=
  ⟨h.1, fun b hb ho => h.2.1 b hb (by omega), h.2.2⟩

theorem Keep5.toN {top : Word} {M X : MachineState} {lo hi : Nat} (h : Keep5 env top M X lo hi) :
    Keep5N env top M X lo hi :=
  ⟨h.1, h.2.1, h.2.2.1⟩

/-- **The claims `cs` (capacity `c`, pointer `q`, length `l`) at every memory `Keep5N` to `M` outside the spare
    capacity.** -/
def CCsN (env : Env) (top : Word) (M : MachineState) (c q l : Word) (cs : List ColumnClaim) : Prop :=
  ∀ X, Keep5N env top M X (q.toNat + 48 * l.toNat) (q.toNat + 48 * c.toNat) → CCs env X q l cs

theorem CCsN.toS {top : Word} {M : MachineState} {c q l : Word} {cs : List ColumnClaim}
    (h : CCsN env top M c q l cs) : CCsS env top M c q l cs :=
  fun X hX => h X hX.toN

theorem CCsN.self {top : Word} {M : MachineState} {c q l : Word} {cs : List ColumnClaim}
    (h : CCsN env top M c q l cs) : CCs env M q l cs :=
  h M Keep5N.refl

theorem CCsN.keep {top : Word} {M X : MachineState} {c q l : Word} {cs : List ColumnClaim}
    (h : CCsN env top M c q l cs) (hk : Keep5N env top M X (q.toNat + 48 * l.toNat) (q.toNat + 48 * c.toNat)) :
    CCsN env top X c q l cs :=
  fun Y hY => h Y (hk.trans hY)

/-- **Claims read at `Y` and kept by `X`**: `X` agrees with `Y` below `M`'s `NEXT`, where `M` holds the same claims
    through the same words, `NEXT` the same. -/
theorem ccs_move {M Y X : MachineState} {q l : Word} {cs : List ColumnClaim} (hM : CCs env M q l cs)
    (hY : CCs env Y q l cs)
    (hYM : ∀ b : Word, b.toNat < q.toNat + 48 * l.toNat → (q.toNat ≤ b.toNat) → Y.getMem b = M.getMem b)
    (hXY : ∀ b : Word, b.toNat < (env.next M).toNat → X.getMem b = Y.getMem b)
    (hn : env.next X = env.next Y) : CCs env X q l cs := by
  have hlen := ccs_len hM
  have hLM := hM.2
  unfold Env.Live at hLM
  simp only [Layouts.ColumnClaim.byteSize] at hLM
  have hnM := (env.next M).isLt
  refine ⟨⟨hY.1.1, fun k hk => ?_⟩, by unfold Env.Live; rw [hn]; exact hY.2⟩
  have hcY := hY.1.2 k hk
  have hcM := hM.1.2 k hk
  have ea : (q + BitVec.ofNat 64 (Layouts.ColumnClaim.byteSize * k)).toNat = q.toNat + 48 * k := by
    rw [toNat_add_ofNat (by simp only [Layouts.ColumnClaim.byteSize]; omega)]
  have hk48 : 48 * k + 48 ≤ 48 * cs.length := by omega
  refine ccAt_keeps hcY (by rw [ea]; omega) (fun b hb => ?_) (fun b hb => ?_) (by rw [hn])
  · unfold InRange at hb; rw [ea] at hb; exact hXY b (by omega)
  · have ep : vecPtr Y (q + BitVec.ofNat 64 (Layouts.ColumnClaim.byteSize * k) +
          BitVec.ofNat 64 Layouts.ColumnClaim.point) =
        vecPtr M (q + BitVec.ofNat 64 (Layouts.ColumnClaim.byteSize * k) +
          BitVec.ofNat 64 Layouts.ColumnClaim.point) := by
      unfold vecPtr
      have e8 : (q + BitVec.ofNat 64 (Layouts.ColumnClaim.byteSize * k) + BitVec.ofNat 64 Layouts.ColumnClaim.point +
          BitVec.ofNat 64 Layouts.Vec.ptr).toNat = q.toNat + 48 * k + 8 := by
        simp only [Layouts.ColumnClaim.point, Layouts.Vec.ptr, BitVec.add_zero]
        rw [toNat_add_ofNat (by rw [ea]; omega), ea]
      exact hYM _ (by rw [e8]; omega) (by rw [e8]; omega)
    have hl4 := hcM.2.2.2.1
    unfold Env.Live at hl4
    unfold InRange at hb
    rw [ep] at hb
    simp only [Layouts.E.byteSize] at hl4
    exact hXY b (by omega)

/-- **`CCsS` without the frame words**: the claims read no frame word, so a memory taking `PW` from the state and
    the rest from `X` gives them at `X`. -/
theorem CCsS.toN {top : Word} {M : MachineState} {c q l : Word} {cs : List ColumnClaim}
    (h : CCsS env top M c q l cs) (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat)
    (hM : (env.next M).toNat ≤ env.heapEnd.toNat) : CCsN env top M c q l cs := by
  classical
  intro X hX
  have hlay := env.layout
  let Y : MachineState := { X with mem := fun a => if PW top a then M.getMem a else X.getMem a }
  have hY : ∀ a, Y.getMem a = if PW top a then M.getMem a else X.getMem a := fun a => rfl
  have npw : ∀ a : Word, a.toNat + 1264 < top.toNat → ¬ PW top a := by
    intro a ha hp; unfold PW at hp; omega
  have hYX : ∀ a : Word, a.toNat + 1264 < top.toNat → Y.getMem a = X.getMem a := fun a ha => by
    simp only [hY, npw a ha, ite_false]
  have hnY : env.next Y = env.next X := hYX _ (by omega)
  obtain ⟨hn, hb, ht⟩ := hX
  have hcM := h M Keep5.refl
  have hLM := hcM.2
  unfold Env.Live at hLM
  have hK : Keep5 env top M Y (q.toNat + 48 * l.toNat) (q.toNat + 48 * c.toNat) := by
    refine ⟨by unfold Env.next at hnY ⊢; rw [hnY]; exact hn, fun b h1 h2 => ?_, fun b h1 => ?_, fun b h1 => ?_⟩
    · rw [hY]; split
      · rfl
      · exact hb b h1 h2
    · rw [hY]; split
      · rfl
      · exact ht b h1
    · simp only [hY, h1, ite_true]
  have hcY := h Y hK
  have hl := ccs_len hcM
  simp only [Layouts.ColumnClaim.byteSize] at hLM
  refine ccs_move hcM hcY (fun b h1 _ => hK.2.1 b (by omega) (.inl h1)) (fun b hb => ?_) hnY.symm
  exact (hYX b (by omega)).symm

/-- **A claim pushed at the length**: `CCsN` of one more claim. -/
theorem CCsN.push {top : Word} {M : MachineState} {c q l : Word} {cs : List ColumnClaim} {cl : ColumnClaim}
    (h : CCsN env top M c q l cs) (hl : l.toNat < c.toNat) (hlive : env.Live M q (48 * c.toNat))
    (hcl : ∀ X, Keep5N env top M X (q.toNat + 48 * (l.toNat + 1)) (q.toNat + 48 * c.toNat) →
      ColumnClaimAt env X (q + BitVec.ofNat 64 (48 * l.toNat)) cl) :
    CCsN env top M c q (l + 1#64) (cs ++ [cl]) := by
  have hnl := (env.next M).isLt
  unfold Env.Live at hlive
  have e1 : (l + 1#64).toNat = l.toNat + 1 := by
    rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
  intro X hX
  rw [e1] at hX
  have hc := h X (hX.widen (by omega) (Nat.le_refl _))
  have hlen := ccs_len hc
  obtain ⟨⟨_, ha⟩, hv⟩ := hc
  refine ⟨⟨?_, fun k hk => ?_⟩, ?_⟩
  · rw [List.length_append, List.length_singleton]
    apply BitVec.eq_of_toNat_eq
    rw [e1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  · rw [List.length_append, List.length_singleton] at hk
    rcases Nat.lt_or_ge k cs.length with hk' | hk'
    · rw [List.getElem_append_left hk']; exact ha k hk'
    · obtain rfl : k = cs.length := by omega
      rw [List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self, List.getElem_singleton, Layouts.ColumnClaim.byteSize]
      rw [← hlen]; exact hcl X hX
  · unfold Env.Live
    rw [List.length_append, List.length_singleton]
    simp only [Layouts.ColumnClaim.byteSize]
    have := hX.1
    omega

/-- **The claims moved into a fresh buffer** of capacity `c'` at `q'`, their words copied, the heap below `NEXT`
    and at and above `top` kept. -/
theorem CCsN.grow {top : Word} {M X : MachineState} {c q l c' q' : Word} {cs : List ColumnClaim}
    (h : CCsN env top M c q l cs) (hl' : l.toNat ≤ c'.toNat) (hfr : env.Fresh M X q' (c'.toNat * 48))
    (hw : ∀ j, j < l.toNat → ∀ o, o < 48 → o % 8 = 0 → X.getMem (q' + BitVec.ofNat 64 (48 * j) + BitVec.ofNat 64 o) =
      M.getMem (q + BitVec.ofNat 64 (48 * j) + BitVec.ofNat 64 o))
    (hbel : ∀ a : Word, a.toNat < (env.next M).toNat → X.getMem a = M.getMem a) : CCsN env top X c' q' l cs := by
  intro Y hY
  have hc := h.self
  have hlen := ccs_len hc
  obtain ⟨hn, hb, -⟩ := hY
  obtain ⟨f1, f2⟩ := hfr
  have hnX := (env.next X).isLt
  refine ⟨⟨hc.1.1, fun k hk => ?_⟩, ?_⟩
  · have hcl := hc.1.2 k hk
    have h4 := hcl.2.2.2.1
    have hkl : k < l.toNat := by omega
    refine ccAt_reloc hcl (fun o ho ho8 => ?_) (fun b hb' => ?_) (by omega)
    · have e : (q' + BitVec.ofNat 64 (Layouts.ColumnClaim.byteSize * k) + BitVec.ofNat 64 o).toNat =
          q'.toNat + 48 * k + o := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat (by simp only [Layouts.ColumnClaim.byteSize]; omega)]
        simp only [Layouts.ColumnClaim.byteSize]; omega
      rw [hb _ (by rw [e]; omega) (by rw [e]; omega)]
      exact hw k hkl o ho ho8
    · unfold Env.Live at h4
      unfold InRange at hb'
      simp only [Layouts.E.byteSize] at h4
      rw [hb _ (by omega) (by omega)]
      exact hbel b (by omega)
  · unfold Env.Live; simp only [Layouts.ColumnClaim.byteSize]; omega

/-- **A call from `walk`'s stack writing only words of its frame** keeps `Keep5N` of every range. -/
theorem keep5N_frame {top sp' : Word} {out : Word → Prop} {M X : MachineState} {lo hi : Nat}
    (hf : env.Frame sp' out M X) (hnx : (env.next M).toNat ≤ env.heapEnd.toNat)
    (hlim : env.stackLimit.toNat ≤ sp'.toNat) (hsp : sp'.toNat ≤ top.toNat)
    (hout : ∀ a, out a → env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < top.toNat) : Keep5N env top M X lo hi := by
  have hlay := env.layout
  refine ⟨hf.1, fun b hb _ => hf.getMem_below_next hnx hb fun ho => ?_, fun b hb =>
    hf.getMem_above hlim (by omega) fun ho => ?_⟩
  · have := hout b ho; omega
  · have := hout b ho; omega

/-- **A store** into `[lo, hi)` or at or above `NEXT`, below `top`, not into `NEXT`, keeps `Keep5N`. -/
theorem keep5N_set {top a v : Word} {M : MachineState} {lo hi : Nat} (hn : a ≠ env.nextAddr)
    (ht : a.toNat < top.toNat) (ha : (lo ≤ a.toNat ∧ a.toNat < hi) ∨ (env.next M).toNat ≤ a.toNat) :
    Keep5N env top M (M.setMem a v) lo hi := by
  have ne : ∀ b : Word, b.toNat ≠ a.toNat → (M.setMem a v).getMem b = M.getMem b :=
    fun b hb => MachineState.getMem_setMem_ne (Tactic.ne_of_toNat hb)
  refine ⟨?_, fun b hb ho => ne b (by omega), fun b hb => ne b (by omega)⟩
  unfold Env.next; rw [MachineState.getMem_setMem_ne (Ne.symm hn)]

/-! ## The frame words the end reads -/

/-- The transcript's bytes, `sp + 0x98` to `sp + 0x200`. -/
def TW (top b : Word) : Prop := top.toNat - 1112 ≤ b.toNat ∧ b.toNat < top.toNat - 752

/-- **`W5F` kept since `Ms`, the transcript's bytes since `M1`.** -/
def KF (top : Word) (Ms M1 M : MachineState) : Prop :=
  (∀ b, W5F top b → M.getMem b = Ms.getMem b) ∧ ∀ b, TW top b → M.getMem b = M1.getMem b

theorem KF.set {top a v : Word} {Ms M1 M : MachineState} (h : KF top Ms M1 M)
    (ha : ¬ (top.toNat - 1200 ≤ a.toNat ∧ a.toNat < top.toNat - 1184) ∧
      ¬ (top.toNat - 368 ≤ a.toNat ∧ a.toNat < top.toNat - 336) ∧ ¬ TW top a) :
    KF top Ms M1 (M.setMem a v) := by
  have ne : ∀ b : Word, b.toNat ≠ a.toNat → (M.setMem a v).getMem b = M.getMem b :=
    fun b hb => MachineState.getMem_setMem_ne (Tactic.ne_of_toNat hb)
  refine ⟨fun b hb => (ne b ?_).trans (h.1 b hb), fun b hb => (ne b ?_).trans (h.2 b hb)⟩
  · intro e; unfold W5F at hb; rw [e] at hb
    rcases hb with h' | h'
    · exact ha.1 h'
    · exact ha.2.1 h'
  · intro e; unfold TW at hb; exact ha.2.2 (by unfold TW; rw [← e]; exact hb)

theorem KF.frame {top : Word} {Ms M1 M X : MachineState} (h : KF top Ms M1 M)
    (hk : ∀ b, W5F top b ∨ TW top b → X.getMem b = M.getMem b) : KF top Ms M1 X :=
  ⟨fun b hb => (hk b (.inl hb)).trans (h.1 b hb), fun b hb => (hk b (.inr hb)).trans (h.2 b hb)⟩

/-! ## At label 524 -/

/-- **`trAt_keepE` with the agreement at and above `top` asked outside the result only.** -/
theorem trAt_keepO {ret top : Word} {regs : Reg → Word} {m M X : MachineState} {bc : Model.BytecodeRust}
    {pi : List (BitVec 8)} {pf : Proof} {t : Model.TState} (hC : WalkT.Ctx env top regs m)
    (hAl : Spec.Walk.Execution.PreAl env bc pi pf regs m) (hB : WalkT.BaseM env ret top regs m M)
    (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat)
    (hT : TranscriptAt env M (WalkT.tr top) t) (hn : (env.next M).toNat ≤ (env.next X).toNat)
    (hlo : ∀ b : Word, b.toNat < (env.next m).toNat → X.getMem b = M.getMem b)
    (hhi : ∀ b : Word, top.toNat ≤ b.toNat → ¬ WalkT.Out regs m b → X.getMem b = M.getMem b)
    (htr : ∀ b : Word, top.toNat ≤ b.toNat + 1112 → b.toNat + 752 < top.toNat → X.getMem b = M.getMem b) :
    TranscriptAt env X (WalkT.tr top) t := by
  have hlay := env.layout
  have hS := hC.hS
  have etr : (WalkT.tr top).toNat = top.toNat - 1112 := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have h328 : M.getMem (WalkT.tr top + 328#64) = regs .x13 := hB.2.2.2
  have hf0 : env.Frame top (WalkT.Out regs m) m M := hB.1.1
  have hnm : (env.next m).toNat ≤ env.heapEnd.toNat := by have := hB.1.1.1; have := hB.1.1.2.1; omega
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
  have hK : HeapKept env m M := HeapKept.of_frame hf0 hnm fun b hb => by
    unfold WalkT.Out InRange at hb
    have := hC.wS.lt
    omega
  have hKq : Keeps m M (regs .x13) Layouts.Proof.byteSize := by
    rcases hpO.1 with h | h
    · exact hf0.keeps_live hnm (by unfold Env.Live; simp only [Layouts.Proof.byteSize]; omega) hRA
    · exact hf0.keeps_above (by omega) h hRA
  have hKX : Keeps M X (regs .x13) Layouts.Proof.byteSize := fun b hb => by
    unfold InRange at hb
    simp only [Layouts.Proof.byteSize] at hb
    rcases hpO.1 with h | h
    · exact hlo b (by omega)
    · exact hhi b (by omega) (hRA b ⟨by omega, by simp only [Layouts.Proof.byteSize]; omega⟩)
  have hPA : ProofAt env m (regs .x13) pf := ⟨by simp only [Layouts.Proof.byteSize]; omega, hPB.1, hPB.2⟩
  have hBl : Below env m M X := ⟨hK.2, hlo, hn⟩
  have e328 : WalkT.tr top + BitVec.ofNat 64 Layouts.Transcript.proof = WalkT.tr top + 328#64 := rfl
  have hP := hT.proof
  rw [e328, h328] at hP
  refine trAt_keepP hT (by simp only [Layouts.Transcript.byteSize]; omega) (fun b hb => htr b ?_ ?_) ?_
  · unfold InRange at hb; rw [etr] at hb; omega
  · unfold InRange at hb; simp only [Layouts.Transcript.byteSize] at hb; rw [etr] at hb; omega
  · rw [e328, h328]
    exact ProofAt.keep2 hBl hPA hP hKq hKX


section End

variable {ret top : Word} {regs : Reg → Word} {m M : MachineState}

/-- A state with `BaseM` agrees with the entry below the entry's `NEXT`. -/
theorem base_below (hB : WalkT.BaseM env ret top regs m M) (hC : WalkT.Ctx env top regs m)
    (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat) :
    ∀ b : Word, b.toNat < (env.next m).toNat → M.getMem b = m.getMem b := by
  have hlay := env.layout
  have hf0 : env.Frame top (WalkT.Out regs m) m M := hB.1.1
  have hnm : (env.next m).toNat ≤ env.heapEnd.toNat := by have := hB.1.1.1; have := hB.1.1.2.1; omega
  have hS := hC.hS
  intro b hb
  exact hf0.getMem_below_next hnm hb fun ho => by unfold WalkT.Out InRange at ho; omega

/-- A state with `BaseM` agrees with the entry at and above `top` outside the result. -/
theorem base_above (hB : WalkT.BaseM env ret top regs m M) (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat) :
    ∀ b : Word, top.toNat ≤ b.toNat → ¬ WalkT.Out regs m b → M.getMem b = m.getMem b :=
  fun b hb ho => hB.1.1.getMem_above (by omega) hb ho

/-- **The transcript kept from one state with `BaseM` to another**, its bytes kept, `NEXT` no lower. -/
theorem trAt_base {bc : Model.BytecodeRust} {pi : List (BitVec 8)} {pf : Proof} {t : Model.TState}
    {M1 F : MachineState} (hC : WalkT.Ctx env top regs m) (hAl : Spec.Walk.Execution.PreAl env bc pi pf regs m)
    (hB1 : WalkT.BaseM env ret top regs m M1) (hBF : WalkT.BaseM env ret top regs m F)
    (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat) (hT : TranscriptAt env M1 (WalkT.tr top) t)
    (hn : (env.next M1).toNat ≤ (env.next F).toNat) (htw : ∀ b, TW top b → F.getMem b = M1.getMem b) :
    TranscriptAt env F (WalkT.tr top) t := by
  have hlay := env.layout
  have hS := hC.hS
  have hAp := hAl.1.2.2.2.2.2.2.2.2.2.2
  have hpO := hC.pO
  unfold Env.Owned at hpO
  simp only [Layouts.Proof.byteSize] at hpO
  exact trAt_keepO hC hAl hB1 hlim hT hn (fun b hb => (base_below hBF hC hlim b hb).trans
    (base_below hB1 hC hlim b hb).symm) (fun b hb ho => (base_above hBF hlim b hb ho).trans
    (base_above hB1 hlim b hb ho).symm) (fun b h1 h2 => htw b ⟨by omega, by omega⟩)

/-- **`F524E` at the end of `S5`**: from the loop's first state `Ms` (`Sep5` of the first buffer `c0`, `q0`), the
    state `St5` with the claims' header (capacity `c`, pointer `q`, length `l`) and the rows' words, the claims
    `CCsN`, `KF` to `Ms` and to the state `M1` after `sample` where the transcript was `tk`, and the rest of the run
    `kKec` from `tk`. -/
theorem f524E_of {bc : Model.BytecodeRust} {pi : List (BitVec 8)} {pf : Proof} {Ms M1 F : MachineState}
    {c0 q0 rq rn c q l : Word} {g : WalkW.Gh} {bus : Model.BusResultRust} {cls : List ColumnClaim}
    {evs : List (List E × List E)} {tk : Model.TState} (hC : WalkT.Ctx env top regs m)
    (hAl : Spec.Walk.Execution.PreAl env bc pi pf regs m) (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat)
    (hS : WalkT.St5 env ret top regs m Ms c0 q0 F c q l) (hB1 : WalkT.BaseM env ret top regs m M1)
    (hT : TranscriptAt env M1 (WalkT.tr top) tk) (hn1 : (env.next M1).toNat ≤ (env.next F).toNat)
    (hKF : KF top Ms M1 F) (hsep : WalkW.Sep5 env bc top Ms c0 q0 rq rn g bus evs) (hgh : WalkW.GhOk bc g)
    (hrun : WalkW.RunEq bc pi pf
      (WalkW.kKec g.layout g.rows g.rate g.root g.oodPoint g.oodValue bus cls evs) tk)
    (hcc : CCsN env top F c q l cls) (hwc : F.getMem (top + 18446744073709551320#64) = c)
    (hwq : F.getMem (top + 18446744073709551328#64) = q) (hwl : F.getMem (top + 18446744073709551336#64) = l)
    (h28 : F.getMem (top + 18446744073709550392#64) = rn) (h30 : F.getMem (top + 18446744073709550400#64) = rq) :
    F524E env bc pi pf top F := by
  have hRl := hS.rel
  refine ⟨g, bus, cls, evs, tk, ⟨hrun, trAt_base hC hAl hB1 hS.base hlim hT hn1 hKF.2⟩, hgh,
    by rw [hwc, hwq, hwl]; exact hcc.toS, fun X hX => ?_, ?_⟩
  · rw [hwc, hwq, hwl] at hX
    obtain ⟨hn, hb, ht, hp⟩ := hX
    refine (hsep X ⟨hRl.1.trans hn, fun b h1 h2 => ?_, fun b h1 => (ht b h1).trans (hRl.2.2.1 b h1),
      fun b h1 => (hp b (pw_of_w5 h1)).trans (hRl.2.2.2 b h1)⟩
      fun b h1 => (hp b (pw_of_w5f h1)).trans (hKF.1 b h1)).1
    have hRb := hRl.2.1 b h1 h2
    rw [← hRb]
    refine hb b (by have := hRl.1; omega) ?_
    rcases hS.buf with h0 | ⟨rfl, rfl⟩ | h0
    · omega
    · omega
    · omega
  · rw [h30, h28]
    exact (hsep F hRl fun b h1 => hKF.1 b h1).2.1

end End

end Rv64mc.Proof.WalkC

/-- info: 'Rv64mc.Proof.WalkC.CCsS.toN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.WalkC.CCsS.toN

/-- info: 'Rv64mc.Proof.WalkC.f524E_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.WalkC.f524E_of
