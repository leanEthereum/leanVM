/-
  Rv64mc.Proof.WalkC.S6Defs

  What `walk`'s combined parts `S6` and `S7` (template labels 524 to 661) share beyond `Defs.lean`.

  **The join at label 541.** `verify_keccak` may return `Err`, and `walk` branches on its result only after label
  541 (at 545, into `S7`), so the join there holds in both cases. A join carrying only `F541`, the `Ok`
  case only: after an `Err`, `verify_keccak`'s functional contract says nothing of the transcript, so no `Rest` can be
  stated. `I541D` carries `F541` or `F541E` (the `Err` tag at `slot` and the whole run failing); `S541Defs.I541E`
  strengthens it.

  **The Model at `verify_keccak`.** From `F524`'s `kKec`, the row `evaluations[OP_KECCAK]` (`pv`) of `92` values,
  the run is `verify_keccak` at `pv`'s point and the values `40..65`, from the stream's position before it
  (`runEq_kKec`).

  **The ghosts kept** (`frF_keep`): by a memory agreeing with the heap and above `top` and keeping the frame words
  `FrF` reads (`FrW`).

  ## Main definitions

  * `F541E`, `I541D`, `FrW`

  ## Main results

  * `runEq_kKec`, `runNone_kKec`, `buildLayoutRust_keccak`, `row5F`, `frF_keep`
-/

import Rv64mc.Proof.WalkC.Defs
import Rv64mc.Proof.WalkW.S3Bus
import Rv64mc.Proof.Multilinear.OwnSliceT
import Rv64mc.Proof.Whir.Mem
import Rv64mc.Proof.Transcript.SpongeMem

namespace Rv64mc.Proof.WalkC

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Rv64mc.Spec.Runtime Rv64mc.Spec.Transcript
open Rv64mc.Proof.WalkT (Goes Ctx)
open Rv64mc.Proof.WalkW (InvW RunEq Rest Gh GhOk FrF F524 F541 kAnn t0 kKec kRing slot lay rootA)
open Rv64mc.Proof.WalkB (I541X)
open Rv64mc.Spec.Bus (EvaluationsAt)
open Rv64mc.Spec.Layout.BuildLayout (BuiltLayoutAt)

variable {env : Env}

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-! ## The join at label 541 -/

/-- **`verify_keccak` returned `Err`** at `slot`, and the whole run fails. -/
def F541E (bc : Model.BytecodeRust) (pi : List (BitVec 8)) (pf : Proof) (top : Word) (M : MachineState) : Prop :=
  ((kAnn bc pi).run (t0 bc pi pf)).isSome = false ∧ M.getMem (slot top) = 18446744073709551615#64

/-- **Step 1082**: `I541X` with `F541` (`Ok`) or `F541E` (`Err`). -/
def I541D : InvW := fun bc pi pf env ret top regs m R M =>
  I541X env ret top regs m R M ∧ (F541 env bc pi pf top M ∨ F541E bc pi pf top M)

/-! ## The Model at `verify_keccak` -/

/-- `build_layout`'s Keccak shape: depth `12`, `log_steps` a `u64`. -/
theorem buildLayoutRust_keccak {len : ℕ} {lm : BitVec 64} {rows : List (BitVec 64)} {l : Model.LayoutRust}
    (h : Model.buildLayoutRust len lm rows = some l) : l.keccak.depth = 12 ∧ l.keccak.logSteps < 2 ^ 64 := by
  unfold Model.buildLayoutRust at h
  cases hs : Model.log2StrictRust (BitVec.ofNat 64 len) with
  | none => rw [hs] at h; cases h
  | some logLength =>
    rw [hs] at h
    simp only [Option.bind_eq_bind, Option.bind_some] at h
    split_ifs at h with hc
    simp only [Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨ps, -, rfl⟩ := h
    refine ⟨rfl, ?_⟩
    have hc64 : ∀ x, Model.log2CeilRust x ≤ 64 := fun x ↦ by unfold Model.log2CeilRust; omega
    have hf9 : ∀ x ∈ Model.tableLogFloorsRust, x ≤ 9 := by decide
    show List.getD _ Model.opKeccakRust 0 < 2 ^ 64
    refine lt_of_le_of_lt (Layout.LayoutOkModel.getD_le (M := 64) (fun x hx => ?_) _) (by decide)
    simp only [List.mem_map] at hx
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := hx
    have := hf9 b (List.of_mem_zip hab).2
    have := hc64 a
    simp only
    omega

/-- **The run at `kKec`**, the row `evaluations[OP_KECCAK]` `pv` of `92` values: `verify_keccak` at its point and the
    values `40..65`, from the stream's position at `tk`. -/
theorem runEq_kKec {bc : Model.BytecodeRust} {pi : List (BitVec 8)} {pf : Proof} {layout : Model.LayoutRust}
    {rows : List (BitVec 64)} {rate : BitVec 64} {root : List (BitVec 8)} {op : List E} {ov : E}
    {bus : Model.BusResultRust} {claims : List ColumnClaim} {evs : List (List E × List E)} {tk : Model.TState}
    {pv : List E × List E} (h : RunEq bc pi pf (kKec layout rows rate root op ov bus claims evs) tk)
    (hpv : evs[Model.opKeccakRust]? = some pv) (hl : pv.2.length = 92) :
    RunEq bc pi pf (Model.verifyKeccakRust layout.keccak pv.1 ((pv.2.drop 40).take 25) >>= fun o =>
      Model.TM.streamPosition >>= fun ke => kRing layout rows rate root op ov bus claims o tk.streamOffset ke) tk := by
  unfold kKec at h
  have h1 := h.bind_some (show (Model.TM.ofOption evs[Model.opKeccakRust]?).run tk = some (pv, tk) by
    rw [hpv]; rfl)
  unfold WalkW.kVK at h1
  have h2 := h1.bind_some (show Model.TM.streamPosition.run tk = some (tk.streamOffset, tk) from rfl)
  have h3 := h2.bind_some (show (Model.TM.ofOption (if Model.keccakOutRust + Model.stateLanesRust ≤ pv.2.length then
      some ((pv.2.drop Model.keccakOutRust).take Model.stateLanesRust) else none)).run tk =
      some ((pv.2.drop 40).take 25, tk) by
    have hc : Model.keccakOutRust + Model.stateLanesRust ≤ pv.2.length := by rw [hl]; decide
    simp only [hc, ↓reduceIte]; rfl)
  exact h3

/-- **The run fails** where `verify_keccak` fails, from `runEq_kKec`'s. -/
theorem runNone_kKec {bc : Model.BytecodeRust} {pi : List (BitVec 8)} {pf : Proof} {α : Type} {x : Model.TM α}
    {f : α → Model.TM Model.SummaryRust} {tk : Model.TState} (h : RunEq bc pi pf (x >>= f) tk)
    (hx : x.run tk = none) : ((kAnn bc pi).run (t0 bc pi pf)).isSome = false :=
  h.bind_none hx

/-- **The `KECCAK` row's arguments** from the evaluations' slice (pointer `P`, `6` rows, row `5`'s values `92`):
    the row `pv`, its point's slice at `P + 248`, `P + 256`, and the values `40..65` from the values' pointer
    (`P + 272`) plus `640`, each live. -/
theorem row5F {M : MachineState} {P N : Word} {evs : List (List E × List E)}
    (h : SliceArgs (ArrayAt Layouts.VecEVecE.byteSize (EvaluationsAt env)) M P N evs) (hn : N.toNat = 6)
    (h92 : (M.getMem (P + 280#64)).toNat = 92) :
    ∃ pv, evs[Model.opKeccakRust]? = some pv ∧ pv.2.length = 92 ∧
      SliceArgs EListAt M (M.getMem (P + 248#64)) (M.getMem (P + 256#64)) (pv.1.map Model.limbs) ∧
      env.Live M (M.getMem (P + 248#64)) (Layouts.E.byteSize * pv.1.length) ∧
      EListAt M (M.getMem (P + 272#64) + 640#64) (((pv.2.drop 40).take 25).map Model.limbs) ∧
      env.Live M (M.getMem (P + 272#64) + 640#64) (Layouts.E.byteSize * 25) := by
  obtain ⟨hlen, hA⟩ := h
  have h6 : 5 < evs.length := by
    have e := congrArg BitVec.toNat hlen
    rw [hn, BitVec.toNat_ofNat] at e
    have := Nat.mod_le evs.length (2 ^ 64)
    omega
  obtain ⟨⟨p1, c1, v1, l1⟩, ⟨p2, c2, v2, l2⟩⟩ := hA 5 h6
  have ea : ∀ o c : Nat, P + BitVec.ofNat 64 (Layouts.VecEVecE.byteSize * 5) + BitVec.ofNat 64 o +
      BitVec.ofNat 64 c = P + BitVec.ofNat 64 (240 + o + c) := fun o c => by
    rw [BitVec.add_assoc, BitVec.add_assoc, BitVec.ofNat_add, BitVec.ofNat_add, BitVec.add_assoc (240#64)]; rfl
  have p1e := v1.ptr_eq
  have n1e := v1.len_eq
  have p2e := v2.ptr_eq
  have n2e := v2.len_eq
  unfold vecPtr at p1e p2e
  unfold vecLen at n1e n2e
  simp only [Layouts.VecEVecE.f0, Layouts.VecEVecE.f1, Layouts.Vec.ptr, ea, Nat.reduceAdd] at p1e p2e
  simp only [Layouts.VecEVecE.f0, Layouts.VecEVecE.f1, Layouts.Vec.len, ea, Nat.reduceAdd] at n1e n2e
  have l92 : evs[5].2.length = 92 := by
    have hl2 := l2; unfold Env.Live at hl2
    have := (env.next M).isLt
    have e := congrArg BitVec.toNat n2e
    simp only [List.length_map, BitVec.toNat_ofNat] at e
    rw [h92] at e
    simp only [List.length_map, Layouts.E.byteSize] at hl2
    rw [Nat.mod_eq_of_lt (by omega)] at e
    exact e.symm
  refine ⟨evs[5], List.getElem?_eq_getElem h6, l92, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · exact n1e
  · rw [p1e]; exact v1.elems
  · rw [p1e]; simpa using l1
  · rw [p2e, show (640#64 : Word) = BitVec.ofNat 64 (16 * 40) from rfl, List.map_take, List.map_drop]
    exact Whir.EListAt.take (Multilinear.OwnSliceT.EListAt.drop v2.elems 40) 25
  · rw [p2e, show (640#64 : Word) = BitVec.ofNat 64 640 from rfl]
    refine live_sub l2 ?_
    simp only [List.length_map, l92, Layouts.E.byteSize]; decide

/-! ## The ghosts kept -/

/-- The frame words `FrF` reads: the `Layout` (`sp + 0x200` to `sp + 0x2c0`), the out-of-domain value's limbs, point
    and the rate (`sp + 0x40` to `sp + 0x70`), the root (`sp + 0x380` to `sp + 0x3a0`). -/
def FrW (top b : Word) : Prop :=
  (top.toNat - 752 ≤ b.toNat ∧ b.toNat < top.toNat - 560) ∨
    (top.toNat - 1200 ≤ b.toNat ∧ b.toNat < top.toNat - 1152) ∨
    (top.toNat - 368 ≤ b.toNat ∧ b.toNat < top.toNat - 336)

/-- **`FrF` kept** by a memory agreeing with the heap below `NEXT` and the words at or above `top`, and keeping the
    frame words `FrW`; the `Layout`'s bytecode header (`q`) owned and aligned. -/
theorem frF_keep {bc : Model.BytecodeRust} {top q : Word} {M X : MachineState} {g : Gh}
    (h : FrF env bc top M g) (hA : WalkT.Agree env top M X) (hk : ∀ b, FrW top b → X.getMem b = M.getMem b)
    (hlim : 1264 ≤ top.toNat) (hal : top.toNat % 8 = 0) (hq : M.getMem (lay top + 144#64) = q)
    (hqa : q.toNat % 8 = 0) (hqo : env.Owned M top q Layouts.Bytecode.byteSize) : FrF env bc top X g := by
  obtain ⟨hB, hD, hr, hE, h1, h2⟩ := h
  have hH : HeapKept env M X := ⟨hA.next, hA.below⟩
  refine ⟨WalkW.layKeep hB hA (fun b h1 h2 => hk b (.inl ⟨by omega, by omega⟩)) hlim hq hqa hqo, ?_,
    by rw [hk _ (.inr (.inl ⟨by tn, by tn⟩))]; exact hr, ?_,
    by rw [hk _ (.inr (.inl ⟨by tn, by tn⟩))]; exact h1, by rw [hk _ (.inr (.inl ⟨by tn, by tn⟩))]; exact h2⟩
  · refine Rv64mc.Proof.Transcript.digest_keep hD fun y h1 h2 => hk y (.inr (.inr ⟨?_, ?_⟩))
    · rw [toNat_alignToDword] at h1
      have e : (rootA top).toNat = top.toNat - 368 := by tn
      rw [e] at h1; omega
    · have e : (rootA top).toNat = top.toNat - 368 := by tn
      rw [e] at h2; omega
  · rw [hk _ (.inr (.inl ⟨by tn, by tn⟩)), hk _ (.inr (.inl ⟨by tn, by tn⟩))]
    exact WalkW.eSlice_keep hH hE

end Rv64mc.Proof.WalkC
