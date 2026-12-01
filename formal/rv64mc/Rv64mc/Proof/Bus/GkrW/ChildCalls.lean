/-
  Rv64mc.Proof.Bus.GkrW.ChildCalls

  What the children's parts of `verify_gkr_grand_products` with values share.

  * The shunt's `next` (171) with its functional contract (`ShuntScalarsW.FnT`), sealed as `GkrT.ss_sealed` seals the
    total one (`ssF`): on a range not exhausted the mirror's `nextScalars` of `1 << (w & 63)` (`w` the size word),
    a fresh vector of the child or `None` with the residual's first word not `Ok`'s niche; on an exhausted range the
    transcript and the residual kept; the heap below `NEXT` kept.
  * The children read so far (`ChF`): each header at `q + 24 j` an `ESl`, its elements apart from the headers'
    block; kept by a memory keeping the heap below `NEXT` (`chF_hk`), extended by a header written (`chF_snoc`).

  ## Main definitions

  * `SsPreF`, `SsQ`, `SsPostF`, `HKx`, `AK`, `ChF`

  ## Main results

  * `hk_frame`, `ssF`, `nextScalars_length`, `hkx_set_in`, `hkx_snoc`, `ak_snoc`, `HKx.trans`, `chF_hkx`,
    `chF_snoc`, `esl_of_fresh`
-/

import Rv64mc.Proof.Bus.GkrW.HeadCalls
import Rv64mc.Proof.Bus.GkrW.DDefs
import Rv64mc.Proof.Bus.ShuntScalarsW.Defs

namespace Rv64mc.Proof.Bus.GkrW.Ch

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Bus.GkrT (BaseM SsPre SsOut SsPost frs base_post fkeepP_of hkeep_of vecOk_of)
open Rv64mc.Proof.Multilinear.ShuntEvalW (ESl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

variable {env : Env} {ret top : Word} {regs : Reg → Word} {m M : MachineState} {t : Model.TState}

/-- `HK` across a call from `sp` whose `out` lies in the frame or above. -/
theorem hk_frame {out' : Word → Prop} {X : MachineState} (hB : BaseM env ret top regs m M)
    (hf : env.Frame (top + 18446744073709551200#64) out' M X) (hout : ∀ a, out' a → top.toNat - 416 ≤ a.toNat)
    (hlim : env.stackLimit.toNat + 416 ≤ top.toNat) : HK env M X := fun a ha => by
  have hlay := env.layout
  have hnM := hB.1.1.2.1
  exact hf.getMem_below_next hnM ha fun h => by have := hout a h; omega

/-! ### The shunt's `next` -/

/-- The shunt's `next` at a call, sealed: `SsPre`, the transcript at `tk`, the size word `w`. -/
@[irreducible] def SsPreF (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (tk : Model.TState)
    (w S H : Word) (r : Reg → Word) (M' : MachineState) : Prop :=
  SsPre env ret top regs m S H r M' ∧ TranscriptAt env M' (regs .x12) tk ∧
    M'.getMem (top + 18446744073709551304#64) = w

/-- The shunt's outcome: on a range not exhausted, the mirror's `nextScalars (1 << (w & 63))` from `tk` (a fresh
    vector at `S` and the transcript at the state after, the residual `sp + 0xf8` kept; or `None` at `S` and the
    residual's first word not `Ok`'s niche); on an exhausted range the transcript and the residual kept; the heap
    below `NEXT` kept. -/
def SsQ (env : Env) (top : Word) (regs : Reg → Word) (tk : Model.TState) (w S H : Word) (M' m' : MachineState) :
    Prop :=
  (M'.getMem (H + 16#64) < M'.getMem (H + 24#64) →
    match (Model.TM.nextScalars (1#64 <<< (w &&& 63#64).toNat).toNat).run tk with
    | some (xs, t') => Spec.Multilinear.FreshVecE env M' m' S xs ∧ TranscriptAt env m' (regs .x12) t' ∧
        m'.getMem (top + 18446744073709551448#64) = M'.getMem (top + 18446744073709551448#64)
    | none => m'.getMem S = 18446744073709551615#64 ∧
        m'.getMem (top + 18446744073709551448#64) ≠ BitVec.ofNat 64 Layouts.ResultUnit.Ok.tag) ∧
  (¬ M'.getMem (H + 16#64) < M'.getMem (H + 24#64) → TranscriptAt env m' (regs .x12) tk ∧
    m'.getMem (top + 18446744073709551448#64) = M'.getMem (top + 18446744073709551448#64)) ∧ HK env M' m'

/-- After the shunt's `next`, sealed: `SsPost` and `SsQ`. -/
@[irreducible] def SsPostF (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (tk : Model.TState)
    (w S H : Word) (r : Reg → Word) (M' : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  SsPost env ret top regs m S H r M' r' m' ∧ SsQ env top regs tk w S H M' m'

/-- **The shunt's `next` at a call with values**, from `SsPreF` to `SsPostF`, for a slot `S` and a shunt `H` of the
    frame apart from each other, the shunt and the slot apart from the residual. -/
theorem ssF {p : Lprog (Op Reg) Reg} {j needN : Nat} (hss : ShuntScalarsW.FnT env p j needN)
    (h : Ent env t top regs m) (hO : OwnedT env m top (regs .x12)) (hlim : env.stackLimit.toNat + 416 ≤ top.toNat)
    (htop : top.toNat ≤ 0xc0000000) (hal : top.toNat % 16 = 0) {S H : Word} (kS kH : Nat)
    (eS : S.toNat = top.toNat - 416 + kS) (eH : H.toNat = top.toNat - 416 + kH) (hkS : kS + 24 + 104 ≤ 416)
    (hkH : kH + 40 + 104 ≤ 416) (aS : kS % 8 = 0) (aH : kH % 8 = 0) (apSH : kS + 24 ≤ kH ∨ kH + 40 ≤ kS)
    (apRH : 248 + 16 ≤ kH ∨ kH + 40 ≤ 248) (apSR : kS + 24 ≤ 248 ∨ 264 ≤ kS) (tk : Model.TState) (w : Word) :
    HoldsT env p j needN (SsPreF env ret top regs m tk w S H) (SsPostF env ret top regs m tk w S H)
      ShuntScalarsT.OutT (Stop := AbortStop) := by
  have eR : (top + 18446744073709551448#64).toNat = top.toNat - 168 := by tn
  have eW : (top + 18446744073709551304#64).toNat = top.toNat - 312 := by tn
  have hsp : (top + 18446744073709551200#64).toNat = top.toNat - 416 := by tn
  have e16 : (H + 16#64).toNat = H.toNat + 16 := toNat_add_ofNat (by omega)
  have hx := h.x12
  refine Isa.TContract.mono (hss tk) (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP1, hP2, hP3⟩, hc⟩ => ?_)
    (fun _ _ _ _ _ _ _ h => h)
  · unfold SsPreF at hcp
    obtain ⟨hs, hT0, -⟩ := hcp
    unfold SsPre at hs
    obtain ⟨e2, e10, e11, hT, hW8, hR32, hB⟩ := hs
    obtain ⟨hwH, hoH, hapH1, hapH2⟩ := frs hO hB hlim htop (a := H) (n := 40) (by omega) (by omega)
    obtain ⟨hwS, hoS, hapS1, hapS2⟩ := frs hO hB hlim htop (a := S) (n := 24) (by omega) (by omega)
    obtain ⟨hwR, hoR, hapR1, hapR2⟩ := frs hO hB hlim htop (a := top + 18446744073709551448#64) (n := 16)
      (by omega) (by omega)
    unfold ShuntScalarsW.PreF ShuntScalarsT.PreT ShuntScalarsT.ObjT InFrame
    rw [e2, e10, e11, hT, hW8, hR32]
    refine ⟨⟨hB.2.1, hB.2.2.1.mono (by tn), ⟨hwH, by omega, hoH, hapH1, hapH2⟩, ⟨hwS, by omega, hoS, hapS1, hapS2⟩,
      ?_, ⟨hwR, by omega, hoR, hapR1, hapR2⟩, ?_, .inr ⟨by omega, by omega⟩, by omega⟩, hT0,
      ⟨by rw [hsp]; omega, hx.2⟩, psG h hB (by rw [hsp]; omega), ?_, by rw [hsp]; omega, by rw [hsp]; omega,
      by rw [hsp, eR]; omega, by rw [hsp, eW]; omega⟩
    · unfold Apart; omega
    · unfold Apart; omega
    · unfold Apart; rw [eR]; omega
  · have he := hpre.1.1
    have hcp := hpre.1.2.2.2.2.1
    unfold SsPreF at hcp
    obtain ⟨hs, -, hw⟩ := hcp
    have hs' := hs
    unfold SsPre at hs'
    obtain ⟨e2, e10, e11, hT, hW8, hR32, hB⟩ := hs'
    have e2' : top' = top + 18446744073709551200#64 := he.2.symm.trans e2
    subst e2'
    refine ⟨⟨ha, hf, hst, ?_⟩, hc⟩
    unfold SsPostF SsPost SsQ
    obtain ⟨hTT, -, -, hA1, hA2, hA3⟩ := hP1
    rw [e11, hT] at hTT
    simp only [e10, e11] at hA1 hA2 hA3
    unfold ShuntScalarsW.Step ShuntScalarsW.cntW at hP2
    rw [e10, e11, hT, hR32, hW8, hw] at hP2
    rw [e11, hT, hR32] at hP3
    have ho : ∀ a, ShuntScalarsT.OutT r M' a → SsOut top S H a.toNat ∨
        InRange (regs .x12) Layouts.Sponge.byteSize a ∨
        a = regs .x12 + BitVec.ofNat 64 Layouts.Transcript.stream_offset := fun a h => by
      unfold ShuntScalarsT.OutT at h
      rw [e10, e11, hT, hR32] at h
      rcases h with h | h | h | h | h
      · unfold InRange at h; exact .inl (.inl h)
      · rw [h, e16]; exact .inl (.inr (.inl rfl))
      · exact .inr (.inl h)
      · exact .inr (.inr h)
      · unfold InRange at h; rw [eR] at h; exact .inl (.inr (.inr ⟨h.1, by omega⟩))
    have hfr : ∀ a, ShuntScalarsT.OutT r M' a → top.toNat - 416 ≤ a.toNat := fun a ha' => by
      rcases ho a ha' with h' | h' | h'
      · unfold SsOut at h'; omega
      · have := tr_hi h (.inl h'); omega
      · have := tr_hi h (.inr h'); omega
    refine ⟨⟨base_post hB hlim hf hc hst (fun a h => ?_) hTT.1, fkeepP_of hO hB hlim hf ho,
      hkeep_of hO hB hlim hf fun a h => ?_, hA1, hA2, fun h => ?_⟩, hP2, hP3, hk_frame hB hf hfr hlim⟩
    · rcases ho a h with h | h | h
      · unfold SsOut at h; exact .inl (by omega)
      · exact .inr (.inl h)
      · exact .inr (.inr h)
    · rcases ho a h with h | h | h
      · unfold SsOut at h; exact .inl (by omega)
      · exact .inr (.inl h)
      · exact .inr (.inr h)
    · exact vecOk_of (hA3 h)

/-! ### The children read so far -/

theorem nextScalars_length : ∀ (n : ℕ) {t t' : Model.TState} {xs : List E},
    (Model.TM.nextScalars n).run t = some (xs, t') → xs.length = n
  | 0, t, t', xs, h => by
    simp only [Model.TM.nextScalars, StateT.run, Pure.pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1]; rfl
  | n + 1, t, t', xs, h => by
    simp only [Model.TM.nextScalars, StateT.run, bind, StateT.bind] at h
    cases h1 : Model.TM.nextScalar t with
    | none => rw [h1] at h; cases h
    | some r =>
      rw [h1] at h
      cases h2 : Model.TM.nextScalars n r.2 with
      | none => simp only [Option.bind, h2] at h; cases h
      | some r2 =>
        simp only [Option.bind, h2, Pure.pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at h
        rw [← h.1, List.length_cons, nextScalars_length n (t := r.2) h2]

/-- Every word below `NEXT` in `X` outside `[lo, lo + n)` kept in `Y`. -/
def HKx (env : Env) (X Y : MachineState) (lo : Word) (n : Nat) : Prop :=
  ∀ b : Word, b.toNat < (env.next X).toNat → ¬ InRange lo n b → Y.getMem b = X.getMem b

theorem HKx.trans {X Y Z : MachineState} {lo : Word} {n : Nat} (h1 : HKx env X Y lo n) (h2 : HKx env Y Z lo n)
    (hn : (env.next X).toNat ≤ (env.next Y).toNat) : HKx env X Z lo n :=
  fun b hb hr => (h2 b (by omega) hr).trans (h1 b hb hr)

theorem HKx.of_hk {X Y : MachineState} {lo : Word} {n : Nat} (h : HK env X Y) : HKx env X Y lo n :=
  fun b hb _ => h b hb

/-- A store into `[lo, lo + n)`. -/
theorem hkx_set_in {X : MachineState} {lo a v : Word} {n : Nat} (ha : lo.toNat ≤ a.toNat ∧ a.toNat < lo.toNat + n) :
    HKx env X (X.setMem a v) lo n :=
  fun _ _ hr => MachineState.getMem_setMem_ne (Tactic.ne_of_toNat fun he => hr ⟨by omega, by omega⟩)

theorem HKx.refl {X : MachineState} {lo : Word} {n : Nat} : HKx env X X lo n := fun _ _ _ => rfl

/-- `HKx` through one more store, at or above `NEXT` in `X` or into the block. -/
theorem hkx_snoc {X Y : MachineState} {lo a v : Word} {n : Nat} (h : HKx env X Y lo n)
    (ha : (env.next X).toNat ≤ a.toNat ∨ (lo.toNat ≤ a.toNat ∧ a.toNat < lo.toNat + n)) :
    HKx env X (Y.setMem a v) lo n := fun b hb hr => by
  rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat fun he => by
    rcases ha with ha | ha
    · omega
    · exact hr ⟨by omega, by omega⟩)]
  exact h b hb hr

/-- Every word at or above `top` kept from `X` in `Y`. -/
def AK (top : Word) (X Y : MachineState) : Prop := ∀ b : Word, top.toNat ≤ b.toNat → Y.getMem b = X.getMem b

theorem AK.refl {X : MachineState} : AK top X X := fun _ _ => rfl

/-- `AK` through one more store below `top`. -/
theorem ak_snoc {X Y : MachineState} {a v : Word} (h : AK top X Y) (ha : a.toNat + 8 ≤ top.toNat) :
    AK top X (Y.setMem a v) := fun b hb => (above_set ha b hb).trans (h b hb)

/-- The children's contents `cs` at the headers from `q` (24 bytes each), each an `ESl` with its elements apart from
    the headers' block `[q, q + 96)`. -/
def ChF (env : Env) (M : MachineState) (q : Word) (cs : List (List E)) : Prop :=
  ∀ j (h : j < cs.length), ESl env M (q + BitVec.ofNat 64 (24 * j)) cs[j] ∧
    Apart (M.getMem (q + BitVec.ofNat 64 (24 * j) + 8#64)) (Layouts.E.byteSize * cs[j].length) q 96

/-- **`ChF` kept** by a memory keeping the heap below `NEXT` outside a block that misses the headers read and the
    elements, `NEXT` no lower. -/
theorem chF_hkx {X Y : MachineState} {q lo : Word} {n : Nat} {cs : List (List E)} (h : ChF env X q cs)
    (hk : HKx env X Y lo n) (hq : q.toNat + 96 ≤ (env.next X).toNat) (hcs : cs.length ≤ 4)
    (hlo : 24 * cs.length ≤ lo.toNat - q.toNat ∧ q.toNat ≤ lo.toNat) (hlo2 : lo.toNat + n ≤ q.toNat + 96)
    (hnx : (env.next X).toNat ≤ (env.next Y).toNat) : ChF env Y q cs := by
  intro j hj
  obtain ⟨⟨⟨hl, hE⟩, hL⟩, hA⟩ := h j hj
  have hqw : q.toNat + 96 < 2 ^ 64 := by have := (env.next X).isLt; omega
  have e0 : (q + BitVec.ofNat 64 (24 * j)).toNat = q.toNat + 24 * j := toNat_add_ofNat (by omega)
  have g : ∀ o, o < 24 → Y.getMem (q + BitVec.ofNat 64 (24 * j) + BitVec.ofNat 64 o) =
      X.getMem (q + BitVec.ofNat 64 (24 * j) + BitVec.ofNat 64 o) := fun o ho => by
    have e : (q + BitVec.ofNat 64 (24 * j) + BitVec.ofNat 64 o).toNat = q.toNat + 24 * j + o := by
      rw [toNat_add_ofNat (by omega), e0]
    exact hk _ (by rw [e]; omega) fun hr => by unfold InRange at hr; rw [e] at hr; omega
  have g8 : Y.getMem (q + BitVec.ofNat 64 (24 * j) + 8#64) = X.getMem (q + BitVec.ofNat 64 (24 * j) + 8#64) :=
    g 8 (by decide)
  have g16 : Y.getMem (q + BitVec.ofNat 64 (24 * j) + 16#64) = X.getMem (q + BitVec.ofNat 64 (24 * j) + 16#64) :=
    g 16 (by decide)
  unfold Env.Live at hL
  unfold Apart at hA
  simp only [Layouts.E.byteSize] at hL hA hE
  have hK : Keeps X Y (X.getMem (q + BitVec.ofNat 64 (24 * j) + 8#64))
      (Layouts.E.byteSize * (cs[j].map Model.limbs).length) := fun b hb => by
    unfold InRange at hb
    simp only [List.length_map, Layouts.E.byteSize] at hb
    exact hk b (by omega) fun hr => by unfold InRange at hr; omega
  refine ⟨⟨⟨by rw [g16]; exact hl, by rw [g8]; exact hE.keep hK⟩, ?_⟩, by rw [g8]; exact hA⟩
  unfold Env.Live; rw [g8]; simp only [Layouts.E.byteSize]; omega

/-- **A child's header written**: `ChF` of `cs ++ [xs]` from `ChF` of `cs`, a memory keeping the heap below `NEXT`
    outside the new header, whose pointer and length words name `xs`'s elements, live and apart from the block. -/
theorem chF_snoc {X Y : MachineState} {q v1 v2 : Word} {cs : List (List E)} {xs : List E} (h : ChF env X q cs)
    (hk : HKx env X Y (q + BitVec.ofNat 64 (24 * cs.length)) 24) (hq : q.toNat + 96 ≤ (env.next X).toNat)
    (hcs : cs.length < 4) (y8 : Y.getMem (q + BitVec.ofNat 64 (24 * cs.length) + 8#64) = v1)
    (y16 : Y.getMem (q + BitVec.ofNat 64 (24 * cs.length) + 16#64) = v2)
    (hE : SliceArgs EListAt X v1 v2 (xs.map Model.limbs)) (hL : env.Live X v1 (Layouts.E.byteSize * xs.length))
    (hA : Apart v1 (Layouts.E.byteSize * xs.length) q 96) (hnx : (env.next X).toNat ≤ (env.next Y).toNat) :
    ChF env Y q (cs ++ [xs]) := by
  have hqw : q.toNat + 96 < 2 ^ 64 := by have := (env.next X).isLt; omega
  have eb : (q + BitVec.ofNat 64 (24 * cs.length)).toNat = q.toNat + 24 * cs.length := toNat_add_ofNat (by omega)
  have hc := chF_hkx h hk hq (by omega) ⟨by rw [eb]; omega, by rw [eb]; omega⟩ (by rw [eb]; omega) hnx
  intro j hj
  simp only [List.length_append, List.length_singleton] at hj
  rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
  · rw [List.getElem_append_left hj]; exact hc j hj
  · rw [List.getElem_append_right (by omega)]
    simp only [Nat.sub_self, List.getElem_singleton]
    unfold Env.Live at hL
    unfold Apart at hA
    obtain ⟨hl, hE⟩ := hE
    have hlt := hE.1
    simp only [Layouts.E.byteSize, List.length_map] at hL hA hlt ⊢
    have hK : Keeps X Y v1 (Layouts.E.byteSize * (xs.map Model.limbs).length) := fun b hb => by
      unfold InRange at hb
      simp only [List.length_map, Layouts.E.byteSize] at hb
      exact hk b (by omega) fun hr => by unfold InRange at hr; rw [eb] at hr; omega
    refine ⟨⟨⟨by rw [y16]; exact hl, by rw [y8]; exact hE.keep hK⟩, ?_⟩, ?_⟩
    · unfold Env.Live; rw [y8]; simp only [Layouts.E.byteSize]; omega
    · rw [y8]; unfold Apart; omega

/-- **A child read**: the slot's words after the shunt's `Some` name the child's elements, fresh, its first word not
    the niche. -/
theorem esl_of_fresh {M' m1 : MachineState} {S : Word} {xs : List E} (h : Spec.Multilinear.FreshVecE env M' m1 S xs)
    (hn : xs ≠ []) :
    SliceArgs EListAt m1 (m1.getMem (S + 8#64)) (m1.getMem (S + 16#64)) (xs.map Model.limbs) ∧
      env.Fresh M' m1 (m1.getMem (S + 8#64)) (Layouts.E.byteSize * xs.length) ∧
      m1.getMem S ≠ 18446744073709551615#64 := by
  obtain ⟨ptr, cap, hv, hc⟩ := h
  have e0 := hv.cap_eq
  have e8 := hv.ptr_eq
  have e16 := hv.len_eq
  have hle := hv.len_le
  have hl := hv.cap_lt
  simp only [vecCap, vecPtr, vecLen, Layouts.Vec.cap, Layouts.Vec.ptr, Layouts.Vec.len, BitVec.add_zero] at e0 e8 e16
  have hpos : 0 < xs.length := List.length_pos_iff.2 hn
  simp only [List.length_map] at hle e16
  rw [e8, e16]
  refine ⟨⟨by simp only [List.length_map], hv.elems⟩, ?_, ?_⟩
  · rcases hc with hc | ⟨h1, h2⟩
    · omega
    · exact ⟨h1, by simp only [Layouts.E.byteSize] at h2 ⊢; have : 16 * xs.length ≤ 16 * cap := by omega
                    omega⟩
  · rw [e0]
    intro he
    have := congrArg BitVec.toNat he
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
    simp at this
    omega

end Rv64mc.Proof.Bus.GkrW.Ch
