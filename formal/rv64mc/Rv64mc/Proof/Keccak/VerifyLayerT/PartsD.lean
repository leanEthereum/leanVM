/-
  Rv64mc.Proof.Keccak.VerifyLayerT.PartsD

  The last parts of `verify_layer`'s total proof (`VerifyLayerT`), from the second grind (instruction 348, `G6`) to
  the return: `grinding_bits` (`p696`), `grind_check` (`p704`) and its `Err` (`e718`), `beta`'s sample (`p724`), the
  lane weights (`try_from_fn`, `p732`), the weights' vector (`spec_from_iter_nested`, `p752`), `t`'s length checks
  (`p772`) and two `E::mul`s (`p782`, `p802`), `mu` into the result (`p814`), `linear_transpose` (`p834`), the point
  and the value into the result (`p842`, `p846`, `fin3`), and their composition (`partsD`). The frame words `G6`
  names are kept across a part by `g6_keep` (`GW`: the point's length at `sp`, `mu`'s, `eq_z`'s and `eq_lane`'s
  headers). Each part runs over at most one call and never loads a word through stores it made itself.

  ## Main definitions

  * `GW`, `RetKD`, `GD7`, `G8`, `G9`, `G10`, `G11`, `LtPre`

  ## Main results

  * `g6_keep`, `g8_keep`, `gw_store`, `ltSafe`, `st2`, `fin3`, `p696`, `p704`, `e718`, `p724`, `p732`, `p752`,
    `p772`, `p782`, `p802`, `p814`, `p834`, `p842`, `p846`, `partsD`
-/

import Rv64mc.Proof.Keccak.VerifyLayerT.Head

namespace Rv64mc.Proof.Keccak.VerifyLayerT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript.SumcheckRoundPolyT (HdrV)
open Rv64mc.Gen.Verifier.Keccak.VerifyLayer (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- The frame words `G6` reads: the point's length (`sp`), `mu`'s header (`sp + 0x40`), `eq_z`'s and `eq_lane`'s
    (`sp + 0x70`, `sp + 0x88`). -/
def GW (top a : Word) : Prop :=
  a.toNat = top.toNat - 720 ∨ (top.toNat - 656 ≤ a.toNat ∧ a.toNat < top.toNat - 632) ∨
    (top.toNat - 608 ≤ a.toNat ∧ a.toNat < top.toNat - 560)

/-- A frame header `top + c` with its three words in `GW`, kept. -/
theorem vec_gw {env : Env} {M X : MachineState} {top c : Word} (h : VecT env M (top + c) 16)
    (hn : (env.next M).toNat ≤ (env.next X).toNat) (hw : ∀ a, GW top a → X.getMem a = M.getMem a)
    (htop : 720 ≤ top.toNat) (hc : 18446744073709550960 ≤ c.toNat ∧ c.toNat + 24 ≤ 18446744073709550984 ∨
      18446744073709551008 ≤ c.toNat ∧ c.toNat + 24 ≤ 18446744073709551056) : VecT env X (top + c) 16 := by
  have := c.isLt
  have := top.isLt
  have e0 : (top + c).toNat = top.toNat + c.toNat - 18446744073709551616 := by rw [BitVec.toNat_add]; omega
  have e8 : (top + c + 8#64).toNat = top.toNat + c.toNat - 18446744073709551616 + 8 := by
    rw [BitVec.toNat_add, e0]; simp only [BitVec.toNat_ofNat]; omega
  have e16 : (top + c + 16#64).toNat = top.toNat + c.toNat - 18446744073709551616 + 16 := by
    rw [BitVec.toNat_add, e0]; simp only [BitVec.toNat_ofNat]; omega
  refine vec_keep3 h hn (hw _ ?_) (hw _ ?_) (hw _ ?_) <;> unfold GW <;> omega

/-- `GW`'s words kept by a store at a frame word outside them. -/
theorem gw_store {M X : MachineState} {top c v : Word} (hw : ∀ a, GW top a → X.getMem a = M.getMem a)
    (htop : 720 ≤ top.toNat) (hc : 18446744073709550904 ≤ c.toNat ∧ c.toNat < 18446744073709550960 ∨
      18446744073709550984 ≤ c.toNat ∧ c.toNat < 18446744073709551008 ∨ 18446744073709551056 ≤ c.toNat) :
    ∀ a, GW top a → (X.setMem (top + c) v).getMem a = M.getMem a := fun a ha => by
  have := c.isLt
  have := top.isLt
  have e0 : (top + c).toNat = top.toNat + c.toNat - 18446744073709551616 := by rw [BitVec.toNat_add]; omega
  rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by unfold GW at ha; omega))]
  exact hw a ha

/-- **`G6` kept**: the registers it names, `BaseM`, `NEXT` not lower, `GW`'s words. -/
theorem g6_keep {env : Env} {ret top : Word} {regs : Reg → Word} {m M X : MachineState} {R R' : Reg → Word}
    (h : G6 env ret top regs m R M) (hB : BaseM env ret top regs m X)
    (hn : (env.next M).toNat ≤ (env.next X).toNat) (hw : ∀ a, GW top a → X.getMem a = M.getMem a)
    (htop : 720 ≤ top.toNat) (hr : R' .x2 = top + 18446744073709550896#64 ∧ R' .x23 = regs .x10 ∧
      R' .x25 = regs .x11 ∧ R' .x24 = R .x24 ∧
      R' .x27 = R .x27 ∧ R' .x26 = R .x26 ∧ R' .x18 = R .x18) : G6 env ret top regs m R' X := by
  obtain ⟨-, -, -, hbt, ⟨hb, hc, hl⟩, -, hmu, hez, hel⟩ := h
  obtain ⟨r2, r23, r25, r24, r27, r26, r18⟩ := hr
  have e0 : (top + 18446744073709550896#64).toNat = top.toNat - 720 := by tn
  have hs : X.getMem (top + 18446744073709550896#64) = M.getMem (top + 18446744073709550896#64) :=
    hw _ (.inl e0)
  refine ⟨r2, r23, r25, r24 ▸ r27 ▸ hbt.mono hn, ⟨r26 ▸ r18 ▸ hb.mono hn,
    r26 ▸ hc, by rw [hs, r26]; exact hl⟩, hB, vec_gw hmu hn hw htop (.inl ⟨by decide, by decide⟩),
    vec_gw hez hn hw htop (.inr ⟨by decide, by decide⟩), vec_gw hel hn hw htop (.inr ⟨by decide, by decide⟩)⟩

/-- A frame word below the slots is not the transcript's sponge nor its stream offset: the transcript is the
    caller's. -/
theorem frame_not_trD {env : Env} {ret top a : Word} {regs : Reg → Word} {m M : MachineState}
    (hB : BaseM env ret top regs m M) (hO : OwnedT env m top (regs .x11))
    (hlim : env.stackLimit.toNat + 720 ≤ top.toNat) (h1 : top.toNat - 720 ≤ a.toNat) (h2 : a.toNat < top.toNat) :
    ¬ InRange (regs .x11) Layouts.Sponge.byteSize a ∧
      a ≠ regs .x11 + BitVec.ofNat 64 Layouts.Transcript.stream_offset := by
  have hlay := env.layout
  have hlT := hB.2.1.2.1.lt
  have hnM := hB.1.1.2.1
  have hn0 := hB.1.1.1
  obtain ⟨⟨hO1, -⟩, -⟩ := hO
  simp only [Layouts.Transcript.byteSize] at hlT hO1
  have h336 : (regs .x11 + BitVec.ofNat 64 Layouts.Transcript.stream_offset).toNat = (regs .x11).toNat + 336 :=
    toNat_add_ofNat (by simp only [Layouts.Transcript.stream_offset]; omega)
  refine ⟨fun h => ?_, fun h => ?_⟩
  · unfold InRange at h; simp only [Layouts.Sponge.byteSize] at h; omega
  · have := congrArg BitVec.toNat h; rw [h336] at this; omega

/-- The frame's words read as before a call writing at most the transcript's sponge and stream offset. -/
theorem gw_tr {env : Env} {ret top : Word} {regs : Reg → Word} {m M X : MachineState} {out' : Word → Prop}
    (hB : BaseM env ret top regs m M) (hO : OwnedT env m top (regs .x11))
    (hlim : env.stackLimit.toNat + 720 ≤ top.toNat)
    (hout : ∀ a, out' a → InRange (regs .x11) Layouts.Sponge.byteSize a ∨
      a = regs .x11 + BitVec.ofNat 64 Layouts.Transcript.stream_offset)
    (rd : ∀ a : Word, top.toNat - 720 ≤ a.toNat → ¬ out' a → X.getMem a = M.getMem a) :
    ∀ a, GW top a → X.getMem a = M.getMem a := fun a ha => by
  have hf := frame_not_trD (a := a) hB hO hlim (by unfold GW at ha; omega) (by unfold GW at ha; omega)
  refine rd a (by unfold GW at ha; omega) fun h => ?_
  rcases hout a h with h | h
  · exact hf.1 h
  · exact hf.2 h

set_option rv_sym.heap true in
/-- `grinding_bits(2)` (instructions 348 to 351). -/
theorem p696 (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needB : Nat} (hnB : 720 + needB ≤ need)
    (hgb : Transcript.GrindingBitsT.specT env p L.grindingBits.idx needB)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m)
    (hok : ∀ R M, G6 env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 704, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, G6 env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 696, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hG
  have hB := hG.2.2.2.2.2.1
  have hR : R .x2 = top + 18446744073709550896#64 ∧ R .x23 = regs .x10 ∧ R .x25 = regs .x11 :=
    ⟨hG.1, hG.2.1, hG.2.2.1⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  rv_introT hR
  have hlim : env.stackLimit.toNat + 720 ≤ top.toNat := by omega
  have hX := PLift.up hG
  clear hG hB
  rv_symT hp stop [704] with [hL, hlim] using [hgb]
  have hG := hX.down
  have hB := hG.2.2.2.2.2.1
  obtain ⟨hB1, rd⟩ := base_none hB hC hlim hret1_14 hret1_17 hret1_15 keep1_1 keep1_2
  exact hok _ _ (g6_keep hG hB1 hret1_14.1 (fun a ha => rd a (by unfold GW at ha; omega)) (by omega)
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)

/-- The return's hypothesis, the continuation every exit of the parts goes through. -/
abbrev RetKD (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (Q : State rvIsa → Prop) (ret top : Word)
    (rest : List Frame) (regs : Reg → Word) (m : MachineState) : Prop :=
  ∀ R M, R .x2 = top + 18446744073709550896#64 ∧ BaseM env ret top regs m M ∧
    (M.getMem (regs .x10) ≠ 18446744073709551615#64 → ClaimT env M (regs .x10)) →
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 866, ret, top⟩ :: rest, R, M⟩

/-- `grind_check`'s `Out`, its transcript in `a0`. -/
theorem gc_out {r : Reg → Word} {M : MachineState} {T a : Word} (h : r .x10 = T) (ha : GrindCheck.Out r M a) :
    InRange T Layouts.Sponge.byteSize a ∨ a = T + BitVec.ofNat 64 Layouts.Transcript.stream_offset := by
  unfold GrindCheck.Out at ha; rwa [h] at ha

set_option rv_sym.heap true in
/-- `grind_check` (instructions 352 to 356), then the branch on its result: `Err` into the result (instructions
    359, 429 to 432) and the return, or the sample (362). -/
theorem p704 (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needG : Nat} (hnG : 720 + needG ≤ need)
    (hgc : Transcript.GrindCheckT.specT env p L.grindCheck.idx needG)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m)
    (herr : ∀ R M, (R .x2 = top + 18446744073709550896#64 ∧ R .x23 = regs .x10) ∧ BaseM env ret top regs m M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 718, ret, top⟩ :: rest, R, M⟩)
    (hok : ∀ R M, G6 env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 724, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, G6 env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 704, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hG
  have hB := hG.2.2.2.2.2.1
  have hR : R .x2 = top + 18446744073709550896#64 ∧ R .x23 = regs .x10 ∧ R .x25 = regs .x11 :=
    ⟨hG.1, hG.2.1, hG.2.2.1⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  rv_introT hR
  have hlim : env.stackLimit.toNat + 720 ≤ top.toNat := by omega
  have hX := PLift.up hG
  clear hG
  rv_symT hp stop [718, 724] with [hL, hlim] using [hgc]
  · exact hB.2.1.1.2.2.2
  all_goals
    have hG := hX.down
    have hT1 : TranscriptAtT env m1 (regs .x11) :=
      ⟨⟨hret1_16, hret1_17, hret1_18, hret1_19⟩, hret1_20, hret1_21, hret1_22, hret1_23, hret1_24⟩
    obtain ⟨hB1, rd⟩ := base_call hB hC hlim hret1_14 hret1_30 hret1_15
      (fun a ha => .inr (.inr (gc_out (by rfl) ha))) keep1_1 hT1.1
  · apply hok
    exact g6_keep hG hB1 hret1_14.1 (gw_tr hB hC.tO hlim (fun a ha => gc_out (by rfl) ha) rd) (by omega)
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · apply herr; exact ⟨⟨rfl, rfl⟩, hB1⟩

set_option rv_sym.heap true in
/-- `grind_check`'s `Err` into the result (instructions 359, 429 to 432), to the return. -/
theorem e718 (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hlim : env.stackLimit.toNat + 720 ≤ top.toNat) (hW : Windows env top m) (hC : Ctx env top regs m)
    (hret : RetKD env p i Q ret top rest regs m) :
    ∀ R M, (R .x2 = top + 18446744073709550896#64 ∧ R .x23 = regs .x10) ∧ BaseM env ret top regs m M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 718, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨hR, hB⟩
  have hwS := hC.wS
  have haS := hC.aS
  have hlS := hwS.lt
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  rv_introT hR
  rv_symT hp stop [866] with [hlim]
  have e8 : (regs .x10 + 8#64).toNat = (regs .x10).toNat + 8 := toNat_add_ofNat (by omega)
  have e16 : (regs .x10 + 16#64).toNat = (regs .x10).toNat + 16 := toNat_add_ofNat (by omega)
  obtain ⟨b1, -⟩ := base_out (x := regs .x10 + 8#64) (v := R .x10) hB hC hlim (by omega) (by omega)
  obtain ⟨b2, -⟩ := base_out (x := regs .x10 + 16#64) (v := R .x11) b1 hC hlim (by omega) (by omega)
  obtain ⟨b3, -⟩ := base_out (x := regs .x10) (v := 18446744073709551615#64) b2 hC hlim (by omega) (by omega)
  apply hret
  exact ⟨rfl, b3, fun h => absurd MachineState.getMem_setMem_eq h⟩

/-- `Sponge::sample`'s `Out`, its sponge in `a0`. -/
theorem smp_out {r : Reg → Word} {M : MachineState} {T a : Word} (h : r .x10 = T) (ha : Sample.Out r M a) :
    InRange T Layouts.Sponge.byteSize a ∨ a = T + BitVec.ofNat 64 Layouts.Transcript.stream_offset := by
  unfold Sample.Out at ha; rw [h] at ha; exact .inl ha

set_option rv_sym.heap true in
/-- `beta`'s sample (instructions 362 to 365). -/
theorem p724 (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needS : Nat} (hnS : 720 + needS ≤ need)
    (hsa : Transcript.SampleT.specT env p L.sample.idx needS)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m)
    (hok : ∀ R M, G6 env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 732, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, G6 env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 724, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hG
  have hB := hG.2.2.2.2.2.1
  have hR : R .x2 = top + 18446744073709550896#64 ∧ R .x23 = regs .x10 ∧ R .x25 = regs .x11 :=
    ⟨hG.1, hG.2.1, hG.2.2.1⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hsT := hB.2.1.1
  have hoS := hB.2.2.1.sponge
  rv_introT hR
  have hlim : env.stackLimit.toNat + 720 ≤ top.toNat := by omega
  have hX := PLift.up hG
  clear hG
  rv_symT hp stop [732] with [hL, hlim] using [hsa]
  · exact hsT.2.2.2
  have hG := hX.down
  obtain ⟨hB1, rd⟩ := base_call hB hC hlim hret1_14 hret1_20 hret1_15
    (fun a ha => .inr (.inr (smp_out (by rfl) ha))) keep1_1 ⟨hret1_16, hret1_17, hret1_18, hret1_19⟩
  apply hok
  exact g6_keep hG hB1 hret1_14.1 (gw_tr hB hC.tO hlim (fun a ha => smp_out (by rfl) ha) rd) (by omega)
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The state after `try_from_fn` (instruction 376): `G6`, and `s0` the lane weights' array (`sp + 0xa0`). -/
def GD7 (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word) (M : MachineState) :
    Prop :=
  G6 env ret top regs m R M ∧ R .x8 = top + 18446744073709551056#64

/-- `eq_lane`'s elements a slice, from `ElV`. -/
theorem el_slice {env : Env} {top : Word} {M : MachineState} (h : ElV env top M)
    (hnx : (env.next M).toNat ≤ env.heapEnd.toNat) :
    Keccak.TryFromFnT.SliceT env (M.getMem (top + 18446744073709551040#64))
      (M.getMem (top + 18446744073709551048#64)).toNat := by
  have := vec_slice h hnx
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at this
  rcases this with h0 | ⟨-, hw, ha⟩
  · exact .inl h0
  · exact .inr ⟨hw, ha⟩

/-- `try_from_fn`'s `OutT` at `sp + 0xa0`: the frame's words from `top - 560` to `top - 160`. -/
theorem tff_out {r : Reg → Word} {M : MachineState} {top a : Word} (htop : 720 ≤ top.toNat)
    (h : r .x10 = top + 18446744073709551056#64) (ha : Keccak.TryFromFnT.OutT r M a) :
    top.toNat - 720 ≤ a.toNat ∧ a.toNat + 104 < top.toNat ∧ top.toNat ≤ a.toNat + 560 := by
  unfold Keccak.TryFromFnT.OutT InRange at ha
  have e : (top + 18446744073709551056#64).toNat + 560 = top.toNat := by tn
  rw [h] at ha
  clear h
  generalize (top + 18446744073709551056#64).toNat = X at e ha
  omega

/-- `GW`'s words lie in the frame. -/
theorem gw_frame {top a : Word} (ha : GW top a) : top.toNat - 720 ≤ a.toNat := by
  unfold GW at ha; omega

/-- `GW`'s words lie in the frame, outside `try_from_fn`'s `OutT`. -/
theorem gw_tff {r : Reg → Word} {M : MachineState} {top a : Word} (htop : 720 ≤ top.toNat)
    (h : r .x10 = top + 18446744073709551056#64) (ha : GW top a) :
    top.toNat - 720 ≤ a.toNat ∧ ¬ Keccak.TryFromFnT.OutT r M a := by
  unfold GW at ha
  refine ⟨by omega, fun ho => ?_⟩
  have := tff_out htop h ho
  omega

set_option rv_sym.heap true in
/-- The lane weights (instructions 366 to 375): `try_from_fn` into `sp + 0xa0` from `eq_lane`. -/
theorem p732 (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needT : Nat} (hnT : 720 + needT ≤ need)
    (htf : Keccak.TryFromFnT.SpecT env p L.tryFromFnNeverShortCircuHc949fc7d.idx needT)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m)
    (hok : ∀ R M, GD7 env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 752, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, G6 env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 732, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hG
  have hB := hG.2.2.2.2.2.1
  have hR : R .x2 = top + 18446744073709550896#64 ∧ R .x23 = regs .x10 ∧ R .x25 = regs .x11 :=
    ⟨hG.1, hG.2.1, hG.2.2.1⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hsl := el_slice hG.2.2.2.2.2.2.2.2 hnM
  rv_introT hR
  have hlim : env.stackLimit.toNat + 720 ≤ top.toNat := by omega
  have htop : 720 ≤ top.toNat := by omega
  have hX := PLift.up (And.intro hG hsl)
  clear hG hsl
  rv_symT hp stop [752] with [hL, hlim] using [htf]
  · exact hX.down.2
  have hG := hX.down.1
  have hB := hG.2.2.2.2.2.1
  have hS := sponge_keep hB hC hlim keep1_2
  obtain ⟨hB1, rd⟩ := base_call hB hC hlim hret1_14 hret1_16 hret1_15
    (fun a ha => .inl ⟨(tff_out htop (by rfl) ha).1, (tff_out htop (by rfl) ha).2.1⟩) keep1_1
    (hS fun a ha => .inl ⟨(tff_out htop (by rfl) ha).1, (tff_out htop (by rfl) ha).2.1⟩)
  apply hok
  refine ⟨g6_keep hG hB1 hret1_14.1 (fun a ha => rd a (gw_frame ha) (gw_tff htop (by rfl) ha).2)
    htop
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩

/-- The state after the weights' vector (instruction 386): `G6`, and the weights (`sp + 0x230`) a vector of
    `1600` elements. -/
def G8 (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word) (M : MachineState) :
    Prop :=
  G6 env ret top regs m R M ∧ VecT env M (top + 18446744073709551456#64) 16 ∧
    (vecLen M (top + 18446744073709551456#64)).toNat = 1600

/-- **A frame header's `VecT` kept by a store at another frame word.** -/
theorem vec_store1 {env : Env} {M : MachineState} {top c d v : Word} (h : VecT env M (top + c) 16)
    (hlim : env.stackLimit.toNat + 720 ≤ top.toNat) (hd : 18446744073709550896 ≤ d.toNat) (h0 : c ≠ d)
    (h8 : c + 8#64 ≠ d) (h16 : c + 16#64 ≠ d) : VecT env (M.setMem (top + d) v) (top + c) 16 := by
  refine vec_keep3 h (by rw [next_setMem_frame hd hlim]) (Transcript.getMem_setMem_off h0) ?_ ?_
  · rw [BitVec.add_assoc]; exact Transcript.getMem_setMem_off h8
  · rw [BitVec.add_assoc]; exact Transcript.getMem_setMem_off h16

/-- A builder's `SretVecOut` at `sp + 0x230`: the frame's words from `top - 160` to `top - 136`. -/
theorem svo {r : Reg → Word} {M : MachineState} {top a : Word} (htop : 720 ≤ top.toNat)
    (h : r .x10 = top + 18446744073709551456#64) (ha : SretVecOut r M a) :
    (top.toNat - 720 ≤ a.toNat ∧ a.toNat + 104 < top.toNat) ∧ top.toNat ≤ a.toNat + 160 := by
  unfold SretVecOut InRange at ha
  have e : (top + 18446744073709551456#64).toNat + 160 = top.toNat := by tn
  rw [h] at ha
  clear h
  simp only [Layouts.Vec.byteSize] at ha
  generalize (top + 18446744073709551456#64).toNat = X at e ha
  omega

set_option rv_sym.heap true in
/-- The weights' iterator into `sp + 0x248` (instructions 376 to 383), `spec_from_iter_nested` into `sp + 0x230`. -/
theorem p752 (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needF : Nat} (hnF : 720 + needF ≤ need)
    (hfi : Runtime.FromIterET.SpecT env p L.asSpecFromIterNestedEMapH4a41f075_FromIter.idx needF)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m)
    (hok : ∀ R M, G8 env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 772, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, GD7 env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 752, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨hG, h8⟩
  have hB := hG.2.2.2.2.2.1
  have hR : R .x2 = top + 18446744073709550896#64 ∧ R .x23 = regs .x10 ∧ R .x25 = regs .x11 ∧
    R .x8 = top + 18446744073709551056#64 := ⟨hG.1, hG.2.1, hG.2.2.1, h8⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  rv_introT hR
  have hlim : env.stackLimit.toNat + 720 ≤ top.toNat := by omega
  have htop : 720 ≤ top.toNat := by omega
  have hX := PLift.up hG
  clear hG
  rv_symT hp stop [772] with [hL, hlim] using [hfi]
  all_goals try (
    fail_if_success show rvIsa.Total _ _ _ _ _
    have hez4 := vec_store1 (d := 18446744073709551504#64) (v := 1600#64)
      (vec_store1 (d := 18446744073709551496#64) (v := 0#64)
        (vec_store1 (d := 18446744073709551488#64) (v := top + 18446744073709551008#64)
          (vec_store1 (d := 18446744073709551480#64) (v := top + 18446744073709551056#64)
            hX.down.2.2.2.2.2.2.2.1 hlim (by decide) (by decide) (by decide) (by decide))
          hlim (by decide) (by decide) (by decide) (by decide))
        hlim (by decide) (by decide) (by decide) (by decide))
      hlim (by decide) (by decide) (by decide) (by decide)
    obtain ⟨-, ⟨-, -, hb, hc⟩, hl⟩ := hez4
    simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, BitVec.add_assoc, BitVec.reduceAdd]
    simp (disch := decide) only [Transcript.getMem_setMem_off, MachineState.getMem_setMem_eq]
    first | with_reducible exact hc | with_reducible exact hl | exact hb)
  have hG := hX.down
  have hB := hG.2.2.2.2.2.1
  have hnx : (env.next m).toNat ≤ env.heapEnd.toNat := le_trans hn0 hnM
  have hB4 := base_slot' (v := 1600#64) (base_slot' (v := 0#64) (base_slot' (v := top + 18446744073709551008#64)
    (base_slot' (v := top + 18446744073709551056#64) hB hC.tO hlim hnx (a := top + 18446744073709551480#64)
      (by tn) (by tn)) hC.tO hlim hnx (a := top + 18446744073709551488#64) (by tn) (by tn)) hC.tO hlim hnx
    (a := top + 18446744073709551496#64) (by tn) (by tn)) hC.tO hlim hnx (a := top + 18446744073709551504#64)
    (by tn) (by tn)
  have hS := sponge_keep hB4 hC hlim keep1_2
  obtain ⟨hB1, rd⟩ := base_call hB4 hC hlim hret1_14 hret1_24 hret1_15
    (fun a ha => .inl (svo htop (by rfl) ha).1) keep1_1 (hS fun a ha => .inl (svo htop (by rfl) ha).1)
  have hn4 : (env.next M).toNat ≤ (env.next m1).toNat := by
    have := hret1_14.1
    simp (disch := first | exact hlim | decide) only [next_setMem_frame] at this
    exact this
  have hw : ∀ a, GW top a → m1.getMem a = M.getMem a := fun a ha => by
    rw [rd a (gw_frame ha) fun ho => by have := (svo htop (by rfl) ho).2; unfold GW at ha; omega]
    exact gw_store (gw_store (gw_store (gw_store (fun _ _ => rfl) htop (.inr (.inr (by decide)))) htop
      (.inr (.inr (by decide)))) htop (.inr (.inr (by decide)))) htop (.inr (.inr (by decide))) a ha
  simp (disch := decide) only [BitVec.add_assoc, BitVec.reduceAdd, Transcript.getMem_setMem_off,
    MachineState.getMem_setMem_eq, Runtime.FromIterET.count] at hret1_22
  apply hok
  exact ⟨g6_keep hG hB1 hn4 hw htop ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    ⟨hret1_16, ⟨hret1_17, hret1_18, hret1_19, hret1_20⟩, hret1_21⟩, by rw [hret1_22]; decide⟩

/-- **`G8` kept** across a part writing no frame word: `G6`'s registers, `BaseM`, `NEXT` not lower. -/
theorem g8_keep {env : Env} {ret top : Word} {regs : Reg → Word} {m M X : MachineState} {R R' : Reg → Word}
    (h : G8 env ret top regs m R M) (hB : BaseM env ret top regs m X)
    (hn : (env.next M).toNat ≤ (env.next X).toNat)
    (rd : ∀ a : Word, top.toNat - 720 ≤ a.toNat → X.getMem a = M.getMem a) (htop : 720 ≤ top.toNat)
    (hr : R' .x2 = top + 18446744073709550896#64 ∧ R' .x23 = regs .x10 ∧ R' .x25 = regs .x11 ∧
      R' .x24 = R .x24 ∧ R' .x27 = R .x27 ∧ R' .x26 = R .x26 ∧ R' .x18 = R .x18) :
    G8 env ret top regs m R' X := by
  obtain ⟨hG, hV, hl⟩ := h
  have r0 := rd (top + 18446744073709551456#64) (by tn)
  have r8 := rd (top + 18446744073709551464#64) (by tn)
  have r16 := rd (top + 18446744073709551472#64) (by tn)
  refine ⟨g6_keep hG hB hn (fun a ha => rd a (gw_frame ha)) htop hr, vec_keep3 hV hn r0 ?_ ?_, ?_⟩
  · rw [BitVec.add_assoc]; exact r8
  · rw [BitVec.add_assoc]; exact r16
  · rw [Runtime.VecHdrT.vecLen_eq, BitVec.add_assoc]
    rw [Runtime.VecHdrT.vecLen_eq, BitVec.add_assoc] at hl
    exact r16 ▸ hl

set_option rv_sym.heap true in
/-- `t`'s length checks (instructions 386 to 390): below `3` (`panic_bounds_check`), or on to its words (391). -/
theorem p772 (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needP : Nat} (hnP : 720 + needP ≤ need)
    (hpb : Aborts env p L.panicBoundsCheck.idx needP)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hok : ∀ R M, G8 env ret top regs m R M ∧ 3 ≤ (R .x24).toNat →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 782, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, G8 env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 772, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hG
  have hB := hG.1.2.2.2.2.2.1
  have hR : R .x2 = top + 18446744073709550896#64 ∧ R .x23 = regs .x10 ∧ R .x25 = regs .x11 :=
    ⟨hG.1.1, hG.1.2.1, hG.1.2.2.1⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  rv_introT hR
  have hlim : env.stackLimit.toNat + 720 ≤ top.toNat := by omega
  have hX := PLift.up hG
  clear hG hB
  rv_symT hp stop [782] with [hL, hlim] using [hpb]
  have hG := hX.down
  have h3 : 3 ≤ (R .x24).toNat := by
    have := (BitVec.lt_def).1 hc
    simp only [BitVec.toNat_ofNat] at this
    omega
  apply hok
  exact ⟨⟨g6_keep hG.1 hG.1.2.2.2.2.2.1 (Nat.le_refl _) (fun _ _ => rfl) (by omega)
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hG.2⟩, h3⟩

/-- `t`'s first six words (three `E`s) in a window and 8-byte aligned, `t` of at least `3` elements. -/
theorem t_words {env : Env} {M m : MachineState} {top l q : Word} (hb : BufT env M l q 16)
    (hnx : (env.next M).toNat ≤ env.heapEnd.toNat) (h3 : 3 ≤ l.toNat) (hW : Windows env top m) :
    (inWindow q 8 = true ∧ q.toNat % 8 = 0) ∧ (inWindow (q + 8#64) 8 = true ∧ (q + 8#64).toNat % 8 = 0) ∧
      (inWindow (q + 16#64) 8 = true ∧ (q + 16#64).toNat % 8 = 0) ∧
      (inWindow (q + 24#64) 8 = true ∧ (q + 24#64).toNat % 8 = 0) ∧
      (inWindow (q + 32#64) 8 = true ∧ (q + 32#64).toNat % 8 = 0) ∧
      (inWindow (q + 40#64) 8 = true ∧ (q + 40#64).toNat % 8 = 0) := by
  rcases buf_win hb hnx with h0 | ⟨-, hw, ha⟩
  · omega
  have hlt := hw.lt
  refine ⟨hw.dword (o := 0) hW ha (by omega) (by omega) (by omega),
    hw.dword hW ha (toNat_add_ofNat (by omega)) (by omega) (by omega),
    hw.dword hW ha (toNat_add_ofNat (by omega)) (by omega) (by omega),
    hw.dword hW ha (toNat_add_ofNat (by omega)) (by omega) (by omega),
    hw.dword hW ha (toNat_add_ofNat (by omega)) (by omega) (by omega),
    hw.dword hW ha (toNat_add_ofNat (by omega)) (by omega) (by omega)⟩

set_option rv_sym.heap true in
/-- `t`'s words (instructions 391 to 396), the first `E::mul` (400). -/
theorem p782 (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needM : Nat} (hnM : 720 + needM ≤ need)
    (hmul : Field.EMulT.specT env p L.mul.idx needM)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m)
    (hok : ∀ R M, G8 env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 802, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, G8 env ret top regs m R M ∧ 3 ≤ (R .x24).toNat →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 782, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨hG, h3⟩
  have hB := hG.1.2.2.2.2.2.1
  have hR : R .x2 = top + 18446744073709550896#64 ∧ R .x23 = regs .x10 ∧ R .x25 = regs .x11 :=
    ⟨hG.1.1, hG.1.2.1, hG.1.2.2.1⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnx := hB.1.1.2.1
  obtain ⟨⟨w0, a0⟩, ⟨w8, a8⟩, ⟨w16, a16⟩, ⟨w24, a24⟩, ⟨w32, a32⟩, ⟨w40, a40⟩⟩ :=
    t_words hG.1.2.2.2.1 hnx h3 hW
  rv_introT hR
  have hlim : env.stackLimit.toNat + 720 ≤ top.toNat := by omega
  have hX := PLift.up hG
  clear hG hB h3
  rv_symT hp stop [802] with [hL, hlim] using [hmul]
  all_goals try with_reducible assumption
  have hG := hX.down
  obtain ⟨hB1, rd⟩ := base_none hG.1.2.2.2.2.2.1 hC hlim hret1_14 hret1_18 hret1_15 keep1_1 keep1_2
  apply hok
  exact g8_keep hG hB1 hret1_14.1 rd (by omega) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option rv_sym.heap true in
/-- The second `E::mul` (instructions 401 to 406). -/
theorem p802 (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needM : Nat} (hnM : 720 + needM ≤ need)
    (hmul : Field.EMulT.specT env p L.mul.idx needM)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m)
    (hok : ∀ R M, G8 env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 814, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, G8 env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 802, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hG
  have hB := hG.1.2.2.2.2.2.1
  have hR : R .x2 = top + 18446744073709550896#64 ∧ R .x23 = regs .x10 ∧ R .x25 = regs .x11 :=
    ⟨hG.1.1, hG.1.2.1, hG.1.2.2.1⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnx := hB.1.1.2.1
  rv_introT hR
  have hlim : env.stackLimit.toNat + 720 ≤ top.toNat := by omega
  have hX := PLift.up hG
  clear hG hB
  rv_symT hp stop [814] with [hL, hlim] using [hmul]
  have hG := hX.down
  obtain ⟨hB1, rd⟩ := base_none hG.1.2.2.2.2.2.1 hC hlim hret1_14 hret1_18 hret1_15 keep1_1 keep1_2
  apply hok
  exact g8_keep hG hB1 hret1_14.1 rd (by omega) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `linear_transpose`'s precondition without the elements: the result's slot in a window, aligned, the caller's,
    the stack pointer 8-byte aligned, the slice nonempty, live, in a window and aligned. -/
def LtPre (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  InWin env (regs .x10) Layouts.Vec.byteSize ∧ (regs .x10).toNat % 8 = 0 ∧
    env.Owned m (regs .x2) (regs .x10) Layouts.Vec.byteSize ∧ (regs .x2).toNat % 8 = 0 ∧
    (regs .x12).toNat ≠ 0 ∧ env.Live m (regs .x11) (16 * (regs .x12).toNat) ∧
    InWin env (regs .x11) (16 * (regs .x12).toNat) ∧ (regs .x11).toNat % 8 = 0

/-- **`linear_transpose`'s safety**: `LinearTransposeT.SpecT` at the elements its slice holds, its result `VecT`. -/
theorem ltSafe {env : Env} {p : Lprog (Op Reg) Reg} {j need : Nat} (h : Keccak.LinearTransposeT.SpecT env p j need) :
    HoldsT env p j need (LtPre env) (fun regs _ _ m' => VecT env m' (regs .x10) 16)
      Spec.Keccak.LinearTranspose.Out AbortStop :=
  fun Q ret top rest regs m ⟨⟨he, hs, hst, hn, ⟨hw, ha, ho, hsp, hl0, hlv, hwl, hal'⟩, hal⟩, hW⟩ hstop hk =>
    h (Multilinear.DotSafeT.elemsAt m (regs .x11) (regs .x12).toNat) Q ret top rest regs m
      ⟨⟨he, hs, hst, hn, ⟨⟨Multilinear.DotSafeT.sliceArgs_elemsAt hwl.lt,
        by rw [Multilinear.DotSafeT.elemsAt_length]; simpa [Layouts.E.byteSize] using hlv, ho, hsp⟩,
        hw, ha, .inr ⟨hwl, hal'⟩⟩, hal⟩, hW⟩ hstop
      fun r' m' ⟨⟨ha', hf, hs', hpost⟩, hc⟩ => hk r' m' ⟨⟨ha', hf, hs', hpost.2⟩, hc⟩

/-- The state at `linear_transpose`'s call (instruction 417): the stack pointer, the result, the point (`HdrV`),
    `BaseM`, `mu` copied into the result (`VecT`), the weights' pointer and length (`a3`, `a2`) a nonempty
    live slice in a window. -/
def G9 (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word) (M : MachineState) :
    Prop :=
  R .x2 = top + 18446744073709550896#64 ∧ R .x23 = regs .x10 ∧
    HdrV env M (R .x26) (R .x18) (M.getMem (top + 18446744073709550896#64)) ∧ BaseM env ret top regs m M ∧
    VecT env M (regs .x10) 16 ∧ (R .x12).toNat ≠ 0 ∧ env.Live M (R .x13) (16 * (R .x12).toNat) ∧
    InWin env (R .x13) (16 * (R .x12).toNat) ∧ (R .x13).toNat % 8 = 0

/-- Stores at the result's first three words keep `NEXT` and the frame's words. -/
theorem out3_keep {env : Env} {top : Word} {regs : Reg → Word} {m M : MachineState} {a b c : Word}
    (hC : Ctx env top regs m) (hlim : env.stackLimit.toNat + 720 ≤ top.toNat)
    (hnx : (env.next m).toNat ≤ env.heapEnd.toNat) :
    env.next (((M.setMem (regs .x10) a).setMem (regs .x10 + 8#64) b).setMem (regs .x10 + 16#64) c) = env.next M ∧
      ∀ x : Word, top.toNat - 720 ≤ x.toNat → x.toNat < top.toNat →
        (((M.setMem (regs .x10) a).setMem (regs .x10 + 8#64) b).setMem (regs .x10 + 16#64) c).getMem x =
          M.getMem x := by
  have hlay := env.layout
  have hwS := hC.wS
  have hlS := hwS.lt
  have e8 : (regs .x10 + 8#64).toNat = (regs .x10).toNat + 8 := toNat_add_ofNat (by omega)
  have e16 : (regs .x10 + 16#64).toNat = (regs .x10).toNat + 16 := toNat_add_ofNat (by omega)
  refine ⟨?_, fun x h1 h2 => ?_⟩
  · rw [Tactic.next_setMem (hwS.ne_next (by omega) (by omega)), Tactic.next_setMem (hwS.ne_next (by omega)
      (by omega)), Tactic.next_setMem (hwS.ne_next (by omega) (by omega))]
  · have ho := hC.oS.1
    rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]

set_option rv_sym.heap true in
/-- `mu` into the result (instructions 407 to 416), `linear_transpose` of the weights into its `weights` (417 to
    420). -/
theorem p814 (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} (hlim : env.stackLimit.toNat + 720 ≤ top.toNat) (hal : top.toNat % 16 = 0)
    (hW : Windows env top m) (hC : Ctx env top regs m)
    (hok : ∀ R M, G9 env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 834, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, G8 env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 814, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hG
  have hB := hG.1.2.2.2.2.2.1
  have hR : R .x2 = top + 18446744073709550896#64 ∧ R .x23 = regs .x10 ∧ R .x25 = regs .x11 :=
    ⟨hG.1.1, hG.1.2.1, hG.1.2.2.1⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnx := hB.1.1.2.1
  have hwS := hC.wS
  have haS := hC.aS
  have hlS := hwS.lt
  rv_introT hR
  have hX := PLift.up hG
  clear hG
  rv_symT hp stop [834] with [hlim]
  obtain ⟨⟨-, -, -, -, ⟨hb, hcp, hl⟩, -, hmu, -, -⟩, hV, h1600⟩ := hX.down
  have hnx' : (env.next m).toNat ≤ env.heapEnd.toNat := le_trans hn0 hnx
  obtain ⟨hn3, rd3⟩ := out3_keep (M := M) (a := M.getMem (top + 18446744073709550960#64))
    (b := M.getMem (top + 18446744073709550968#64)) (c := M.getMem (top + 18446744073709550976#64)) hC hlim hnx'
  have hmv := Transcript.SumcheckT.hdrV_at 18446744073709550960#64 hmu
  simp only [BitVec.reduceAdd] at hmv
  have hws := vec_slice hV hnx
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hws
  rw [Runtime.VecHdrT.vecLen_eq, BitVec.add_assoc] at h1600
  simp only [BitVec.reduceAdd] at h1600
  have e0 : (top + 18446744073709550896#64).toNat = top.toNat - 720 := by tn
  rcases hws with h0 | ⟨hlv, hw, ha⟩
  · omega
  apply hok
  refine ⟨rfl, rfl, ⟨hb.mono (by rw [hn3]), hcp, by rw [rd3 _ (by omega) (by omega)]; exact hl⟩,
    base_out3 hB hC hlim, Transcript.NextScalarsT.vecT_stores (hwS.sub (Nat.le_refl _) (by omega)) haS hmv.1 hmv.2.1
    hmv.2.2, ?_, ?_, hw, ha⟩
  · show (M.getMem (top + 18446744073709551472#64)).toNat ≠ 0
    omega
  · show env.Live _ (M.getMem (top + 18446744073709551464#64)) (16 * (M.getMem (top + 18446744073709551472#64)).toNat)
    unfold Env.Live at hlv ⊢
    rw [hn3]
    exact hlv

/-- The result owned at the call's stack pointer. -/
theorem oS_at {env : Env} {top : Word} {regs : Reg → Word} {m M : MachineState} (hC : Ctx env top regs m)
    (hn : (env.next m).toNat ≤ (env.next M).toNat) {sp : Word} (hsp : sp.toNat ≤ top.toNat) {k : Nat}
    (hk : k + 24 ≤ 88) : env.Owned M sp (regs .x10 + BitVec.ofNat 64 k) 24 := by
  have hlS := hC.wS.lt
  have e : (regs .x10 + BitVec.ofNat 64 k).toNat = (regs .x10).toNat + k := toNat_add_ofNat (by omega)
  refine ⟨?_, by omega⟩
  rcases hC.oS.1 with h | h
  · exact .inl (by omega)
  · exact .inr (by omega)

/-- **The result's first vector kept** by a callee writing at most its `weights` (`+ 48`), its frame and what it
    allocates. -/
theorem s_keep {env : Env} {top : Word} {regs : Reg → Word} {m M X : MachineState} {sp : Word} {out' : Word → Prop}
    (hC : Ctx env top regs m) (hV : VecT env M (regs .x10) 16) (hf : env.Frame sp out' M X)
    (hn : (env.next m).toNat ≤ (env.next M).toNat) (hnx : (env.next M).toNat ≤ env.heapEnd.toNat)
    (hlim : env.stackLimit.toNat ≤ sp.toNat) (hsp : sp.toNat ≤ top.toNat)
    (hout : ∀ a, out' a → (regs .x10).toNat + 48 ≤ a.toNat) : VecT env X (regs .x10) 16 := by
  have hlS := hC.wS.lt
  have ho : env.Owned M sp (regs .x10) 88 := by
    refine ⟨?_, by omega⟩
    rcases hC.oS.1 with h | h
    · exact .inl (by omega)
    · exact .inr (by omega)
  have rk : ∀ k, k + 8 ≤ 24 →
      X.getMem (regs .x10 + BitVec.ofNat 64 k) = M.getMem (regs .x10 + BitVec.ofNat 64 k) :=
    fun k hk => getMem_owned_out hf hnx hlim ho (by omega) fun h => by
      have := hout _ h; rw [toNat_add_ofNat (by omega)] at this; omega
  have r0 := rk 0 (by omega)
  rw [BitVec.add_zero] at r0
  exact vec_keep3 hV hf.1 r0 (rk 8 (by omega)) (rk 16 (by omega))

/-- `linear_transpose`'s `Out` at the result's `weights`: inside the result, past its first `48` bytes. -/
theorem lt_out {r : Reg → Word} {M : MachineState} {S a : Word} (hS : S.toNat + 88 < 2 ^ 64)
    (h : r .x10 = S + 48#64) (ha : Spec.Keccak.LinearTranspose.Out r M a) :
    InRange S 88 a ∧ S.toNat + 48 ≤ a.toNat := by
  unfold Spec.Keccak.LinearTranspose.Out InRange at ha
  rw [h, toNat_add_ofNat (by omega)] at ha
  simp only [Layouts.Vec.byteSize] at ha
  unfold InRange
  omega

/-- A frame word is not in the result: the result is owned by the caller. -/
theorem frame_not_S {env : Env} {top : Word} {regs : Reg → Word} {m : MachineState} {a : Word}
    (hC : Ctx env top regs m) (hlim : env.stackLimit.toNat + 720 ≤ top.toNat)
    (hnx : (env.next m).toNat ≤ env.heapEnd.toNat) (h1 : top.toNat - 720 ≤ a.toNat) (h2 : a.toNat < top.toNat) :
    ¬ InRange (regs .x10) 88 a := fun h => by
  have hlay := env.layout
  unfold InRange at h
  rcases hC.oS.1 with h' | h' <;> omega

/-- The state after `linear_transpose` (instruction 421): `G9`'s point, `BaseM`, the result's `mu` and `weights`
    vectors. -/
def G10 (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word) (M : MachineState) :
    Prop :=
  R .x2 = top + 18446744073709550896#64 ∧ R .x23 = regs .x10 ∧
    HdrV env M (R .x26) (R .x18) (M.getMem (top + 18446744073709550896#64)) ∧ BaseM env ret top regs m M ∧
    VecT env M (regs .x10) 16 ∧ VecT env M (regs .x10 + 48#64) 16

set_option rv_sym.heap true in
/-- `linear_transpose` of the weights into the result's `weights` (instructions 417 to 420). -/
theorem p834 (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needT : Nat} (hnT : 720 + needT ≤ need)
    (hlt : Keccak.LinearTransposeT.SpecT env p L.linearTransposeE.idx needT)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m)
    (hok : ∀ R M, G10 env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 842, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, G9 env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 834, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨h2, h23, hpt, hB, hmu, hl0, hlv, hwl, hal'⟩
  have hR : R .x2 = top + 18446744073709550896#64 ∧ R .x23 = regs .x10 := ⟨h2, h23⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnx := hB.1.1.2.1
  have hwS := hC.wS
  have hlS := hwS.lt
  have hlim : env.stackLimit.toNat + 720 ≤ top.toNat := by omega
  have e0 : (top + 18446744073709550896#64).toNat = top.toNat - 720 := by tn
  have hw48 : InWin env (regs .x10 + 48#64) Layouts.Vec.byteSize :=
    hwS.sub (by rw [toNat_add_ofNat (by omega)]; omega)
      (by rw [toNat_add_ofNat (by omega)]; simp only [Layouts.Vec.byteSize]; omega)
  have ha48 : (regs .x10 + 48#64).toNat % 8 = 0 := by rw [toNat_add_ofNat (by omega)]; have := hC.aS; omega
  have ho48 : env.Owned M (top + 18446744073709550896#64) (regs .x10 + 48#64) Layouts.Vec.byteSize :=
    oS_at (k := 48) hC hn0 (by omega) (by omega)
  have hsp8 : (top + 18446744073709550896#64).toNat % 8 = 0 := by omega
  rv_introT hR
  have hX := PLift.up (And.intro hpt hmu)
  clear hpt hmu
  rv_symT hp stop [842] with [hL, hlim] using [ltSafe hlt]
  obtain ⟨hpt, hmu⟩ := hX.down
  have hS := sponge_keep hB hC hlim keep1_2
  obtain ⟨hB1, rd⟩ := base_call hB hC hlim hret1_14 hret1_22 hret1_15
    (fun a ha => .inr (.inl (lt_out hlS (by rfl) ha).1)) keep1_1
    (hS fun a ha => .inr (lt_out hlS (by rfl) ha).1)
  have hsw : M.getMem (top + 18446744073709550896#64) = m1.getMem (top + 18446744073709550896#64) :=
    (rd _ (by omega) fun ho => frame_not_S hC hlim (le_trans hn0 hnx) (by omega) (by omega)
      (lt_out hlS (by rfl) ho).1).symm
  apply hok
  exact ⟨rfl, rfl, ⟨hpt.1.mono hret1_14.1, hpt.2.1, hsw ▸ hpt.2.2⟩, hB1,
    s_keep hC hmu hret1_14 hn0 hnx (by omega) (by omega) (fun a ha => (lt_out hlS (by rfl) ha).2),
    ⟨hret1_16, ⟨hret1_17, hret1_18, hret1_19, hret1_20⟩, hret1_21⟩⟩

/-- The state before the point's length (instruction 423): the stack pointer, the result, `BaseM`, the result's
    `mu` and `weights` vectors, the point's capacity and pointer in the result (`+ 24`, `+ 32`) and its length at
    `sp` (`HdrV`). -/
def G11 (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word) (M : MachineState) :
    Prop :=
  R .x2 = top + 18446744073709550896#64 ∧ R .x23 = regs .x10 ∧ BaseM env ret top regs m M ∧
    VecT env M (regs .x10) 16 ∧ VecT env M (regs .x10 + 48#64) 16 ∧
    HdrV env M (M.getMem (regs .x10 + 24#64)) (M.getMem (regs .x10 + 32#64))
      (M.getMem (top + 18446744073709550896#64))

/-- A store at a word other than a vector's three header words keeps its `VecT`. -/
theorem vec_set {env : Env} {M : MachineState} {a x v : Word} (h : VecT env M a 16) (ha : a.toNat + 24 < 2 ^ 64)
    (h0 : x.toNat ≠ a.toNat) (h8 : x.toNat ≠ a.toNat + 8) (h16 : x.toNat ≠ a.toNat + 16)
    (hn : env.next (M.setMem x v) = env.next M) : VecT env (M.setMem x v) a 16 := by
  refine vec_keep3 h (by rw [hn]) ?_ ?_ ?_
  · exact MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))
  · exact MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [toNat_add_ofNat (by omega)]; omega))
  · exact MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [toNat_add_ofNat (by omega)]; omega))

/-- The point's capacity and pointer into the result (`+ 24`, `+ 32`): `G11`'s memory facts. -/
theorem st2 {env : Env} {ret top : Word} {regs : Reg → Word} {m M : MachineState} {c q : Word}
    (hC : Ctx env top regs m) (hlim : env.stackLimit.toNat + 720 ≤ top.toNat)
    (hnx : (env.next m).toNat ≤ env.heapEnd.toNat) (hB : BaseM env ret top regs m M)
    (hmu : VecT env M (regs .x10) 16) (hwv : VecT env M (regs .x10 + 48#64) 16)
    (hpt : HdrV env M c q (M.getMem (top + 18446744073709550896#64))) :
    BaseM env ret top regs m ((M.setMem (regs .x10 + 24#64) c).setMem (regs .x10 + 32#64) q) ∧
      VecT env ((M.setMem (regs .x10 + 24#64) c).setMem (regs .x10 + 32#64) q) (regs .x10) 16 ∧
      VecT env ((M.setMem (regs .x10 + 24#64) c).setMem (regs .x10 + 32#64) q) (regs .x10 + 48#64) 16 ∧
      HdrV env ((M.setMem (regs .x10 + 24#64) c).setMem (regs .x10 + 32#64) q)
        (((M.setMem (regs .x10 + 24#64) c).setMem (regs .x10 + 32#64) q).getMem (regs .x10 + 24#64))
        (((M.setMem (regs .x10 + 24#64) c).setMem (regs .x10 + 32#64) q).getMem (regs .x10 + 32#64))
        (((M.setMem (regs .x10 + 24#64) c).setMem (regs .x10 + 32#64) q).getMem
          (top + 18446744073709550896#64)) := by
  have hwS := hC.wS
  have hlS := hwS.lt
  have e24 : (regs .x10 + 24#64).toNat = (regs .x10).toNat + 24 := toNat_add_ofNat (by omega)
  have e32 : (regs .x10 + 32#64).toNat = (regs .x10).toNat + 32 := toNat_add_ofNat (by omega)
  have e48 : (regs .x10 + 48#64).toNat = (regs .x10).toNat + 48 := toNat_add_ofNat (by omega)
  obtain ⟨b1, n1⟩ := base_out (x := regs .x10 + 24#64) (v := c) hB hC hlim (by omega) (by omega)
  obtain ⟨b2, n2⟩ := base_out (x := regs .x10 + 32#64) (v := q) b1 hC hlim (by omega) (by omega)
  have hsp : ((M.setMem (regs .x10 + 24#64) c).setMem (regs .x10 + 32#64) q).getMem
      (top + 18446744073709550896#64) = M.getMem (top + 18446744073709550896#64) := by
    have e0 : (top + 18446744073709550896#64).toNat = top.toNat - 720 := by tn
    have hf := frame_not_S (a := top + 18446744073709550896#64) hC hlim hnx (by omega) (by omega)
    unfold InRange at hf
    rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]
  refine ⟨b2, vec_set (vec_set hmu (by omega) (by omega) (by omega) (by omega) n1) (by omega) (by omega)
    (by omega) (by omega) n2, vec_set (vec_set hwv (by omega) (by omega) (by omega) (by omega) n1) (by omega)
    (by omega) (by omega) (by omega) n2, ?_⟩
  rw [MachineState.getMem_setMem_eq, MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
    MachineState.getMem_setMem_eq, hsp]
  obtain ⟨hb, hc, hl⟩ := hpt
  exact ⟨hb.mono (by rw [n2, n1]), hc, hl⟩

set_option rv_sym.heap true in
/-- The point's capacity and pointer into the result (instructions 421, 422). -/
theorem p842 (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hlim : env.stackLimit.toNat + 720 ≤ top.toNat) (hW : Windows env top m) (hC : Ctx env top regs m)
    (hok : ∀ R M, G11 env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 846, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, G10 env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 842, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨h2, h23, hpt, hB, hmu, hwv⟩
  have hR : R .x2 = top + 18446744073709550896#64 ∧ R .x23 = regs .x10 := ⟨h2, h23⟩
  have hwS := hC.wS
  have haS := hC.aS
  have hlS := hwS.lt
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  rv_introT hR
  have hX := PLift.up (And.intro hpt (And.intro hmu hwv))
  clear hpt hmu hwv
  rv_symT hp stop [846] with [hlim]
  obtain ⟨hpt, hmu, hwv⟩ := hX.down
  obtain ⟨b2, v0, v48, hv⟩ := st2 hC hlim (le_trans hn0 hB.1.1.2.1) hB hmu hwv hpt
  apply hok
  exact ⟨rfl, rfl, b2, v0, v48, hv⟩

/-- **A vector from its header's words** (`HdrV`), in a window and aligned. -/
theorem vec_words {env : Env} {X : MachineState} {a : Word} (hw : InWin env a 24) (ha : a.toNat % 8 = 0)
    (h : HdrV env X (X.getMem a) (X.getMem (a + 8#64)) (X.getMem (a + 16#64))) : VecT env X a 16 := by
  obtain ⟨hb, hc, hl⟩ := h
  have e0 : rvCapAt a = a := BitVec.add_zero a
  refine ⟨hw, ⟨hw.sub (Nat.le_refl _) (by simp only [Layouts.RawVecInner.byteSize]; omega), ha, ?_, ?_⟩, ?_⟩
  · rw [e0]; exact hb
  · rw [e0]; exact hc
  · rw [Runtime.VecHdrT.vecCap_eq, Runtime.VecHdrT.vecLen_eq]; exact hl

/-- **The result `ClaimT`** after the point's length and the value (`+ 40`, `+ 72`, `+ 80`), from `G11`'s facts. -/
theorem fin3 {env : Env} {ret top : Word} {regs : Reg → Word} {m M : MachineState} {l v w : Word}
    (hC : Ctx env top regs m) (hlim : env.stackLimit.toNat + 720 ≤ top.toNat) (hB : BaseM env ret top regs m M)
    (hmu : VecT env M (regs .x10) 16) (hwv : VecT env M (regs .x10 + 48#64) 16)
    (hpt : HdrV env M (M.getMem (regs .x10 + 24#64)) (M.getMem (regs .x10 + 32#64)) l) :
    BaseM env ret top regs m
        (((M.setMem (regs .x10 + 40#64) l).setMem (regs .x10 + 72#64) v).setMem (regs .x10 + 80#64) w) ∧
      ClaimT env (((M.setMem (regs .x10 + 40#64) l).setMem (regs .x10 + 72#64) v).setMem (regs .x10 + 80#64) w)
        (regs .x10) := by
  have hwS := hC.wS
  have hlS := hwS.lt
  have e24 : (regs .x10 + 24#64).toNat = (regs .x10).toNat + 24 := toNat_add_ofNat (by omega)
  have e32 : (regs .x10 + 32#64).toNat = (regs .x10).toNat + 32 := toNat_add_ofNat (by omega)
  have e40 : (regs .x10 + 40#64).toNat = (regs .x10).toNat + 40 := toNat_add_ofNat (by omega)
  have e48 : (regs .x10 + 48#64).toNat = (regs .x10).toNat + 48 := toNat_add_ofNat (by omega)
  have e72 : (regs .x10 + 72#64).toNat = (regs .x10).toNat + 72 := toNat_add_ofNat (by omega)
  have e80 : (regs .x10 + 80#64).toNat = (regs .x10).toNat + 80 := toNat_add_ofNat (by omega)
  obtain ⟨b1, n1⟩ := base_out (x := regs .x10 + 40#64) (v := l) hB hC hlim (by omega) (by omega)
  obtain ⟨b2, n2⟩ := base_out (x := regs .x10 + 72#64) (v := v) b1 hC hlim (by omega) (by omega)
  obtain ⟨b3, n3⟩ := base_out (x := regs .x10 + 80#64) (v := w) b2 hC hlim (by omega) (by omega)
  refine ⟨b3, hwS, hC.aS, ?_, ?_, ?_⟩
  · exact vec_set (vec_set (vec_set hmu (by omega) (by omega) (by omega) (by omega) n1) (by omega) (by omega)
      (by omega) (by omega) n2) (by omega) (by omega) (by omega) (by omega) n3
  · have hp1 : VecT env (M.setMem (regs .x10 + 40#64) l) (regs .x10 + 24#64) 16 := by
      have hw24 : InWin env (regs .x10 + 24#64) 24 := hwS.sub (by omega) (by omega)
      refine vec_words hw24 (by have := hC.aS; omega) ?_
      rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)), BitVec.add_assoc,
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by simp only [BitVec.reduceAdd]; rw [e32]; omega)),
        BitVec.add_assoc]
      simp only [BitVec.reduceAdd]
      rw [MachineState.getMem_setMem_eq]
      exact ⟨hpt.1.mono (by rw [n1]), hpt.2.1, hpt.2.2⟩
    exact vec_set (vec_set hp1 (by omega) (by omega) (by omega) (by omega) n2) (by omega) (by omega) (by omega)
      (by omega) n3
  · exact vec_set (vec_set (vec_set hwv (by omega) (by omega) (by omega) (by omega) n1) (by omega) (by omega)
      (by omega) (by omega) n2) (by omega) (by omega) (by omega) (by omega) n3

set_option rv_sym.heap true in
/-- The point's length and the value into the result (instructions 423 to 427), to the return. -/
theorem p846 (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hlim : env.stackLimit.toNat + 720 ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m)
    (hret : RetKD env p i Q ret top rest regs m) :
    ∀ R M, G11 env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 846, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨h2, h23, hB, hmu, hwv, hpt⟩
  have hR : R .x2 = top + 18446744073709550896#64 ∧ R .x23 = regs .x10 := ⟨h2, h23⟩
  have hwS := hC.wS
  have haS := hC.aS
  have hlS := hwS.lt
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have e0 : (top + 18446744073709550896#64).toNat = top.toNat - 720 := by tn
  have hsp8 : (top + 18446744073709550896#64).toNat % 8 = 0 := by omega
  rv_introT hR
  have hX := PLift.up (And.intro hB (And.intro hmu (And.intro hwv hpt)))
  clear hB hmu hwv hpt
  rv_symT hp stop [866] with [hlim]
  obtain ⟨hB, hmu, hwv, hpt⟩ := hX.down
  obtain ⟨b3, hcl⟩ := fin3 (v := R .x8) (w := R .x9) hC hlim hB hmu hwv hpt
  apply hret
  exact ⟨rfl, b3, fun _ => hcl⟩

/-- **From the second grind to the return** (instructions 348 to 433): the parts composed. -/
theorem partsD (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needB needG needS needT needF needP needM needL : Nat} (hnB : 720 + needB ≤ need)
    (hnG : 720 + needG ≤ need) (hnS : 720 + needS ≤ need) (hnT : 720 + needT ≤ need) (hnF : 720 + needF ≤ need)
    (hnP : 720 + needP ≤ need) (hnM : 720 + needM ≤ need) (hnL : 720 + needL ≤ need)
    (hgb : Transcript.GrindingBitsT.specT env p L.grindingBits.idx needB)
    (hgc : Transcript.GrindCheckT.specT env p L.grindCheck.idx needG)
    (hsa : Transcript.SampleT.specT env p L.sample.idx needS)
    (htf : Keccak.TryFromFnT.SpecT env p L.tryFromFnNeverShortCircuHc949fc7d.idx needT)
    (hfi : Runtime.FromIterET.SpecT env p L.asSpecFromIterNestedEMapH4a41f075_FromIter.idx needF)
    (hpb : Aborts env p L.panicBoundsCheck.idx needP) (hmul : Field.EMulT.specT env p L.mul.idx needM)
    (hlt : Keccak.LinearTransposeT.SpecT env p L.linearTransposeE.idx needL)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hret : RetKD env p i Q ret top rest regs m) :
    ∀ R M, G6 env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 696, ret, top⟩ :: rest, R, M⟩ := by
  have hlim : env.stackLimit.toNat + 720 ≤ top.toNat := by omega
  exact p696 env p i L hp hL hnB hgb hstk hal hW hC
    (p704 env p i L hp hL hnG hgc hstop hstk hal hW hC (e718 env p i L hp hlim hW hC hret)
      (p724 env p i L hp hL hnS hsa hstop hstk hal hW hC
        (p732 env p i L hp hL hnT htf hstop hstk hal hW hC
          (p752 env p i L hp hL hnF hfi hstop hstk hal hW hC
            (p772 env p i L hp hL hnP hpb hstop hstk hal hW
              (p782 env p i L hp hL hnM hmul hstk hal hW hC
                (p802 env p i L hp hL hnM hmul hstk hal hW hC
                  (p814 env p i L hp hlim hal hW hC
                    (p834 env p i L hp hL hnL hlt hstop hstk hal hW hC
                      (p842 env p i L hp hlim hW hC (p846 env p i L hp hlim hal hW hC hret)))))))))))

end Rv64mc.Proof.Keccak.VerifyLayerT
