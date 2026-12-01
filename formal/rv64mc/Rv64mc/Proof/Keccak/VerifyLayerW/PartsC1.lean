/-
  Rv64mc.Proof.Keccak.VerifyLayerW.PartsC1

  `verify_layer`'s functional proof (`Proof/Keccak/VerifyLayerW`) from the second `sumcheck` (instruction 215) to
  `t = next_scalars(3)` (245): `VerifyLayerT.PartsC`'s first parts re-run with values. The second `sumcheck` over the
  static `&[None; 11]` (`p430W`, through `SumcheckW.FnT` sealed in `sc2W`; the eleven `None`s from the static data,
  `optionsAt_nones`), where the run fails `Err` into the result (`e570W`); its point's length and its value into the
  frame (`p460W`); `next_scalars(3)` (`p472W`, through its total and first contracts combined), where the run fails
  `Err` into the result (`e578W`).

  ## Main definitions

  * `CallS2`, `StaticNones`, `FK`, `KMu`, `V460`, `V472`, `VCore`, `V490`

  ## Main results

  * `sc2W`, `ptW_keep`, `fr_keep`, `FK.store`, `FK.keeps`, `slot_ns`, `e570W`, `p430W`, `p460W`, `e578W`, `p472W`
-/

import Rv64mc.Proof.Keccak.VerifyLayerW.RunC
import Rv64mc.Proof.Keccak.VerifyLayerT.PartsC

namespace Rv64mc.Proof.Keccak.VerifyLayerW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Spec.Keccak.VerifyLayer (ClaimAt)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript.SumcheckRoundPolyT (HdrV)
open Rv64mc.Proof.Keccak.VerifyLayerT
open Rv64mc.Model (KeccakShape)
open Rv64mc.Gen.Verifier.Keccak.VerifyLayer (Link tmpl d_c264_44b8aa4d_words)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- A register of the call's register file. -/
local macro "rg" : tactic => `(tactic| simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte])

/-- The static `&[None; 11]` the second `sumcheck` reads: between the heap's end and `NEXT`'s address, and its
    `33` words in the static data. -/
def StaticNones (env : Env) (L : Link) : Prop :=
  InStatic env (L.d_c264_44b8aa4d.hi + L.d_c264_44b8aa4d.lo) (Layouts.OptionE.byteSize * 11) ∧
    DataRef.InData env [(L.d_c264_44b8aa4d, d_c264_44b8aa4d_words)]

/-- The second `sumcheck`'s call, sealed: `CallS`'s, and the claim's limbs in `a2`, `a3`. -/
@[irreducible] def CallS2 (top T Ep : Word) (v : E) (M1 : MachineState) (r : Reg → Word) (M' : MachineState) :
    Prop :=
  r .x2 = top + 18446744073709550896#64 ∧ r .x10 = top + 18446744073709551056#64 ∧ r .x11 = T ∧ r .x15 = Ep ∧
    r .x16 = 11#64 ∧ r .x12 = (Model.limbs v).1 ∧ r .x13 = (Model.limbs v).2 ∧ M' = M1

/-- **The second `sumcheck`'s functional contract at its call**, sealed: from `CallS2`, the safety precondition as
    `VerifyLayerT.sc_sealed` proves it and `Sumcheck.PreS` from `hpre`. -/
theorem sc2W {env : Env} {p : Lprog (Op Reg) Reg} {j needS : Nat} {top T Ep : Word} {M1 : MachineState} {v : E}
    {tk : Model.TState} (hsc : Transcript.SumcheckW.FnT env p j needS) (hT1 : TranscriptAtT env M1 T)
    (hOt : OwnedT env M1 top T) (hnx1 : (env.next M1).toNat ≤ env.heapEnd.toNat)
    (hlim : env.stackLimit.toNat + 720 ≤ top.toNat) (htop : top.toNat ≤ 0xc0000000) (hal : top.toNat % 16 = 0)
    (hE : inWindow Ep (24 * 11) = true ∧ Ep.toNat % 8 = 0)
    (hpre : ∀ r : Reg → Word, r .x2 = top + 18446744073709550896#64 → r .x10 = top + 18446744073709551056#64 →
      r .x11 = T → r .x15 = Ep → r .x16 = 11#64 → r .x12 = (Model.limbs v).1 → r .x13 = (Model.limbs v).2 →
      Sumcheck.PreS env tk v (List.replicate 11 none) r M1) :
    HoldsT env p j needS (CallS2 top T Ep v M1)
      (fun regs m r' m' => Transcript.SumcheckT.PostT env regs m r' m' ∧
        ScQ env tk v (List.replicate 11 none) regs m r' m') Transcript.SumcheckT.Out (Stop := AbortStop) := by
  have hlay := env.layout
  have hsp : (top + 18446744073709551056#64).toNat = top.toNat - 560 := by tn
  have hsp' : (top + 18446744073709550896#64).toNat = top.toNat - 720 := by tn
  refine Isa.TContract.mono (scW hsc tk v (List.replicate 11 none))
    (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ => ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩)
    (fun _ _ _ _ _ _ _ h => h) (fun _ _ _ _ _ _ _ h => h)
  unfold CallS2 at hcp
  obtain ⟨e2, e10, e11, e15, e16, e12, e13, eM⟩ := hcp
  subst eM
  obtain ⟨a1, a2⟩ := slot_apart (n := 40) hOt hnx1 hlim (by omega)
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, scS.2 (hpre _ e2 e10 e11 e15 e16 e12 e13)⟩
  · rw [e11]; exact hT1
  · rw [e11, e2]; exact hOt.mono (by rw [hsp']; omega)
  · rw [e10]; exact Or.inr ⟨by omega, by omega⟩
  · rw [e10, hsp]; omega
  · rw [e10, e2]; exact ⟨Or.inr (by rw [hsp, hsp']; omega), by omega⟩
  · rw [e10, e11]; exact a1
  · rw [e10, e11]; exact a2
  · rw [e15, e16]; exact .inr hE

/-- **A point held in registers, kept** by a memory agreeing below `NEXT`, `NEXT` not lower. -/
theorem ptW_keep {env : Env} {M X : MachineState} {cap ptr len len' : Word} {pt : List E}
    (h : PtW env M cap ptr len pt) (hn : (env.next M).toNat ≤ (env.next X).toNat)
    (hk : ∀ b : Word, b.toNat < (env.next M).toNat → X.getMem b = M.getMem b) (hl : len' = len) :
    PtW env X cap ptr len' pt := by
  obtain ⟨n, hc, hle, hlt, hlen, hE, hL⟩ := h
  refine ⟨n, hc, hle, hlt, hl ▸ hlen, hE.keep fun b hb => hk b ?_, ?_⟩
  · unfold InRange at hb
    rcases hL with h0 | hL
    · have : pt.length = 0 := by omega
      simp only [List.length_map, this, Layouts.E.byteSize] at hb; omega
    · unfold Env.Live at hL; simp only [List.length_map, Layouts.E.byteSize] at hb; omega
  · rcases hL with h0 | hL
    · exact .inl h0
    · unfold Env.Live at hL ⊢; exact .inr (by omega)

/-- **A store at a frame word** keeps `NEXT`, every word below it and every word from `top` on. -/
theorem fr_keep {env : Env} {M : MachineState} {top c v : Word} (hc : 18446744073709550896 ≤ c.toNat)
    (hlim : env.stackLimit.toNat + 720 ≤ top.toNat) (hnx : (env.next M).toNat ≤ env.heapEnd.toNat) :
    env.next (M.setMem (top + c) v) = env.next M ∧
      ∀ b : Word, b.toNat < (env.next M).toNat ∨ top.toNat ≤ b.toNat →
        (M.setMem (top + c) v).getMem b = M.getMem b := by
  have hlay := env.layout
  refine ⟨next_setMem_frame hc hlim, fun b hb => MachineState.getMem_setMem_ne (Tactic.ne_of_toNat ?_)⟩
  have := c.isLt
  have := top.isLt
  have e : (top + c).toNat = top.toNat + c.toNat - 18446744073709551616 := by rw [BitVec.toNat_add]; omega
  omega

/-- The values after the second `sumcheck` (instruction 230): the rest `afterSc2` from `tk`, `mu` at `sp + 0x40`,
    `kappa` in `s3`, `s4`, the first point in `s10`, `s2`, `s1`, the second's (`local`, pointer `s6`) and its value
    at `sp + 0xb8`, `sp + 0xc0`. -/
def V460 (env : Env) (top : Word) (regs : Reg → Word) (M : MachineState) (t : Model.TState) (c : KeccakClaim)
    (R : Reg → Word) : Prop :=
  ∃ (mu point localPt : List E) (v : E) (tk : Model.TState),
    Rest env M (regs .x11) t (shOf regs) (regs .x14).toNat c (afterSc2 c mu point localPt v) tk ∧
    MuW env M (top + 18446744073709550960#64) mu ∧
    R .x19 = (Model.limbs (Model.sumRust mu)).1 ∧ R .x20 = (Model.limbs (Model.sumRust mu)).2 ∧
    PtW env M (R .x26) (R .x18) (R .x9) point ∧ point.length = c.point.length ∧
    EListAt M (R .x22) (localPt.map Model.limbs) ∧ env.Live M (R .x22) (16 * 11) ∧ localPt.length = 11 ∧
    M.getMem (top + 18446744073709551080#64) = (Model.limbs v).1 ∧
    M.getMem (top + 18446744073709551088#64) = (Model.limbs v).2

/-- The values at `next_scalars(3)` (instruction 236): `V460`'s with the first point's length at `sp` and the value
    at `sp + 0x18`, `sp + 0x10`. -/
def V472 (env : Env) (top : Word) (regs : Reg → Word) (M : MachineState) (t : Model.TState) (c : KeccakClaim)
    (R : Reg → Word) : Prop :=
  ∃ (mu point localPt : List E) (v : E) (tk : Model.TState),
    Rest env M (regs .x11) t (shOf regs) (regs .x14).toNat c (afterSc2 c mu point localPt v) tk ∧
    MuW env M (top + 18446744073709550960#64) mu ∧
    R .x19 = (Model.limbs (Model.sumRust mu)).1 ∧ R .x20 = (Model.limbs (Model.sumRust mu)).2 ∧
    PtW env M (R .x26) (R .x18) (M.getMem (top + 18446744073709550896#64)) point ∧ point.length = c.point.length ∧
    EListAt M (R .x22) (localPt.map Model.limbs) ∧ env.Live M (R .x22) (16 * 11) ∧ localPt.length = 11 ∧
    M.getMem (top + 18446744073709550920#64) = (Model.limbs v).1 ∧
    M.getMem (top + 18446744073709550912#64) = (Model.limbs v).2

/-- What every part from `eq_z` to the second grind carries: the rest `k` from `tk`, `mu` at `sp + 0x40`, `kappa` in
    `s3`, `s4`, the first point (capacity `s10`, pointer `s2`, its length at `sp`), the second `sumcheck`'s value at
    `sp + 0x18`, `sp + 0x10`, `t` (pointer `s11`, length `s8`, three elements, allocated). -/
def VCore (env : Env) (top : Word) (regs : Reg → Word) (M : MachineState) (t : Model.TState) (c : KeccakClaim)
    (R : Reg → Word) (k : Model.TM KeccakClaim) (mu point : List E) (v : E) (tv : List E) (tk : Model.TState) :
    Prop :=
  Rest env M (regs .x11) t (shOf regs) (regs .x14).toNat c k tk ∧
    MuW env M (top + 18446744073709550960#64) mu ∧
    R .x19 = (Model.limbs (Model.sumRust mu)).1 ∧ R .x20 = (Model.limbs (Model.sumRust mu)).2 ∧
    PtW env M (R .x26) (R .x18) (M.getMem (top + 18446744073709550896#64)) point ∧ point.length = c.point.length ∧
    M.getMem (top + 18446744073709550920#64) = (Model.limbs v).1 ∧
    M.getMem (top + 18446744073709550912#64) = (Model.limbs v).2 ∧
    EListAt M (R .x27) (tv.map Model.limbs) ∧ R .x24 = BitVec.ofNat 64 tv.length ∧ tv.length = 3 ∧
    env.Live M (R .x27) (16 * tv.length)

/-- The values at `eq_z` (instruction 245): `VCore`'s with the rest `afterT`, and `local`. -/
def V490 (env : Env) (top : Word) (regs : Reg → Word) (M : MachineState) (t : Model.TState) (c : KeccakClaim)
    (R : Reg → Word) : Prop :=
  ∃ (mu point lp : List E) (v : E) (tv : List E) (tk : Model.TState),
    VCore env top regs M t c R (afterT c mu point lp v tv) mu point v tv tk ∧
    EListAt M (R .x22) (lp.map Model.limbs) ∧ env.Live M (R .x22) (16 * 11) ∧ lp.length = 11

set_option rv_sym.heap true in
/-- **`Err` of the second `sumcheck` with values** (instruction 285): the run fails, and the result holds `Err`. -/
theorem e570W (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {t : Model.TState} {c : KeccakClaim}
    (hlim : env.stackLimit.toNat + 720 ≤ top.toNat) (hW : Windows env top m) (hC : Ctx env top regs m)
    (hret : RetKW env p i Q ret top rest regs m t c) :
    ∀ R M, ((R .x2 = top + 18446744073709550896#64 ∧ R .x23 = regs .x10 ∧ R .x8 = 18446744073709551615#64) ∧
      BaseM env ret top regs m M) ∧ (VL regs c).run t = none →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 570, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨hR, hB⟩, hnone⟩
  have hwS := hC.wS
  have haS := hC.aS
  have hlS := hwS.lt
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  rv_introT hR
  rv_symT hp stop [866] with [hlim]
  refine hret _ _ ⟨⟨rfl, base_out3 hB hC hlim, fun h => absurd ?_ h⟩, ?_⟩
  on_goal 2 => simp only [Spec.Keccak.VerifyLayer.Post, hnone, Layouts.ResultKeccakClaim.tagOffset, BitVec.add_zero]
  all_goals rw [tag_keep (k := 16) (tag_keep (k := 8) MachineState.getMem_setMem_eq (by omega) (by omega)
    (by omega)) (by omega) (by omega) (by omega)]

set_option rv_sym.heap true in
/-- **The second `sumcheck(value, 4, &[None; 11])` with values** (instructions 215 to 229) through `SumcheckW.FnT`,
    then the branch on its tag: `Err` (285) where the run fails, or `local`'s header in `s6`, `s5` and the rest
    `afterSc2` (230). -/
theorem p430W (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needC : Nat} (hnC : 720 + needC ≤ need)
    (hsc : Transcript.SumcheckW.FnT env p L.sumcheck.idx needC)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {t : Model.TState} {c : KeccakClaim}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hT : top.toNat ≤ (regs .x11).toNat)
    (hst : inWindow (L.d_c264_44b8aa4d.hi + L.d_c264_44b8aa4d.lo) (24 * 11) = true ∧
      (L.d_c264_44b8aa4d.hi + L.d_c264_44b8aa4d.lo).toNat % 8 = 0)
    (hzS : StaticNones env L) (hret : RetKW env p i Q ret top rest regs m t c)
    (hok : ∀ R M, G4 env ret top regs m R M ∧ V460 env top regs M t c R →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 460, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, G3 env ret top regs m R M ∧ V430 env top regs M t c R →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 430, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨h2, h23, h25, h27, hv, hB, hmu⟩, s, pt0, v0, t4, hrest, hMu, h19, h20, hPt, hPl, hv1, hv2⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hlim : env.stackLimit.toNat + 720 ≤ top.toNat := by omega
  have hlay := env.layout
  have hON : Sumcheck.OptionsAt M (L.d_c264_44b8aa4d.hi + L.d_c264_44b8aa4d.lo) (List.replicate 11 none) := by
    refine optionsAt_nones (hzS.2.words (List.mem_singleton_self _)) hs0 (by decide) (fun k hk => ?_) ?_
    · interval_cases k <;> rfl
    · have := hzS.1; unfold InStatic at this; simp only [Layouts.OptionE.byteSize] at this
      have := env.nextAddr.isLt; omega
  have hsc' := sc2W (M1 := M) (v := v0) (tk := t4) hsc hB.2.1 hB.2.2.1 hnM hlim hW.top_le hal
    hst fun r r2 r10 r11 r15 r16 r12 r13 =>
      ⟨r11 ▸ hrest.2, slot_sc r hB hlim hT r2 r10 r11, r12, r13, ⟨by rw [r16]; rfl, r15 ▸ hON⟩, .inr (r15 ▸ hzS.1)⟩
  have hR := And.intro h2 (And.intro h23 (And.intro h25 h27))
  rv_introT hR
  have hX := PLift.up (And.intro hv (And.intro hmu (And.intro hrest (And.intro hMu (And.intro h19 (And.intro h20
    (And.intro hPt hPl)))))))
  clear hv hmu hrest hMu h19 h20 hPt hPl hst hON
  rv_symT hp stop [570, 460] with [hL, hlim] using [hsc']
  · unfold CallS2
    refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_, rfl⟩
    · rg; simpa only [BitVec.add_assoc, BitVec.reduceAdd] using hv1
    · rg; simpa only [BitVec.add_assoc, BitVec.reduceAdd] using hv2
  all_goals
    obtain ⟨hv, hmu, hrest, hMu, h19, h20, hPt, hPl⟩ := hX.down
    have hT1 : TranscriptAtT env m1 (regs .x11) :=
      ⟨⟨hret1_16, hret1_17, hret1_18, hret1_19⟩, hret1_20, hret1_21, hret1_22, hret1_23, hret1_24⟩
    have hso : ∀ r a, Transcript.SumcheckT.Out r M a → r .x10 = top + 18446744073709551056#64 →
        r .x11 = regs .x11 → ((top.toNat - 560 ≤ a.toNat ∧ a.toNat < top.toNat - 560 + 40) ∧
          (top.toNat - 720 ≤ a.toNat ∧ a.toNat + 104 < top.toNat)) ∨
          InRange (regs .x11) Layouts.Sponge.byteSize a ∨
            a = regs .x11 + BitVec.ofNat 64 Layouts.Transcript.stream_offset := fun r a ha h10 h11 => by
      unfold Transcript.SumcheckT.Out NextScalar.Out at ha
      rw [h10, h11] at ha
      rcases ha with h | h | h
      · exact .inl (slot_in (by decide) (by decide) (by decide) (by omega) h)
      · exact .inr (.inl h)
      · exact .inr (.inr h)
    obtain ⟨hB1, rd⟩ := base_call hB hC hlim hret1_14 hret1_32 hret1_15 (fun a ha => by
      rcases hso _ a ha (by rg) (by rg) with h | h | h
      · exact .inl h.2
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr h))) keep1_1 hT1.1
    have hnx : (env.next m).toNat ≤ env.heapEnd.toNat := le_trans hn0 hnM
    have hh := heap_call hret1_14 hnM hlim fun a ha => by
      rcases hso _ a ha (by rg) (by rg) with h | h | h
      · exact h.2.1
      · have := tr_out_ge hC.tO hT (.inl h); omega
      · have := tr_out_ge hC.tO hT (.inr h); omega
    have hmu1 : MuV env top m1 := by
      refine vec_rd' (k := 656) (c := 18446744073709550960#64) hmu (by decide) (by decide) (by omega)
        hret1_14.1 rd ?_
      intro a h1 h2 h
      have q1 : top.toNat - 720 ≤ a.toNat := Nat.le_trans (Nat.sub_le_sub_left (by decide) _) h1
      have q2 : a.toNat < top.toNat := by omega
      rcases hso _ a h (by rg) (by rg) with h | h | h
      · omega
      · exact frame_not_tr hC.tO hlim hnx q1 q2 (.inl h)
      · exact frame_not_tr hC.tO hlim hnx q1 q2 (.inr h)
    have hMu1 := muW_keep hMu (by tn) hh.1 fun b hb => by
      rcases hb with hb | hb
      · exact hh.2 b hb
      · have : (top + 18446744073709550960#64).toNat = top.toNat - 656 := by tn
        refine rd b (by omega) fun h => ?_
        rcases hso _ b h (by rg) (by rg) with h | h | h
        · omega
        · exact frame_not_tr hC.tO hlim hnx (by omega) (by omega) (.inl h)
        · exact frame_not_tr hC.tO hlim hnx (by omega) (by omega) (.inr h)
    have hPt1 := ptW_keep hPt hh.1 hh.2 rfl
    have hq := hret1_31
    rw [scQ] at hq
    simp only [Sumcheck.Post, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, BitVec.toNat_ofNat,
      Layouts.VecEE.f0, Layouts.VecEE.f1, Layouts.ResultVecEE.tagOffset, Layouts.ResultVecEE.Err.tag] at hq
  all_goals
    rcases hr : (Model.TM.sumcheck v0 4 (List.replicate 11 none)).run t4 with _ | ⟨⟨pt, v⟩, t5⟩ <;>
      rw [hr] at hq
  · exact e570W env p i L hp hlim hW hC hret _ _ ⟨⟨⟨rfl, rfl, rfl⟩, hB1⟩, hrest.1.trans (run_sc2_none hr)⟩
  · obtain ⟨⟨ptr, cap, hv, -⟩, -, -⟩ := hq
    have h1 := hv.cap_eq
    have h2 := hv.cap_lt
    rw [Runtime.VecHdrT.vecCap_eq] at h1
    simp only [BitVec.add_zero] at h1
    rw [h1] at hc
    have := congrArg BitVec.toNat hc
    simp only [BitVec.toNat_ofNat] at this
    omega
  · exact absurd (by simpa only [BitVec.add_zero] using hq) hc
  · obtain ⟨⟨ptr, cap, hvl, hfr⟩, hval, hT5⟩ := hq
    have hl11 : pt.length = 11 := by simpa using sumcheck_length _ _ _ _ _ _ hr
    have hn1 := hret1_14.1
    obtain ⟨hV, hlen⟩ := hret1_30 hc
    have hv' := Transcript.SumcheckT.hdrV_at 18446744073709551056#64 hV
    simp only [BitVec.reduceAdd] at hv'
    simp only [Runtime.VecHdrT.vecLen_eq, BitVec.add_assoc, BitVec.reduceAdd] at hlen
    have e2 := hvl.ptr_eq
    rw [Runtime.VecHdrT.vecPtr_eq] at e2
    simp only [BitVec.add_zero, BitVec.add_assoc, BitVec.reduceAdd] at e2
    have hcap := hvl.len_le
    simp only [List.length_map, hl11] at hcap
    refine hok _ _ ⟨⟨rfl, rfl, rfl, rfl, ⟨hv.1.mono hn1, hv.2.1, hv.2.2⟩,
      Runtime.DropSliceT.BufT.of_le hv'.1 hv'.2.2, hlen, rfl, hB1, hmu1⟩, _, pt0, pt, v, t5,
      ⟨hrest.1.trans (run_sc2_some hr), hT5⟩, hMu1, h19, h20, hPt1, hPl, ?_, ?_, hl11, ?_, ?_⟩
    · simp only [Tactic.rf]; rw [e2]; exact hvl.elems
    · simp only [Tactic.rf]; rw [e2]
      rcases hfr with h0 | hf
      · omega
      · unfold Env.Fresh at hf; unfold Env.Live; simp only [Layouts.E.byteSize] at hf; omega
    · unfold EAt at hval
      simp only [Layouts.E.c0, Layouts.E.c1, BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_zero] at hval
      exact hval.1
    · unfold EAt at hval
      simp only [Layouts.E.c0, Layouts.E.c1, BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_zero] at hval
      exact hval.2

/-- What frame stores keep: `NEXT`, every word below it, from `top` on, and the frame words of `K`. -/
def FK (env : Env) (top : Word) (K : Nat → Prop) (M M' : MachineState) : Prop :=
  env.next M' = env.next M ∧
    ∀ b : Word, b.toNat < (env.next M).toNat ∨ top.toNat ≤ b.toNat ∨ K b.toNat → M'.getMem b = M.getMem b

theorem FK.refl {env : Env} {top : Word} {K : Nat → Prop} {M : MachineState} : FK env top K M M :=
  ⟨rfl, fun _ _ => rfl⟩

/-- **`FK` after one more store** at a frame word `top + c` outside `K`. -/
theorem FK.store {env : Env} {top c v : Word} {K : Nat → Prop} {M M' : MachineState} (h : FK env top K M M')
    (hc : 18446744073709550896 ≤ c.toNat) (hlim : env.stackLimit.toNat + 720 ≤ top.toNat)
    (hnx : (env.next M).toNat ≤ env.heapEnd.toNat) (hK : ¬ K (top.toNat + c.toNat - 18446744073709551616)) :
    FK env top K M (M'.setMem (top + c) v) := by
  have hlay := env.layout
  have e : (top + c).toNat = top.toNat + c.toNat - 18446744073709551616 := by
    have := c.isLt; have := top.isLt; rw [BitVec.toNat_add]; omega
  refine ⟨(next_setMem_frame hc hlim).trans h.1, fun b hb => ?_⟩
  rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat ?_)]
  · exact h.2 b hb
  · rw [e]
    rcases hb with hb | hb | hb
    · have := c.isLt; omega
    · have := c.isLt; omega
    · exact fun h' => hK (h' ▸ hb)

/-- `mu`'s header words, the frame words `FK` keeps for it. -/
abbrev KMu (top : Word) (b : Nat) : Prop := top.toNat - 656 ≤ b ∧ b < top.toNat - 632

/-- **The values `FK` keeps**: the transcript, `mu`, an `E` list in the heap, a point. -/
theorem FK.keeps {env : Env} {ret top : Word} {regs : Reg → Word} {m M M' : MachineState} {tk : Model.TState}
    {mu : List E} (h : FK env top (KMu top) M M') (hB : BaseM env ret top regs m M) (hC : Ctx env top regs m)
    (hT : top.toNat ≤ (regs .x11).toNat) (hlim : env.stackLimit.toNat + 720 ≤ top.toNat)
    (hTk : TranscriptAt env M (regs .x11) tk) (hMu : MuW env M (top + 18446744073709550960#64) mu) :
    TranscriptAt env M' (regs .x11) tk ∧ MuW env M' (top + 18446744073709550960#64) mu ∧
      (∀ b : Word, b.toNat < (env.next M).toNat → M'.getMem b = M.getMem b) ∧
      (env.next M).toNat ≤ (env.next M').toNat := by
  have hn : (env.next M).toNat ≤ (env.next M').toNat := by rw [h.1]
  refine ⟨tr_keep hTk hC.tO.1.2 hT (proofSafe_of_owned hB.2.2.1) hn fun b hb => h.2 b (by omega),
    muW_keep hMu (by tn) hn fun b hb => h.2 b ?_, fun b hb => h.2 b (.inl hb), hn⟩
  have : (top + 18446744073709550960#64).toNat = top.toNat - 656 := by tn
  rcases hb with hb | hb
  · exact .inl hb
  · exact .inr (.inr ⟨by omega, by omega⟩)

set_option rv_sym.heap true in
/-- **The point's length and the value into the frame with values** (instructions 230 to 235). -/
theorem p460W (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {t : Model.TState} {c : KeccakClaim}
    (hlim : env.stackLimit.toNat + 720 ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hT : top.toNat ≤ (regs .x11).toNat)
    (hok : ∀ R M, G4b env ret top regs m R M ∧ V472 env top regs M t c R →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 472, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, G4 env ret top regs m R M ∧ V460 env top regs M t c R →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 460, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨h2, h23, h25, h27, hv, hl, h21, h8, hB, hmu⟩, mu, pt, lp, v, tk, hrest, hMu, h19, h20, hPt, hPl,
    hE, hLv, hl11, hv1, hv2⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hnx : (env.next m).toNat ≤ env.heapEnd.toNat := le_trans hn0 hnM
  rw [h21] at hl
  have hF : FK env top (KMu top) M (((M.setMem (top + 18446744073709550896#64) (R .x9)).setMem
      (top + 18446744073709550920#64) (M.getMem (top + 18446744073709551080#64))).setMem
      (top + 18446744073709550912#64) (M.getMem (top + 18446744073709551088#64))) :=
    ((FK.refl.store (by decide) hlim hnM (by unfold KMu; rw [BitVec.toNat_ofNat]; omega)).store (by decide) hlim
      hnM (by unfold KMu; rw [BitVec.toNat_ofNat]; omega)).store (by decide) hlim hnM
      (by unfold KMu; rw [BitVec.toNat_ofNat]; omega)
  have hK := hF.keeps hB hC hT hlim hrest.2 hMu
  have hR := And.intro h2 (And.intro h23 (And.intro h25 (And.intro h27 (And.intro h21 h8))))
  rv_introT hR
  have hX := PLift.up (And.intro hB (And.intro hv (And.intro hl (And.intro hmu (And.intro hF (And.intro hK
    (And.intro hrest (And.intro hPt (And.intro hE (And.intro hLv (And.intro hv1 (And.intro hv2
    (And.intro h19 h20)))))))))))))
  clear hB hv hl hmu hF hK hrest hPt hE hLv hv1 hv2 h19 h20
  rv_symT hp stop [472] with [hlim]
  obtain ⟨hB, hv, hl, hmu, hF, ⟨hT1, hMu1, hk1, hn1⟩, hrest, hPt, hE, hLv, hv1, hv2, h19, h20⟩ := hX.down
  refine hok _ _ ⟨⟨rfl, rfl, rfl, rfl, ?_, ?_, rfl, rfl, ?_, ?_⟩, mu, pt, lp, v, tk, ⟨hrest.1, hT1⟩, hMu1, h19, h20,
    ptW_keep hPt hn1 hk1 ?_, hPl, hE.keep fun b hb => hk1 b ?_, ?_, hl11, ?_, ?_⟩
  · simp (disch := decide) only [Transcript.getMem_setMem_off, MachineState.getMem_setMem_eq]
    exact ⟨hv.1.mono (by simp (disch := first | exact hlim | decide) only [next_setMem_frame]; exact le_refl _),
      hv.2.1, hv.2.2⟩
  · refine hl.mono ?_
    simp (disch := first | exact hlim | decide) only [next_setMem_frame]
    exact le_refl _
  · exact base_slot' (base_slot' (base_slot' hB hC.tO hlim hnx (by tn) (by tn)) hC.tO hlim hnx (by tn) (by tn))
      hC.tO hlim hnx (by tn) (by tn)
  · exact vec_keep3 hmu (by simp (disch := first | exact hlim | decide) only [next_setMem_frame]; exact le_refl _)
      (by simp (disch := decide) only [Transcript.getMem_setMem_off])
      (by simp (disch := decide) only [BitVec.add_assoc, BitVec.reduceAdd, Transcript.getMem_setMem_off])
      (by simp (disch := decide) only [BitVec.add_assoc, BitVec.reduceAdd, Transcript.getMem_setMem_off])
  · simp (disch := decide) only [Transcript.getMem_setMem_off, MachineState.getMem_setMem_eq]
  · unfold InRange at hb; unfold Env.Live at hLv
    simp only [List.length_map, hl11, Layouts.E.byteSize] at hb; omega
  · unfold Env.Live at hLv ⊢; rw [hF.1]; exact hLv
  · simp (disch := decide) only [Transcript.getMem_setMem_off, MachineState.getMem_setMem_eq]; exact hv1
  · simp (disch := decide) only [MachineState.getMem_setMem_eq]; exact hv2

set_option rv_sym.heap true in
/-- **`Err` of `next_scalars(3)` with values** (instruction 289): the run fails, and the result holds `Err`. -/
theorem e578W (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {t : Model.TState} {c : KeccakClaim}
    (hlim : env.stackLimit.toNat + 720 ≤ top.toNat) (hW : Windows env top m) (hC : Ctx env top regs m)
    (hret : RetKW env p i Q ret top rest regs m t c) :
    ∀ R M, ((R .x2 = top + 18446744073709550896#64 ∧ R .x23 = regs .x10) ∧ BaseM env ret top regs m M) ∧
      (VL regs c).run t = none →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 578, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨hR, hB⟩, hnone⟩
  have hwS := hC.wS
  have haS := hC.aS
  have hlS := hwS.lt
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  rv_introT hR
  rv_symT hp stop [866] with [hlim]
  refine hret _ _ ⟨⟨rfl, base_out3 hB hC hlim, fun h => absurd ?_ h⟩, ?_⟩
  on_goal 2 => simp only [Spec.Keccak.VerifyLayer.Post, hnone, Layouts.ResultKeccakClaim.tagOffset, BitVec.add_zero]
  all_goals rw [tag_keep (k := 16) (tag_keep (k := 8) MachineState.getMem_setMem_eq (by omega) (by omega)
    (by omega)) (by omega) (by omega) (by omega)]

/-- **`next_scalars(3)`'s slot** (`sp + 0xa0`, `24` bytes) and the transcript as `SlotArgs` places them. -/
theorem slot_ns {env : Env} {ret top : Word} {regs : Reg → Word} {m M : MachineState} (r : Reg → Word)
    (hB : BaseM env ret top regs m M) (hlim : env.stackLimit.toNat + 720 ≤ top.toNat)
    (hT : top.toNat ≤ (regs .x11).toNat) (r2 : r .x2 = top + 18446744073709550896#64)
    (r10 : r .x10 = top + 18446744073709551056#64) (r11 : r .x11 = regs .x11) :
    NextScalar.SlotArgs env Layouts.ResultVecE.byteSize r M := by
  have hlay := env.layout
  have hnx := hB.1.1.2.1
  have hO := hB.2.2.1
  have hq := proofSafe_of_owned hO
  have h1 := hO.1.2
  have e2 : (top + 18446744073709550896#64).toNat = top.toNat - 720 := by tn
  have e10 : (top + 18446744073709551056#64).toNat = top.toNat - 560 := by tn
  unfold NextScalar.SlotArgs InFrame Apart
  rw [r2, r10, r11]
  simp only [Layouts.ResultVecE.byteSize, Layouts.Transcript.byteSize, Layouts.Proof.byteSize] at h1 ⊢
  refine ⟨⟨by omega, h1⟩, ⟨by omega, by omega⟩, proofSafe_sp hq (by omega), .inl (by omega), ?_⟩
  unfold ProofSafe at hq
  rcases hq with hq | hq
  · unfold Env.Live at hq; simp only [Layouts.Proof.byteSize] at hq; exact .inr (by omega)
  · exact .inl (by omega)

set_option rv_sym.heap true in
/-- **`t = next_scalars(3)` with values** (instruction 240) through its total and first contracts combined, then
    the branch on its tag: `Err` (289) where the run fails, or `t`'s header in `s11`, `s8` and the rest `afterT`
    (245). -/
theorem p472W (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needN : Nat} (hnN : 720 + needN ≤ need)
    (hns : Transcript.NextScalarsT.specT env p L.nextScalars.idx needN)
    (hnsP : NextScalars.spec env p L.nextScalars.idx needN)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {t : Model.TState} {c : KeccakClaim}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hT : top.toNat ≤ (regs .x11).toNat) (hret : RetKW env p i Q ret top rest regs m t c)
    (hok : ∀ R M, G5 env ret top regs m R M ∧ V490 env top regs M t c R →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 490, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, G4b env ret top regs m R M ∧ V472 env top regs M t c R →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 472, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨h2, h23, h25, h9, hv, hl, h21, h8, hB, hmu⟩, mu, pt, lp, v, tk, hrest, hMu, h19, h20, hPt, hPl,
    hE, hLv, hl11, hv1, hv2⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hlim : env.stackLimit.toNat + 720 ≤ top.toNat := by omega
  have hn := hns.of_holds_out (hnsP tk)
  have hTk := hrest.2
  have hSl := fun (r : Reg → Word) (r2 : r .x2 = top + 18446744073709550896#64)
      (r10 : r .x10 = top + 18446744073709551056#64) (r11 : r .x11 = regs .x11) => slot_ns r hB hlim hT r2 r10 r11
  rw [h21] at hl
  have hR := And.intro h2 (And.intro h23 (And.intro h25 (And.intro h9 (And.intro h21 h8))))
  rv_introT hR
  have hX := PLift.up (And.intro hv (And.intro hl (And.intro hmu (And.intro hrest (And.intro hMu (And.intro hPt
    (And.intro hE (And.intro hLv (And.intro hv1 (And.intro hv2 (And.intro h19 h20)))))))))))
  clear hv hl hmu hrest hMu hPt hE hLv hv1 hv2 h19 h20
  rv_symT hp stop [578, 490] with [hL, hlim] using [hn]
  · exact hB.2.1.1.2.2.2
  all_goals
    obtain ⟨hv, hl, hmu, hrest, hMu, hPt, hE, hLv, hv1, hv2, h19, h20⟩ := hX.down
    obtain ⟨hB1, rd⟩ := base_call hB hC hlim hret1_14 hret1_32 hret1_15 (fun a ha => by
      simp only [NextScalar.Out, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, InRange,
        Layouts.ResultVecE.byteSize] at ha
      have e : (top + 18446744073709551056#64).toNat = top.toNat - 560 := by tn
      rcases ha with h | h | h
      · rw [e] at h; exact .inl ⟨by omega, by omega⟩
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr h))) keep1_1 ⟨hret1_16, hret1_17, hret1_18, hret1_19⟩
    rw [show (3#64).toNat = 3 from rfl] at hret1_31
  · have hnone : (Model.TM.nextScalars 3).run tk = none := by
      rcases hr : (Model.TM.nextScalars 3).run tk with _ | ⟨xs, t1⟩
      · rfl
      · rw [hr] at hret1_31
        obtain ⟨⟨ptr, cap, hv, -⟩, -⟩ := hret1_31
        have hcap := hv.cap_eq
        rw [Runtime.VecHdrT.vecCap_eq, hc] at hcap
        have := hv.cap_lt
        have := congrArg BitVec.toNat hcap
        simp at this; omega
    exact e578W env p i L hp hlim hW hC hret _ _ ⟨⟨⟨rfl, rfl⟩, hB1⟩, hrest.1.trans (run_ns_none hnone)⟩
  · have hv' := Transcript.SumcheckT.hdrV_at 18446744073709551056#64 (hret1_30 hc)
    simp only [BitVec.reduceAdd] at hv'
    rcases hr : (Model.TM.nextScalars 3).run tk with _ | ⟨tv, t6⟩
    · rw [hr] at hret1_31
      simp only [Layouts.ResultVecE.tagOffset, Layouts.ResultVecE.Err.tag, BitVec.add_zero] at hret1_31
      exact absurd hret1_31 hc
    rw [hr] at hret1_31
    obtain ⟨⟨ptr, cap, hvA, hfrA⟩, hT6⟩ := hret1_31
    have hp8 := hvA.ptr_eq
    have hl8 := hvA.len_eq
    rw [Runtime.VecHdrT.vecPtr_eq, BitVec.add_assoc] at hp8
    rw [Runtime.VecHdrT.vecLen_eq, BitVec.add_assoc] at hl8
    simp only [BitVec.reduceAdd] at hp8 hl8
    have hn1 := hret1_14.1
    have hO : OwnedT env M top (regs .x11) := hB.2.2.1
    have hh := heap_call hret1_14 hnM hlim fun a ha => by
      simp only [NextScalar.Out, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, InRange,
        Layouts.ResultVecE.byteSize] at ha
      have e : (top + 18446744073709551056#64).toNat = top.toNat - 560 := by tn
      rcases ha with h | h | h
      · rw [e] at h; omega
      · have := tr_out_ge hC.tO hT (.inl h); omega
      · have := tr_out_ge hC.tO hT (.inr h); omega
    have hfr : ∀ a : Word, top.toNat - 720 ≤ a.toNat → a.toNat + 104 < top.toNat → a.toNat < top.toNat - 560 →
        MachineState.getMem m1 a = M.getMem a := fun a h1 h2 h3 =>
      rd a h1 (ns_frame_out (by rg) (by rg) hO hnM hlim h1 h2 (.inl h3))
    have hMu1 := muW_keep hMu (by tn) hh.1 fun b hb => by
      rcases hb with hb | hb
      · exact hh.2 b hb
      · have : (top + 18446744073709550960#64).toNat = top.toNat - 656 := by tn
        exact hfr b (by omega) (by omega) (by omega)
    have h3 := Model.Returns.nextScalars 3 tk tv t6 hr
    refine hok _ _ ⟨⟨rfl, rfl, rfl, rfl, ?_, hl.mono hn1, rfl, Runtime.DropSliceT.BufT.of_le hv'.1 hv'.2.2, hB1,
      ?_⟩, mu, pt, lp, v, tv, t6, ⟨⟨hrest.1.trans (run_ns_some hr), hT6⟩, hMu1, h19, h20,
      ptW_keep hPt hh.1 hh.2 (hfr (top + 18446744073709550896#64) (by tn) (by tn) (by tn)), hPl, ?_, ?_, ?_, ?_,
      h3, ?_⟩, hE.keep fun b hb => hh.2 b ?_, Nat.le_trans ?_ hh.1, hl11⟩
    · rw [hfr (top + 18446744073709550896#64) (by tn) (by tn) (by tn)]; exact ⟨hv.1.mono hn1, hv.2.1, hv.2.2⟩
    · exact vec_keep_call 656 hmu hn1 (by decide) (by decide) (by decide) (by omega) rd
        (ns_vec_out (T := regs .x11) (by rg) (by rg) hO hnM hlim (by decide) (.inl (by decide)))
    · rw [hfr (top + 18446744073709550920#64) (by tn) (by tn) (by tn)]; exact hv1
    · rw [hfr (top + 18446744073709550912#64) (by tn) (by tn) (by tn)]; exact hv2
    · simp only [Tactic.rf]; rw [hp8]; exact hvA.elems
    · simp only [Tactic.rf]; rw [hl8, List.length_map]
    · simp only [Tactic.rf]; rw [hp8]
      have hcap := hvA.len_le
      simp only [List.length_map, h3] at hcap
      rcases hfrA with h0 | hf
      · omega
      · unfold Env.Fresh at hf; unfold Env.Live; simp only [Layouts.E.byteSize] at hf; rw [h3]; omega
    · unfold InRange at hb; unfold Env.Live at hLv
      simp only [List.length_map, hl11, Layouts.E.byteSize] at hb; omega
    · exact hLv

end Rv64mc.Proof.Keccak.VerifyLayerW

/-- info: 'Rv64mc.Proof.Keccak.VerifyLayerW.p430W' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyLayerW.p430W

/-- info: 'Rv64mc.Proof.Keccak.VerifyLayerW.sc2W' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyLayerW.sc2W

/-- info: 'Rv64mc.Proof.Keccak.VerifyLayerW.ptW_keep' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyLayerW.ptW_keep

/-- info: 'Rv64mc.Proof.Keccak.VerifyLayerW.fr_keep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyLayerW.fr_keep

/-- info: 'Rv64mc.Proof.Keccak.VerifyLayerW.e570W' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyLayerW.e570W

/-- info: 'Rv64mc.Proof.Keccak.VerifyLayerW.FK.refl' does not depend on any axioms -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyLayerW.FK.refl

/-- info: 'Rv64mc.Proof.Keccak.VerifyLayerW.FK.store' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyLayerW.FK.store

/-- info: 'Rv64mc.Proof.Keccak.VerifyLayerW.FK.keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyLayerW.FK.keeps

/-- info: 'Rv64mc.Proof.Keccak.VerifyLayerW.p460W' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyLayerW.p460W

/-- info: 'Rv64mc.Proof.Keccak.VerifyLayerW.e578W' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyLayerW.e578W

/-- info: 'Rv64mc.Proof.Keccak.VerifyLayerW.slot_ns' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyLayerW.slot_ns

/-- info: 'Rv64mc.Proof.Keccak.VerifyLayerW.p472W' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyLayerW.p472W
