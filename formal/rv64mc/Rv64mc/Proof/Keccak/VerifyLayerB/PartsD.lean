/-
  Rv64mc.Proof.Keccak.VerifyLayerB.PartsD

  The last parts of `keccak::verify_layer`'s no-abort proof (`VerifyLayerB`), `VerifyLayerT.PartsD`'s with the stop
  `False` and the callees' second contracts, from the second grind (instruction 348, `G6B`) to the return. Each
  invariant is `VerifyLayerT`'s with `NEXT` within the running bound (`cI n`, then `cJ n` after the weights'
  `from_iter`), the frame words the return reads (`LWD`: the point's length `n` at `sp`, `mu`'s `16`, `eq_z`'s `64`,
  `eq_lane`'s `32`, all among `GW`'s words), `t`'s length `3` and, past the sample, no ground challenge waiting. Past
  `linear_transpose` the result's lengths `16` (`mu`) and `1600` (`weights`) are carried, and the return gets
  `PostX`. The aborts refuted: `t[0..2]`'s bounds checks (`t` of `3` elements); the callees' preconditions with no
  abort: `grind_check`'s ground tag, `try_from_fn`'s `25 ≤ 32`, the weights' `from_iter`'s range and `eq_z`'s `64`,
  `linear_transpose`'s `1600`, each `Fits` from the running bound.

  ## Main definitions

  * `LWD`, `G6D`, `GD7D`, `G8D`, `G9D`, `G10D`, `G11D`, `LtPreD`

  ## Main results

  * `ltSafeD`, `p696B`, `p704B`, `e718B`, `p724B`, `p732B`, `p752B`, `p772B`, `p782B`, `p802B`, `p814B`, `p834B`,
    `p842B`, `p846B`, `partsDB`
-/

import Rv64mc.Proof.Keccak.VerifyLayerB.Defs

namespace Rv64mc.Proof.Keccak.VerifyLayerB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript.TranscriptOkB (StreamPlaced)
open Rv64mc.Proof.Transcript.SumcheckRoundPolyT (HdrV)
open Rv64mc.Proof.Keccak.VerifyLayerT (Ctx BaseM ClaimT G6 G8 G9 G10 G11 GD7 GW g6_keep g8_keep gw_tr gc_out smp_out
  base_none base_call base_out sponge_keep gw_frame gw_tff tff_out el_slice vec_store1 svo base_slot' gw_store
  next_setMem_frame t_words oS_at lt_out frame_not_S st2 fin3 out3_keep vec_slice base_out3)
open Rv64mc.Gen.Verifier.Keccak.VerifyLayer (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- The frame words the return reads: the point's length (`sp`), `mu`'s (`sp + 0x50`), `eq_z`'s (`sp + 0x80`) and
    `eq_lane`'s (`sp + 0x98`). -/
def LWD (top : Word) (regs : Reg → Word) (m M : MachineState) : Prop :=
  (M.getMem (top + 18446744073709550896#64)).toNat = nP regs m ∧
    (M.getMem (top + 18446744073709550976#64)).toNat = 16 ∧ (M.getMem (top + 18446744073709551024#64)).toNat = 64 ∧
    (M.getMem (top + 18446744073709551048#64)).toNat = 32

/-- `LWD` kept by a memory reading `GW`'s words as before. -/
theorem lwd_keep_pd {top : Word} {regs : Reg → Word} {m M X : MachineState} (h : LWD top regs m M)
    (hw : ∀ a, GW top a → X.getMem a = M.getMem a) (htop : 720 ≤ top.toNat) : LWD top regs m X := by
  have e0 : (top + 18446744073709550896#64).toNat = top.toNat - 720 := by tn
  have e1 : (top + 18446744073709550976#64).toNat = top.toNat - 640 := by tn
  have e2 : (top + 18446744073709551024#64).toNat = top.toNat - 592 := by tn
  have e3 : (top + 18446744073709551048#64).toNat = top.toNat - 568 := by tn
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hw _ (by unfold GW; omega)]; exact h.1
  · rw [hw _ (by unfold GW; omega)]; exact h.2.1
  · rw [hw _ (by unfold GW; omega)]; exact h.2.2.1
  · rw [hw _ (by unfold GW; omega)]; exact h.2.2.2

/-- `G6`, `NEXT` at most `c` above the entry's, `LWD`, `t`'s length `3`. -/
def G6D (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (c : Nat) (R : Reg → Word)
    (M : MachineState) : Prop :=
  G6 env ret top regs m R M ∧ (env.next M).toNat ≤ (env.next m).toNat + c ∧ LWD top regs m M ∧ (R .x24).toNat = 3

/-- The transcript is not written by a callee writing only words of the frame. -/
theorem tag_out_pd {env : Env} {ret top : Word} {regs : Reg → Word} {m M : MachineState} {out' : Word → Prop}
    (hC : Ctx env top regs m) (hB : BaseM env ret top regs m M) (hlim : env.stackLimit.toNat + 720 ≤ top.toNat)
    (h : ∀ a, out' a → top.toNat - 720 ≤ a.toNat ∧ a.toNat < top.toNat) : ¬ out' (regs .x11) := fun ho => by
  have hlay := env.layout
  have hnx := le_trans hB.1.1.1 hB.1.1.2.1
  have h1 := hC.tO.1.1
  have := h _ ho
  simp only [Layouts.Transcript.byteSize] at h1
  omega

set_option rv_sym.heap true in
/-- `grinding_bits(2)` (`VerifyLayerT.p696`), `NEXT` kept. -/
theorem p696B (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needB : Nat} (hnB : 720 + needB ≤ need) (hgb : GbW env p L.grindingBits.idx needB)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) {c : Nat}
    (hok : ∀ R M, G6D env ret top regs m c R M ∧ M.getMem (regs .x11) = 0#64 →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 704, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, G6D env ret top regs m c R M ∧ M.getMem (regs .x11) = 0#64 →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 696, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨hG, hN, hLW, h24⟩, hg⟩
  have hB := hG.2.2.2.2.2.1
  have hR : R .x2 = top + 18446744073709550896#64 ∧ R .x23 = regs .x10 ∧ R .x25 = regs .x11 :=
    ⟨hG.1, hG.2.1, hG.2.2.1⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  rv_introT hR
  have hlim : env.stackLimit.toNat + 720 ≤ top.toNat := by omega
  have htop : 720 ≤ top.toNat := by omega
  have hX := PLift.up (And.intro hG (And.intro hLW (And.intro h24 hg)))
  clear hG hB hLW h24 hg
  rv_symT hp stop [704] with [hL, hlim] using [hgb]
  obtain ⟨hG, hLW, h24, hg⟩ := hX.down
  have hB := hG.2.2.2.2.2.1
  obtain ⟨hB1, rd⟩ := base_none hB hC hlim hret1_14 hret1_18 hret1_15 keep1_1 keep1_2
  have hw : ∀ a, GW top a → m1.getMem a = M.getMem a := fun a ha => rd a (by unfold GW at ha; omega)
  exact hok _ _ ⟨⟨g6_keep hG hB1 hret1_14.1 hw htop ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, by omega,
    lwd_keep_pd hLW hw htop, h24⟩, (keep1_2 _ (tag_lt hC hB htop)).trans hg⟩

set_option rv_sym.heap true in
/-- `grind_check` with no abort (`VerifyLayerT.p704`): no ground challenge waiting, the stream `Placed`; then its
    `Err` (718) or the sample (724). -/
theorem p704B (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needG : Nat} (hnG : 720 + needG ≤ need) (hgc : GcW env p L.grindCheck.idx needG)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hCB : CtxB env regs m) {c : Nat}
    (herr : ∀ R M, (R .x2 = top + 18446744073709550896#64 ∧ R .x23 = regs .x10) ∧ BaseM env ret top regs m M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 718, ret, top⟩ :: rest, R, M⟩)
    (hok : ∀ R M, G6D env ret top regs m c R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 724, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, G6D env ret top regs m c R M ∧ M.getMem (regs .x11) = 0#64 →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 704, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨hG, hN, hLW, h24⟩, hg⟩
  have hB := hG.2.2.2.2.2.1
  have hR : R .x2 = top + 18446744073709550896#64 ∧ R .x23 = regs .x10 ∧ R .x25 = regs .x11 :=
    ⟨hG.1, hG.2.1, hG.2.2.1⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  rv_introT hR
  have hlim : env.stackLimit.toNat + 720 ≤ top.toNat := by omega
  have htop : 720 ≤ top.toNat := by omega
  have hsp := sp_at hCB hC hB hlim
  have hX := PLift.up (And.intro hG (And.intro hLW h24))
  clear hG hLW h24
  rv_symT hp stop [718, 724] with [hL, hlim] using [hgc]
  · exact hB.2.1.1.2.2.2
  all_goals
    obtain ⟨hG, hLW, h24⟩ := hX.down
    have hT1 : TranscriptAtT env m1 (regs .x11) :=
      ⟨⟨hret1_16, hret1_17, hret1_18, hret1_19⟩, hret1_20, hret1_21, hret1_22, hret1_23, hret1_24⟩
    obtain ⟨hB1, rd⟩ := base_call hB hC hlim hret1_14 hret1_32 hret1_15
      (fun a ha => .inr (.inr (gc_out (by rfl) ha))) keep1_1 hT1.1
    have hw := gw_tr hB hC.tO hlim (fun a ha => gc_out (by rfl) ha) rd
  · apply hok
    exact ⟨g6_keep hG hB1 hret1_14.1 hw htop ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, by omega,
      lwd_keep_pd hLW hw htop, h24⟩
  · apply herr; exact ⟨⟨rfl, rfl⟩, hB1⟩

set_option rv_sym.heap true in
/-- `grind_check`'s `Err` into the result (`VerifyLayerT.e718`), to the return: `PostX` holds, the result `Err`. -/
theorem e718B (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hlim : env.stackLimit.toNat + 720 ≤ top.toNat) (hW : Windows env top m) (hC : Ctx env top regs m)
    (hret : RetB env p i Q ret top rest regs m) :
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
  exact ⟨rfl, b3, fun h => absurd MachineState.getMem_setMem_eq h, fun h => absurd MachineState.getMem_setMem_eq h⟩

set_option rv_sym.heap true in
/-- `beta`'s sample (`VerifyLayerT.p724`): no ground challenge waiting after it. -/
theorem p724B (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needS : Nat} (hnS : 720 + needS ≤ need) (hsa : SaW env p L.sample.idx needS)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) {c : Nat}
    (hok : ∀ R M, G6D env ret top regs m c R M ∧ M.getMem (regs .x11) = 0#64 →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 732, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, G6D env ret top regs m c R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 724, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨hG, hN, hLW, h24⟩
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
  have htop : 720 ≤ top.toNat := by omega
  have hX := PLift.up (And.intro hG (And.intro hLW h24))
  clear hG hLW h24
  rv_symT hp stop [732] with [hL, hlim] using [hsa]
  · exact hsT.2.2.2
  obtain ⟨hG, hLW, h24⟩ := hX.down
  obtain ⟨hB1, rd⟩ := base_call hB hC hlim hret1_14 hret1_22 hret1_15
    (fun a ha => .inr (.inr (smp_out (by rfl) ha))) keep1_1 ⟨hret1_16, hret1_17, hret1_18, hret1_19⟩
  have hw := gw_tr hB hC.tO hlim (fun a ha => smp_out (by rfl) ha) rd
  apply hok
  exact ⟨⟨g6_keep hG hB1 hret1_14.1 hw htop ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, by omega,
    lwd_keep_pd hLW hw htop, h24⟩, hret1_20⟩

/-- `G6D`, no ground challenge waiting, and `s0` the lane weights' array (`sp + 0xa0`, `VerifyLayerT.GD7`). -/
def GD7D (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (c : Nat) (R : Reg → Word)
    (M : MachineState) : Prop :=
  (G6D env ret top regs m c R M ∧ M.getMem (regs .x11) = 0#64) ∧ R .x8 = top + 18446744073709551056#64

set_option rv_sym.heap true in
/-- The lane weights with no abort (`VerifyLayerT.p732`): `try_from_fn` over `eq_lane`, its `32 ≥ 25` elements
    `Placed`. -/
theorem p732B (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needT : Nat} (hnT : 720 + needT ≤ need)
    (htf : TfW env p L.tryFromFnNeverShortCircuHc949fc7d.idx needT)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) {c : Nat}
    (hok : ∀ R M, GD7D env ret top regs m c R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 752, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, G6D env ret top regs m c R M ∧ M.getMem (regs .x11) = 0#64 →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 732, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨hG, hN, hLW, h24⟩, hg⟩
  have hB := hG.2.2.2.2.2.1
  have hR : R .x2 = top + 18446744073709550896#64 ∧ R .x23 = regs .x10 ∧ R .x25 = regs .x11 :=
    ⟨hG.1, hG.2.1, hG.2.2.1⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hsl := el_slice hG.2.2.2.2.2.2.2.2 hnM
  have h32 := hLW.2.2.2
  have hpl : Runtime.WinB.Placed env M (M.getMem (top + 18446744073709551040#64))
      (16 * (M.getMem (top + 18446744073709551048#64)).toNat) := by
    have := vec_placed hG.2.2.2.2.2.2.2.2 hnM (Nat.le_refl _)
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at this
    rcases this with h | h
    · omega
    · exact h
  rv_introT hR
  have hlim : env.stackLimit.toNat + 720 ≤ top.toNat := by omega
  have htop : 720 ≤ top.toNat := by omega
  have hX := PLift.up (And.intro hG (And.intro hsl (And.intro hLW (And.intro h24 hg))))
  clear hG hsl hLW h24 hg
  rv_symT hp stop [752] with [hL, hlim] using [htf]
  · exact hX.down.2.1
  obtain ⟨hG, -, hLW, h24, hg⟩ := hX.down
  have hB := hG.2.2.2.2.2.1
  have hS := sponge_keep hB hC hlim keep1_2
  obtain ⟨hB1, rd⟩ := base_call hB hC hlim hret1_14 hret1_17 hret1_15
    (fun a ha => .inl ⟨(tff_out htop (by rfl) ha).1, (tff_out htop (by rfl) ha).2.1⟩) keep1_1
    (hS fun a ha => .inl ⟨(tff_out htop (by rfl) ha).1, (tff_out htop (by rfl) ha).2.1⟩)
  have hw : ∀ a, GW top a → m1.getMem a = M.getMem a := fun a ha => rd a (gw_frame ha) (gw_tff htop (by rfl) ha).2
  have hg1 := keep1_2 _ (tag_lt hC hB htop) (tag_out_pd hC hB hlim fun a ha =>
    ⟨(tff_out htop (by rfl) ha).1, by have := (tff_out htop (by rfl) ha).2.1; omega⟩)
  apply hok
  exact ⟨⟨⟨g6_keep hG hB1 hret1_14.1 hw htop ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, by omega,
    lwd_keep_pd hLW hw htop, h24⟩, hg1.trans hg⟩, rfl⟩

/-- `G8`, `NEXT` at most `c` above the entry's, `LWD`, `t`'s length `3`, no ground challenge waiting. -/
def G8D (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (c : Nat) (R : Reg → Word)
    (M : MachineState) : Prop :=
  G8 env ret top regs m R M ∧ (env.next M).toNat ≤ (env.next m).toNat + c ∧ LWD top regs m M ∧
    (R .x24).toNat = 3 ∧ M.getMem (regs .x11) = 0#64

set_option rv_sym.heap true in
/-- The weights' vector with no abort (`VerifyLayerT.p752`): the range `0..1600`, `eq_z`'s `64` elements, the lane
    weights on the stack, within `bFie`. -/
theorem p752B (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needF : Nat} (hnF : 720 + needF ≤ need)
    (hfi : FiW env p L.asSpecFromIterNestedEMapH4a41f075_FromIter.idx needF)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hCB : CtxB env regs m)
    (hok : ∀ R M, G8D env ret top regs m (cJ (nP regs m)) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 772, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, GD7D env ret top regs m (cI (nP regs m)) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 752, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨⟨hG, hN, hLW, h24⟩, hg⟩, h8⟩
  have hB := hG.2.2.2.2.2.1
  have hR : R .x2 = top + 18446744073709550896#64 ∧ R .x23 = regs .x10 ∧ R .x25 = regs .x11 ∧
    R .x8 = top + 18446744073709551056#64 := ⟨hG.1, hG.2.1, hG.2.2.1, h8⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have h64 := hLW.2.2.1
  have hfit := hCB.fit
  have hcv := c_vals (nP regs m)
  rv_introT hR
  have hlim : env.stackLimit.toNat + 720 ≤ top.toNat := by omega
  have htop : 720 ≤ top.toNat := by omega
  have hX := PLift.up (And.intro hG (And.intro hLW (And.intro h24 hg)))
  clear hG hLW h24 hg
  rv_symT hp stop [772] with [hL, hlim] using [hfi]
  all_goals try (
    fail_if_success show rvIsa.Total _ _ _ _ _
    have hez4 := vec_store1 (d := 18446744073709551504#64) (v := 1600#64)
      (vec_store1 (d := 18446744073709551496#64) (v := 0#64)
        (vec_store1 (d := 18446744073709551488#64) (v := top + 18446744073709551008#64)
          (vec_store1 (d := 18446744073709551480#64) (v := top + 18446744073709551056#64)
            hX.down.1.2.2.2.2.2.2.2.1 hlim (by decide) (by decide) (by decide) (by decide))
          hlim (by decide) (by decide) (by decide) (by decide))
        hlim (by decide) (by decide) (by decide) (by decide))
      hlim (by decide) (by decide) (by decide) (by decide)
    obtain ⟨-, ⟨-, -, hb, hc⟩, hl⟩ := hez4
    simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, BitVec.add_assoc, BitVec.reduceAdd]
    simp (disch := decide) only [Transcript.getMem_setMem_off, MachineState.getMem_setMem_eq]
    first | with_reducible exact hc | with_reducible exact hl | exact hb)
  all_goals try (
    fail_if_success show rvIsa.Total _ _ _ _ _
    simp (disch := first | decide | exact hlim) only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte,
      BitVec.add_assoc, BitVec.reduceAdd, Transcript.getMem_setMem_off, MachineState.getMem_setMem_eq, Fits,
      Runtime.FromIterEB.fieBudget, Runtime.FromIterET.count, next_setMem_frame, BitVec.toNat_ofNat,
      Nat.reducePow, Nat.reduceMod]
    omega)
  obtain ⟨hG, hLW, h24, hg⟩ := hX.down
  have hB := hG.2.2.2.2.2.1
  have hnx : (env.next m).toNat ≤ env.heapEnd.toNat := le_trans hn0 hnM
  have hB4 := base_slot' (v := 1600#64) (base_slot' (v := 0#64) (base_slot' (v := top + 18446744073709551008#64)
    (base_slot' (v := top + 18446744073709551056#64) hB hC.tO hlim hnx (a := top + 18446744073709551480#64)
      (by tn) (by tn)) hC.tO hlim hnx (a := top + 18446744073709551488#64) (by tn) (by tn)) hC.tO hlim hnx
    (a := top + 18446744073709551496#64) (by tn) (by tn)) hC.tO hlim hnx (a := top + 18446744073709551504#64)
    (by tn) (by tn)
  have hS := sponge_keep hB4 hC hlim keep1_2
  obtain ⟨hB1, rd⟩ := base_call hB4 hC hlim hret1_14 hret1_25 hret1_15
    (fun a ha => .inl (svo htop (by rfl) ha).1) keep1_1 (hS fun a ha => .inl (svo htop (by rfl) ha).1)
  have hn4 : (env.next M).toNat ≤ (env.next m1).toNat := by
    have := hret1_14.1
    simp (disch := first | exact hlim | decide) only [next_setMem_frame] at this
    exact this
  have hw : ∀ a, GW top a → m1.getMem a = M.getMem a := fun a ha => by
    rw [rd a (gw_frame ha) fun ho => by have := (svo htop (by rfl) ho).2; unfold GW at ha; omega]
    exact gw_store (gw_store (gw_store (gw_store (fun _ _ => rfl) htop (.inr (.inr (by decide)))) htop
      (.inr (.inr (by decide)))) htop (.inr (.inr (by decide)))) htop (.inr (.inr (by decide))) a ha
  have hg1 := keep1_2 _ (tag_lt hC hB4 htop) (tag_out_pd hC hB4 hlim fun a ha =>
    ⟨(svo htop (by rfl) ha).1.1, by have := (svo htop (by rfl) ha).1.2; omega⟩)
  rw [tag_store hC hB hlim (by decide), tag_store hC hB hlim (by decide), tag_store hC hB hlim (by decide),
    tag_store hC hB hlim (by decide)] at hg1
  have h24' := hret1_24
  simp (disch := decide) only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte,
    BitVec.add_assoc, BitVec.reduceAdd, Transcript.getMem_setMem_off, MachineState.getMem_setMem_eq,
    Runtime.FromIterEB.fieBudget, Runtime.FromIterET.count, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at h24'
  simp (disch := decide) only [BitVec.add_assoc, BitVec.reduceAdd, Transcript.getMem_setMem_off,
    MachineState.getMem_setMem_eq, Runtime.FromIterET.count] at hret1_22
  apply hok
  refine ⟨⟨g6_keep hG hB1 hn4 hw htop ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    ⟨hret1_16, ⟨hret1_17, hret1_18, hret1_19, hret1_20⟩, hret1_21⟩, by rw [hret1_22]; decide⟩, ?_,
    lwd_keep_pd hLW hw htop, h24, hg1.trans hg⟩
  omega

/-- `G8D` kept across a part writing no frame word, with `NEXT` within the same bound and the tag read as before. -/
theorem g8d_keep_pd {env : Env} {ret top : Word} {regs : Reg → Word} {m M X : MachineState} {R R' : Reg → Word}
    {c : Nat} (h : G8D env ret top regs m c R M) (hB : BaseM env ret top regs m X)
    (hn : (env.next M).toNat ≤ (env.next X).toNat) (hn' : (env.next X).toNat ≤ (env.next M).toNat)
    (rd : ∀ a : Word, top.toNat - 720 ≤ a.toNat → X.getMem a = M.getMem a) (htop : 720 ≤ top.toNat)
    (hg : X.getMem (regs .x11) = M.getMem (regs .x11))
    (hr : R' .x2 = top + 18446744073709550896#64 ∧ R' .x23 = regs .x10 ∧ R' .x25 = regs .x11 ∧
      R' .x24 = R .x24 ∧ R' .x27 = R .x27 ∧ R' .x26 = R .x26 ∧ R' .x18 = R .x18) :
    G8D env ret top regs m c R' X := by
  obtain ⟨hG, hN, hLW, h24, ht⟩ := h
  exact ⟨g8_keep hG hB hn rd htop hr, by omega, lwd_keep_pd hLW (fun a ha => rd a (gw_frame ha)) htop,
    by rw [hr.2.2.2.1]; exact h24, hg.trans ht⟩

set_option rv_sym.heap true in
/-- `t`'s length checks (`VerifyLayerT.p772`): `t` holds `3` elements, so neither `panic_bounds_check` is taken. -/
theorem p772B (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needP : Nat} (hnP : 720 + needP ≤ need) (hpb : Aborts env p L.panicBoundsCheck.idx needP)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', False → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m) {c : Nat}
    (hok : ∀ R M, G8D env ret top regs m c R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 782, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, G8D env ret top regs m c R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 772, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hG
  have hB := hG.1.1.2.2.2.2.2.1
  have hR : R .x2 = top + 18446744073709550896#64 ∧ R .x23 = regs .x10 ∧ R .x25 = regs .x11 :=
    ⟨hG.1.1.1, hG.1.1.2.1, hG.1.1.2.2.1⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have h24 := hG.2.2.2.1
  rv_introT hR
  have hlim : env.stackLimit.toNat + 720 ≤ top.toNat := by omega
  have hX := PLift.up hG
  clear hG hB
  rv_symT hp stop [782] with [hL, hlim] using [hpb]
  have hG := hX.down
  exact hok _ _ (g8d_keep_pd hG hG.1.1.2.2.2.2.2.1 (Nat.le_refl _) (Nat.le_refl _) (fun _ _ => rfl) (by omega) rfl
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)

set_option rv_sym.heap true in
/-- `t`'s words, the first `E::mul` (`VerifyLayerT.p782`). -/
theorem p782B (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needM : Nat} (hnM : 720 + needM ≤ need)
    (hmul : Transcript.SumcheckRoundPolyB.MulW env p L.mul.idx needM)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) {c : Nat}
    (hok : ∀ R M, G8D env ret top regs m c R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 802, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, G8D env ret top regs m c R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 782, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hG
  have hB := hG.1.1.2.2.2.2.2.1
  have hR : R .x2 = top + 18446744073709550896#64 ∧ R .x23 = regs .x10 ∧ R .x25 = regs .x11 :=
    ⟨hG.1.1.1, hG.1.1.2.1, hG.1.1.2.2.1⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnx := hB.1.1.2.1
  have h3 : 3 ≤ (R .x24).toNat := by have := hG.2.2.2.1; omega
  obtain ⟨⟨w0, a0⟩, ⟨w8, a8⟩, ⟨w16, a16⟩, ⟨w24, a24⟩, ⟨w32, a32⟩, ⟨w40, a40⟩⟩ :=
    t_words hG.1.1.2.2.2.1 hnx h3 hW
  rv_introT hR
  have hlim : env.stackLimit.toNat + 720 ≤ top.toNat := by omega
  have hX := PLift.up hG
  clear hG hB h3
  rv_symT hp stop [802] with [hL, hlim] using [hmul]
  all_goals try with_reducible assumption
  have hG := hX.down
  have hB := hG.1.1.2.2.2.2.2.1
  obtain ⟨hB1, rd⟩ := base_none hB hC hlim hret1_14 hret1_19 hret1_15 keep1_1 keep1_2
  exact hok _ _ (g8d_keep_pd hG hB1 hret1_14.1 (by omega) rd (by omega) (keep1_2 _ (tag_lt hC hB (by omega)))
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)

set_option rv_sym.heap true in
/-- The second `E::mul` (`VerifyLayerT.p802`). -/
theorem p802B (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needM : Nat} (hnM : 720 + needM ≤ need)
    (hmul : Transcript.SumcheckRoundPolyB.MulW env p L.mul.idx needM)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) {c : Nat}
    (hok : ∀ R M, G8D env ret top regs m c R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 814, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, G8D env ret top regs m c R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 802, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hG
  have hB := hG.1.1.2.2.2.2.2.1
  have hR : R .x2 = top + 18446744073709550896#64 ∧ R .x23 = regs .x10 ∧ R .x25 = regs .x11 :=
    ⟨hG.1.1.1, hG.1.1.2.1, hG.1.1.2.2.1⟩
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
  have hB := hG.1.1.2.2.2.2.2.1
  obtain ⟨hB1, rd⟩ := base_none hB hC hlim hret1_14 hret1_19 hret1_15 keep1_1 keep1_2
  exact hok _ _ (g8d_keep_pd hG hB1 hret1_14.1 (by omega) rd (by omega) (keep1_2 _ (tag_lt hC hB (by omega)))
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)

/-- The transcript's tag through a store at a word of the result: the result is apart from the transcript. -/
theorem tag_res_pd {env : Env} {top : Word} {regs : Reg → Word} {m M : MachineState} {x v : Word}
    (hC : Ctx env top regs m) (h1 : (regs .x10).toNat ≤ x.toNat) (h2 : x.toNat + 8 ≤ (regs .x10).toNat + 88) :
    (M.setMem x v).getMem (regs .x11) = M.getMem (regs .x11) := by
  have hS := hC.apST
  unfold Apart at hS
  simp only [Layouts.Transcript.byteSize] at hS
  exact MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))

/-- `tag_res_pd` at the result's word `+ k`. -/
theorem tag_resk_pd {env : Env} {top : Word} {regs : Reg → Word} {m M : MachineState} {v : Word} {k : Nat}
    (hC : Ctx env top regs m) (hk : k + 8 ≤ 88) :
    (M.setMem (regs .x10 + BitVec.ofNat 64 k) v).getMem (regs .x11) = M.getMem (regs .x11) := by
  have hlS := hC.wS.lt
  have ek : (regs .x10 + BitVec.ofNat 64 k).toNat = (regs .x10).toNat + k := toNat_add_ofNat (by omega)
  exact tag_res_pd hC (by omega) (by omega)

/-- `G9`, no ground challenge waiting, `NEXT` at most `c` above the entry's, the point's length `n` at `sp`, the
    result's `mu` of `16`, the weights' length `1600` (`a2`). -/
def G9D (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (c : Nat) (R : Reg → Word)
    (M : MachineState) : Prop :=
  G9 env ret top regs m R M ∧ M.getMem (regs .x11) = 0#64 ∧ (env.next M).toNat ≤ (env.next m).toNat + c ∧
    (M.getMem (top + 18446744073709550896#64)).toNat = nP regs m ∧ (M.getMem (regs .x10 + 16#64)).toNat = 16 ∧
    (R .x12).toNat = 1600

set_option rv_sym.heap true in
/-- `mu` into the result (`VerifyLayerT.p814`): its length `16`; the weights' `1600` in `a2`. -/
theorem p814B (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} (hlim : env.stackLimit.toNat + 720 ≤ top.toNat) (hal : top.toNat % 16 = 0)
    (hW : Windows env top m) (hC : Ctx env top regs m) {c : Nat}
    (hok : ∀ R M, G9D env ret top regs m c R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 834, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, G8D env ret top regs m c R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 814, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨hG, hN, hLW, h24, hg⟩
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
  have hX := PLift.up (And.intro hG (And.intro hLW hg))
  clear hG hLW hg
  rv_symT hp stop [834] with [hlim]
  obtain ⟨⟨⟨-, -, -, -, ⟨hb, hcp, hl⟩, -, hmu, -, -⟩, hV, h1600⟩, hLW, hg⟩ := hX.down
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
  have e8 : (regs .x10 + 8#64).toNat = (regs .x10).toNat + 8 := toNat_add_ofNat (by omega)
  have e16 : (regs .x10 + 16#64).toNat = (regs .x10).toNat + 16 := toNat_add_ofNat (by omega)
  rcases hws with h0 | ⟨hlv, hw, ha⟩
  · omega
  apply hok
  refine ⟨⟨rfl, rfl, ⟨hb.mono (by rw [hn3]), hcp, by rw [rd3 _ (by omega) (by omega)]; exact hl⟩,
    base_out3 hB hC hlim, Transcript.NextScalarsT.vecT_stores (hwS.sub (Nat.le_refl _) (by omega)) haS hmv.1
    hmv.2.1 hmv.2.2, ?_, ?_, hw, ha⟩, ?_, ?_, ?_, ?_, ?_⟩
  · show (M.getMem (top + 18446744073709551472#64)).toNat ≠ 0
    omega
  · show env.Live _ (M.getMem (top + 18446744073709551464#64)) (16 * (M.getMem (top + 18446744073709551472#64)).toNat)
    unfold Env.Live at hlv ⊢
    rw [hn3]
    exact hlv
  · rw [tag_res_pd hC (by omega) (by omega), tag_res_pd hC (by omega) (by omega),
      tag_res_pd hC (by omega) (Nat.le_of_lt (by omega))]
    exact hg
  · rw [hn3]; exact hN
  · rw [rd3 _ (by omega) (by omega)]; exact hLW.1
  · rw [MachineState.getMem_setMem_eq]; exact hLW.2.1
  · show (M.getMem (top + 18446744073709551472#64)).toNat = 1600
    exact h1600

/-- `linear_transpose`'s output of `1600` weights: the result's length word. -/
theorem lt_len_pd {env : Env} {ws : List LeanVM.Parameters.E} {regs : Reg → Word} {m m' : MachineState}
    {r' : Reg → Word}
    (h : Spec.Keccak.LinearTranspose.Post env ws regs m r' m') (hl : ws.length = 1600) :
    (m'.getMem (regs .x10 + 16#64)).toNat = 1600 := by
  obtain ⟨ptr, cap, hv, -⟩ := h _ (Model.linearTransposeRust_some hl)
  have e := hv.len_eq
  rw [Runtime.VecHdrT.vecLen_eq] at e
  rw [e]
  simp

/-- `VerifyLayerT.LtPre`, the slice of `1600` weights, `Fits` of `linear_transpose`'s budget. -/
def LtPreD (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  VerifyLayerT.LtPre env regs m ∧ (regs .x12).toNat = 1600 ∧ Fits env (fun _ _ => LinearTransposeB.ltBudget) regs m

/-- **`linear_transpose` with no abort** at the elements its slice holds (`LtW`): its result `VecT` of `1600`
    elements, within `ltBudget`. -/
theorem ltSafeD {env : Env} {p : Lprog (Op Reg) Reg} {j need : Nat} (h : LtW env p j need) :
    HoldsT env p j need (LtPreD env)
      (fun regs m _ m' => (VecT env m' (regs .x10) 16 ∧ (m'.getMem (regs .x10 + 16#64)).toNat = 1600) ∧
        (env.next m').toNat ≤ (env.next m).toNat + LinearTransposeB.ltBudget)
      Spec.Keccak.LinearTranspose.Out :=
  fun Q ret top rest regs m ⟨⟨he, hs, hst, hn, ⟨⟨hw, ha, ho, hsp, hl0, hlv, hwl, hal'⟩, h16, hf⟩, hal⟩, hW⟩
    hstop hk =>
    h (Multilinear.DotSafeT.elemsAt m (regs .x11) (regs .x12).toNat) Q ret top rest regs m
      ⟨⟨he, hs, hst, hn, ⟨⟨⟨Multilinear.DotSafeT.sliceArgs_elemsAt hwl.lt,
        by rw [Multilinear.DotSafeT.elemsAt_length]; simpa [Layouts.E.byteSize] using hlv, ho, hsp⟩,
        hw, ha, .inr ⟨hwl, hal'⟩⟩, by rw [Multilinear.DotSafeT.elemsAt_length]; exact h16, hf⟩, hal⟩, hW⟩
      hstop
      fun r' m' ⟨⟨ha', hf', hs', hpost⟩, hc⟩ => hk r' m' ⟨⟨ha', hf', hs', ⟨hpost.1.2,
        lt_len_pd hpost.1.1 (by rw [Multilinear.DotSafeT.elemsAt_length]; exact h16)⟩, hpost.2⟩, hc⟩

/-- `G10`, no ground challenge waiting, the point's length `n` at `sp`, the result's `mu` of `16` and `weights` of
    `1600`. -/
def G10D (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word) (M : MachineState) :
    Prop :=
  G10 env ret top regs m R M ∧ M.getMem (regs .x11) = 0#64 ∧
    (M.getMem (top + 18446744073709550896#64)).toNat = nP regs m ∧ (M.getMem (regs .x10 + 16#64)).toNat = 16 ∧
    (M.getMem (regs .x10 + 64#64)).toNat = 1600

set_option rv_sym.heap true in
/-- `linear_transpose` with no abort (`VerifyLayerT.p834`): `1600` weights, within the budget. -/
theorem p834B (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needT : Nat} (hnT : 720 + needT ≤ need) (hlt : LtW env p L.linearTransposeE.idx needT)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hCB : CtxB env regs m)
    (hok : ∀ R M, G10D env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 842, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, G9D env ret top regs m (cJ (nP regs m)) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 834, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨h2, h23, hpt, hB, hmu, hl0, hlv, hwl, hal'⟩, hg, hN, hsn, h16, h12⟩
  have hR : R .x2 = top + 18446744073709550896#64 ∧ R .x23 = regs .x10 := ⟨h2, h23⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnx := hB.1.1.2.1
  have hwS := hC.wS
  have hlS := hwS.lt
  have hfit := hCB.fit
  have hcv := c_vals (nP regs m)
  have hlim : env.stackLimit.toNat + 720 ≤ top.toNat := by omega
  have e0 : (top + 18446744073709550896#64).toNat = top.toNat - 720 := by tn
  have hw48 : InWin env (regs .x10 + 48#64) Layouts.Vec.byteSize :=
    hwS.sub (by rw [toNat_add_ofNat (by omega)]; omega)
      (by rw [toNat_add_ofNat (by omega)]; simp only [Layouts.Vec.byteSize]; omega)
  have ha48 : (regs .x10 + 48#64).toNat % 8 = 0 := by rw [toNat_add_ofNat (by omega)]; have := hC.aS; omega
  have ho48 : env.Owned M (top + 18446744073709550896#64) (regs .x10 + 48#64) Layouts.Vec.byteSize :=
    oS_at (k := 48) hC hn0 (by omega) (by omega)
  have hsp8 : (top + 18446744073709550896#64).toNat % 8 = 0 := by omega
  have hft : (env.next M).toNat + LinearTransposeB.ltBudget ≤ env.heapEnd.toNat := by
    have e : LinearTransposeB.ltBudget = 102542 := by decide
    omega
  rv_introT hR
  have hX := PLift.up (And.intro hpt (And.intro hmu (And.intro hsn h16)))
  clear hpt hmu hsn h16
  rv_symT hp stop [842] with [hL, hlim] using [ltSafeD hlt]
  obtain ⟨hpt, hmu, hsn, h16⟩ := hX.down
  have hS := sponge_keep hB hC hlim keep1_2
  obtain ⟨hB1, rd⟩ := base_call hB hC hlim hret1_14 hret1_24 hret1_15
    (fun a ha => .inr (.inl (lt_out hlS (by rfl) ha).1)) keep1_1
    (hS fun a ha => .inr (lt_out hlS (by rfl) ha).1)
  have hsw : M.getMem (top + 18446744073709550896#64) = m1.getMem (top + 18446744073709550896#64) :=
    (rd _ (by omega) fun ho => frame_not_S hC hlim (le_trans hn0 hnx) (by omega) (by omega)
      (lt_out hlS (by rfl) ho).1).symm
  have hAp := hC.apST
  unfold Apart at hAp
  simp only [Layouts.Transcript.byteSize] at hAp
  have hg1 := keep1_2 _ (tag_lt hC hB (by omega)) fun ho => by
    have := (lt_out hlS (by rfl) ho).1
    unfold InRange at this
    omega
  have ho16 : env.Owned M (top + 18446744073709550896#64) (regs .x10) 88 := by
    refine ⟨?_, by omega⟩
    rcases hC.oS.1 with h | h
    · exact .inl (by omega)
    · exact .inr (by omega)
  have h16' : m1.getMem (regs .x10 + 16#64) = M.getMem (regs .x10 + 16#64) :=
    getMem_owned_out hret1_14 hnx (by omega) ho16 (by omega) fun h => by
      have := (lt_out hlS (by rfl) h).2; rw [toNat_add_ofNat (by omega)] at this; omega
  have h64 := hret1_22
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at h64
  apply hok
  exact ⟨⟨rfl, rfl, ⟨hpt.1.mono hret1_14.1, hpt.2.1, hsw ▸ hpt.2.2⟩, hB1,
    VerifyLayerT.s_keep hC hmu hret1_14 hn0 hnx (by omega) (by omega) (fun a ha => (lt_out hlS (by rfl) ha).2),
    ⟨hret1_16, ⟨hret1_17, hret1_18, hret1_19, hret1_20⟩, hret1_21⟩⟩, hg1.trans hg, hsw ▸ hsn, h16' ▸ h16,
    h64⟩

/-- A word of the result read through a store at another word of it. -/
theorem res_rd_pd {env : Env} {top : Word} {regs : Reg → Word} {m M : MachineState} {v : Word} {k j : Nat}
    (hC : Ctx env top regs m) (hk : k < 88) (hj : j < 88) (hkj : k ≠ j) :
    (M.setMem (regs .x10 + BitVec.ofNat 64 k) v).getMem (regs .x10 + BitVec.ofNat 64 j) =
      M.getMem (regs .x10 + BitVec.ofNat 64 j) := by
  have hlS := hC.wS.lt
  refine MachineState.getMem_setMem_ne (Tactic.ne_of_toNat ?_)
  rw [toNat_add_ofNat (by omega), toNat_add_ofNat (by omega)]
  omega

/-- The frame's `sp` word read through a store at a word of the result. -/
theorem res_sp_pd {env : Env} {top : Word} {regs : Reg → Word} {m M : MachineState} {v : Word} {k : Nat}
    (hC : Ctx env top regs m) (hlim : env.stackLimit.toNat + 720 ≤ top.toNat)
    (hnx : (env.next m).toNat ≤ env.heapEnd.toNat) (hk : k < 88) :
    (M.setMem (regs .x10 + BitVec.ofNat 64 k) v).getMem (top + 18446744073709550896#64) =
      M.getMem (top + 18446744073709550896#64) := by
  have hlS := hC.wS.lt
  have e0 : (top + 18446744073709550896#64).toNat = top.toNat - 720 := by tn
  have hf := frame_not_S (a := top + 18446744073709550896#64) hC hlim hnx (by omega) (by omega)
  unfold InRange at hf
  have ek : (regs .x10 + BitVec.ofNat 64 k).toNat = (regs .x10).toNat + k := toNat_add_ofNat (by omega)
  exact MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))

/-- `G11`, no ground challenge waiting, the point's length `n` at `sp`, the result's `mu` of `16` and `weights` of
    `1600`. -/
def G11D (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word) (M : MachineState) :
    Prop :=
  G11 env ret top regs m R M ∧ M.getMem (regs .x11) = 0#64 ∧
    (M.getMem (top + 18446744073709550896#64)).toNat = nP regs m ∧ (M.getMem (regs .x10 + 16#64)).toNat = 16 ∧
    (M.getMem (regs .x10 + 64#64)).toNat = 1600

set_option rv_sym.heap true in
/-- The point's capacity and pointer into the result (`VerifyLayerT.p842`). -/
theorem p842B (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hlim : env.stackLimit.toNat + 720 ≤ top.toNat) (hW : Windows env top m) (hC : Ctx env top regs m)
    (hok : ∀ R M, G11D env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 846, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, G10D env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 842, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨h2, h23, hpt, hB, hmu, hwv⟩, hg, hsn, h16, h64⟩
  have hR : R .x2 = top + 18446744073709550896#64 ∧ R .x23 = regs .x10 := ⟨h2, h23⟩
  have hwS := hC.wS
  have haS := hC.aS
  have hlS := hwS.lt
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnx := le_trans hn0 hB.1.1.2.1
  rv_introT hR
  have hX := PLift.up (And.intro hpt (And.intro hmu (And.intro hwv (And.intro hg (And.intro hsn
    (And.intro h16 h64))))))
  clear hpt hmu hwv hg hsn h16 h64
  rv_symT hp stop [846] with [hlim]
  obtain ⟨hpt, hmu, hwv, hg, hsn, h16, h64⟩ := hX.down
  obtain ⟨b2, v0, v48, hv⟩ := st2 hC hlim hnx hB hmu hwv hpt
  apply hok
  refine ⟨⟨rfl, rfl, b2, v0, v48, hv⟩, ?_, ?_, ?_, ?_⟩
  · rw [tag_resk_pd hC (by omega),
      tag_resk_pd hC (by omega)]
    exact hg
  · rw [res_sp_pd hC hlim hnx (by omega), res_sp_pd hC hlim hnx (by omega)]; exact hsn
  · rw [res_rd_pd hC (k := 32) (j := 16) (by omega) (by omega) (by omega),
      res_rd_pd hC (k := 24) (j := 16) (by omega) (by omega) (by omega)]
    exact h16
  · rw [res_rd_pd hC (k := 32) (j := 64) (by omega) (by omega) (by omega),
      res_rd_pd hC (k := 24) (j := 64) (by omega) (by omega) (by omega)]
    exact h64

set_option rv_sym.heap true in
/-- The point's length and the value into the result (`VerifyLayerT.p846`), to the return with `PostX`: the result's
    shape `ClaimOk` with the entry's point length, no ground challenge waiting. -/
theorem p846B (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hlim : env.stackLimit.toNat + 720 ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hret : RetB env p i Q ret top rest regs m) :
    ∀ R M, G11D env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 846, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨h2, h23, hB, hmu, hwv, hpt⟩, hg, hsn, h16, h64⟩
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
  have hX := PLift.up (And.intro hB (And.intro hmu (And.intro hwv (And.intro hpt (And.intro hg (And.intro hsn
    (And.intro h16 h64)))))))
  clear hB hmu hwv hpt hg hsn h16 h64
  rv_symT hp stop [866] with [hlim]
  obtain ⟨hB, hmu, hwv, hpt, hg, hsn, h16, h64⟩ := hX.down
  obtain ⟨b3, hcl⟩ := fin3 (v := R .x8) (w := R .x9) hC hlim hB hmu hwv hpt
  apply hret
  refine ⟨rfl, b3, fun _ => hcl, fun _ => ⟨⟨?_, ?_, ?_⟩, ?_⟩⟩
  · rw [res_rd_pd hC (k := 80) (j := 16) (by omega) (by omega) (by omega),
      res_rd_pd hC (k := 72) (j := 16) (by omega) (by omega) (by omega),
      res_rd_pd hC (k := 40) (j := 16) (by omega) (by omega) (by omega)]
    exact h16
  · rw [res_rd_pd hC (k := 80) (j := 40) (by omega) (by omega) (by omega),
      res_rd_pd hC (k := 72) (j := 40) (by omega) (by omega) (by omega), MachineState.getMem_setMem_eq]
    exact hsn
  · rw [res_rd_pd hC (k := 80) (j := 64) (by omega) (by omega) (by omega),
      res_rd_pd hC (k := 72) (j := 64) (by omega) (by omega) (by omega),
      res_rd_pd hC (k := 40) (j := 64) (by omega) (by omega) (by omega)]
    exact h64
  · rw [tag_resk_pd hC (by omega),
      tag_resk_pd hC (by omega),
      tag_resk_pd hC (by omega)]
    exact hg

/-- **From the second grind to the return with no abort** (instructions 348 to 433): the parts composed. -/
theorem partsDB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needB needG needS needT needF needP needM needL : Nat} (hnB : 720 + needB ≤ need)
    (hnG : 720 + needG ≤ need) (hnS : 720 + needS ≤ need) (hnT : 720 + needT ≤ need) (hnF : 720 + needF ≤ need)
    (hnP : 720 + needP ≤ need) (hnM : 720 + needM ≤ need) (hnL : 720 + needL ≤ need)
    (hgb : GbW env p L.grindingBits.idx needB) (hgc : GcW env p L.grindCheck.idx needG)
    (hsa : SaW env p L.sample.idx needS) (htf : TfW env p L.tryFromFnNeverShortCircuHc949fc7d.idx needT)
    (hfi : FiW env p L.asSpecFromIterNestedEMapH4a41f075_FromIter.idx needF)
    (hpb : Runtime.Aborts env p L.panicBoundsCheck.idx needP)
    (hmul : Transcript.SumcheckRoundPolyB.MulW env p L.mul.idx needM)
    (hlt : LtW env p L.linearTransposeE.idx needL)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', False → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hCB : CtxB env regs m) (hret : RetB env p i Q ret top rest regs m) :
    ∀ R M, G6B env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 696, ret, top⟩ :: rest, R, M⟩ := by
  have hlim : env.stackLimit.toNat + 720 ≤ top.toNat := by omega
  intro R M ⟨hG, hX, hsp, hmu, hez, hel, h24⟩
  exact p696B env p i L hp hL hnB hgb hstk hal hW hC
    (p704B env p i L hp hL hnG hgc hstk hal hW hC hCB (e718B env p i L hp hlim hW hC hret)
      (p724B env p i L hp hL hnS hsa hstk hal hW hC
        (p732B env p i L hp hL hnT htf hstk hal hW hC
          (p752B env p i L hp hL hnF hfi hstk hal hW hC hCB
            (p772B env p i L hp hL hnP hpb hstop hstk hal hW
              (p782B env p i L hp hL hnM hmul hstk hal hW hC
                (p802B env p i L hp hL hnM hmul hstk hal hW hC
                  (p814B env p i L hp hlim hal hW hC
                    (p834B env p i L hp hL hnL hlt hstk hal hW hC hCB
                      (p842B env p i L hp hlim hW hC (p846B env p i L hp hlim hal hW hC hret)))))))))))
    R M ⟨⟨hG, hX.1, ⟨hsp, hmu, hez, hel⟩, h24⟩, hX.2⟩

end Rv64mc.Proof.Keccak.VerifyLayerB

/-- info: 'Rv64mc.Proof.Keccak.VerifyLayerB.partsDB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyLayerB.partsDB
