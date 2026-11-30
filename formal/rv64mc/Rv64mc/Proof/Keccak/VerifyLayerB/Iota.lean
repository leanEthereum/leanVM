/-
  Rv64mc.Proof.Keccak.VerifyLayerB.Iota

  The checked branch's remaining parts of `verify_layer`'s no-abort proof (`VerifyLayerB`), `VerifyLayerT.Iota`'s
  with the stop `False` and the callees' second contracts: the segment count (`p112B`: `8 < depth ≤ 12` gives two
  segments), the loop over the segments (`l200B`, `l206B`, `l236B`, `loopB`; the round constant's index check refuted
  by `IxOk`: the index starts at `depth - step - 1` and grows by `depth`, so with two segments it stays below `24`),
  `kappa`'s sum (`p260B` to `p266B`), the product check (`p274B` to `p294B`) and its `Err` (`e548B`), and `headB`,
  every part from the entry's `next_scalars` to the first grind composed. Each invariant is `VerifyLayerT`'s with
  `XB` within `cB`.

  ## Main definitions

  * `J87B`, `G0B`, `IxOk`, `LIB`, `LIAB`, `LIBB`, `S266B`, `S274B`, `S286B`

  ## Main results

  * `p112B`, `p174B`, `l200B`, `l206B`, `l236B`, `loopB`, `p260B`, `p264B`, `p266B`, `p274B`, `p286B`, `p294B`,
    `e548B`, `headB`
-/

import Rv64mc.Proof.Keccak.VerifyLayerB.Head

namespace Rv64mc.Proof.Keccak.VerifyLayerB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript.TranscriptOkB (StreamPlaced)
open Rv64mc.Proof.Transcript.SumcheckRoundPolyT (HdrV)
open Rv64mc.Proof.Keccak.VerifyLayerT (Ctx BaseM ClaimT Kp ERegs ProdV G1 SegV Saved1 SegSl LInv LInvA LInvB G0 J87
  S266 S274 S286 RcTab base_call base_none base_slot base_slot' base_out sponge_keep claim_rdc claim_dw claim_out
  claim_keep tabW_of_vec vec_slice vec_keep3 next_setMem_frame getMem_setMem_frame tag_keep frame_toNat notIn
  rc_addr rc_step segSl_of_vec rc_win seg_step seg_dw dec_toNat sub16 sum_vec')
open Rv64mc.Gen.Verifier.Keccak.VerifyLayer (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

set_option hygiene false in
/-- A frame word read as before a call (`rd`, from `top - 720`) with no store since. -/
local macro "kept0 " rd:term : tactic =>
  `(tactic| (
    try simp only [BitVec.add_assoc, BitVec.reduceAdd]
    exact $rd:term _ (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)))

/-- At the segment count's join (instruction 87): `J87`, `XB` within `cB`, two segments. -/
def J87B (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word) (M : MachineState) :
    Prop :=
  J87 env ret top regs m R M ∧ XB env regs m cB M ∧ R .x27 = 2#64

/-- After the loop (instruction 130): `G0`, `XB` within `cB`. -/
def G0B (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word) (M : MachineState) :
    Prop :=
  G0 env ret top regs m R M ∧ XB env regs m cB M

set_option rv_sym.heap true in
/-- The segment count from the depth (`VerifyLayerT.p112`): `8 < depth ≤ 12` reaches the join with two segments,
    every other path of the ladder refuted. -/
theorem p112B (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hlim : env.stackLimit.toNat + 720 ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hCB : CtxB env regs m)
    (hj : ∀ R M, J87B env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 174, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, S112B env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 112, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨hR, hB, hV, hS⟩, hX⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnx : (env.next m).toNat ≤ env.heapEnd.toNat := le_trans hn0 hB.1.1.2.1
  have hd1 := hCB.d1
  have hd2 := hCB.d2
  rv_introT hR
  have hY := PLift.up (And.intro hB (And.intro hV (And.intro hS hX)))
  clear hB hV hS hX
  rv_symT hp stop [174, 260] with [hlim]
  pick_goal 3
  · obtain ⟨hB, hV, hS, hX⟩ := hY.down
    have b1 := base_slot' (a := top + 18446744073709550928#64) (v := regs .x10) hB hC.tO hlim hnx (by tn) (by tn)
    have b2 := base_slot' (a := top + 18446744073709550904#64) (v := regs .x11) b1 hC.tO hlim hnx (by tn) (by tn)
    have hn2 : (env.next M).toNat ≤ (env.next ((M.setMem (top + 18446744073709550928#64) (regs .x10)).setMem
        (top + 18446744073709550904#64) (regs .x11))).toNat := by
      simp (disch := first | exact hlim | decide) only [next_setMem_frame]; exact le_refl _
    have hk : ∀ c : Word, c ≠ 18446744073709550928#64 → c ≠ 18446744073709550904#64 →
        ((M.setMem (top + 18446744073709550928#64) (regs .x10)).setMem (top + 18446744073709550904#64)
          (regs .x11)).getMem (top + c) = M.getMem (top + c) := fun c h1 h2 => by
      rw [Transcript.getMem_setMem_off h2, Transcript.getMem_setMem_off h1]
    have hS1 : Saved1 top regs ((M.setMem (top + 18446744073709550928#64) (regs .x10)).setMem
        (top + 18446744073709550904#64) (regs .x11)) := by
      simp (disch := decide) only [Saved1, Transcript.getMem_setMem_off, MachineState.getMem_setMem_eq, and_self]
    have hV' := vec_keep3 hV hn2 (hk _ (by decide) (by decide))
      (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact hk _ (by decide) (by decide))
      (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact hk _ (by decide) (by decide))
    have hS' := vec_keep3 hS hn2 (hk _ (by decide) (by decide))
      (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact hk _ (by decide) (by decide))
      (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact hk _ (by decide) (by decide))
    have hX2 := xb_store (c := 18446744073709550904#64) (v := regs .x11) hC b1 hlim (by decide)
      (xb_store (c := 18446744073709550928#64) (v := regs .x10) hC hB hlim (by decide) hX)
    exact hj _ _ ⟨⟨rfl, rfl, rfl, rfl, by simp only [Tactic.rf]; decide, (hk _ (by decide) (by decide)).symm, b2,
      hV', hS', hS1⟩, hX2, rfl⟩
  all_goals
    exfalso
    first
    | (have := BitVec.lt_def.1 hc; simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at this; omega)
    | (have := BitVec.le_def.1 hc_3; simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at this; omega)

/-- The round constants' index within range for the `k` segments left: it grows by `depth` per segment, and the last
    one's is at most `23`. -/
def IxOk (regs : Reg → Word) (k : Nat) (R : Reg → Word) : Prop :=
  (R .x22).toNat + (regs .x13).toNat * (k - 1) ≤ 23

/-- The loop's head with `k` segments left: `LInv`, `XB` within `cB`, `IxOk`. -/
def LIB (env : Env) (L : Link) (ret top : Word) (regs : Reg → Word) (m : MachineState) (k : Nat) (R : Reg → Word)
    (M : MachineState) : Prop :=
  LInv env L ret top regs m k R M ∧ XB env regs m cB M ∧ IxOk regs k R

/-- `LInvA`, `XB`, `IxOk`. -/
def LIAB (env : Env) (L : Link) (ret top : Word) (regs : Reg → Word) (m : MachineState) (k : Nat) (R : Reg → Word)
    (M : MachineState) : Prop :=
  LInvA env L ret top regs m k R M ∧ XB env regs m cB M ∧ IxOk regs k R

/-- `LInvB`, `XB`, `IxOk`. -/
def LIBB (env : Env) (L : Link) (ret top : Word) (regs : Reg → Word) (m : MachineState) (k : Nat) (R : Reg → Word)
    (M : MachineState) : Prop :=
  LInvB env L ret top regs m k R M ∧ XB env regs m cB M ∧ IxOk regs k R

/-- The first round constant's index `depth - step - 1`, as the code computes it. -/
private theorem ix0_hd {s d : Word} (h : s.toNat < d.toNat) :
    ((s ^^^ 18446744073709551615#64) + d).toNat = d.toNat - s.toNat - 1 := by
  rw [show (18446744073709551615#64 : Word) = BitVec.allOnes 64 by decide, BitVec.xor_allOnes, BitVec.toNat_add,
    BitVec.toNat_not]
  have := d.isLt
  omega

set_option rv_sym.heap true in
/-- The loop's registers (`VerifyLayerT.p174`), the index `depth - step - 1` with two segments `IxOk`. -/
theorem p174B (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hlim : env.stackLimit.toNat + 720 ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hCB : CtxB env regs m)
    (hloop : ∀ R M, LIB env L ret top regs m (R .x27).toNat R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 200, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, J87B env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 174, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨h2, h18, h9, h22, hk, h21, hB, hV, hS, hS1⟩, hX, h27⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hsl := segSl_of_vec hS hB.1.1.2.1
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hsl
  rw [← h21] at hsl
  have hix : ((regs .x14 ^^^ 18446744073709551615#64) + regs .x13).toNat + (regs .x13).toNat * (2 - 1) ≤ 23 := by
    rw [ix0_hd hCB.st]; have := hCB.d2; omega
  have hR := And.intro h2 (And.intro h18 (And.intro h9 (And.intro h22 h27)))
  rv_introT hR
  have hY := PLift.up (And.intro hB (And.intro hV (And.intro hsl (And.intro hS1 (And.intro hX hix)))))
  clear hB hV hS hsl hS1 hX hix
  rv_symT hp stop [200] with [hlim]
  obtain ⟨hB, hV, hsl, hS1, hX, hix⟩ := hY.down
  refine hloop _ _ ⟨⟨rfl, rfl, rfl, rfl, rc_addr _ _ _, rfl, by simp only [Tactic.rf]; decide, hsl, hB, hV, hS1⟩,
    hX, ?_⟩
  simp only [IxOk, Tactic.rf, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  omega

set_option rv_sym.heap true in
/-- The loop's head (`VerifyLayerT.l200`): no segment left (to 130), or on (103); the round constant's index check
    refuted by `IxOk`. -/
theorem l200B (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needP : Nat} (hnP : 720 + needP ≤ need)
    (hpb : Runtime.Aborts env p L.panicBoundsCheck.idx needP)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', False → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    {k : Nat}
    (hout : ∀ R M, G0B env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 260, ret, top⟩ :: rest, R, M⟩)
    (hok : ∀ R M, LIAB env L ret top regs m k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 206, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, LIB env L ret top regs m k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 200, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨h2, h18, h9, h8, h19, hk, hk1, hsl, hB, hV, hS1⟩, hX, hix⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hlim : env.stackLimit.toNat + 720 ≤ top.toNat := by omega
  have h23 : (R .x22).toNat ≤ 23 := by unfold IxOk at hix; omega
  have hR := And.intro h2 h18
  rv_introT hR
  have hY := PLift.up (And.intro hsl (And.intro hB (And.intro hV (And.intro hS1 (And.intro hX hix)))))
  clear hsl hB hV hS1 hX hix
  rv_symT hp stop [260, 206] with [hL, hlim] using [hpb]
  all_goals obtain ⟨hsl, hB, hV, hS1, hX, hix⟩ := hY.down
  · exact hout _ _ ⟨⟨rfl, rfl, hB, hV, hS1⟩, hX⟩
  · exfalso
    have := BitVec.lt_def.1 hc
    simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at this
    omega
  · exact hok _ _ ⟨⟨⟨rfl, rfl, h9, h8, h19, hk, hk1, hsl, hB, hV, hS1⟩, hc_1, BitVec.le_def.1 hc⟩, hX, hix⟩

/-- `Placed` at a later memory, `NEXT` no lower. -/
private theorem placed_mono_hd {env : Env} {M X : MachineState} {a : Word} {n : Nat}
    (h : Runtime.WinB.Placed env M a n) (hn : (env.next M).toNat ≤ (env.next X).toNat) :
    Runtime.WinB.Placed env X a n := by
  unfold Runtime.WinB.Placed at h ⊢
  omega

/-- `Placed` through a store into the frame. -/
private theorem placed_set_io {env : Env} {M : MachineState} {top c v a : Word} {n : Nat}
    (hc : 18446744073709550896 ≤ c.toNat) (hlim : env.stackLimit.toNat + 720 ≤ top.toNat) :
    Runtime.WinB.Placed env (M.setMem (top + c) v) a n = Runtime.WinB.Placed env M a n := by
  unfold Runtime.WinB.Placed
  rw [next_setMem_frame hc hlim]

set_option hygiene false in
/-- The bit sum's precondition read through the iterator's stores. -/
local macro "rd206" : tactic => `(tactic| (
  simp (disch := first | decide | omega | exact hlim | (apply claim_out hC hlim hnx; decide)) only [
    BitVec.add_assoc, BitVec.reduceAdd, Transcript.getMem_setMem_off, MachineState.getMem_setMem_eq,
    getMem_setMem_frame, placed_set_io]))

set_option rv_sym.heap true in
/-- One segment's sum with no abort (`VerifyLayerT.l206`): the bit sum's range end `64` within the claim's `1600`
    weights, its iterator and round constant on the stack, the claim and its weights `Placed`. -/
theorem l206B (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needR : Nat} (hnR : 720 + needR ≤ need)
    (hrs : RbW env p L.sumMapFilterRangeUsizeVeHdfe1ff21.idx needR) (hd : RcTab env L)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hCB : CtxB env regs m) {k : Nat}
    (hok : ∀ R M, LIBB env L ret top regs m k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 236, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, LIAB env L ret top regs m k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 206, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨⟨h2, h18, h9, h8, h19, hk, hk1, hsl, hB, hV, hS1⟩, h21, h22⟩, hX, hix⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hlim : env.stackLimit.toNat + 720 ≤ top.toNat := by omega
  have hnx : (env.next m).toNat ≤ env.heapEnd.toNat := le_trans hn0 hnM
  obtain ⟨wr, ar⟩ := rc_win hW hd (j := R .x22) (by omega)
  rw [← h19] at wr ar
  obtain ⟨⟨w0, a0⟩, ⟨w8, a8⟩⟩ := seg_dw hW hsl h21
  have hsl' := seg_step hsl h21
  have hCl := claim_keep hB hC (by omega)
  have hwt := tabW_of_vec hCl.2.2.2.2 hnM
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hwt
  have hcw : InWin env (regs .x15) 72 := hC.cC.1.sub (Nat.le_refl _) (by omega)
  have hca := hC.cC.2.1
  have hw16 : (M.getMem (regs .x15 + 64#64)).toNat = 1600 := by
    rw [claim_rdc hB hC (by omega) (c := 64#64) (by decide)]; exact hCB.wl
  have hwP := (vec_placed hCl.2.2.2.2 hnM (le_refl _))
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hwP
  have hcP : Runtime.WinB.Placed env M (regs .x15) 0x48 := by
    have := placed_mono_hd (Multilinear.OwnSliceB.placed_of_owned hC.oC (by omega)) hn0
    unfold Runtime.WinB.Placed at this ⊢
    omega
  have hR := And.intro h2 (And.intro h18 (And.intro h9 h8))
  rv_introT hR
  have hY := PLift.up (And.intro hB (And.intro hV (And.intro hS1 (And.intro hsl' (And.intro hwt (And.intro h19
    (And.intro hX (And.intro hix (And.intro hw16 (And.intro hwP hcP))))))))))
  clear hB hV hS1 hsl hsl' hCl hwt h19 hX hix hw16 hwP hcP
  rv_symT hp stop [236] with [hL, hlim] using [hrs]
  · exact wr
  · exact w0
  · exact w8
  all_goals obtain ⟨hB, hV, hS1, hsl', hwt, h19, hX, hix, hw16, hwP, hcP⟩ := hY.down
  · simp (disch := first | decide | omega | (apply claim_out hC hlim hnx; decide)) only [BitVec.add_assoc,
      BitVec.reduceAdd, MachineState.getMem_setMem_eq, getMem_setMem_frame]
    exact hwt
  · rd206
    simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    omega
  · rd206
    exact hwP
  have htop : 720 ≤ top.toNat := by omega
  have hB5 := base_slot' (a := top + 18446744073709551080#64) (v := regs .x15)
    (base_slot' (a := top + 18446744073709551072#64) (v := 64#64)
    (base_slot' (a := top + 18446744073709551064#64) (v := 0#64)
    (base_slot' (a := top + 18446744073709551056#64) (v := top + 18446744073709551456#64)
    (base_slot' (a := top + 18446744073709551456#64) (v := M.getMem (R .x19)) hB hC.tO hlim hnx (by tn) (by tn))
    hC.tO hlim hnx (by tn) (by tn)) hC.tO hlim hnx (by tn) (by tn)) hC.tO hlim hnx (by tn) (by tn))
    hC.tO hlim hnx (by tn) (by tn)
  have hg := keep1_2 _ (tag_lt hC hB5 htop)
  rw [tag_store hC hB hlim (by decide), tag_store hC hB hlim (by decide), tag_store hC hB hlim (by decide),
    tag_store hC hB hlim (by decide), tag_store hC hB hlim (by decide)] at hg
  obtain ⟨hB1, rd⟩ := base_none hB5 hC hlim hret1_14 hret1_17 hret1_15 keep1_1 keep1_2
  have hn1 : (env.next M).toNat ≤ (env.next m1).toNat := by
    have := hret1_14.1
    simp (disch := first | exact hlim | decide) only [next_setMem_frame] at this
    exact this
  exact hok _ _ ⟨⟨rfl, rfl, rfl, rfl, h19, dec_toNat hk hk1, hsl', hB1,
    vec_keep3 hV hn1 (by kept rd) (by kept rd) (by kept rd), Eq.trans (by kept rd) hS1.1,
    Eq.trans (by kept rd) hS1.2⟩, ⟨by have := hX.1; omega, hg.trans hX.2⟩, hix⟩

/-- The next segment's index `IxOk` with one segment fewer. -/
private theorem ix_step_hd {x d : Word} {k : Nat} (h : x.toNat + d.toNat * (k - 1) ≤ 23) (hk : 1 ≤ k - 1) :
    (x + d).toNat + d.toNat * (k - 1 - 1) ≤ 23 := by
  have e : k - 1 = (k - 1 - 1) + 1 := by omega
  rw [e, Nat.mul_succ] at h
  have : (x + d).toNat = x.toNat + d.toNat := by rw [BitVec.toNat_add]; omega
  omega

set_option rv_sym.heap true in
/-- The segment's weight times its sum (`VerifyLayerT.l236`), the cursors on: back to the loop's head with `k - 1`
    segments left and the index `depth` on, or past the loop. -/
theorem l236B (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needM : Nat} (hnM : 720 + needM ≤ need)
    (hmul : Transcript.SumcheckRoundPolyB.MulW env p L.mul.idx needM)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) {k : Nat}
    (hloop : ∀ R M, LIB env L ret top regs m (k - 1) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 200, ret, top⟩ :: rest, R, M⟩)
    (hout : ∀ R M, G0B env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 260, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, LIBB env L ret top regs m k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 236, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨h2, h18, h9, h8, h19, hk, hsl, hB, hV, hS1⟩, hX, hix⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hlim : env.stackLimit.toNat + 720 ≤ top.toNat := by omega
  have htop : 720 ≤ top.toNat := by omega
  have hR := And.intro h2 (And.intro h18 (And.intro h9 h8))
  rv_introT hR
  have hY := PLift.up (And.intro hB (And.intro hV (And.intro hS1 (And.intro hsl (And.intro h19
    (And.intro hX hix))))))
  clear hB hV hS1 hsl h19 hX hix
  rv_symT hp stop [200, 260] with [hL, hlim] using [hmul]
  all_goals
    obtain ⟨hB, hV, hS1, hsl, h19, hX, hix⟩ := hY.down
    obtain ⟨hB1, rd⟩ := base_none hB hC hlim hret1_14 hret1_19 hret1_15 keep1_1 keep1_2
    have hV1 := vec_keep3 hV hret1_14.1 (by kept0 rd) (by kept0 rd) (by kept0 rd)
    have hS2 : Saved1 top regs m1 := ⟨Eq.trans (by kept0 rd) hS1.1, Eq.trans (by kept0 rd) hS1.2⟩
    have hX1 : XB env regs m cB m1 := ⟨by have := hX.1; have := hret1_18; omega,
      (keep1_2 _ (tag_lt hC hB htop)).trans hX.2⟩
  · have h27 : (R .x27).toNat = k - 1 := by omega
    have hk1 : 1 ≤ k - 1 := by
      have : (R .x27).toNat ≠ 0 := fun h => hc (BitVec.eq_of_toNat_eq (by simpa using h))
      omega
    refine hloop _ _ ⟨⟨rfl, rfl, rfl, rfl, ?_, h27, hk1, by rw [sub16]; exact hsl, hB1, hV1, hS2⟩, hX1, ?_⟩
    · rw [h19]; exact rc_step _ _ _
    · exact ix_step_hd hix hk1
  · exact hout _ _ ⟨⟨rfl, rfl, hB1, hV1, hS2⟩, hX1⟩

set_option rv_sym.heap true in
/-- **The loop over the segments with no abort**, `k` left (`Total.loop` on `k`). -/
theorem loopB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needP needR needM : Nat} (hnP : 720 + needP ≤ need) (hnR : 720 + needR ≤ need)
    (hnM : 720 + needM ≤ need) (hpb : Runtime.Aborts env p L.panicBoundsCheck.idx needP)
    (hrs : RbW env p L.sumMapFilterRangeUsizeVeHdfe1ff21.idx needR) (hd : RcTab env L)
    (hmul : Transcript.SumcheckRoundPolyB.MulW env p L.mul.idx needM)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', False → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hCB : CtxB env regs m)
    (hout : ∀ R M, G0B env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 260, ret, top⟩ :: rest, R, M⟩) :
    ∀ k R M, LIB env L ret top regs m k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 200, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) (fun k R M => LIB env L ret top regs m k R M) fun k R M hI ih => ?_
  have hk1 := hI.1.2.2.2.2.2.2.1
  exact l200B env p i L hp hL hnP hpb hstop hstk hal hW hout
    (l206B env p i L hp hL hnR hrs hd hstk hal hW hC hCB
      (l236B env p i L hp hL hnM hmul hstk hal hW hC (fun R' M' h => ih (k - 1) R' M' (by omega) h) hout)) R M hI

set_option rv_sym.heap true in
/-- `claim.mu`'s length (`VerifyLayerT.p260`). -/
theorem p260B (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hlim : env.stackLimit.toNat + 720 ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m)
    (hok : ∀ R M, ((G0 env ret top regs m R M ∧ R .x27 = regs .x15) ∧ R .x11 = m.getMem (regs .x15 + 16#64)) ∧
      XB env regs m cB M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 264, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, G0B env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 260, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨h2, h18, hB, hV, hS1⟩, hX⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have e16 := claim_rdc hB hC (by omega) (c := 16#64) (by decide)
  obtain ⟨w16, a16⟩ := claim_dw hC hW (c := 16#64) (by decide) (by decide)
  have hR := And.intro h2 h18
  rv_introT hR
  have hY := PLift.up (And.intro hB (And.intro hV (And.intro hS1 hX)))
  clear hB hV hS1 hX
  rv_symT hp stop [264] with [hlim]
  obtain ⟨hB, hV, hS1, hX⟩ := hY.down
  exact hok _ _ ⟨⟨⟨⟨rfl, rfl, hB, hV, hS1⟩, rfl⟩, e16⟩, hX⟩

/-- `VerifyLayerT.S266` and `XB` within `cB`. -/
def S266B (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word) (M : MachineState) :
    Prop :=
  S266 env ret top regs m R M ∧ XB env regs m cB M

-- The claim word's window `omega` runs over the claim's disjunctive window (heap or stack) and the other parts'
-- facts in context; one load exceeds the default here.
set_option maxHeartbeats 330000 in
set_option rv_sym.heap true in
/-- `claim.mu`'s pointer (`VerifyLayerT.p264`). -/
theorem p264B (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hlim : env.stackLimit.toNat + 720 ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m)
    (hok : ∀ R M, S266B env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 266, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, ((G0 env ret top regs m R M ∧ R .x27 = regs .x15) ∧ R .x11 = m.getMem (regs .x15 + 16#64)) ∧
      XB env regs m cB M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 264, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨⟨⟨h2, h18, hB, hV, hS1⟩, h27⟩, h11⟩, hX⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have e8 := claim_rdc hB hC (by omega) (c := 8#64) (by decide)
  obtain ⟨w8, a8⟩ := claim_dw hC hW (c := 8#64) (by decide) (by decide)
  have hR := And.intro h2 (And.intro h18 h27)
  rv_introT hR
  have hY := PLift.up (And.intro hB (And.intro hV (And.intro hS1 (And.intro h11 hX))))
  clear hB hV hS1 h11 hX
  rv_symT hp stop [266] with [hlim]
  obtain ⟨hB, hV, hS1, h11, hX⟩ := hY.down
  refine hok _ _ ⟨⟨rfl, rfl, rfl, ?_, ?_, hB, hV, hS1⟩, hX⟩
  · simp only [Tactic.rf]; exact h11
  · simp only [Tactic.rf]; exact e8

/-- `VerifyLayerT.S274` and `XB` within `cB`. -/
def S274B (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word) (M : MachineState) :
    Prop :=
  S274 env ret top regs m R M ∧ XB env regs m cB M

set_option rv_sym.heap true in
/-- `kappa = E::sum(claim.mu)` (`VerifyLayerT.p266`), keeping `NEXT`. -/
theorem p266B (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needE : Nat} (hnE : 720 + needE ≤ need)
    (hes : Transcript.SumcheckRoundPolyB.SumW env p L.sumCopiedIterE.idx needE)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m)
    (hok : ∀ R M, S274B env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 274, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, S266B env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 266, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨h2, h18, h27, h11, h10, hB, hV, hS1⟩, hX⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hlim : env.stackLimit.toNat + 720 ≤ top.toNat := by omega
  have htop : 720 ≤ top.toNat := by omega
  have hsv := sum_vec' hC.cC.2.2.1 (le_trans hn0 hnM)
  have hes' := hes (m.getMem (regs .x15 + 16#64))
  have hpre : m.getMem (regs .x15 + 16#64) = 0#64 ∨
      env.Live M (R .x10) (16 * (m.getMem (regs .x15 + 16#64)).toNat) ∧
      InWin env (R .x10) (16 * (m.getMem (regs .x15 + 16#64)).toNat) ∧ (R .x10).toNat % 8 = 0 := by
    rcases hsv with h0 | ⟨hl, hw, ha⟩
    · exact .inl h0
    · refine .inr ⟨?_, by rw [h10]; exact hw, by rw [h10]; exact ha⟩
      rw [h10]; unfold Env.Live at hl ⊢; omega
  have hR := And.intro h2 (And.intro h18 h27)
  rv_introT hR
  have hY := PLift.up (And.intro hB (And.intro hV (And.intro hS1 (And.intro hpre (And.intro h11 hX)))))
  clear hB hV hS1 hsv h10 h11 hpre hX
  rv_symT hp stop [274] with [hL, hlim] using [hes']
  all_goals obtain ⟨hB, hV, hS1, hpre, h11, hX⟩ := hY.down
  · rw [h11]
  · exact hpre
  obtain ⟨hB1, rd⟩ := base_none hB hC hlim hret1_14 hret1_17 hret1_15 keep1_1 keep1_2
  exact hok _ _ ⟨⟨rfl, rfl, rfl, hB1, vec_keep3 hV hret1_14.1 (by kept0 rd) (by kept0 rd) (by kept0 rd),
    Eq.trans (by kept0 rd) hS1.1, Eq.trans (by kept0 rd) hS1.2⟩,
    ⟨by have := hX.1; have := hret1_16; omega, (keep1_2 _ (tag_lt hC hB htop)).trans hX.2⟩⟩

/-- `VerifyLayerT.S286` and `XB` within `cB`. -/
def S286B (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word) (M : MachineState) :
    Prop :=
  S286 env ret top regs m R M ∧ XB env regs m cB M

set_option rv_sym.heap true in
/-- `iota * kappa` (`VerifyLayerT.p274`), keeping `NEXT`. -/
theorem p274B (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needM : Nat} (hnM : 720 + needM ≤ need)
    (hmul : Transcript.SumcheckRoundPolyB.MulW env p L.mul.idx needM)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m)
    (hok : ∀ R M, S286B env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 286, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, S274B env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 274, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨h2, h18, h27, hB, hV, hS1⟩, hX⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hlim : env.stackLimit.toNat + 720 ≤ top.toNat := by omega
  have htop : 720 ≤ top.toNat := by omega
  have hR := And.intro h2 (And.intro h18 h27)
  rv_introT hR
  have hY := PLift.up (And.intro hB (And.intro hV (And.intro hS1 hX)))
  clear hB hV hS1 hX
  rv_symT hp stop [286] with [hL, hlim] using [hmul]
  obtain ⟨hB, hV, hS1, hX⟩ := hY.down
  obtain ⟨hB1, rd⟩ := base_none hB hC hlim hret1_14 hret1_19 hret1_15 keep1_1 keep1_2
  exact hok _ _ ⟨⟨rfl, rfl, rfl, hB1, vec_keep3 hV hret1_14.1 (by kept0 rd) (by kept0 rd) (by kept0 rd),
    Eq.trans (by kept0 rd) hS1.1, Eq.trans (by kept0 rd) hS1.2⟩,
    ⟨by have := hX.1; have := hret1_18; omega, (keep1_2 _ (tag_lt hC hB htop)).trans hX.2⟩⟩

-- One load of the claim's words (see `p264B`).
set_option maxHeartbeats 600000 in
set_option rv_sym.heap true in
/-- The product check's first limb (`VerifyLayerT.p286`): `Err` (274) or on (147). -/
theorem p286B (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hlim : env.stackLimit.toNat + 720 ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m)
    (herr : ∀ R M, R .x2 = top + 18446744073709550896#64 ∧ BaseM env ret top regs m M ∧ Saved1 top regs M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 548, ret, top⟩ :: rest, R, M⟩)
    (hok : ∀ R M, S286B env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 294, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, S286B env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 286, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨h2, h18, h27, hB, hV, hS1⟩, hX⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  obtain ⟨w72, a72⟩ := claim_dw hC hW (c := 72#64) (by decide) (by decide)
  have hR := And.intro h2 (And.intro h18 h27)
  rv_introT hR
  have hY := PLift.up (And.intro hB (And.intro hV (And.intro hS1 hX)))
  clear hB hV hS1 hX
  rv_symT hp stop [548, 294] with [hlim]
  all_goals obtain ⟨hB, hV, hS1, hX⟩ := hY.down
  · exact herr _ _ ⟨rfl, hB, hS1⟩
  · exact hok _ _ ⟨⟨rfl, rfl, rfl, hB, hV, hS1⟩, hX⟩

-- One load of the claim's words (see `p264B`).
set_option maxHeartbeats 600000 in
set_option rv_sym.heap true in
/-- The product check's second limb (`VerifyLayerT.p294`): `Err` (274), or on to the grind (153) with `G1B`. -/
theorem p294B (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hlim : env.stackLimit.toNat + 720 ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m)
    (herr : ∀ R M, R .x2 = top + 18446744073709550896#64 ∧ BaseM env ret top regs m M ∧ Saved1 top regs M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 548, ret, top⟩ :: rest, R, M⟩)
    (hok : ∀ R M, G1B env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 306, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, S286B env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 294, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨h2, h18, h27, hB, hV, hS1⟩, hX⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  obtain ⟨w80, a80⟩ := claim_dw hC hW (c := 80#64) (by decide) (by decide)
  have hR := And.intro h2 (And.intro h18 h27)
  rv_introT hR
  have hY := PLift.up (And.intro hB (And.intro hV (And.intro hS1 hX)))
  clear hB hV hS1 hX
  rv_symT hp stop [548, 306] with [hlim]
  all_goals obtain ⟨hB, hV, hS1, hX⟩ := hY.down
  · exact herr _ _ ⟨rfl, hB, hS1⟩
  · exact hok _ _ ⟨⟨rfl, hS1.1, hS1.2, rfl, hB, hV⟩, hX⟩

set_option rv_sym.heap true in
/-- `Err(KeccakProduct)` into the result (`VerifyLayerT.e548`), to `ret_okB`'s return. -/
theorem e548B (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hlim : env.stackLimit.toNat + 720 ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hret : RetB env p i Q ret top rest regs m) :
    ∀ R M, R .x2 = top + 18446744073709550896#64 ∧ BaseM env ret top regs m M ∧ Saved1 top regs M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 548, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨h2, hB, hS1⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hwS := hC.wS
  have haS := hC.aS
  have hlS := hwS.lt
  obtain ⟨w0, a0⟩ := hwS.dword hW haS (x := regs .x10) (o := 0) (by omega) (by omega) (by omega)
  obtain ⟨w8, a8⟩ := hwS.dword hW haS (x := regs .x10 + 8#64) (o := 8) (toNat_add_ofNat (by omega)) (by omega)
    (by omega)
  rw [← hS1.1] at w0 a0 w8 a8
  rv_introT h2
  rv_symT hp stop [866] with [hlim]
  rw [hS1.1]
  obtain ⟨b1, -⟩ := base_out (x := regs .x10) (v := 18446744073709551615#64) hB hC hlim (Nat.le_refl _)
    (by omega)
  obtain ⟨b2, -⟩ := base_out (x := regs .x10 + 8#64) (v := 22#64) b1 hC hlim
    (by rw [toNat_add_ofNat (by omega)]; omega) (by rw [toNat_add_ofNat (by omega)]; omega)
  have ht := tag_keep (k := 8) (v := 22#64) (MachineState.getMem_setMem_eq (s := M) (a := regs .x10)
    (v := 18446744073709551615#64)) (by omega) (by omega) (by omega)
  exact hret _ _ ⟨rfl, b2, fun h => absurd ht h, fun h => absurd ht h⟩

/-- **From the entry's `next_scalars` (instruction 20) to the first grind (153) with no abort**: the parts
    composed, every `Err` stored into the result and returned through `hret`. -/
theorem headB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needN needR needK needF needP needRb needM needEs : Nat}
    (hnN : 720 + needN ≤ need) (hnR : 720 + needR ≤ need) (hnK : 720 + needK ≤ need) (hnF : 720 + needF ≤ need)
    (hnP : 720 + needP ≤ need) (hnRb : 720 + needRb ≤ need) (hnM : 720 + needM ≤ need)
    (hnEs : 720 + needEs ≤ need)
    (hns : NsW env p L.nextScalars.idx needN) (hsr : SrW env p L.sumMapRangeUsizeVerifyLayerClosure0.idx needR)
    (hek : OpenB.EkW env p L.eqKernel.idx needK) (hsf : Runtime.Aborts env p L.sliceIndexFail.idx needF)
    (hpb : Runtime.Aborts env p L.panicBoundsCheck.idx needP)
    (hrs : RbW env p L.sumMapFilterRangeUsizeVeHdfe1ff21.idx needRb)
    (hmul : Transcript.SumcheckRoundPolyB.MulW env p L.mul.idx needM)
    (hes : Transcript.SumcheckRoundPolyB.SumW env p L.sumCopiedIterE.idx needEs) (hd : VerifyLayerT.RcTab env L)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', False → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hCB : CtxB env regs m) (hret : RetB env p i Q ret top rest regs m)
    (hG1 : ∀ R M, G1B env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 306, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, VerifyLayerT.ERegs top regs R ∧ BaseM env ret top regs m M ∧ XB env regs m 0 M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 40, ret, top⟩ :: rest, R, M⟩ := by
  have hlim : env.stackLimit.toNat + 720 ≤ top.toNat := by omega
  have he548 := e548B env p i L hp hlim hal hW hC hret
  have h260 := p260B env p i L hp hlim hal hW hC (p264B env p i L hp hlim hal hW hC
    (p266B env p i L hp hL hnEs hes hstk hal hW hC (p274B env p i L hp hL hnM hmul hstk hal hW hC
      (p286B env p i L hp hlim hal hW hC he548 (p294B env p i L hp hlim hal hW hC he548 hG1)))))
  have hlp := loopB env p i L hp hL hnP hnRb hnM hpb hrs hd hmul hstop hstk hal hW hC hCB h260
  have h112 := p112B env p i L hp hlim hal hW hC hCB (p174B env p i L hp hlim hal hW hCB fun R M h => hlp _ R M h)
  have h68 := p68B env p i L hp hL hnR hsr hstk hal hW hC hCB
    (p86B env p i L hp hL hnF hsf hstop hstk hal hW hC hCB (p98B env p i L hp hL hnK hek hstk hal hW hC hCB h112))
  exact p40B env p i L hp hL hnN hns hstk hal hW hC hCB (e148B env p i L hp hlim hW hC hret)
    (p58B env p i L hp hlim hal hW hC h68 hG1)

end Rv64mc.Proof.Keccak.VerifyLayerB
