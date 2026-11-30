/-
  Rv64mc.Proof.Bus.GkrB.Children

  The layer's children in `verify_gkr_grand_products` with no abort (`GkrT.Shunt` and `GkrT.Children`): the shunt's
  `next` through its second contract (`ss_sealedB`: no ground challenge waiting, the count `1 << step` at most `4`,
  within `bSs`, the tag kept `0`, the vector's length at most `4`), the first `next` and `alloc(96)` (`c1_okB`), the
  collecting loop (`ch_loopB`, `ch_pushB`), composed in `ch_okB` from `SInvB` to `DInvB`. The loop's head (`CInvB`)
  carries `LX` within `c2 + 103 + k * bSs` after `k` shunt calls, and the children's lengths (`ChLen`).
  `do_reserve_and_handle` and `handle_error` are never reached.

  ## Main definitions

  * `SsPreB`, `SsPostB`, `CInvB`

  ## Main results

  * `ss_sealedB`, `c1_okB`, `ch_pushB`, `ch_loopB`, `ch_okB`
-/

import Rv64mc.Proof.Bus.GkrB.Defs

namespace Rv64mc.Proof.Bus.GkrB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript.TranscriptOkB (Ground StreamPlaced)
open Rv64mc.Proof.Bus.GkrT (Ctx BaseM VecOk SInv DInv CInv Core Blk ChOk BQ SsPre SsPost SsOut FKeepP HKeep
  frs base_post fkeepP_of hkeep_of vecOk_of fk_ss kp_above base_none bs_slot bq_base bq_slot bq_fresh bq_fresh0
  rd_set rd_qf rd_qf0 rd_fq rd_fq0 rd_q0 rd_0q rd_qq next_slot next_q next_q0 tr_low chOk_push)
open Rv64mc.Gen.Verifier.Bus.VerifyGkrGrandProducts (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

set_option hygiene false in
/-- `BaseM` across a chain of stores into the frame below the slots. -/
local macro "bmf" : tactic => `(tactic| repeat (refine bs_slot hC.tO hlim (by decide) (by decide) ?_))

variable {env : Env} {ret top : Word} {regs : Reg → Word} {m M : MachineState}

/-! ### Budgets and shared facts -/

/-- The children's running bounds: `k ≤ 3` shunt calls after the first and `alloc(96)` within `c3`. -/
private theorem ch_bud (d k : Nat) (hk : k ≤ 3) :
    c2 d + 103 + k * bSs + bSs ≤ c3 d ∧ c2 d + bSs ≤ c3 d ∧ c2 d + bSs + 103 ≤ c3 d ∧ c3 d ≤ pL d := by
  have : k * bSs ≤ 3 * bSs := Nat.mul_le_mul_right _ hk
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [c3, pL, c6, c5, c4] <;> omega

/-- A call's room from the running bound. -/
private theorem ch_fit {N N0 C b P hE : Nat} (hN : N ≤ N0 + C) (hc : C + b ≤ P) (hr : N0 + P ≤ hE) :
    N + b ≤ hE := by
  omega

/-- The count `1 << x` at a step word of at most `2` is at most `4`. -/
private theorem ch_cnt {x : Word} (h : x.toNat ≤ 2) : (1#64 <<< (x &&& 63#64).toNat).toNat ≤ 4 := by
  have : (x &&& 63#64).toNat ≤ 2 := by rw [BitVec.toNat_and]; exact le_trans Nat.and_le_left h
  generalize (x &&& 63#64).toNat = n at this
  rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2) with rfl | rfl | rfl <;> decide

/-- The step word is at most `2`. -/
private theorem ch_step {layer : Word} : (2#64 - (layer &&& 1#64)).toNat ≤ 2 := by
  rcases step_mem (layer := layer) with h | h <;> omega

/-- The tag through a store into a block the function allocated. -/
private theorem tag_q {X : MachineState} {q v : Word} {n k : Nat} (hO : OwnedT env m top (regs .x12))
    (hlim : env.stackLimit.toNat + 416 ≤ top.toNat) (hq0 : (env.next m).toNat ≤ q.toNat)
    (hq : q.toNat + n ≤ env.heapEnd.toNat) (hk : k + 8 ≤ n) :
    (X.setMem (q + BitVec.ofNat 64 k) v).getMem (regs .x12) = X.getMem (regs .x12) := by
  have hlay := env.layout
  have := env.heapEnd.isLt
  have h1 := hO.1.1
  simp only [Layouts.Transcript.byteSize] at h1
  refine rd_set ?_
  rw [toNat_add_ofNat (by omega)]
  rcases h1 with h | h <;> omega

/-- The tag through a store at a block's start the function allocated. -/
private theorem tag_q0 {X : MachineState} {q v : Word} {n : Nat} (hO : OwnedT env m top (regs .x12))
    (hlim : env.stackLimit.toNat + 416 ≤ top.toNat) (hq0 : (env.next m).toNat ≤ q.toNat)
    (hq : q.toNat + n ≤ env.heapEnd.toNat) (hn : 8 ≤ n) :
    (X.setMem q v).getMem (regs .x12) = X.getMem (regs .x12) := by
  have hlay := env.layout
  have h1 := hO.1.1
  simp only [Layouts.Transcript.byteSize] at h1
  refine rd_set ?_
  rcases h1 with h | h <;> omega

/-- The tag through a call keeping memory below its `NEXT` and from the frame's stack pointer. -/
private theorem tag_none {X Y : MachineState} (hO : OwnedT env m top (regs .x12)) (hB : BaseM env ret top regs m X)
    (hk : ∀ a : Word, (a.toNat < (env.next X).toNat ∨ top.toNat - 416 ≤ a.toNat) → Y.getMem a = X.getMem a) :
    Y.getMem (regs .x12) = X.getMem (regs .x12) := by
  have := hB.1.1.1
  refine hk _ ?_
  rcases (tr_low hO hB).1 with h | h
  · exact .inl (by omega)
  · exact .inr (by omega)

/-- The first `k` children's lengths kept by a memory agreeing on them. -/
private theorem chLen_keep {M' : MachineState} {q : Word} {k : Nat} (h : ChLen M q k)
    (hk : ∀ j, j < k → M'.getMem (q + BitVec.ofNat 64 (24 * j + 16)) = M.getMem (q + BitVec.ofNat 64 (24 * j + 16))) :
    ChLen M' q k := fun j hj => by rw [hk j hj]; exact h j hj

/-- **A child's length pushed**: the three stores at `24 k` and a store into the frame keep the earlier lengths and
    add the new one's. -/
private theorem chLen_push {M1 : MachineState} {q c v0 v1 v2 w : Word} {k : Nat}
    (hq : q.toNat + 96 ≤ env.heapEnd.toNat) (hlim : env.stackLimit.toNat + 416 ≤ top.toNat)
    (hc1 : 18446744073709551200 ≤ c.toNat) (hk : k < 3) (h : ChLen M1 q k) (hN : v2.toNat ≤ 4) :
    ChLen ((((M1.setMem (q + BitVec.ofNat 64 (24 * k + 16)) v2).setMem (q + BitVec.ofNat 64 (24 * k + 8)) v1).setMem
      (q + BitVec.ofNat 64 (24 * k)) v0).setMem (top + c) w) q (k + 1) := by
  have hqw : q.toNat + 96 < 2 ^ 64 := by have := env.heapEnd.isLt; omega
  intro j hj
  rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
  · rw [rd_fq hq hlim (by omega) hc1, rd_qq hqw (by omega) (by omega) (by omega),
      rd_qq hqw (by omega) (by omega) (by omega), rd_qq hqw (by omega) (by omega) (by omega)]
    exact h j hj
  · rw [rd_fq hq hlim (by omega) hc1, rd_qq hqw (by omega) (by omega) (by omega),
      rd_qq hqw (by omega) (by omega) (by omega), MachineState.getMem_setMem_eq]
    exact hN

/-- `alloc`'s room, sealed so that the executor leaves it to the proof. -/
@[irreducible] private def FitsCh (env : Env) (B : (Reg → Word) → MachineState → Nat) (regs : Reg → Word)
    (m : MachineState) : Prop :=
  Fits env B regs m

/-! ### The shunt's `next` with no abort -/

/-- The shunt's `next` at a call with no abort, sealed: `SsPre`, the tag `0`, the step word at most `2`, the room
    for `bSs`. -/
@[irreducible] def SsPreB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (S H : Word)
    (r : Reg → Word) (M' : MachineState) : Prop :=
  SsPre env ret top regs m S H r M' ∧ M'.getMem (regs .x12) = 0#64 ∧
    (M'.getMem (top + 18446744073709551304#64)).toNat ≤ 2 ∧ (env.next M').toNat + bSs ≤ env.heapEnd.toNat

/-- After the shunt's `next` with no abort, sealed: `SsPost`, within `bSs`, the tag `0`, unless `None` the vector's
    length at most `4`. -/
@[irreducible] def SsPostB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (S H : Word)
    (r : Reg → Word) (M' : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  SsPost env ret top regs m S H r M' r' m' ∧ (env.next m').toNat ≤ (env.next M').toNat + bSs ∧
    m'.getMem (regs .x12) = 0#64 ∧
    (m'.getMem S ≠ 18446744073709551615#64 → (m'.getMem (S + 16#64)).toNat ≤ 4)

/-- **The shunt's `next` at a call with no abort**, from `SsPreB` to `SsPostB` (`GkrT.ss_sealed`'s frame). -/
theorem ss_sealedB {p : Lprog (Op Reg) Reg} {j needN : Nat} (hss : SsW env p j needN) (hC : Ctx env top regs m)
    (hCB : CtxB env regs m) (hlim : env.stackLimit.toNat + 416 ≤ top.toNat) (htop : top.toNat ≤ 0xc0000000)
    (hal : top.toNat % 16 = 0) {S H : Word} (kS kH : Nat)
    (eS : S.toNat = top.toNat - 416 + kS) (eH : H.toNat = top.toNat - 416 + kH) (hkS : kS + 24 + 104 ≤ 416)
    (hkH : kH + 40 + 104 ≤ 416) (aS : kS % 8 = 0) (aH : kH % 8 = 0) (apSH : kS + 24 ≤ kH ∨ kH + 40 ≤ kS)
    (apRH : 248 + 16 ≤ kH ∨ kH + 40 ≤ 248) :
    HoldsT env p j needN (SsPreB env ret top regs m S H) (SsPostB env ret top regs m S H) ShuntScalarsT.OutT := by
  have hO := hC.tO
  have eR : (top + 18446744073709551448#64).toNat = top.toNat - 168 := by tn
  have eW : (top + 18446744073709551304#64).toNat = top.toNat - 312 := by tn
  have e16 : (H + 16#64).toNat = H.toNat + 16 := toNat_add_ofNat (by omega)
  refine Isa.TContract.mono hss (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP⟩, hc⟩ => ?_)
    (fun _ _ _ _ _ _ _ h => h)
  · unfold SsPreB at hcp
    obtain ⟨hcp, hg, hs2, hfit⟩ := hcp
    unfold SsPre at hcp
    obtain ⟨e2, e10, e11, hT, hW8, hR32, hB⟩ := hcp
    obtain ⟨hwH, hoH, hapH1, hapH2⟩ := frs hO hB hlim htop (a := H) (n := 40) (by omega) (by omega)
    obtain ⟨hwS, hoS, hapS1, hapS2⟩ := frs hO hB hlim htop (a := S) (n := 24) (by omega) (by omega)
    obtain ⟨hwR, hoR, hapR1, hapR2⟩ := frs hO hB hlim htop (a := top + 18446744073709551448#64) (n := 16)
      (by omega) (by omega)
    obtain ⟨-, hoW, -, -⟩ := frs hO hB hlim htop (a := top + 18446744073709551304#64) (n := 8)
      (by omega) (by omega)
    have hb : ShuntScalarsB.shuntBudget r M' ≤ bSs := by
      unfold ShuntScalarsB.shuntBudget ShuntScalarsB.shuntCount
      rw [e11, hW8]
      exact ss_le (ch_cnt hs2)
    have hfit' : Fits env ShuntScalarsB.shuntBudget r M' := Nat.le_trans (Nat.add_le_add_left hb _) hfit
    unfold ShuntScalarsB.PreB ShuntScalarsT.PreT ShuntScalarsT.ObjT
    rw [e2, e10, e11, hT, hW8, hR32]
    refine ⟨⟨hB.2.1, hB.2.2.1.mono (by tn), ⟨hwH, by omega, hoH, hapH1, hapH2⟩, ⟨hwS, by omega, hoS, hapS1, hapS2⟩,
      ?_, ⟨hwR, by omega, hoR, hapR1, hapR2⟩, ?_, .inr ⟨by omega, by omega⟩, by omega⟩, hg,
      sp_at hCB hC hB hlim, hoW, hfit'⟩
    · unfold Apart; omega
    · unfold Apart; omega
  · have he := hpre.1.1
    have hcp := hpre.1.2.2.2.2.1
    unfold SsPreB at hcp
    obtain ⟨hcp, -, hs2, -⟩ := hcp
    unfold SsPre at hcp
    obtain ⟨e2, e10, e11, hT, hW8, hR32, hB⟩ := hcp
    have e2' : top' = top + 18446744073709551200#64 := he.2.symm.trans e2
    subst e2'
    have hc4 : (ShuntScalarsB.shuntCount r M').toNat ≤ 4 := by
      unfold ShuntScalarsB.shuntCount
      rw [e11, hW8]
      exact ch_cnt hs2
    have hb : ShuntScalarsB.shuntBudget r M' ≤ bSs := by
      unfold ShuntScalarsB.shuntBudget
      exact ss_le hc4
    refine ⟨⟨ha, hf, hst, ?_⟩, hc⟩
    unfold SsPostB SsPost
    obtain ⟨⟨⟨⟨hTT, -, -, hA1, hA2, hA3⟩, hG⟩, hL⟩, hN⟩ := hP
    rw [e11, hT] at hTT hG
    simp only [e10, e11] at hA1 hA2 hA3
    unfold ShuntScalarsBL.LenOkS at hL
    rw [e10] at hL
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
    refine ⟨⟨base_post hB hlim hf hc hst (fun a h => ?_) hTT.1, fkeepP_of hO hB hlim hf ho,
      hkeep_of hO hB hlim hf fun a h => ?_, hA1, hA2, fun h => vecOk_of (hA3 h)⟩, by omega, hG,
      fun h => le_trans (hL h) hc4⟩
    · rcases ho a h with h | h | h
      · unfold SsOut at h; exact .inl (by omega)
      · exact .inr (.inl h)
      · exact .inr (.inr h)
    · rcases ho a h with h | h | h
      · unfold SsOut at h; exact .inl (by omega)
      · exact .inr (.inl h)
      · exact .inr (.inr h)

/-! ### The children -/

/-- **The children's loop head with no abort** (instruction 181), `k` collected: `CInv`, `LX` within
    `c2 + 103 + k * bSs` (the first shunt call, `alloc(96)`, then `k - 1` more calls), the challenges' length, the
    children's lengths. -/
def CInvB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (N0 : Nat) (layer : Word) (k : Nat)
    (R : Reg → Word) (M : MachineState) : Prop :=
  CInv env ret top regs m layer k R M ∧ LX env top regs N0 layer (c2 (dN regs) + 103 + k * bSs) M ∧
    (R .x25).toNat + layer.toNat = dN regs ∧ ChLen M (R .x24) k

set_option hygiene false in
/-- The tag through stores into the frame (`hBt`) and into the block `q` (`hq0`, `hQ`). -/
local macro "tgq" : tactic => `(tactic| ((try simp only [BitVec.add_assoc, BitVec.reduceAdd]) <;>
  simp (disch := first | decide | omega) only [tag_slot hC.tO hBt hlim, tag_q hC.tO hlim hq0 hQ,
    tag_q0 hC.tO hlim hq0 hQ]))

set_option hygiene false in
/-- The tag through stores into the frame (`hBt`). -/
local macro "tgf" : tactic => `(tactic| ((try simp only [BitVec.add_assoc, BitVec.reduceAdd]) <;>
  simp (disch := decide) only [tag_slot hC.tO hBt hlim]))

set_option rv_sym.heap true in
/-- **The shunt set up, its first `next` with no abort** (`GkrT.c1_ok`): from `sumcheck`'s `Ok` (instruction 123) to
    no children (202) or the children's loop with the first one (181); `alloc(96)` within the layer's room. -/
theorem c1_okB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needN needA : Nat} (hnN : 416 + needN ≤ need) (hnA : 416 + needA ≤ need)
    (hss : SsW env p L.genericShuntMapRangeUsizH358d5da0_AsIterator_Next.idx needN)
    (hal : AlW env p L.alloc.idx needA)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hCB : CtxB env regs m) (layer : Word) (N0 : Nat)
    (hD : ∀ R M, DInvB env ret top regs m N0 layer 0 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 404, ret, top⟩ :: rest, R, M⟩)
    (hL1 : ∀ R M, CInvB env ret top regs m N0 layer 1 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 362, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, SInvB env ret top regs m N0 layer R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 246, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨h2, h8, h9, hl0, h18, h19, hB, h30, h68, hV⟩, hLX, hlen⟩
  have hlim : env.stackLimit.toNat + 416 ≤ top.toNat := by omega
  have hss' := ss_sealedB (ret := ret) hss hC hCB hlim hW.top_le h16 (S := top + 18446744073709551464#64)
    (H := top + 18446744073709551384#64) 264 184 (by tn) (by tn) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega)
  have hac : HoldsT env p L.alloc.idx needA
      (fun regs m => AllocPre regs m ∧ FitsCh env Runtime.AllocB.allocBudget regs m)
      (fun regs m r' m' => AllocPost env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + Runtime.AllocB.allocBudget regs m) := by
    unfold FitsCh; exact hal
  have hroom := lx_fit hLX hl0
  have hR : R .x2 = top + 18446744073709551200#64 ∧ R .x8 = regs .x10 ∧ R .x9 = layer ∧ R .x18 = regs .x12 ∧
    R .x19 = 18446744073709551615#64 := ⟨h2, h8, h9, h18, h19⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hge : 268435456 ≤ (env.next M).toNat := by have := hW.next_ge; omega
  have hX := PLift.up (And.intro hB (And.intro h30 (And.intro h68 (And.intro hV (And.intro hLX
    (And.intro hlen hroom))))))
  clear hB h2 h8 h9 h18 h19 h30 h68 hV hLX hlen hroom
  rv_introT hR
  rv_symT hp stop [362, 404] with [hL, hlim] using [hss', hac]
  · obtain ⟨hB, -, h68, -, hLX, -, hroom⟩ := hX.down
    have hBt := hB
    unfold SsPreB SsPre
    refine ⟨⟨rfl, rfl, rfl, by rdf, by rdf, by rdf, ?_⟩, ?_, ?_, ?_⟩
    · bmf
      exact hB
    · tgf; exact hLX.2.1
    · rdf; rw [h68]; exact ch_step
    · nxf
      exact ch_fit hLX.1 (by have := ch_bud (dN regs) 0 (by omega); omega) hroom
  · unfold SsPostB SsPost at hret1_16
    obtain ⟨⟨b1, f1, -, -, -, -⟩, hN1, hG1, -⟩ := hret1_16
    obtain ⟨hB, h30, h68, hV, hLX, hlen, hroom⟩ := hX.down
    have hBt := hB
    have g1 := hret1_14.1
    simp (disch := decide) only [next_slot hlim] at hN1
    refine hD _ _ ⟨⟨rfl, rfl, rfl, hl0, rfl, rfl, rfl, by omega, ⟨?_, ?_, ?_, ?_⟩, .inl rfl,
      fun j hj => absurd hj (by omega)⟩, ⟨?_, ?_, ?_, hLX.2.2.2⟩, hlen, fun j hj => absurd hj (by omega)⟩
    · bmf; exact b1
    · rdf; rw [fk_ss f1 hlim (by decide) (by decide) (by decide) (by decide) (by decide)]; rdf; exact h30
    · rdf; rw [fk_ss f1 hlim (by decide) (by decide) (by decide) (by decide) (by decide)]; rdf; exact h68
    · rdf; rw [fk_ss f1 hlim (by decide) (by decide) (by decide) (by decide) (by decide)]; rdf
      refine hV.mono ?_
      nxf
      simp (disch := decide) only [next_slot hlim] at g1
      exact g1
    · nxf
      have := (ch_bud (dN regs) 0 (by omega)).2.1
      have := hLX.1
      omega
    · tgf; exact hG1
    · rdf; rw [fk_ss f1 hlim (by decide) (by decide) (by decide) (by decide) (by decide)]; rdf; exact hLX.2.2.1
  · obtain ⟨hB, -, -, -, hLX, -, hroom⟩ := hX.down
    unfold SsPostB at hret1_16
    obtain ⟨-, hN1, -, -⟩ := hret1_16
    simp (disch := decide) only [next_slot hlim] at hN1
    unfold FitsCh
    simp only [Fits, Runtime.AllocB.allocBudget, Tactic.rf, Lprog.updReg_apply, reduceCtorEq, ↓reduceIte,
      BitVec.toNat_ofNat]
    have := ch_bud (dN regs) 0 (by omega)
    have := hLX.1
    omega
  · exfalso
    have g1 := hret1_14.1
    simp (disch := decide) only [next_slot hlim] at g1
    rw [hc] at hret2_16
    have : (0#64 : Word).toNat = 0 := rfl
    omega
  · unfold SsPostB SsPost at hret1_16
    obtain ⟨⟨b1, f1, -, -, a2, v1⟩, hN1, hG1, l1⟩ := hret1_16
    obtain ⟨hB, h30, h68, hV, hLX, hlen, hroom⟩ := hX.down
    obtain ⟨b2, kb2⟩ := base_none b1 hlim hret2_14 hret2_20 hret2_15 keep2_1
    simp only [BitVec.toNat_ofNat] at hret2_18
    have g1 := hret1_14.1
    simp (disch := decide) only [next_slot hlim] at g1
    simp (disch := decide) only [next_slot hlim] at hN1
    have gm1 := b1.1.1.1
    have g2 := hret2_14.1
    have N2 := hret2_19
    simp only [Runtime.AllocB.allocBudget, Tactic.rf, Lprog.updReg_apply, reduceCtorEq, ↓reduceIte,
      BitVec.toNat_ofNat] at N2
    have hQ : (r2 .x10).toNat + 96 ≤ env.heapEnd.toNat := by have := hret2_14.2.1; omega
    have hQw : (r2 .x10).toNat + 96 < 2 ^ 64 := by have := env.heapEnd.isLt; omega
    have hq : BQ env ret top regs m (r2 .x10) 96 m2 := ⟨b2, by omega, by omega⟩
    have hq0 : (env.next m).toNat ≤ (r2 .x10).toNat := by omega
    have hBt := b2
    have tg2 := tag_none hC.tO b1 kb2
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at a2 v1 l1
    refine hL1 _ _ ⟨?_, ⟨?_, ?_, ?_, hLX.2.2.2⟩, hlen, ?_⟩
    refine ⟨rfl, rfl, rfl, hl0, rfl, rfl, rfl, rfl, le_refl _, by omega, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ⟨Nat.le_trans gm1 hret2_16, ?_, hret2_17⟩, ?_⟩
    · refine bq_base (q := r2 .x10) (n := 96) ?_
      iterate 8 refine bq_slot hC.tO hlim (by decide) (by decide) ?_
      refine bq_fresh hC.tO hlim 16 (by decide) ?_
      refine bq_fresh hC.tO hlim 8 (by decide) ?_
      refine bq_fresh0 hC.tO hlim (by decide) ?_
      exact hq
    · rdq; rw [kp_above keep2_1 hlim (by decide), fk_ss f1 hlim (by decide) (by decide) (by decide) (by decide)
        (by decide)]; rdf; exact h30
    · rdq; rw [kp_above keep2_1 hlim (by decide), fk_ss f1 hlim (by decide) (by decide) (by decide) (by decide)
        (by decide)]; rdf; exact h68
    · show VecOk env _ (MachineState.getMem _ (top + 18446744073709551296#64)) (R .x21) (R .x25)
      rdq; rw [kp_above keep2_1 hlim (by decide), fk_ss (c := 18446744073709551296#64) f1 hlim (by decide)
        (by decide) (by decide) (by decide) (by decide)]; rdf
      exact hV.mono (by nxq; omega)
    · rdq
    · rdq; rfl
    · rdq; rw [fk_ss f1 hlim (by decide) (by decide) (by decide) (by decide) (by decide)]; rdf
    · rdq; rw [fk_ss f1 hlim (by decide) (by decide) (by decide) (by decide) (by decide)]; rdf
    · rdq; rw [a2 (by rdf; decide)]; rdf; decide
    · rdq; rw [fk_ss f1 hlim (by decide) (by decide) (by decide) (by decide) (by decide)]; rdf
    · rdq; rw [fk_ss f1 hlim (by decide) (by decide) (by decide) (by decide) (by decide)]; rdf
    · show (r2 .x10).toNat + 96 ≤ _
      nxq; omega
    · show ChOk env _ (r2 .x10) 1
      intro j hj
      obtain rfl : j = 0 := by omega
      simp only [Nat.mul_zero, Nat.zero_add, BitVec.add_zero]
      rdq
      exact (v1 hc_1).mono (by nxq; omega)
    · nxq
      have := (ch_bud (dN regs) 0 (by omega)).2.2.1
      have := hLX.1
      omega
    · tgq; rw [tg2]; exact hG1
    · rdq; rw [kp_above keep2_1 hlim (by decide), fk_ss f1 hlim (by decide) (by decide) (by decide) (by decide)
        (by decide)]; rdf; exact hLX.2.2.1
    · show ChLen _ (r2 .x10) 1
      intro j hj
      obtain rfl : j = 0 := by omega
      simp only [Nat.mul_zero, Nat.zero_add]
      rdq
      exact l1 hc_1

set_option hygiene false in
/-- Reads in the frame through stores into the frame and into the block at offsets `24 k + o` (`hk`, `hQ`). -/
local macro "rdk" : tactic => `(tactic| ((try simp only [BitVec.add_assoc, BitVec.reduceAdd]) <;>
  simp (disch := first | decide | (clear * - hk; omega)) only [MachineState.getMem_setMem_eq,
    Transcript.getMem_setMem_off, rd_qf hQ hlim, rd_qf0 hQ hlim]))

set_option rv_sym.heap true in
/-- **A child's header pushed with no abort** (`GkrT.ch_push`, instruction 171), after the shunt's `next` returned
    `Some` with `k` collected: back to the loop's head with `k + 1`, the new child's length at most `4`. -/
theorem ch_pushB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 416 ≤ need)
    (h16 : top.toNat % 16 = 0) (hW : Windows env top m) (hC : Ctx env top regs m) (layer : Word) (N0 : Nat)
    (k : Nat) (hk : k < 3) {R0 : Reg → Word} {M0 : MachineState} (hIB : CInvB env ret top regs m N0 layer k R0 M0)
    {m1 : MachineState} {r r' : Reg → Word}
    (hpostB : SsPostB env ret top regs m (top + 18446744073709551488#64) (top + 18446744073709551336#64) r M0 r' m1)
    (hS : m1.getMem (top + 18446744073709551488#64) ≠ 18446744073709551615#64)
    (hnx : (env.next M0).toNat ≤ (env.next m1).toNat)
    (hih : ∀ R M, CInvB env ret top regs m N0 layer (k + 1) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 362, ret, top⟩ :: rest, R, M⟩) :
    ∀ R1 : Reg → Word, R1 .x2 = top + 18446744073709551200#64 ∧ R1 .x8 = regs .x10 ∧ R1 .x9 = layer ∧
      R1 .x18 = regs .x12 ∧ R1 .x19 = 18446744073709551615#64 ∧ R1 .x20 = BitVec.ofNat 64 (24 * k) ∧
      R1 .x21 = R0 .x21 ∧ R1 .x23 = BitVec.ofNat 64 k ∧ R1 .x24 = R0 .x24 ∧ R1 .x25 = R0 .x25 →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 342, ret, top⟩ :: rest, R1, m1⟩ := by
  intro R1 hR
  have hlim : env.stackLimit.toNat + 416 ≤ top.toNat := by omega
  obtain ⟨hI, hLX, hlen, hChL⟩ := hIB
  unfold SsPostB at hpostB
  obtain ⟨hpost, hN1, hG1, hl1⟩ := hpostB
  unfold SsPost at hpost
  obtain ⟨b1, f1, k1, -, a2, v1⟩ := hpost
  have hc0 := b1.1.2.1
  have hn0 := b1.1.1.1
  have hs00 := b1.1.2.2.1
  have hnM := b1.1.1.2.1
  have hlay := env.layout
  have hQa : 268435456 ≤ (R0 .x24).toNat := by
    have := hW.next_ge; have := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1; omega
  have hQb : (R0 .x24).toNat + 96 ≤ env.heapEnd.toNat := by
    have := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.1; have := hI.2.2.2.2.2.2.2.2.2.2.1.1.1.1.2.1; omega
  have hQc : (R0 .x24).toNat % 8 = 0 := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2
  have hx : (R0 .x24 + BitVec.ofNat 64 (24 * k)).toNat = (R0 .x24).toNat + 24 * k := by
    have := env.heapEnd.isLt; rw [toNat_add_ofNat (by omega)]
  have hX := PLift.up (And.intro hI (And.intro b1 (And.intro f1 (And.intro k1 (And.intro a2 (And.intro v1
    (And.intro hLX (And.intro hlen (And.intro hChL (And.intro hN1 (And.intro hG1 hl1)))))))))))
  clear hI b1 f1 k1 a2 v1 hLX hlen hChL hN1 hG1 hl1
  rv_introT hR
  rv_symT hp stop [362] through [342] with [hlim]
  · have := hW.heapEnd_le; rw [inWindow_iff]; left; rw [toNat_add_ofNat (by omega), hx]; omega
  · have := hW.heapEnd_le; rw [inWindow_iff]; left; rw [toNat_add_ofNat (by omega), hx]; omega
  obtain ⟨⟨-, -, -, hl0, -, -, -, -, -, -, ⟨-, h30, h68, hV⟩, he0, he8, hs0, hs1, hs2, hs3, hs4, hBlk, hCh⟩, b1, f1,
    k1, a2, v1, hLX, hlen, hChL, hN1, hG1, hl1⟩ := hX.down
  have hQ : (R0 .x24).toNat + 96 ≤ env.heapEnd.toNat := hQb
  have hQw : (R0 .x24).toNat + 96 < 2 ^ 64 := by have := env.heapEnd.isLt; omega
  have hq0 : (env.next m).toNat ≤ (R0 .x24).toNat := hBlk.1
  have hBt := b1
  simp only [BitVec.add_assoc, BitVec.ofNat_add_ofNat] at a2 ⊢
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at v1 hl1
  have hq : BQ env ret top regs m (R0 .x24) 96 m1 := ⟨b1, hBlk.1, by have := hBlk.2.1; omega⟩
  have hsk : BitVec.ofNat 64 k < 3#64 := by
    rw [BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  have e24 : BitVec.ofNat 64 (24 * k + 24) = BitVec.ofNat 64 (24 * (k + 1)) := by
    rw [show 24 * k + 24 = 24 * (k + 1) by omega]
  refine hih _ _ ⟨?_, ⟨?_, ?_, ?_, hLX.2.2.2⟩, hlen, ?_⟩
  · refine ⟨rfl, rfl, rfl, hl0, rfl, rfl, rfl, e24, by omega, by omega, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ⟨hBlk.1, ?_, hBlk.2.2⟩, ?_⟩
    · refine bq_base (q := R0 .x24) (n := 96) ?_
      refine bq_slot hC.tO hlim (by decide) (by decide) ?_
      refine bq_fresh hC.tO hlim (24 * k) (by omega) ?_
      refine bq_fresh hC.tO hlim (24 * k + 8) (by omega) ?_
      refine bq_fresh hC.tO hlim (24 * k + 16) (by omega) ?_
      exact hq
    · rdk; rw [fk_ss f1 hlim (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h30
    · rdk; rw [fk_ss f1 hlim (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h68
    · show VecOk env _ (MachineState.getMem _ (top + 18446744073709551296#64)) (R0 .x21) (R0 .x25)
      rdk; rw [fk_ss (c := 18446744073709551296#64) f1 hlim (by decide) (by decide) (by decide) (by decide)
        (by decide)]
      exact hV.mono (by rw [next_slot hlim (by decide), next_q hQ (by omega), next_q hQ (by omega),
        next_q hQ (by omega)]; omega)
    · rdk; rw [fk_ss f1 hlim (by decide) (by decide) (by decide) (by decide) (by decide)]; exact he0
    · rdk; rw [fk_ss f1 hlim (by decide) (by decide) (by decide) (by decide) (by decide)]; exact he8
    · rdk; rw [fk_ss f1 hlim (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hs0
    · rdk; rw [fk_ss f1 hlim (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hs1
    · rdk; rw [a2 (by rw [hs2, hs3]; exact hsk), hs2, BitVec.ofNat_add_ofNat]
    · rdk; rw [fk_ss f1 hlim (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hs3
    · rdk; rw [fk_ss f1 hlim (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hs4
    · show (R0 .x24).toNat + 96 ≤ _
      rw [next_slot hlim (by decide), next_q hQ (by omega), next_q hQ (by omega), next_q hQ (by omega)]
      have := hBlk.2.1; omega
    · show ChOk env _ (R0 .x24) (k + 1)
      refine chOk_push hQ hlim (by decide) hk (hCh.keep (fun j hj o ho h8 => k1 _ ?_ ?_) hnx) (v1 hS)
      · rw [toNat_add_ofNat (by omega)]; have := hBlk.1; omega
      · rw [toNat_add_ofNat (by omega)]; have := hBlk.2.1; omega
  · rw [next_slot hlim (by decide), next_q hQ (by omega), next_q hQ (by omega), next_q hQ (by omega)]
    have := hLX.1
    have : (k + 1) * bSs = k * bSs + bSs := Nat.succ_mul k bSs
    omega
  · rw [tag_slot hC.tO hBt hlim (by decide) (by decide), tag_q hC.tO hlim hq0 hQ (by omega),
      tag_q hC.tO hlim hq0 hQ (by omega), tag_q hC.tO hlim hq0 hQ (by omega)]
    exact hG1
  · rdk; rw [fk_ss f1 hlim (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hLX.2.2.1
  · show ChLen _ (R0 .x24) (k + 1)
    refine chLen_push hQ hlim (by decide) hk (chLen_keep hChL fun j hj => k1 _ ?_ ?_) (hl1 hS)
    · rw [toNat_add_ofNat (by omega)]; have := hBlk.1; omega
    · rw [toNat_add_ofNat (by omega)]; have := hBlk.2.1; omega

set_option rv_sym.heap true in
/-- **The children's loop with no abort** (`GkrT.ch_loop`, instruction 181), `k` collected: the shunt's `next`, then
    the end (202) or the child's header stored and back to the head with `k + 1`. The measure is `3 - k`. -/
theorem ch_loopB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needN : Nat} (hnN : 416 + needN ≤ need)
    (hss : SsW env p L.genericShuntMapRangeUsizH358d5da0_AsIterator_Next.idx needN)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hCB : CtxB env regs m) (layer : Word) (N0 : Nat)
    (hD : ∀ k R M, DInvB env ret top regs m N0 layer k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 404, ret, top⟩ :: rest, R, M⟩) :
    ∀ n R M, n ≤ 2 ∧ CInvB env ret top regs m N0 layer (3 - n) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 362, ret, top⟩ :: rest, R, M⟩ := by
  have hlim : env.stackLimit.toNat + 416 ≤ top.toNat := by omega
  have hss' := ss_sealedB (ret := ret) hss hC hCB hlim hW.top_le h16 (S := top + 18446744073709551488#64)
    (H := top + 18446744073709551336#64) 288 136 (by tn) (by tn) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega)
  refine Total.loop (I := rvIsa) (fun n R M => n ≤ 2 ∧ CInvB env ret top regs m N0 layer (3 - n) R M)
    fun n R M ⟨hn, hI⟩ ih => ?_
  obtain ⟨⟨h2, h8, h9, hl0, h18, h19, h23, h20, hk1, hk3, ⟨hB, h30, h68, hV⟩, he0, he8, hs0', hs1, hs2, hs3, hs4,
    hBlk, hCh⟩, hLX, hlen, hChL⟩ := hI
  have hR : R .x2 = top + 18446744073709551200#64 ∧ R .x8 = regs .x10 ∧ R .x9 = layer ∧ R .x18 = regs .x12 ∧
    R .x19 = 18446744073709551615#64 ∧ R .x23 = BitVec.ofNat 64 (3 - n) ∧ R .x20 = BitVec.ofNat 64 (24 * (3 - n)) :=
    ⟨h2, h8, h9, h18, h19, h23, h20⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs00 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hroom := lx_fit hLX hl0
  have hX := PLift.up (And.intro hB (And.intro h30 (And.intro h68 (And.intro hV (And.intro he0 (And.intro he8
    (And.intro hs0' (And.intro hs1 (And.intro hs2 (And.intro hs3 (And.intro hs4 (And.intro hBlk (And.intro hCh
    (And.intro hLX (And.intro hlen (And.intro hChL hroom))))))))))))))))
  clear hB h2 h8 h9 h18 h19 h23 h20 h30 h68 hV he0 he8 hs0' hs1 hs2 hs3 hs4 hBlk hCh hLX hlen hChL hroom
  rv_introT hR
  rv_symT hp stop [362, 404] with [hL, hlim] using [hss']
  · obtain ⟨hB, -, h68, -, -, -, hs0', hs1, -, hs3, hs4, -, -, hLX, -, -, hroom⟩ := hX.down
    unfold SsPreB SsPre
    refine ⟨⟨rfl, rfl, rfl, hs0', by simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact hs1,
      by simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact hs4, hB⟩, hLX.2.1, by rw [h68]; exact ch_step, ?_⟩
    exact ch_fit hLX.1 (by have := ch_bud (dN regs) (3 - n) (by omega); omega) hroom
  · unfold SsPostB SsPost at hret1_16
    obtain ⟨⟨b1, f1, k1, -, -, -⟩, hN1, hG1, -⟩ := hret1_16
    obtain ⟨hB, h30, h68, hV, he0, he8, -, -, -, -, -, hBlk, hCh, hLX, hlen, hChL, hroom⟩ := hX.down
    have g1 := hret1_14.1
    refine hD _ _ _ ⟨⟨rfl, rfl, rfl, hl0, rfl, rfl, rfl, by omega, ⟨b1, ?_, ?_, ?_⟩, .inr ⟨?_, ?_⟩, ?_⟩,
      ⟨?_, hG1, ?_, hLX.2.2.2⟩, hlen, ?_⟩
    · rw [fk_ss f1 hlim (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h30
    · rw [fk_ss f1 hlim (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h68
    · rw [fk_ss (c := 18446744073709551296#64) f1 hlim (by decide) (by decide) (by decide) (by decide)
        (by decide)]; exact hV.mono g1
    · rw [fk_ss f1 hlim (by decide) (by decide) (by decide) (by decide) (by decide)]; exact he0
    · rw [fk_ss f1 hlim (by decide) (by decide) (by decide) (by decide) (by decide), he8]
      exact ⟨hBlk.1, by have := hBlk.2.1; omega, hBlk.2.2⟩
    · rw [fk_ss f1 hlim (by decide) (by decide) (by decide) (by decide) (by decide), he8]
      refine hCh.keep (fun j hj o ho h8 => k1 _ ?_ ?_) g1
      · rw [toNat_add_ofNat (by have := env.heapEnd.isLt; have := hBlk.2.1; have := hret1_14.2.1; omega)]
        have := hBlk.1; omega
      · rw [toNat_add_ofNat (by have := env.heapEnd.isLt; have := hBlk.2.1; have := hret1_14.2.1; omega)]
        have := hBlk.2.1; omega
    · have := (ch_bud (dN regs) (3 - n) (by omega)).1
      have := hLX.1
      omega
    · rw [fk_ss f1 hlim (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hLX.2.2.1
    · rw [fk_ss f1 hlim (by decide) (by decide) (by decide) (by decide) (by decide), he8]
      refine chLen_keep hChL fun j hj => k1 _ ?_ ?_
      · rw [toNat_add_ofNat (by have := env.heapEnd.isLt; have := hBlk.2.1; have := hret1_14.2.1; omega)]
        have := hBlk.1; omega
      · rw [toNat_add_ofNat (by have := env.heapEnd.isLt; have := hBlk.2.1; have := hret1_14.2.1; omega)]
        have := hBlk.2.1; omega
  · have hpost := hret1_16
    unfold SsPostB SsPost at hret1_16
    obtain ⟨⟨-, -, -, a1, -, -⟩, -, -, -⟩ := hret1_16
    obtain ⟨-, -, s2, s3, -, -, -⟩ := hX.down.2.2.2.2.2.2
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at a1
    rw [s2, s3] at a1
    have hk : 3 - n < 3 := by
      by_contra h
      exact hc_1 (a1 fun hlt => h (by
        rw [BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at hlt; omega))
    obtain ⟨y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14, y15, y16, -⟩ := hX.down
    have hI : CInvB env ret top regs m N0 layer (3 - n) R M := ⟨⟨hR_1, hR_2, hR_3, hl0, hR_4, hR_5, hR_6, hR_7, hk1,
      hk3, ⟨y1, y2, y3, y4⟩, y5, y6, y7, y8, y9, y10, y11, y12, y13⟩, y14, y15, y16⟩
    refine ch_pushB env p i L hp hstk (by omega) h16 hW hC layer N0 (3 - n) hk hI hpost hc_1 hret1_14.1
      (fun R' M' h => ih (n - 1) R' M' (by omega) ⟨by omega, by rwa [show 3 - (n - 1) = 3 - n + 1 by omega]⟩) _
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exfalso
    unfold SsPostB SsPost at hret1_16
    obtain ⟨⟨-, f1, -, -, -, -⟩, -⟩ := hret1_16
    rw [fk_ss f1 hlim (by decide) (by decide) (by decide) (by decide) (by decide), hX.down.2.2.2.2.1] at hc
    have := congrArg BitVec.toNat hc
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
    omega

/-- **The layer's children with no abort**: from `sumcheck`'s `Ok` (`SInvB`, instruction 123) to the children
    collected (`DInvB`, instruction 202), through `c1_okB` and `ch_loopB`. -/
theorem ch_okB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needN needA : Nat} (hnN : 416 + needN ≤ need) (hnA : 416 + needA ≤ need)
    (hss : SsW env p L.genericShuntMapRangeUsizH358d5da0_AsIterator_Next.idx needN)
    (hal : AlW env p L.alloc.idx needA)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hCB : CtxB env regs m) (layer : Word) (N0 : Nat)
    (hD : ∀ k R M, DInvB env ret top regs m N0 layer k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 404, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, SInvB env ret top regs m N0 layer R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 246, ret, top⟩ :: rest, R, M⟩ :=
  c1_okB env p i L hp hL hnN hnA hss hal hstk h16 hW hC hCB layer N0 (hD 0)
    fun R M h => ch_loopB env p i L hp hL hnN hss hstk h16 hW hC hCB layer N0 hD 2 R M ⟨Nat.le_refl _, h⟩

/-- info: 'Rv64mc.Proof.Bus.GkrB.ch_okB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ch_okB

end Rv64mc.Proof.Bus.GkrB
