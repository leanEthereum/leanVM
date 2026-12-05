/-
  Rv64mcFaithful.ProofF.Walk.P11Common

  **What part P11 shares between its segments** (labels 998 to 1197, 1271 to 1291, 1059 to 1067): `Late` from the
  cut's frame words and claims (`late_of11`), the public point's buffer (`point_of11`), a store into the result's
  slot keeping the words below the entry's top (`Ok.out_keep11`), and the stages with their heads.

  The `Err` path: `S1274` (label 1274, the `Err` code to store at the slot's offset `a0`, the Model's `none`; the
  cut's values at an earlier memory `M0` that agrees below the entry's top), `S1282` (label 1282, the tag stored and
  the stack claims dropped). The `Ok` path: `S1146` (label 1146, `finish` passed), then `POkCommon`'s `StageOk` with
  the buffers still to free: `RestOk` (those `COk` keeps), `F1191` (the claims and the evaluations too), `F1179`
  (the public point too), each kept by a step keeping the frame and its blocks (`restOk_move`, `f1191_move`,
  `f1179_move`).

  ## Main definitions

  * `S1274`, `S1282`, `S1146`, `RestOk`, `blkOk`, `F1191`, `F1179`
  * the heads `k1274`, `k1282`, `k1146`, `k1168`, `k1179`, `k1191`

  ## Main results

  * `late_of11`, `point_of11`, `Ok.out_keep11`, `restOk_move`, `f1191_move`, `f1179_move`
-/

import Rv64mcFaithful.ProofF.Walk.P11Model
import Rv64mcFaithful.ProofF.Walk.P9E
import Rv64mcFaithful.ProofF.Walk.PLCommon
import Rv64mcFaithful.ProofF.Walk.POkCommon

namespace Rv64mc.ProofF.Walk

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Parameters
open Rv64mc.GenF.Verifier.Walk (Link tmpl)
open Rv64mc.ProofF.Multilinear.ExtendClaims (WK BK layout_move evec_move formVecs_move)
open Rv64mc.ProofF.Layout (addN InBlocks)
open Rv64mc.ProofF.Bus.TableSumcheck (RowsAtH)
open Rv64mc.ProofF.Whir.StackedOpening (vsoFail vsoRun)

variable {V : Ent} {L : Link} {need : Nat}

/-- **`Late` from the cut's frame words** (`Md`) and the claims at `0x328`, at a memory agreeing with `M` below the
entry's top, with `ErrFin` there, the cut's blocks including `k.toM` and the claims'. -/
theorem late_of11 (hO : Ok V L need) {v : Cut.V} {k : Cut.Bk} {r r' : Reg → Word} {M M' M2 : MachineState}
    {lv own : List Hole} {j oc : Nat} {cs : List LeanVM.Protocol.Verifier.ColumnClaim}
    (hmd : Cut.Md V.env V.bc V.pi V.pf V.bbs V.pbs V.live V.R0 V.m0 V.τ r M v k)
    (hcl : ColumnClaimsAtH M (Cut.sl V.R0 0x328) cs k.bC)
    (hH : Cut.HeapAt V.env V.bc V.pi V.pf V.live V.τ lv M2 own j oc) (hown : ∀ b ∈ k.toM ++ k.bC, b ∈ own)
    (hfin : Cut.ErrFin V.env V.bc V.pi V.pf V.bbs V.pbs V.live V.R0 V.m0 V.τ r' M')
    (kk : ∀ y : Word, y.toNat < V.top.toNat → M'.getMem y = M.getMem y) :
    Cut.Late V.env V.bc V.pi V.pf V.bbs V.pbs V.live V.R0 V.m0 V.τ r' M' k := by
  obtain ⟨-, -, hal, hpt, hann, hrows, -, hhv, hbus, hxi, ⟨hevs, -⟩, hlay, -⟩ := hmd
  have hfrn := hO.frn
  have ks : ∀ o, o < 0x620 → M'.getMem (Cut.sl V.R0 o) = M.getMem (Cut.sl V.R0 o) := fun o ho => by
    rw [hO.sl_eq]; exact kk _ (by rw [hO.sl_toNat ho]; omega)
  have wk : ∀ o n, o + n < 0x620 → WK M M' (Cut.sl V.R0 o) (Cut.sl V.R0 o) n := fun o n h o' h1 _ => by
    rw [addN]; exact ks _ (by omega)
  have bsub : ∀ bs : List Hole, (∀ b ∈ bs, b ∈ k.toM ++ k.bC) → BK M M' bs :=
    fun bs hs y hy => kk y (heapAt_lt_top hO hH (fun b hb => hown b (hs b hb)) y hy)
  obtain ⟨b2, b3, b4, b5, h2, h3, h4, h5, he⟩ := hbus
  refine ⟨hfin, ⟨(ks 0xe8 (by decide)).trans hal.1, (ks 0xf0 (by decide)).trans hal.2⟩, ?_,
    by rw [ks 0x50 (by decide), ks 0x48 (by decide)]; exact hann, by rw [ks 0x88 (by decide)]; exact hrows.2.1,
    by rw [ks 0x58 (by decide), ks 0xa8 (by decide)]; exact hhv,
    ⟨v.l, layout_move hlay (wk _ _ (by decide)) (bsub _ fun b hb => by simp [hb])⟩,
    ⟨v.bus, b2, b3, b4, b5, evec_move h2 (wk _ _ (by decide)) (bsub _ fun b hb => by simp [he, hb]),
      evec_move h3 (wk _ _ (by decide)) (bsub _ fun b hb => by simp [he, hb]),
      formVecs_move h4 (wk _ _ (by decide)) (bsub _ fun b hb => by simp [he, hb]),
      evec_move h5 (wk _ _ (by decide)) (bsub _ fun b hb => by simp [he, hb]), he⟩,
    ⟨_, evec_move hxi (wk _ _ (by decide)) (bsub _ fun b hb => by simp [hb])⟩,
    ⟨v.evs, rows_move6 hevs (wk _ _ (by decide)) (bsub _ fun b hb => by simp [hb])⟩,
    ⟨cs, claims_keep8 hcl (ks 0x328 (by decide)) ?_ ?_ (bsub _ fun b hb => by simp [hb])⟩⟩
  · rw [ks 0x40 (by decide), ks 0x2e8 (by decide), ks 0x60 (by decide), ks 0x2b8 (by decide),
      ks 0x68 (by decide), ks 0x300 (by decide)]
    exact hpt
  · rw [Cut.sl, BitVec.add_assoc]; exact ks 0x330 (by decide)
  · rw [Cut.sl, BitVec.add_assoc]; exact ks 0x338 (by decide)

/-- **The public point's buffer** (capacity at `0x340`, pointer at `0xc0`) from `PubPt`, at a memory agreeing with
`M` on the frame. -/
theorem point_of11 {v : Cut.V} {k : Cut.Bk} {M M' : MachineState} (hpt : Cut.PubPt V.R0 M v k.bP)
    (ks : ∀ o, o < 0x620 → M'.getMem (Cut.sl V.R0 o) = M.getMem (Cut.sl V.R0 o)) :
    ∃ c, M'.getMem (Cut.sl V.R0 0x340) = BitVec.ofNat 64 c ∧ c < 2 ^ 60 ∧
      BufH (M'.getMem (Cut.sl V.R0 0xc0)) (16 * c) k.bP := by
  obtain ⟨hpe, hp340, hpc0⟩ := hpt
  unfold EVecAtH at hpe
  obtain ⟨cap, ptr, hc0, hc8, -, hpw, hbuf⟩ := pvec_buf hpe
  have e340 : M.getMem (Cut.sl V.R0 0x340) = BitVec.ofNat 64 cap := by
    rw [← hc0]; simp only [GenF.Layouts.Vec.cap, BitVec.add_zero]
  have e348 : M.getMem (Cut.sl V.R0 0x348) = ptr := by
    rw [← hc8, Cut.sl, Cut.sl, BitVec.add_assoc]; rfl
  have hc60 : cap < 2 ^ 60 := by simp only [GenF.Layouts.E.byteSize] at hpw; omega
  exact ⟨cap, by rw [ks 0x340 (by decide)]; exact e340, hc60, by rw [ks 0xc0 (by decide), hpc0, e348]; exact hbuf⟩

/-- **A store into the result's slot keeps every word below the entry's top.** -/
theorem Ok.out_keep11 (hO : Ok V L need) {M : MachineState} {o : Nat} (ho : o < 80) (w : Word) {y : Word}
    (hy : y.toNat < V.top.toNat) : (M.setMem (V.R0 .x10 + BitVec.ofNat 64 o) w).getMem y = M.getMem y := by
  obtain ⟨e, ht, -⟩ := hO.out_toNat ho
  exact MachineState.getMem_setMem_ne fun he => by subst he; rw [e] at hy; omega

/-! ## The `Err` path -/

/-- **Label 1274**: an `Err` code in `a1` to store at the slot's offset `a0` (`8` or `16`), the Model's `none` and no
`walkFail` disjunct; the cut's frame words, public point, claims and stack claims at a memory `M0` that agrees with
`M` below the entry's top; the frame and the heap at `M`, the slices' buffer in `s3`, `s6`. -/
structure S1274 (V : Ent) (v : Cut.V) (k : Cut.Bk) (lv : List Hole) (r : Reg → Word) (M : MachineState) :
    Prop where
  m0 : ∃ (M0 : MachineState) (r0 : Reg → Word), Cut.Md V.env V.bc V.pi V.pf V.bbs V.pbs V.live V.R0 V.m0 V.τ r0 M0 v k ∧
    Cut.PubPt V.R0 M0 v k.bP ∧ ColumnClaimsAtH M0 (Cut.sl V.R0 0x328) v.claims k.bC ∧
    StackClaimsAtH M0 (Cut.sl V.R0 0x358) v.scs k.bS ∧ ∀ y : Word, y.toNat < V.top.toNat → M.getMem y = M0.getMem y
  fr : Cut.Fr V.env V.bc V.pi V.pf V.bbs V.pbs V.live V.R0 V.m0 V.τ r M
  model : Model.verifyExecutionRust V.bc V.pi V.pf = none ∧ ¬ walkFail V.bc V.pi V.pf
  slices : ∃ c, r .x19 = BitVec.ofNat 64 c ∧ c < 2 ^ 60 ∧ BufH (r .x22) (16 * c) k.bK
  off : r .x10 = 8#64 ∨ r .x10 = 16#64
  heap : ∃ j oc, Cut.HeapAt V.env V.bc V.pi V.pf V.live V.τ lv M
    (k.bA ++ k.bR ++ k.bL ++ k.bH ++ k.bB ++ k.bX ++ k.bE ++ k.bC ++ k.bP ++ k.bK ++ k.bS) j oc

/-- **Label 1282**: the `Err` tag stored and the stack claims dropped (the OOD point with them: `k.bO = []`);
`Late`, the public point and the slices' buffer held. -/
structure S1282 (V : Ent) (k : Cut.Bk) (lv : List Hole) (r : Reg → Word) (M : MachineState) : Prop where
  late : Cut.Late V.env V.bc V.pi V.pf V.bbs V.pbs V.live V.R0 V.m0 V.τ r M k
  bO : k.bO = []
  point : ∃ c, M.getMem (Cut.sl V.R0 0x340) = BitVec.ofNat 64 c ∧ c < 2 ^ 60 ∧
    BufH (M.getMem (Cut.sl V.R0 0xc0)) (16 * c) k.bP
  slices : ∃ c, r .x19 = BitVec.ofNat 64 c ∧ c < 2 ^ 60 ∧ BufH (r .x22) (16 * c) k.bK
  heap : ∃ j oc, Cut.HeapAt V.env V.bc V.pi V.pf V.live V.τ lv M (k.toM ++ k.bC ++ k.bP ++ k.bK) j oc

/-- Label 1274. -/
def k1274 (V : Ent) : Prop := ∀ v k, From V (S1274 V v k) 2548

/-- Label 1282. -/
def k1282 (V : Ent) : Prop := ∀ k, From V (S1282 V k) 2564

/-! ## The `Ok` path -/

/-- **Label 1146**: `finish` passed after the opening's `Ok`; `C10`'s values but the result. -/
structure S1146 (V : Ent) (v : Cut.V) (k : Cut.Bk) (lv : List Hole) (r : Reg → Word) (M : MachineState) :
    Prop where
  md : Cut.Md V.env V.bc V.pi V.pf V.bbs V.pbs V.live V.R0 V.m0 V.τ r M v k
  model : Cut.RunR V.bc V.pi V.pf v
  extF : ¬ ExtendClaimsFail v.claims v.l
  ok : ∃ t9 t10, vsoRun v.t8 v.root v.scs (vsoRegs v.l.stackLog v.rate) = some ((), t9) ∧
    Model.TM.finish.run t9 = some ((), t10)
  point : Cut.PubPt V.R0 M v k.bP
  claims : ColumnClaimsAtH M (Cut.sl V.R0 0x328) v.claims k.bC
  slices : ∃ c, r .x19 = BitVec.ofNat 64 c ∧ c < 2 ^ 60 ∧ BufH (r .x22) (16 * c) k.bK
  stk : StackClaimsAtH M (Cut.sl V.R0 0x358) v.scs k.bS
  pos : r .x23 = BitVec.ofNat 64 v.kS ∧ r .x24 = BitVec.ofNat 64 v.kE
  heap : ∃ j oc, Cut.HeapAt V.env V.bc V.pi V.pf V.live V.τ lv M
    (k.bA ++ k.bR ++ k.bL ++ k.bH ++ k.bB ++ k.bX ++ k.bE ++ k.bC ++ k.bP ++ k.bK ++ k.bS) j oc

/-- **The buffers `COk` keeps**: `xi`'s powers (pointer's copy at `0x68`) and `QOk`'s. -/
def RestOk (V : Ent) (k : Cut.Bk) (bT bF bQ : List Hole) (m : MachineState) : Prop :=
  (∃ xs, EVecAtH m (Cut.sl V.R0 0x2f8) xs k.bX ∧ m.getMem (Cut.sl V.R0 0x68) = m.getMem (Cut.sl V.R0 0x300)) ∧
    QOk V bQ bF bT k.bH k.bL k.bA m

/-- `RestOk`'s blocks. -/
abbrev blkOk (k : Cut.Bk) (bT bF bQ : List Hole) : List Hole :=
  k.bX ++ (bQ ++ (bF ++ (bT ++ (k.bH ++ (k.bL ++ k.bA)))))

/-- The claims at `0x328`, the evaluations at `0x310`, and `RestOk`. -/
def F1191 (V : Ent) (k : Cut.Bk) (bT bF bQ : List Hole) (m : MachineState) : Prop :=
  (∃ cs, ColumnClaimsAtH m (Cut.sl V.R0 0x328) cs k.bC) ∧ (∃ evs, RowsAtH m (Cut.sl V.R0 0x310) evs k.bE) ∧
    RestOk V k bT bF bQ m

/-- The public point's buffer (capacity at `0x340`, pointer at `0xc0`), and `F1191`. -/
def F1179 (V : Ent) (k : Cut.Bk) (bT bF bQ : List Hole) (m : MachineState) : Prop :=
  (∃ c, m.getMem (Cut.sl V.R0 0x340) = BitVec.ofNat 64 c ∧ c < 2 ^ 60 ∧
    BufH (m.getMem (Cut.sl V.R0 0xc0)) (16 * c) k.bP) ∧ F1191 V k bT bF bQ m

section Moves

variable {M M' : MachineState} (hO : Ok V L need)
  (hk : ∀ y : Word, V.sp.toNat ≤ y.toNat → M'.getMem y = M.getMem y)
include hO hk

theorem restOk_move {k : Cut.Bk} {bT bF bQ : List Hole} (hb : BK M M' (blkOk k bT bF bQ))
    (h : RestOk V k bT bF bQ M) : RestOk V k bT bF bQ M' := by
  obtain ⟨⟨xs, hx, hp⟩, hr⟩ := h
  refine ⟨⟨xs, evec_move hx (pe_wk hO hk (by decide)) (BK.left hb), ?_⟩, qOk_move hO hk (BK.right hb) hr⟩
  rw [pe_sl hO hk (by decide), pe_sl hO hk (by decide)]
  exact hp

theorem f1191_move {k : Cut.Bk} {bT bF bQ : List Hole} (hb : BK M M' (k.bC ++ (k.bE ++ blkOk k bT bF bQ)))
    (h : F1191 V k bT bF bQ M) : F1191 V k bT bF bQ M' := by
  obtain ⟨⟨cs, hc⟩, ⟨evs, he⟩, hr⟩ := h
  refine ⟨⟨cs, claims_keep8 hc (pe_sl hO hk (by decide)) ?_ ?_ (BK.left hb)⟩,
    ⟨evs, rows_move6 he (pe_wk hO hk (by decide)) (BK.left (BK.right hb))⟩,
    restOk_move hO hk (BK.right (BK.right hb)) hr⟩
  · rw [Cut.sl, BitVec.add_assoc]; exact pe_sl hO hk (o := 0x330) (by decide)
  · rw [Cut.sl, BitVec.add_assoc]; exact pe_sl hO hk (o := 0x338) (by decide)

theorem f1179_move {k : Cut.Bk} {bT bF bQ : List Hole}
    (hb : BK M M' (k.bP ++ (k.bC ++ (k.bE ++ blkOk k bT bF bQ)))) (h : F1179 V k bT bF bQ M) :
    F1179 V k bT bF bQ M' := by
  obtain ⟨⟨c, h1, h2, h3⟩, hr⟩ := h
  exact ⟨⟨c, (pe_sl hO hk (by decide)).trans h1, h2, by rw [pe_sl hO hk (by decide)]; exact h3⟩,
    f1191_move hO hk (BK.right hb) hr⟩

end Moves

/-- Label 1146. -/
def k1146 (V : Ent) : Prop := ∀ v k, From V (S1146 V v k) 2292

/-- **Label 1168**: the summary written and the stack claims dropped; the slices' buffer (capacity `s3`, pointer
`s6`), the public point, the claims, the evaluations and `RestOk`'s buffers left. -/
def k1168 (V : Ent) : Prop :=
  ∀ k bS bT bF bQ, From V (fun lv r M =>
    StageOk V bS (k.bK ++ (k.bP ++ (k.bC ++ (k.bE ++ blkOk k bT bF bQ)))) (F1179 V k bT bF bQ) lv r M ∧
      ∃ c, r .x19 = BitVec.ofNat 64 c ∧ c < 2 ^ 60 ∧ BufH (r .x22) (16 * c) k.bK) 2336

/-- **Label 1179**: the slices' buffer freed. -/
def k1179 (V : Ent) : Prop :=
  ∀ k bS bT bF bQ, From V (fun lv r M =>
    StageOk V bS (k.bP ++ (k.bC ++ (k.bE ++ blkOk k bT bF bQ))) (F1179 V k bT bF bQ) lv r M) 2358

/-- **Label 1191**: the public point freed. -/
def k1191 (V : Ent) : Prop :=
  ∀ k bS bT bF bQ, From V (fun lv r M =>
    StageOk V bS (k.bC ++ (k.bE ++ blkOk k bT bF bQ)) (F1191 V k bT bF bQ) lv r M) 2382

/-! ## Axioms -/

/-- info: 'Rv64mc.ProofF.Walk.late_of11' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms late_of11

/-- info: 'Rv64mc.ProofF.Walk.point_of11' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms point_of11

/-- info: 'Rv64mc.ProofF.Walk.Ok.out_keep11' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Ok.out_keep11

/-- info: 'Rv64mc.ProofF.Walk.restOk_move' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms restOk_move

/-- info: 'Rv64mc.ProofF.Walk.f1191_move' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms f1191_move

/-- info: 'Rv64mc.ProofF.Walk.f1179_move' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms f1179_move

end Rv64mc.ProofF.Walk
