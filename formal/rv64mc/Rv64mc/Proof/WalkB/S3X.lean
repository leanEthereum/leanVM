/-
  Rv64mc.Proof.WalkB.S3X

  `walk`'s part `S3X` (template labels 138 to 251) with no abort accepted, from `I138X` to `I252X`: `S3.lean`'s three
  runs (`s3aB`, `s3loopB`, `s3cB`) again, carrying besides their invariants `HX`, `H5` and `H5B` of the column claims
  (capacity `s7`, pointer `sp + 0x90`). Both are built where the bus result's words are stored: `H5` from `I138X`'s
  `CF` (`WalkT.h5_intro`), `H5B` from `I138X`'s `H5B` of the result's claims, kept by the stores (`H5B.keep`), the
  pointer word being the result's. Every later call keeps `HX` as it keeps `WalkT.M3` (`HX.keep`: the same agreement
  and frame words; `W5` and the `Layout` lie in `FrameW`). A part's statement relates no state at an end cut to its
  first, so `CF` cannot be carried across `s3B`: the runs are repeated, as `WalkT.s3s` repeats `WalkT.s3`.

  ## Main definitions

  * `HX`, `C3X`, `L170X`, `TabIX`

  ## Main results

  * `relB_of`, `HX.keep`, `s3aX`, `s3loopX`, `s3cX`, `s3X`
-/

import Rv64mc.Proof.WalkB.S3
import Rv64mc.Proof.WalkB.DefsX
import Rv64mc.Proof.WalkT.S3s

namespace Rv64mc.Proof.WalkB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Spec.Transcript
open Rv64mc.Proof.WalkT (Inv Goes Ctx sp tr BaseM LayS Agree M3 FrameW stores I138 I252 X192 H5 W5)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT BufT)
open Rv64mc.Proof.Runtime.WinB (Placed)
open Rv64mc.Proof.Transcript.TranscriptOkB (Ground StreamPlaced)
open Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript.MerkleT (OpeningsT)
open Rv64mc.Proof.Bus.GkrT (VecOk VecOk.mono)
open Rv64mc.Spec.Layout.BuildLayout (BuiltLayoutAt)
open Rv64mc.Gen.Verifier.Walk (Link tmpl)

variable {env : Env}

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-! ## The separations carried -/

/-- **`RelB` from an agreeing memory keeping `W5`'s words** (the `Layout`'s among them). -/
theorem relB_of {top : Word} {M X : MachineState} {c q : Word} (hlim : 1264 ≤ top.toNat)
    (hA : Agree env top M X) (hw : ∀ b, W5 top b → X.getMem b = M.getMem b) : RelB env top M X c q :=
  ⟨hA.next, fun b hb _ => hA.below b hb, hA.above, fun b hb => hw b (by
    unfold InRange at hb; rw [lay_toNat hlim] at hb; unfold W5; omega)⟩

/-- **`H5` and `H5B`** of the column claims (capacity `c`, pointer `sp + 0x90`). -/
def HX (env : Env) (top : Word) (regs : Reg → Word) (m M : MachineState) (c : Word) : Prop :=
  H5 env top regs m M c (M.getMem (top + 18446744073709550496#64)) ∧
    H5B env top M c (M.getMem (top + 18446744073709550496#64))

/-- **`HX` kept** by an agreeing memory keeping `S3`'s frame words. -/
theorem HX.keep {top : Word} {regs : Reg → Word} {m M X : MachineState} {c : Word} (h : HX env top regs m M c)
    (hA : Agree env top M X) (hlim : 1264 ≤ top.toNat) (hs : ∀ b : Word, FrameW top b → X.getMem b = M.getMem b) :
    HX env top regs m X c := by
  have hw : ∀ b, W5 top b → X.getMem b = M.getMem b := fun b hb => hs b (by unfold W5 at hb; unfold FrameW; omega)
  unfold HX
  rw [hs _ (.inl ⟨by tn, by tn⟩)]
  exact ⟨h.1.keepW hA hw, h.2.keep (relB_of hlim hA hw)⟩

/-! ## The cuts -/

/-- `C3B` and `HX` of the claims' capacity (`s7`). -/
def C3X : Inv := fun env ret top regs m R M => C3B env ret top regs m R M ∧ HX env top regs m M (R .x23)

/-- `L170B` and `HX` of the claims' capacity (`s7`). -/
def L170X (P : Word) (j : Nat) : Inv := fun env ret top regs m R M =>
  L170B P j env ret top regs m R M ∧ HX env top regs m M (R .x23)

/-- The tables' loop with `k` tables left. -/
def TabIX (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (P : Word) (k : Nat)
    (R : Reg → Word) (M : MachineState) : Prop :=
  L170X P (6 - k) env ret top regs m R M ∧ 1 ≤ k ∧ k ≤ 6

/-! ## `S3.lean`'s private helpers, again -/

private theorem ofNat_add3 (a b : Nat) : BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) :=
  BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod_mod, Nat.mod_add_mod])


/-- `Ground` kept by a memory keeping the transcript's first word. -/
private theorem ground_keep3 {top : Word} {M X : MachineState} (h : Ground M (tr top) false)
    (hk : X.getMem (tr top) = M.getMem (tr top)) : Ground X (tr top) false := by
  show X.getMem (tr top) = 0#64
  rw [hk]; exact h


/-- The frame offsets of the stores of steps 138 to 161. -/
private def offs3X : List Word :=
  [18446744073709550496#64, 18446744073709550456#64, 18446744073709550464#64, 18446744073709550416#64,
    18446744073709550488#64, 18446744073709550472#64, 18446744073709550480#64, 18446744073709551280#64,
    18446744073709551288#64, 18446744073709550408#64, 18446744073709550448#64, 18446744073709550440#64,
    18446744073709550432#64, 18446744073709550424#64]

/-- The values of the stores of steps 138 to 161. -/
private def vals3X (M : MachineState) (R : Reg → Word) (top : Word) : List Word :=
  [M.getMem (top + 18446744073709551064#64), R .x18, M.getMem (top + 18446744073709551072#64), R .x25,
    M.getMem (top + 18446744073709551120#64), M.getMem (top + 18446744073709551136#64),
    M.getMem (top + 18446744073709551144#64), M.getMem (top + 18446744073709551088#64),
    M.getMem (top + 18446744073709551096#64), M.getMem (top + 18446744073709551080#64), R .x20, R .x21, R .x24,
    R .x27]

private theorem offs3X_ok : ∀ c ∈ offs3X, WalkT.FrameOk c := by unfold offs3X; frame_ok

private theorem offs3X_lay : ∀ c ∈ offs3X, WalkT.OffLay c := by unfold offs3X; off_lay

set_option hygiene false in
/-- A word read through the stores of steps 138 to 161, `offs3` and `vals3`. -/
local macro "rd3" : tactic => `(tactic| simp (disch := decide) only [offs3X, vals3X, stores, List.zip_cons_cons,
  List.zip_nil_left, Transcript.getMem_setMem_off, MachineState.getMem_setMem_eq])

/-- `n_constraints`' Model sum is `2`. -/
private theorem nc_sum3 : Model.nConstraintsRust.sum = 2 := by decide

/-! ## The runs -/

set_option rv_sym.heap true in
/-- `S3X` to the tables' loop: `s3aB`'s run, `HX` built where the bus result's words are stored. -/
theorem s3aX (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 1264 ≤ need)
    (hal : top.toNat % 16 = 0) (hW : Windows env top m) (hC : Ctx env top regs m)
    (g340 : ∀ P, WalkT.POk env P → Goes env p i Q ret top rest regs m 340 (L170X P 0)) :
    Goes env p i Q ret top rest regs m 276 I138X := by
  intro R M hI
  have hlim : env.stackLimit.toNat + 1264 ≤ top.toNat := by omega
  obtain ⟨⟨⟨⟨hR2, hR8, hB, hpM⟩, h22, h18a, h18b, hLS, hO, h23, h12, h11, -, hR⟩, hTB, hLM⟩, hCF, h5B⟩ := hI
  have hpO : env.Owned M top (regs .x13) Layouts.Proof.byteSize :=
    ⟨by have := hB.1.1.1; rcases hC.pO.1 with h | h <;> omega, hC.pO.2⟩
  have hTab : TabOps env (M.getMem (top + 18446744073709550872#64)) M := by
    obtain ⟨l, bc, hBL, hOk, -⟩ := hLM
    exact tabOps_of hBL hOk
  have h26 : (M.getMem (top + 18446744073709551168#64)).toNat = 3 := by
    obtain ⟨l, bc, -, -, -, -, -, -, h3, -⟩ := hLM
    simp only [slot, Runtime.VecHdrT.vecLen_eq, BitVec.add_assoc, BitVec.reduceAdd] at h3
    exact h3
  have hRR : R .x2 = top + 18446744073709550352#64 ∧ R .x8 = regs .x10 ∧ R .x22 = regs .x12 ∧
      R .x23 = M.getMem (top + 18446744073709551056#64) ∧ R .x12 = M.getMem (top + 18446744073709551064#64) ∧
      R .x11 = M.getMem (top + 18446744073709551072#64) := ⟨hR2, hR8, h22, h23, h12, h11⟩
  clear hR2 hR8 h22 h23 h12 h11
  have hX := PLift.up (And.intro hLS (And.intro hO (And.intro hR hpM)))
  have hY := PLift.up (And.intro hTB (And.intro hLM (And.intro hTab (And.intro hCF h5B))))
  replace hC := fun (_ : True) => hC
  clear hLS hO hR hpM hTB hLM hTab hCF h5B
  have hlay := env.layout
  have htop := hW.top_le
  have esp : (top + 18446744073709550352#64).toNat = top.toNat - 1264 := by tn
  have hst : env.Static M := hB.1.2.2.1
  have hnx : (env.next M).toNat ≤ env.heapEnd.toNat := hB.1.1.2.1
  have hW' : Windows env (top + 18446744073709550352#64) M := (hW.after hB.1.2.1 hB.1.1.1).callee (by omega)
  rv_introT hRR
  rv_symT hp stop [340, 352]
  all_goals
    obtain ⟨hLS, hO, hR, hpM⟩ := hX.down
    obtain ⟨⟨lm, hLay⟩, -, -⟩ := id hLS
    have e6 : M.getMem (top + 18446744073709550880#64) = 6#64 := by
      have := hLay.1.2.2.1
      rw [Runtime.VecHdrT.vecLen_eq, BitVec.add_assoc] at this
      simpa only [BitVec.reduceAdd] using this
  · exact absurd (e6.symm.trans hc) (by decide)
  · obtain ⟨hTB, hLM, hTab, hCF, h5B⟩ := hY.down
    obtain ⟨hB', hA⟩ := BaseM.stores (X := M) offs3X (vals3X M R top) hB hpO offs3X_ok hlim
    have hLS' := hLS.keep hA (by omega) fun b h1 h2 => WalkT.stores_lay (by omega) _ _ offs3X_lay b h1 h2
    have hM3 := WalkT.m3_intro hR hA hLS' (by rd3; exact ⟨h18a, h18b⟩) (by rd3; exact hO.mono hA.next) (by rd3)
      (by rd3) (by rd3) (by rd3) (by rd3)
    have hk : Keeps M (stores M top (offs3X.zip (vals3X M R top))) (lay top) 192 := fun b hb => by
      unfold InRange at hb
      rw [show (lay top).toNat = top.toNat - 752 by tn] at hb
      exact WalkT.stores_lay (by omega) _ _ offs3X_lay b (by omega) (by omega)
    have hXB := xb3_intro hlim (hC trivial) hB hLS hR hTB.2.1 hLM hA hk (hB'.2.2.2.trans hB.2.2.2.symm)
      (by rd3) (by rd3) (by rd3) (by rd3) (by rd3) (by rd3)
    have hG : Ground (stores M top (offs3X.zip (vals3X M R top))) (tr top) false := ground_keep3 hTB.1 (by
      show (stores M top (offs3X.zip (vals3X M R top))).getMem (top + 18446744073709550504#64) =
        M.getMem (top + 18446744073709550504#64)
      rd3)
    have hN := stores_next (X := M) hlim offs3X (vals3X M R top) offs3X_ok
    have e90 : (stores M top (offs3X.zip (vals3X M R top))).getMem (top + 18446744073709550496#64) =
        M.getMem (top + 18446744073709551064#64) := by rd3
    have hHX : HX env top regs m (stores M top (offs3X.zip (vals3X M R top)))
        (M.getMem (top + 18446744073709551056#64)) := by
      refine ⟨WalkT.h5_intro (hC trivial) (by omega) hCF hR hA
        (fun b h1 h2 => WalkT.stores_lay (by omega) _ _ offs3X_lay b h1 h2) hM3.2.1 e90 (by rd3) (by rd3), ?_⟩
      rw [e90]
      exact h5B.keep ⟨hA.next, fun b hb _ => hA.below b hb, hA.above, hk⟩
    obtain ⟨hb, -, -⟩ := Layout.FormReprT.vecT_buf hLay.1.1
    rw [hLay.1.2.2.1, Runtime.VecHdrT.vecPtr_eq, BitVec.add_assoc] at hb
    simp only [BitVec.reduceAdd] at hb
    have hP : WalkT.POk env (M.getMem (top + 18446744073709550872#64)) := by
      rcases hb with h0 | ⟨h1, h2, h3⟩
      · simp at h0
      · unfold Env.Live at h2; simp only [BitVec.toNat_ofNat] at h2; exact ⟨h1, by omega, h3⟩
    have hP' := hP
    obtain ⟨p1, p2, p3⟩ := hP'
    have := hW.heapEnd_le
    refine g340 _ hP _ _ ⟨⟨⟨⟨⟨rfl, rfl, hB', WalkT.OpeningsT.keep hpM hpO hA⟩, rfl, hM3⟩, by decide, ?_, ?_⟩, hXB, hG,
      ?_, h26, rfl, hTab.keep hA⟩, hHX⟩
    · show (M.getMem (top + 18446744073709550872#64) + 72#64).toNat = _
      rw [toNat_add_ofNat (by omega)]
    · show (M.getMem (top + 18446744073709550872#64) + 72#64 +
        (M.getMem (top + 18446744073709550880#64) <<< 6 + M.getMem (top + 18446744073709550880#64) <<< 4)).toNat = _
      rw [e6, show (6#64 : Word) <<< 6 + 6#64 <<< 4 = 480#64 from by decide, BitVec.add_assoc,
        show (72#64 : Word) + 480#64 = 552#64 from rfl, toNat_add_ofNat (by omega)]
    · show (env.next (stores M top (offs3X.zip (vals3X M R top)))).toNat ≤ _
      rw [hN]; exact hTB.2.2

/-- **The tables' loop with no abort** (steps 170 to 175), `s3loopB`'s run carrying `HX`. -/
theorem s3loopX (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needK : Nat} (hnK : 1264 + needK ≤ need)
    (hnc : HoldsT env p L.nConstraints.idx needK Layout.TableB.OpPre
      (fun r m r' m' => Spec.Layout.Table.NConstraintsPost r m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + 0))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) {P : Word} (hP : WalkT.POk env P) (g352 : Goes env p i Q ret top rest regs m 352 C3X) :
    Goes env p i Q ret top rest regs m 340 (L170X P 0) := by
  have hlim : env.stackLimit.toNat + 1264 ≤ top.toNat := by omega
  have hlay := env.layout
  have htop := hW.top_le
  have hhe := hW.heapEnd_le
  obtain ⟨p1, p2, p3⟩ := hP
  suffices h : ∀ k R M, TabIX env ret top regs m P k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 340, ret, top⟩ :: rest, R, M⟩ from
    fun R M hI => h 6 R M ⟨hI, by omega, by omega⟩
  refine Total.loop (I := rvIsa) (TabIX env ret top regs m P) fun k R M hI ih => ?_
  show rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 340, ret, top⟩ :: rest, R, M⟩
  obtain ⟨⟨⟨⟨⟨⟨hR2, hR8, hB, hpM⟩, h22, hM3⟩, hj, h19, h20⟩, hXB, hG, hN, h26, h24, hTab⟩, hHX⟩, hk1, hk6⟩ := hI
  have hpO : env.Owned M top (regs .x13) Layouts.Proof.byteSize :=
    ⟨by have := hB.1.1.1; rcases hC.pO.1 with h | h <;> omega, hC.pO.2⟩
  have hT1 := hTab.1
  have e19 : R .x19 = P + BitVec.ofNat 64 (72 + 80 * (6 - k)) :=
    BitVec.eq_of_toNat_eq (by rw [h19, toNat_add_ofNat (by have := (env.next M).isLt; omega)]; omega)
  have hop : M.getMem (R .x19) = BitVec.ofNat 64 (6 - k) := by rw [e19]; exact hTab.2 _ (by omega)
  have hRR : R .x2 = top + 18446744073709550352#64 ∧ R .x8 = regs .x10 ∧ R .x22 = regs .x12 := ⟨hR2, hR8, h22⟩
  clear hR2 hR8 h22 e19
  have hX := PLift.up (And.intro hM3 (And.intro hpM (And.intro hXB (And.intro hG (And.intro hTab hHX)))))
  replace hC := fun (_ : True) => hC
  clear hM3 hpM hXB hG hTab hHX
  have esp : (top + 18446744073709550352#64).toNat = top.toNat - 1264 := by tn
  have hst : env.Static M := hB.1.2.2.1
  have hnx : (env.next M).toNat ≤ env.heapEnd.toNat := hB.1.1.2.1
  have hW' : Windows env (top + 18446744073709550352#64) M := (hW.after hB.1.2.1 hB.1.1.1).callee (by omega)
  rv_introT hRR
  rv_symT hp stop [340, 352] with [hL, hlim] using [hnc]
  · rw [hop, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  all_goals
    obtain ⟨hM3, hpM, hXB, hG, hTab, hHX⟩ := hX.down
    obtain ⟨hB1, hA1⟩ := hB.callKeep hpO hret1_14 (fun a ha => ha.elim) hret1_18 hret1_15 hlim
    have hM3' := hM3.keep hA1 (by omega) fun b hb =>
      keep1_1 b (Tactic.le_of_toNat (by unfold FrameW at hb; rw [esp]; omega))
    have hHX' := hHX.keep hA1 (by omega) fun b hb =>
      keep1_1 b (Tactic.le_of_toNat (by unfold FrameW at hb; rw [esp]; omega))
    have hXB' := hXB.keep hM3 hB (hC trivial) hlim hA1 (hB1.2.2.2.trans hB.2.2.2.symm) fun b hb =>
      keep1_1 b (Tactic.le_of_toNat (by unfold FrameW at hb; rw [esp]; omega))
    have hG' := ground_keep3 hG (keep1_1 _ (Tactic.le_of_toNat (by
      rw [esp, show (tr top).toNat = top.toNat - 1112 by tn]; omega)))
    have hn1 := hret1_17
    have e10 : BitVec.ofNat 64 (Model.nConstraintsRust.getD (M.getMem (R .x19)).toNat 0) =
        BitVec.ofNat 64 (Model.nConstraintsRust.getD (6 - k) 0) := by
      rw [hop, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hN' := le_trans hn1 hN
    have hTab' := hTab.keep hA1
    have e : (R .x19 + 80#64).toNat = (R .x19).toNat + 80 := toNat_add_ofNat (by omega)
  · have hk : 2 ≤ k := by
      refine Nat.not_lt.1 fun h => hc (BitVec.eq_of_toNat_eq ?_)
      rw [e, h19, h20]; omega
    have hstep : ∀ y : Word, y = BitVec.ofNat 64 (Model.nConstraintsRust.getD (6 - k) 0) →
        y + R .x24 = BitVec.ofNat 64 (ncPart (6 - (k - 1))) := fun y hy => by
      rw [hy, h24, ofNat_add3, show 6 - (k - 1) = 6 - k + 1 by omega]
      simp only [ncPart]
    exact ih (k - 1) _ _ (by omega) ⟨⟨⟨⟨⟨⟨rfl, rfl, hB1, WalkT.OpeningsT.keep hpM hpO hA1⟩, rfl, hM3'⟩, by omega,
      by show (R .x19 + 80#64).toNat = _; rw [e, h19]; omega, h20⟩, hXB', hG', hN', h26, hstep _ e10, hTab'⟩,
      hHX'⟩, by omega, by omega⟩
  · have hk : k = 1 := by
      have := congrArg BitVec.toNat hc
      rw [e, h19, h20] at this; omega
    have hfin : ∀ y : Word, y = BitVec.ofNat 64 (Model.nConstraintsRust.getD (6 - k) 0) →
        (y + R .x24).toNat = Model.nConstraintsRust.sum := fun y hy => by
      rw [hy, h24, ofNat_add3, hk, ← ncPart_six]
      rfl
    exact g352 _ _ ⟨⟨⟨⟨rfl, rfl, hB1, WalkT.OpeningsT.keep hpM hpO hA1⟩, rfl, hM3'⟩, hXB', hG', hN', h26,
      hfin _ e10⟩, hHX'⟩

set_option rv_sym.heap true in
/-- `S3X` from step 176: `s3cB`'s run carrying `HX`. -/
theorem s3cX (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needG needC needS needW : Nat} (hnG : 1264 + needG ≤ need) (hnC : 1264 + needC ≤ need)
    (hnS : 1264 + needS ≤ need) (hnW : 1264 + needW ≤ need)
    (hgb : HoldsT env p L.grindingBits.idx needG (fun _ _ => True)
      (fun regs m r' m' => Spec.Transcript.GrindingBits.Post regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + 0))
    (hgc : HoldsT env p L.grindCheck.idx needC (Transcript.GrindCheckB.PreBP env)
      (fun r m r' m' => Transcript.GrindCheckB.PostB env r m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + 0)
      GrindCheck.Out)
    (hsa : HoldsT env p L.sample.idx needS (Transcript.SampleT.PreT env)
      (fun r m r' m' => Transcript.SampleB.PostB env r m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + 0)
      Sample.Out)
    (hpw : HoldsT env p L.powers.idx needW (Field.PowersB.PreB env)
      (fun regs m r' m' => Field.PowersT.PostT env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + Field.PowersB.powBudget regs m)
      (Spec.Whir.SretOut Layouts.Vec.byteSize))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hfit : True → (env.next m).toNat + k48 + cS3 ≤ env.heapEnd.toNat)
    (g384 : Goes env p i Q ret top rest regs m 384 X192)
    (g504 : Goes env p i Q ret top rest regs m 504 I252X) : Goes env p i Q ret top rest regs m 352 C3X := by
  intro R M hI
  have hlim : env.stackLimit.toNat + 1264 ≤ top.toNat := by omega
  have hlay := env.layout
  have htop := hW.top_le
  have hgc' := gcSealedB hgc (top := top)
  have hsa' := saSealedB hsa (top := top)
  have hpw' := pwSealedB hpw hlim htop hal
  obtain ⟨⟨⟨⟨hR2, hR8, hB, hpM⟩, h22, hM3⟩, hXB, hG, hN, h26, h24⟩, hHX⟩ := hI
  have hpO : env.Owned M top (regs .x13) Layouts.Proof.byteSize :=
    ⟨by have := hB.1.1.1; rcases hC.pO.1 with h | h <;> omega, hC.pO.2⟩
  have hRR : R .x2 = top + 18446744073709550352#64 ∧ R .x8 = regs .x10 ∧ R .x22 = regs .x12 := ⟨hR2, hR8, h22⟩
  clear hR2 hR8 h22
  have hX := PLift.up (And.intro hM3 (And.intro hpM (And.intro hXB (And.intro hG hHX))))
  clear hM3 hpM hXB hG hHX
  have esp : (top + 18446744073709550352#64).toNat = top.toNat - 1264 := by tn
  have etr : (tr top).toNat = top.toNat - 1112 := by tn
  have hst : env.Static M := hB.1.2.2.1
  have hnx : (env.next M).toNat ≤ env.heapEnd.toNat := hB.1.1.2.1
  have hW' : Windows env (top + 18446744073709550352#64) M := (hW.after hB.1.2.1 hB.1.1.1).callee (by omega)
  have hwS := hC.wS
  have haS := hC.aS
  have hhS := hC.hS
  unfold InWin at hwS
  simp only [Layouts.ResultSummary.byteSize] at hwS
  have hwS' : env.stackLimit.toNat ≤ (regs .x10).toNat ∧ (regs .x10).toNat + 80 ≤ 0xc0000000 := by omega
  clear hwS
  replace hC := fun (_ : True) => hC
  rv_introT hRR
  rv_symT hp stop [384, 504] with [hL, hlim] using [hgb, hgc', hsa', hpw']
  all_goals
    obtain ⟨hM3, hpM, hXB, hG, hHX⟩ := hX.down
    obtain ⟨hB1, hA1⟩ := hB.callKeep hpO hret1_14 (fun a ha => ha.elim) hret1_18 hret1_15 hlim
    have hM31 := hM3.keep hA1 (by omega) fun b hb =>
      keep1_1 b (Tactic.le_of_toNat (by unfold FrameW at hb; rw [esp]; omega))
    have hHX1 := hHX.keep hA1 (by omega) fun b hb =>
      keep1_1 b (Tactic.le_of_toNat (by unfold FrameW at hb; rw [esp]; omega))
    have hXB1 := hXB.keep hM3 hB (hC trivial) hlim hA1 (hB1.2.2.2.trans hB.2.2.2.symm) fun b hb =>
      keep1_1 b (Tactic.le_of_toNat (by unfold FrameW at hb; rw [esp]; omega))
    have hG1 := ground_keep3 hG (keep1_1 _ (Tactic.le_of_toNat (by rw [esp, etr]; omega)))
    have hpO1 := hA1.owned_keep hpO
  · unfold GcPreB WalkT.GcPre; exact ⟨⟨rfl, rfl, hB1.2.1, hB1.2.2.1⟩, hG1, hXB1.1⟩
  all_goals
    have hpost := hret2_16
    unfold GcPostB WalkT.GcPost at hpost
    obtain ⟨⟨hT2, hO2, h3282⟩, hn2⟩ := hpost
    obtain ⟨hB2, hA2⟩ := BaseM.call hB1 hret2_14 (fun a ha => by have := WalkT.gcOut (by omega) rfl ha; omega)
      hret2_17 hret2_15 hlim hT2 hO2 h3282
    obtain ⟨-, -, hr2⟩ := WalkT.mem_call hB1.1 hret2_14
      (fun a ha => by have := WalkT.gcOut (by omega) rfl ha; omega) hret2_17 hret2_15 hlim
    have hs2 : ∀ b : Word, FrameW top b → _ := fun b hb => hr2 b (by unfold FrameW at hb; omega) fun ho => by
      have := WalkT.gcOut (by omega) rfl ho; unfold FrameW at hb; omega
    have hM32 := hM31.keep hA2 (by omega) hs2
    have hHX2 := hHX1.keep hA2 (by omega) hs2
    have hXB2 := hXB1.keep hM31 hB1 (hC trivial) hlim hA2 h3282 hs2
    have hpO2 := hA2.owned_keep hpO1
    have hnx2 : (env.next m2).toNat ≤ env.heapEnd.toNat := hB2.1.1.2.1
  · unfold WalkT.SaPre; exact ⟨rfl, rfl, hB2.2.1.1, hB2.2.2.1.sponge⟩
  · unfold PwPreB WalkT.PwPre
    have hS3 := hret3_16
    unfold SaPostB at hS3
    have hn3 := hS3.2.2
    have hs := nc_sum3
    have hf := hfit trivial
    refine ⟨⟨rfl, rfl⟩, ?_, ?_⟩
    · show (R .x24 + 3#64).toNat = _
      rw [toNat_add_ofNat (by omega)]; omega
    · have h17 := hret1_17
      linarith
  · have hS3 := hret3_16
    unfold SaPostB at hS3
    obtain ⟨hS3, hG3, hn3⟩ := hS3
    unfold WalkT.SaPost at hS3
    have hq := hB2.2.2.2
    have hpq : (regs .x13).toNat + 48 ≤ (env.next m2).toNat ∨ top.toNat ≤ (regs .x13).toNat := hpO2.1
    have hpq2 : (regs .x13).toNat + 48 < 2 ^ 64 := hpO2.2
    obtain ⟨hT3, hO3, h3283⟩ := hB2.2.1.frameS hS3 hB2.2.2.1 hret3_14 hnx2 (by rw [esp]; omega)
      (fun ho => by have := WalkT.saOut (by omega) rfl ho; rw [toNat_add_ofNat (by omega)] at this; omega)
      (fun k hk ho => by
        have := WalkT.saOut (by omega) rfl ho
        rw [hq, toNat_add_ofNat (by omega)] at this
        rcases hk with rfl | rfl <;> omega)
    obtain ⟨hB3, hA3⟩ := BaseM.call hB2 hret3_14 (fun a ha => by have := WalkT.saOut (by omega) rfl ha; omega)
      hret3_17 hret3_15 hlim hT3 hO3 h3283
    obtain ⟨-, -, hr3⟩ := WalkT.mem_call hB2.1 hret3_14
      (fun a ha => by have := WalkT.saOut (by omega) rfl ha; omega) hret3_17 hret3_15 hlim
    have hs3 : ∀ b : Word, FrameW top b → _ := fun b hb => hr3 b (by unfold FrameW at hb; omega) fun ho => by
      have := WalkT.saOut (by omega) rfl ho; unfold FrameW at hb; omega
    have hM33 := hM32.keep hA3 (by omega) hs3
    have hHX3 := hHX2.keep hA3 (by omega) hs3
    have hXB3 := hXB2.keep hM32 hB2 (hC trivial) hlim hA3 h3283 hs3
    have hpO3 := hA3.owned_keep hpO2
    have hpost := hret4_16
    unfold PwPostB WalkT.PwPost at hpost
    obtain ⟨⟨hV, hLen⟩, hn4⟩ := hpost
    obtain ⟨hB4, hA4⟩ := hB3.callKeep hpO3 hret4_14 (fun a ha => by have := WalkT.pwOut (by omega) rfl ha; omega)
      hret4_17 hret4_15 hlim
    obtain ⟨-, -, hr4⟩ := WalkT.mem_call hB3.1 hret4_14
      (fun a ha => by have := WalkT.pwOut (by omega) rfl ha; omega) hret4_17 hret4_15 hlim
    have hs4 : ∀ b : Word, FrameW top b → _ := fun b hb => hr4 b (by unfold FrameW at hb; omega) fun ho => by
      have := WalkT.pwOut (by omega) rfl ho; unfold FrameW at hb; omega
    have hM34 := hM33.keep hA4 (by omega) hs4
    have hHX4 := hHX3.keep hA4 (by omega) hs4
    have hXB4 := hXB3.keep hM33 hB3 (hC trivial) hlim hA4 (hB4.2.2.2.trans hB3.2.2.2.symm) hs4
    have hG4 := ground_keep3 hG3 (hr4 _ (by rw [etr]; omega) fun ho => by
      have := WalkT.pwOut (by omega) rfl ho; rw [etr] at this; omega)
    have hN4 : (env.next m4).toNat ≤ (env.next m).toNat + k3 := by
      have h17 := hret1_17
      have ek : k3 = k48 + cS3 := rfl
      rw [ek]
      linarith
    obtain ⟨l, bc, hBL, hOk, hRo, hP⟩ := hXB4.2
    exact g504 _ _ ⟨⟨⟨⟨rfl, rfl, hB4, WalkT.OpeningsT.keep hpM hpO (hA1.trans (hA2.trans (hA3.trans hA4)))⟩, rfl,
      rfl, hM34.1, hM34.2.1, hM34.2.2.1, hM34.2.2.2.1, hM34.2.2.2.2, hV, hLen⟩, ⟨hG4, hXB4.1, hN4⟩,
      ⟨l, bc, hBL, hOk, hRo, hP.1, hP.2.1, hP.2.2.1, hP.2.2.2, h26, h24⟩⟩, hHX4.1, hHX4.2⟩
  · obtain ⟨lm, hl⟩ := hM32.1.1
    have hBuf := hM32.2.1.2.2.2.2
    have hhS := (hC trivial).hS
    refine g384 _ _ ⟨⟨⟨rfl, WalkT.outs3 hB2.1 (hC trivial) hlim⟩, lm,
      hl.out3 hhS hwS'.2 (by tn) hnx2 (by omega)⟩, ?_⟩
    rw [WalkT.out3_get hhS hwS'.2 (by tn), WalkT.out3_get hhS hwS'.2 (by tn)]
    exact hBuf.mono (by rw [WalkT.out3_next hhS hwS'.2 (by omega)])


/-- **`S3X`**: `S3B` from `I138X` to `I252X`, with no abort. -/
theorem s3X (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needK needG needC needS needW : Nat} (hnK : 1264 + needK ≤ need) (hnG : 1264 + needG ≤ need)
    (hnC : 1264 + needC ≤ need) (hnS : 1264 + needS ≤ need) (hnW : 1264 + needW ≤ need)
    (hnc : HoldsT env p L.nConstraints.idx needK Layout.TableB.OpPre
      (fun r m r' m' => Spec.Layout.Table.NConstraintsPost r m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + 0))
    (hgb : HoldsT env p L.grindingBits.idx needG (fun _ _ => True)
      (fun regs m r' m' => Spec.Transcript.GrindingBits.Post regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + 0))
    (hgc : HoldsT env p L.grindCheck.idx needC (Transcript.GrindCheckB.PreBP env)
      (fun r m r' m' => Transcript.GrindCheckB.PostB env r m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + 0)
      GrindCheck.Out)
    (hsa : HoldsT env p L.sample.idx needS (Transcript.SampleT.PreT env)
      (fun r m r' m' => Transcript.SampleB.PostB env r m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + 0)
      Sample.Out)
    (hpw : HoldsT env p L.powers.idx needW (Field.PowersB.PreB env)
      (fun regs m r' m' => Field.PowersT.PostT env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + Field.PowersB.powBudget regs m)
      (Spec.Whir.SretOut Layouts.Vec.byteSize)) :
    S3X env p i need := by
  intro Q ret top rest regs m hstk h16 hW hx2 hC hCB houts
  have g504 : Goes env p i Q ret top rest regs m 504 I252X := houts (504, I252X) (by simp)
  have g384 : Goes env p i Q ret top rest regs m 384 X192 := houts (384, X192) (by simp)
  have hfit : True → (env.next m).toNat + k48 + cS3 ≤ env.heapEnd.toNat := fun _ => by
    have f := hCB.fit
    have ew : wB = k48 + cS3 + cS4 + cS5 + cS6 + cS7 + cS8 + cS9 + cP66 := rfl
    rw [ew] at f
    linarith
  exact s3aX p i L hp hstk (by omega) h16 hW hC fun P hP =>
    s3loopX p i L hp hL hnK hnc hstk h16 hW hC hP
      (s3cX p i L hp hL hnG hnC hnS hnW hgb hgc hsa hpw hstk h16 hW hC hfit g384 g504)

end Rv64mc.Proof.WalkB

/-- info: 'Rv64mc.Proof.WalkB.s3X' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.WalkB.s3X
