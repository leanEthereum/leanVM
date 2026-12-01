/-
  Rv64mc.Proof.WalkB.S9

  `walk`'s part `S9` (template labels 665 to 690) with no abort accepted, from `I665X` (`WalkB.S8`) to `I691X`
  (`WalkB.P66`): the out-of-domain claim pushed onto the stack claims, after `RawVec::grow_one` (65) when full.
  `S9B` itself (`I665B` to `I691B`) is not proved: when the vector has room, the claim's stores land in its buffer,
  allocated since `I661B`, and `I665B`'s `LayM` at the state itself does not place the `Layout`'s objects apart from
  that buffer; `I665X` states the `Layout` at `I665`'s `M0`, below whose `NEXT` the stores do not reach.

  `grow_one` goes through `sealedGB`, `WalkT.sealedG` over the no-abort contract (`BoolB1a2.growOneStackClaimW`'s
  statement): called only when full, at most `161` claims, so `Fits` by `cS9_ok`; its postcondition adds the moved
  claims' words (`GPostB`), so the claims' `StackClaimsOk` moves with them. `tail671X` steps the stores from label
  671 as `WalkT.tail671` and gives `I691` by `WalkT.fin691c`; `fin691X` gives the rest: `TB` (the transcript and the
  proof's stream untouched, `tb_keepW`), the `Layout` from `M0` (`WalkB.layM_keep`), the slice `StackClaimsOk` (the
  earlier claims' words kept, the new one an `Eq` weight of the out-of-domain point, `OodW`), `Placed` in the buffer,
  and `a2` the `Layout`'s `stack_log` word.

  ## Main definitions

  * `GPreB`, `GPostB`

  ## Main results

  * `sealedGB`, `tb_keepW`, `fin691X`, `tail671X`, `s9X`
-/

import Rv64mc.Proof.WalkB.S8
import Rv64mc.Proof.WalkB.P66
import Rv64mc.Proof.WalkT.S9

namespace Rv64mc.Proof.WalkB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Spec.Transcript
open Rv64mc.Proof.WalkT (Inv Goes Ctx sp tr fw Hdr BaseM G Scl GPre GPost gne elt st_ok st_ok0 fin691c I665 I691
  X192)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT BufT)
open Rv64mc.Proof.Runtime.WinB (Placed)
open Rv64mc.Proof.Transcript.TranscriptOkB (Ground StreamPlaced)
open Rv64mc.Proof.Whir.EvaluateBasisT (WeightT)
open Rv64mc.Proof.Whir.StackClaimsOkB (StackClaimsOk WeightOk)
open Rv64mc.Proof.Runtime.ExtendDesugaredWT (add_add add0 words_of_bytes wt_move)
open Rv64mc.Proof.Runtime.ExtendDesugaredB (SC weightOk_move weightOk_eq)
open Rv64mc.Proof.Runtime.GrowOneB (GrowOnePreB GrowOnePostB growOneBudget)
open Rv64mc.Gen.Verifier.Walk (Link tmpl)

variable {env : Env}

/-! ## `grow_one` -/

/-- `grow_one`'s arguments at the one call, sealed: `GPre`, and the vector full (its length word its capacity's). -/
@[irreducible] def GPreB (top : Word) (M1 : MachineState) (r : Reg → Word) (M' : MachineState) : Prop :=
  GPre top M1 r M' ∧ M'.getMem (top + 18446744073709551480#64) = M'.getMem (top + 18446744073709551464#64)

/-- What `S9` needs of `grow_one`'s return from `M1`: `GPost`, the first `len` claims' words moved, `NEXT` within
    `cS9`. -/
@[irreducible] def GPostB (env : Env) (top : Word) (M1 : MachineState) (regs : Reg → Word) (m : MachineState)
    (r' : Reg → Word) (M' : MachineState) : Prop :=
  GPost env top M1 regs m r' M' ∧
    (∀ j, j < (vecLen M1 (top + 18446744073709551464#64)).toNat → ∀ c, c < 80 → c % 8 = 0 →
      M'.getMem (vecPtr M' (top + 18446744073709551464#64) + BitVec.ofNat 64 (80 * j + c)) =
        M1.getMem (vecPtr M1 (top + 18446744073709551464#64) + BitVec.ofNat 64 (80 * j + c))) ∧
    (env.next M').toNat ≤ (env.next M1).toNat + cS9

/-- **`grow_one`'s no-abort contract at the one call**, from a memory `M1` where the stack claims are `VecT` with
    weights, at most `161` of them, the heap holding `cS9`: `GPreB` to `GPostB`, writing only the header. -/
theorem sealedGB {p : Lprog (Op Reg) Reg} {j needG : Nat} {top : Word} {M1 : MachineState}
    (hg : HoldsT env p j needG (GrowOnePreB env Layouts.StackClaim.byteAlign Layouts.StackClaim.byteSize)
      (fun regs m r' m' => GrowOnePostB env Layouts.StackClaim.byteSize regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + growOneBudget Layouts.StackClaim.byteSize regs m) GrowOut)
    (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat) (hV : VecT env M1 (top + 18446744073709551464#64) 80)
    (hS : Scl env M1 (sp top) (vecCap M1 (top + 18446744073709551464#64)) (vecPtr M1 (top + 18446744073709551464#64))
      (vecLen M1 (top + 18446744073709551464#64)))
    (hl161 : (vecLen M1 (top + 18446744073709551464#64)).toNat ≤ 161)
    (hfit : (env.next M1).toNat + cS9 ≤ env.heapEnd.toNat) :
    HoldsT env p j needG (GPreB top M1) (GPostB env top M1) (fun _ _ b => Hdr top b) := by
  have hlay := env.layout
  have e458 : (top + 18446744073709551464#64).toNat = top.toNat - 152 := fw (by omega) rfl
  have esp : (sp top).toNat = top.toNat - 1264 := fw (by omega) rfl
  have e468w : top + 18446744073709551464#64 + 16#64 = top + 18446744073709551480#64 := by
    rw [BitVec.add_assoc]; rfl
  have hbud : ∀ r : Reg → Word, r .x10 = top + 18446744073709551464#64 →
      M1.getMem (top + 18446744073709551480#64) = M1.getMem (top + 18446744073709551464#64) →
      (M1.getMem (rvCapAt (r .x10))).toNat ≤ 161 := fun r e10 ec => by
    rw [e10, Runtime.GrowOne.rvCapAt_eq, ← ec, ← e468w, ← Runtime.VecHdrT.vecLen_eq]; exact hl161
  refine Isa.TContract.mono hg (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' M'' hp hq => ?_) (fun _ _ _ _ _ _ _ h => h)
  · unfold GPreB GPre at hcp
    obtain ⟨⟨e2, e10, eM⟩, ec⟩ := hcp
    subst M'
    have hc161 := hbud r e10 ec
    refine ⟨?_, by simp only [Layouts.StackClaim.byteSize]; omega, by decide, ?_⟩
    · have hraw := hV.2.1
      obtain ⟨-, -, hb, hc⟩ := hV.2.1
      unfold Runtime.GrowAmortizedT.GrowPreT GrowPre
      rw [e10, e2]
      refine ⟨⟨⟨.inr (by rw [esp, e458]; omega), by simp only [Layouts.RawVecInner.byteSize]; omega⟩,
        by decide, by decide, by decide, ?_, hc⟩, hraw⟩
      rcases hb with h | ⟨-, h, -⟩
      · exact .inl h
      · exact .inr h
    · unfold Fits growOneBudget
      exact le_trans (Nat.add_le_add_left (cS9_ok hc161) _) hfit
  · obtain ⟨⟨⟨-, he2⟩, -, -, hnx1, hcp, -⟩, hW1⟩ := hp
    unfold GPreB GPre at hcp
    obtain ⟨⟨e2, e10, eM⟩, ec⟩ := hcp
    subst M'
    have hc161 := hbud r e10 ec
    have et : top' = sp top := he2.symm.trans e2
    subst et
    obtain ⟨⟨hab, hfr, hst, ⟨⟨⟨hgc, hgf, hgb⟩, hraw⟩, -⟩, hnb⟩, hc⟩ := hq
    have hbudle : growOneBudget Layouts.StackClaim.byteSize r M1 ≤ cS9 := cS9_ok hc161
    rw [e10] at hgc hgf hgb hraw
    rw [Runtime.GrowOne.rvCapAt_eq] at hgc hgf hgb
    rw [Runtime.GrowOne.rvPtrAt_eq] at hgf hgb
    simp only [Layouts.StackClaim.byteSize] at hgf hgb hraw
    rw [← Runtime.VecHdrT.vecPtr_eq M'', ← Runtime.VecHdrT.vecPtr_eq M1] at hgb
    rw [← Runtime.VecHdrT.vecPtr_eq M''] at hgf
    rw [← Runtime.VecHdrT.vecCap_eq M1 (top + 18446744073709551464#64),
      ← Runtime.VecHdrT.vecCap_eq M'' (top + 18446744073709551464#64)] at hgc
    rw [← Runtime.VecHdrT.vecCap_eq M'' (top + 18446744073709551464#64)] at hgf
    rw [← Runtime.VecHdrT.vecCap_eq M1 (top + 18446744073709551464#64)] at hgb
    obtain ⟨hf1', hf2'⟩ := hgf
    have hS2 := hS
    obtain ⟨hb1, hlc, hc1, hw1⟩ := hS2
    have e460 : (top + 18446744073709551464#64 + 8#64).toNat = top.toNat - 144 := by
      rw [BitVec.toNat_add, e458, BitVec.toNat_ofNat]; omega
    have e468 : (top + 18446744073709551464#64 + 16#64).toNat = top.toNat - 136 := by
      rw [BitVec.toNat_add, e458, BitVec.toNat_ofNat]; omega
    have hgo : ∀ b, GrowOut r M1 b → Hdr top b := fun b h => by
      unfold GrowOut at h
      rw [e10, Runtime.GrowOne.rvCapAt_eq, Runtime.GrowOne.rvPtrAt_eq] at h
      unfold Hdr InRange
      rcases h with h | h <;> subst h
      · rw [e458]; omega
      · rw [e460, e458]; omega
    have hlen : M''.getMem (top + 18446744073709551464#64 + 16#64) =
        M1.getMem (top + 18446744073709551464#64 + 16#64) :=
      hfr.getMem_above (by omega) (by rw [esp, e468]; omega) fun h => by
        unfold GrowOut at h
        rw [e10, Runtime.GrowOne.rvCapAt_eq, Runtime.GrowOne.rvPtrAt_eq] at h
        rcases h with h | h <;> have := congrArg BitVec.toNat h
        · rw [e468, e458] at this; omega
        · rw [e468, e460] at this; omega
    have hnx := hW1.next_ge
    have hnM : (env.next M1).toNat ≤ (env.next M'').toNat := hfr.1
    have hnE : (env.next M'').toNat ≤ env.heapEnd.toNat := hfr.2.1
    have hpa : (vecPtr M'' (top + 18446744073709551464#64)).toNat % 8 = 0 := by
      obtain ⟨-, -, hb', -⟩ := hraw
      rw [Runtime.GrowOne.rvCapAt_eq, Runtime.GrowOne.rvPtrAt_eq, ← Runtime.VecHdrT.vecPtr_eq M'',
        ← Runtime.VecHdrT.vecCap_eq M'' (top + 18446744073709551464#64)] at hb'
      rcases hb' with h | ⟨-, -, h⟩
      · omega
      · exact h
    have hwc : ∀ j, j < (vecLen M1 (top + 18446744073709551464#64)).toNat → ∀ c, c < 80 → c % 8 = 0 →
        M''.getMem (vecPtr M'' (top + 18446744073709551464#64) + BitVec.ofNat 64 (80 * j + c)) =
          M1.getMem (vecPtr M1 (top + 18446744073709551464#64) + BitVec.ofNat 64 (80 * j + c)) :=
      fun j hj c hc hc8 => by
        have hcj : j < (vecCap M1 (top + 18446744073709551464#64)).toNat := by omega
        obtain ⟨hp1, hp2, hp3⟩ := hb1.resolve_left (by omega)
        unfold Env.Live at hp2
        exact words_of_bytes hpa hp3 (by omega) (by omega) hgb (by omega) (by omega)
    refine ⟨⟨hab, ⟨hfr.1, hfr.2.1, fun a ha => hfr.2.2 a fun hw => ha ?_⟩, hst, ?_⟩, hc⟩
    · rcases hw with hw | hw | hw | hw
      · exact .inl hw
      · exact .inr (.inl hw)
      · exact .inr (.inr (.inl hw))
      · exact .inr (.inr (.inr (hgo a hw)))
    unfold GPostB GPost
    refine ⟨⟨⟨hV.1, hraw, ?_⟩, hlen, hgc, hf1', fun j hj => ?_⟩, hwc,
      le_trans hnb (Nat.add_le_add_left hbudle _)⟩
    · show (M''.getMem (top + 18446744073709551464#64 + 16#64)).toNat ≤ _
      rw [hlen]; exact Nat.le_trans hlc (by omega)
    · have hcj : j < (vecCap M1 (top + 18446744073709551464#64)).toNat := by omega
      have hjc : 80 * j + 80 ≤ (vecCap M1 (top + 18446744073709551464#64)).toNat * 80 := by omega
      have ew : (vecPtr M'' (top + 18446744073709551464#64) + BitVec.ofNat 64 (80 * j)).toNat =
          (vecPtr M'' (top + 18446744073709551464#64)).toNat + 80 * j := toNat_add_ofNat (by omega)
      refine wt_move (hw1 j hj) (.inl ⟨by rw [ew]; omega, by rw [ew]; omega⟩) (by rw [ew]; omega)
        ⟨.inl (by rw [ew]; omega), by rw [ew]; omega⟩ (fun c hc hc8 => ?_) hnM
      rw [add_add, add_add]
      exact hwc j hj c (by omega) hc8

/-! ## The claim's stores -/

/-- **`TB` kept** by a memory with the entry's heap below its `NEXT` and the frame from `sp` but the stack claims'
    header, `NEXT` no lower. -/
theorem tb_keepW {top : Word} {regs : Reg → Word} {m M X : MachineState} {c c' : Nat}
    (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat) (hC : Ctx env top regs m)
    (h328 : M.getMem (tr top + 328#64) = regs .x13)
    (hk : ∀ b : Word, b.toNat < (env.next m).toNat → X.getMem b = M.getMem b)
    (hab : ∀ b : Word, top.toNat - 1264 ≤ b.toNat → ¬ Hdr top b → X.getMem b = M.getMem b)
    (hnx : (env.next M).toNat ≤ (env.next X).toNat)
    (hT : TB env top m c M) (hn : (env.next X).toNat ≤ (env.next m).toNat + c') : TB env top m c' X := by
  have h12 : 1264 ≤ top.toNat := by omega
  obtain ⟨hG, hS, -⟩ := hT
  have etr : (tr top).toNat = top.toNat - 1112 := fw (by omega) rfl
  have e328 : (tr top + 328#64).toNat = top.toNat - 784 := by
    rw [toNat_add_ofNat (by have := top.isLt; omega), etr]; omega
  have hpO := hC.pO
  simp only [Env.Owned, Layouts.Proof.byteSize] at hpO
  have kp : ∀ j : Nat, j + 8 ≤ 48 →
      X.getMem (regs .x13 + BitVec.ofNat 64 j) = M.getMem (regs .x13 + BitVec.ofNat 64 j) := fun j hj => by
    have e : (regs .x13 + BitVec.ofNat 64 j).toNat = (regs .x13).toNat + j := toNat_add_ofNat (by omega)
    rcases hpO.1 with h | h
    · exact hk _ (by rw [e]; omega)
    · exact hab _ (by rw [e]; omega) (not_hdr h12 (.inr (by rw [e]; omega)))
  refine ⟨?_, ?_, hn⟩
  · show X.getMem (tr top) = 0#64
    rw [hab _ (by rw [etr]; omega) (not_hdr h12 (.inl (by rw [etr]; omega)))]
    exact hG
  · unfold StreamPlaced at hS ⊢
    rw [hab (tr top + 328#64) (by rw [e328]; omega) (not_hdr h12 (.inl (by rw [e328]; omega))), h328]
    rw [h328] at hS
    rw [kp 16 (by decide), kp 8 (by decide)]
    rcases hS with h | h
    · exact .inl h
    · right
      unfold Placed at h ⊢
      omega

/-- **`I691X` but `I691`, after the claim's stores**: from `M0` where `G` holds and a memory `X` changed since only in
    the stack claims' header and what was allocated, `TB` within `k9` and `M0`'s `Layout` with the first `n` claims
    fitting its `stack_log` in `X`, a memory `X'` that differs from `X` only in the claim's `80` bytes at
    `ptr + 80 n`, holding an `Eq` tag and the out-of-domain point's length; `a2` the `Layout`'s `stack_log` word. -/
theorem fin691X {ret top n : Word} {regs R' : Reg → Word} {m M0 X X' : MachineState}
    (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat) (hC : Ctx env top regs m) (hG0 : G env ret top regs m M0)
    (hf : env.Frame (sp top) (Hdr top) M0 X) (hV : VecT env X (top + 18446744073709551464#64) 80)
    (hn : n.toNat + 1 ≤ (vecCap X (top + 18446744073709551464#64)).toNat)
    (hfr : (env.next M0).toNat ≤ (vecPtr X (top + 18446744073709551464#64)).toNat)
    (hTB : TB env top m k9 X)
    (hLX : LayM env M0 (lay top) fun l => OodW top X l ∧
      StackClaimsOk l.stackLog (vecPtr X (top + 18446744073709551464#64)) n.toNat X ∧ n.toNat ≤ 161)
    (hk : ∀ b : Word, (b.toNat < (vecPtr X (top + 18446744073709551464#64)).toNat + 80 * n.toNat ∨
      (vecPtr X (top + 18446744073709551464#64)).toNat + 80 * n.toNat + 80 ≤ b.toNat) → X'.getMem b = X.getMem b)
    (h0 : X'.getMem (vecPtr X (top + 18446744073709551464#64) + BitVec.ofNat 64 (80 * n.toNat)) =
      0x8000000000000000#64)
    (h24 : X'.getMem (vecPtr X (top + 18446744073709551464#64) + BitVec.ofNat 64 (80 * n.toNat) + 24#64) =
      X.getMem (top + 18446744073709550448#64))
    (hnx : env.next X' = env.next X)
    (hR21 : R' .x21 = vecPtr X (top + 18446744073709551464#64)) (hR22 : R' .x22 = n + 1#64)
    (hR12 : R' .x12 = X'.getMem (top + 18446744073709551032#64)) :
    TB env top m k9 X' ∧ LayM env X' (lay top) fun l => (R' .x22).toNat ≤ 162 ∧
      StackClaimsOk l.stackLog (R' .x21) (R' .x22).toNat X' ∧
      ((R' .x22).toNat = 0 ∨ Placed env X' (R' .x21) (80 * (R' .x22).toNat)) ∧ (R' .x12).toNat = l.stackLog := by
  have hlay := env.layout
  have h12 : 1264 ≤ top.toNat := by omega
  have esp : (sp top).toNat = top.toNat - 1264 := fw (by omega) rfl
  have hV' := hV
  obtain ⟨-, ⟨-, -, hb, -⟩, -⟩ := hV'
  rw [Runtime.GrowOne.rvCapAt_eq, Runtime.GrowOne.rvPtrAt_eq, ← Runtime.VecHdrT.vecPtr_eq X,
    ← Runtime.VecHdrT.vecCap_eq X (top + 18446744073709551464#64)] at hb
  obtain ⟨hp1, hp2, hp3⟩ := hb.resolve_left (by omega)
  unfold Env.Live at hp2
  have hnE : (env.next X).toNat ≤ env.heapEnd.toNat := hf.2.1
  have hB0 := hG0.1
  have hnm : (env.next m).toNat ≤ (env.next M0).toNat := hB0.1.1.1
  have hn0 : (env.next M0).toNat ≤ env.heapEnd.toNat := hB0.1.1.2.1
  have kS : ∀ b : Word, top.toNat - 1264 ≤ b.toNat → X'.getMem b = X.getMem b := fun b h =>
    hk b (.inr (by omega))
  have kL : ∀ b : Word, b.toNat < (env.next M0).toNat → X'.getMem b = X.getMem b := fun b h =>
    hk b (.inl (by omega))
  have kF : ∀ b : Word, top.toNat - 1264 ≤ b.toNat → ¬ Hdr top b → X.getMem b = M0.getMem b := fun b h1 h2 =>
    hf.getMem_above (by rw [esp]; omega) (by rw [esp]; exact h1) h2
  have etr : (tr top + 328#64).toNat = top.toNat - 784 := by
    rw [toNat_add_ofNat (by rw [fw (k := 1112) (by omega) rfl]; omega), fw (k := 1112) (by omega) rfl]; omega
  have h328 : X.getMem (tr top + 328#64) = regs .x13 :=
    (kF _ (by rw [etr]; omega) (not_hdr h12 (.inl (by rw [etr]; omega)))).trans hB0.2.2.2
  refine ⟨tb_keepW hlim hC h328 (fun b hb => kL b (by omega)) (fun b h _ => kS b h) (by rw [hnx])
    hTB (by rw [hnx]; exact hTB.2.2), ?_⟩
  obtain ⟨lm, hLW⟩ := hG0.2.2.1.1
  have hbc : M0.getMem (lay top + 144#64) = regs .x11 := hLW.2.2.2.2.2.2.1
  have hK : HeapKept env M0 X' := ⟨by rw [hnx]; exact hf.1, fun b hb => (kL b hb).trans
    (hf.getMem_below_next hn0 hb fun h => by
      unfold Hdr InRange at h; rw [fw (k := 152) (by omega) rfl] at h; omega)⟩
  obtain ⟨l, bc, hBL, hOk, hR, hP⟩ := hLX
  have hsl : (M0.getMem (lay top + 168#64)).toNat = l.stackLog := by
    rw [show lay top + 168#64 = lay top + BitVec.ofNat 64 Layouts.Layout.stack_log from rfl, hBL.stackLog,
      BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by have := hOk.ok.stackLog.2; omega)
  have e2a8 : (top + 18446744073709551032#64).toNat = top.toNat - 584 := fw (by omega) rfl
  have e168 : lay top + 168#64 = top + 18446744073709551032#64 := by rw [BitVec.add_assoc]; rfl
  have e60 : (top + 18446744073709550448#64).toNat = top.toNat - 1168 := fw (by omega) rfl
  have hn1 : (n + 1#64).toNat = n.toNat + 1 := by rw [BitVec.toNat_add]; simp; omega
  refine layM_keep (P := fun l => (OodW top X l ∧
      StackClaimsOk l.stackLog (vecPtr X (top + 18446744073709551464#64)) n.toNat X ∧ n.toNat ≤ 161) ∧
      (M0.getMem (lay top + 168#64)).toNat = l.stackLog) hlim hC hbc hnm hK
    (fun b h1 h2 => (kS b h1).trans (kF b h1 h2)) ⟨l, bc, hBL, hOk, hR, hP, hsl⟩
    fun l' ⟨⟨hO, hsc, h161⟩, hs'⟩ => ⟨?_, ?_, ?_, ?_⟩
  · rw [hR22, hn1]; omega
  · rw [hR21, hR22, hn1]
    intro j hj
    simp only [Layouts.StackClaim.byteSize] at hsc ⊢
    have ew : (vecPtr X (top + 18446744073709551464#64) + BitVec.ofNat 64 (80 * j)).toNat =
        (vecPtr X (top + 18446744073709551464#64)).toNat + 80 * j := toNat_add_ofNat (by omega)
    rcases Nat.lt_or_ge j n.toNat with hjn | hjn
    · refine weightOk_move (hsc j hjn) fun c hc _ => hk _ (.inl ?_)
      rw [toNat_add_ofNat (by rw [ew]; omega), ew]; omega
    · rw [show j = n.toNat by omega]
      exact weightOk_eq h0 (by rw [h24]; exact hO)
  · right
    rw [hR21, hR22, hn1]
    unfold Placed
    left
    rw [hnx]
    omega
  · rw [hR12, kS _ (by rw [e2a8]; omega), kF _ (by rw [e2a8]; omega) (not_hdr h12 (.inl (by rw [e2a8]; omega))),
      ← e168]
    exact hs'

/-- **`I691X` at the template's six stores** at `d`: `WalkT.fin691c` and `fin691X`, `a2` read from the `Layout`'s
    `stack_log` word after the stores. -/
theorem fin691cX {ret top n d v0 v1 v2 v3 v4 v5 : Word} {regs R' : Reg → Word} {m M0 X : MachineState}
    (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat) (hC : Ctx env top regs m) (hG0 : G env ret top regs m M0)
    (hf : env.Frame (sp top) (Hdr top) M0 X) (hc : X.code = M0.code) (hst : env.Static X)
    (hV : VecT env X (top + 18446744073709551464#64) 80)
    (hE : ∀ j, j < n.toNat →
      WeightT env X (sp top) (vecPtr X (top + 18446744073709551464#64) + BitVec.ofNat 64 (80 * j)))
    (hn : n.toNat + 1 ≤ (vecCap X (top + 18446744073709551464#64)).toNat)
    (hfr : (env.next M0).toNat ≤ (vecPtr X (top + 18446744073709551464#64)).toNat)
    (hd : d = vecPtr X (top + 18446744073709551464#64) + BitVec.ofNat 64 (80 * n.toNat))
    (hv0 : v0 = 0x8000000000000000#64) (hv1 : v1 = (X.setMem d v0).getMem (top + 18446744073709550432#64))
    (hv2 : v2 = ((X.setMem d v0).setMem (d + 8#64) v1).getMem (top + 18446744073709550440#64))
    (hv3 : v3 = (((X.setMem d v0).setMem (d + 8#64) v1).setMem (d + 16#64) v2).getMem
      (top + 18446744073709550448#64))
    (hR2 : R' .x2 = sp top) (hR8 : R' .x8 = regs .x10) (hR21 : R' .x21 = vecPtr X (top + 18446744073709551464#64))
    (hR22 : R' .x22 = n + 1#64) (hR23 : R' .x23 = 18446744073709551615#64) (hTB : TB env top m k9 X)
    (hLX : LayM env M0 (lay top) fun l => OodW top X l ∧
      StackClaimsOk l.stackLog (vecPtr X (top + 18446744073709551464#64)) n.toNat X ∧ n.toNat ≤ 161)
    (hR12 : R' .x12 = ((((((X.setMem d v0).setMem (d + 8#64) v1).setMem (d + 16#64) v2).setMem
      (d + 24#64) v3).setMem (d + 64#64) v4).setMem (d + 72#64) v5).getMem (top + 18446744073709551032#64)) :
    I691X env ret top regs m R' ((((((X.setMem d v0).setMem (d + 8#64) v1).setMem (d + 16#64) v2).setMem
      (d + 24#64) v3).setMem (d + 64#64) v4).setMem (d + 72#64) v5) := by
  refine ⟨fin691c hlim hC hG0 hf hc hst hV hE hn hfr hd hv0 hv1 hv2 hv3 hR2 hR8 hR21 hR22 hR23, ?_⟩
  have hlay := env.layout
  have e50 : (top + 18446744073709550432#64).toNat = top.toNat - 1184 := fw (by omega) rfl
  have e58 : (top + 18446744073709550440#64).toNat = top.toNat - 1176 := fw (by omega) rfl
  have e60 : (top + 18446744073709550448#64).toNat = top.toNat - 1168 := fw (by omega) rfl
  have hV' := hV
  obtain ⟨-, ⟨-, -, hb, -⟩, -⟩ := hV'
  rw [Runtime.GrowOne.rvCapAt_eq, Runtime.GrowOne.rvPtrAt_eq, ← Runtime.VecHdrT.vecPtr_eq X,
    ← Runtime.VecHdrT.vecCap_eq X (top + 18446744073709551464#64)] at hb
  obtain ⟨-, hp2, -⟩ := hb.resolve_left (by omega)
  unfold Env.Live at hp2
  have hnE : (env.next X).toNat ≤ env.heapEnd.toNat := hf.2.1
  have ed : d.toNat = (vecPtr X (top + 18446744073709551464#64)).toNat + 80 * n.toNat := by
    rw [hd]; exact toNat_add_ofNat (by omega)
  have dk : ∀ k : Nat, k < 80 → (d + BitVec.ofNat 64 k).toNat = d.toNat + k := fun k hk => by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have d8 := dk 8 (by omega)
  have d16 := dk 16 (by omega)
  have d24 := dk 24 (by omega)
  have d64 := dk 64 (by omega)
  have d72 := dk 72 (by omega)
  have g1 : v1 = X.getMem (top + 18446744073709550432#64) := by rw [hv1, gne (by omega)]
  have g2 : v2 = X.getMem (top + 18446744073709550440#64) := by
    rw [hv2, gne (by rw [d8]; omega), gne (by omega)]
  have g3 : v3 = X.getMem (top + 18446744073709550448#64) := by
    rw [hv3, gne (by rw [d16]; omega), gne (by rw [d8]; omega), gne (by omega)]
  have hk : ∀ b : Word, (b.toNat < d.toNat ∨ d.toNat + 80 ≤ b.toNat) →
      ((((((X.setMem d v0).setMem (d + 8#64) v1).setMem (d + 16#64) v2).setMem (d + 24#64) v3).setMem
        (d + 64#64) v4).setMem (d + 72#64) v5).getMem b = X.getMem b := fun b h => by
    rw [gne (by rw [d72]; omega), gne (by rw [d64]; omega), gne (by rw [d24]; omega), gne (by rw [d16]; omega),
      gne (by rw [d8]; omega), gne (by omega)]
  subst hd
  refine fin691X hlim hC hG0 hf hV hn hfr hTB hLX (fun b h => hk b (by rw [ed]; exact h)) ?_ ?_
    (hk env.nextAddr (.inr (by rw [ed]; omega))) hR21 hR22 hR12
  · rw [gne (by rw [d72]; omega), gne (by rw [d64]; omega), gne (by rw [d24]; omega), gne (by rw [d16]; omega),
      gne (by rw [d8]; omega), MachineState.getMem_setMem_eq, hv0]
  · rw [gne (by rw [d72, d24]; omega), gne (by rw [d64, d24]; omega), MachineState.getMem_setMem_eq, g3]

/-- **From label 671 to `I691X`**: the claim's stores into a buffer with room, allocated after `M0`, `TB` and `M0`'s
    `Layout` as `fin691X` asks. -/
theorem tail671X (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs R1 : Reg → Word} {m M0 X : MachineState}
    (g691 : Goes env p i Q ret top rest regs m 1382 I691X)
    (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat) (hal : top.toNat % 16 = 0) (hWX : Windows env top X)
    (hC : Ctx env top regs m)
    (hG0 : G env ret top regs m M0) (hf : env.Frame (sp top) (Hdr top) M0 X) (hc : X.code = M0.code)
    (hst : env.Static X) (hV : VecT env X (top + 18446744073709551464#64) 80)
    (hE : ∀ j, j < (R1 .x22).toNat →
      WeightT env X (sp top) (vecPtr X (top + 18446744073709551464#64) + BitVec.ofNat 64 (80 * j)))
    (hn : (R1 .x22).toNat + 1 ≤ (vecCap X (top + 18446744073709551464#64)).toNat)
    (hfr : (env.next M0).toNat ≤ (vecPtr X (top + 18446744073709551464#64)).toNat)
    (hR2 : R1 .x2 = top + 18446744073709550352#64) (hR8 : R1 .x8 = regs .x10) (hTB : TB env top m k9 X)
    (hLX : LayM env M0 (lay top) fun l => OodW top X l ∧
      StackClaimsOk l.stackLog (vecPtr X (top + 18446744073709551464#64)) (R1 .x22).toNat X ∧
        (R1 .x22).toNat ≤ 161) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1342, ret, top⟩ :: rest, R1, X⟩ := by
  have hlay := env.layout
  have e472 : top + 18446744073709551464#64 + 8#64 = top + 18446744073709551472#64 := by
    rw [BitVec.add_assoc]; rfl
  have hV' := hV
  obtain ⟨-, ⟨-, -, hb, hc63⟩, -⟩ := hV'
  rw [Runtime.GrowOne.rvCapAt_eq, Runtime.GrowOne.rvPtrAt_eq,
    ← Runtime.VecHdrT.vecCap_eq X (top + 18446744073709551464#64)] at hb
  rw [Runtime.GrowOne.rvCapAt_eq, ← Runtime.VecHdrT.vecCap_eq X (top + 18446744073709551464#64)] at hc63
  obtain ⟨hp1, hp2, hp3⟩ := hb.resolve_left (by omega)
  unfold Env.Live at hp2
  rw [e472] at hp1 hp2 hp3
  have hnE : (env.next X).toNat ≤ env.heapEnd.toNat := hf.2.1
  have hhe := hWX.heapEnd_le
  have hP2 : (X.getMem (top + 18446744073709551472#64)).toNat + 80 * (R1 .x22).toNat + 80 ≤ 0x78000000 := by
    omega
  have hP2' : (X.getMem (top + 18446744073709551472#64)).toNat + 80 * (R1 .x22).toNat + 80 ≤
      (env.next X).toNat := by omega
  clear hp2 hb hc63
  replace hG0 := fun (_ : True) => hG0
  replace hC := fun (_ : True) => hC
  replace hV := fun (_ : True) => hV
  replace hE := fun (_ : True) => hE
  replace hf := fun (_ : True) => hf
  replace hfr := fun (_ : True) => hfr
  replace hTB := fun (_ : True) => hTB
  replace hLX := fun (_ : True) => hLX
  rv_introT hR2
  rv_symT hp stop [1382] with [hlim]
  rotate_right
  · have hd := elt (P := X.getMem (top + 18446744073709551472#64)) (L := R1 .x22) (by omega)
    refine g691 _ _ (fin691cX hlim (hC trivial) (hG0 trivial) (hf trivial) hc hst (hV trivial) (hE trivial) hn
      (hfr trivial) ?_ rfl rfl rfl rfl rfl hR8 ?_ rfl rfl (hTB trivial) (hLX trivial) ?_)
    · apply BitVec.eq_of_toNat_eq
      rw [hd, Runtime.VecHdrT.vecPtr_eq, e472, toNat_add_ofNat (by omega)]
    · rw [Runtime.VecHdrT.vecPtr_eq, e472]; rfl
    · rw [Tactic.rf_get_x12]
  · exact (st_ok0 hp1 hP2 hp3).1
  · exact (st_ok0 hp1 hP2 hp3).2
  · exact (st_ok (k := 8) hp1 hP2 hp3 (by decide) (by decide)).1
  · exact (st_ok (k := 8) hp1 hP2 hp3 (by decide) (by decide)).2
  · exact (st_ok (k := 16) hp1 hP2 hp3 (by decide) (by decide)).1
  · exact (st_ok (k := 16) hp1 hP2 hp3 (by decide) (by decide)).2
  · exact (st_ok (k := 24) hp1 hP2 hp3 (by decide) (by decide)).1
  · exact (st_ok (k := 24) hp1 hP2 hp3 (by decide) (by decide)).2
  · exact (st_ok (k := 64) hp1 hP2 hp3 (by decide) (by decide)).1
  · exact (st_ok (k := 64) hp1 hP2 hp3 (by decide) (by decide)).2
  · exact (st_ok (k := 72) hp1 hP2 hp3 (by decide) (by decide)).1
  · exact (st_ok (k := 72) hp1 hP2 hp3 (by decide) (by decide)).2

/-! ## The part -/

/-- **`S9` from `I665X` to `I691X`**: the out-of-domain claim pushed onto the stack claims with no abort, after
    `grow_one` when full. -/
theorem s9X (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needG : Nat} (hnG : 1264 + needG ≤ need)
    (hg : HoldsT env p L.rawVecTStackWeightEE_GrowOne.idx needG
      (GrowOnePreB env Layouts.StackClaim.byteAlign Layouts.StackClaim.byteSize)
      (fun regs m r' m' => GrowOnePostB env Layouts.StackClaim.byteSize regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + growOneBudget Layouts.StackClaim.byteSize regs m) GrowOut) :
    PartB env p i need 1330 I665X [(1382, I691X), (384, X192)] := by
  intro Q ret top rest regs m hstk hal hW h2 hC hCB houts R M hI
  have g691 : Goes env p i Q ret top rest regs m 1382 I691X := houts (1382, I691X) (by simp)
  have hlim : env.stackLimit.toNat + 1264 ≤ top.toNat := by omega
  have htop := hW.top_le
  obtain ⟨⟨⟨hR, h8, hB, -⟩, -, -, hV, hS, -⟩, hTB, M0, hG0, hf0, hfr0, hLM⟩ := hI
  have hl161 : (vecLen M (top + 18446744073709551464#64)).toNat ≤ 161 := by
    obtain ⟨-, -, -, -, -, -, -, h⟩ := hLM; exact h
  have hfit : (env.next M).toNat + cS9 ≤ env.heapEnd.toNat := by
    have h1 := hTB.2.2
    have h2 := hCB.fit
    have ew : wB = k8 + cS9 + cP66 := rfl
    rw [ew] at h2
    linarith
  have hs := sealedGB hg hlim hV hS hl161 hfit
  have hk9 : ∀ x : Nat, x ≤ (env.next m).toNat + k8 → x + cS9 ≤ (env.next m).toNat + k9 := fun x h => by
    rw [show k9 = k8 + cS9 from rfl, ← Nat.add_assoc]; exact Nat.add_le_add_right h _
  have hTB9 : TB env top m k9 M := ⟨hTB.1, hTB.2.1, le_trans (Nat.le_add_right _ _) (hk9 _ hTB.2.2)⟩
  have hst : env.Static M := hB.1.2.2.1
  have hnx : (env.next M).toNat ≤ env.heapEnd.toNat := hB.1.1.2.1
  have hW' : Windows env (top + 18446744073709550352#64) M := (hW.after hB.1.2.1 hB.1.1.1).callee (by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
  have hR' : R .x2 = top + 18446744073709550352#64 := hR
  replace hG0 := fun (_ : True) => hG0
  replace hC := fun (_ : True) => hC
  replace hV := fun (_ : True) => hV
  replace hS := fun (_ : True) => hS
  replace hf0 := fun (_ : True) => hf0
  replace hfr0 := fun (_ : True) => hfr0
  replace hB := fun (_ : True) => hB
  replace hTB := fun (_ : True) => hTB
  replace hTB9 := fun (_ : True) => hTB9
  replace hLM := fun (_ : True) => hLM
  replace hk9 := fun (_ : True) => hk9
  clear hR houts hCB hfit hl161
  rv_introT hR'
  rv_symT hp stop [1342] with [hL, hlim] using [hs]
  all_goals
    have hB := hB trivial
    have hG0 := hG0 trivial
    have hS := hS trivial
    have hf0 := hf0 trivial
    have hcM : M.code = M0.code := hB.1.2.1.trans hG0.1.1.2.1.symm
    have hlenE : vecLen M (top + 18446744073709551464#64) = M.getMem (top + 18446744073709551480#64) := by
      rw [Runtime.VecHdrT.vecLen_eq, BitVec.add_assoc]; rfl
    have hcapE : vecCap M (top + 18446744073709551464#64) = M.getMem (top + 18446744073709551464#64) :=
      Runtime.VecHdrT.vecCap_eq _ _
    have hlc := hS.2.1
    rw [hlenE, hcapE] at hlc
  · obtain ⟨l, bc, a1, a2, a3, hO, hsc, h161⟩ := hLM trivial
    unfold SC at hsc
    rw [hlenE] at hsc h161
    refine tail671X p i L hp g691 hlim hal (hW.after hB.1.2.1 hB.1.1.1) (hC trivial) hG0 hf0 hcM hst (hV trivial)
      (fun j hj => hS.2.2.2 j (by rw [hlenE]; exact hj)) ?_ ((hfr0 trivial) ?_) rfl h8 (hTB9 trivial)
      ⟨l, bc, a1, a2, a3, hO, hsc, h161⟩
    · have hne : (M.getMem (top + 18446744073709551480#64)).toNat ≠
          (M.getMem (top + 18446744073709551464#64)).toNat := fun h => hc (BitVec.eq_of_toNat_eq h)
      show (M.getMem (top + 18446744073709551480#64)).toNat + 1 ≤ _
      rw [hcapE]; omega
    · have hne : (M.getMem (top + 18446744073709551480#64)).toNat ≠
          (M.getMem (top + 18446744073709551464#64)).toNat := fun h => hc (BitVec.eq_of_toNat_eq h)
      rw [hlenE, hcapE]; omega
  · unfold GPreB GPre; exact ⟨⟨rfl, rfl, rfl⟩, hc⟩
  · unfold GPostB GPost at hret1_16
    obtain ⟨⟨hV1, -, hcap1, hfr1, hw1⟩, hwc, hnb⟩ := hret1_16
    have hlay := env.layout
    have h12 : 1264 ≤ top.toNat := by omega
    have esp : (sp top).toNat = top.toNat - 1264 := fw (by omega) rfl
    have e60 : (top + 18446744073709550448#64).toNat = top.toNat - 1168 := fw (by omega) rfl
    have hnm : (env.next m).toNat ≤ (env.next M).toNat := hB.1.1.1
    have hf1 : env.Frame (sp top) (Hdr top) M0 m1 :=
      Env.Frame.trans hf0 hret1_14 (Nat.le_refl _) fun a h => .inr (.inr (.inr h))
    have hab : ∀ b : Word, top.toNat - 1264 ≤ b.toNat → ¬ Hdr top b → m1.getMem b = M.getMem b :=
      fun b h1 h2 => hret1_14.getMem_above (by rw [esp]; omega) (by rw [esp]; exact h1) h2
    have hTB1 : TB env top m k9 m1 := tb_keepW hlim (hC trivial) hB.2.2.2
      (fun b hb => hret1_14.getMem_below_next hnx (by omega) fun h => by
        unfold Hdr InRange at h; rw [fw (k := 152) (by omega) rfl] at h; omega)
      hab hret1_14.1 (hTB trivial) (le_trans hnb ((hk9 trivial) _ (hTB trivial).2.2))
    obtain ⟨l, bc, a1, a2, a3, hO, hsc, h161⟩ := hLM trivial
    unfold SC at hsc
    rw [hlenE] at hsc h161
    refine tail671X p i L hp g691 hlim hal (hW.after (hret1_17.trans hB.1.2.1) (by
        have := hB.1.1.1; have := hret1_14.1; omega)) (hC trivial) hG0 hf1 (hret1_17.trans hcM) hret1_15 hV1
      (fun j hj => hw1 j (by rw [hlenE]; exact hj)) ?_ (by have := hf0.1; have := hret1_14.1; omega) rfl h8 hTB1
      ⟨l, bc, a1, a2, a3, ?_, fun j hj => ?_, h161⟩
    · show (M.getMem (top + 18446744073709551480#64)).toNat + 1 ≤ _
      rw [hcapE] at hcap1
      rw [hc]; exact hcap1
    · unfold OodW at hO ⊢
      rw [hab _ (by rw [e60]; omega) (not_hdr h12 (.inl (by rw [e60]; omega)))]
      exact hO
    · refine weightOk_move (hsc j hj) fun c hc' hc8 => ?_
      simp only [Layouts.StackClaim.byteSize]
      rw [add_add, add_add]
      exact hwc j (by rw [hlenE]; exact hj) c hc' hc8

end Rv64mc.Proof.WalkB

/-- info: 'Rv64mc.Proof.WalkB.s9X' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.WalkB.s9X
