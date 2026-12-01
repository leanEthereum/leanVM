/-
  Rv64mc.Proof.Keccak.VerifyKeccakT.Tail3

  `verify_keccak`'s `Ok` (label 543): the bound on the claim's point, the inputs' point `concat`ed into the result,
  the slices, the outputs and their word stored after it, to the epilogue; and `p512`, the parts from label 512
  composed.
-/

import Rv64mc.Proof.Keccak.VerifyKeccakT.Tail2

namespace Rv64mc.Proof.Keccak.VerifyKeccakT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Gen.Verifier.Keccak.VerifyKeccak (Link tmpl)

/-- After `concat` into the result (label 558): the stack pointer, the result in `s0`, `BaseM`, the inputs' point
    at the result `VecT`, the scalars `VecOk` (`s3`, `s4`, length at `sp + 0x30`), the outputs' capacity at
    `sp + 0x38` (`-1` or `VecOk` with `sp + 0x150`, `sp + 0x158`). -/
def T558 (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word) (M : MachineState) :
    Prop :=
  R .x2 = top + 18446744073709549072#64 ∧ R .x8 = regs .x10 ∧ BaseM env ret top regs m M ∧
    VecT env M (regs .x10) 16 ∧ VecOk env M (R .x19) (R .x20) (M.getMem (top + 18446744073709549120#64)) ∧
    (M.getMem (top + 18446744073709549128#64) = 18446744073709551615#64 ∨
      VecOk env M (M.getMem (top + 18446744073709549128#64)) (M.getMem (top + 18446744073709549408#64))
        (M.getMem (top + 18446744073709549416#64)))

/-- The three slices' array at `sp + 0x560`, its six words stored. -/
abbrev Arr6 (M : MachineState) (t a b c d e f : Word) : MachineState :=
  (((((M.setMem (t + 18446744073709550448#64) a).setMem (t + 18446744073709550456#64) b).setMem
    (t + 18446744073709550464#64) c).setMem (t + 18446744073709550472#64) d).setMem
    (t + 18446744073709550480#64) e).setMem (t + 18446744073709550488#64) f

/-- **The array's slices read back.** -/
theorem arr6 (M : MachineState) (t a b c d e f : Word) :
    (Runtime.ConcatSliceET.sptr (Arr6 M t a b c d e f) (t + 18446744073709550448#64) 0 = a ∧
      Runtime.ConcatSliceET.slen (Arr6 M t a b c d e f) (t + 18446744073709550448#64) 0 = b) ∧
    (Runtime.ConcatSliceET.sptr (Arr6 M t a b c d e f) (t + 18446744073709550448#64) 1 = c ∧
      Runtime.ConcatSliceET.slen (Arr6 M t a b c d e f) (t + 18446744073709550448#64) 1 = d) ∧
    (Runtime.ConcatSliceET.sptr (Arr6 M t a b c d e f) (t + 18446744073709550448#64) 2 = e ∧
      Runtime.ConcatSliceET.slen (Arr6 M t a b c d e f) (t + 18446744073709550448#64) 2 = f) := by
  simp (disch := decide) only [Arr6, Runtime.ConcatSliceET.sptr, Runtime.ConcatSliceET.slen, BitVec.add_assoc,
    BitVec.reduceAdd, Nat.reduceMul, Nat.reduceAdd, MachineState.getMem_setMem_eq,
    Transcript.getMem_setMem_off, and_self]

set_option rv_sym.heap true in
/-- **The `Ok` (label 543)**: the claim's point at least `log_steps - 4` long (else `slice_index_fail`), the
    inputs' point `[low, &claim.point[..log_steps - 4], slot].concat()` into the result, then the slices, the
    outputs and their word, to the epilogue. -/
theorem pC (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needC needF : Nat} (hnC : 2544 + needC ≤ need) (hnF : 2544 + needF ≤ need)
    (hcc : Runtime.ConcatSliceET.SpecT env p L.concat.idx needC) (hsf : Aborts env p L.sliceIndexFail.idx needF)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m)
    (h558 : ∀ R M, T558 env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1116, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, TB env ret top regs m R M ∧ R .x8 = regs .x10 →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1086, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨hT, h8⟩
  have hlim : env.stackLimit.toNat + 2544 ≤ top.toNat := by omega
  have hcr := cr_sealed (ret := ret) hcc hC hlim hW.top_le h16 (a := 18446744073709550448#64) (by decide)
    (by decide) (by decide)
  have hR : R .x2 = top + 18446744073709549072#64 ∧ R .x8 = regs .x10 := ⟨hT.1, h8⟩
  have hB := hT.2.2.2.2.2.2.2.2
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hwS := hC.wS
  have haS := hC.aS
  have hlS := hwS.lt
  have hX := PLift.up hT
  clear hT hB h8
  rv_introT hR
  rv_symT hp stop [1116] with [hL, hlim] using [hcr, hsf]
  all_goals obtain ⟨h2, h40, h10, hcl, hout, hlo, hsl, hv, hB⟩ := hX.down
  · unfold CrPre
    have hn6 : env.next ((((((M.setMem (top + 18446744073709550448#64) (R .x26)).setMem
        (top + 18446744073709550456#64) (R .x21)).setMem (top + 18446744073709550464#64)
        (M.getMem (top + 18446744073709549344#64))).setMem (top + 18446744073709550472#64)
        (M.getMem (top + 18446744073709549088#64))).setMem (top + 18446744073709550480#64) (R .x18)).setMem
        (top + 18446744073709550488#64) (R .x24)) = env.next M := by nxf
    have hpt := vecOk_of hcl.2.2.2.1
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpt
    obtain ⟨c1, hc1⟩ := hlo
    obtain ⟨c2, hc2⟩ := hsl
    refine ⟨rfl, rfl, rfl, rfl, fun k hk => ?_, ?_⟩
    · have ha := arr6 M top (R .x26) (R .x21) (M.getMem (top + 18446744073709549344#64))
        (M.getMem (top + 18446744073709549088#64)) (R .x18) (R .x24)
      simp only [Arr6] at ha
      interval_cases k
      · rw [ha.1.1, ha.1.2]
        exact sliceT_of (hc1.mono (by rw [hn6])) (Nat.le_refl _) (by rw [hn6]; exact hnM) hW
      · rw [ha.2.1.1, ha.2.1.2]
        exact sliceT_of (hpt.mono (by rw [hn6])) (BitVec.le_def.1 hc) (by rw [hn6]; exact hnM) hW
      · rw [ha.2.2.1, ha.2.2.2]
        exact sliceT_of (hc2.mono (by rw [hn6])) (Nat.le_refl _) (by rw [hn6]; exact hnM) hW
    · iterate 6 refine bs_slot hC.tO hlim (by decide) (by decide) ?_
      exact hB
  · unfold CrPost at hret2_16
    obtain ⟨b2, f2, hv2⟩ := hret2_16
    have hn : (env.next M).toNat ≤ (env.next m2).toNat := by
      have := hret2_14.1; simp (disch := decide) only [next_slot hlim] at this; exact this
    have rd : ∀ e : Word, 18446744073709549072 ≤ e.toNat → e.toNat ≤ 18446744073709549416 →
        m2.getMem (top + e) = M.getMem (top + e) := fun e h1 h2 => by
      have := e.isLt
      have ee : (top + e).toNat = top.toNat + e.toNat - 18446744073709551616 := by rw [BitVec.toNat_add]; omega
      rw [f2 _ (by omega) (by omega) (.inr (Nat.zero_le _))]
      iterate 6 rw [Transcript.getMem_setMem_off (fun he => by subst he; exact absurd h2 (by decide))]
    refine h558 _ _ ⟨rfl, rfl, b2, hv2, ?_, ?_⟩
    · rw [rd _ (by decide) (by decide)]; exact hv.mono hn
    · rw [rd _ (by decide) (by decide), rd _ (by decide) (by decide), rd _ (by decide) (by decide)]
      exact hout.imp id fun h => h.mono hn

/-- The eight stores of the slices, the outputs and their word into the result after its point. -/
abbrev St8 (M : MachineState) (r a b c d e f g h : Word) : MachineState :=
  (((((((M.setMem (r + 24#64) a).setMem (r + 32#64) b).setMem (r + 40#64) c).setMem (r + 48#64) d).setMem
    (r + 56#64) e).setMem (r + 64#64) f).setMem (r + 72#64) g).setMem (r + 80#64) h

variable {env : Env} {ret top : Word} {regs : Reg → Word} {m M : MachineState} in
/-- **The `Ok`'s stores after the point**: `BaseM` kept, the result `ResOk`. -/
theorem ok_fin (hB : BaseM env ret top regs m M) (hC : Ctx env top regs m)
    (hlim : env.stackLimit.toNat + 2544 ≤ top.toNat) {a b c d e f g h : Word} (hpt : VecT env M (regs .x10) 16)
    (hsc : VecOk env M a b c) (hout : d = 18446744073709551615#64 ∨ VecOk env M d e f) :
    BaseM env ret top regs m (St8 M (regs .x10) a b c d e f g h) ∧
      ResOk env (St8 M (regs .x10) a b c d e f g h) (regs .x10) := by
  have hl := hC.wS.lt
  have ha := hC.aS
  have ek : ∀ k : Nat, k < 88 → (regs .x10 + BitVec.ofNat 64 k).toNat = (regs .x10).toNat + k :=
    fun k hk => toNat_add_ofNat (by omega)
  have e24 := ek 24 (by omega)
  have e32 := ek 32 (by omega)
  have e40 := ek 40 (by omega)
  have e48 := ek 48 (by omega)
  have e56 := ek 56 (by omega)
  have e64 := ek 64 (by omega)
  have e72 := ek 72 (by omega)
  have e80 := ek 80 (by omega)
  have e8 := ek 8 (by omega)
  have e16 := ek 16 (by omega)
  obtain ⟨b1, n1⟩ := base_res (a := regs .x10 + 24#64) (v := a) hB hC hlim (by omega) (by omega)
  obtain ⟨b2, n2⟩ := base_res (a := regs .x10 + 32#64) (v := b) b1 hC hlim (by omega) (by omega)
  obtain ⟨b3, n3⟩ := base_res (a := regs .x10 + 40#64) (v := c) b2 hC hlim (by omega) (by omega)
  obtain ⟨b4, n4⟩ := base_res (a := regs .x10 + 48#64) (v := d) b3 hC hlim (by omega) (by omega)
  obtain ⟨b5, n5⟩ := base_res (a := regs .x10 + 56#64) (v := e) b4 hC hlim (by omega) (by omega)
  obtain ⟨b6, n6⟩ := base_res (a := regs .x10 + 64#64) (v := f) b5 hC hlim (by omega) (by omega)
  obtain ⟨b7, n7⟩ := base_res (a := regs .x10 + 72#64) (v := g) b6 hC hlim (by omega) (by omega)
  obtain ⟨b8, n8⟩ := base_res (a := regs .x10 + 80#64) (v := h) b7 hC hlim (by omega) (by omega)
  have hn : env.next (St8 M (regs .x10) a b c d e f g h) = env.next M := by
    rw [n8, n7, n6, n5, n4, n3, n2, n1]
  have hn' : (env.next M).toNat ≤ (env.next (St8 M (regs .x10) a b c d e f g h)).toNat := by rw [hn]
  have r48 : (St8 M (regs .x10) a b c d e f g h).getMem (regs .x10 + 48#64) = d := by
    simp only [St8]
    repeat first
      | rw [MachineState.getMem_setMem_eq]
      | rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))]
  refine ⟨b8, fun _ => ⟨VerifyLayerT.vec_keep3 hpt hn' ?_ ?_ ?_,
    vecT_of (hC.wS.sub (by omega) (by omega)) (by omega) ?_ ?_ ?_ (hsc.mono hn'), fun hd => ?_⟩⟩
  rotate_left 6
  · rw [r48] at hd
    refine vecT_of (hC.wS.sub (by omega) (by omega)) (by omega) ?_ ?_ ?_ ((hout.resolve_left hd).mono hn')
    all_goals
      simp only [St8, BitVec.add_assoc, BitVec.reduceAdd]
      repeat first
        | rw [MachineState.getMem_setMem_eq]
        | rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by
            simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))]
  all_goals
    simp only [St8, BitVec.add_assoc, BitVec.reduceAdd]
    repeat first
      | rw [MachineState.getMem_setMem_eq]
      | rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))]

variable {env : Env} {top : Word} {regs : Reg → Word} {m : MachineState} in
/-- **A frame word read through a store into the result.** -/
theorem rd_res (hC : Ctx env top regs m) (hlim : env.stackLimit.toNat + 2544 ≤ top.toNat)
    (hnx : (env.next m).toNat ≤ env.heapEnd.toNat) {k : Nat} (hk : k + 8 ≤ 88) {c : Word}
    (hc : 18446744073709549072 ≤ c.toNat) (X : MachineState) (v : Word) :
    (X.setMem (regs .x10 + BitVec.ofNat 64 k) v).getMem (top + c) = X.getMem (top + c) := by
  have hl := hC.wS.lt
  have hlay := env.layout
  have := c.isLt
  refine MachineState.getMem_setMem_ne (Tactic.ne_of_toNat ?_)
  rw [toNat_add_ofNat (by omega), BitVec.toNat_add]
  rcases hC.oS.1 with h | h <;> omega

set_option rv_sym.heap true in
/-- **The rest of the `Ok` (label 558)**: the slices, the outputs and their word stored into the result, to the
    epilogue. -/
theorem p558 (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hlim : env.stackLimit.toNat + 2544 ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m)
    (hfin : ∀ R M, FInv env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 130, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, T558 env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1116, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨h2, h8, hB, hpt, hsc, hout⟩
  have hR : R .x2 = top + 18446744073709549072#64 ∧ R .x8 = regs .x10 := ⟨h2, h8⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hwS := hC.wS
  have haS := hC.aS
  have hlS := hwS.lt
  have hX := PLift.up (And.intro hB (And.intro hpt (And.intro hsc hout)))
  clear hB hpt hsc hout h2 h8
  rv_introT hR
  rv_symT hp stop [130] with [hlim]
  obtain ⟨hB, hpt, hsc, hout⟩ := hX.down
  have hrd := fun (k : Nat) (hk : k + 8 ≤ 88) (c : Word) (hc : 18446744073709549072 ≤ c.toNat) =>
    rd_res (k := k) hC hlim (le_trans (hB.1.1.1) (hB.1.1.2.1)) hk hc
  simp (disch := decide) only [hrd]
  exact hfin _ _ ⟨rfl, ok_fin hB hC hlim hpt hsc hout⟩

/-- **From the slices' `next_scalars` (label 512) to the epilogue**: `pA`, `pD`, `pC`, `p558` and the `Err` paths
    composed. -/
theorem p512 (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needL needD needM needC needF : Nat} (hnL : 2544 + needL ≤ need) (hnD : 2544 + needD ≤ need)
    (hnM : 2544 + needM ≤ need) (hnC : 2544 + needC ≤ need) (hnF : 2544 + needF ≤ need)
    (hml : Multilinear.MultilinearEvalET.specT env p L.multilinearEvalE.idx needL)
    (hdt : Multilinear.DotOwnT.specT env p L.dot.idx needD) (hne : NeSpecT env p L.dot.idx needD)
    (hmul : Field.EMulT.specT env p L.mul.idx needM)
    (hcc : Runtime.ConcatSliceET.SpecT env p L.concat.idx needC) (hsf : Aborts env p L.sliceIndexFail.idx needF)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m)
    (hfin : ∀ R M, FInv env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 130, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, I512 env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1024, ret, top⟩ :: rest, R, M⟩ := by
  have hlim : env.stackLimit.toNat + 2544 ≤ top.toNat := by omega
  have h543 := pC env p i L hp hL hnC hnF hcc hsf hstop hstk h16 hW hC (p558 env p i L hp hlim h16 hW hC hfin)
  exact pA env p i L hp hL hnL hml hstop hstk h16 hW hC (e529 env p i L hp hlim h16 hW hC hfin) h543
    (pD env p i L hp hL hnD hnM hdt hne hmul hstop hstk h16 hW (e532 env p i L hp hlim hW hC hfin) h543)

end Rv64mc.Proof.Keccak.VerifyKeccakT
