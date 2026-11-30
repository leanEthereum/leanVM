/-
  Rv64mc.Proof.Keccak.VerifyKeccakB.Tail

  `verify_keccak`'s last parts with no abort (`VerifyKeccakT.Tail`'s and `Tail2`'s with `XK` and the lengths
  `PostX` reads), from the slices' `next_scalars` (label 512): `multilinear_eval` of `mu` (`16` values) at `low` (`4`
  coordinates, `pAB`), the inputs' check (`pDB`: `dot` on `64` and `64` elements, so its assert passes), the error
  exits (`e529B`, `e532B`, `PostX` vacuous). The `Ok` is `VerifyKeccakB.Tail2`.

  ## Main definitions

  * `TBB`

  ## Main results

  * `slOk_placed`, `postX_st8`, `e529B`, `e532B`, `pAB`, `pDB`
-/

import Rv64mc.Proof.Keccak.VerifyKeccakB.Inputs

namespace Rv64mc.Proof.Keccak.VerifyKeccakB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Keccak.VerifyKeccakT
open Rv64mc.Proof.Keccak.VerifyLayerB (ClaimOk vlB)
open Rv64mc.Gen.Verifier.Keccak.VerifyKeccak (Link tmpl)

variable {env : Env} {ret top : Word} {regs : Reg → Word} {m M X : MachineState}

/-- **A slice of a vector's words `Placed`** when not empty. -/
theorem slOk_placed {q l : Word} (h : SlOk env M q l) (hl : l.toNat ≠ 0)
    (hn : (env.next M).toNat ≤ (env.next X).toNat) : Runtime.WinB.Placed env X q (16 * l.toNat) := by
  obtain ⟨c, hb, hlc, -⟩ := h
  rcases hb with h0 | ⟨-, hlv, -⟩
  · omega
  · unfold Env.Live at hlv
    exact .inl (by omega)

/-- **`PostX` after the `Ok`'s eight stores**, from the tag, the point's length, the slices' `64` and the outputs'
    length. -/
theorem postX_st8 (hC : Ctx env top regs m) {a b c d e f g h : Word} (ht : M.getMem (regs .x11) = 0#64)
    (hp : (M.getMem (regs .x10 + 16#64)).toNat = (regs .x15).toNat + 6) (hc : c.toNat = 64)
    (hf : d ≠ 18446744073709551615#64 → f.toNat = (regs .x15).toNat + 6) :
    PostX regs (St8 M (regs .x10) a b c d e f g h) := by
  have hl := hC.wS.lt
  have hA := hC.apST
  unfold Apart at hA
  simp only [Layouts.Transcript.byteSize] at hA
  have ek : ∀ k : Nat, k < 88 → (regs .x10 + BitVec.ofNat 64 k).toNat = (regs .x10).toNat + k :=
    fun k hk => toNat_add_ofNat (by omega)
  have e16 := ek 16 (by omega)
  have e24 := ek 24 (by omega)
  have e32 := ek 32 (by omega)
  have e40 := ek 40 (by omega)
  have e48 := ek 48 (by omega)
  have e56 := ek 56 (by omega)
  have e64 := ek 64 (by omega)
  have e72 := ek 72 (by omega)
  have e80 := ek 80 (by omega)
  have rd : ∀ k : Nat, k + 8 ≤ 24 → (St8 M (regs .x10) a b c d e f g h).getMem (regs .x10 + BitVec.ofNat 64 k) =
      M.getMem (regs .x10 + BitVec.ofNat 64 k) := fun k hk => by
    have := ek k (by omega)
    simp only [St8]
    repeat rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))]
  have rt : (St8 M (regs .x10) a b c d e f g h).getMem (regs .x11) = M.getMem (regs .x11) := by
    simp only [St8]
    repeat rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))]
  have r40 : (St8 M (regs .x10) a b c d e f g h).getMem (regs .x10 + 40#64) = c := by
    simp only [St8]
    repeat first
      | rw [MachineState.getMem_setMem_eq]
      | rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))]
  have r48 : (St8 M (regs .x10) a b c d e f g h).getMem (regs .x10 + 48#64) = d := by
    simp only [St8]
    repeat first
      | rw [MachineState.getMem_setMem_eq]
      | rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))]
  have r64 : (St8 M (regs .x10) a b c d e f g h).getMem (regs .x10 + 64#64) = f := by
    simp only [St8]
    repeat first
      | rw [MachineState.getMem_setMem_eq]
      | rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))]
  intro _
  refine ⟨rt.trans ht, by rw [show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, rd 16 (by omega)]; exact hp,
    by rw [r40]; exact hc, fun hd => ?_⟩
  rw [r64]; rw [r48] at hd; exact hf hd

/-- The tail's state with no abort (labels 543 and 573): `TB`, `XK` within `kO`, the last claim `ClaimOk`, the
    outputs' length (`OutLen` of the capacity at `sp + 0x38`), `low`'s `4`, the slot's `6`, the scalars' `64` (at
    `sp + 0x30`). -/
def TBB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word) (M : MachineState) :
    Prop :=
  TB env ret top regs m R M ∧ XK env regs m (kO (nK regs) (regs .x13).toNat) M ∧
    ClaimOk M (top + 18446744073709549312#64) (nK regs) ∧
    OutLen regs top (M.getMem (top + 18446744073709549128#64)) M ∧ (R .x21).toNat = 4 ∧ (R .x24).toNat = 6 ∧
    (M.getMem (top + 18446744073709549120#64)).toNat = 64

set_option rv_sym.heap true in
/-- `Err` of `next_scalars` or `multilinear_eval` (label 529): its words into the result, `PostX` vacuous. -/
theorem e529B (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hlim : env.stackLimit.toNat + 2544 ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hfin : ∀ R M, FInvB env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 130, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, (R .x2 = top + 18446744073709549072#64 ∧ M.getMem (top + 18446744073709549136#64) = regs .x10) ∧
      BaseM env ret top regs m M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1058, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨hR, hB⟩
  have hwS := hC.wS
  have haS := hC.aS
  have hlS := hwS.lt
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  rv_introT hR
  rv_symT hp stop [130] with [hlim]
  rv_symT hp stop [130] with [hlim]
  rw [hR_2]
  exact hfin _ _ ⟨⟨rfl, tag_fin (res_k (k := 16) (res_k (k := 8) hB hC hlim (by omega) _) hC hlim (by omega) _) hC
    hlim⟩, postX_err MachineState.getMem_setMem_eq⟩

set_option rv_sym.heap true in
/-- The inputs' mismatch (label 532): its word into the result, `PostX` vacuous. -/
theorem e532B (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hlim : env.stackLimit.toNat + 2544 ≤ top.toNat) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hfin : ∀ R M, FInvB env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 130, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, (R .x2 = top + 18446744073709549072#64 ∧ R .x8 = regs .x10 ∧ R .x13 = 8#64) ∧
      BaseM env ret top regs m M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1064, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨hR, hB⟩
  have hwS := hC.wS
  have haS := hC.aS
  have hlS := hwS.lt
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  rv_introT hR
  rv_symT hp stop [130] with [hlim]
  exact hfin _ _ ⟨⟨rfl, tag_fin (res_k (k := 8) hB hC hlim (by omega) _) hC hlim⟩,
    postX_err MachineState.getMem_setMem_eq⟩

-- One executor run over `multilinear_eval`'s three exits, the `TBB` facts carried through it.
set_option maxHeartbeats 700000 in
set_option rv_sym.heap true in
/-- **From the slices' `next_scalars` (label 512)**: its `Err` (529), the unchecked path (543) or
    `multilinear_eval` of `mu` (`16` values) at `low` (`4` coordinates) and its `Err` (529) or the dot (573). -/
theorem pAB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needL : Nat} (hnL : 2544 + needL ≤ need) (hml : MlW env p L.multilinearEvalE.idx needL)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hCB : CtxB env regs m)
    (herr : ∀ R M, (R .x2 = top + 18446744073709549072#64 ∧
      M.getMem (top + 18446744073709549136#64) = regs .x10) ∧ BaseM env ret top regs m M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1058, ret, top⟩ :: rest, R, M⟩)
    (h543 : ∀ R M, TBB env ret top regs m R M ∧ R .x8 = regs .x10 →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1086, ret, top⟩ :: rest, R, M⟩)
    (h573 : ∀ R M, TBB env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1146, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, I512B env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1024, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨h2, h27, h40, h10, hcl, h23, h22, hout, hlo, hsl, h9, h19, h20, h12, hv, hB⟩, hx, hok, hol, h21, h24,
    h64⟩
  have hlim : env.stackLimit.toNat + 2544 ≤ top.toNat := by omega
  have hml' := mlB_sealed (ret := ret) hml hC hlim hW.top_le h16 (s := 18446744073709550448#64) (by decide)
    (by decide) (by decide) (fitK hCB (le_kO _ _))
  have hR : R .x2 = top + 18446744073709549072#64 ∧ R .x27 = regs .x11 ∧ R .x9 = 18446744073709551615#64 ∧
    R .x19 = M.getMem (top + 18446744073709550448#64) := ⟨h2, h27, h9, h19⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hwT := hB.2.1.2.1
  have hlT := hwT.lt
  have hnM := hB.1.1.2.1
  have hX := PLift.up (And.intro hB (And.intro hcl (And.intro hout (And.intro hlo (And.intro hsl
    (And.intro h20 (And.intro h12 (And.intro hv (And.intro h40 (And.intro h10 (And.intro h23 h22)))))))))))
  have hY := PLift.up (And.intro hx (And.intro hok (And.intro hol (And.intro h21 (And.intro h24 h64)))))
  clear hB hcl hout hlo hsl h20 h12 hv h40 h10 h23 h22 h2 h27 h9 h19 hx hok hol h21 h24 h64
  rv_introT hR
  rv_symT hp stop [1058, 1086, 1146] with [hL, hlim] using [hml']
  all_goals obtain ⟨hB, hcl, hout, hlo, hsl, h20, h12, hv, h40, h10, h23, h22⟩ := hX.down
  all_goals obtain ⟨hx, hok, hol, h21, h24, h64⟩ := hY.down
  · exact herr _ _ ⟨⟨rfl, h40⟩, hB⟩
  · have b1 := bs_slot (v := R .x12) hC.tO hlim (c := 18446744073709549120#64) (by decide) (by decide) hB
    refine h543 _ _ ⟨⟨tb_mk b1 (by rw [next_slot hlim (c := 18446744073709549120#64) (by decide)])
      (fun e h1 h2 h3 => Transcript.getMem_setMem_off fun he => h3 (by rw [he]; rfl))
      (by rw [MachineState.getMem_setMem_eq, h12]) h40 h10 hcl hout hlo hsl hv hc_1 rfl rfl rfl rfl rfl rfl
      h20, xk_mono (xk_store hC hB hlim (by decide) hx) (by unfold kO; omega),
      clok_keep hok (Transcript.getMem_setMem_off (by decide)) (Transcript.getMem_setMem_off (by decide))
        (Transcript.getMem_setMem_off (by decide)), ?_, h21, h24, ?_⟩, h40⟩
    · unfold OutLen
      rw [Transcript.getMem_setMem_off (by decide), Transcript.getMem_setMem_off (by decide)]; exact hol
    · rw [MachineState.getMem_setMem_eq, h12]; exact h64 hc_1
  · unfold MlPreB MlPre
    have hmu := vecOk_of hcl.2.2.1
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hmu
    have hok' := hok
    simp only [ClaimOk, BitVec.add_assoc, BitVec.reduceAdd] at hok'
    have hn6 : (env.next M).toNat ≤
        (env.next (M.setMem (top + 18446744073709549120#64) (R .x12))).toNat := by
      rw [next_slot hlim (c := 18446744073709549120#64) (by decide)]
    obtain ⟨c, hc⟩ := hlo
    refine ⟨⟨rfl, rfl, ?_, sliceE_of hc (Nat.le_refl _) hnM, bs_slot hC.tO hlim (by decide) (by decide) hB⟩, ?_,
      h21, ?_, slOk_placed (q := R .x26) (l := R .x21) ⟨c, hc⟩ (by omega) hn6, xk_store hC hB hlim (by decide) hx⟩
    · show Multilinear.MultilinearEvalET.SliceE env (R .x23) (R .x22)
      rw [h23, h22]
      exact sliceE_of hmu (Nat.le_refl _) hnM
    · show (R .x22).toNat = 16
      rw [h22]; exact hok'.1
    · show Runtime.WinB.Placed env _ (R .x23) (16 * (R .x22).toNat)
      rw [h23, h22]
      rcases VerifyLayerB.vec_placed hcl.2.2.1 hnM hn6 with h0 | h
      · simp only [BitVec.add_assoc, BitVec.reduceAdd] at h0; omega
      · simpa only [BitVec.add_assoc, BitVec.reduceAdd] using h
  · unfold MlPostB SPost at hret1_16
    obtain ⟨⟨b2, f2⟩, hx2⟩ := hret1_16
    have hs : (18446744073709550448#64 : Word).toNat = 18446744073709550448 := rfl
    have rd : ∀ e : Word, 18446744073709549072 ≤ e.toNat → e.toNat ≤ 18446744073709549416 →
        m1.getMem (top + e) = (M.setMem (top + 18446744073709549120#64) (R .x12)).getMem (top + e) :=
      fun e h1 h2 => fk_rd f2 hlim (by decide) h1 (.inl (by omega))
    have kM' : ∀ e : Word, 18446744073709549072 ≤ e.toNat → e.toNat ≤ 18446744073709549416 →
        e.toNat ≠ 18446744073709549120 → m1.getMem (top + e) = M.getMem (top + e) := fun e h1 h2 h3 => by
      rw [rd e h1 h2]; exact Transcript.getMem_setMem_off fun he => h3 (by rw [he]; rfl)
    have hn1 : (env.next M).toNat ≤ (env.next m1).toNat := by
      have := hret1_14.1; rwa [next_slot hlim (c := 18446744073709549120#64) (by decide)] at this
    refine h573 _ _ ⟨tb_mk b2 hn1 kM'
      (by rw [rd _ (by decide) (by decide), MachineState.getMem_setMem_eq, h12]) h40 h10 hcl hout hlo hsl hv hc_1
      rfl rfl rfl rfl rfl rfl h20, hx2, clok_keep hok (kM' _ (by decide) (by decide) (by decide))
        (kM' _ (by decide) (by decide) (by decide)) (kM' _ (by decide) (by decide) (by decide)), ?_, h21, h24, ?_⟩
    · unfold OutLen
      rw [kM' _ (by decide) (by decide) (by decide), kM' _ (by decide) (by decide) (by decide)]; exact hol
    · rw [rd _ (by decide) (by decide), MachineState.getMem_setMem_eq, h12]; exact h64 hc_1
  · unfold MlPostB SPost at hret1_16
    obtain ⟨⟨b2, f2⟩, -⟩ := hret1_16
    have hs : (18446744073709550448#64 : Word).toNat = 18446744073709550448 := rfl
    have rd : ∀ e : Word, 18446744073709549072 ≤ e.toNat → e.toNat ≤ 18446744073709549416 →
        m1.getMem (top + e) = (M.setMem (top + 18446744073709549120#64) (R .x12)).getMem (top + e) :=
      fun e h1 h2 => fk_rd f2 hlim (by decide) h1 (.inl (by omega))
    refine herr _ _ ⟨⟨rfl, ?_⟩, b2⟩
    rw [rd _ (by decide) (by decide), Transcript.getMem_setMem_off (by decide)]
    exact h40

set_option rv_sym.heap true in
/-- **The inputs' check (label 573)**: `dot` of the row (`sp + 0x160`, `64` elements) and the `64` slices,
    `E::mul`, the comparison with the opened value: equal (543) or the mismatch (532). -/
theorem pDB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needD needM : Nat} (hnD : 2544 + needD ≤ need) (hnM : 2544 + needM ≤ need)
    (hdt : DtW env p L.dot.idx needD) (hmul : Transcript.SumcheckRoundPolyB.MulW env p L.mul.idx needM)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m)
    (herr : ∀ R M, (R .x2 = top + 18446744073709549072#64 ∧ R .x8 = regs .x10 ∧ R .x13 = 8#64) ∧
      BaseM env ret top regs m M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1064, ret, top⟩ :: rest, R, M⟩)
    (h543 : ∀ R M, TBB env ret top regs m R M ∧ R .x8 = regs .x10 →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1086, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, TBB env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1146, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨hT, hx, hok, hol, h21, h24, h64⟩
  have hlim : env.stackLimit.toNat + 2544 ≤ top.toNat := by omega
  have hdt' := dtB_sealed (ret := ret) (regs := regs) (m := m) (c := kO (nK regs) (regs .x13).toNat) hdt hC hlim
  have hR : R .x2 = top + 18446744073709549072#64 := hT.1
  have hB := hT.2.2.2.2.2.2.2.2
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hX := PLift.up hT
  have hY := PLift.up (And.intro hx (And.intro hok (And.intro hol (And.intro h21 (And.intro h24 h64)))))
  clear hT hB hx hok hol h21 h24 h64
  rv_introT hR
  rv_symT hp stop [1064, 1086] with [hL, hlim] using [hdt', hmul]
  · unfold DtPreC Multilinear.DotSafeT.PreS
    simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
    obtain ⟨-, -, -, -, -, -, -, ⟨hb, hl, -⟩, hB⟩ := hX.down
    obtain ⟨hx, -, -, -, -, h64⟩ := hY.down
    have e64 : M.getMem (top + 18446744073709549120#64) = 64#64 := BitVec.eq_of_toNat_eq (by rw [h64]; rfl)
    have hsp : (top + 18446744073709549072#64).toNat = top.toNat - 2544 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have e : (top + 18446744073709549424#64).toNat = top.toNat - 2192 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have h64' : (64#64 : Word).toNat = 64 := rfl
    rw [e64] at hl
    rcases hb with hb | ⟨hge, hlv, hal⟩
    · rw [h64'] at hl; omega
    unfold Env.Live at hlv
    have hlay := env.layout
    have := hW.top_le
    refine ⟨trivial, ⟨e64, ⟨.inr (by omega), by omega⟩, ⟨.inl (by omega), by omega⟩,
      .inr ⟨.inr ⟨by omega, by omega⟩, by omega, .inl ⟨hge, by omega⟩, hal⟩⟩, hB, hx⟩
  all_goals
    obtain ⟨h2, h40, h10, hcl, hout, hlo, hsl, hv, hB⟩ := hX.down
    obtain ⟨hx, hok, hol, h21, h24, h64⟩ := hY.down
    unfold DtPostC TrPost at hret1_16
    obtain ⟨⟨b1, f1⟩, hx1⟩ := hret1_16
    obtain ⟨b2, k2⟩ := base_none b1 hlim hret2_14 hret2_19 hret2_15 keep2_1
    have hn : (env.next M).toNat ≤ (env.next m2).toNat := hret1_14.1.trans hret2_14.1
    have rd : ∀ e : Word, 18446744073709549072 ≤ e.toNat → m2.getMem (top + e) = M.getMem (top + e) := fun e h => by
      have := e.isLt
      have ee : (top + e).toNat = top.toNat + e.toNat - 18446744073709551616 := by rw [BitVec.toNat_add]; omega
      rw [k2 _ (.inr (by omega)), f1 _ (by omega) (by omega) (.inr (Nat.zero_le _))]
  · exact herr _ _ ⟨⟨rfl, h40, rfl⟩, b2⟩
  · refine h543 _ _ ⟨⟨tb_keep ⟨h2, h40, h10, hcl, hout, hlo, hsl, hv, hB⟩ b2 hn (fun e h1 _ => rd e h1) h2.symm rfl rfl
      rfl rfl rfl rfl, ⟨by have := hx1.1; have := hret2_18; omega,
        (tag_callC hC b1 hlim hret2_14 fun a h => h.elim).trans hx1.2⟩,
      clok_keep hok (rd _ (by decide)) (rd _ (by decide)) (rd _ (by decide)), ?_, h21, h24, by
        rw [rd _ (by decide)]; exact h64⟩, h40⟩
    unfold OutLen
    rw [rd _ (by decide), rd _ (by decide)]; exact hol
  · exact herr _ _ ⟨⟨rfl, h40, rfl⟩, b2⟩

end Rv64mc.Proof.Keccak.VerifyKeccakB
