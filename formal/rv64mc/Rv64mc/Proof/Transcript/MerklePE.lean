/-
  Rv64mc.Proof.Transcript.MerklePE

  `Transcript::merkle` (function 78) against its partial contract with the error's payload (`specAlNE`):
  `Merkle.specAlN`'s postcondition, and on `Err` the error's first word (`slot + 8`) not `Result<(), VerifierError>`'s
  `Ok` niche (`usize::MAX`), so that a caller passing the error on returns an `Err`. Every error goes through
  instruction 132, which stores `Err`'s niche and the code in `x11`, a constant: `1` (the block length), `4` (the
  opening offset), `5` (a path's shape), `6` (the openings' count, a position), `7` (a root). `EInvE` carries that
  the code is not the niche; the loops that reach the error are re-proved over it (`loop1E`, `loop2E`, `loop3E`,
  otherwise `MerkleP`'s), and the error's exit (`err_okE`). On `Ok` the slot's first word is the leaves' vector's
  capacity (`notOk_some`), so `MerkleP.fin_ok` is reused with its continuation weakened (`post_of`).

  ## Main definitions

  * `PostE`, `specAlNE`, `EInvE`

  ## Main results

  * `notOk_some`, `post_of`, `err_okE`, `loop1E`, `loop2E`, `loop3E`, `okE`
-/

import Rv64mc.Proof.Transcript.MerkleP
import Rv64mc.Spec.Runtime.ErrPay

namespace Rv64mc.Proof.Transcript.MerklePE

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Protocol.Compile Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Transcript.MerkleP
open Rv64mc.Proof.Transcript.MerkleT (BaseR OffOut frame_widen offOut_out add_ofNat_add shl8 shl24 shl56)
open Rv64mc.Gen.Verifier.Transcript.Transcript.Merkle (Link tmpl d_c8_14ca7de5_words d_c64_b1d69b10_words)

/-- `Merkle.Post`, and on `Err` the error's first word not `Result<(), VerifierError>`'s `Ok` niche. -/
def PostE (env : Env) (t : Model.TState) (root : List (BitVec 8)) (qs : List Word) (regs : Reg → Word)
    (m : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  Merkle.Post env t root qs regs m r' m' ∧ ErrPay.NotOk m' (regs .x10)

/-- **`Transcript::merkle`'s partial contract with the error's payload**, the leaves aligned and the block length
    not zero. -/
def specAlNE (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ t root qs, Holds env p i need (Merkle.PreAlN env t root qs) (PostE env t root qs) Merkle.Out

/-- `EInv`, and the error's code in `x11` not the niche. -/
def EInvE (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word)
    (M : MachineState) : Prop :=
  EInv env ret top regs m R M ∧ R .x11 ≠ 18446744073709551615#64

variable {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link}

/-- On `Ok` the slot's first word is a capacity, not the niche. -/
theorem notOk_some {t : Model.TState} {root : List (BitVec 8)} {qs : List Word} {regs r' : Reg → Word}
    {m m' : MachineState} {x : List (List Word) × Model.TState}
    (hM : (Model.TM.merkle root (regs .x13) qs (regs .x16).toNat).run t = some x)
    (h : Merkle.Post env t root qs regs m r' m') : ErrPay.NotOk m' (regs .x10) := by
  unfold Merkle.Post at h
  rw [hM] at h
  obtain ⟨⟨ptr, cap, hv, -⟩, -⟩ := h
  intro h0
  have hc := hv.cap_eq
  simp only [vecCap, Layouts.Vec.cap, BitVec.add_zero] at hc
  rw [hc] at h0
  have := congrArg BitVec.toNat h0
  have := hv.cap_lt
  simp only [BitVec.toNat_ofNat] at *
  omega

/-- A continuation of `PostE` is one of `Merkle.Post` where the Model succeeds. -/
theorem post_of {G : State rvIsa → Prop} {n : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame}
    {regs : Reg → Word} {m : MachineState} {t : Model.TState} {root : List (BitVec 8)} {qs : List Word}
    {x : List (List Word) × Model.TState}
    (hM : (Model.TM.merkle root (regs .x13) qs (regs .x16).toNat).run t = some x)
    (hk : ∀ r' m', Holds.post env (PostE env t root qs) Merkle.Out ret top regs m r' m' →
      rvIsa.SafeN p sp1Ctx G n Q ⟨rest, r', m'⟩) :
    ∀ r' m', Holds.post env (Merkle.Post env t root qs) Merkle.Out ret top regs m r' m' →
      rvIsa.SafeN p sp1Ctx G n Q ⟨rest, r', m'⟩ :=
  fun r' m' ⟨ha, hf, hs, hp⟩ => hk r' m' ⟨ha, hf, hs, hp, notOk_some hM hp⟩

set_option hygiene false in
/-- `BaseR` and the slot's register at a stop, the memory's `BaseP` given. -/
local macro "base_regs" hm:term : term =>
  `(⟨⟨by rv_close, by rv_close, by rv_close, by rv_close, by rv_close, by rv_close, by rv_close,
    by rv_close⟩, $hm, by rv_close⟩)

set_option hygiene false in
/-- The error's invariant after the prologue: `BaseR`, `BaseP`, the slot. -/
local macro "ebase" : term =>
  `(⟨⟨by rv_close, by rv_close, by rv_close, by rv_close, by rv_close, by rv_close, by rv_close,
    by rv_close⟩, ⟨by rv_close, by rv_close, by rv_close, by rv_close, by rv_close, by rv_close, by rv_close,
    by rv_close⟩, by rv_close⟩)

/-- The error's code at a stop, a constant, not the niche. -/
local macro "x11ne" : term => `(by first | decide | (simp only [Tactic.rf]; decide) | rv_close)

set_option rv_sym.heap true in
/-- **The error**: `Err`'s niche and the error's code into the slot, the return; the Model fails. -/
theorem err_okE (hp : p[i]? = some (tmpl L)) {need : Nat} {G : State rvIsa → Prop} {n : Nat}
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {t : Model.TState} {root : List (BitVec 8)} {qs : List Word}
    (hk : ∀ r' m', Holds.post env (PostE env t root qs) Merkle.Out ret top regs m r' m' →
      rvIsa.SafeN p sp1Ctx G n Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 80 ≤ need)
    (hS : top.toNat ≤ (regs .x10).toNat) (hSn : (regs .x10).toNat + 24 < 2 ^ 64)
    (hM : (Model.TM.merkle root (regs .x13) qs (regs .x16).toNat).run t = none) :
    ∀ R M, EInvE env ret top regs m R M → rvIsa.SafeN p sp1Ctx G n Q ⟨⟨i, 132, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨hinv, hx⟩
  have hF := frame_widen hinv.2.1.1 offOut_out
  rv_intro hinv
  rv_sym hp with [(by omega : env.stackLimit.toNat + 80 ≤ top.toNat)]
  rv_sym hp with [(by omega : env.stackLimit.toNat + 80 ≤ top.toNat)]
  all_goals
    have hlay := env.layout
    have hne0 : regs .x10 ≠ env.nextAddr := Tactic.ne_of_toNat (by omega)
    have e8 : (regs .x10 + 8#64).toNat = (regs .x10).toNat + 8 := toNat_add_ofNat (by omega)
    have hne8 : regs .x10 + 8#64 ≠ env.nextAddr := Tactic.ne_of_toNat (by rw [e8]; omega)
  · exact Tactic.frame_out (Tactic.frame_out hF
      (Or.inl ⟨Nat.le_refl _, by simp only [Layouts.ResultVecE.byteSize]; omega⟩) hne0)
      (Or.inl (by simp only [InRange, Layouts.ResultVecE.byteSize]; rw [e8]; omega)) hne8
  · rw [hM]


set_option rv_sym.heap true in
/-- **The shape's check**: each path's leaf of `leaf_words` words and `height` siblings, else the error. -/
theorem loop1E (hp : p[i]? = some (tmpl L)) {need : Nat} {G : State rvIsa → Prop} {n : Nat}
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {t : Model.TState} {root : List (BitVec 8)} {qs : List Word} {o : Word} {ph : List Opening} {h : Nat}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 80 ≤ need)
    (hnx : (env.next m).toNat ≤ env.heapEnd.toNat) (hT : top.toNat ≤ (regs .x11).toNat)
    (hTl : (regs .x11).toNat + 360 < 2 ^ 64) (hP : PCtx env m o ph)
    (hq : regs .x15 = BitVec.ofNat 64 qs.length) (hql : qs.length < 2 ^ 64)
    (hl : Model.log2StrictRust (regs .x13) = some h) (hh : h < 64)
    (hph : t.proof.openings[t.openingOffset]? = some ph)
    (herr : (Model.TM.merkle root (regs .x13) qs (regs .x16).toNat).run t = none →
      ∀ R M, EInvE env ret top regs m R M → rvIsa.SafeN p sp1Ctx G n Q ⟨⟨i, 132, ret, top⟩ :: rest, R, M⟩)
    (hnext : ShapeTo ph (regs .x16).toNat h ph.length → ph.length = qs.length →
      ∀ R M, L2Inv env ret top regs m o ph qs ph.length R M →
        rvIsa.SafeN p sp1Ctx G n Q ⟨⟨i, 112, ret, top⟩ :: rest, R, M⟩) :
    ∀ k R M, L1Inv env ret top regs m o ph h k R M →
      rvIsa.SafeN p sp1Ctx G n Q ⟨⟨i, 82, ret, top⟩ :: rest, R, M⟩ := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro R M hI
  obtain ⟨⟨⟨hBR, hBM, h10⟩, hOV⟩, -, -, -, -, -, -, -, -, -, -, -, h28, h29, hkn, hsh⟩ := id hI
  have hlen := hP.len
  have hb56 := hP.live
  unfold Env.Live at hb56
  have hnl : ph.length < 2 ^ 64 := by have := (env.next m).isLt; omega
  rv_intro hI
  rv_sym hp stop [84, 112, 132] with [(by omega : env.stackLimit.toNat + 80 ≤ top.toNat)]
  -- every path's shape checked: the opening's length against the queries'
  · have hk0 : k = 0 := by have := congrArg BitVec.toNat hc_1; rw [h28] at this; simpa using this
    subst hk0
    refine herr ?_ _ _ ⟨base_regs hBM, x11ne⟩
    rw [run_eq hl hph, ite_eq_left (shape_all hsh), ite_eq_right fun he => hc ?_]
    have := congrArg List.length he
    simp only [List.length_map] at this
    rw [hlen, hq, this]
  · have hk0 : k = 0 := by have := congrArg BitVec.toNat hc_1; rw [h28] at this; simpa using this
    subst hk0
    have hpq : ph.length = qs.length := MerkleP.ofNat_inj hnl hql (by rw [← hlen, hc, hq])
    refine hnext (by simpa using hsh) hpq _ _ ⟨⟨base_regs hBM, by rv_close⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, Nat.le_refl _, fun _ _ _ hj => absurd hj (by omega)⟩
    iterate 7 · rv_close
    · simp only [Tactic.rf]
      rw [shl56 (x := m.getMem (o + 16#64)) (by rw [hlen, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnl]; omega), hlen,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnl]
    · have h8 : 8 * qs.length < 2 ^ 64 := by rw [← hpq]; omega
      simp only [Tactic.rf]; rw [hq, shl8 (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hql]; omega),
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt hql, hpq]
    · simp only [Tactic.rf, Nat.sub_self, Nat.mul_zero]; exact (BitVec.add_zero _).symm
    · simp only [Tactic.rf, Nat.sub_self, Nat.mul_zero]; exact (BitVec.add_zero _).symm
  -- a path left
  · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero fun h0 => hc (BitVec.eq_of_toNat_eq (by rw [h28, h0]; rfl))
    clear hc
    obtain ⟨w16, w40, -⟩ := hP.words hBM hnx hT hTl (by omega) (j := ph.length - k) (by omega)
    have hj : ph.length - k < ph.length := by omega
    obtain ⟨hll, hsl⟩ := PathAt.lt (hP.path _ hj)
    rv_sym hp stop [82, 132] with [(by omega : env.stackLimit.toNat + 80 ≤ top.toNat)]
    -- the leaf's length is not `leaf_words`
    · rw [w16] at hc
      refine herr ?_ _ _ ⟨base_regs hBM, x11ne⟩
      rw [run_eq hl hph, all_false (j := ph.length - k) (by simpa using hj) ?_]
      · simp
      have hne : (Model.MerklePathRust.ofOpening ph[ph.length - k]).leaf.length ≠ (regs .x16).toNat :=
        fun he => hc (BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hll, he]))
      simp [hne]
    -- the path checked: the next
    · rw [w16] at hc_1
      rw [w40] at hc
      refine ih (k - 1) (by omega) _ _ ⟨⟨base_regs hBM, by rv_close⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
        ?_, ?_, by omega, fun j hj' hjk => ?_⟩
      iterate 11 · rv_close
      · simp only [Tactic.rf]; rw [BitVec.toNat_add, h28]; simp; omega
      · simp only [Tactic.rf]; rw [add_ofNat_add]; congr 2; omega
      · rcases Nat.lt_or_ge j (ph.length - k) with hjk' | hjk'
        · exact hsh j hj' hjk'
        · have e : j = ph.length - k := by omega
          subst e
          refine ⟨?_, ?_⟩
          · have := congrArg BitVec.toNat hc_1
            rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hll] at this
          · exact MerkleP.ofNat_inj hsl (by omega) hc
    -- the siblings' count is not the height
    · rw [w40] at hc
      refine herr ?_ _ _ ⟨base_regs hBM, x11ne⟩
      rw [run_eq hl hph, all_false (j := ph.length - k) (by simpa using hj) ?_]
      · simp
      have hne : (Model.MerklePathRust.ofOpening ph[ph.length - k]).siblings.length ≠ h := fun he => hc (by rw [he])
      simp [hne]


set_option rv_sym.heap true in
/-- **The positions' check**: each path's leaf index the query's, else the error. -/
theorem loop2E (hp : p[i]? = some (tmpl L)) {need : Nat} {G : State rvIsa → Prop} {n : Nat}
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {t : Model.TState} {root : List (BitVec 8)} {qs : List Word} {o : Word} {ph : List Opening} {h : Nat}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 80 ≤ need)
    (hnx : (env.next m).toNat ≤ env.heapEnd.toNat) (hT : top.toNat ≤ (regs .x11).toNat)
    (hTl : (regs .x11).toNat + 360 < 2 ^ 64) (hP : PCtx env m o ph)
    (hqW : WordsAt m (regs .x14) qs) (hqL : env.Live m (regs .x14) (8 * qs.length))
    (hpq : ph.length = qs.length) (hsh : ShapeTo ph (regs .x16).toNat h ph.length)
    (hl : Model.log2StrictRust (regs .x13) = some h) (hph : t.proof.openings[t.openingOffset]? = some ph)
    (herr : (Model.TM.merkle root (regs .x13) qs (regs .x16).toNat).run t = none →
      ∀ R M, EInvE env ret top regs m R M → rvIsa.SafeN p sp1Ctx G n Q ⟨⟨i, 132, ret, top⟩ :: rest, R, M⟩)
    (hnext : PosTo ph qs ph.length → ∀ R M, L2Inv env ret top regs m o ph qs 0 R M →
      rvIsa.SafeN p sp1Ctx G n Q ⟨⟨i, 154, ret, top⟩ :: rest, R, M⟩) :
    ∀ k R M, L2Inv env ret top regs m o ph qs k R M →
      rvIsa.SafeN p sp1Ctx G n Q ⟨⟨i, 112, ret, top⟩ :: rest, R, M⟩ := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro R M hI
  obtain ⟨⟨⟨hBR, hBM, h10⟩, hOV⟩, -, -, -, -, -, -, -, h6, h16, h7, h14, hkn, hpo⟩ := id hI
  have hb56 := hP.live
  unfold Env.Live at hb56
  have hqL' := hqL
  unfold Env.Live at hqL'
  have hnl : ph.length < 2 ^ 64 := by have := (env.next m).isLt; omega
  rv_intro hI
  rv_sym hp stop [114, 154] with [(by omega : env.stackLimit.toNat + 80 ≤ top.toNat)]
  -- every position checked
  · have hk0 : k = 0 := by have := congrArg BitVec.toNat hc; rw [h6] at this; simpa using this
    subst hk0
    refine hnext (by simpa using hpo) _ _ ⟨⟨base_regs hBM, by rv_close⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, Nat.zero_le _, hpo⟩
    iterate 7 · rv_close
    · simp only [Tactic.rf]; exact h6
    · simp only [Tactic.rf]; exact h16
    · rv_close
    · rv_close
  -- a path left
  · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero fun h0 => hc (BitVec.eq_of_toNat_eq (by rw [h6, h0]; rfl))
    clear hc
    have hj : ph.length - k < ph.length := by omega
    obtain ⟨-, -, w48⟩ := hP.words hBM hnx hT hTl (by omega) hj
    have hjq : ph.length - k < qs.length := by omega
    have wq : M.getMem (regs .x14 + BitVec.ofNat 64 (8 * (ph.length - k))) = qs[ph.length - k] := by
      rw [keepLow hBM hnx hT hTl (by omega) (by rw [toNat_add_ofNat (by omega)]; omega)]
      exact hqW.2 _ hjq
    rv_sym hp stop [112, 132] with [(by omega : env.stackLimit.toNat + 80 ≤ top.toNat)]
    -- no query left: not reached
    · exact absurd (congrArg BitVec.toNat hc) (by rw [h16]; simp; omega)
    -- the position checked: the next
    · rw [w48, wq] at hc
      refine ih (k - 1) (by omega) _ _ ⟨⟨base_regs hBM, by rv_close⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
        by omega, fun j hj' hjq' hjk => ?_⟩
      iterate 7 · rv_close
      · simp only [Tactic.rf]; rw [BitVec.toNat_add, h6]; simp; omega
      · simp only [Tactic.rf]; rw [BitVec.toNat_add, h16]; simp; omega
      · simp only [Tactic.rf]; rw [add_ofNat_add]; congr 2; omega
      · simp only [Tactic.rf]; rw [add_ofNat_add]; congr 2; omega
      · rcases Nat.lt_or_ge j (ph.length - k) with hjk' | hjk'
        · exact hpo j hj' hjq' hjk'
        · have e : j = ph.length - k := by omega
          subst e
          exact hc
    -- the position is not the query's
    · rw [w48, wq] at hc
      refine herr ?_ _ _ ⟨base_regs hBM, x11ne⟩
      rw [run_eq hl hph, ite_eq_left (shape_all (by simpa using hsh)), ite_eq_right (pos_ne hj hjq hc)]


set_option rv_sym.heap true in
/-- **The roots' check**, when the transcript is checked: each path's root, then `memcmp` against the root. -/
theorem loop3E (hp : p[i]? = some (tmpl L)) (hL : L.WF p) {need needR needC : Nat} (hnR : 80 + needR ≤ need)
    (hnC : 80 + needC ≤ need) (hro : Spec.Merkle.Root.specAl env p L.root.idx needR)
    (hmc : MemcmpSpec env p L.memcmp.idx needC) {G : State rvIsa → Prop} {n : Nat}
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {t : Model.TState} {root : List (BitVec 8)} {qs : List Word} {o : Word} {ph : List Opening} {h : Nat}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0)
    (hnx : (env.next m).toNat ≤ env.heapEnd.toNat) (hT : top.toNat ≤ (regs .x11).toNat)
    (hTl : (regs .x11).toNat + 360 < 2 ^ 64) (hP : PCtx env m o ph)
    (hR : DigestAt m (regs .x12) root) (hRs : env.Live m (regs .x12) 32 ∨ top.toNat ≤ (regs .x12).toNat)
    (hRT : Apart (regs .x12) 32 (regs .x11) 360)
    (hsh : ShapeTo ph (regs .x16).toNat h ph.length) (hpo : (paths ph).map (·.leafIndex) = qs)
    (hck : t.checked = true)
    (hl : Model.log2StrictRust (regs .x13) = some h) (hph : t.proof.openings[t.openingOffset]? = some ph)
    (herr : (Model.TM.merkle root (regs .x13) qs (regs .x16).toNat).run t = none →
      ∀ R M, EInvE env ret top regs m R M → rvIsa.SafeN p sp1Ctx G n Q ⟨⟨i, 132, ret, top⟩ :: rest, R, M⟩)
    (hnext : RootsTo ph root ph.length → ∀ R M, DInv env ret top regs m o R M →
      rvIsa.SafeN p sp1Ctx G n Q ⟨⟨i, 204, ret, top⟩ :: rest, R, M⟩) :
    ∀ k R M, L3Inv env ret top regs m o ph root k R M →
      rvIsa.SafeN p sp1Ctx G n Q ⟨⟨i, 162, ret, top⟩ :: rest, R, M⟩ := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro R M hI
  obtain ⟨⟨⟨hBR, hBM, h10⟩, hOV⟩, -, -, -, h18, hkn, hrt⟩ := id hI
  have hb56 := hP.live
  unfold Env.Live at hb56
  have hnl : ph.length < 2 ^ 64 := by have := (env.next m).isLt; omega
  rv_intro hI
  have hO := hP.hdr
  unfold Env.Live at hO
  have k8 : M.getMem (o + 8#64) = m.getMem (o + 8#64) :=
    keepLow hBM hnx hT hTl (by omega) (by rw [toNat_add_ofNat (by have := (env.next m).isLt; omega)]; omega)
  have k16 : M.getMem (o + 16#64) = m.getMem (o + 16#64) :=
    keepLow hBM hnx hT hTl (by omega) (by rw [toNat_add_ofNat (by have := (env.next m).isLt; omega)]; omega)
  rv_sym hp stop [164, 204] with [hL, (by omega : env.stackLimit.toNat + 80 ≤ top.toNat)]
  -- every root checked
  · have hk0 : k = 0 := by have := congrArg BitVec.toNat hc; rw [h18] at this; simpa using this
    subst hk0
    exact hnext (by simpa using hrt) _ _ ⟨⟨base_regs hBM, by rv_close⟩, by simp only [Tactic.rf]; exact k8,
      by simp only [Tactic.rf]; exact k16⟩
  -- a path left: its root
  · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero fun h0 => hc (BitVec.eq_of_toNat_eq (by rw [h18, h0]; rfl))
    clear hc
    have hj : ph.length - k < ph.length := by omega
    obtain ⟨eP, hPn⟩ := hP.addr hj
    have hHK : HeapKept env m M := ⟨hBM.1.1, fun b hb => keepLow hBM hnx hT hTl (by omega) hb⟩
    have hPl : env.Live m (m.getMem (o + 8#64) + BitVec.ofNat 64 (56 * (ph.length - k))) 56 := by
      unfold Env.Live; rw [eP]; omega
    have hPM := PathAt.keep hHK (hP.path _ hj) hPl
    have hPL := hHK.live hPl
    have hAl : (Model.MerklePathRust.ofOpening ph[ph.length - k]).leaf = [] ∨
        (M.getMem (m.getMem (o + 8#64) + BitVec.ofNat 64 (56 * (ph.length - k)) + 8#64)).toNat % 8 = 0 := by
      rw [keepLow hBM hnx hT hTl (by omega) (by rw [toNat_add_ofNat (by rw [eP]; omega), eP]; omega)]
      simpa [LeafAl, vecPtr, Layouts.Vec.ptr, Layouts.MerklePath.leaf] using hP.al _ hj
    rv_sym hp stop [174] with [hL, (by omega : env.stackLimit.toNat + 80 ≤ top.toNat)]
      using [hro ph[ph.length - k]]
    any_goals first
      | exact hPM.1
      | exact hPM.2.1
      | simpa only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] using hPM.2.2
    obtain ⟨hB1, hOV1⟩ := baseP_call hBM (by omega) hret1_14
      (fun b h => MerkleT.digestOut_low (by omega) hal h) hret1_15 hT hTl
    have hrl : (Model.MerklePathRust.ofOpening ph[ph.length - k]).root.length = 32 := by
      rw [← Merkle.RootP.climbTo_length]; exact Merkle.RootP.length_climbTo _ _
    have hb1 := bytesFrom_of hret1_16
    rw [hrl] at hb1
    have hg1 := root_bytes hB1 hnx hT hTl (by omega) hal hR hRs hRT
    rv_sym hp stop [162, 132] with [hL, (by omega : env.stackLimit.toNat + 80 ≤ top.toNat)] using [hmc]
    all_goals
      obtain ⟨hB2, hOV2⟩ := baseP_call hB1 (by omega) hret1_14 (fun b h => h.elim) hret1_15 hT hTl
      simp only [show (32#64 : Word).toNat = 32 from rfl, hb1, hg1] at hc
      rw [sext_memcmp (by rw [hrl, hR.1])] at hc
    -- the root agrees: the next path
    · refine ih (k - 1) (by omega) _ _ ⟨⟨base_regs hB2, hOV2.trans (hOV1.trans hOV)⟩, by rv_close, by rv_close,
        ?_, ?_, by omega, fun j hj' hjk => ?_⟩
      · simp only [Tactic.rf]; rw [add_ofNat_add]; congr 2; omega
      · simp only [Tactic.rf]; rw [BitVec.toNat_add, h18]; simp; omega
      · rcases Nat.lt_or_ge j (ph.length - k) with hjk' | hjk'
        · exact hrt j hj' hjk'
        · have e : j = ph.length - k := by omega
          subst e
          exact hc
    -- the root differs
    · refine herr ?_ _ _ ⟨base_regs hB2, x11ne⟩
      rw [run_eq hl hph, ite_eq_left (shape_all (by simpa using hsh)), ite_eq_left hpo, hck,
        all_false (j := ph.length - k) (by simpa using hj) (by simp [hc])]
      rfl


set_option rv_sym.heap true in
/-- **`Transcript::merkle` keeps its contract with its leaves aligned and a nonzero block length**, with its
    80-byte frame and its callees' stack. -/
theorem okE (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    (hc8 : DataRef.Words env L.d_c8_14ca7de5 d_c8_14ca7de5_words)
    (hc64 : DataRef.Words env L.d_c64_b1d69b10 d_c64_b1d69b10_words)
    (hB : (L.d_c64_b1d69b10.hi + L.d_c64_b1d69b10.lo).toNat % 8 = 0)
    (hBn : (L.d_c64_b1d69b10.hi + L.d_c64_b1d69b10.lo).toNat + 64 < 2 ^ 64)
    {need needR needC needA needH : Nat} (hnR : 80 + needR ≤ need) (hnC : 80 + needC ≤ need)
    (hnA : 80 + needA ≤ need) (hnH : 80 + needH ≤ need)
    (hro : Spec.Merkle.Root.specAl env p L.root.idx needR) (hmc : MemcmpSpec env p L.memcmp.idx needC)
    (hac : AllocSpec env p L.alloc.idx needA) (hhe : NoReturn env p L.handleError.idx needH) :
    specAlNE env p i need := by
  intro t root qs
  rv_auto hp stop [2] with [hL, hc8, hc64]
  have hlay := env.layout
  have hT : top.toNat ≤ (regs .x11).toNat := by rw [← hpre_2]; exact hpre_7
  have hTl : (regs .x11).toNat + 360 < 2 ^ 64 := by simpa using hpre_8
  have hS : top.toNat ≤ (regs .x10).toNat := by rw [← hpre_2]; exact hpre_9
  have hSn : (regs .x10).toNat + 24 < 2 ^ 64 := by simpa using hpre_10
  have hTr := hpre_6
  have hPf := hTr.proof
  simp only [Layouts.Transcript.proof] at hPf
  have hqn : (MachineState.getMem m (regs .x11 + 328#64)).toNat + 48 < 2 ^ 64 := by simpa using hPf.nowrap
  have hPS : env.Live m (MachineState.getMem m (regs .x11 + 328#64)) 48 ∨
      top.toNat ≤ (MachineState.getMem m (regs .x11 + 328#64)).toNat := by
    simpa [proofAddr, hpre_2] using hpre_11
  have hq : (MachineState.getMem m (regs .x11 + 328#64)).toNat + 48 ≤ env.stackLimit.toNat ∨
      top.toNat ≤ (MachineState.getMem m (regs .x11 + 328#64)).toNat := by
    rcases hPS with h | h
    · unfold Env.Live at h; omega
    · exact Or.inr h
  have hoffw : MachineState.getMem m (regs .x11 + 344#64) = BitVec.ofNat 64 t.openingOffset := by
    simpa using hTr.openingOffset
  obtain ⟨-, -, PO, capO, hvO, hlO⟩ := id hPf
  unfold Env.Live at hlO
  have h24 : 24 * t.proof.openings.length < 2 ^ 64 := by
    have := (env.next m).isLt; simp only [Layouts.Vec.byteSize] at hlO; omega
  have hlenO : MachineState.getMem m (MachineState.getMem m (regs .x11 + 328#64) + 40#64) =
      BitVec.ofNat 64 t.proof.openings.length := by
    simpa [vecLen, Layouts.Vec.len, Layouts.Proof.merkle_openings, BitVec.add_assoc] using hvO.len_eq
  have hnO : t.proof.openings.length < 2 ^ 64 := by have := hvO.len_le; have := hvO.cap_lt; omega
  have hole := hTr.opening_le
  have herr := fun hM => err_okE (L := L) hp hk hpre_3 (by omega) hS hSn hM
  rv_sym hp stop [32, 132] with [hL, hc8, hc64, (by omega : env.stackLimit.toNat + 80 ≤ top.toNat)]
  -- the opening offset past the openings: the Model has no phase
  · refine herr (run_none_off ?_) _ _ ⟨ebase, x11ne⟩
    rw [hlenO, hoffw] at hc
    have := BitVec.le_def.1 hc
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnO, Nat.mod_eq_of_lt (by omega)] at this
    exact this
  -- the phase: the height, on to the shape's check
  · rw [hlenO, hoffw] at hc
    have hoff : t.openingOffset < t.proof.openings.length := by
      have := BitVec.lt_def.1 hc
      rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnO, Nat.mod_eq_of_lt (by omega)] at this
    clear hc
    obtain ⟨-, hPC⟩ := pctx_of (q := MachineState.getMem m (regs .x11 + 328#64)) hPf hpre_20 hoff
    have e24 : MachineState.getMem m (regs .x11 + 344#64) <<< 4 + MachineState.getMem m (regs .x11 + 344#64) <<< 3 =
        BitVec.ofNat 64 (24 * t.openingOffset) := by
      apply BitVec.eq_of_toNat_eq
      rw [shl24 (by rw [hoffw, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega), hoffw, BitVec.toNat_ofNat,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [← e24] at hPC
    obtain ⟨h, hh, hx13⟩ := pow2_of hpre_21 hc_1
    have hl : Model.log2StrictRust (regs .x13) = some h := by rw [hx13]; exact Model.log2StrictRust_two_pow hh
    have hph : t.proof.openings[t.openingOffset]? = some t.proof.openings[t.openingOffset] :=
      List.getElem?_eq_getElem hoff
    rv_sym hp stop [82, 132] with [hL, hc8, hc64, (by omega : env.stackLimit.toNat + 80 ≤ top.toNat)]
    generalize ho : MachineState.getMem m (MachineState.getMem m (regs .x11 + 328#64) + 32#64) +
      (MachineState.getMem m (regs .x11 + 344#64) <<< 4 + MachineState.getMem m (regs .x11 + 344#64) <<< 3) = o
      at hPC ⊢
    generalize hph' : t.proof.openings[t.openingOffset] = ph at hPC hph
    have hST : Apart (regs .x10) 24 (regs .x11) 360 := by simpa [Apart] using hpre_12
    have hSP : Apart (regs .x10) 24 (MachineState.getMem m (regs .x11 + 328#64)) 48 := by
      simpa [Apart, proofAddr] using hpre_13
    have hRs : env.Live m (regs .x12) 32 ∨ top.toNat ≤ (regs .x12).toNat := by simpa [hpre_2] using hpre_15
    have hRT : Apart (regs .x12) 32 (regs .x11) 360 := by simpa [Apart] using hpre_19
    have hql : qs.length < 2 ^ 64 := by have := hpre_17.1; omega
    have hlen := hPC.len
    have hb56 := hPC.live
    unfold Env.Live at hb56
    have hnl : ph.length < 2 ^ 64 := by have := (env.next m).isLt; omega
    have hne : regs .x11 + 344#64 ≠ env.nextAddr :=
      Tactic.ne_of_toNat (by rw [toNat_add_ofNat (by omega)]; omega)
    have hD : (Model.TM.merkle root (regs .x13) qs (regs .x16).toNat).run t =
        some ((paths ph).map (·.leaf), { t with openingOffset := t.openingOffset + 1 }) →
        ∀ R M, DInv env ret top regs m o R M →
          rvIsa.SafeN p sp1Ctx G n Q ⟨⟨i, 204, ret, top⟩ :: rest, R, M⟩ :=
      fun hs => coll_ok hp hL hnA hnH hac hhe hpre_3 hpre_22 hT hTl hPC
        (loop4 hp hpre_3 (by omega) hpre_5 hT hTl hPC
          (fin_ok hp (post_of hs hk) hpre_3 (by omega) hpre_5 hT hTl hPC hS hSn hST hSP hTr hoff hPS hs) _)
        (fin_ok hp (post_of hs hk) hpre_3 (by omega) hpre_5 hT hTl hPC hS hSn hST hSP hTr hoff hPS hs)
    refine loop1E hp hpre_3 (by omega) hpre_5 hT hTl hPC hpre_16 hql hl hh hph herr (fun hsh hpq =>
      loop2E hp hpre_3 (by omega) hpre_5 hT hTl hPC hpre_17 hpre_18 hpq hsh hl hph herr (fun hpo =>
        mid_ok hp hpre_3 (by omega) hT hTl hTr hPC (by rw [hpre_16, hlen, hpq])
          (fun hck => loop3E hp hL hnR hnC hro hmc hpre_3 hpre_22 hpre_5 hT hTl hPC hpre_14 hRs hRT hsh
            (pos_eq hpq (by simpa using hpo)) hck hl hph herr
            (fun hr => hD (run_some hl hph hsh (pos_eq hpq (by simpa using hpo)) (Or.inr hr))) _)
          (fun hck => hD (run_some hl hph hsh (pos_eq hpq (by simpa using hpo)) (Or.inl hck)))) _) _ _ _
      ⟨⟨⟨⟨by rv_close, by rv_close, by rv_close, by rv_close, by rv_close, by rv_close, by rv_close,
        by rv_close⟩, ⟨Tactic.frame_out (by rv_close) rfl hne, by rv_close, by rv_close, by rv_close, by rv_close,
          by rv_close, by rv_close, by rv_close⟩, by rv_close⟩, by rv_close⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
        ?_, ?_, ?_, ?_, Nat.le_refl _, fun _ _ hj => absurd hj (by omega)⟩
    all_goals rv_close
    · rw [hx13]; exact debruijn hc64 (by rv_close) hB hBn hh
    · rw [shl56 (x := m.getMem (o + 16#64)) (by rw [hlen, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnl]; omega), hlen,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnl]
    · simp only [Nat.sub_self, Nat.mul_zero]; exact (BitVec.add_zero _).symm
  -- the block length is not a power of two
  · exact herr (run_none_log (log2_none hc)) _ _ ⟨ebase, x11ne⟩

end Rv64mc.Proof.Transcript.MerklePE

/-- info: 'Rv64mc.Proof.Transcript.MerklePE.okE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Transcript.MerklePE.okE
