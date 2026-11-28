/-
  Rv64mc.Proof.Transcript.MerkleP.Roots

  The checked flag and the roots' check of `Transcript::merkle`: after the positions' check the code reads the
  transcript's `checked` byte (`mid_ok`, instruction 154) and, when set, compares each path's root with the given
  one (`loop3`, head at instruction 162, by induction on the paths left): `MerklePath::root` into the frame's
  digest (its contract with the leaf aligned, `Root.specAl`, the leaf's alignment from `PCtx.al`), then `memcmp`
  against the root, whose bytes every part keeps from the entry (`root_bytes`). The comparison's sign-extended
  word is zero exactly when the digests agree (`sext_memcmp`), so each exit is the Model's.

  ## Main definitions

  * `RootsTo`, `L3Inv`, `DInv`

  ## Main results

  * `checked_kept`, `root_bytes`, `sext_memcmp`, `baseP_call`, `mid_ok`, `loop3`
-/

import Rv64mc.Proof.Transcript.MerkleP.Loops
import Rv64mc.Proof.Merkle.RootP

namespace Rv64mc.Proof.Transcript.MerkleP

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Protocol.Compile Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Transcript.MerkleT (BaseR OffOut add_ofNat_add shl8 shl56)
open Rv64mc.Gen.Verifier.Transcript.Transcript.Merkle (Link tmpl)

variable {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link}

/-- The first `j` paths climb to `root`. -/
def RootsTo (ph : List Opening) (root : List (BitVec 8)) (j : Nat) : Prop :=
  ∀ k (hk : k < ph.length), k < j → (Model.MerklePathRust.ofOpening ph[k]).root = root

/-- The third loop's head (instruction 162), `k` paths left: each path's root against the root. -/
def L3Inv (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (o : Word) (ph : List Opening)
    (root : List (BitVec 8)) (k : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  BaseO env ret top regs m R M ∧ R .x8 = regs .x12 ∧ R .x9 = o ∧
    R .x11 = m.getMem (o + 8#64) + BitVec.ofNat 64 (56 * (ph.length - k)) ∧
    (R .x18).toNat = 56 * k ∧ k ≤ ph.length ∧ RootsTo ph root (ph.length - k)

/-- The leaves' collection (instruction 204): the paths' pointer and count. -/
def DInv (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (o : Word) (R : Reg → Word)
    (M : MachineState) : Prop :=
  BaseO env ret top regs m R M ∧ R .x11 = m.getMem (o + 8#64) ∧ R .x15 = m.getMem (o + 16#64)

set_option hygiene false in
/-- `BaseR` and the slot's register at a stop, the memory's `BaseP` given. -/
local macro "base_regs" hm:term : term =>
  `(⟨⟨by rv_close, by rv_close, by rv_close, by rv_close, by rv_close, by rv_close, by rv_close,
    by rv_close⟩, $hm, by rv_close⟩)

/-- The transcript's `checked` byte is kept from the entry. -/
theorem checked_kept {ret top : Word} {regs : Reg → Word} {m M : MachineState} (hB : BaseP env ret top regs m M)
    (hT : top.toNat ≤ (regs .x11).toNat) (hTl : (regs .x11).toNat + 360 < 2 ^ 64)
    (hal : (regs .x11).toNat % 8 = 0) (hlim : env.stackLimit.toNat ≤ top.toNat) :
    M.getByte (regs .x11 + 352#64) = m.getByte (regs .x11 + 352#64) := by
  have e : (regs .x11 + 352#64).toNat = (regs .x11).toNat + 352 := toNat_add_ofNat (by omega)
  have e2 : (regs .x11 + 344#64).toNat = (regs .x11).toNat + 344 := toNat_add_ofNat (by omega)
  refine getByte_congr (hB.1.getMem_above hlim (by rw [toNat_alignToDword, e]; omega) fun h => ?_)
  have := congrArg BitVec.toNat h
  rw [toNat_alignToDword, e, e2] at this
  omega

set_option rv_sym.heap true in
/-- After the positions' check: the roots' check when the transcript is checked, else straight to the leaves. -/
theorem mid_ok (hp : p[i]? = some (tmpl L)) {need : Nat} {G : State rvIsa → Prop} {n : Nat}
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {t : Model.TState} {root : List (BitVec 8)} {qs : List Word} {o : Word} {ph : List Opening}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 80 ≤ need)
    (hT : top.toNat ≤ (regs .x11).toNat) (hTl : (regs .x11).toNat + 360 < 2 ^ 64)
    (hTr : TranscriptAt env m (regs .x11) t) (hP : PCtx env m o ph) (hq : regs .x15 = m.getMem (o + 16#64))
    (hL3 : t.checked = true → ∀ R M, L3Inv env ret top regs m o ph root ph.length R M →
      rvIsa.SafeN p sp1Ctx G n Q ⟨⟨i, 162, ret, top⟩ :: rest, R, M⟩)
    (hD : t.checked = false → ∀ R M, DInv env ret top regs m o R M →
      rvIsa.SafeN p sp1Ctx G n Q ⟨⟨i, 204, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, L2Inv env ret top regs m o ph qs 0 R M →
      rvIsa.SafeN p sp1Ctx G n Q ⟨⟨i, 154, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hI
  obtain ⟨⟨⟨hBR, hBM, h10⟩, hOV⟩, -⟩ := id hI
  have hal : (regs .x11).toNat % 8 = 0 := by simpa using hTr.sponge.aligned
  have hck := (checked_kept hBM hT hTl hal (by omega)).trans (by simpa using hTr.checked)
  rv_intro hI
  have hlen := hP.len
  have hb56 := hP.live
  unfold Env.Live at hb56
  have hnl : ph.length < 2 ^ 64 := by have := (env.next m).isLt; omega
  rv_sym hp stop [162, 204] with [(by omega : env.stackLimit.toNat + 80 ≤ top.toNat)]
  · rw [hck] at hc
    refine hD ?_ _ _ ⟨⟨base_regs hBM, by rv_close⟩, by rv_close, by simp only [Tactic.rf]; exact hq⟩
    cases hck' : t.checked
    · rfl
    · rw [hck'] at hc; exact absurd hc (by decide)
  · rw [hck] at hc
    refine hL3 ?_ _ _ ⟨⟨base_regs hBM, by rv_close⟩, by rv_close, by rv_close, ?_, ?_, Nat.le_refl _,
      fun _ _ hj => absurd hj (by omega)⟩
    · cases hck' : t.checked
      · rw [hck'] at hc; exact absurd hc (by decide)
      · rfl
    · simp only [Tactic.rf, Nat.sub_self, Nat.mul_zero]; exact (BitVec.add_zero _).symm
    · simp only [Tactic.rf]
      rw [shl56 (x := m.getMem (o + 16#64)) (by rw [hlen, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnl]; omega), hlen,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnl]

/-- `n` bytes read from where they are. -/
theorem bytesFrom_of {M : MachineState} {a : Word} {bs : List (BitVec 8)} (h : BytesAt M a bs) :
    bytesFrom M a bs.length = bs :=
  List.ext_getElem (by simp [bytesFrom]) fun k h1 h2 => by simpa [bytesFrom] using h.2 k h2

/-- **The root's bytes are kept from the entry**: allocated before, or in a caller's frame apart from the
    transcript. -/
theorem root_bytes {ret top : Word} {regs : Reg → Word} {m M : MachineState} {root : List (BitVec 8)}
    (hB : BaseP env ret top regs m M) (hnx : (env.next m).toNat ≤ env.heapEnd.toNat)
    (hT : top.toNat ≤ (regs .x11).toNat) (hTl : (regs .x11).toNat + 360 < 2 ^ 64)
    (hlim : env.stackLimit.toNat ≤ top.toNat) (hal : top.toNat % 16 = 0)
    (hR : DigestAt m (regs .x12) root) (hRs : env.Live m (regs .x12) 32 ∨ top.toNat ≤ (regs .x12).toNat)
    (hRT : Apart (regs .x12) 32 (regs .x11) 360) : bytesFrom M (regs .x12) 32 = root := by
  have hl : root.length = 32 := hR.1
  rw [← hl, ← bytesFrom_of hR.2]
  simp only [bytesFrom, hl]
  refine List.map_congr_left fun k hk => getByte_congr ?_
  have hk' : k < 32 := List.mem_range.1 hk
  have hn := hR.2.1
  rw [hl] at hn
  have e : (regs .x12 + BitVec.ofNat 64 k).toNat = (regs .x12).toNat + k := toNat_add_ofNat (by omega)
  have ea := toNat_alignToDword (regs .x12 + BitVec.ofNat 64 k)
  rw [e] at ea
  rcases hRs with hRs | hRs
  · unfold Env.Live at hRs
    exact keepLow hB hnx hT hTl hlim (by rw [ea]; omega)
  · refine hB.1.getMem_above hlim (by rw [ea]; omega) fun h => ?_
    have := congrArg BitVec.toNat h
    rw [ea, toNat_add_ofNat (by omega)] at this
    unfold Apart at hRT
    omega

theorem memcmpVal_self : ∀ xs : List (BitVec 8), memcmpVal xs xs = 0
  | [] => rfl
  | x :: xs => by simp [memcmpVal, memcmpVal_self xs]

theorem memcmpVal_ne : ∀ xs ys : List (BitVec 8), xs.length = ys.length → xs ≠ ys →
    ∃ x y : BitVec 8, x ≠ y ∧ memcmpVal xs ys = x.setWidth 64 - y.setWidth 64
  | [], [], _, h => absurd rfl h
  | x :: xs, y :: ys, hl, h => by
    by_cases hxy : x = y
    · subst hxy
      simp only [memcmpVal, ite_true]
      exact memcmpVal_ne xs ys (by simpa using hl) fun he => h (by rw [he])
    · exact ⟨x, y, hxy, by simp [memcmpVal, hxy]⟩
  | [], _ :: _, hl, _ => absurd hl (by simp)
  | _ :: _, [], hl, _ => absurd hl (by simp)

theorem sext_eq_zero {z : BitVec 32} (h : z.signExtend 64 = 0#64) : z = 0#32 := by
  ext j hj
  have := congrArg (·.getLsbD j) h
  simp only [BitVec.getLsbD_signExtend, BitVec.getLsbD_zero] at this
  simpa [hj, show j < 64 by omega] using this

/-- **`memcmp`'s word, sign-extended from 32 bits, is zero exactly when the strings agree.** -/
theorem sext_memcmp {xs ys : List (BitVec 8)} (hl : xs.length = ys.length) :
    (UnOp.sext Width.b4).eval (memcmpVal xs ys) = 0#64 ↔ xs = ys := by
  refine ⟨fun h => ?_, fun h => by subst h; rw [memcmpVal_self]; rfl⟩
  by_contra hne
  obtain ⟨x, y, hxy, he⟩ := memcmpVal_ne xs ys hl hne
  rw [he] at h
  change ((x.setWidth 64 - y.setWidth 64).setWidth 32).signExtend 64 = 0#64 at h
  have h0 := sext_eq_zero h
  apply hxy
  apply BitVec.eq_of_toNat_eq
  have := congrArg BitVec.toNat h0
  simp only [BitVec.toNat_setWidth, BitVec.toNat_sub] at this
  rw [show (0#32).toNat = 0 from rfl] at this
  have hx := x.isLt
  have hy := y.isLt
  omega

/-- **`BaseP` across a call** from the stack pointer that writes at most below the saved registers' slots, and
    the opening offset with it. -/
theorem baseP_call {ret top : Word} {regs : Reg → Word} {m M m1 : MachineState} {out : Word → Prop}
    (hB : BaseP env ret top regs m M) (hlim : env.stackLimit.toNat + 80 ≤ top.toNat)
    (hf : env.Frame (top + 18446744073709551536#64) out M m1)
    (hout : ∀ b, out b → top.toNat - 80 ≤ b.toNat ∧ b.toNat < top.toNat - 48) (hs : env.Static m1)
    (hT : top.toNat ≤ (regs .x11).toNat) (hTl : (regs .x11).toNat + 360 < 2 ^ 64) :
    BaseP env ret top regs m m1 ∧ m1.getMem (regs .x11 + 344#64) = M.getMem (regs .x11 + 344#64) := by
  obtain ⟨hF, -, h1, h2, h3, h4, h5, h6⟩ := hB
  have hsp : (top + 18446744073709551536#64).toNat = top.toNat - 80 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hsl : ∀ c : Nat, 0 < c → c ≤ 48 → m1.getMem (top + BitVec.ofNat 64 (2 ^ 64 - c)) =
      M.getMem (top + BitVec.ofNat 64 (2 ^ 64 - c)) := fun c hc0 hc1 => by
    have e : (top + BitVec.ofNat 64 (2 ^ 64 - c)).toNat = top.toNat - c := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    exact hf.getMem_above (by rw [hsp]; omega) (by rw [e, hsp]; omega) fun h => by
      have := hout _ h; rw [e] at this; omega
  have e344 : (regs .x11 + 344#64).toNat = (regs .x11).toNat + 344 := toNat_add_ofNat (by omega)
  refine ⟨⟨Env.Frame.trans hF hf (by rw [hsp]; omega) fun b hb => Or.inl ⟨by have := hout b hb; omega,
    by have := hout b hb; omega⟩, hs, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · exact (hsl 8 (by omega) (by omega)).trans h1
  · exact (hsl 16 (by omega) (by omega)).trans h2
  · exact (hsl 24 (by omega) (by omega)).trans h3
  · exact (hsl 32 (by omega) (by omega)).trans h4
  · exact (hsl 40 (by omega) (by omega)).trans h5
  · exact (hsl 48 (by omega) (by omega)).trans h6
  · exact hf.getMem_above (by rw [hsp]; omega) (by rw [e344, hsp]; omega) fun h => by
      have := hout _ h; rw [e344] at this; omega

set_option rv_sym.heap true in
/-- **The roots' check**, when the transcript is checked: each path's root, then `memcmp` against the root. -/
theorem loop3 (hp : p[i]? = some (tmpl L)) (hL : L.WF p) {need needR needC : Nat} (hnR : 80 + needR ≤ need)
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
      ∀ R M, EInv env ret top regs m R M → rvIsa.SafeN p sp1Ctx G n Q ⟨⟨i, 132, ret, top⟩ :: rest, R, M⟩)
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
    · refine herr ?_ _ _ (base_regs hB2)
      rw [run_eq hl hph, ite_eq_left (shape_all (by simpa using hsh)), ite_eq_left hpo, hck,
        all_false (j := ph.length - k) (by simpa using hj) (by simp [hc])]
      rfl

end Rv64mc.Proof.Transcript.MerkleP
