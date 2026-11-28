/-
  Rv64mc.Proof.Transcript.MerkleP.Loops

  The shape's and positions' checks of `Transcript::merkle` (`loop1`, head at instruction 82; `loop2`, head at
  instruction 112), each by induction on the paths left, against the Model's: after `j` paths every one of the
  first `j` has `leaf_words` words and `height` siblings (`L1Inv`), its position the query's (`L2Inv`); each exit
  to the error is a path or a length the Model rejects.

  ## Main definitions

  * `BaseO`, `ShapeTo`, `L1Inv`, `PosTo`, `L2Inv`

  ## Main results

  * `PCtx.leafLen`, `PCtx.sibLen`, `PCtx.index`, `loop1`, `loop2`
-/

import Rv64mc.Proof.Transcript.MerkleP.Defs

namespace Rv64mc.Proof.Transcript.MerkleP

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Protocol.Compile Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Transcript.MerkleT (BaseR OffOut add_ofNat_add shl8 shl56)
open Rv64mc.Gen.Verifier.Transcript.Transcript.Merkle (Link tmpl)

variable {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link}

/-- `EInv` and the opening offset's store (`x17 + 1`, instruction 36): what every part past the entry keeps. -/
def BaseO (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word)
    (M : MachineState) : Prop :=
  EInv env ret top regs m R M ∧ M.getMem (regs .x11 + 344#64) = m.getMem (regs .x11 + 344#64) + 1#64

/-- The first `j` paths have `lw` words and `h` siblings. -/
def ShapeTo (ph : List Opening) (lw h j : Nat) : Prop :=
  ∀ k (hk : k < ph.length), k < j →
    (Model.MerklePathRust.ofOpening ph[k]).leaf.length = lw ∧
      (Model.MerklePathRust.ofOpening ph[k]).siblings.length = h

/-- The first `j` paths' positions are the queries'. -/
def PosTo (ph : List Opening) (qs : List Word) (j : Nat) : Prop :=
  ∀ k (hk : k < ph.length) (hq : k < qs.length), k < j → (Model.MerklePathRust.ofOpening ph[k]).leafIndex = qs[k]

/-- The first loop's head (instruction 82), `k` of the opening `ph`'s paths left: the shape's check. -/
def L1Inv (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (o : Word) (ph : List Opening)
    (h k : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  BaseO env ret top regs m R M ∧ R .x5 = regs .x11 ∧ R .x6 = m.getMem (o + 16#64) ∧ R .x7 = BitVec.ofNat 64 h ∧
    R .x9 = o ∧ R .x11 = m.getMem (o + 8#64) ∧ R .x12 = regs .x12 ∧ R .x13 = m.getMem (o + 16#64) <<< 3 ∧
    R .x14 = regs .x14 ∧ R .x15 = regs .x15 ∧ R .x16 = regs .x16 ∧ R .x17 = m.getMem (o + 16#64) <<< 6 ∧
    (R .x28).toNat = 56 * k ∧ R .x29 = m.getMem (o + 8#64) + BitVec.ofNat 64 (56 * (ph.length - k)) ∧
    k ≤ ph.length ∧ ShapeTo ph (regs .x16).toNat h (ph.length - k)

/-- The second loop's head (instruction 112), `k` paths left: the positions' check. -/
def L2Inv (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (o : Word) (ph : List Opening)
    (qs : List Word) (k : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  BaseO env ret top regs m R M ∧ R .x5 = regs .x11 ∧ R .x9 = o ∧
    R .x11 = m.getMem (o + 8#64) ∧ R .x12 = regs .x12 ∧ R .x13 = m.getMem (o + 16#64) <<< 3 ∧
    R .x15 = regs .x15 ∧ R .x17 = m.getMem (o + 16#64) <<< 6 ∧
    (R .x6).toNat = 56 * k ∧ (R .x16).toNat = 8 * k ∧
    R .x7 = m.getMem (o + 8#64) + BitVec.ofNat 64 (56 * (ph.length - k)) ∧
    R .x14 = regs .x14 + BitVec.ofNat 64 (8 * (ph.length - k)) ∧
    k ≤ ph.length ∧ PosTo ph qs (ph.length - k)

/-- Path `j`'s address does not wrap and lies below `NEXT`. -/
theorem PCtx.addr {m : MachineState} {o : Word} {ph : List Opening} (hP : PCtx env m o ph) {j : Nat}
    (hj : j < ph.length) :
    (m.getMem (o + 8#64) + BitVec.ofNat 64 (56 * j)).toNat = (m.getMem (o + 8#64)).toNat + 56 * j ∧
      (m.getMem (o + 8#64)).toNat + 56 * j + 56 ≤ (env.next m).toNat := by
  have hl := hP.live
  unfold Env.Live at hl
  have := (env.next m).isLt
  exact ⟨toNat_add_ofNat (by nlinarith), by nlinarith⟩

/-- **Path `j`'s words the loops read**, kept from the entry: its leaf's length, its siblings' count, its
    position. -/
theorem PCtx.words {ret top : Word} {regs : Reg → Word} {m M : MachineState} {o : Word} {ph : List Opening}
    (hP : PCtx env m o ph) (hB : BaseP env ret top regs m M) (hnx : (env.next m).toNat ≤ env.heapEnd.toNat)
    (hT : top.toNat ≤ (regs .x11).toNat) (hTl : (regs .x11).toNat + 360 < 2 ^ 64)
    (hlim : env.stackLimit.toNat ≤ top.toNat) {j : Nat} (hj : j < ph.length) :
    M.getMem (m.getMem (o + 8#64) + BitVec.ofNat 64 (56 * j) + 16#64) =
        BitVec.ofNat 64 (Model.MerklePathRust.ofOpening ph[j]).leaf.length ∧
      M.getMem (m.getMem (o + 8#64) + BitVec.ofNat 64 (56 * j) + 40#64) =
        BitVec.ofNat 64 (Model.MerklePathRust.ofOpening ph[j]).siblings.length ∧
      M.getMem (m.getMem (o + 8#64) + BitVec.ofNat 64 (56 * j) + 48#64) =
        (Model.MerklePathRust.ofOpening ph[j]).leafIndex := by
  obtain ⟨e, hlt⟩ := hP.addr hj
  have hw := PathAt.words (hP.path j hj)
  have k : ∀ c : Nat, c + 8 ≤ 56 → M.getMem (m.getMem (o + 8#64) + BitVec.ofNat 64 (56 * j) + BitVec.ofNat 64 c) =
      m.getMem (m.getMem (o + 8#64) + BitVec.ofNat 64 (56 * j) + BitVec.ofNat 64 c) := fun c hc =>
    keepLow hB hnx hT hTl hlim (by rw [toNat_add_ofNat (by rw [e]; omega), e]; omega)
  exact ⟨(k 16 (by omega)).trans hw.1, (k 40 (by omega)).trans hw.2.1, (k 48 (by omega)).trans hw.2.2⟩

set_option hygiene false in
/-- `BaseR` and the slot's register at a stop, the memory's `BaseP` given. -/
local macro "base_regs" hm:term : term =>
  `(⟨⟨by rv_close, by rv_close, by rv_close, by rv_close, by rv_close, by rv_close, by rv_close,
    by rv_close⟩, $hm, by rv_close⟩)

theorem shape_all {ph : List Opening} {lw h : Nat} (hs : ShapeTo ph lw h (ph.length - 0)) :
    (paths ph).all (fun p => p.leaf.length == lw && p.siblings.length == h) = true :=
  all_true fun j hj => by
    simp only [List.length_map] at hj
    obtain ⟨h1, h2⟩ := hs j hj (by omega)
    simp [h1, h2]

set_option rv_sym.heap true in
/-- **The shape's check**: each path's leaf of `leaf_words` words and `height` siblings, else the error. -/
theorem loop1 (hp : p[i]? = some (tmpl L)) {need : Nat} {G : State rvIsa → Prop} {n : Nat}
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {t : Model.TState} {root : List (BitVec 8)} {qs : List Word} {o : Word} {ph : List Opening} {h : Nat}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 80 ≤ need)
    (hnx : (env.next m).toNat ≤ env.heapEnd.toNat) (hT : top.toNat ≤ (regs .x11).toNat)
    (hTl : (regs .x11).toNat + 360 < 2 ^ 64) (hP : PCtx env m o ph)
    (hq : regs .x15 = BitVec.ofNat 64 qs.length) (hql : qs.length < 2 ^ 64)
    (hl : Model.log2StrictRust (regs .x13) = some h) (hh : h < 64)
    (hph : t.proof.openings[t.openingOffset]? = some ph)
    (herr : (Model.TM.merkle root (regs .x13) qs (regs .x16).toNat).run t = none →
      ∀ R M, EInv env ret top regs m R M → rvIsa.SafeN p sp1Ctx G n Q ⟨⟨i, 132, ret, top⟩ :: rest, R, M⟩)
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
    refine herr ?_ _ _ (base_regs hBM)
    rw [run_eq hl hph, ite_eq_left (shape_all hsh), ite_eq_right fun he => hc ?_]
    have := congrArg List.length he
    simp only [List.length_map] at this
    rw [hlen, hq, this]
  · have hk0 : k = 0 := by have := congrArg BitVec.toNat hc_1; rw [h28] at this; simpa using this
    subst hk0
    have hpq : ph.length = qs.length := ofNat_inj hnl hql (by rw [← hlen, hc, hq])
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
      refine herr ?_ _ _ (base_regs hBM)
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
          · exact ofNat_inj hsl (by omega) hc
    -- the siblings' count is not the height
    · rw [w40] at hc
      refine herr ?_ _ _ (base_regs hBM)
      rw [run_eq hl hph, all_false (j := ph.length - k) (by simpa using hj) ?_]
      · simp
      have hne : (Model.MerklePathRust.ofOpening ph[ph.length - k]).siblings.length ≠ h := fun he => hc (by rw [he])
      simp [hne]


theorem pos_ne {ph : List Opening} {qs : List Word} {j : Nat} (hj : j < ph.length) (hq : j < qs.length)
    (h : (Model.MerklePathRust.ofOpening ph[j]).leafIndex ≠ qs[j]) : (paths ph).map (·.leafIndex) ≠ qs := by
  intro he
  apply h
  have := congrArg (·[j]?) he
  simpa [List.getElem?_eq_getElem hj, List.getElem?_eq_getElem hq] using this

theorem pos_eq {ph : List Opening} {qs : List Word} (hpq : ph.length = qs.length) (h : PosTo ph qs (ph.length - 0)) :
    (paths ph).map (·.leafIndex) = qs :=
  List.ext_getElem (by simp [hpq]) fun j h1 h2 => by
    simp only [List.length_map] at h1
    simpa using h j h1 h2 (by omega)

set_option rv_sym.heap true in
/-- **The positions' check**: each path's leaf index the query's, else the error. -/
theorem loop2 (hp : p[i]? = some (tmpl L)) {need : Nat} {G : State rvIsa → Prop} {n : Nat}
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {t : Model.TState} {root : List (BitVec 8)} {qs : List Word} {o : Word} {ph : List Opening} {h : Nat}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 80 ≤ need)
    (hnx : (env.next m).toNat ≤ env.heapEnd.toNat) (hT : top.toNat ≤ (regs .x11).toNat)
    (hTl : (regs .x11).toNat + 360 < 2 ^ 64) (hP : PCtx env m o ph)
    (hqW : WordsAt m (regs .x14) qs) (hqL : env.Live m (regs .x14) (8 * qs.length))
    (hpq : ph.length = qs.length) (hsh : ShapeTo ph (regs .x16).toNat h ph.length)
    (hl : Model.log2StrictRust (regs .x13) = some h) (hph : t.proof.openings[t.openingOffset]? = some ph)
    (herr : (Model.TM.merkle root (regs .x13) qs (regs .x16).toNat).run t = none →
      ∀ R M, EInv env ret top regs m R M → rvIsa.SafeN p sp1Ctx G n Q ⟨⟨i, 132, ret, top⟩ :: rest, R, M⟩)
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
      refine herr ?_ _ _ (base_regs hBM)
      rw [run_eq hl hph, ite_eq_left (shape_all (by simpa using hsh)), ite_eq_right (pos_ne hj hjq hc)]

end Rv64mc.Proof.Transcript.MerkleP
