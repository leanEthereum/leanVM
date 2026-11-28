/-
  LeanVM.Guest.Local.MatchWalk

  What a function's `match`es' checks give the walk's proofs: their arms' blocks, exits and joins,
  and each `match`'s run, as its transfer needs it.
-/

module

public import LeanVM.Guest.Local.MatchSound
public import LeanVM.Guest.Local.Ahead

/-!
# A `match` from its check

A `match`'s check (`LCert.ctlOk`, `MatchChk`) reads its arms from its record's first arm block on,
each the block after the last's subtree (`LCert.armBlk`), contiguous in the code from the offset
after its anchor, or, chained (kind `7`), from its first arm block's start (`armsOk_spec`). So an
arm's block is the block of the arm's context (`arm_blk`), the offsets between two arms' starts are
the arms' between (`arms_cover`), and an arm's exit reaches its join: falling through, by its exit
jump over the later arms, or, its arms chained, at its chain jump (`arm_exit`). What the walk's
proofs read of every `match` follows (`LocalPass.matchFacts`).
-/

namespace LeanVM.Guest.Local

open LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Check

public section

variable {D : LCert} {G : Glob} {f : CompiledFunction} {cf : Fn} {C : Cert}

/-- **What a `match`'s check at `q` says** (`LCert.ctlOk`), resuming at `lo`, its table at `base`,
its first arm at offset `o`: it ends at its record's `a`; its join `J` its record's `b`, the run's
offset after it, `done` when its arms are chained, the block's next statement then the chained
`match` (kind `7`) they jump into; else the join on the block's path, or the block's end with the
`match` its last statement, the block's exit from it then; its arms (`armsOk`); and either its
anchor, a `JUMP` on the block's path through the cell its table is read into by its bounded
selector, the first arm right after it, or, chained (kind `7`), entered with the run nowhere, its
first arm at its block's start, after the start of the `match`'s block. -/
structure MatchChk (D : LCert) (G : Glob) (C : Cert) (st : LCert.St) (q : ℕ) (v : V) (arms : List (List Stmt))
    (lo base o : ℕ) : Prop where
  res : lo = sB (D.recAt q)
  qe : sA (D.recAt q) = q + 1 + sizeA arms
  next : sB (D.recAt q) = done → q + 1 + sizeA arms < st.c.e ∧ rCtl (D.recAt (q + 1 + sizeA arms)) = 1 ∧
    sKind (D.recAt (q + 1 + sizeA arms)) = 7 ∧ sPrev (D.recAt (q + 1 + sizeA arms)) = q ∧
    sBlk (D.recAt (q + 1 + sizeA arms)) = st.b
  join : sB (D.recAt q) ≠ done →
    ((sB (D.recAt q) < st.ce ∧ laneBid (D.lane (sB (D.recAt q))) = st.b) ∨
      (sB (D.recAt q) = st.ce ∧ q + 1 + sizeA arms = st.c.e)) ∧
    (q + 1 + sizeA arms = st.c.e → D.exitAt (xXt (D.ext st.b)) (sB (D.recAt q)) = true)
  ok : ∃ i, D.armsOk G C st q base (sB (D.recAt q))
    (Nat.beq (xMr (D.ext st.b)) 1 && Nat.beq (sB (D.recAt q)) st.ce && Nat.beq (q + 1 + sizeA arms) st.c.e)
    (bif Nat.beq (sB (D.recAt q)) done then D.recAtP (q + 1 + sizeA arms) else 0) (sArm0 (D.recAt q)) 0 (q + 1) o i
    arms = true
  kind : (sKind (D.recAt q) ≠ 7 ∧ o = sAnchor (D.recAt q) + 1 ∧ ∃ oc t of Bψ,
      D.anchorJump (sAnchor (D.recAt q)) st.b = some (oc, t, of) ∧ D.factsAt (sAnchor (D.recAt q)) (sC (D.recAt q)) = some Bψ ∧
      Check.tableBase Bψ.1 t (D.cellAt v) = some base ∧ D.straight st.lo (sAnchor (D.recAt q)) = true ∧
      D.nonzeroBy (sNode (D.recAt q) 2) (sAnchor (D.recAt q)) oc = true ∧
      D.nodeIs (sNode (D.recAt q) 1) (sAnchor (D.recAt q)) of 2 0 = true ∧
      Check.boundOk C.facts Bψ.2 (LCert.fxAt G C st.ci).mem Bψ.1 (LCert.bndAt C st q) (D.cellAt v) arms.length = true) ∨
    (sKind (D.recAt q) = 7 ∧ st.tl = q ∧ st.lo = done ∧ sD (D.recAt q) = D.cellAt v ∧ sCount (D.recAt q) = arms.length ∧
      base = sBase (D.recAt q) ∧ o = (D.lay.blk (sArm0 (D.recAt q))).cs ∧ st.cs < o)

theorem match_chk {st : LCert.St} {q lo : ℕ} {v : V} {arms : List (List Stmt)}
    (h : D.ctlOk G C st q (D.recAt q) (.match_ v arms) = some lo) : ∃ base o, MatchChk D G C st q v arms lo base o := by
  simp only [LCert.ctlOk, seqN_eq] at h
  obtain ⟨hg, h⟩ := guard_some h
  have hnext : sB (D.recAt q) = done → q + 1 + sizeA arms < st.c.e ∧ rCtl (D.recAt (q + 1 + sizeA arms)) = 1 ∧
      sKind (D.recAt (q + 1 + sizeA arms)) = 7 ∧ sPrev (D.recAt (q + 1 + sizeA arms)) = q ∧
      sBlk (D.recAt (q + 1 + sizeA arms)) = st.b := by
    intro hJ
    rw [Layout.beq_t hJ, Bool.cond_true, Bool.true_and, Bool.not_eq_false', recAtP_eq] at hg
    simp only [Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at hg
    exact ⟨hg.1.1.1.1, hg.1.1.1.2, hg.1.1.2, hg.1.2, hg.2⟩
  have hjoin : ∀ {J : ℕ}, (Nat.beq J done || (Nat.blt J st.ce && Nat.beq (laneBid (D.lane J)) st.b ||
        Nat.beq J st.ce && Nat.beq (q + 1 + sizeA arms) st.c.e) &&
        (bif Nat.beq (q + 1 + sizeA arms) st.c.e then D.exitAt (xXt (D.ext st.b)) J else true)) = true →
      J ≠ done → ((J < st.ce ∧ laneBid (D.lane J) = st.b) ∨ (J = st.ce ∧ q + 1 + sizeA arms = st.c.e)) ∧
        (q + 1 + sizeA arms = st.c.e → D.exitAt (xXt (D.ext st.b)) J = true) := by
    intro J hj hJ
    rw [Layout.beq_f hJ, Bool.false_or, Bool.and_eq_true] at hj
    refine ⟨by simpa only [Bool.or_eq_true, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] using hj.1, fun he ↦ ?_⟩
    have := hj.2
    rwa [Layout.beq_t he, Bool.cond_true] at this
  by_cases h7 : sKind (D.recAt q) = 7
  · rw [Layout.beq_t h7, Bool.cond_true] at h
    obtain ⟨h, hlo⟩ := okThen_some h
    simp only [Bool.and_eq_true, Nat.beq_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨htl, hl0⟩, hqe⟩, hsD⟩, hcnt⟩, hj⟩, harms⟩, hcs⟩ := h
    exact ⟨_, _, hlo.symm, hqe, hnext, hjoin hj, ⟨_, harms⟩,
      .inr ⟨h7, htl, hl0, hsD, hcnt, rfl, rfl, Nat.blt_eq.mp hcs⟩⟩
  · rw [Layout.beq_f h7, Bool.cond_false] at h
    split at h
    · rename_i oc t of hjx
      obtain ⟨Bψ, hfx, h⟩ := bindO_eq_some h
      obtain ⟨base, hbase, h⟩ := bindO_eq_some h
      obtain ⟨h, hlo⟩ := okThen_some h
      simp only [Bool.and_eq_true, Nat.beq_eq] at h
      obtain ⟨⟨⟨⟨⟨⟨hstr, hqe⟩, hnz⟩, hfr⟩, hbd⟩, hj⟩, harms⟩ := h
      exact ⟨_, _, hlo.symm, hqe, hnext, hjoin hj, ⟨_, harms⟩,
        .inl ⟨h7, rfl, oc, t, of, Bψ, hjx, hfx, hbase, hstr, hnz, hfr, hbd⟩⟩
    · cases h

/-! ## The arms' blocks -/

/-- Arm `k`'s end: the next arm's start. -/
theorem armsEnd_succ {a o : ℕ} : ∀ k, D.armsEnd a o (k + 1) = (D.lay.blk (D.armBlk a k)).ce
  | 0 => rfl
  | k + 1 => armsEnd_succ (a := (D.lay.blk a).hi) (o := (D.lay.blk a).ce) k

theorem cs_le_ce (hY : D.lay.ok = true) {b : ℕ} (hb : b < D.lay.nb) : (D.lay.blk b).cs ≤ (D.lay.blk b).ce := by
  rcases Nat.eq_zero_or_pos b with rfl | h0
  · rw [(Layout.root hY).2.2.1]; exact Nat.zero_le _
  · exact (Layout.blk_par hY hb h0).2.2.2.2.1

/-- **The arms tile the code from arm `j`'s start to arm `m`'s**, each block's range inside. -/
theorem arms_cover (hY : D.lay.ok = true) {a o n j : ℕ}
    (hb : ∀ k < n, D.armBlk a k < D.lay.nb ∧ (D.lay.blk (D.armBlk a k)).cs = D.armsEnd a o k) :
    ∀ m, j ≤ m → m ≤ n → D.armsEnd a o j ≤ D.armsEnd a o m ∧ ∀ y, D.armsEnd a o j ≤ y → y < D.armsEnd a o m →
      ∃ c < D.lay.nb, D.lay.InRange c y ∧ D.armsEnd a o j ≤ (D.lay.blk c).cs ∧ (D.lay.blk c).ce ≤ D.armsEnd a o m
  | 0, h1, _ => by
    obtain rfl : j = 0 := by omega
    exact ⟨le_rfl, fun y h1 h2 ↦ absurd h2 (by omega)⟩
  | m + 1, h1, h2 => by
    rcases Nat.eq_or_lt_of_le h1 with rfl | h1
    · exact ⟨le_rfl, fun y h1 h2 ↦ absurd h2 (by omega)⟩
    obtain ⟨ih1, ih2⟩ := arms_cover (j := j) hY hb m (by omega) (by omega)
    obtain ⟨hm, hcs⟩ := hb m (by omega)
    have hle := cs_le_ce hY hm
    rw [armsEnd_succ]
    refine ⟨by omega, fun y hy1 hy2 ↦ ?_⟩
    by_cases hy : y < D.armsEnd a o m
    · obtain ⟨c, hc, hin, hc1, hc2⟩ := ih2 y hy1 hy
      exact ⟨c, hc, hin, hc1, by omega⟩
    · exact ⟨_, hm, ⟨by omega, hy2⟩, by omega, le_rfl⟩

/-- The arm contexts of a branch: arm `k`'s, from its position. -/
theorem mem_armCtxs {t : ℕ} : ∀ {a : ℕ} {bs : List (List Stmt)} {c : Ctx}, c ∈ armCtxs t a bs →
    ∃ k, ∃ hk : k < bs.length, c = ⟨armPos a bs k + sizeL bs[k], t, armPos a bs k⟩
  | _, [], _, h => nomatch h
  | a, b :: bs, c, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨0, by simp, by simp [armPos, sizeA]⟩
    · obtain ⟨k, hk, rfl⟩ := mem_armCtxs h
      refine ⟨k + 1, by simpa using hk, ?_⟩
      simp only [armPos, List.take_succ_cons, sizeA, List.getElem_cons_succ]
      congr 1 <;> omega

/-- An arm's block holds the arm's context. -/
theorem ArmChk.ctx {st : LCert.St} {q base J : ℕ} {last : Bool} {nx b e p o : ℕ} {arm : List Stmt}
    (h : ArmChk D G C st q base J last nx b e p o arm) : (D.lay.blk b).ctx = ⟨p + sizeL arm, q, p⟩ := by
  simp only [Block.ctx, h.se, h.br, h.sa]

/-- A chained arm's chain jump is its last offset, its join. -/
theorem chainOk_spec {st : LCert.St} {q nx a w jn ce i : ℕ} (h : D.chainOk G C st q nx a w jn ce i = true) :
    w + 1 = ce ∧ jn = w ∧ ∃ oc t of, D.anchorJump w a = some (oc, t, of) ∧ D.nonzeroBy (D.sideAt i) w oc = true ∧
      D.nodeIs (D.sideAt (i + 1)) w of 2 0 = true ∧ ∃ Bψ, D.factsAt w (i + 2) = some Bψ ∧ ∃ base,
        Check.tableBase Bψ.1 t (sD nx) = some base ∧ base = sBase nx ∧
        Check.boundOk C.facts Bψ.2 (LCert.fxAt G C st.ci).mem Bψ.1 (LCert.bndAt C st q) (sD nx) (sCount nx) = true := by
  unfold LCert.chainOk at h
  simp only [Bool.and_eq_true, Nat.beq_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨h1, h2, ?_⟩
  split at h3
  · rename_i oc t of hj
    simp only [Bool.and_eq_true] at h3
    obtain ⟨⟨hnz, hfr⟩, h4⟩ := h3
    obtain ⟨Bψ, hfx, h5⟩ := option_rec_some h4
    obtain ⟨base, hb, h6⟩ := option_rec_some h5
    simp only [Bool.and_eq_true, Nat.beq_eq] at h6
    exact ⟨oc, t, of, hj, hnz, hfr, Bψ, hfx, base, hb, h6.1, h6.2⟩
  · exact absurd h3 Bool.false_ne_true

/-- An arm's check with another chained successor record, the same when the arms are chained. -/
theorem ArmChk.nx {st : LCert.St} {q base J : ℕ} {last : Bool} {nx nx' b e p o : ℕ} {arm : List Stmt}
    (h : ArmChk D G C st q base J last nx b e p o arm) (hnx : J = done → nx = nx') :
    ArmChk D G C st q base J last nx' b e p o arm :=
  { h with chain := fun hJ ↦ hnx hJ ▸ h.chain hJ }

/-- **A `match`'s arms**, from its check at `q` (table at `base`, first arm at `o`): arm `k` the
block `armBlk` of the record's first arm block, at its position, from where the last ended; the
last ending at the join, or, chained, where the chained `match`'s first arm starts. -/
structure MatchArms (D : LCert) (G : Glob) (C : Cert) (st : LCert.St) (q : ℕ) (arms : List (List Stmt))
    (base o : ℕ) : Prop where
  arm : ∀ k (hk : k < arms.length), ArmChk D G C st q base (sB (D.recAt q))
    (Nat.beq (xMr (D.ext st.b)) 1 && Nat.beq (sB (D.recAt q)) st.ce && Nat.beq (q + 1 + sizeA arms) st.c.e)
    (D.recAt (q + 1 + sizeA arms)) (D.armBlk (sArm0 (D.recAt q)) k) k (armPos (q + 1) arms k)
    (D.armsEnd (sArm0 (D.recAt q)) o k) arms[k]
  chained : sB (D.recAt q) = done →
    D.armsEnd (sArm0 (D.recAt q)) o arms.length = (D.lay.blk (sArm0 (D.recAt (q + 1 + sizeA arms)))).cs
  ends : sB (D.recAt q) ≠ done → D.armsEnd (sArm0 (D.recAt q)) o arms.length = sB (D.recAt q)

theorem MatchChk.arms {st : LCert.St} {q lo base o : ℕ} {v : V} {arms : List (List Stmt)}
    (h : MatchChk D G C st q v arms lo base o) : MatchArms D G C st q arms base o := by
  obtain ⟨i, h⟩ := h.ok
  obtain ⟨hA, h1, h2⟩ := armsOk_spec arms _ 0 (q + 1) o i h
  have hnx : sB (D.recAt q) = done →
      (bif Nat.beq (sB (D.recAt q)) done then D.recAtP (q + 1 + sizeA arms) else 0) = D.recAt (q + 1 + sizeA arms) :=
    fun hJ ↦ by rw [Layout.beq_t hJ, Bool.cond_true, recAtP_eq]
  refine ⟨fun k hk ↦ ?_, fun hJ ↦ by rw [h1 hJ, hnx hJ], h2⟩
  have := (hA k hk).nx hnx
  rwa [Nat.zero_add] at this

/-- **An arm's block** is the block of the arm's context holding statements. -/
theorem MatchArms.blk_of (hinj : CtxInj D) {st : LCert.St} {q base o : ℕ} {arms : List (List Stmt)}
    (h : MatchArms D G C st q arms base o) {b : ℕ} (hb : b < D.lay.nb) (hmem : (D.lay.blk b).ctx ∈ armCtxs q (q + 1) arms)
    (hne : (D.lay.blk b).sa < (D.lay.blk b).se) : ∃ k < arms.length, b = D.armBlk (sArm0 (D.recAt q)) k := by
  obtain ⟨k, hk, hc⟩ := mem_armCtxs hmem
  refine ⟨k, hk, hinj _ _ hb (h.arm k hk).blk ?_ hne⟩
  rw [hc, (h.arm k hk).ctx]

section Walk

variable (hP : LocalPass D G f cf C)
include hP

/-- **A `match`'s arms from the walk**: its check, in the walk's state of its block. -/
theorem match_walk {t : ℕ} {v : V} {arms : List (List Stmt)} {d : Ctx}
    (hat : AtL (bodyCtx cf.body) 0 cf.body t (.match_ v arms) d) :
    ∃ st lo base o, D.Good st ∧ st.c = d ∧ st.b = sBlk (D.recAt t) ∧ MatchChk D G C st t v arms lo base o := by
  obtain ⟨st, lo, hg, hsc, -, -, -, hs, -⟩ := hP.walks _ _ _ hat
  obtain ⟨base, o, hM⟩ := match_chk hs.2.1
  exact ⟨st, lo, base, o, hg, hsc, hs.1, hM⟩

/-- **An arm's exit**: chained, at its chain jump, its join; else straight on to its join, or by its
exit jump to it over the later arms; or it returned. -/
theorem arm_exit (hnd : D.lay.n < done) {st : LCert.St} {q base o : ℕ} {arms : List (List Stmt)}
    (hM : MatchArms D G C st q arms base o) {i k : ℕ} (hk : k < arms.length) :
    ∀ o', o' ≤ D.lay.n → D.exitAt (xXt (D.ext (D.armBlk (sArm0 (D.recAt q)) k))) o' = true →
      Exit D (D.spots cf.body) i (D.armBlk (sArm0 (D.recAt q)) k) o' := by
  intro o' ho hx
  have hA := hM.arm k hk
  have hb0 : D.armBlk (sArm0 (D.recAt q)) k ≠ 0 := blk_ne_zero hP (by rw [hA.sa]; simp only [armPos]; omega)
  unfold Exit
  simp only [hb0, ↓reduceIte, LCert.spots]
  simp only [LCert.exitAt, Bool.or_eq_true, Nat.beq_eq] at hx
  have hs := hx.resolve_left (by omega)
  by_cases hJ : sB (D.recAt q) = done
  · obtain ⟨-, _, hc⟩ := hA.chain hJ
    obtain ⟨-, hjn, -⟩ := chainOk_spec hc
    rw [hjn]
    exact .inl (straight_spec hP.spine hs)
  · obtain ⟨hjn, hxt⟩ := hA.join hJ
    rw [hjn]
    rcases hxt with hxt | ⟨hxt, hce⟩ | ⟨hxt, n0, n1, n2, hg⟩
    · rw [hxt] at hs
      have := straight_le hP hs ho
      unfold done at hnd this; omega
    · rw [hxt, hce] at hs
      exact .inl (straight_spec hP.spine hs)
    · obtain ⟨h1, h2⟩ := straight_spec hP.spine hs
      refine .inr ⟨_, n0, n1, n2, h1, h2, hg, ?_⟩
      have hcov := arms_cover (j := k + 1) hP.lay (fun k' hk' ↦ ⟨(hM.arm k' hk').blk, (hM.arm k' hk').cs⟩)
        arms.length (by omega) le_rfl
      rw [hM.ends hJ, armsEnd_succ, ← hxt] at hcov
      exact (hop_succ _).extend hP.lay hcov.1 hcov.2

/-- **What the walk's proofs read of the function's `match`es**, from their checks. -/
theorem LocalPass.matchFacts (hnd : D.lay.n < done) : MatchFacts D cf.body := by
  refine ⟨fun i t v arms d b hat hb hmem hne ↦ ?_, fun t v arms d hat ↦ ?_, fun t v arms d b hat hb hmem hne ↦ ?_,
    fun t v arms d b hat hb hmem hne hmr ↦ ?_⟩
  · obtain ⟨st, lo, base, o, -, -, -, hM⟩ := match_walk hP hat
    obtain ⟨k, hk, rfl⟩ := hM.arms.blk_of hP.inj hb hmem hne
    exact arm_exit hP hnd hM.arms hk
  · obtain ⟨st, lo, base, o, -, -, -, hM⟩ := match_walk hP hat
    rw [hM.qe]; simp only [size]; omega
  · obtain ⟨st, lo, base, o, -, -, -, hM⟩ := match_walk hP hat
    have hA := hM.arms
    obtain ⟨k, hk, rfl⟩ := hA.blk_of hP.inj hb hmem hne
    have hk' := hA.arm k hk
    by_cases hJ : sB (D.recAt t) = done
    · obtain ⟨hdl, _, hc⟩ := hk'.chain hJ
      obtain ⟨-, hjn, -⟩ := chainOk_spec hc
      rw [hjn]; exact hdl
    · have hcov := arms_cover (j := k + 1) hP.lay (fun k' hk' ↦ ⟨(hA.arm k' hk').blk, (hA.arm k' hk').cs⟩)
        arms.length (by omega) le_rfl
      rw [hA.ends hJ, armsEnd_succ] at hcov
      rw [(hk'.join hJ).1]
      exact (Nat.ble_eq.mp (Layout.allBelow_iff.mp hP.ext _ hk'.blk)).trans hcov.1
  · obtain ⟨st, lo, base, o, hg, hsc, -, hM⟩ := match_walk hP hat
    obtain ⟨k, hk, rfl⟩ := hM.arms.blk_of hP.inj hb hmem hne
    have hl := (hM.arms.arm k hk).mr hmr
    simp only [Bool.and_eq_true, Nat.beq_eq] at hl
    exact ⟨st.b, hg.blk, hg.ctx.trans hsc, sa_lt_se (hg.ctx.trans hsc) (at_in hat).1 (at_in hat).2, hl.1.1⟩

end Walk

end

end LeanVM.Guest.Local
