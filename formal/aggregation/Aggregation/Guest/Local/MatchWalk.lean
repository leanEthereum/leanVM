/-
  Aggregation.Guest.Local.MatchWalk

  What a function's `match`es' checks give the walk's proofs: their arms' blocks, exits and joins,
  and each `match`'s run, as its transfer needs it.
-/

module

public import Aggregation.Guest.Local.MatchSound
public import Aggregation.Guest.Local.Ahead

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

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Exec LeanVM.Guest.Core LeanVM.Guest.Check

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
  simp only [LCert.ctlOk, seqN_eq, sizeAR_eq] at h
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

/-- **A `match`'s block starts before its first arm**: before its anchor, or as its chained check
says. -/
theorem MatchChk.cs_lt {code : List OffsetInstruction} (hY : D.lay.ok = true) (hD : D.LanesSpec code)
    {st : LCert.St} (hg : D.Good st) {q lo base o : ℕ} {v : V} {arms : List (List Stmt)}
    (h : MatchChk D G C st q v arms lo base o) : st.cs < o := by
  rcases h.kind with ⟨-, rfl, oc, t, of, -, hjx, -⟩ | ⟨-, -, -, -, -, -, -, h⟩
  · obtain ⟨-, r, hr, hrb⟩ := anchorJump_spec hD (hD.1 ▸ anchorJump_lt hjx) hjx
    have := (Layout.run_range hY hr).1
    rw [hrb, ← hg.cs] at this
    omega
  · exact h

/-- **What the walk gives a `match`'s transfer**, at position `q` of context `c` in segment `i`: its
check in a state of the block, at cut `i`, the bounds it keeps after earlier calls; each arm's run
ahead from its start; unchained, the block's run ahead from the join and the arms landing there;
chained, a control statement next, or the segment's end at a cut there (offset `done`), each block
of an arm's context landing at an arm's chain jump, inside the block, and no arm returning. -/
@[expose] def MatchObl (D : LCert) (P : Spots) (G : Glob) (C : Cert) (i : ℕ) (c : Ctx) (q : ℕ) (v : V)
    (arms : List (List Stmt)) (rest : List Stmt) : Prop :=
  ∃ st lo base o, D.Good st ∧ st.c = c ∧ st.b = sBlk (D.recAt q) ∧ st.ci = i ∧ MatchChk D G C st q v arms lo base o ∧
    D.PbFrom G C P.body q st.pb ∧
    (∀ k (hk : k < arms.length), Ahead D P i (D.armBlk (sArm0 (D.recAt q)) k) (armPos (q + 1) arms k) arms[k]
      (D.lay.blk (D.armBlk (sArm0 (D.recAt q)) k)).cs) ∧
    (sB (D.recAt q) ≠ done → Ahead D P i st.b (q + 1 + sizeA arms) rest (sB (D.recAt q)) ∧
      ArmsOk D P i c (armCtxs q (q + 1) arms) o st.b (sB (D.recAt q))) ∧
    (sB (D.recAt q) = done → ((∃ s' rest', rest = s' :: rest' ∧ ∀ a, s' ≠ .atom a) ∨
        (rest = [] ∧ st.b = 0 ∧ i < P.m ∧ P.cutPos (i + 1) = done ∧
          P.al i 0 = (D.lay.blk (sArm0 (D.recAt q))).cs)) ∧
      (∀ b' < D.lay.nb, (D.lay.blk b').ctx ∈ armCtxs q (q + 1) arms → ∃ k < arms.length,
        P.jn b' = xXt (D.ext (D.armBlk (sArm0 (D.recAt q)) k)) ∧ (D.lay.blk b').par = st.b) ∧
      ∀ c' ∈ armCtxs q (q + 1) arms, ¬ RetIn P c')

section Transfer

variable {κ : ℕ} {L : MemoryImage κ} {fp : K} {code : List OffsetInstruction} {entry Kb i : ℕ} {P : Spots}
  {Prog : Program} {cert : FnId → Cert} {A : FnId → K → List E → List E → Prop}

/-- **A `match`'s transfer**: the run goes straight to its anchor, or is at a chain jump into it,
and jumps through the table into the arm its selector picks; unchained, an arm's landing or finish
is the block's; chained, an arm lands at its chain jump into the next `match`, and none returns. -/
theorem match_ok (B : Base D code L fp entry C.facts) (hκ : κ ≤ 32) (SE : SegEnv G L fp C i Kb Prog cert A)
    (hinj : CtxInj D) (hcells : ∀ v : V, D.cellAt v = C.locs.getD v.idx 0) {CR : CallRel} {kret : List E → Prop}
    {e q : ℕ} {c : Ctx} {rest : List Stmt} {v : V} {arms : List (List Stmt)}
    (hat : AtL (bodyCtx P.body) 0 P.body q (.match_ v arms) c) (hob : MatchObl D P G C i c q v arms rest) :
    StmtOk CR L.read (valG L fp C) kret (RunR D code P L fp entry Kb G C i) (FinR D code P L fp entry i) c e q rest
      (.match_ v arms) := by
  obtain ⟨st, lo, base, o, hg, hsc, hsb, hci, hM, hpb, harmA, hjoin, hchain⟩ := hob
  have hA := hM.arms
  have hns : ∀ f args rets, Stmt.match_ v arms ≠ .call f args rets := fun _ _ _ ↦ Stmt.noConfusion
  have hsz : q + 1 + sizeA arms = q + size (.match_ v arms) := by simp only [size]; omega
  have hcov := fun j m (hj : j ≤ m) (hm : m ≤ arms.length) ↦ arms_cover (j := j) B.lay
    (fun k hk ↦ ⟨(hA.arm k hk).blk, (hA.arm k hk).cs⟩) m hj hm
  refine ⟨fun hR ↦ ?_, ?_⟩
  · obtain ⟨b, o0, k, hb, hcb, hS, hkb, hk, hstop, hpo⟩ := hR
    obtain rfl := blk_eq hinj hg hat hsc hb hcb
    -- the run at the `match`'s jump: its anchor, or the chain jump into it
    obtain ⟨w, k', oc, t, of, e0, ex, hk', hSw, hkw, hw, hoc, hof, hsel, hex, htab, hhop⟩ :
        ∃ w k' oc t of e0 ex, k' ≤ k ∧ Seen D.lay (OffHolds L fp entry code) st.b w ∧
          SafeReached guestProgram L k' ⟨addressOfIndex (entry + w), fp⟩ ∧ code[w]? = some (.jump oc t of) ∧
          CellIs L fp oc (.gp e0) ∧ CellIs L fp of (.fpg 0) ∧ CellIs L fp (D.cellAt v) (.gp ex) ∧
          ex < arms.length ∧
          (∃ pv, L.read (fp * addressOfIndex (D.cellAt v)) = some pv ∧ IsInK pv ∧ ∃ u,
            L.read (fp * addressOfIndex t) = some u ∧ L.read (pv.limb 0 * addressOfIndex base) = some u) ∧
          Layout.Hop D.lay w o := by
      rcases hM.kind with ⟨hk7, ho, oc, t, of, Bψ, hjx, hfx, hbase, -, hnz, hfr, hbd⟩ |
          ⟨h7, -, -, hsD, hcnt, hbase, ho, -⟩
      · have hstop' := stop_ctl (fun _ ↦ Stmt.noConfusion) hk7 hstop
        obtain ⟨k', hk', hSx, hkx⟩ := B.straight hstop'.1 hstop'.2 hS hk
        have hxn := anchorJump_lt hjx
        obtain ⟨hw, -⟩ := anchorJump_spec B.lanes (B.lanes.1 ▸ hxn) hjx
        obtain ⟨e0, hc⟩ := nonzeroBy_cellIs B.lay B.lanes B.pows B.env B.fpOne B.nodes hxn hSx.1 hnz
        have hf := nodeIs_cellIs B.lay B.lanes B.pows B.env B.fpOne B.nodes hxn hSx.1 hfr
        obtain ⟨hB, hψ⟩ := factsAt_holds B.lay B.lanes B.pows B.env B.fpOne B.nodes hκ B.entry hxn hSx.1 hfx
        rw [hci] at hbd
        obtain ⟨ex, hex, hsel⟩ := boundOk_sound B.pows hψ SE.memIf hB (SE.pre.append (posts_pb hpo hpb)) hbd
        exact ⟨_, k', oc, t, of, e0, ex, hk', hSx, hkx, hw, hc, hf, hsel, hex, tableBase_sound hB hbase,
          ho ▸ hop_succ _⟩
      · obtain ⟨b0, oc, t, of, e0, ex, hjx, hc, hf, hsel, hex, htab, hh⟩ := stop_chain h7 hstop
        obtain ⟨hw, -⟩ := anchorJump_spec B.lanes (B.lanes.1 ▸ anchorJump_lt hjx) hjx
        rw [hsD] at hsel htab
        rw [hcnt] at hex
        rw [← hbase] at htab
        rw [← ho] at hh
        exact ⟨_, k, oc, t, of, e0, ex, le_rfl, hS, hk, hw, hc, hf, hsel, hex, htab, hh⟩
    have hAe := hA.arm ex hex
    have hd : CellIs L fp t (.gp (entry + D.armsEnd (sArm0 (D.recAt q)) o ex)) := by
      rw [← B.entry]; exact table_jump SE.jt htab hsel (slotIs_spec hAe.slot)
    obtain ⟨k1, d, f, rfl, hO, hd', hf', -, -, hs⟩ := step_taken B.fetch hw hoc (gp_ne_zero e0 fp) hkw
    have hr := regs_next hd hof hd' hf'
    simp only [Exec.Kind.Regs] at hr
    rw [hr, ← hAe.cs] at hs
    have hhop' := hhop.extend B.lay (hcov 0 ex (Nat.zero_le _) hex.le).1 (hcov 0 ex (Nat.zero_le _) hex.le).2
    rw [← hAe.cs] at hhop'
    have hSe := Seen.enter B.lay hAe.blk (by rw [hAe.par]; exact hSw.hop B.lay hO hhop')
    have hσ : valG L fp C v = ofK (addressOfIndex (0 + ex)) := by
      unfold CellIs at hsel
      rw [Nat.zero_add, ← val_eq_valG (L := L) (fp := fp) hcells]
      simp only [wd, hsel, Option.getD_some, Sym.val]
    have hpe : armPos (q + 1) arms ex ≤ q + size (.match_ v arms) := by
      have := sizeA_take_le arms ex; simp only [armPos, size]; omega
    exact pick_of arms 0 (q + 1) ex hex hσ (ahead_go B hAe.blk hAe.ctx hSe (by omega) hs (harmA ex hex)
      (posts_in hpo hat hns le_rfl (by simp only [armPos]; omega) hpe fun q0 s0 c0 hS _ h2 ↦ by
        cases hS with
        | arm h => exact atA_le h ex h2))
  · by_cases hJ : sB (D.recAt q) = done
    · obtain ⟨hnext, hland, hnr⟩ := hchain hJ
      obtain ⟨hqe, hctl, h7, -, -⟩ := hM.next hJ
      intro c' hc'
      refine ⟨fun hR ↦ ?_, fun hF ↦ absurd hF.1 (hnr c' hc')⟩
      obtain ⟨b', o', k, hb', hcb', hS', hkb, hk, hst', hpo'⟩ := hR
      have hbc := armCtxs_bound c' hc'
      have hca : q < c'.a := by
        obtain ⟨kk, -, rfl⟩ := mem_armCtxs hc'
        simp only [armPos]; omega
      have hb0 : b' ≠ 0 := by
        rintro rfl
        have := B.rootSa
        have := congrArg Ctx.a hcb'
        simp only [Block.ctx] at this
        omega
      obtain ⟨ho', -⟩ := stop_nil (.inl hb0) hst'
      obtain ⟨kk, hkk, hjn, hpar⟩ := hland b' hb' (hcb' ▸ hc')
      obtain ⟨-, _, hcO⟩ := (hA.arm kk hkk).chain hJ
      obtain ⟨hce, -, oc, t, of, hjx, hnz, hfr, Bψ, hfx, base', hbase, hbeq, hbd⟩ := chainOk_spec hcO
      have ho : o' = xXt (D.ext (D.armBlk (sArm0 (D.recAt q)) kk)) := by
        rw [ho', ← hjn]; simp [Spots.land, hb0]
      subst ho
      have hxn := anchorJump_lt hjx
      obtain ⟨e0, hc⟩ := nonzeroBy_cellIs B.lay B.lanes B.pows B.env B.fpOne B.nodes hxn hS'.1 hnz
      have hf := nodeIs_cellIs B.lay B.lanes B.pows B.env B.fpOne B.nodes hxn hS'.1 hfr
      obtain ⟨hB, hψ⟩ := factsAt_holds B.lay B.lanes B.pows B.env B.fpOne B.nodes hκ B.entry hxn hS'.1 hfx
      have hbnd : BndHolds L fp (LCert.bndAt C st q) :=
        SE.pre.append (posts_pb_back hpo' hpb hat (by omega) (by rw [← hsc]; omega))
      rw [hci] at hbd
      obtain ⟨ex, hex, hsel⟩ := boundOk_sound B.pows hψ SE.memIf hB hbnd hbd
      have hcov' := hcov (kk + 1) arms.length (by omega) le_rfl
      rw [hA.chained hJ, armsEnd_succ, ← hce] at hcov'
      have hch : ChainAt D L fp (q + 1 + sizeA arms) (xXt (D.ext (D.armBlk (sArm0 (D.recAt q)) kk))) :=
        ⟨_, oc, t, of, e0, ex, hjx, hc, hf, hsel, hex, hbeq ▸ tableBase_sound hB hbase,
          (hop_succ _).extend B.lay hcov'.1 hcov'.2⟩
      have hanc : D.lay.Anc st.b b' := by
        have := Layout.blk_par B.lay hb' (Nat.pos_of_ne_zero hb0)
        rw [hpar] at this
        exact ⟨by omega, lt_of_lt_of_le this.2.1 this.2.2.1⟩
      refine ⟨st.b, _, k, hg.blk, hg.ctx.trans hsc, hS'.up B.lay hg.blk hanc, hkb, hk, ?_,
        posts_in hpo' hat hns (by omega) (by omega) hsz.le fun _ _ _ hS _ _ ↦ hsz ▸ (atS_ctx hS).2.2.2.2⟩
      rcases hnext with ⟨s', rest', rfl, hs'⟩ | ⟨rfl, hb0', him, hcp, hal⟩
      · exact stop_of_chain hs' h7 hch
      · -- the segment ends at a cut at the chained `match`: past the first arm's start, at the jump
        unfold Stop
        simp only [firstCtl, hb0', hcp, and_self, ↓reduceIte, sizeL, Nat.add_zero]
        refine ⟨him, hctl, h7, hch, ?_⟩
        obtain ⟨-, r, hr, hrb⟩ := anchorJump_spec B.lanes (B.lanes.1 ▸ hxn) hjx
        have := (Layout.run_range B.lay hr).1
        rw [hrb, (hA.arm kk hkk).cs] at this
        have h0 := (hA.arm 0 (by omega)).cs
        have := (hcov 0 kk (Nat.zero_le _) hkk.le).1
        rw [hal]
        exact (h0.trans rfl).le.trans (by omega)
    · obtain ⟨hAj, harms⟩ := hjoin hJ
      exact join_ok B hat hns hsz (fun c' hc' ↦ by have := armCtxs_bound c' hc'; omega) hg.blk (hg.ctx.trans hsc)
        harms hAj

end Transfer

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

/-- **An arm with statements that may return makes its `match`'s block one that may** (`armsOk`'s
`last`). -/
theorem LocalPass.mrUp : MrUp D cf.body := by
  intro t v arms d b hat hb hmem hne hmr
  obtain ⟨st, lo, base, o, hg, hsc, -, hM⟩ := match_walk hP hat
  obtain ⟨k, hk, rfl⟩ := hM.arms.blk_of hP.inj hb hmem hne
  have hl := (hM.arms.arm k hk).mr hmr
  simp only [Bool.and_eq_true, Nat.beq_eq] at hl
  exact ⟨st.b, hg.blk, hg.ctx.trans hsc, sa_lt_se (hg.ctx.trans hsc) (at_in hat).1 (at_in hat).2, hl.1.1⟩

/-- **What the walk's proofs read of the function's `match`es**, from their checks. -/
theorem LocalPass.matchFacts (hnd : D.lay.n < done) : MatchFacts D cf.body := by
  refine ⟨fun i t v arms d b hat hb hmem hne ↦ ?_, fun t v arms d hat ↦ ?_, fun t v arms d b hat hb hmem hne ↦ ?_,
    hP.mrUp⟩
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

/-- **A `match` with an arm holding a `ret` ends its block**: its join the block's end. -/
theorem match_last {t : ℕ} {v : V} {arms : List (List Stmt)} {d c' : Ctx} {st : LCert.St} {lo base o : ℕ}
    (hat : AtL (bodyCtx cf.body) 0 cf.body t (.match_ v arms) d) (hM : MatchChk D G C st t v arms lo base o)
    (hc' : c' ∈ armCtxs t (t + 1) arms) (hret : RetIn (D.spots cf.body) c') :
    sB (D.recAt t) = st.ce ∧ t + 1 + sizeA arms = st.c.e := by
  obtain ⟨q', vs, c'', h1, h2, hat'⟩ := hret
  have hbc := armCtxs_bound c' hc'
  obtain ⟨s1, c1, hS⟩ := atS_exists t (.match_ v arms) q' (by omega) (by simp only [size]; omega)
  obtain ⟨rfl, rfl⟩ := atL_unique (atL_lift hat hS) hat'
  cases hS with
  | arm h =>
    obtain ⟨d', hd', -, -, bA, hbA, hcA, hne, hmA⟩ :=
      mr_of_retA hP hP.mrUp h ⟨vs, rfl⟩ (fun _ _ _ h' ↦ atL_lift hat (.arm h'))
    obtain ⟨k, hk, rfl⟩ := hM.arms.blk_of hP.inj hbA (hcA ▸ hd') hne
    have hl := (hM.arms.arm k hk).mr hmA
    simp only [Bool.and_eq_true, Nat.beq_eq] at hl
    exact ⟨hl.1.2, hl.2⟩

/-- **What a `match`'s transfer needs beyond its check**, from the walk (`MatchObl`): at position `q`
of segment `i`, the statements after it in its block `rest`, ending at the block's end or the
segment's. -/
theorem matchObl_of (hnd : D.lay.n < done) {i q : ℕ} {v : V} {arms : List (List Stmt)} {rest : List Stmt}
    {c : Ctx} (hi : i ≤ C.cuts.length) (hat : AtL (bodyCtx cf.body) 0 cf.body q (.match_ v arms) c)
    (hrest : RestAt cf.body c (q + size (.match_ v arms)) rest)
    (hseg : sBlk (D.recAt q) = 0 →
      q + size (.match_ v arms) + sizeL rest = segEnd cf.body (fun i ↦ (C.cutAt i).start) C.cuts.length i)
    (harm : sBlk (D.recAt q) ≠ 0 → q + size (.match_ v arms) + sizeL rest = c.e)
    (hlo : sizeL (cf.body.take (C.cutAt i).start) ≤ q)
    (hhi : i < C.cuts.length → q < sizeL (cf.body.take (C.cutAt (i + 1)).start)) :
    MatchObl D (D.spots cf.body) G C i c q v arms rest := by
  have MF := hP.matchFacts hnd
  obtain ⟨st, lo, hg, hsc, -, hcr, hci, hs, hn, -, hpb⟩ := hP.walks _ _ _ hat
  obtain ⟨base, o, hM⟩ := match_chk hs.2.1
  have hA := hM.arms
  have hsb : st.b = sBlk (D.recAt q) := hs.1
  have hsz : q + 1 + sizeA arms = q + size (.match_ v arms) := by simp only [size]; omega
  have hq := at_in hat
  have hce := blk_le_n hP hg.blk
  have h00 : D.armsEnd (sArm0 (D.recAt q)) o 0 = o := rfl
  have hcov := fun j m (hj : j ≤ m) (hm : m ≤ arms.length) ↦ arms_cover (j := j) hP.lay
    (fun k hk ↦ ⟨(hA.arm k hk).blk, (hA.arm k hk).cs⟩) m hj hm
  -- the blocks of the arms' contexts: an arm's, or ones holding no statement sharing its parent and join
  have share : ∀ b' < D.lay.nb, (D.lay.blk b').ctx ∈ armCtxs q (q + 1) arms → ∃ k < arms.length,
      xJn (D.ext b') = xJn (D.ext (D.armBlk (sArm0 (D.recAt q)) k)) ∧ (D.lay.blk b').par = st.b ∧ b' ≠ 0 ∧
      ((D.lay.blk b').sa < (D.lay.blk b').se → b' = D.armBlk (sArm0 (D.recAt q)) k) := by
    intro b' hb' hmem
    obtain ⟨k, hk, hc⟩ := mem_armCtxs hmem
    have hAk := hA.arm k hk
    have hcc : (D.lay.blk b').ctx = (D.lay.blk (D.armBlk (sArm0 (D.recAt q)) k)).ctx := by rw [hc, hAk.ctx]
    have ha := congrArg Ctx.a hc
    have he := congrArg Ctx.e hc
    simp only [Block.ctx] at ha he
    have hb0 : b' ≠ 0 := blk_ne_zero hP (by rw [ha]; simp only [armPos]; omega)
    refine ⟨k, hk, ?_⟩
    rcases ctx_same hP.ctx hb' hAk.blk hcc (by omega) with rfl | ⟨-, hpar, hjn⟩
    · exact ⟨rfl, hAk.par, hb0, fun _ ↦ rfl⟩
    · exact ⟨hjn, hpar.trans hAk.par, hb0, fun h ↦ hP.inj _ _ hb' hAk.blk hcc h⟩
  refine ⟨st, lo, base, o, hg, hsc, hsb, ci_eq hP hcr hci hi hlo hhi, hM, hpb, fun k hk ↦ ?_, fun hJ ↦ ?_,
    fun hJ ↦ ?_⟩
  · -- an arm's run ahead from its start
    have hAk := hA.arm k hk
    refine arm_ahead hP hAk.blk hAk.ctx rfl (fun j hj ↦ atL_lift hat (.arm (atA_take arms (q + 1) k j hk hj)))
      (fun hne ↦ ?_) (arm_exit hP hnd hA hk) hAk.empty hnd
    obtain ⟨s0, l', he⟩ := List.exists_cons_of_ne_nil hne
    have h0 := atL_lift hat (.arm (atA_take arms (q + 1) k 0 hk (by rw [he]; simp)))
    simp only [List.take_zero, sizeL, Nat.add_zero] at h0
    obtain ⟨b, hb, hbc, hr⟩ := first_enter hP h0 rfl (by simp only [armPos]; omega)
    have hpos : 0 < sizeL arms[k] := by rw [he]; simp only [sizeL]; have := size_pos s0; omega
    rw [hr, blk_unique hP hb hAk.blk hbc hAk.ctx (le_refl _) (by simp only; omega)]
  · -- unchained: the block's run ahead from the join, the arms landing there
    have hjn := hM.join hJ
    have hJn : sB (D.recAt q) ≤ D.lay.n := by rw [hg.ce] at hjn; omega
    refine ⟨?_, fun b' hb' hmem ↦ ?_⟩
    · rw [hsz]
      refine resume_after hP hnd MF hat (fun _ ↦ Stmt.noConfusion) hg hsc hJn (fun s' hat' ↦ ?_)
        (fun h ↦ hjn.2 (by rw [hsc]; omega)) hrest (hsb ▸ hseg) (hsb ▸ harm)
      by_cases h0 : sizeA arms = 0
      · have hq' := at_in hat'
        rw [show q + size (.match_ v arms) = q + 1 by simp only [size]; omega] at hat' hq' ⊢
        rw [← hM.res]
        exact enterOk_same hP hg.blk (hg.ctx.trans hsc) hq'.1 hq'.2 (hn s' c hat')
      · rw [branch_next hP hat hat' (by simp only [size]; omega) MF.qe]
        have : sKind (D.recAt q) ≠ 1 := fun h ↦ by have := hs.2.2.2; rw [h] at this; simp [LCert.kindOk] at this
        simp only [this, ↓reduceIte]
    · obtain ⟨k, hk, hjn', hpar, hb0, hk'⟩ := share b' hb' hmem
      have hAk := hA.arm k hk
      refine ⟨by simp only [LCert.spots]; rw [hjn', (hAk.join hJ).1], anc_of_par hP hb' hb0 hpar, fun hret ↦ ?_⟩
      obtain ⟨hJe, -⟩ := match_last hP hat hM hmem hret
      obtain ⟨q', vs, c', h1, h2, hat'⟩ := hret
      obtain rfl := hk' (sa_lt_se rfl h1 h2)
      have hcs := hM.cs_lt hP.lay hP.lanes hg
      have hend := atL_size_le (c := bodyCtx cf.body) (Nat.zero_add _).symm hat
      have hbc := armCtxs_bound _ hmem
      refine ⟨by rw [hAk.cs, ← h00]; exact (hcov 0 k (Nat.zero_le _) hk.le).1, fun w r hr hxw hwal hin ↦ ?_, q', vs,
        c', by omega, by omega, hat'⟩
      -- the offsets after `o` up to the block's limit are the arms', which end at the block's end
      have hal := al_ce hP hg.blk hr hwal
      have hcv := hcov 0 arms.length (Nat.zero_le _) le_rfl
      rw [hA.ends hJ, hJe, hg.ce, h00] at hcv
      obtain ⟨c0, hc0, hin0, h3, -⟩ := hcv.2 w (by omega) (by omega)
      have := Layout.run_sub hP.lay hr hin0 hc0
      have := hin.1
      rw [hg.cs] at hcs
      omega
  · -- chained: the chained `match` next, every arm landing at its chain jump, none returning
    obtain ⟨hqe, hctl, h7, -, -⟩ := hM.next hJ
    rw [hsc] at hqe
    refine ⟨?_, fun b' hb' hmem ↦ ?_, fun c' hc' hret ↦ ?_⟩
    · cases rest with
      | cons s' rest' =>
        refine .inl ⟨s', rest', rfl, fun a ha ↦ ?_⟩
        subst ha
        obtain ⟨st2, lo2, -, -, -, -, -, hs2, -⟩ := hP.walks _ _ _ hrest.head
        have := hs2.2.2.2.2
        rw [← hsz] at this
        omega
      | nil =>
        simp only [sizeL, Nat.add_zero] at hseg harm
        by_cases hb0 : sBlk (D.recAt q) = 0
        · have hE := hseg hb0
          have hc : c = bodyCtx cf.body := by rw [← hsc, ← hg.ctx, hsb, hb0, hP.root.2]; rfl
          unfold segEnd at hE
          split_ifs at hE with him
          · -- a cut at the chained `match`, crossed with the run nowhere: offset `done`
            obtain ⟨hlen, -, -, hpos⟩ := cutsOk_spec hP.cuts
            have hk : i < D.cuts.length := by omega
            have hcut : D.cuts[i].1 = q + 1 + sizeA arms := by rw [hpos i hk, ← hE, hsz]
            obtain ⟨s2, c2, hat2⟩ := atL_exists (bodyCtx cf.body) 0 cf.body (q + 1 + sizeA arms) (Nat.zero_le _)
              (by rw [hc] at hqe; simpa [bodyCtx] using hqe)
            obtain ⟨st2, lo2, -, -, hX, -, -, hs2, -⟩ := hP.walks _ _ _ hat2
            rw [← hcut] at hX
            obtain ⟨hlo2, -⟩ := cut_cross hP hk hX
            have hd : D.cuts[i].2 = done := by
              cases s2 with
              | atom a => have := hs2.2.2.2.2; omega
              | match_ v' arms' => rw [← hlo2]; exact ctlOk_chained_lo hs2.2.1 h7
              | _ => have := hs2.2.2.2; rw [h7] at this; simp [LCert.kindOk] at this
            have hci : D.cuts[i]? = some D.cuts[i] := List.getElem?_eq_getElem hk
            refine .inr ⟨rfl, hsb.trans hb0, by simp only [LCert.spots]; omega, ?_, ?_⟩
            · simp only [LCert.spots, Nat.add_sub_cancel]
              rw [List.getD_eq_getElem?_getD, hci, Option.getD_some, hd]
            · simp only [LCert.spots, ↓reduceIte]
              rw [hci, Option.elim_some]
              unfold LCert.cutLim
              rw [Layout.beq_t hd, Bool.cond_true]
              simp only [recAtP_eq]
              rw [hcut, (hM.next hJ).2.2.2.1]
          · rw [hc] at hqe; simp only [bodyCtx] at hqe; omega
        · exfalso; have := harm hb0; omega
    · obtain ⟨k, hk, hjn', hpar, -, -⟩ := share b' hb' hmem
      obtain ⟨-, _, hcO⟩ := (hA.arm k hk).chain hJ
      exact ⟨k, hk, by simp only [LCert.spots]; rw [hjn', (chainOk_spec hcO).2.1], hpar⟩
    · obtain ⟨hJe, -⟩ := match_last hP hat hM hc' hret
      rw [hg.ce] at hJe
      unfold done at hJ hnd; omega

end Walk

end

end LeanVM.Guest.Local
