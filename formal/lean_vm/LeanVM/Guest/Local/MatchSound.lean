/-
  LeanVM.Guest.Local.MatchSound

  A `match`'s and a dispatch's transfer on the machine's run: the table jump through the slot the
  selector picks, into an arm or a callee.
-/

module

public import LeanVM.Guest.Local.CallSound

/-!
# Table jumps

A `match` or a dispatch on `v` jumps through a cell `t` its check reads the jump table into by the
selector `fp[cell v] = g^e` (`Check.tableBase`): slot `base + e`, which holds the entry of arm `e`'s
block or of the callee (`table_jump`, the jump table holding). So the run lands at the start of the
arm the selector picks (`Pick`, `pick_of`); a `match`'s arms' check, arm by arm, is `ArmChk`
(`armsOk_spec`), and its transfer is `MatchWalk.lean`'s. A dispatch jumps into the callee of the slot
as a call does, all from its check (`dispatch_ok`, `DispatchObl`).
-/
namespace LeanVM.Guest.Local

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Exec LeanVM.Guest.Core LeanVM.Guest.Check

public section

variable {κ : ℕ} {L : MemoryImage κ} {fp : K}

/-- The position of arm `e` of the arms `bs` starting at `a`. -/
@[expose] def armPos (a : ℕ) (bs : List (List Stmt)) (e : ℕ) : ℕ := a + sizeA (bs.take e)

/-- **The arm the selector picks**: the run at arm `e`'s start, the selector `g^(j + e)`. -/
theorem pick_of {σ : Val} {R : Ctx → ℕ → List Stmt → Prop} {t : ℕ} {x : V} :
    ∀ (bs : List (List Stmt)) (j a e : ℕ) (he : e < bs.length), σ x = ofK (addressOfIndex (j + e)) →
      R ⟨armPos a bs e + sizeL bs[e], t, armPos a bs e⟩ (armPos a bs e) bs[e] → Pick σ R t x j a bs
  | [], _, _, _, he, _, _ => absurd he (Nat.not_lt_zero _)
  | b :: bs, j, a, 0, _, hx, hR => .inl ⟨by simpa using hx, by simpa [armPos, sizeA] using hR⟩
  | b :: bs, j, a, e + 1, he, hx, hR => .inr (pick_of bs (j + 1) (a + sizeL b) e (by simpa using he)
      (by rw [show j + 1 + e = j + (e + 1) by omega]; exact hx)
      (by
        have : armPos a (b :: bs) (e + 1) = armPos (a + sizeL b) bs e := by
          simp only [armPos, List.take_succ_cons, sizeA]; omega
        simpa [this] using hR))

/-- Statement `j` of arm `k` is at its position, in the arm's context. -/
theorem atA_take {t : ℕ} : ∀ (bs : List (List Stmt)) (a k j : ℕ) (hk : k < bs.length) (hj : j < bs[k].length),
    AtA t a bs (armPos a bs k + sizeL (bs[k].take j)) bs[k][j] ⟨armPos a bs k + sizeL bs[k], t, armPos a bs k⟩
  | b :: bs, a, 0, j, _, hj => by
    simpa [armPos, sizeA] using AtA.here (bs := bs) (atL_take b ⟨a + sizeL b, t, a⟩ a j hj)
  | b :: bs, a, k + 1, j, hk, hj => by
    have := atA_take (t := t) bs (a + sizeL b) k j (by simpa using hk) (by simpa using hj)
    have hp : armPos a (b :: bs) (k + 1) = armPos (a + sizeL b) bs k := by
      simp only [armPos, List.take_succ_cons, sizeA]; omega
    rw [hp]
    simpa using AtA.next (b := b) this

/-- An arm context of a branch from `a` lies in its arms. -/
theorem armCtxs_bound {t : ℕ} : ∀ {a : ℕ} {bs : List (List Stmt)}, ∀ c ∈ armCtxs t a bs,
    a ≤ c.a ∧ c.a ≤ c.e ∧ c.e ≤ a + sizeA bs
  | _, [], _, h => nomatch h
  | a, b :: bs, c, h => by
    rcases List.mem_cons.mp h with rfl | h
    · simp only [sizeA]; omega
    · have := armCtxs_bound c h; simp only [sizeA]; omega

theorem sizeA_take_le : ∀ (bs : List (List Stmt)) (k : ℕ), sizeA (bs.take k) ≤ sizeA bs
  | [], _ => by simp [sizeA]
  | _ :: _, 0 => by simp [sizeA]
  | b :: bs, k + 1 => by simp only [List.take_succ_cons, sizeA]; have := sizeA_take_le bs k; omega

/-- A position in the arms before arm `k` is in a context ending by arm `k`'s start. -/
theorem atA_le : ∀ {t a : ℕ} {bs : List (List Stmt)} {q : ℕ} {s : Stmt} {c : Ctx}, AtA t a bs q s c →
    ∀ k, q < armPos a bs k → c.e ≤ armPos a bs k
  | _, _, _ :: _, _, _, _, .here h, k, hk => by
    have := atL_range h
    cases k with
    | zero => simp [armPos, sizeA] at hk; omega
    | succ k =>
      simp only [armPos, List.take_succ_cons, sizeA] at hk ⊢
      rcases atL_ctx h with rfl | h'
      · dsimp only; omega
      · omega
  | _, _, b :: _, _, _, _, .next h, k, hk => by
    have := atA_range h
    cases k with
    | zero => simp [armPos, sizeA] at hk; omega
    | succ k =>
      have := atA_le h k (by simp only [armPos, List.take_succ_cons, sizeA] at hk ⊢; omega)
      simp only [armPos, List.take_succ_cons, sizeA] at this ⊢
      omega

variable {D : LCert} {code : List OffsetInstruction} {entry Kb : ℕ} {P : Spots} {G : Glob} {C : Cert}

/-! ## What a `match`'s arms' check says -/

/-- Arm `k` of a branch from its first arm's block `a`: the block after arm `k - 1`'s subtree. -/
@[expose] noncomputable def LCert.armBlk (D : LCert) (a : ℕ) : ℕ → ℕ
  | 0 => a
  | k + 1 => D.armBlk (D.lay.blk a).hi k

/-- Where the first `k` arms of a branch from block `a` at offset `o` end, contiguous: arm `k`'s
start. -/
@[expose] noncomputable def LCert.armsEnd (D : LCert) (a o : ℕ) : ℕ → ℕ
  | 0 => o
  | k + 1 => D.armsEnd (D.lay.blk a).hi (D.lay.blk a).ce k

/-- **What `armsOk` says of an arm**, block `b`, arm `e` of the table at `base`, at position `p`,
from offset `o`: a block of the `match` at `q` (parent the walk's block, branch `q`), its context
the arm's, starting at `o`, its table slot its start; its exit a chain jump into the next `match`
(record `nx`) when the arms are chained (`J = done`), else its join `J`, reached by a return, a
fall-through or a jump; an arm without statements leaving from its start; one that may return only
when `last`. -/
structure ArmChk (D : LCert) (G : Glob) (C : Cert) (st : LCert.St) (q base J : ℕ) (last : Bool) (nx b e p o : ℕ)
    (arm : List Stmt) : Prop where
  blk : b < D.lay.nb
  par : (D.lay.blk b).par = st.b
  br : (D.lay.blk b).br = q
  sa : (D.lay.blk b).sa = p
  se : (D.lay.blk b).se = p + sizeL arm
  cs : (D.lay.blk b).cs = o
  slot : LCert.slotIs G (base + e) (D.entry + o) = true
  chain : J = done → xDl (D.ext b) ≤ xXt (D.ext b) ∧ ∃ i, D.chainOk G C st q nx b (xXt (D.ext b)) (xJn (D.ext b)) (D.lay.blk b).ce i = true
  join : J ≠ done → xJn (D.ext b) = J ∧ (xXt (D.ext b) = done ∨ xXt (D.ext b) = (D.lay.blk b).ce ∧ (D.lay.blk b).ce = J ∨
    xXt (D.ext b) + 1 = (D.lay.blk b).ce ∧ ∃ n0 n1 n2, D.goesN (xXt (D.ext b)) b J n0 n1 n2 = true)
  empty : arm = [] → D.exitAt (xXt (D.ext b)) (D.lay.blk b).cs = true
  ne : arm ≠ [] → (D.lay.blk b).sa < (D.lay.blk b).se
  mr : xMr (D.ext b) = 1 → last = true

/-- `slotIs`: the jump table's slot `k` holds `pc`. -/
theorem slotIs_spec {G : Glob} {k pc : ℕ} (h : LCert.slotIs G k pc = true) : G.jt.get k = some pc := by
  unfold LCert.slotIs at h
  cases hg : G.jt.get k with
  | none => rw [hg] at h; exact absurd h Bool.false_ne_true
  | some x => rw [hg] at h; exact congrArg some (Nat.eq_of_beq_eq_true h)

/-- **What `armsOk` says**: each arm's `ArmChk`, the arms contiguous from `o`, ending at the join or,
chained, where the next `match`'s arms start. -/
theorem armsOk_spec {st : LCert.St} {q base J : ℕ} {last : Bool} {nx : ℕ} :
    ∀ (arms : List (List Stmt)) (a e p o i : ℕ), D.armsOk G C st q base J last nx a e p o i arms = true →
      (∀ k (hk : k < arms.length), ArmChk D G C st q base J last nx (D.armBlk a k) (e + k) (armPos p arms k)
        (D.armsEnd a o k) arms[k]) ∧
      (J = done → D.armsEnd a o arms.length = (D.lay.blk (sArm0 nx)).cs) ∧ (J ≠ done → D.armsEnd a o arms.length = J)
  | [], a, e, p, o, i, h => by
    simp only [LCert.armsOk] at h
    refine ⟨fun k hk ↦ absurd hk (Nat.not_lt_zero _), fun hJ ↦ ?_, fun hJ ↦ ?_⟩
    · rw [Layout.beq_t hJ, Bool.cond_true, Nat.beq_eq] at h; exact h
    · rw [Layout.beq_f hJ, Bool.cond_false, Nat.beq_eq] at h; exact h
  | arm :: rest, a, e, p, o, i, h => by
    simp only [LCert.armsOk, seqN_eq, Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hnb, hpar⟩, hbr⟩, hsa⟩, hse⟩, hcs⟩, hslot⟩, hex⟩, hemp⟩, hmr⟩, hrest⟩ := h
    have ih := armsOk_spec rest _ _ _ _ _ hrest
    refine ⟨fun k hk ↦ ?_, ih.2.1, ih.2.2⟩
    cases k with
    | succ k =>
      have := ih.1 k (by simpa using hk)
      rw [show e + 1 + k = e + (k + 1) by omega] at this
      have hp : armPos p (arm :: rest) (k + 1) = armPos (p + sizeL arm) rest k := by
        simp only [armPos, List.take_succ_cons, sizeA]; omega
      rw [hp, ← hse]
      exact this
    | zero =>
      show ArmChk D G C st q base J last nx a (e + 0) (armPos p (arm :: rest) 0) o arm
      refine ⟨hnb, hpar, hbr, by simpa [armPos, sizeA] using hsa, by simpa [armPos, sizeA] using hse, hcs,
        by simpa using hslot, fun hJ ↦ ?_, fun hJ ↦ ?_, fun h0 ↦ ?_, fun h0 ↦ ?_, fun h1 ↦ ?_⟩
      · rw [Layout.beq_t hJ, Bool.cond_true, Bool.and_eq_true, Nat.ble_eq] at hex; exact ⟨hex.1, i, hex.2⟩
      · rw [Layout.beq_f hJ, Bool.cond_false] at hex
        simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq] at hex
        obtain ⟨hjn, (hx | hx) | ⟨hx, hg⟩⟩ := hex
        · exact ⟨hjn, .inl hx⟩
        · exact ⟨hjn, .inr (.inl hx)⟩
        · exact ⟨hjn, .inr (.inr ⟨hx, _, _, _, hg⟩)⟩
      · subst h0
        simpa using hemp
      · rw [show arm.isEmpty = false from by simpa using h0, Bool.cond_false, Nat.blt_eq] at hemp
        exact hemp
      · rw [Layout.beq_t h1, Bool.cond_true] at hmr; exact hmr

/-- **What the walk gives a dispatch's transfer**, at position `q` of context `c` in segment `i`:
its check in a state of the block, at cut `i`, the bounds it keeps after earlier calls; and the
block's run ahead from where it resumes. -/
@[expose] def DispatchObl (D : LCert) (P : Spots) (G : Glob) (C : Cert) (i : ℕ) (c : Ctx) (q : ℕ) (v : V)
    (fs : List String) (args rets : List V) (rest : List Stmt) : Prop :=
  ∃ st lo, D.Good st ∧ st.c = c ∧ st.b = sBlk (D.recAt q) ∧ st.ci = i ∧
    D.ctlOk G C st q (D.recAt q) (.dispatch v fs args rets) = some lo ∧ D.PbFrom G C P.body q st.pb ∧
    Ahead D P i (sBlk (D.recAt q)) (q + 1) rest lo

/-- **A dispatch's callees** (`dispatchOk` from arm `e0`): each arm's slot holds the entry of the
callee the side list names, the call meeting its contract when the selector picks the arm. -/
theorem dispatchOk_spec {st : LCert.St} {p : ℕ} {B : Book} {ψ : Trie Sym} {base i q : ℕ} {v : V} {args : List V}
    {nrets : ℕ} : ∀ (fs : List String) (e0 : ℕ), D.dispatchOk G C st p B ψ base i q v args nrets e0 fs = true →
    ∀ k (hk : k < fs.length), ∃ pc, G.jt.get (base + (e0 + k)) = some pc ∧
      D.calleeOk G C st p B ψ (fun _ _ ↦ false) (some (D.cellAt v, e0 + k)) (D.sideAt (i + (e0 + k))) pc fs[k] q args
        nrets = true ∧ ((G.restrict C.callees).sig (D.sideAt (i + (e0 + k)))).post.isEmpty = true
  | [], _, _, k, hk => absurd hk (Nat.not_lt_zero _)
  | f :: fs, e0, h, k, hk => by
    simp only [LCert.dispatchOk, seqN_eq, Bool.and_eq_true] at h
    cases k with
    | zero =>
      obtain ⟨pc, hpc, hg⟩ := option_rec_some h.1
      rw [Bool.and_eq_true] at hg
      exact ⟨pc, hpc, hg.1, hg.2⟩
    | succ k =>
      rw [show e0 + (k + 1) = e0 + 1 + k by omega]
      exact dispatchOk_spec fs (e0 + 1) h.2 k (by simpa using hk)

/-- **A table jump's target**: a cell `t` the jump table at `base` was read into by the selector
`fp[s] = g^e` (`tableBase_sound`) holds slot `base + e`. -/
theorem table_jump (hjt : JTHolds G L) {s base t e a : ℕ}
    (h : ∃ pv, L.read (fp * addressOfIndex s) = some pv ∧ IsInK pv ∧
      ∃ v, L.read (fp * addressOfIndex t) = some v ∧ L.read (pv.limb 0 * addressOfIndex base) = some v)
    (hs : CellIs L fp s (.gp e)) (hslot : G.jt.get (base + e) = some a) : CellIs L fp t (.gp a) := by
  obtain ⟨pv, hp, -, v, ht, hv⟩ := h
  unfold CellIs at hs ⊢
  obtain rfl := Option.some.inj (hp.symm.trans hs)
  have := hjt _ _ hslot
  rw [Sym.val, limb_ofK0, addressOfIndex, addressOfIndex, ← pow_add, Nat.add_comm, ← addressOfIndex] at hv
  rw [ht, Sym.val]
  exact congrArg some (Option.some.inj (hv.symm.trans this))

/-- **A dispatch's transfer**: the run goes straight to its anchor, through the table into the
callee its selector picks (bounded by the arms' number), back at `x + 1`, past the loads of the
returned words to where it resumes, and on; the callee's postcondition is the call relation of the
arm's name. -/
theorem dispatch_ok (B : Base D code L fp entry C.facts) (hκ : κ ≤ 32) {i : ℕ} {Prog : Program}
    {cert : String → Cert} {A : String → K → List E → List E → Prop} (CE : SegEnv G L fp C i Kb Prog cert A)
    (hinj : CtxInj D) (hcells : ∀ v : V, D.cellAt v = C.locs.getD v.idx 0) {kret : List E → Prop}
    {e q : ℕ} {c : Ctx} {rest : List Stmt} {v : V} {fs : List String} {args rets : List V}
    (hat : AtL (bodyCtx P.body) 0 P.body q (.dispatch v fs args rets) c)
    (hk7 : sKind (D.recAt q) ≠ 7)
    (hob : DispatchObl D P G C i c q v fs args rets rest) :
    StmtOk (RL Prog L cert A) L.read (valG L fp C) kret (RunR D code P L fp entry Kb G C i)
      (FinR D code P L fp entry i) c e q rest (.dispatch v fs args rets) := by
  intro ⟨b, o, k, hb, hcb, hS, hkb, hk, hstop, hpo⟩
  obtain ⟨st, lo, hg, hsc, hsb, hci, hok, hpb, hA⟩ := hob
  obtain rfl := blk_eq hinj hg hat hsc hb hcb
  have hstop' := stop_ctl (fun _ ↦ Stmt.noConfusion) hk7 hstop
  obtain ⟨k', hk', hSx, hkx⟩ := B.straight hstop'.1 hstop'.2 hS hk
  set y := D.recAt q
  set x := sAnchor y with hxdef
  simp only [LCert.ctlOk, seqN_eq] at hok
  split at hok
  case h_2 => cases hok
  rename_i oc t q' hjx
  obtain ⟨lo', hld, hok⟩ := bindO_eq_some hok
  obtain ⟨⟨Bk, ψ⟩, hfx, hok⟩ := bindO_eq_some hok
  obtain ⟨base, hbase, hok⟩ := bindO_eq_some hok
  obtain ⟨hok, hlo⟩ := okThen_some hok
  simp only [Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨⟨-, hstr⟩, -⟩, hnz⟩, hfr⟩, hbd⟩, hdo⟩ := hok
  subst hlo
  have hxn := anchorJump_lt hjx
  obtain ⟨hw, -⟩ := anchorJump_spec B.lanes (B.lanes.1 ▸ hxn) hjx
  obtain ⟨e0, hc⟩ := nonzeroBy_cellIs B.lay B.lanes B.pows B.env B.fpOne B.nodes hxn hSx.1 hnz
  obtain ⟨pv, hq, hpK, hret⟩ := dispFrameOk_spec B hxn hSx.1 hfr
  obtain ⟨hB, hψ⟩ := factsAt_holds B.lay B.lanes B.pows B.env B.fpOne B.nodes hκ B.entry hxn hSx.1 hfx
  have hbnd : BndHolds L fp (LCert.bndAt C st q) := CE.pre.append (posts_pb hpo hpb)
  rw [hci] at hbd
  obtain ⟨a, ha, hsel⟩ := boundOk_sound B.pows hψ CE.memIf hB hbnd hbd
  have hsel' : CellIs L fp (D.cellAt v) (.gp a) := hsel
  obtain ⟨pc, hslot, hco, -⟩ := dispatchOk_spec fs 0 hdo a ha
  rw [Nat.zero_add] at hslot hco
  set j := D.sideAt (sC y + rets.length + a)
  unfold LCert.calleeOk at hco
  rw [Bool.and_eq_true, Bool.and_eq_true, Nat.beq_eq, hci] at hco
  obtain ⟨⟨hgood, hentry⟩, hco⟩ := hco
  obtain ⟨hPre, hname, hna, hnr, hargs, -, -⟩ := pre_of_callOk CE B.pows hB hψ hbnd (fun _ _ h ↦ by simp at h)
    (fun c' e' h ↦ by
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      simp only [wd, hsel, Option.getD_some]) hgood hco hq hpK
  have hd : CellIs L fp t (.gp ((G.restrict C.callees).sig j).entry) := by
    rw [hentry]; exact table_jump CE.jt (tableBase_sound hB hbase) hsel' hslot
  obtain ⟨k2, hk2, hO, hPost, hs2⟩ :=
    call_step B.fetch hw hc (gp_ne_zero e0 fp) hd hq hret hPre (CE.restrict _) (by omega) hkx
  obtain ⟨hle, hst2⟩ := straight_spec B.spine hstr
  obtain ⟨k3, hk3, hS3, hs3, hh3⟩ := seen_straight_holds B.lay B.lanes B.pows B.env B.fpOne B.nodes B.fetch hle hst2
    (hSx.hop B.lay hO (hop_succ x)) (by rw [← Nat.add_assoc]; exact hs2)
  obtain ⟨-, hls⟩ := loadsTo_spec hld
  refine ⟨?_, ahead_go B hb hcb hS3 (by omega) hs3 (hsb ▸ hA) (posts_succ hpo hat fun _ _ _ ↦ Stmt.noConfusion)⟩
  have hσ := val_eq_valG (L := L) (fp := fp) hcells
  have hrets : (rets.map D.cellAt).map (wd L fp) = frameWords L (pv.limb 0) (2 + args.length) rets.length := by
    have := words_eq (L := L) (fp := fp) (cs := rets.map D.cellAt) (fp' := pv.limb 0) (o := 2 + args.length)
      fun j hj ↦ by
        rw [List.length_map] at hj
        obtain ⟨h1, h2, h3, hins⟩ := hls j hj
        have := hh3 _ (by omega) h3 _ (hins ▸ lane_code B.lanes (B.lanes.1 ▸ h2))
        rw [List.getElem_map]
        simpa using deref_word this hq
    rwa [List.length_map] at this
  rw [List.length_map] at hna hargs
  refine ⟨a, ha, ?_, ?_⟩
  · rw [← hσ]
    simp only [wd, hsel, Option.getD_some]
  · have e1 : args.map (valG L fp C) = frameWords L (pv.limb 0) 2 ((G.restrict C.callees).sig j).nargs := by
      rw [← hσ, ← hna, ← hargs, List.map_map]; rfl
    have e2 : rets.map (valG L fp C) =
        frameWords L (pv.limb 0) (2 + ((G.restrict C.callees).sig j).nargs) ((G.restrict C.callees).sig j).nret := by
      rw [← hσ, ← hna, ← hnr, ← hrets, List.map_map]; rfl
    rw [e1, e2, hname]
    exact hPost.rl

end

end LeanVM.Guest.Local
