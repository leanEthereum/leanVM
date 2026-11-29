/-
  Aggregation.Guest.Local.FnSound

  A function's run from its local check: each statement's transfer from its check and what the
  check does not test yet, and the walk of the body's segments on the machine's run.
-/

module

public import Aggregation.Guest.Local.MatchWalk
public import Aggregation.Guest.Local.Pass
public import Aggregation.Guest.Local.Ahead

/-!
# A function's run

Each statement's transfer (`stmtOk_of`) comes from its position's check (`LCert.Chk`) and `Obl`:
an atom's witnesses before its block's limit, an `ite`'s `IteObl`, a `ret`'s limit and post bounds,
a `match`'s `MatchObl`, a call's `CallObl`, a dispatch's `DispatchObl` and a conditional call's
`CallIfObl`. The walk gives them (`obl_of`, with the offsets of `LCert.spots`).
`localOk_run` assembles the transfers through `localOk_run_of` into `Check.checkWins_run`'s
conclusion, from what the function's local check gives (`LocalPass`), `Check.checkWins_run`'s
hypotheses, the run ahead at the body's start and at each cut from the walk (`start_ahead`,
`hand_ahead`), or, at a cut at a chained `match`, at a chain jump into it.
-/

namespace LeanVM.Guest.Local

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Exec LeanVM.Guest.Core LeanVM.Guest.Check

public section

variable {κ : ℕ} {L : MemoryImage κ} {fp : K} {D : LCert} {code : List OffsetInstruction} {entry Kb : ℕ}
  {P : Spots} {C : Cert} {G : Glob} {Prog : Program} {cert : FnId → Cert}
  {A : FnId → K → List E → List E → Prop}

/-- **What a statement's transfer needs beyond its check**, at position `q` of segment `i`: an
atom's witnesses before its block's atom limit, at most the block's landing; an `ite`'s
`IteObl`; a `ret`'s `RetObl`; a `match`'s `MatchObl`, a call's `CallObl`, a dispatch's
`DispatchObl` and a conditional call's `CallIfObl`. -/
def Obl (D : LCert) (P : Spots) (G : Glob) (C : Cert) (i : ℕ) (c : Ctx) (_ q : ℕ)
    (rest : List Stmt) : Stmt → Prop
  | .atom a =>
    D.atomOk C.facts (AtomRec.ofNat (D.recAt q)) (D.lay.blk (AtomRec.ofNat (D.recAt q)).blk).cs
        (P.al i (AtomRec.ofNat (D.recAt q)).blk) a = true ∧
      P.al i (AtomRec.ofNat (D.recAt q)).blk ≤ P.land i (AtomRec.ofNat (D.recAt q)).blk
  | .ite _ z n => IteObl D P i c q z n rest
  | .ret vs => RetObl D P G C i c q vs
  | .match_ v arms => MatchObl D P G C i c q v arms rest
  | .call f args rets => CallObl D P G C i c q f args rets rest
  | .dispatch v fs args rets => DispatchObl D P G C i c q v fs args rets rest
  | .callIf v f args => CallIfObl D P G C i c q v f args rest

/-- **A statement's transfer** from its check and `Obl`, the callees' contracts and the jump table
given. -/
theorem stmtOk_of (B : Base D code L fp entry C.facts) (hκ : κ ≤ 32) {i : ℕ}
    (SE : SegEnv G L fp C i Kb Prog cert A) (hinj : CtxInj D)
    (hcells : ∀ v : V, D.cellAt v = C.locs.getD v.idx 0) {nargs : ℕ} {main : Bool}
    (hhdr : D.nargs = nargs ∧ D.nret = C.nret ∧ D.main = main) {e q : ℕ} {c : Ctx} {rest : List Stmt}
    {s : Stmt} (hO : Obl D P G C i c e q rest s)
    (hat : AtL (bodyCtx P.body) 0 P.body q s c)
    (hnext : ∀ s' rest', rest = s' :: rest' → AtL (bodyCtx P.body) 0 P.body (q + size s) s' c)
    (hchk : D.Chk G C q c s) :
    StmtOk (RL Prog L cert A) L.read (valG L fp C) (RetW L fp C nargs main Kb) (RunR D code P L fp entry Kb G C i)
      (FinR D code P L fp entry i) c e q rest s := by
  have hk7 := chk_ne_chained hchk
  cases s with
  | atom a => exact atom_ok B hinj hcells hat hchk hO.1 hO.2
  | ite v z n => exact ite_ok B hinj hcells hat (hk7 (by simp) (by simp)) hchk hO
  | ret vs => exact ret_ok B hκ SE hinj hcells hhdr hat (hk7 (by simp) (by simp)) hO
  | match_ => exact match_ok B hκ SE hinj hcells hat hO
  | call => exact call_ok B hκ SE hinj hcells hat (hk7 (by simp) (by simp)) hO
  | dispatch => exact dispatch_ok B hκ SE hinj hcells hat (hk7 (by simp) (by simp)) hO
  | callIf => exact callIf_ok B hκ SE hinj hcells hhdr hat (hk7 (by simp) (by simp)) hnext hO

section Fn

variable {f : CompiledFunction} {cf : Fn}

/-- **The code is shorter than `done`**: it fits in the guest program, of `2^19` words. -/
theorem n_lt_done_of_fetch {entry : ℕ} (hD : D.LanesSpec f.code) (hf : Fetches guestProgram entry f.code) :
    D.lay.n < done := by
  rcases Nat.eq_zero_or_pos D.lay.n with h0 | h0
  · rw [h0]; unfold done; norm_num
  have hc : D.lay.n - 1 < f.code.length := by rw [← hD.1]; omega
  have := (hf _ _ (List.getElem?_eq_getElem hc)).2
  have h19 : guestProgram.logSize = 19 := rfl
  rw [h19] at this
  unfold done
  norm_num at this ⊢
  omega

/-- **A statement's `Obl` from the walk**, at position `q` of
segment `i`, the statements after it in its block `rest`, ending at the block's end or the
segment's. -/
theorem obl_of (hP : LocalPass D G f cf C) (hnd : D.lay.n < done) {i : ℕ} (MF : MatchFacts D cf.body)
    (hi : i ≤ C.cuts.length) {c : Ctx} {e q : ℕ} {rest : List Stmt} {s : Stmt}
    (hat : AtL (bodyCtx cf.body) 0 cf.body q s c) (hrest : RestAt cf.body c (q + size s) rest)
    (hend : (0 < c.a ∧ q + size s + sizeL rest = c.e) ∨
      (c = bodyCtx cf.body ∧ q + size s + sizeL rest = segEnd cf.body (fun i ↦ (C.cutAt i).start) C.cuts.length i))
    (hlo : sizeL (cf.body.take (C.cutAt i).start) ≤ q)
    (hhi : i < C.cuts.length → q < sizeL (cf.body.take (C.cutAt (i + 1)).start)) :
    Obl D (D.spots cf.body) G C i c e q rest s := by
  obtain ⟨st, lo, hg, hsc, -, hcr, hci, hs, hn, htn, hpb⟩ := hP.walks _ _ _ hat
  have hci' : st.ci = i := ci_eq hP hcr hci hi hlo hhi
  have hq := at_in hat
  have hc0 : st.b = 0 ↔ c = bodyCtx cf.body := by
    constructor
    · intro h; rw [← hsc, ← hg.ctx, h, hP.root.2]; rfl
    · intro h
      exact blk_unique hP hg.blk (Layout.nb_pos hP.lay) (hg.ctx.trans hsc) (h ▸ hP.root.2) hq.1 hq.2
  have hseg : st.b = 0 → q + size s + sizeL rest = segEnd cf.body (fun i ↦ (C.cutAt i).start) C.cuts.length i :=
    fun h ↦ by
      rcases hend with ⟨ha, -⟩ | ⟨-, he⟩
      · have := hc0.mp h; rw [this] at ha; exact absurd ha (lt_irrefl 0)
      · exact he
  have harm : st.b ≠ 0 → q + size s + sizeL rest = c.e := fun h ↦ by
    rcases hend with ⟨-, he⟩ | ⟨hc, -⟩
    · exact he
    · exact absurd (hc0.mpr hc) h
  have hext : ∀ b, b < D.lay.nb → xDl (D.ext b) ≤ (D.lay.blk b).ce := fun b hb ↦
    Nat.ble_eq.mp (Layout.allBelow_iff.mp hP.ext b hb)
  have hatb : AtL (bodyCtx cf.body) 0 cf.body q s (D.lay.blk st.b).ctx := by rw [hg.ctx, hsc]; exact hat
  cases s with
  | atom a =>
    obtain ⟨hb, hok, -, -, -⟩ := hs
    rw [hg.cs, lim_eq hP hg hcr hi hlo hhi, hb] at hok
    refine ⟨hok, ?_⟩
    rw [← hb]
    by_cases h0 : st.b = 0
    · rw [h0]; exact al_le_land i
    · simp only [Spots.land, LCert.spots, h0, ↓reduceIte]
      exact arm_join hP MF hg.blk h0 hatb
  | ite v z n =>
    exact iteObl_of hP hnd MF hat hrest (fun h ↦ hseg (hs.1.trans h)) (fun h ↦ harm (by rw [hs.1]; exact h))
      (ite_clear hP MF.mr hat)
  | ret vs =>
    refine ⟨st, lo, hg, hsc, hs.1, hci', hs.2.1, hpb, ?_⟩
    by_cases h0 : sBlk (D.recAt q) = 0
    · exact .inl h0
    · right
      simp only [LCert.spots, h0, ↓reduceIte]
      rw [← hs.1]
      exact hext _ hg.blk
  | match_ v arms =>
    exact matchObl_of hP hnd hi hat hrest (fun h ↦ hseg (hs.1.trans h)) (fun h ↦ harm (by rw [hs.1]; exact h)) hlo hhi
  | call f args rets =>
    obtain ⟨hl, hln⟩ := call_resume hP hs.2.1
    refine ⟨st, lo, hg, hsc, hs.1, hci', hs.2.1, hpb, ?_⟩
    rw [← hs.1]
    exact call_after hP hnd MF hat rfl (fun _ ↦ Stmt.noConfusion) hg hsc hln hn hl hrest hseg harm
  | dispatch v fs args rets =>
    obtain ⟨hl, hln⟩ := dispatch_resume hP hs.2.1
    refine ⟨st, lo, hg, hsc, hs.1, hci', hs.2.1, hpb, ?_⟩
    rw [← hs.1]
    exact call_after hP hnd MF hat rfl (fun _ ↦ Stmt.noConfusion) hg hsc hln hn hl hrest hseg harm
  | callIf v f args =>
    have hlo := ctlOk_callIf_lo hs.2.1
    subst hlo
    obtain ⟨hl, hln⟩ := callIf_resume hs.2.1
    have h3 : Ahead D (D.spots cf.body) i (sBlk (D.recAt q)) (q + 1) rest (sAnchor (D.recAt q) + 1) := by
      rw [← hs.1]
      refine call_after hP hnd MF hat rfl (fun _ ↦ Stmt.noConfusion) hg hsc hln hn ?_ hrest hseg harm
      unfold LCert.lastOk
      by_cases he : q + 1 = st.c.e
      · exact hl he
      · rw [Layout.beq_f he, Bool.cond_false]
    refine ⟨st, hg, hsc, hs.1, hci', hs.2.1, hpb, h3, fun h6 ↦ ?_⟩
    -- a tail call's `ret []` is in its segment: no cut there
    obtain ⟨hq2, -, hcut⟩ := ctlOk_tail hs.2.1 h6
    have hne : rest ≠ [] := by
      rintro rfl
      simp only [size, sizeL, Nat.add_zero] at hseg harm
      by_cases hb : st.b = 0
      · have hE := hseg hb
        have hc := hc0.mp hb
        unfold segEnd at hE
        split_ifs at hE with him
        · obtain ⟨hlen, -, -, hpos⟩ := cutsOk_spec hP.cuts
          have hk : i < D.cuts.length := by omega
          rw [hcr, cuts_after hP hi hlo hhi, List.head?_drop, List.getElem?_eq_getElem hk] at hcut
          exact hcut _ rfl (by rw [hpos i hk, hE])
        · rw [hsc, hc] at hq2; simp only [bodyCtx] at hq2; omega
      · have := harm hb; rw [hsc] at hq2; omega
    obtain ⟨s', rest', rfl⟩ := List.exists_cons_of_ne_nil hne
    rcases htn v f args rfl h6 s' c hrest.head with rfl | ⟨h1, h7⟩
    swap
    · -- a chained `match` is checked with the run nowhere, but the walk enters it past the anchor
      exfalso
      have hat1 : AtL (bodyCtx cf.body) 0 cf.body (q + 1) s' c := hrest.head
      obtain ⟨st2, lo2, hg2, hc2, hX2, -, -, hs2, -⟩ := hP.walks _ _ _ hat1
      have hr : rFr (D.recAt (q + 1)) = sAnchor (D.recAt q) + 1 :=
        enterOk_same hP hg.blk (hg.ctx.trans hsc) (at_in hat1).1 (at_in hat1).2 (hn s' c hat1)
      rw [hr] at hX2
      have hle := (crossed_spec hP hX2).2.2 hln
      cases s' with
      | atom a => rw [hs2.2.2.2.2] at h1; exact absurd h1 (by decide)
      | match_ v' arms' =>
        have := ctlOk_chained_lo hs2.2.1 h7
        unfold done at hnd this; omega
      | _ => have := hs2.2.2.2; rw [h7] at this; simp [LCert.kindOk] at this
    refine ⟨⟨rest', rfl⟩, ?_⟩
    rw [← hs.1, ← lim_eq hP hg hcr hi hlo hhi]
    exact (ctlOk_tail hs.2.1 h6).2.1

/-- The run's block of the body's context is the body's. -/
theorem blk_root (hinj : CtxInj D) {n : ℕ} (hn : 0 < n)
    (hroot : RootOk D n) {b : ℕ} (hb : b < D.lay.nb) (hc : (D.lay.blk b).ctx = ⟨n, 0, 0⟩) : b = 0 := by
  refine hinj b 0 hb hroot.1 (hc.trans hroot.2.symm) ?_
  have := congrArg Ctx.a hc
  have := congrArg Ctx.e hc
  simp only [Block.ctx] at *
  omega

/-- **A function's run from its local check**: `Check.checkWins_run`'s conclusion, from what its
local check gives (`LocalPass`) and `Check.checkWins_run`'s hypotheses. -/
theorem localOk_run {main : Bool} {k : ℕ} (hpass : LocalPass D G f cf C)
    (hf : f ∈ Data.functions)
    (hfind : Prog.find? cf.id = some cf) (hpows : C.facts.pows.Ok) (hκ : κ ≤ 32)
    (hfp : C.facts.fpOne = true → fp = 1) (hcert : cert cf.id = C)
    (hC : ∀ j, FunSpecLtReached guestProgram L k (G.sig j).entry (Pre G L j) (Post Prog G L cert A j))
    (hjt : JTHolds G L) (henv : EnvHolds L fp C.facts.entryEnv) (hpre : BndHolds L fp C.pre)
    (hmem : MemPre L fp C.mem) (hsem : SemHolds G L fp C.sem)
    (hknown : ∀ i ≤ C.cuts.length, 0 < i → Stmt.HoldsList (RL Prog L cert A) L.read
      (valG L fp C) (cf.body.take (C.cutAt i).start) True (fun _ ↦ True) → CutKn G L fp C i)
    (hmain : main = C.facts.fpOne) (hsafe : SafeReached guestProgram L k ⟨addressOfIndex f.entryPc, fp⟩) :
    BodyHoldsAt Prog L cert A cf.id fp (frameWords L fp 2 cf.params.length)
        (frameWords L fp (2 + cf.params.length) C.nret) ∧ BndHolds L fp C.post ∧
      (main = false → ∃ k' < k, ∃ r, retRegs L fp = some r ∧ SafeReached guestProgram L k' r) ∧
      InMem κ fp ∧ cf.params.map (valG L fp C) = frameWords L fp 2 cf.params.length ∧
      Stmt.HoldsList (RL Prog L cert A) L.read (valG L fp C) cf.body False
        (fun rs ↦ rs = frameWords L fp (2 + cf.params.length) C.nret) := by
  set P := D.spots cf.body
  have hhdr := hpass.header
  simp only [LCert.headerOk, Bool.and_eq_true, Nat.beq_eq, beq_iff_eq] at hhdr
  obtain ⟨⟨⟨⟨⟨hent, hna⟩, hnr⟩, hm⟩, hpar⟩, hends⟩ := hhdr
  have hroot := hpass.root
  have B : Base D f.code L fp f.entryPc C.facts :=
    ⟨hpass.lay, hpass.lanes, guest_fetches hf, hent, hpows, henv, hfp, hpass.nodes, congrArg Ctx.a hroot.2,
      hpass.spine⟩
  have hnd := n_lt_done_of_fetch hpass.lanes B.fetch
  have h3 : D.nargs = cf.params.length ∧ D.nret = C.nret ∧ D.main = main := ⟨hna, hnr, hm.trans hmain.symm⟩
  have hn : 0 < sizeL cf.body := by
    cases h : cf.body with
    | nil => rw [h] at hends; exact absurd hends (by decide)
    | cons s ss => simp only [sizeL]; have := size_pos s; omega
  have root0 : ∀ {b}, b < D.lay.nb → (D.lay.blk b).ctx = bodyCtx P.body → b = 0 :=
    fun hb hc ↦ blk_root hpass.inj hn hroot hb hc
  refine localOk_run_of (G := G) (R := fun i ↦ RunR D f.code P L fp f.entryPc k G C i)
    (Fin := fun i ↦ FinR D f.code P L fp f.entryPc i) hfind hκ hfp hcert hsem hknown hmain
    (fun j hj ↦ ?_) (fun i hi ↦ ((cutsOk_spec hpass.cuts).2.1 i hi).le) (fun i hi hkn ↦ ?_) (fun i hi hkn hR ↦ ?_)
    (fun hR ↦ ?_) ?_
  · have := LCert.runFrom_spec hpar j hj
    rw [← hpass.cells, this]
  · have hE := eachL_of_at (Nat.zero_le _) (e := segEnd cf.body (fun i ↦ (C.cutAt i).start) C.cuts.length i)
        (F := fun c' q rest s ↦ AtL (bodyCtx cf.body) 0 cf.body q s c' ∧
          (∀ s' rest', rest = s' :: rest' → AtL (bodyCtx cf.body) 0 cf.body (q + size s) s' c') ∧
          D.Chk G C q c' s ∧ Obl D P G C i c' 0 q rest s)
        fun q s c' rest h hn h3 ↦
          have seg := fun {q s} ↦ atL_seg (body := cf.body) (st := fun i ↦ (C.cutAt i).start) (m := C.cuts.length)
            (i := i) (q := q) (s := s) (c' := c')
          have hr := atL_range h
          have he := seg_end hpass (i := i)
          ⟨seg h, fun s' rest' hr ↦ by
            subst hr
            have := seg (hn 0 (by simp))
            rwa [List.take_zero, sizeL, Nat.add_zero, List.getElem_cons_zero] at this,
          hpass.chks q s c' (seg h),
          obl_of hpass hnd (hpass.matchFacts hnd) hi (seg h) (fun k hk ↦ seg (hn k hk))
            (h3.imp id fun ⟨e1, e2⟩ ↦ ⟨e1, e2.trans he⟩) hr.1
            (fun him ↦ by simp only [segEnd, him, ↓reduceIte] at he; omega)⟩
    exact allOkL_of_each
      (eachL_imp (fun _ _ _ _ _ h ↦ stmtOk_of B hκ ⟨hC, hjt, hpre, hmem, hkn⟩ hpass.inj hpass.cells h3 h.2.2.2 h.1
        h.2.1 h.2.2.1) hE)
  · obtain ⟨b, o, k', hb, hcb, hS, hkb, hk, hstop, hpo⟩ := hR
    obtain rfl := root0 hb hcb
    by_cases hd : P.cutPos (i + 1) = done
    · -- a cut at a chained `match`: the run at a chain jump into it, its first statement
      unfold Stop at hstop
      simp only [firstCtl, hd, and_self, ↓reduceIte, sizeL, Nat.add_zero] at hstop
      obtain ⟨-, hctl, h7, hch, -⟩ := hstop
      have hR := seg_rest (cf := cf) (C := C) (i + 1)
      cases hseg : segOf cf.body (fun i ↦ (C.cutAt i).start) C.cuts.length (i + 1) with
      | nil => exact absurd hseg (segOf_succ_ne hpass hi)
      | cons s ss =>
        rw [hseg] at hR
        refine ⟨0, o, k', hb, hcb, hS, hkb, hk, stop_of_chain (fun a ha ↦ ?_) h7 hch, hpo⟩
        subst ha
        obtain ⟨st2, lo2, -, -, -, -, -, hs2, -⟩ := hpass.walks _ _ _ hR.head
        have := hs2.2.2.2.2
        omega
    · obtain ⟨ho, -⟩ := stop_nil (.inr hd) hstop
      have : o = P.cutPos (i + 1) := by rw [ho]; simp [Spots.land]
      subst this
      exact ahead_go B hb hcb hS hkb hk (hand_ahead hpass hnd hi hd) hpo
  · obtain ⟨b, o, k', hb, hcb, -, -, -, hstop, -⟩ := hR
    obtain rfl := root0 hb hcb
    have hm := (cutsOk_spec hpass.cuts).1
    have h : C.cuts.length < P.m := by
      unfold Stop at hstop
      simp only [firstCtl] at hstop
      split_ifs at hstop
      exacts [hstop.1, hstop.2 trivial]
    simp only [P, LCert.spots] at h
    omega
  · refine ahead_go B (Layout.nb_pos B.lay) hroot.2 (Seen.root B.lay) le_rfl ?_ (start_ahead hpass hnd)
      fun _ _ _ _ _ _ h ↦ absurd h (Nat.not_lt_zero _)
    simpa using hsafe

end Fn

end

end LeanVM.Guest.Local
