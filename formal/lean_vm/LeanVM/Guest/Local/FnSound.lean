/-
  LeanVM.Guest.Local.FnSound

  A function's run from its local check: each statement's transfer from its check and what the
  check does not test yet, and the walk of the body's segments on the machine's run.
-/

module

public import LeanVM.Guest.Local.MatchSound
public import LeanVM.Guest.Local.Pass

/-!
# A function's run

Each statement's transfer (`stmtOk_of`) comes from its position's check (`LCert.Chk`) and `Obl`,
what the check does not test yet: an atom's witnesses before its block's limit, an `ite`'s
`IteObl`, a `ret`'s limit and post bounds, a `match`'s `MatchObl`, a call's `CallObl`, a
dispatch's `DispatchObl` and a conditional call's `CallIfObl`. `localOk_run` assembles them through
`localOk_run_of` into `Check.checkWins_run`'s conclusion, from what the function's local check
gives (`LocalPass`), `Check.checkWins_run`'s hypotheses, and the remaining assumptions gathered in
`LocalFacts`.
-/

namespace LeanVM.Guest.Local

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Exec LeanVM.Guest.Core LeanVM.Guest.Check

public section

variable {κ : ℕ} {L : MemoryImage κ} {fp : K} {D : LCert} {code : List OffsetInstruction} {entry Kb : ℕ}
  {P : Spots} {C : Cert} {G : Glob} {Prog : Program} {cert : String → Cert}
  {A : String → K → List E → List E → Prop}

/-- **What a statement's transfer needs beyond its check**, at position `q` of segment `i`: an
atom's witnesses before its block's atom limit, at most the block's landing; an `ite`'s
`IteObl`; a `ret`'s atom limit within its block and the post bounds once its anchor is reached;
a `match`'s `MatchObl`, a call's `CallObl`, a dispatch's `DispatchObl` and a conditional call's
`CallIfObl`. -/
def Obl (D : LCert) (code : List OffsetInstruction) (P : Spots) {κ : ℕ} (G : Glob) (L : MemoryImage κ)
    (fp : K) (entry : ℕ) (C : Cert) (main : Bool) (i : ℕ) (c : Ctx) (_ q : ℕ)
    (rest : List Stmt) : Stmt → Prop
  | .atom a =>
    D.atomOk C.facts (AtomRec.ofNat (D.recAt q)) (D.lay.blk (AtomRec.ofNat (D.recAt q)).blk).cs
        (P.al i (AtomRec.ofNat (D.recAt q)).blk) a = true ∧
      P.al i (AtomRec.ofNat (D.recAt q)).blk ≤ P.land i (AtomRec.ofNat (D.recAt q)).blk ∧
      P.al i (AtomRec.ofNat (D.recAt q)).blk ≤ code.length
  | .ite _ z n => IteObl D code P i c q z n rest
  | .ret _ => P.al i (sBlk (D.recAt q)) ≤ (D.lay.blk (sBlk (D.recAt q))).ce ∧
      (PathHolds D.lay (OffHolds L fp entry code) (D.anchorAt q) → BndHolds L fp C.post)
  | .match_ v arms => MatchObl D code P G L fp entry i c q v arms rest
  | .call f args rets => CallObl D code P G L fp entry i q f args rets rest
  | .dispatch v fs args rets => DispatchObl D code P G L fp entry i q v fs args rets rest
  | .callIf _ f args => CallIfObl D code P G L fp entry C main i q f args rest

/-- **A statement's transfer** from its check and `Obl`, the callees' contracts and the jump table
given. -/
theorem stmtOk_of (B : Base D code L fp entry C.facts) (hinj : CtxInj D)
    (hcells : ∀ v : V, D.cellAt v = C.locs.getD v.idx 0) (hjt : JTHolds G L) {nargs : ℕ} {main : Bool}
    (hhdr : D.nargs = nargs ∧ D.nret = C.nret ∧ D.main = main)
    (hC : ∀ j, FunSpecLtReached guestProgram L Kb (G.sig j).entry (Pre G L j) (Post Prog G L cert A j))
    {i e q : ℕ} {c : Ctx} {rest : List Stmt}
    {s : Stmt} (hO : Obl D code P G L fp entry C main i c e q rest s)
    (hat : AtL (bodyCtx P.body) 0 P.body q s c)
    (hnext : ∀ s' rest', rest = s' :: rest' → AtL (bodyCtx P.body) 0 P.body (q + size s) s' c)
    (hchk : D.Chk C.facts q c s) :
    StmtOk (RL Prog L cert A) L.read (valG L fp C) (RetW L fp C nargs main Kb) (RunR D code P L fp entry Kb i)
      (FinR D code P L fp entry i) c e q rest s := by
  cases s with
  | atom a => exact atom_ok B hinj hcells hat hchk hO.1 hO.2.1 hO.2.2
  | ite v z n => exact ite_ok B hinj hcells hat hchk hO
  | ret vs => exact ret_ok B hinj hcells hhdr hat hchk hO.1 hO.2
  | match_ => exact match_ok B hinj hcells hjt hat hchk hO
  | call => exact call_ok B hinj hcells hC hat hchk hO
  | dispatch => exact dispatch_ok B hinj hcells hjt hC hat hchk hO
  | callIf => exact callIf_ok B hinj hcells hC hat hnext hchk hO

theorem atL_appL {c c' : Ctx} {q : ℕ} {s : Stmt} {l2 : List Stmt} :
    ∀ {l1 : List Stmt} {p : ℕ}, AtL c p l1 q s c' → AtL c p (l1 ++ l2) q s c'
  | _ :: _, _, h => by
    cases h with
    | head => exact .head ..
    | inside h => exact .inside h
    | tail h => exact .tail (atL_appL h)

theorem atL_appR {c c' : Ctx} {q : ℕ} {s : Stmt} {l2 : List Stmt} :
    ∀ (l1 : List Stmt) {p : ℕ}, AtL c (p + sizeL l1) l2 q s c' → AtL c p (l1 ++ l2) q s c'
  | [], p, h => by simpa [sizeL] using h
  | s0 :: l1, p, h => by
    have e : p + size s0 + sizeL l1 = p + sizeL (s0 :: l1) := by simp only [sizeL]; omega
    exact .tail (atL_appR l1 (e ▸ h))

/-- A position of a segment is one of the body. -/
theorem atL_seg {body : List Stmt} {st : ℕ → ℕ} {m i q : ℕ} {s : Stmt} {c c' : Ctx}
    (h : AtL c (sizeL (body.take (st i))) (segOf body st m i) q s c') : AtL c 0 body q s c' := by
  have hb : AtL c (0 + sizeL (body.take (st i))) (body.drop (st i)) q s c' := by
    rw [Nat.zero_add]
    unfold segOf at h
    split_ifs at h
    · rw [← List.take_append_drop (st (i + 1) - st i) (body.drop (st i))]; exact atL_appL h
    · exact h
  rw [← List.take_append_drop (st i) body]
  exact atL_appR _ hb

/-- The cut facts of cut `i` (`Check.checkWins_run`'s `hknown`). -/
def CutKn {κ : ℕ} (G : Glob) (L : MemoryImage κ) (fp : K) (C : Cert) (i : ℕ) : Prop :=
  MemKnown L fp (C.cutAt i).known ∧ MemIf L fp (C.cutAt i).knownIf ∧ SemHolds G L fp (C.cutAt i).sems

/-- **What the local soundness proof still assumes** of a function beside `LocalPass` (each a
check to come, then a lemma): contexts naming one block, the run ahead at the body's start and at
each cut, the cuts' starts in order, and each statement's `Obl` once its cut's facts hold. -/
structure LocalFacts (D : LCert) (code : List OffsetInstruction) (P : Spots) {κ : ℕ} (G : Glob)
    (L : MemoryImage κ) (fp : K) (entry : ℕ) (C : Cert) (main : Bool) : Prop where
  inj : CtxInj D
  cuts : P.m = C.cuts.length
  mono : ∀ i < P.m, (C.cutAt i).start ≤ (C.cutAt (i + 1)).start
  start : Ahead D code P 0 0 0 (segOf P.body (fun i ↦ (C.cutAt i).start) P.m 0) 0
  hand : ∀ i < P.m, Ahead D code P (i + 1) 0 (sizeL (P.body.take (C.cutAt (i + 1)).start))
    (segOf P.body (fun i ↦ (C.cutAt i).start) P.m (i + 1)) (P.cutPos (i + 1))
  obl : ∀ i ≤ P.m, CutKn G L fp C i →
    EachL (Obl D code P G L fp entry C main i) (bodyCtx P.body)
      (segEnd P.body (fun i ↦ (C.cutAt i).start) P.m i) (sizeL (P.body.take (C.cutAt i).start))
      (segOf P.body (fun i ↦ (C.cutAt i).start) P.m i)

section Fn

variable {f : CompiledFunction} {cf : Fn}

/-- The run's block of the body's context is the body's. -/
theorem blk_root (hinj : CtxInj D) {n : ℕ} (hn : 0 < n)
    (hroot : RootOk D n) {b : ℕ} (hb : b < D.lay.nb) (hc : (D.lay.blk b).ctx = ⟨n, 0, 0⟩) : b = 0 := by
  refine hinj b 0 hb hroot.1 (hc.trans hroot.2.symm) ?_
  have := congrArg Ctx.a hc
  have := congrArg Ctx.e hc
  simp only [Block.ctx] at *
  omega

/-- **A function's run from its local check**: `Check.checkWins_run`'s conclusion, from what its
local check gives (`LocalPass`), `Check.checkWins_run`'s hypotheses and `LocalFacts`. -/
theorem localOk_run {main : Bool} {k : ℕ} (hpass : LocalPass D f cf C) (hP : P.body = cf.body)
    (LF : LocalFacts D f.code P G L fp f.entryPc C main) (hf : f ∈ Data.functions)
    (hfind : Prog.find? cf.name = some cf) (hpows : C.facts.pows.Ok) (hκ : κ ≤ 32)
    (hfp : C.facts.fpOne = true → fp = 1) (hcert : cert cf.name = C)
    (hC : ∀ j, FunSpecLtReached guestProgram L k (G.sig j).entry (Pre G L j) (Post Prog G L cert A j))
    (hjt : JTHolds G L) (henv : EnvHolds L fp C.facts.entryEnv) (hsem : SemHolds G L fp C.sem)
    (hknown : ∀ i ≤ C.cuts.length, 0 < i → Stmt.HoldsList (RL Prog L cert A) L.read
      (valG L fp C) (cf.body.take (C.cutAt i).start) True (fun _ ↦ True) → CutKn G L fp C i)
    (hmain : main = C.facts.fpOne) (hsafe : SafeReached guestProgram L k ⟨addressOfIndex f.entryPc, fp⟩) :
    BodyHoldsAt Prog L cert A cf.name fp (frameWords L fp 2 cf.params.length)
        (frameWords L fp (2 + cf.params.length) C.nret) ∧ BndHolds L fp C.post ∧
      (main = false → ∃ k' < k, ∃ r, retRegs L fp = some r ∧ SafeReached guestProgram L k' r) ∧
      InMem κ fp ∧ cf.params.map (valG L fp C) = frameWords L fp 2 cf.params.length ∧
      Stmt.HoldsList (RL Prog L cert A) L.read (valG L fp C) cf.body False
        (fun rs ↦ rs = frameWords L fp (2 + cf.params.length) C.nret) := by
  obtain ⟨body, m, cutPos, jn, al⟩ := P
  dsimp only at hP
  subst hP
  have hm : m = C.cuts.length := LF.cuts
  subst hm
  set P : Spots := ⟨cf.body, C.cuts.length, cutPos, jn, al⟩
  have hhdr := hpass.header
  simp only [LCert.headerOk, Bool.and_eq_true, Nat.beq_eq, beq_iff_eq] at hhdr
  obtain ⟨⟨⟨⟨⟨hent, hna⟩, hnr⟩, hm⟩, hpar⟩, hends⟩ := hhdr
  have hroot := hpass.root
  have B : Base D f.code L fp f.entryPc C.facts :=
    ⟨hpass.lay, hpass.lanes, guest_fetches hf, hent, hpows, henv, hfp, hpass.nodes, congrArg Ctx.a hroot.2⟩
  have h3 : D.nargs = cf.params.length ∧ D.nret = C.nret ∧ D.main = main := ⟨hna, hnr, hm.trans hmain.symm⟩
  have hn : 0 < sizeL cf.body := by
    cases h : cf.body with
    | nil => rw [h] at hends; exact absurd hends (by decide)
    | cons s ss => simp only [sizeL]; have := size_pos s; omega
  have root0 : ∀ {b}, b < D.lay.nb → (D.lay.blk b).ctx = bodyCtx P.body → b = 0 :=
    fun hb hc ↦ blk_root LF.inj hn hroot hb hc
  refine localOk_run_of (G := G) (R := fun i ↦ RunR D f.code P L fp f.entryPc k i)
    (Fin := fun i ↦ FinR D f.code P L fp f.entryPc i) hfind hκ hfp hcert hsem hknown hmain
    (fun j hj ↦ ?_) LF.mono (fun i hi hkn ↦ ?_) (fun i hi hkn hR ↦ ?_) (fun hR ↦ ?_) ?_
  · have := LCert.runFrom_spec hpar j hj
    rw [← hpass.cells, this]
  · have hE := eachL_and (LF.obl i hi hkn)
      (eachL_of_at (F := fun c' q rest s ↦ AtL (bodyCtx cf.body) 0 cf.body q s c' ∧
          (∀ s' rest', rest = s' :: rest' → AtL (bodyCtx cf.body) 0 cf.body (q + size s) s' c') ∧
          D.Chk C.facts q c' s)
        fun q s c' rest h hn ↦
          have seg := fun {q s} ↦ atL_seg (body := cf.body) (st := fun i ↦ (C.cutAt i).start) (m := C.cuts.length)
            (i := i) (q := q) (s := s) (c' := c')
          ⟨seg h, fun s' rest' hr ↦ seg (hn s' rest' hr), hpass.chks q s c' (seg h)⟩)
    exact allOkL_of_each
      (eachL_imp (fun _ _ _ _ _ h ↦ stmtOk_of B LF.inj hpass.cells hjt h3 hC h.1 h.2.1 h.2.2.1 h.2.2.2) hE)
  · obtain ⟨b, o, k', hb, hcb, hS, hkb, hk, ho, -⟩ := hR
    obtain rfl := root0 hb hcb
    have : o = P.cutPos (i + 1) := by rw [ho]; simp [Spots.land]
    subst this
    exact ahead_go B hb hcb hS hkb hk (LF.hand i hi)
  · obtain ⟨b, o, k', hb, hcb, -, -, -, -, hlt⟩ := hR
    obtain rfl := root0 hb hcb
    exact lt_irrefl _ (hlt rfl)
  · refine ahead_go B (Layout.nb_pos B.lay) hroot.2 (Seen.root B.lay) le_rfl ?_ LF.start
    simpa using hsafe

end Fn

end

end LeanVM.Guest.Local
