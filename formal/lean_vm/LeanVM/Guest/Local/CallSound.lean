/-
  LeanVM.Guest.Local.CallSound

  A call's transfer on the machine's run, from the local check: the callee entered at its frame,
  its contract, and the run back at the return point.
-/

module

public import LeanVM.Guest.Local.RunSound

/-!
# Calls

A call's anchor is a `JUMP` taken to the callee's entry in the frame `fp[q]`, whose return
registers the stores before it set to `(g^(entry + x + 1), fp)` (`frameOk_spec`). From the
callee's precondition there, its contract (`FunSpecLtReached`) returns the run to `x + 1` with its
postcondition (`call_step`). The arguments are the words stored into the frame (`frameOk_spec`) and
the returned words those loaded back (`loadsOk_spec`), so the postcondition is the call relation.

`pre_of_checks` gives the precondition from the window checker's tests (`Check.callOk`'s pieces) on
any book, environment and bounds that hold, such as a control statement's facts (`factsAt_holds`).
The local check does not test them yet: `CallObl` assumes the callee, its precondition at the
frame, and where the run resumes past the loads (`lo`).
-/

namespace LeanVM.Guest.Local

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Exec LeanVM.Guest.Core LeanVM.Guest.Check

public section

variable {κ : ℕ} {L : MemoryImage κ} {fp : K}

/-- **A callee's precondition from the window checker's call tests** at the frame `fp[q] = pv`: its
arguments stored (`storesOk`), its self frame pointer cells (`envStoresOk`), its argument bounds
(`preOk`), memory (`memOk`) and tagged tuples (`semOk`), on a book, an environment and bounds that
hold. -/
theorem pre_of_checks {G : Glob} {F : Exec.Facts} (hF : F.pows.Ok) {B : Book} (hB : BookHolds L fp B)
    {ψ : Trie Sym} (hψ : EnvHolds L fp ψ) {bnd : List (ℕ × ℕ)} (hbnd : BndHolds L fp bnd)
    {mem known : List (ℕ × ℕ × ℕ)} (hm : MemIf L fp mem) (hk : MemKnown L fp known)
    {sems : List (ℕ × List ℕ)} (hs : SemHolds G L fp sems) (hjt : JTHolds G L) {ne : ℕ → ℕ → Bool}
    (hne : ∀ a b, ne a b = true → wd L fp a ≠ wd L fp b) {sel : Option (ℕ × ℕ)}
    (hsel : ∀ c e, sel = some (c, e) → wd L fp c = ofK (addressOfIndex e)) {j q : ℕ} {ca : List ℕ}
    (hgood : G.good j = true) (hst : storesOk B q 2 ca = true) (henv : envStoresOk B q (G.sig j).env = true)
    (hpre : preOk F ψ mem B bnd ca (G.sig j).pre = true) (hmem : memOk known ca (G.sig j).mem = true)
    (hsem : semOk B ne sel sems ca (G.sig j).sem = true) {pv : E} (hq : L.read (fp * addressOfIndex q) = some pv)
    (hpK : IsInK pv) : Pre G L j (pv.limb 0) :=
  ⟨hgood, hjt, envStoresOk_sound hB henv hq hpK, preOk_sound hF hψ hm hB hbnd hpre hst hq,
    memOk_sound hB hk hmem hst hq, semOk_sound hs hB hne hsel hsem fun i hi ↦ by
      obtain ⟨pv', hq', -, v, h1, h2⟩ := storesOk_sound hB hst i hi
      obtain rfl := Option.some.inj (hq'.symm.trans hq)
      rw [wd_of h1, wd_of h2]⟩

/-- Cells whose words are those at `o, o + 1, …` of the frame `fp'`. -/
theorem words_eq {cs : List ℕ} {fp' : K} {o : ℕ}
    (h : ∀ i (hi : i < cs.length), ∃ v, L.read (fp * addressOfIndex cs[i]) = some v ∧
      L.read (fp' * addressOfIndex (o + i)) = some v) : cs.map (wd L fp) = frameWords L fp' o cs.length := by
  apply List.ext_getElem (by simp [frameWords])
  intro i h1 h2
  simp only [List.getElem_map, frameWords, List.getElem_range]
  obtain ⟨v, h3, h4⟩ := h i (by simpa using h1)
  rw [wd_of h3, wd_of h4]

variable {D : LCert} {code : List OffsetInstruction} {entry Kb : ℕ} {F : Exec.Facts}

/-- **A call's jump into a callee with a contract**: taken to the callee's entry in the frame
`fp[q] = pv` on a nonzero condition, whose return registers are `(g^(entry + x + 1), fp)`, the callee's precondition
there gives its postcondition and the run back at `x + 1` with fewer steps. -/
theorem call_step (hf : Fetches guestProgram entry code) {G : Glob} {Prog : Program} {cert : String → Cert}
    {A : String → K → List E → List E → Prop} {x k oc od q j : ℕ}
    (hw : code[x]? = some (.jump oc od q)) {cv : E} (hc : L.read (fp * addressOfIndex oc) = some cv) (hc0 : cv ≠ 0)
    (hd : CellIs L fp od (.gp (G.sig j).entry))
    {pv : E} (hq : L.read (fp * addressOfIndex q) = some pv)
    (hret : retRegs L (pv.limb 0) = some ⟨addressOfIndex (entry + x + 1), fp⟩) (hpre : Pre G L j (pv.limb 0))
    (hC : FunSpecLtReached guestProgram L Kb (G.sig j).entry (Pre G L j) (Post Prog G L cert A j))
    (hkb : k ≤ Kb) (hk : SafeReached guestProgram L k ⟨addressOfIndex (entry + x), fp⟩) :
    ∃ k' < k, OffHolds L fp entry code x ∧ Post Prog G L cert A j (pv.limb 0) ∧
      SafeReached guestProgram L k' ⟨addressOfIndex (entry + x + 1), fp⟩ := by
  obtain ⟨k1, d, f, rfl, hO, hd', hf', -, -, hs⟩ := step_taken hf hw hc hc0 hk
  unfold CellIs at hd
  obtain rfl := Option.some.inj (hd'.symm.trans hd)
  obtain rfl := Option.some.inj (hf'.symm.trans hq)
  simp only [Sym.val, limb_ofK0] at hs
  obtain ⟨k2, hk2, r, hr, hPost, hs2⟩ := hC _ k1 (by omega) hpre hs
  rw [hret] at hr
  obtain rfl := Option.some.inj hr
  exact ⟨k2, by omega, hO, hPost, hs2⟩

/-- The argument stores the check's side list names from `k`: each ran by `x`, storing the
argument's cell at `fp[q]·g^(2 + k + i)`. -/
theorem argStores_spec {y x q : ℕ} : ∀ (args : List V) (k : ℕ),
    List.rec (motive := fun _ ↦ ℕ → Bool) (fun _ ↦ true)
      (fun v _ r k ↦ seqN (D.sideAt (sC y + k)) fun w ↦ D.ranBy w x && (match insOf (D.lane w) with
        | .deref q' o c .cell => Nat.beq q' q && Nat.beq o (2 + k) && Nat.beq c (D.cellAt v)
        | _ => false) && r (k + 1)) args k = true →
    ∀ i (hi : i < args.length), D.ranBy (D.sideAt (sC y + k + i)) x = true ∧
      insOf (D.lane (D.sideAt (sC y + k + i))) = .deref q (2 + k + i) (D.cellAt args[i]) .cell
  | [], _, _, i, hi => absurd hi (Nat.not_lt_zero _)
  | v :: args, k, h, i, hi => by
    dsimp only at h
    rw [seqN_eq] at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨hr, hm⟩, h⟩ := h
    cases i with
    | zero =>
      refine ⟨hr, ?_⟩
      split at hm
      · rename_i q' o c hins
        simp only [Bool.and_eq_true, Nat.beq_eq] at hm
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hm
        simpa using hins
      · exact absurd hm Bool.false_ne_true
    | succ i =>
      have := argStores_spec args (k + 1) h i (by simpa using hi)
      simp only [List.getElem_cons_succ]
      rw [show sC y + k + (i + 1) = sC y + (k + 1) + i by omega, show 2 + k + (i + 1) = 2 + (k + 1) + i by omega]
      exact this

/-- The returned words' loads the check's side list names after the `nargs` arguments: each in
the block `[cs, ce)`, loading `fp[q]·g^(2 + nargs + k + i)` into the returned value's cell. -/
theorem loads_spec {y q nargs cs ce : ℕ} : ∀ (rets : List V) (k : ℕ),
    List.rec (motive := fun _ ↦ ℕ → Bool) (fun _ ↦ true)
      (fun v _ r k ↦ seqN (D.sideAt (sC y + nargs + k)) fun w ↦ seqN (D.lane w) fun l ↦
        Nat.blt w D.lay.n && Nat.ble (laneCs l) cs && Nat.blt cs (laneCe l) && Nat.blt w ce &&
        (match insOf l with
          | .deref q' o c .cell => Nat.beq q' q && Nat.beq o (2 + nargs + k) && Nat.beq c (D.cellAt v)
          | _ => false) && r (k + 1)) rets k = true →
    ∀ i (hi : i < rets.length), D.sideAt (sC y + nargs + k + i) < D.lay.n ∧
      laneCs (D.lane (D.sideAt (sC y + nargs + k + i))) ≤ cs ∧
      cs < laneCe (D.lane (D.sideAt (sC y + nargs + k + i))) ∧ D.sideAt (sC y + nargs + k + i) < ce ∧
      insOf (D.lane (D.sideAt (sC y + nargs + k + i))) = .deref q (2 + nargs + k + i) (D.cellAt rets[i]) .cell
  | [], _, _, i, hi => absurd hi (Nat.not_lt_zero _)
  | v :: rets, k, h, i, hi => by
    dsimp only at h
    rw [seqN_eq, seqN_eq] at h
    simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at h
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, hm⟩, h⟩ := h
    cases i with
    | zero =>
      refine ⟨h1, h2, h3, h4, ?_⟩
      split at hm
      · rename_i q' o c hins
        simp only [Bool.and_eq_true, Nat.beq_eq] at hm
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hm
        simpa using hins
      · exact absurd hm Bool.false_ne_true
    | succ i =>
      have := loads_spec rets (k + 1) h i (by simpa using hi)
      simp only [List.getElem_cons_succ]
      rw [show sC y + nargs + k + (i + 1) = sC y + nargs + (k + 1) + i by omega,
        show 2 + nargs + k + (i + 1) = 2 + nargs + (k + 1) + i by omega]
      exact this

/-- A `DEREF fp[q]·g^o ↔ fp[c]` that ran, with `fp[q] = pv`: the frame's word at `o` is `fp[c]`'s. -/
theorem deref_word {pc q o c : ℕ} (h : Guest.Holds L pc fp (.deref q o c .cell)) {pv : E}
    (hq : L.read (fp * addressOfIndex q) = some pv) :
    ∃ v, L.read (fp * addressOfIndex c) = some v ∧ L.read (pv.limb 0 * addressOfIndex o) = some v := by
  obtain ⟨p, v3, hp, -, h3, h4⟩ := h
  obtain rfl := Option.some.inj (hp.symm.trans hq)
  exact ⟨v3, h3, h4⟩

/-- **A call's frame from the check** (`frameOk`), the run at its anchor `x`: the frame `fp[q] = pv`
returns to `x + 1` in this frame, and holds the arguments' words from `2`. -/
theorem frameOk_spec (B : Base D code L fp entry F) {y x q : ℕ} {args : List V} (hx : x < D.lay.n)
    (hP : PathHolds D.lay (OffHolds L fp entry code) x) (h : D.frameOk y x q args = true) :
    ∃ pv, L.read (fp * addressOfIndex q) = some pv ∧ IsInK pv ∧
      retRegs L (pv.limb 0) = some ⟨addressOfIndex (entry + x + 1), fp⟩ ∧
      (args.map D.cellAt).map (wd L fp) = frameWords L (pv.limb 0) 2 args.length := by
  unfold LCert.frameOk at h
  simp only [Bool.and_eq_true, Nat.blt_eq] at h
  obtain ⟨⟨⟨⟨⟨hr0, hm0⟩, ha⟩, hr1⟩, hm1⟩, hargs⟩ := h
  have hO : ∀ w, D.ranBy w x = true → OffHolds L fp entry code w := fun w hw ↦ by
    have := ranBy_of_path B.lay B.lanes hx hP hw
    simp only [LCert.ranBy, Bool.and_eq_true, Nat.blt_eq] at hw
    exact offHolds_of_path B.lanes hP (by rw [← B.lanes.1]; omega) hw.1 hw.2
  have hcode : ∀ w, D.ranBy w x = true → code[w]? = some (insOf (D.lane w)) := fun w hw ↦ by
    simp only [LCert.ranBy, Bool.and_eq_true, Nat.blt_eq] at hw
    exact lane_code B.lanes (by rw [← B.lanes.1]; omega)
  have hx0 : 0 < x := by simp only [LCert.ranBy, Bool.and_eq_true, Nat.blt_eq] at hr0; omega
  split at hm0
  · rename_i q0 h0 hi0
    split at hm1
    · rename_i q1 h1 hi1
      rw [Nat.beq_eq] at hm0 hm1
      subst hm0 hm1
      have hpc := hO _ hr0 _ (hi0 ▸ hcode _ hr0)
      have hfp := hO _ hr1 _ (hi1 ▸ hcode _ hr1)
      obtain ⟨pv, hq, hpK, hret⟩ := call_extra hpc hfp
      refine ⟨pv, hq, hpK, by rw [hret, show entry + (x - 1) + 2 = entry + x + 1 by omega], ?_⟩
      have hs := argStores_spec (y := y) (x := x) args 0 hargs
      have := words_eq (L := L) (fp := fp) (cs := args.map D.cellAt) (fp' := pv.limb 0) (o := 2) fun i hi ↦ by
        rw [List.length_map] at hi
        obtain ⟨hr, hins⟩ := hs i hi
        have := hO _ hr _ (hins ▸ hcode _ hr)
        rw [List.getElem_map]
        simpa using deref_word this hq
      rwa [List.length_map] at this
    · exact absurd hm1 Bool.false_ne_true
  · exact absurd hm0 Bool.false_ne_true

/-- **What a call's transfer needs beyond its check**, at position `q` (record `y`, anchor `x`): a
callee `j` at the entry the check names, of the call's name and arity, its precondition at the
frame the anchor jumps into, and an offset `lo` past the anchor and the loads of the returned
words, straight from `x + 1`, from which the block's run goes on. -/
def CallObl (D : LCert) (code : List OffsetInstruction) (P : Spots) {κ : ℕ} (G : Glob) (L : MemoryImage κ)
    (fp : K) (entry i q : ℕ) (f : String) (args rets : List V) (rest : List Stmt) : Prop :=
  let y := D.recAt q
  let x := sAnchor y
  ∃ j lo, (G.sig j).entry = sB y ∧ f = (G.sig j).name ∧ args.length = (G.sig j).nargs ∧
    rets.length = (G.sig j).nret ∧
    (PathHolds D.lay (OffHolds L fp entry code) x → ∀ oc od q' pv, code[x]? = some (.jump oc od q') →
      L.read (fp * addressOfIndex q') = some pv → IsInK pv → Pre G L j (pv.limb 0)) ∧
    x < lo ∧ Straight D (x + 1) lo ∧ (∀ k < rets.length, D.sideAt (sC y + args.length + k) < lo) ∧
    Ahead D P i (sBlk y) (q + 1) rest lo

variable {P : Spots} {C : Cert} {kret : List E → Prop}

/-- **A call's transfer**: the run goes straight to its anchor, into the callee, back at `x + 1`,
past the loads of the returned words to `lo`, and on; the callee's postcondition is the call
relation on the arguments' and returned values. -/
theorem call_ok (B : Base D code L fp entry C.facts) (hinj : CtxInj D)
    (hcells : ∀ v : V, D.cellAt v = C.locs.getD v.idx 0) {G : Glob} {Prog : Program} {cert : String → Cert}
    {A : String → K → List E → List E → Prop}
    (hC : ∀ j, FunSpecLtReached guestProgram L Kb (G.sig j).entry (Pre G L j) (Post Prog G L cert A j))
    {i e q : ℕ} {c : Ctx} {rest : List Stmt} {f : String} {args rets : List V}
    (hat : AtL (bodyCtx P.body) 0 P.body q (.call f args rets) c) (hchk : D.Chk C.facts q c (.call f args rets))
    (hob : CallObl D code P G L fp entry i q f args rets rest) :
    StmtOk (RL Prog L cert A) L.read (valG L fp C) kret (RunR D code P L fp entry Kb i)
      (FinR D code P L fp entry i) c e q rest (.call f args rets) := by
  intro ⟨b, o, k, hb, hcb, hS, hkb, hk, hstop⟩
  obtain ⟨st, lo', hg, hsc, hsb, hok⟩ := hchk
  obtain rfl := blk_eq hinj hg hat hsc hb hcb
  have hstop' : o ≤ D.anchorAt q ∧ Straight D o (D.anchorAt q) := hstop
  obtain ⟨k', hk', hSx, hkx⟩ := B.straight hstop'.1 hstop'.2 hS hk
  set y := D.recAt q
  set x := sAnchor y with hxdef
  obtain ⟨j, lo, hentry, hname, hna, hnr, hpre, hxlo, hstr, hlo, hA⟩ := hob
  simp only [LCert.ctlOk, seqN_eq] at hok
  obtain ⟨hok, -⟩ := okThen_some hok
  rw [Bool.and_eq_true] at hok
  obtain ⟨-, hok⟩ := hok
  split at hok
  case h_2 => exact absurd hok Bool.false_ne_true
  rename_i oc od q' hjx
  simp only [Bool.and_eq_true] at hok
  obtain ⟨⟨⟨hnz, hnd⟩, hfr⟩, hld⟩ := hok
  have hxn := anchorJump_lt hjx
  obtain ⟨hw, -⟩ := anchorJump_spec B.lanes (B.lanes.1 ▸ hxn) hjx
  obtain ⟨e0, hc⟩ := nonzeroBy_cellIs B.lay B.lanes B.pows B.env B.fpOne B.nodes hxn hSx.1 hnz
  have hd : CellIs L fp od (.gp (G.sig j).entry) := by
    rw [hentry]; exact nodeIs_cellIs B.lay B.lanes B.pows B.env B.fpOne B.nodes hxn hSx.1 hnd
  obtain ⟨pv, hq, hpK, hret, hargs⟩ := frameOk_spec B hxn hSx.1 hfr
  obtain ⟨k2, hk2, hO, hPost, hs2⟩ :=
    call_step B.fetch hw hc (gp_ne_zero e0 fp) hd hq hret (hpre hSx.1 oc od q' pv hw hq hpK) (hC j) (by omega) hkx
  obtain ⟨k3, hk3, hS3, hs3⟩ := B.straight (by omega) hstr (hSx.hop B.lay hO (hop_succ x))
    (by rw [← Nat.add_assoc]; exact hs2)
  refine ⟨?_, ahead_go B hb hcb hS3 (by omega) hs3 (hsb ▸ hA)⟩
  have hσ := val_eq_valG (L := L) (fp := fp) hcells
  have hrets : (rets.map D.cellAt).map (wd L fp) = frameWords L (pv.limb 0) (2 + args.length) rets.length := by
    have hs := loads_spec (y := y) (q := q') (nargs := args.length) (cs := st.cs) (ce := st.dl) rets 0 hld
    have hBH := (hS3.2 st.b (anc_self B.lay hb)).2
    have := words_eq (L := L) (fp := fp) (cs := rets.map D.cellAt) (fp' := pv.limb 0) (o := 2 + args.length)
      fun i hi ↦ by
        rw [List.length_map] at hi
        obtain ⟨h1, h2, h3, -, hins⟩ := hs i hi
        obtain ⟨r, hr, -, hcs, hce⟩ := lane_run B.lanes (B.lanes.1 ▸ h1)
        have hOw := hBH _ r hr ⟨by rw [← hcs, ← hg.2.2.1]; exact h2, by rw [← hce, ← hg.2.2.1]; exact h3⟩
          (by simpa using hlo i hi)
        have := hOw _ (hins ▸ lane_code B.lanes (B.lanes.1 ▸ h1))
        rw [List.getElem_map]
        simpa using deref_word this hq
    rwa [List.length_map] at this
  have e1 : args.map (valG L fp C) = frameWords L (pv.limb 0) 2 (G.sig j).nargs := by
    rw [← hσ, ← hna, ← hargs, List.map_map]; rfl
  have e2 : rets.map (valG L fp C) = frameWords L (pv.limb 0) (2 + (G.sig j).nargs) (G.sig j).nret := by
    rw [← hσ, ← hna, ← hnr, ← hrets, List.map_map]; rfl
  rw [e1, e2, hname]
  exact hPost.rl

/-- **What a conditional call's transfer needs beyond its check**, at position `q` (record `y`,
anchor `x`): a callee `j` at the entry the check names, of the call's name and arity, returning
nothing, and the block's run going on from `x + 1`; for a call returning to `x + 1`, the callee's
precondition at the frame the anchor jumps into; for a tail call (`sKind y = 6`) into the frame
`fp·g^(sA y)`, a `ret []` next, the function returning nothing but to its caller (not `main`), its
atoms' limit at most `x + 1`, and, once the run reached `x`, its post bounds, the callee's
precondition at the next frame, that frame's return registers the function's own, and the
arguments its words from `2`. -/
def CallIfObl (D : LCert) (code : List OffsetInstruction) (P : Spots) {κ : ℕ} (G : Glob) (L : MemoryImage κ)
    (fp : K) (entry : ℕ) (C : Cert) (main : Bool) (i q : ℕ) (f : String) (args : List V) (rest : List Stmt) :
    Prop :=
  let y := D.recAt q
  let x := sAnchor y
  ∃ j, (G.sig j).entry = sB y ∧ f = (G.sig j).name ∧ args.length = (G.sig j).nargs ∧ (G.sig j).nret = 0 ∧
    Ahead D P i (sBlk y) (q + 1) rest (x + 1) ∧
    if sKind y = 6 then
      (∃ rest', rest = .ret [] :: rest') ∧ C.nret = 0 ∧ main = false ∧ P.al i (sBlk y) ≤ x + 1 ∧
      (PathHolds D.lay (OffHolds L fp entry code) x → BndHolds L fp C.post ∧
        Pre G L j (fp * addressOfIndex (sA y)) ∧ retRegs L (fp * addressOfIndex (sA y)) = retRegs L fp ∧
        args.map (valG L fp C) = frameWords L (fp * addressOfIndex (sA y)) 2 args.length)
    else
      PathHolds D.lay (OffHolds L fp entry code) x → ∀ oc od q' pv, code[x]? = some (.jump oc od q') →
        L.read (fp * addressOfIndex q') = some pv → IsInK pv → Pre G L j (pv.limb 0)

/-- **A conditional call's transfer**: the run goes straight to its anchor; on a zero condition it
falls through to `x + 1`; otherwise it enters the callee, whose postcondition is the call relation,
and comes back to `x + 1`, or, a tail call, returns from the function to its caller, the block
finished. -/
theorem callIf_ok (B : Base D code L fp entry C.facts) (hinj : CtxInj D)
    (hcells : ∀ v : V, D.cellAt v = C.locs.getD v.idx 0) {nargs : ℕ} {main : Bool} {G : Glob} {Prog : Program}
    {cert : String → Cert} {A : String → K → List E → List E → Prop}
    (hC : ∀ j, FunSpecLtReached guestProgram L Kb (G.sig j).entry (Pre G L j) (Post Prog G L cert A j))
    {i e q : ℕ} {c : Ctx} {rest : List Stmt} {v : V} {f : String} {args : List V}
    (hat : AtL (bodyCtx P.body) 0 P.body q (.callIf v f args) c)
    (hnext : ∀ s rest', rest = s :: rest' → AtL (bodyCtx P.body) 0 P.body (q + 1) s c)
    (hchk : D.Chk C.facts q c (.callIf v f args)) (hob : CallIfObl D code P G L fp entry C main i q f args rest) :
    StmtOk (RL Prog L cert A) L.read (valG L fp C) (RetW L fp C nargs main Kb) (RunR D code P L fp entry Kb i)
      (FinR D code P L fp entry i) c e q rest (.callIf v f args) := by
  intro ⟨b, o, k, hb, hcb, hS, hkb, hk, hstop⟩
  obtain ⟨st, lo', hg, hsc, hsb, hok⟩ := hchk
  obtain rfl := blk_eq hinj hg hat hsc hb hcb
  have hstop' : o ≤ D.anchorAt q ∧ Straight D o (D.anchorAt q) := hstop
  obtain ⟨k', hk', hSx, hkx⟩ := B.straight hstop'.1 hstop'.2 hS hk
  set y := D.recAt q
  set x := sAnchor y with hxdef
  obtain ⟨j, hentry, hname, hna, hnr, hA, hkind⟩ := hob
  simp only [LCert.ctlOk, seqN_eq] at hok
  obtain ⟨hok, -⟩ := okThen_some hok
  rw [Bool.and_eq_true] at hok
  obtain ⟨-, hok⟩ := hok
  split at hok
  case h_2 => exact absurd hok Bool.false_ne_true
  rename_i oc od q' hjx
  simp only [Bool.and_eq_true, Bool.cond_eq_ite, Nat.beq_eq] at hok
  obtain ⟨⟨hoc, hnd⟩, hfr⟩ := hok
  have hxn := anchorJump_lt hjx
  obtain ⟨hw, -⟩ := anchorJump_spec B.lanes (B.lanes.1 ▸ hxn) hjx
  have hd : CellIs L fp od (.gp (G.sig j).entry) := by
    rw [hentry]; exact nodeIs_cellIs B.lay B.lanes B.pows B.env B.fpOne B.nodes hxn hSx.1 hnd
  obtain ⟨k1, cv, d, f0, rfl, hO, hc, hd', hf', hcK, -, -, hs⟩ := step_jump B.fetch hw hkx
  have hσ : valG L fp C v = cv := by
    simp only [valG, ← hcells, ← hoc, wd, hc, Option.getD_some]
  have hS1 := hSx.hop B.lay hO (hop_succ x)
  -- the run back at `x + 1` goes on in the block
  have back : ∀ k2, k2 ≤ k1 → SafeReached guestProgram L k2 ⟨addressOfIndex (entry + (x + 1)), fp⟩ →
      RunR D code P L fp entry Kb i c (q + 1) rest :=
    fun k2 hk2 hs2 ↦ ahead_go B hb hcb hS1 (by omega) hs2 (hsb ▸ hA)
  have hargs : args.map (valG L fp C) = (args.map D.cellAt).map (wd L fp) := by
    rw [← val_eq_valG (L := L) (fp := fp) hcells, List.map_map]; rfl
  refine ⟨hσ ▸ hcK, fun h0 ↦ ?_, ?_⟩ <;> by_cases hc0 : cv = 0
  · exact absurd (hσ.trans hc0) h0
  · split_ifs at hkind hfr with h6
    · -- a tail call into the frame `fp·g^(sA y)`
      obtain ⟨-, -, -, -, hfacts⟩ := hkind
      obtain ⟨-, hpre, -, hwords⟩ := hfacts hSx.1
      have hf : CellIs L fp q' (.fpg (sA y)) := nodeIs_cellIs B.lay B.lanes B.pows B.env B.fpOne B.nodes hxn hSx.1 hfr
      simp only [hc0, ↓reduceIte] at hs
      unfold CellIs at hd hf
      obtain rfl := Option.some.inj (hd'.symm.trans hd)
      obtain rfl := Option.some.inj (hf'.symm.trans hf)
      simp only [Sym.val, limb_ofK0] at hs
      obtain ⟨k2, -, r, -, hPost, -⟩ := hC j _ k1 (by omega) hpre hs
      have h1 := hPost.rl
      rw [hnr, frameWords_zero, ← hna, ← hwords, ← hname] at h1
      exact h1
    · -- a call returning to `x + 1`
      obtain ⟨pv, hq, hpK, hret, hw2⟩ := frameOk_spec B hxn hSx.1 hfr
      obtain ⟨k2, -, -, hPost, -⟩ :=
        call_step B.fetch hw hc hc0 hd hq hret (hkind hSx.1 oc od q' pv hw hq hpK) (hC j) (by omega) hkx
      have h1 := hPost.rl
      rw [hnr, frameWords_zero, ← hna, ← hw2, ← hargs, ← hname] at h1
      exact h1
  · -- a zero condition falls through
    simp only [hc0, ↓reduceIte] at hs
    exact .inl (back k1 le_rfl (by rw [← Nat.add_assoc]; exact hs))
  · split_ifs at hkind hfr with h6
    · obtain ⟨⟨rest', rfl⟩, hnret, hmain, hal, hfacts⟩ := hkind
      obtain ⟨hpost, hpre, hregs, -⟩ := hfacts hSx.1
      have hf : CellIs L fp q' (.fpg (sA y)) := nodeIs_cellIs B.lay B.lanes B.pows B.env B.fpOne B.nodes hxn hSx.1 hfr
      simp only [hc0, ↓reduceIte] at hs
      unfold CellIs at hd hf
      obtain rfl := Option.some.inj (hd'.symm.trans hd)
      obtain rfl := Option.some.inj (hf'.symm.trans hf)
      simp only [Sym.val, limb_ofK0] at hs
      obtain ⟨k2, hk2, r, hr, -, hs2⟩ := hC j _ k1 (by omega) hpre hs
      rw [hregs] at hr
      obtain ⟨rr, hrr, hrb⟩ := anchorJump_spec B.lanes (B.lanes.1 ▸ hxn) hjx |>.2
      have hcs : (D.lay.blk st.b).cs ≤ x := by
        have := (Layout.run_range B.lay hrr).1; rw [hrb] at this; exact this
      have hret := hnext _ _ rfl
      refine .inr ⟨⟨rest', rfl⟩, ⟨⟨_, [], c, (at_in hret).1, (at_in hret).2, hret⟩, st.b, x, hb, hcb, hcs, hS1,
        fun w r hr h1 h2 ↦ ?_⟩, ⟨by rw [hnret]; rfl, fun _ ↦ ⟨k2, by omega, r, hr, hs2⟩, hpost⟩⟩
      rw [← hsb] at hal
      have : sAnchor y = sAnchor (D.recAt q) := rfl
      exact absurd h2 (by omega)
    · obtain ⟨pv, hq, hpK, hret, -⟩ := frameOk_spec B hxn hSx.1 hfr
      obtain ⟨k2, hk2, -, -, hs2⟩ :=
        call_step B.fetch hw hc hc0 hd hq hret (hkind hSx.1 oc od q' pv hw hq hpK) (hC j) (by omega) hkx
      exact .inl (back k2 (by omega) (by rw [← Nat.add_assoc]; exact hs2))

end

end LeanVM.Guest.Local
