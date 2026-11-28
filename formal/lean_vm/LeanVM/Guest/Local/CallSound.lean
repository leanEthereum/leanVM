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
registers the stores before it set to `(g^(entry + x + 1), fp)` (`frameOk_spec`). The check names
the callee and the facts its tests rest on (`LCert.calleeOk`, `factsAt`): `pre_of_checks` gives the
callee's precondition there from them, and its contract (`FunSpecLtReached`) returns the run to
`x + 1` with its postcondition (`call_step`). The arguments are the words stored into the frame
(`Check.storesOk`) and the returned words those loaded back past the anchor (`loadsTo_spec`), which
the run passes going straight on to where the call resumes, so the postcondition is the call
relation. A tail call's next frame is `tailOk`'s (`tail_spec`).

`SegEnv` gathers what every call's transfer reads of the function's contract and its segment's
cut; `CallObl` and `CallIfObl` what the walk gives a call's position: its check, in a state of the
segment, and the run ahead past it.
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

/-- A `DEREF fp[q]·g^o ↔ fp[c]` that ran, with `fp[q] = pv`: the frame's word at `o` is `fp[c]`'s. -/
theorem deref_word {pc q o c : ℕ} (h : Guest.Holds L pc fp (.deref q o c .cell)) {pv : E}
    (hq : L.read (fp * addressOfIndex q) = some pv) :
    ∃ v, L.read (fp * addressOfIndex c) = some v ∧ L.read (pv.limb 0 * addressOfIndex o) = some v := by
  obtain ⟨p, v3, hp, -, h3, h4⟩ := h
  obtain rfl := Option.some.inj (hp.symm.trans hq)
  exact ⟨v3, h3, h4⟩

/-- **A call's frame from the check** (`frameOk`), the run at its anchor `x`: the frame `fp[q] = pv`
returns to `x + 1` in this frame. -/
theorem frameOk_spec (B : Base D code L fp entry F) {y x q : ℕ} (hx : x < D.lay.n)
    (hP : PathHolds D.lay (OffHolds L fp entry code) x) (h : D.frameOk y x q = true) :
    ∃ pv, L.read (fp * addressOfIndex q) = some pv ∧ IsInK pv ∧
      retRegs L (pv.limb 0) = some ⟨addressOfIndex (entry + x + 1), fp⟩ := by
  unfold LCert.frameOk at h
  simp only [Bool.and_eq_true, Nat.blt_eq] at h
  obtain ⟨⟨⟨⟨hr0, hm0⟩, ha⟩, hr1⟩, hm1⟩ := h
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
      exact ⟨pv, hq, hpK, by rw [hret, show entry + (x - 1) + 2 = entry + x + 1 by omega]⟩
    · exact absurd hm1 Bool.false_ne_true
  · exact absurd hm0 Bool.false_ne_true

/-- **A dispatch's frame from the check** (`dispFrameOk`), the run at its anchor `x`: the frame
`fp[q] = pv` returns to `x + 1` in this frame, its return pc stored from a cell. -/
theorem dispFrameOk_spec (B : Base D code L fp entry F) {y x q : ℕ} (hx : x < D.lay.n)
    (hP : PathHolds D.lay (OffHolds L fp entry code) x) (h : D.dispFrameOk y x q = true) :
    ∃ pv, L.read (fp * addressOfIndex q) = some pv ∧ IsInK pv ∧
      retRegs L (pv.limb 0) = some ⟨addressOfIndex (entry + x + 1), fp⟩ := by
  unfold LCert.dispFrameOk at h
  simp only [Bool.and_eq_true, Nat.blt_eq] at h
  obtain ⟨⟨⟨⟨⟨-, hr0⟩, hm0⟩, -⟩, hr1⟩, hm1⟩ := h
  have hO : ∀ w, D.ranBy w x = true → OffHolds L fp entry code w := fun w hw ↦ by
    have := ranBy_of_path B.lay B.lanes hx hP hw
    simp only [LCert.ranBy, Bool.and_eq_true, Nat.blt_eq] at hw
    exact offHolds_of_path B.lanes hP (by rw [← B.lanes.1]; omega) hw.1 hw.2
  have hcode : ∀ w, D.ranBy w x = true → code[w]? = some (insOf (D.lane w)) := fun w hw ↦ by
    simp only [LCert.ranBy, Bool.and_eq_true, Nat.blt_eq] at hw
    exact lane_code B.lanes (by rw [← B.lanes.1]; omega)
  split at hm0
  · rename_i q0 c hi0
    rw [Bool.and_eq_true, Nat.beq_eq] at hm0
    obtain ⟨rfl, hnd⟩ := hm0
    split at hm1
    · rename_i q1 h1 hi1
      rw [Nat.beq_eq] at hm1
      subst hm1
      have hc := nodeIs_cellIs B.lay B.lanes B.pows B.env B.fpOne B.nodes hx hP hnd
      rw [B.entry] at hc
      have hpc := hO _ hr0 _ (hi0 ▸ hcode _ hr0)
      have hfp := hO _ hr1 _ (hi1 ▸ hcode _ hr1)
      exact call_extra_cell hpc hc hfp
    · exact absurd hm1 Bool.false_ne_true
  · exact absurd hm0 Bool.false_ne_true

theorem bif_max (lo w : ℕ) : lo ≤ (bif Nat.blt lo (w + 1) then w + 1 else lo) ∧
    w + 1 ≤ (bif Nat.blt lo (w + 1) then w + 1 else lo) := by
  by_cases h : lo < w + 1
  · rw [Layout.blt_t h, Bool.cond_true]; exact ⟨by omega, le_rfl⟩
  · rw [Layout.blt_f h, Bool.cond_false]; exact ⟨le_rfl, by omega⟩

/-- **The returned words' loads** the check names from the side list at `i` (`loadsTo` from `k`):
each after the anchor `x`, before the offset the call resumes at, loading `fp[q]·g^(2 + nargs + j)`
into the returned value's cell. -/
theorem loadsTo_go {i q nargs x : ℕ} : ∀ (rets : List V) (k lo0 lo : ℕ),
    List.rec (motive := fun _ ↦ ℕ → ℕ → Option ℕ) (fun _ lo ↦ some lo)
      (fun v _ r k lo ↦ seqN (D.sideAt (i + k)) fun w ↦
        bif Nat.blt x w && Nat.blt w D.lay.n && (match insOf (D.lane w) with
          | .deref q' o c .cell => Nat.beq q' q && Nat.beq o (2 + nargs + k) && Nat.beq c (D.cellAt v)
          | _ => false) then r (k + 1) (bif Nat.blt lo (w + 1) then w + 1 else lo) else none) rets k lo0 = some lo →
    lo0 ≤ lo ∧ ∀ j (hj : j < rets.length), x < D.sideAt (i + k + j) ∧ D.sideAt (i + k + j) < D.lay.n ∧
      D.sideAt (i + k + j) < lo ∧
      insOf (D.lane (D.sideAt (i + k + j))) = .deref q (2 + nargs + (k + j)) (D.cellAt rets[j]) .cell
  | [], k, lo0, lo, h => by cases h; exact ⟨le_rfl, fun j hj ↦ absurd hj (Nat.not_lt_zero _)⟩
  | v :: rets, k, lo0, lo, h => by
    dsimp only at h
    rw [seqN_eq] at h
    obtain ⟨hc, h⟩ := cond_some h
    simp only [Bool.and_eq_true, Nat.blt_eq] at hc
    obtain ⟨⟨h1, h2⟩, hm⟩ := hc
    obtain ⟨hle, ih⟩ := loadsTo_go rets (k + 1) _ lo h
    have hmx := bif_max lo0 (D.sideAt (i + k))
    refine ⟨hmx.1.trans hle, fun j hj ↦ ?_⟩
    cases j with
    | zero =>
      simp only [Nat.add_zero, List.getElem_cons_zero]
      refine ⟨h1, h2, by have := hmx.2; omega, ?_⟩
      split at hm
      · rename_i q' o c hins
        simp only [Bool.and_eq_true, Nat.beq_eq] at hm
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hm
        simpa using hins
      · exact absurd hm Bool.false_ne_true
    | succ j =>
      have := ih j (by simpa using hj)
      simp only [List.getElem_cons_succ]
      rw [show i + k + (j + 1) = i + (k + 1) + j by omega, show k + (j + 1) = k + 1 + j by omega]
      exact this

theorem loadsTo_spec {i q nargs x lo : ℕ} {rets : List V} (h : D.loadsTo i q nargs x rets = some lo) :
    x < lo ∧ ∀ j (hj : j < rets.length), x < D.sideAt (i + j) ∧ D.sideAt (i + j) < D.lay.n ∧
      D.sideAt (i + j) < lo ∧ insOf (D.lane (D.sideAt (i + j))) = .deref q (2 + nargs + j) (D.cellAt rets[j]) .cell := by
  obtain ⟨h1, h2⟩ := loadsTo_go rets 0 (x + 1) lo h
  exact ⟨by omega, fun j hj ↦ by simpa using h2 j hj⟩

variable {G : Glob} {C : Cert} {i : ℕ} {Prog : Program} {cert : String → Cert}
  {A : String → K → List E → List E → Prop}

/-- **A callee's precondition from the local check's call tests** (`LCert.calleeOk`'s `callOk`) at
the frame `fp[q] = pv`, on facts and bounds that hold. -/
theorem pre_of_callOk (CE : SegEnv G L fp C i Kb Prog cert A) (hF : C.facts.pows.Ok) {B : Book} (hB : BookHolds L fp B) {ψ : Trie Sym}
    (hψ : EnvHolds L fp ψ) {bnd : List (ℕ × ℕ)} (hbnd : BndHolds L fp bnd) {ne : ℕ → ℕ → Bool}
    (hne : ∀ a b, ne a b = true → wd L fp a ≠ wd L fp b) {sel : Option (ℕ × ℕ)}
    (hsel : ∀ c e, sel = some (c, e) → wd L fp c = ofK (addressOfIndex e)) {j q nr : ℕ} {f : String} {ca : List ℕ}
    (hgood : (G.restrict C.callees).good j = true)
    (hco : callOk (LCert.fxAt G C i) B ψ bnd ne sel ((G.restrict C.callees).sig j) f q ca nr = true) {pv : E}
    (hq : L.read (fp * addressOfIndex q) = some pv) (hpK : IsInK pv) :
    Pre (G.restrict C.callees) L j (pv.limb 0) ∧ f = ((G.restrict C.callees).sig j).name ∧
      ca.length = ((G.restrict C.callees).sig j).nargs ∧ nr = ((G.restrict C.callees).sig j).nret ∧
      ca.map (wd L fp) = frameWords L (pv.limb 0) 2 ca.length ∧
      (∀ i (hi : i < ca.length), ∃ v, L.read (fp * addressOfIndex ca[i]) = some v ∧
        L.read (pv.limb 0 * addressOfIndex (2 + i)) = some v) ∧
      ∀ p ∈ ((G.restrict C.callees).sig j).post, 2 ≤ p.1 ∧
        p.1 < 2 + ((G.restrict C.callees).sig j).nargs + ((G.restrict C.callees).sig j).nret := by
  simp only [callOk, Bool.and_eq_true, beq_iff_eq] at hco
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hname, hna⟩, hnr⟩, hst⟩, henvst⟩, hpre⟩, hmem⟩, hsem⟩, hpost⟩ := hco
  refine ⟨pre_of_checks (G := G.restrict C.callees) hF hB hψ hbnd CE.memIf CE.kn.1 CE.kn.2.2 CE.jt hne
    hsel hgood hst henvst hpre hmem hsem hq hpK, hname, hna, hnr, storesOk_words hB hst hq,
    storesOk_at hB hst hq, fun p hp ↦ ?_⟩
  have := List.all_eq_true.mp hpost p hp
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at this
  exact this

/-- **A loop's tail call's next frame** `fp·g^S` from `tailOk`, on facts and bounds that hold, its
condition `fp[oc]` nonzero: the callee's precondition there, the frame's return registers this
frame's, the arguments its words from `2`; the callee and the function returning nothing, the
function not `main` and without bounds after. -/
theorem tail_spec (CE : SegEnv G L fp C i Kb Prog cert A) (hF : C.facts.pows.Ok) {B : Book}
    (hB : BookHolds L fp B) {ψ : Trie Sym} (hψ : EnvHolds L fp ψ) {st : LCert.St} (hci : st.ci = i)
    {p : ℕ} (hbnd : BndHolds L fp (LCert.bndAt C st p)) {oc S j : ℕ} {f : String} {args : List V}
    (hgood : (G.restrict C.callees).good j = true) (hc : wd L fp oc ≠ 0)
    (h : D.tailOk G C st p B ψ oc S ((G.restrict C.callees).sig j) f args = true) :
    Pre (G.restrict C.callees) L j (fp * addressOfIndex S) ∧ retRegs L (fp * addressOfIndex S) = retRegs L fp ∧
      (args.map D.cellAt).map (wd L fp) = frameWords L (fp * addressOfIndex S) 2 args.length ∧
      f = ((G.restrict C.callees).sig j).name ∧ args.length = ((G.restrict C.callees).sig j).nargs ∧
      ((G.restrict C.callees).sig j).nret = 0 ∧ D.nret = 0 ∧ D.main = false ∧ C.post = [] := by
  unfold LCert.tailOk at h
  simp only [Bool.and_eq_true, beq_iff_eq, Nat.beq_eq, List.isEmpty_iff, Bool.not_eq_true', List.all_eq_true,
    List.length_map] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hname, hna⟩, hnr⟩, hDnr⟩, hmain⟩, hpre⟩, hmem0⟩, hpost⟩, hsem⟩, hargs⟩, henv⟩, hr0⟩, hr1⟩ := h
  rw [hci] at hpre hsem
  have hwd : ∀ k (hk : k < (args.map D.cellAt).length),
      wd L fp (S + (2 + k)) = wd L fp (args.map D.cellAt)[k] := fun k hk ↦
    nextHolds_wd hB hψ (tailArgsOk_sound hargs k hk)
  have hshift : ∀ o, fp * addressOfIndex (S + o) = fp * addressOfIndex S * addressOfIndex o := fun o ↦ by
    rw [mul_assoc, addressOfIndex, addressOfIndex, addressOfIndex, ← pow_add]
  refine ⟨⟨hgood, CE.jt, envOf_holds fun p hp ↦ ?_, fun p hq0 ↦ ?_, by rw [hmem0]; intro p hp; simp at hp,
    semOk_sound CE.kn.2.2 hB (fun a b h ↦ neAt_sound hB h hc) (fun _ _ h ↦ by simp at h) hsem fun k hk ↦ ?_⟩,
    ?_, ?_, hname, by simpa using hna, hnr, hDnr, hmain, hpost⟩
  · have := henv p hp
    rw [Sym.beq_eq this.1]
    have h2 := tailEnvOk_sound hB hψ this.2
    rw [hshift] at h2
    simpa [Sym.val, gpow_zero'] using h2
  · have := List.all_eq_true.mp hpre p hq0
    simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at this
    obtain ⟨⟨h2, hlt⟩, hbd⟩ := this
    obtain ⟨e, he, hr⟩ := boundOk_sound hF hψ CE.memIf hB hbnd hbd
    refine ⟨e, he, ?_⟩
    have hs := nextHolds_read hB hψ (tailArgsOk_sound hargs (p.1 - 2) hlt)
    rw [nth_eq hlt] at hr
    rw [show 2 + (p.1 - 2) = p.1 by omega, hr, hshift] at hs
    exact hs
  · rw [← hwd k hk]
    unfold wd
    rw [hshift]
  · have e0 := nextHolds_read hB hψ hr0
    have e1 := nextHolds_read hB hψ hr1
    unfold retRegs
    rw [← hshift, ← hshift, e0, e1]
  · apply List.ext_getElem (by simp [frameWords])
    intro k h1 h2
    simp only [List.getElem_map, frameWords, List.getElem_range]
    have := hwd k (by simpa using h1)
    rw [List.getElem_map] at this
    rw [← this]
    unfold wd
    rw [hshift]

variable {P : Spots} {kret : List E → Prop}

/-- **What the walk gives a call's transfer**, at position `q` of context `c` in segment `i`: its
check in a state of the block, at cut `i`, the bounds it keeps after earlier calls; and the block's
run ahead from where the call resumes. -/
@[expose] def CallObl (D : LCert) (P : Spots) (G : Glob) (C : Cert) (i : ℕ) (c : Ctx) (q : ℕ) (f : String)
    (args rets : List V) (rest : List Stmt) : Prop :=
  ∃ st lo, D.Good st ∧ st.c = c ∧ st.b = sBlk (D.recAt q) ∧ st.ci = i ∧
    D.ctlOk G C st q (D.recAt q) (.call f args rets) = some lo ∧ D.PbFrom G C P.body q st.pb ∧
    Ahead D P i (sBlk (D.recAt q)) (q + 1) rest lo

/-- **A call's transfer**: the run goes straight to its anchor, into the callee, back at `x + 1`,
straight past the loads of the returned words to where it resumes, and on; the callee's
postcondition is the call relation on the arguments' and returned values. -/
theorem call_ok (B : Base D code L fp entry C.facts) (hκ : κ ≤ 32) (CE : SegEnv G L fp C i Kb Prog cert A)
    (hinj : CtxInj D) (hcells : ∀ v : V, D.cellAt v = C.locs.getD v.idx 0) {e q : ℕ} {c : Ctx} {rest : List Stmt}
    {f : String} {args rets : List V} (hat : AtL (bodyCtx P.body) 0 P.body q (.call f args rets) c)
    (hk7 : sKind (D.recAt q) ≠ 7)
    (hob : CallObl D P G C i c q f args rets rest) :
    StmtOk (RL Prog L cert A) L.read (valG L fp C) kret (RunR D code P L fp entry Kb G C i)
      (FinR D code P L fp entry i) c e q rest (.call f args rets) := by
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
  rename_i oc od q' hjx
  obtain ⟨lo', hld, hok⟩ := bindO_eq_some hok
  obtain ⟨⟨Bk, ψ⟩, hfx, hok⟩ := bindO_eq_some hok
  obtain ⟨hok, hlo⟩ := okThen_some hok
  simp only [Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨⟨-, hstr⟩, -⟩, hnz⟩, hnd⟩, hfr⟩, hco⟩ := hok
  subst hlo
  unfold LCert.calleeOk at hco
  rw [Bool.and_eq_true, Bool.and_eq_true, Nat.beq_eq, hci] at hco
  obtain ⟨⟨hgood, hentry⟩, hco⟩ := hco
  have hxn := anchorJump_lt hjx
  obtain ⟨hw, -⟩ := anchorJump_spec B.lanes (B.lanes.1 ▸ hxn) hjx
  obtain ⟨e0, hc⟩ := nonzeroBy_cellIs B.lay B.lanes B.pows B.env B.fpOne B.nodes hxn hSx.1 hnz
  have hd : CellIs L fp od (.gp ((G.restrict C.callees).sig (sD y)).entry) := by
    rw [hentry]; exact nodeIs_cellIs B.lay B.lanes B.pows B.env B.fpOne B.nodes hxn hSx.1 hnd
  obtain ⟨pv, hq, hpK, hret⟩ := frameOk_spec B hxn hSx.1 hfr
  obtain ⟨hB, hψ⟩ := factsAt_holds B.lay B.lanes B.pows B.env B.fpOne B.nodes hκ B.entry hxn hSx.1 hfx
  obtain ⟨hPre, hname, hna, hnr, hargs, hst, hpr⟩ :=
    pre_of_callOk CE B.pows hB hψ (CE.pre.append (posts_pb hpo hpb)) (fun _ _ h ↦ by simp at h)
      (fun _ _ h ↦ by simp at h) hgood hco hq hpK
  obtain ⟨k2, hk2, hO, hPost, hs2⟩ :=
    call_step B.fetch hw hc (gp_ne_zero e0 fp) hd hq hret hPre (CE.restrict _) (by omega) hkx
  obtain ⟨hle, hst2⟩ := straight_spec B.spine hstr
  obtain ⟨k3, hk3, hS3, hs3, hh3⟩ := seen_straight_holds B.lay B.lanes B.pows B.env B.fpOne B.nodes B.fetch hle hst2
    (hSx.hop B.lay hO (hop_succ x)) (by rw [← Nat.add_assoc]; exact hs2)
  obtain ⟨-, hls⟩ := loadsTo_spec hld
  have hld' : ∀ j (hj : j < (rets.map D.cellAt).length), ∃ v, L.read (fp * addressOfIndex (rets.map D.cellAt)[j]) = some v ∧
      L.read (pv.limb 0 * addressOfIndex (2 + (args.map D.cellAt).length + j)) = some v := fun j hj ↦ by
    rw [List.length_map] at hj ⊢
    obtain ⟨h1, h2, h3, hins⟩ := hls j hj
    have := hh3 _ (by omega) h3 _ (hins ▸ lane_code B.lanes (B.lanes.1 ▸ h2))
    rw [List.getElem_map]
    simpa using deref_word this hq
  -- past the call, its callee's bounds after hold
  have hpo' : Posts D P L fp G C (q + 1) := by
    intro q0 f' a' r' c0 h0 h1 h2
    by_cases hlt : q0 < q
    · exact hpo q0 f' a' r' c0 h0 hlt (by omega)
    obtain rfl : q0 = q := by omega
    obtain ⟨he, rfl⟩ := atL_unique hat h0
    injection he with e1 e2 e3
    subst e2 e3
    rw [List.map_append]
    exact postBnd_sound hst hld' (fun p hp ↦ by have := hpr p hp; rw [← hna, ← hnr, List.length_map] at this; simpa using this)
      hPost.2.2
  refine ⟨?_, ahead_go B hb hcb hS3 (by omega) hs3 (hsb ▸ hA) hpo'⟩
  have hσ := val_eq_valG (L := L) (fp := fp) hcells
  have hrets : (rets.map D.cellAt).map (wd L fp) = frameWords L (pv.limb 0) (2 + args.length) rets.length := by
    have := words_eq (L := L) (fp := fp) (cs := rets.map D.cellAt) (fp' := pv.limb 0) (o := 2 + args.length)
      fun j hj ↦ by simpa using hld' j hj
    rwa [List.length_map] at this
  rw [List.length_map] at hna hargs
  have e1 : args.map (valG L fp C) = frameWords L (pv.limb 0) 2 ((G.restrict C.callees).sig (sD y)).nargs := by
    rw [← hσ, ← hna, ← hargs, List.map_map]; rfl
  have e2 : rets.map (valG L fp C) =
      frameWords L (pv.limb 0) (2 + ((G.restrict C.callees).sig (sD y)).nargs) ((G.restrict C.callees).sig (sD y)).nret := by
    rw [← hσ, ← hna, ← hnr, ← hrets, List.map_map]; rfl
  rw [e1, e2, hname]
  exact hPost.rl

/-- A conditional call resumes past its anchor. -/
theorem ctlOk_callIf_lo {st : LCert.St} {q y lo : ℕ} {v : V} {f : String} {args : List V}
    (h : D.ctlOk G C st q y (.callIf v f args) = some lo) : lo = sAnchor y + 1 := by
  simp only [LCert.ctlOk, seqN_eq] at h
  split at h
  · obtain ⟨_, -, h⟩ := bindO_eq_some h
    exact (okThen_some h).2.symm
  · cases h

/-- **What the walk gives a conditional call's transfer**, at position `q` of context `c` in
segment `i`: its check in a state of the block, at cut `i`, the bounds it keeps after earlier calls;
the block's run ahead from past the anchor; a tail call (record kind `6`) followed by `ret []`, the
block's atoms resting before past its anchor. -/
@[expose] def CallIfObl (D : LCert) (P : Spots) (G : Glob) (C : Cert) (i : ℕ) (c : Ctx) (q : ℕ) (v : V) (f : String) (args : List V) (rest : List Stmt) : Prop :=
  ∃ st, D.Good st ∧ st.c = c ∧ st.b = sBlk (D.recAt q) ∧ st.ci = i ∧
    D.ctlOk G C st q (D.recAt q) (.callIf v f args) = some (sAnchor (D.recAt q) + 1) ∧
    D.PbFrom G C P.body q st.pb ∧ Ahead D P i (sBlk (D.recAt q)) (q + 1) rest (sAnchor (D.recAt q) + 1) ∧
    (sKind (D.recAt q) = 6 → (∃ rest', rest = .ret [] :: rest') ∧ P.al i (sBlk (D.recAt q)) ≤ sAnchor (D.recAt q) + 1)

/-- **A conditional call's transfer**: the run goes straight to its anchor; on a zero condition it
falls through to `x + 1`; otherwise it enters the callee, whose postcondition is the call relation,
and comes back to `x + 1`, or, a tail call, returns from the function to its caller, the block
finished. -/
theorem callIf_ok (B : Base D code L fp entry C.facts) (hκ : κ ≤ 32) (CE : SegEnv G L fp C i Kb Prog cert A)
    (hinj : CtxInj D) (hcells : ∀ v : V, D.cellAt v = C.locs.getD v.idx 0) {nargs : ℕ} {main : Bool}
    (hhdr : D.nargs = nargs ∧ D.nret = C.nret ∧ D.main = main) {e q : ℕ} {c : Ctx} {rest : List Stmt} {v : V}
    {f : String} {args : List V} (hat : AtL (bodyCtx P.body) 0 P.body q (.callIf v f args) c)
    (hk7 : sKind (D.recAt q) ≠ 7)
    (hnext : ∀ s rest', rest = s :: rest' → AtL (bodyCtx P.body) 0 P.body (q + 1) s c)
    (hob : CallIfObl D P G C i c q v f args rest) :
    StmtOk (RL Prog L cert A) L.read (valG L fp C) (RetW L fp C nargs main Kb) (RunR D code P L fp entry Kb G C i)
      (FinR D code P L fp entry i) c e q rest (.callIf v f args) := by
  intro ⟨b, o, k, hb, hcb, hS, hkb, hk, hstop, hpo⟩
  obtain ⟨st, hg, hsc, hsb, hci, hok, hpb, hA, htail⟩ := hob
  obtain rfl := blk_eq hinj hg hat hsc hb hcb
  have hstop' := stop_ctl (fun _ ↦ Stmt.noConfusion) hk7 hstop
  obtain ⟨k', hk', hSx, hkx⟩ := B.straight hstop'.1 hstop'.2 hS hk
  set y := D.recAt q
  set x := sAnchor y with hxdef
  simp only [LCert.ctlOk, seqN_eq] at hok
  split at hok
  case h_2 => cases hok
  rename_i oc od q' hjx
  obtain ⟨⟨Bk, ψ⟩, hfx, hok⟩ := bindO_eq_some hok
  obtain ⟨hok, -⟩ := okThen_some hok
  simp only [Bool.and_eq_true, Nat.beq_eq] at hok
  obtain ⟨⟨⟨-, hoc⟩, hnd⟩, hkind⟩ := hok
  have hxn := anchorJump_lt hjx
  obtain ⟨hw, -⟩ := anchorJump_spec B.lanes (B.lanes.1 ▸ hxn) hjx
  obtain ⟨hB, hψ⟩ := factsAt_holds B.lay B.lanes B.pows B.env B.fpOne B.nodes hκ B.entry hxn hSx.1 hfx
  have hbnd : BndHolds L fp (LCert.bndAt C st q) := CE.pre.append (posts_pb hpo hpb)
  have hd := nodeIs_cellIs B.lay B.lanes B.pows B.env B.fpOne B.nodes hxn hSx.1 hnd
  obtain ⟨k1, cv, d, f0, rfl, hO, hc, hd', hf', hcK, -, -, hs⟩ := step_jump B.fetch hw hkx
  have hσ : valG L fp C v = cv := by
    simp only [valG, ← hcells, ← hoc, wd, hc, Option.getD_some]
  have hS1 := hSx.hop B.lay hO (hop_succ x)
  have back : ∀ k2, k2 ≤ k1 → SafeReached guestProgram L k2 ⟨addressOfIndex (entry + (x + 1)), fp⟩ →
      RunR D code P L fp entry Kb G C i c (q + 1) rest :=
    fun k2 hk2 hs2 ↦ ahead_go B hb hcb hS1 (by omega) hs2 (hsb ▸ hA) (posts_succ hpo hat fun _ _ _ ↦ Stmt.noConfusion)
  have hwc : cv ≠ 0 → wd L fp oc ≠ 0 := fun h ↦ by rw [wd_of hc]; exact h
  by_cases h6 : sKind y = 6
  · rw [Layout.beq_t h6, Bool.cond_true] at hkind
    simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at hkind
    obtain ⟨⟨⟨⟨⟨⟨⟨hfr, hal⟩, -⟩, -⟩, -⟩, hgood⟩, hentry⟩, htk⟩ := hkind
    obtain ⟨⟨rest', rfl⟩, hal'⟩ := htail h6
    have hf : CellIs L fp q' (.fpg (sA y)) := nodeIs_cellIs B.lay B.lanes B.pows B.env B.fpOne B.nodes hxn hSx.1 hfr
    -- a taken tail call: the callee from the next frame, back to this function's caller
    have taken : cv ≠ 0 → ∃ k2 < k1, ∃ r, retRegs L fp = some r ∧ SafeReached guestProgram L k2 r ∧
        RL Prog L cert A f (args.map (valG L fp C)) [] ∧ C.nret = 0 ∧ main = false ∧ C.post = [] := by
      intro hc0
      obtain ⟨hpre, hregs, hwords, hname, hna, hnr, hDnr, hmain, hpost⟩ :=
        tail_spec CE B.pows hB hψ hci hbnd hgood (hwc hc0) htk
      simp only [hc0, ↓reduceIte] at hs
      unfold CellIs at hd hf
      rw [← hentry] at hd
      obtain rfl := Option.some.inj (hd'.symm.trans hd)
      obtain rfl := Option.some.inj (hf'.symm.trans hf)
      simp only [Sym.val, limb_ofK0] at hs
      obtain ⟨k2, hk2, r, hr, hPost, hs2⟩ := CE.restrict _ _ k1 (by omega) hpre hs
      rw [hregs] at hr
      have h1 := hPost.rl
      rw [hnr, frameWords_zero, ← hna, ← hwords, ← hname, List.map_map] at h1
      exact ⟨k2, hk2, r, hr, hs2, by rw [← val_eq_valG hcells]; exact h1, hhdr.2.1 ▸ hDnr, hhdr.2.2 ▸ hmain, hpost⟩
    refine ⟨hσ ▸ hcK, fun h0 ↦ by obtain ⟨-, -, -, -, -, h, -⟩ := taken (hσ ▸ h0); exact h, ?_⟩
    by_cases hc0 : cv = 0
    · simp only [hc0, ↓reduceIte] at hs
      exact .inl (back k1 le_rfl (by rw [← Nat.add_assoc]; exact hs))
    · obtain ⟨k2, hk2, r, hr, hs2, -, hnret, hmain, hpost⟩ := taken hc0
      obtain ⟨rr, hrr, hrb⟩ := anchorJump_spec B.lanes (B.lanes.1 ▸ hxn) hjx |>.2
      have hcs : (D.lay.blk st.b).cs ≤ x := by
        have := (Layout.run_range B.lay hrr).1; rw [hrb] at this; exact this
      have hret := hnext _ _ rfl
      refine .inr ⟨⟨rest', rfl⟩, ⟨⟨_, [], c, (at_in hret).1, (at_in hret).2, hret⟩, st.b, x, hb, hcb, hcs, hS1,
        fun w r hr h1 h2 ↦ ?_⟩, ⟨by rw [hnret]; rfl, fun _ ↦ ⟨k2, by omega, r, hr, hs2⟩, by rw [hpost]; intro p hp; simp at hp⟩⟩
      rw [← hsb] at hal'
      exact absurd h2 (by omega)
  · rw [Layout.beq_f h6, Bool.cond_false] at hkind
    simp only [Bool.and_eq_true, List.isEmpty_iff] at hkind
    obtain ⟨⟨⟨-, hfr⟩, hco⟩, -⟩ := hkind
    unfold LCert.calleeOk at hco
    rw [Bool.and_eq_true, Bool.and_eq_true, Nat.beq_eq, hci] at hco
    obtain ⟨⟨hgood, hentry⟩, hco⟩ := hco
    obtain ⟨pv, hq, hpK, hret⟩ := frameOk_spec B hxn hSx.1 hfr
    rw [← hentry] at hd
    -- a taken call returns to `x + 1`
    have taken : cv ≠ 0 → ∃ k2 ≤ k1, RL Prog L cert A f (args.map (valG L fp C)) [] ∧
        SafeReached guestProgram L k2 ⟨addressOfIndex (entry + x + 1), fp⟩ := by
      intro hc0
      obtain ⟨hPre, hname, hna, hnr, hargs, -, -⟩ := pre_of_callOk CE B.pows hB hψ hbnd
        (fun a b h ↦ neAt_sound hB h (hwc hc0)) (fun _ _ h ↦ by simp at h) hgood hco hq hpK
      obtain ⟨k2, hk2, -, hPost, hs2⟩ := call_step B.fetch hw hc hc0 hd hq hret hPre (CE.restrict _) (by omega) hkx
      have h1 := hPost.rl
      rw [← hnr, frameWords_zero] at h1
      rw [List.length_map] at hna hargs
      rw [← hna, ← hargs, ← hname, List.map_map] at h1
      exact ⟨k2, by omega, by rw [← val_eq_valG hcells]; exact h1, hs2⟩
    refine ⟨hσ ▸ hcK, fun h0 ↦ by obtain ⟨-, -, h, -⟩ := taken (hσ ▸ h0); exact h, .inl ?_⟩
    by_cases hc0 : cv = 0
    · simp only [hc0, ↓reduceIte] at hs
      exact back k1 le_rfl (by rw [← Nat.add_assoc]; exact hs)
    · obtain ⟨k2, hk2, -, hs2⟩ := taken hc0
      exact back k2 (by omega) (by rw [← Nat.add_assoc]; exact hs2)

end

end LeanVM.Guest.Local
