/-
  LeanVM.Compiler.Check.Complete.Frame.Step

  What the check of an atom gives.
-/

module

public import LeanVM.Compiler.Check.Complete.Frame.Inv

/-!
# The pieces of an atom's check

`Step`: what a check of an atom gives. `AtomSpec`: the check of an atom is right.
-/

namespace LeanVM.Compiler.CheckC

open LeanVM.Parameters LeanVM.Core LeanVM.Semantics LeanVM.Compiler.Complete
open LeanVM.Core.Memory hiding Inst

@[expose] public section

/-- What the walk takes of the instance. -/
structure InstOK (e : Env) (I : Inst) : Prop extends EnvOK e I where
  kconst : ∀ x y z, I.kw (.const x y z) = Core.word x y z
  rd : ∃ rd, I.Rd rd
  hRd : ∀ rd, I.Rd rd → ∀ ev ∈ I.es, evNT rd I.σ ev
  /-- The path's frame addresses are those of their runs. -/
  haddr : ∀ q ∈ addrs I.es, I.σ q.1 = ofK (addressOfIndex (I.fp + (cellP I.locs q.2).getD 0))

/-- From the state `st` with the placed statements `ps` to `st1` with `ps1`: the instructions passed hold, the words
fixed grow, and the values `vs` are in their cells. -/
def Step (I : Inst) (Φ : PF) (ps : List PStmt) (st1 : CSt) (ps1 : List PStmt) (vs : List V) : Prop :=
  ∃ ops Φ1, ps = ops ++ ps1 ∧ Le Φ Φ1 ∧ Inv I st1 Φ1 ∧ Ops I Φ1 ops ∧ ∀ v ∈ vs, Good I Φ1 v

section

variable {e : Env} {I : Inst} {st st1 : CSt} {Φ : PF} {ps ps1 : List PStmt}

theorem same2_iff {x y a b : ℕ} : same2 x y a b = true ↔ (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
  simp [same2, Nat.beq_eq]

theorem defV_ok (hE : EnvOK e I) (h : Inv I st Φ) {v : V} (hv : defV e st v = some st1) :
    ∃ Φ1, Le Φ Φ1 ∧ Inv I st1 Φ1 ∧ Good I Φ1 v := by
  unfold defV at hv
  split at hv
  · next c hc =>
    rw [Bool.cond_eq_ite] at hv
    split at hv
    · next hf =>
      cases hv
      rw [Bool.and_eq_true] at hf
      obtain ⟨Φ1, h1, h2, h3⟩ := h.wr hE hf.2 (I.σ v)
      have hg : Good I Φ1 v := .of_cell (cellV_loc hE hc) h3
      exact ⟨Φ1, h1, h2.know hf.1 hg, hg⟩
    · cases hv
  · cases hv

theorem needV_ok (hE : EnvOK e I) (h : Inv I st Φ) {v : V} (hv : needV e st v = some st1) :
    ∃ Φ1, Le Φ Φ1 ∧ Inv I st1 Φ1 ∧ Good I Φ1 v := by
  unfold needV at hv
  rw [Bool.cond_eq_ite] at hv
  split at hv
  · next hk =>
    cases hv
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hk
    exact ⟨Φ, Le.refl _, h, kc_good hE h hn⟩
  · exact defV_ok hE h hv

theorem needVs_ok (hE : EnvOK e I) : ∀ (vs : List V) (st : CSt) (Φ : PF), Inv I st Φ →
    needVs e vs st = some st1 → ∃ Φ1, Le Φ Φ1 ∧ Inv I st1 Φ1 ∧ ∀ v ∈ vs, Good I Φ1 v
  | [], st, Φ, h, hv => by cases hv; exact ⟨Φ, Le.refl _, h, fun _ h => nomatch h⟩
  | v :: vs, st, Φ, h, hv => by
    unfold needVs at hv
    split at hv
    · next st2 h2 =>
      obtain ⟨Φ1, a1, a2, a3⟩ := needV_ok hE h h2
      obtain ⟨Φ2, b1, b2, b3⟩ := needVs_ok hE vs st2 Φ1 a2 hv
      exact ⟨Φ2, a1.trans b1, b2, fun w hw => (List.mem_cons.mp hw).elim (fun h => h ▸ a3.mono b1) (b3 w)⟩
    · cases hv

theorem allKnown_ok (h : Inv I st Φ) : ∀ (vs : List V), allKnown st vs = true → ∀ v ∈ vs, Good I Φ v
  | [], _, _, hv => nomatch hv
  | w :: ws, hk, v, hv => by
    unfold allKnown at hk
    rw [Bool.and_eq_true] at hk
    rcases List.mem_cons.mp hv with rfl | hv
    · exact known_good h hk.1
    · exact allKnown_ok h ws hk.2 v hv

theorem hitAt_ok (h : Inv I st Φ) {c : ℕ} {p : Def → Bool} (hc : hitAt st c p = true) :
    ∃ x, DefOK I Φ c x ∧ p x = true := by
  unfold hitAt at hc
  split at hc
  · next x hx => exact ⟨x, h.d c x hx, hc⟩
  · cases hc

theorem inCell_ok (hE : EnvOK e I) (h : Inv I st Φ) {v : V} {n : ℕ} (hc : inCell e st v n = true) :
    I.locs[v]? = some (.cell n) ∧ Φ n = some (I.σ v) := by
  unfold inCell at hc
  split at hc
  · next m hm => rw [← Nat.eq_of_beq_eq_true hc]; exact kc_loc hE h hm
  · cases hc

theorem byDef_ok (hE : EnvOK e I) (h : Inv I st Φ) {d : V} {hit : ℕ → Def → Bool} {hd : ℕ → LOp → Bool}
    (hhit : ∀ c x, DefOK I Φ c x → hit c x = true → Φ c = some (I.σ d))
    (hhd : ∀ c o, Φ c = some (I.σ d) → hd c o = true → ∀ Ψ, Ext Φ Ψ → OpW I Ψ o)
    (hb : byDef e st ps d hit hd = some (st1, ps1)) : Step I Φ ps st1 ps1 [d] := by
  unfold byDef at hb
  split at hb
  · cases hb
  next c hc =>
  have hl := cellV_loc hE hc
  rw [Bool.cond_eq_ite] at hb
  split at hb
  · next ht =>
    cases hb
    rw [Bool.and_eq_true] at ht
    obtain ⟨hcn, ht⟩ := ht
    obtain ⟨x, hx, ht⟩ := hitAt_ok h ht
    have hg : Good I Φ d := .of_cell hl (hhit c x hx ht)
    exact ⟨[], Φ, rfl, Le.refl _, h.know hcn hg, Ops.nil _ _, by simpa using hg⟩
  · rw [Bool.cond_eq_ite] at hb
    split at hb
    · next hk =>
      have h2 : Φ c = some (I.σ d) := (known_good h hk).held hl
      split at hb
      · next hh o ps2 =>
        rw [Bool.cond_eq_ite] at hb
        split at hb
        · next ho =>
          cases hb
          exact ⟨[.op hh o], Φ, rfl, Le.refl _, h, Ops.cons (hhd c o h2 ho) (Ops.nil _ _),
            by simpa using Good.of_cell hl h2⟩
        · cases hb
      · cases hb
    · cases hb

/-- A division: `σ d = σ a · σ b` with `b` new. -/
theorem divA_ok (hE : EnvOK e I) (h : Inv I st Φ) {d a b : V} (hs : I.σ d = I.σ a * I.σ b)
    (hb : divA e st ps d a b = some (st1, ps1)) : Step I Φ ps st1 ps1 [d, a, b] := by
  unfold divA at hb
  split at hb
  · next B hh x y z ps2 hbc =>
    rw [Bool.cond_eq_ite] at hb
    split at hb
    · next hc =>
      cases hb
      simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq] at hc
      obtain ⟨hd, hxy, hcn, hf⟩ := hc
      obtain ⟨Φ1, h1, h2, h3⟩ := h.wr hE hf (I.σ b)
      have hg : Good I Φ1 b := .of_cell (cellV_loc hE hbc) h3
      obtain ⟨gd, gd2⟩ := atCell_ok hE h hd
      have ga : Good I Φ a := hxy.elim (fun h1 => (atCell_ok hE h h1.1).1) fun h1 => (atCell_ok hE h h1.1).1
      refine ⟨[.op hh (.mul x y z)], Φ1, rfl, h1, h2.know hcn hg, Ops.cons (fun Ψ hΨ => ?_) (Ops.nil _ _), ?_⟩
      · show Complete.fw I Ψ z = _
        rw [h2.fw (h1 _ _ gd2) hΨ, hs]
        rcases hxy with ⟨g1, rfl⟩ | ⟨g1, rfl⟩
        · rw [h2.fw (h1 _ _ (atCell_ok hE h g1).2) hΨ, h2.fw h3 hΨ]
        · rw [h2.fw (h1 _ _ (atCell_ok hE h g1).2) hΨ, h2.fw h3 hΨ, mul_comm]
      · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨gd.mono h1, ga.mono h1, hg⟩
    · cases hb
  · cases hb

theorem Step.vals {vs ws : List V} (h : Step I Φ ps st1 ps1 vs) (hw : ∀ Φ1, Le Φ Φ1 → (∀ v ∈ vs, Good I Φ1 v) →
    ∀ v ∈ ws, Good I Φ1 v) : Step I Φ ps st1 ps1 ws :=
  let ⟨ops, Φ1, h1, h2, h3, h4, h5⟩ := h
  ⟨ops, Φ1, h1, h2, h3, h4, hw Φ1 h2 h5⟩

end

/-- The check `ck` of the atom `a` is right: the instructions it passes hold on every frame with the words fixed, the
values `a` names are in their cells, the state after is true. -/
def AtomSpec (ck : Env → CSt → List PStmt → Option (CSt × List PStmt)) (a : Atom) : Prop :=
  ∀ {e : Env} {I : Inst} {st st1 : CSt} {Φ : PF} {ps ps1 : List PStmt}, InstOK e I → Inv I st Φ → Ev.atom a ∈ I.es →
    (∀ v ∈ atomUses a, v ∉ I.tmps) → (∀ t ∈ atomTmps a, t ∈ I.tmps) → ck e st ps = some (st1, ps1) →
    Step I Φ ps st1 ps1 (atomUses a)

end
end LeanVM.Compiler.CheckC
