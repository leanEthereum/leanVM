/-
  Snark.Compiler.Bcs.Cert

  The invalid-state certificate of an IOP's verifier from its round-by-round knowledge soundness
  and an agreement after extraction.
-/

module

public import Theory.Snark.Compiler.Bcs
public import Snark.Rom.SpecRules.Cert
public import Iop.RoundByRound.Flip

/-!
# The certificate of a round-by-round knowledge-sound IOP

From the state function `St` of the accepting program (`Iop.KnowledgeSound`) and the agreement's
specification `S` (`Iop.AgreesAfter`), the invalid-state certificate `cert` of the verifier
(`CertG`, `Iop/RoundByRound/Prog.lean`): until the extractor `E` finds a witness at a prefix
that is empty or ends in a prover move (`Ext`), the invalid state is the state `0`; from then on
it is `S`'s invalid state. Prover moves preserve the invalid state: the state `0` is kept, and
where a move makes `E` find its first witness, `S`'s invalid state holds (`AgreesAfter`). A group
of challenges adds no such prefix (`ext_of_noMoves`), so it leaves the state function's invalid
state with at most the flip probability of the accepting program (`esc_le_flipProb`) and `S`'s
with at most `S`'s potential (`Spec.esc_le`). At an acceptance in an invalid state the run is
good: past the first witness by `S`'s postcondition, before it not at all, the state being `1`
there. The escape bounds, discounted by the proof of work before their group, are within `εmax`
(`cert_bound`): the flip probability at a prefix where `E` finds no witness by round-by-round
knowledge soundness, `S`'s potential by `S`'s bound.
-/

namespace Snark.Bcs

open Common.Parameters Iop Iop.VerifierProgram
open scoped ENNReal

@[expose] public section

variable {X : Type} {W : X → Type} (I : Iop X W)

/-- `E` finds a witness at a prefix of `h` that is empty or ends in a prover move. -/
def Ext (x : X) (E : List Ev → Option (W x)) (h : List Ev) : Prop :=
  ∃ h', h' <+: h ∧ (h' = [] ∨ EndsMove h') ∧ ∃ w, E h' = some w ∧ I.rel x w

variable {I}

theorem Ext.append {x : X} {E : List Ev → Option (W x)} {h : List Ev} (hE : Ext I x E h)
    (m : List Ev) : Ext I x E (h ++ m) := by
  obtain ⟨h', hp, hb, hw⟩ := hE
  exact ⟨h', hp.trans (List.prefix_append _ _), hb, hw⟩

/-- **Challenges and openings add no witness**: the prefixes past `h` that are empty or end in a
prover move are `h`'s. -/
theorem ext_of_noMoves {x : X} {E : List Ev → Option (W x)} {h m : List Ev} (hm : NoMoves m)
    (hE : Ext I x E (h ++ m)) : Ext I x E h := by
  obtain ⟨h', hp, hb, hw⟩ := hE
  rcases List.prefix_or_prefix_of_prefix hp (List.prefix_append h m) with hh | hh
  · exact ⟨h', hh, hb, hw⟩
  · obtain ⟨m', rfl⟩ := hh
    rcases eq_or_ne m' [] with rfl | hne
    · exact ⟨h, by simp, by simpa using hb, by simpa using hw⟩
    · have hm' : NoMoves m' := fun e he ↦
        hm e (((List.prefix_append_right_inj h).1 hp).subset he)
      rcases hb with hb | hb
      · exact absurd hb (by simp [hne])
      · exact absurd ((endsMove_append hne).1 hb) (hm'.not_endsMove hne)

/-- **A move that makes `E` find a witness makes it find its first.** -/
theorem firstWitness_of_move {x : X} {E : List Ev → Option (W x)} {h : List Ev} {e : Ev}
    (hn : ¬ Ext I x E h) (hE : Ext I x E (h ++ [e])) :
    I.FirstWitness x E (h ++ [e]) := by
  obtain ⟨h', hp, hb, hw⟩ := hE
  rcases List.prefix_concat_iff.1 hp with rfl | hp'
  · refine ⟨hw, fun h'' hp'' hne hb'' hw'' ↦ hn ⟨h'', ?_, hb'', hw''⟩⟩
    rcases List.prefix_concat_iff.1 hp'' with h1 | h1
    · exact absurd h1 hne
    · exact h1
  · exact absurd ⟨h', hp', hb, hw⟩ hn

/-- At the empty history, a witness is the first. -/
theorem firstWitness_nil {x : X} {E : List Ev → Option (W x)} (hE : Ext I x E []) :
    I.FirstWitness x E [] := by
  obtain ⟨h', hp, -, hw⟩ := hE
  obtain rfl := List.prefix_nil.1 hp
  exact ⟨hw, fun h'' hp'' hne _ _ ↦ hne (List.prefix_nil.1 hp'')⟩

/-! ## Escapes -/

/-- **The escape of a group depends on the invalid state along the group only.** -/
theorem esc_congr {D D' : List Ev → Prop} : ∀ (p : VerifierProgram Bool) (h : List Ev),
    (∀ m, NoMoves m → (D (h ++ m) ↔ D' (h ++ m))) → esc D h p = esc D' h p
  | .sample k, h, hD => by
    simp only [esc]
    congr 1
    refine Finset.sum_congr rfl fun c _ ↦ esc_congr (k c) _ fun m hm ↦ ?_
    have hm' : NoMoves (Ev.sample c :: m) := by
      intro e he
      rcases List.mem_cons.1 he with rfl | he
      · simp [EndsMove]
      · exact hm e he
    simpa using hD _ hm'
  | .query i ps k, h, hD => by
    simp only [esc]
    split
    · rename_i rows _
      refine esc_congr (k rows) _ fun m hm ↦ ?_
      have hm' : NoMoves (Ev.query rows :: m) := by
        intro e he
        rcases List.mem_cons.1 he with rfl | he
        · simp [EndsMove]
        · exact hm e he
      simpa using hD _ hm'
    · rfl
  | .ret true, h, hD | .read _, h, hD | .grind _ _, h, hD | .commit _ _ _ _, h, hD => by
    have h0 := hD [] noMoves_nil
    simp only [List.append_nil] at h0
    simp only [esc]
    by_cases hd : D h
    · rw [ite_eq_left hd, ite_eq_left (h0.1 hd)]
    · rw [ite_eq_right hd, ite_eq_right (mt h0.2 hd)]
  | .ret false, _, _ => by simp [esc]
  | .fail, _, _ => by simp [esc]

/-- **The escape from the state `0` is at most the flip probability** of the accepting
program. -/
theorem esc_le_flipProb (St : List Ev → Prop) : ∀ (p : VerifierProgram Bool) (h : List Ev),
    esc (fun h' ↦ ¬ St h') h p ≤
      flipProb St [] (p.bind fun b ↦ VerifierProgram.require (b = true)) h
  | .sample k, h => by
    simp only [esc, VerifierProgram.bind, flipProb]
    gcongr with c
    exact esc_le_flipProb St (k c) _
  | .query i ps k, h => by
    simp only [esc, VerifierProgram.bind, flipProb, List.nil_append]
    rcases answer h i ps with _ | rows
    · exact zero_le
    · exact esc_le_flipProb St (k rows) _
  | .ret true, h => by
    simp only [esc, ret_bind, VerifierProgram.require, ↓reduceIte, flipProb]
    split_ifs <;> simp_all
  | .read _, h | .grind _ _, h | .commit _ _ _ _, h => by
    simp only [esc, VerifierProgram.bind, flipProb]
    split_ifs <;> simp_all
  | .ret false, _ => by simp [esc]
  | .fail, _ => by simp [esc]

/-! ## The certificate -/

variable {x : X} {E : List Ev → Option (W x)} (St : StateFunction (I.accepts x) [] False)
  {Good : List Ev → Prop} {εmax : ℝ≥0∞}
  (S : Spec (I.verifier x) (fun _ ↦ False) (fun b h ↦ b = false ∨ Good h) εmax 0 0)
  (hfirst : ∀ h, (I.verifier x).Reach [] h → (h = [] ∨ EndsMove h) → I.FirstWitness x E h →
    S.Invalid [] h)

open Classical in
/-- **The invalid state**: the state `0` until `E` finds a witness, `S`'s invalid state from then
on. -/
noncomputable def certInvalid (h : List Ev) : Prop :=
  if Ext I x E h then S.Invalid [] h else ¬ St.St h

open Classical in
/-- **The escape bound**: `S`'s past a witness; before, the flip probability of the accepting
program at a reachable boundary at state `0`. -/
noncomputable def certε (h : List Ev) : ℝ≥0∞ :=
  if Ext I x E h then S.certε h else
    if (I.verifier x).Reachable h ∧ Boundary h ∧ ¬ St.St h then
      flipVCont St.St 0 [] (I.accepts x) h
    else 0

theorem accepts_after {h : List Ev} {q : VerifierProgram Bool} (ha : (I.verifier x).after h = some q) :
    (I.accepts x).after h = some (q.bind fun b ↦ VerifierProgram.require (b = true)) :=
  after_bind_of_after _ _ _ ha

theorem accepts_reach {h : List Ev} (hr : (I.verifier x).Reachable h) : (I.accepts x).Reach [] h :=
  reach_bind_of_reach _ (reach_nil_iff.2 hr)

include hfirst in
/-- A prover move preserves the invalid state. -/
theorem certInvalid_move {h : List Ev} {e : Ev} (hr : (I.verifier x).Reachable (h ++ [e]))
    (he : EndsMove [e]) (hS : S.Invalid [] h → S.Invalid [] (h ++ [e])) (hD : certInvalid (E := E) St S h) :
    certInvalid (E := E) St S (h ++ [e]) := by
  unfold certInvalid at hD ⊢
  by_cases hE : Ext I x E h
  · rw [ite_eq_left hE] at hD
    rw [ite_eq_left (hE.append _)]
    exact hS hD
  · rw [ite_eq_right hE] at hD
    by_cases hE' : Ext I x E (h ++ [e])
    · rw [ite_eq_left hE']
      exact hfirst _ (reach_nil_iff.2 hr) (.inr ((endsMove_append (List.cons_ne_nil _ _)).2 he))
        (firstWitness_of_move hE hE')
    · rw [ite_eq_right hE']
      exact St.move (accepts_reach hr) he hD

include hfirst in
/-- **The invalid-state certificate** of the verifier. -/
noncomputable def cert : CertG (I.verifier x) Good where
  Invalid := certInvalid (E := E) St S
  ε := certε (E := E) St S
  read {h k} c hl ha hD := certInvalid_move St S hfirst (.read c hl ha) (by simp [EndsMove])
    (S.read c (reach_nil_iff.2 hl) ha) hD
  grind {h b k} hl ha hD := certInvalid_move St S hfirst (.grind hl ha) (by simp [EndsMove])
    (S.grind (reach_nil_iff.2 hl) ha) hD
  commit {h ht w r k} word hl ha hw hD := certInvalid_move St S hfirst (.commit word hl ha hw)
    (by simp [EndsMove]) (S.commit word (reach_nil_iff.2 hl) ha hw) hD
  group {h p} hl hb ha _ hD := by
    unfold certInvalid at hD
    unfold certε
    by_cases hE : Ext I x E h
    · rw [ite_eq_left hE] at hD
      rw [ite_eq_left hE]
      have hc : (I.verifier x).Reachable h ∧ Boundary h ∧ S.Invalid [] h := ⟨hl, hb, hD⟩
      rw [esc_congr (D := certInvalid (E := E) St S) (D' := S.Invalid []) p h fun m _ ↦ by
        show certInvalid (E := E) St S (h ++ m) ↔ _
        unfold certInvalid
        rw [ite_eq_left (hE.append m)]]
      simp only [Spec.certε, hc]
      exact Spec.esc_le S p hl ha
    · rw [ite_eq_right hE] at hD
      rw [ite_eq_right hE, ite_eq_left ⟨hl, hb, hD⟩,
        esc_congr (D := certInvalid (E := E) St S) (D' := fun h' ↦ ¬ St.St h') p h fun m hm ↦ by
          show certInvalid (E := E) St S (h ++ m) ↔ _
          unfold certInvalid
          rw [ite_eq_right fun h' ↦ hE (ext_of_noMoves hm h')],
        flipVCont_of_after (accepts_after ha), flipProbCont_zero]
      exact esc_le_flipProb St.St p h
  final {h} hl ha hD := by
    unfold certInvalid at hD
    by_cases hE : Ext I x E h
    · rw [ite_eq_left hE] at hD
      simpa using S.post (reach_nil_iff.2 hl) ha hD
    · rw [ite_eq_right hE] at hD
      refine absurd (St.full (a := ()) (accepts_reach hl) ?_) hD
      rw [accepts_after ha]
      simp [VerifierProgram.require]

theorem cert_invalid_nil : (cert St S hfirst).Invalid [] := by
  show certInvalid (E := E) St S []
  unfold certInvalid
  split_ifs with hE
  · exact hfirst [] .nil (.inl rfl) (firstWitness_nil hE)
  · exact fun h ↦ St.empty.1 h

/-- **The certificate's bound**: every escape bound, discounted by the proof of work before its
group, is within `εmax`, for errors `ε` within `εmax` and proofs of work of at most `64` bits. -/
theorem cert_bound {ε : List Ev → ℝ≥0∞} (hε : ∀ l, ε l ≤ εmax)
    (hR : ∀ {l : List Ev} {q : VerifierProgram Unit}, (I.accepts x).Reach [] l →
      (l = [] ∨ EndsMove l) → (I.accepts x).after l = some q → ¬ St.St l →
      ε l < grindDiscount l * flipProb St.St [] q l → ∃ w, E l = some w ∧ I.rel x w)
    (hstart : S.Invalid [] [] → S.V [] [] ≤ εmax)
    (hg : ∀ h, (I.verifier x).Reachable h → grindBits h ≤ 64) (h : List Ev) :
    (2 : ℝ≥0∞)⁻¹ ^ min (grindBits h) 64 * (cert St S hfirst).ε h ≤ εmax := by
  show _ * certε St S h ≤ εmax
  unfold certε
  by_cases hE : Ext I x E h
  · rw [ite_eq_left hE]
    unfold Spec.certε
    split_ifs with hc
    · obtain ⟨hl, hb, hD⟩ := hc
      rw [min_eq_left (hg h hl)]
      rcases eq_or_ne h [] with rfl | hne
      · simpa [grindBits] using hstart hD
      · exact S.bound (reach_nil_iff.2 hl) hne ((endsMove_iff_boundary hne).2 hb) hD
    · simp
  · rw [ite_eq_right hE]
    split_ifs with hc
    · obtain ⟨hl, hb, hn⟩ := hc
      obtain ⟨q, hq⟩ := (reach_nil_iff.2 hl).after_isSome
      have hb' : h = [] ∨ EndsMove h := by
        rcases eq_or_ne h [] with rfl | hne
        · exact .inl rfl
        · exact .inr ((endsMove_iff_boundary hne).2 hb)
      rw [flipVCont_of_after (accepts_after hq), flipProbCont_zero]
      refine le_trans (not_lt.1 fun hlt ↦ hE ⟨h, List.prefix_refl h, hb', ?_⟩) (hε h)
      exact hR (accepts_reach hl) hb' (accepts_after hq) hn hlt
    · simp

end

end Snark.Bcs
