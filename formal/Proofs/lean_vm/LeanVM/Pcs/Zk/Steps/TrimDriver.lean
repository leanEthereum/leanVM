module

public import LeanVM.Pcs.Zk.Steps.TrimRun
public import LeanVM.Pcs.Zk.Steps.TrimOpenings

/-!
# The Merkle-lazy opening in a run with the freshness flag down

In a run that ends with the flag down, every challenge that the Merkle-lazy environment
(`driveLazy`) answers a sample with is one, or the challenge of an answer of `F` (`DOK`,
`reach_driveLazy`, `reach_interp`). So no challenge of the history of a Merkle-lazy opening is zero
(`reach_lazyProve`).
-/

@[expose] public section

namespace LeanPcs.Zk

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.RpmVcv
open LeanVM.Prover (Script Tree findNonceM)
open LeanPcs.Prover
open OracleComp OracleSpec
open scoped ENNReal

/-- A run of two computations in a row, with what each keeps. -/
theorem reach_bind' {α β : Type} {X : OracleComp LSpec α} {f : α → OracleComp LSpec β}
    {st : RomState × Bool} {z : β × (RomState × Bool)} (hz : Reach (X >>= f) st z)
    (h : Inv st) :
    ∃ y, Reach X st y ∧ Reach (f y.1) y.2 z ∧ Inv y.2 ∧ Ext st y.2 ∧ Ext y.2 z.2 := by
  obtain ⟨y, hy, hz⟩ := reach_bind.mp hz
  obtain ⟨hi, he⟩ := reach_inv _ _ _ hy h
  exact ⟨y, hy, hz, hi, he, (reach_inv _ _ _ hz hi).2⟩

/-- **The driver's state is sound**: its sponge is at a node of `F`, and every challenge of its
history is one, or the challenge of an answer of `F`. -/
structure DOK {A : Type} (s : RomState) (d : LazyDriver A) : Prop where
  sponge : SpOK s d.sponge
  heard : ∀ c ∈ challengesOf d.heard, c = 1 ∨ FChal s c

/-- A sound state stays sound on a later state. -/
theorem DOK.mono {A : Type} {st st' : RomState × Bool} {d : LazyDriver A} (h : DOK st.1 d)
    (he : Ext st st') : DOK st'.1 d :=
  ⟨h.sponge.mono he, fun c hc ↦ (h.heard c hc).imp id fun hf ↦ hf.mono he⟩

/-- The challenges of a history stay those of answers of `F` on a later state. -/
theorem heard_mono {st st' : RomState × Bool} {heard : History}
    (h : ∀ c ∈ challengesOf heard, c = 1 ∨ FChal st.1 c) (he : Ext st st') :
    ∀ c ∈ challengesOf heard, c = 1 ∨ FChal st'.1 c :=
  fun c hc ↦ (h c hc).imp id fun hf ↦ hf.mono he

/-- The driver's state stays sound when it hears a move that is not a sample. -/
theorem dok_hear {A : Type} {s : RomState} (d d' : LazyDriver A) (q : Move Unit) (r : q.Answer)
    (hq : q ≠ .sample) (hsp : SpOK s d'.sponge) (hheard : d'.heard = d.heard)
    (hd : ∀ c ∈ challengesOf d.heard, c = 1 ∨ FChal s c) : DOK s (d'.hear q r) :=
  ⟨hsp, by
    simp only [LazyDriver.hear]
    rw [challengesOf_append_of_ne _ _ _ hq, hheard]
    exact hd⟩

/-- The driver's state stays sound when it hears a sample answered by one, or by the challenge of
an answer of `F`. -/
theorem dok_hear_sample {A : Type} {s : RomState} (d d' : LazyDriver A) (c : E)
    (hsp : SpOK s d'.sponge) (hheard : d'.heard = d.heard)
    (hd : ∀ c ∈ challengesOf d.heard, c = 1 ∨ FChal s c) (hc : c = 1 ∨ FChal s c) :
    DOK s (d'.hear .sample c) :=
  ⟨hsp, by
    simp only [LazyDriver.hear]
    rw [challengesOf_append_sample, hheard]
    intro c' hc'
    rcases List.mem_append.mp hc' with h | h
    · exact hd c' h
    · rw [List.mem_singleton.mp h]
      exact hc⟩

/-- The move `send` keeps the driver's state sound. -/
theorem reach_drive_send {A : Type} (fuel : Nat) (fallback : History → Nat × List Nat) (x : E)
    (d : LazyDriver A) {st : RomState × Bool}
    {z : (Move.Answer (.send x : Move Word) × LazyDriver A) × (RomState × Bool)}
    (hz : Reach ((driveLazy lazyOps fuel fallback (.send x)).run d) st z) (h : Inv st)
    (hflag : z.2.2 = false) (hd : DOK st.1 d) : DOK z.2.1 z.1.2 := by
  simp only [driveLazy, StateT.run] at hz
  split at hz
  · obtain ⟨y, hy, hz, -, he, -⟩ := reach_bind' hz h
    rw [reach_pure] at hz
    subst hz
    exact dok_hear d _ _ _ (by simp) (reach_absorb hy h hflag hd.sponge) rfl
      (heard_mono hd.heard he)
  · rw [reach_pure] at hz
    subst hz
    exact dok_hear d d.stop _ _ (by simp) hd.sponge rfl hd.heard

/-- The move `sample` keeps the driver's state sound. -/
theorem reach_drive_sample {A : Type} (fuel : Nat) (fallback : History → Nat × List Nat)
    (d : LazyDriver A) {st : RomState × Bool}
    {z : (Move.Answer (.sample : Move Word) × LazyDriver A) × (RomState × Bool)}
    (hz : Reach ((driveLazy lazyOps fuel fallback .sample).run d) st z) (h : Inv st)
    (hflag : z.2.2 = false) (hd : DOK st.1 d) : DOK z.2.1 z.1.2 := by
  simp only [driveLazy, StateT.run] at hz
  split at hz
  · obtain ⟨⟨⟨c, sp⟩, st1⟩, hy, hz, -, he, -⟩ := reach_bind' hz h
    dsimp only at hz
    rw [reach_pure] at hz
    subst hz
    obtain ⟨h1, h2⟩ := reach_squeeze hy h hflag hd.sponge
    exact dok_hear_sample d _ c h1 rfl (heard_mono hd.heard he) (Or.inr h2)
  · rw [reach_pure] at hz
    subst hz
    exact dok_hear_sample d d.stop 1 hd.sponge rfl hd.heard (Or.inl rfl)

/-- The move `grind` keeps the driver's state sound. -/
theorem reach_drive_grind {A : Type} (fuel : Nat) (fallback : History → Nat × List Nat)
    (d : LazyDriver A) {st : RomState × Bool}
    {z : (Move.Answer (.grind : Move Word) × LazyDriver A) × (RomState × Bool)}
    (hz : Reach ((driveLazy lazyOps fuel fallback .grind).run d) st z) (h : Inv st)
    (hflag : z.2.2 = false) (hd : DOK st.1 d) : DOK z.2.1 z.1.2 := by
  simp only [driveLazy, StateT.run] at hz
  split at hz
  · obtain ⟨⟨res, st1⟩, hy, hz, hi, he, -⟩ := reach_bind' hz h
    rcases res with _ | n
    · dsimp only at hz
      rw [reach_pure] at hz
      subst hz
      exact dok_hear d _ .grind () (by simp) (hd.sponge.mono he) rfl (heard_mono hd.heard he)
    · dsimp only at hz
      obtain ⟨⟨⟨l, sp⟩, st2⟩, hy2, hz, -, he', -⟩ := reach_bind' hz hi
      dsimp only at hz
      rw [reach_pure] at hz
      have hz2 : z.2 = st2 := by rw [hz]
      rw [hz2] at hflag
      have a1 := hd.sponge.mono he
      have a2 : SpOK st1.1 d.sponge := a1
      have hi' : Inv st1 := hi
      have hsp : SpOK st2.1 sp :=
        reach_absorbNonce (sp := d.sponge) (nonce := n) (st := st1) (z := ((l, sp), st2)) hy2 hi'
          hflag a2
      subst hz
      exact dok_hear d _ .grind () (by simp) hsp rfl (heard_mono hd.heard (he.trans he'))
  · rw [reach_pure] at hz
    subst hz
    exact dok_hear d d.stop _ _ (by simp) hd.sponge rfl hd.heard

/-- The move `commit` keeps the driver's state sound. -/
theorem reach_drive_commit {A : Type} (fuel : Nat) (fallback : History → Nat × List Nat)
    (word : Word) (d : LazyDriver A) {st : RomState × Bool}
    {z : (Move.Answer (.commit word : Move Word) × LazyDriver A) × (RomState × Bool)}
    (hz : Reach ((driveLazy lazyOps fuel fallback (.commit word)).run d) st z) (h : Inv st)
    (hflag : z.2.2 = false) (hd : DOK st.1 d) : DOK z.2.1 z.1.2 := by
  simp only [driveLazy, StateT.run] at hz
  split at hz
  · obtain ⟨y1, hy1, hz, hi1, he1, -⟩ := reach_bind' hz h
    obtain ⟨y2, hy2, hz, hi2, he2, -⟩ := reach_bind' hz hi1
    obtain ⟨y3, hy3, hz, hi3, he3, -⟩ := reach_bind' hz hi2
    obtain ⟨y4, hy4, hz, -, he4, -⟩ := reach_bind' hz hi3
    rw [reach_pure] at hz
    subst hz
    have hsp3 := reach_absorb hy3 hi2 (he4.flag hflag) (hd.sponge.mono (he1.trans he2))
    exact dok_hear d _ (.commit ()) () (by simp) (reach_absorb hy4 hi3 hflag hsp3) rfl
      (heard_mono hd.heard (he1.trans (he2.trans (he3.trans he4))))
  · rw [reach_pure] at hz
    subst hz
    exact dok_hear d d.stop _ _ (by simp) hd.sponge rfl hd.heard

/-- The move `query` keeps the driver's state sound. -/
theorem reach_drive_query {A : Type} (fuel : Nat) (fallback : History → Nat × List Nat)
    (d : LazyDriver A) {st : RomState × Bool}
    {z : (Move.Answer (.query : Move Word) × LazyDriver A) × (RomState × Bool)}
    (hz : Reach ((driveLazy lazyOps fuel fallback .query).run d) st z) (_h : Inv st)
    (hflag : z.2.2 = false) (hd : DOK st.1 d) : DOK z.2.1 z.1.2 := by
  simp only [driveLazy, StateT.run] at hz
  split at hz
  · split at hz <;>
    · rw [reach_pure] at hz
      subst hz
      exact dok_hear d _ .query _ (by simp) hd.sponge rfl hd.heard
  · rw [reach_pure] at hz
    subst hz
    exact dok_hear d d.stop _ _ (by simp) hd.sponge rfl hd.heard

/-- The move `rows` keeps the driver's state sound. -/
theorem reach_drive_rows {A : Type} (fuel : Nat) (fallback : History → Nat × List Nat)
    (opened : List (List K)) (d : LazyDriver A) {st : RomState × Bool}
    {z : (Move.Answer (.rows opened : Move Word) × LazyDriver A) × (RomState × Bool)}
    (hz : Reach ((driveLazy lazyOps fuel fallback (.rows opened)).run d) st z) (h : Inv st)
    (hflag : z.2.2 = false) (hd : DOK st.1 d) : DOK z.2.1 z.1.2 := by
  simp only [driveLazy, StateT.run] at hz
  split at hz
  · split at hz
    · rw [reach_pure] at hz
      subst hz
      exact dok_hear d d.stop _ _ (by simp) hd.sponge rfl hd.heard
    · obtain ⟨y, hy, hz, -, he, -⟩ := reach_bind' hz h
      rw [reach_pure] at hz
      subst hz
      exact dok_hear d _ (.rows opened) () (by simp) (hd.sponge.mono he) rfl
        (heard_mono hd.heard he)
  · rw [reach_pure] at hz
    subst hz
    exact dok_hear d d.stop _ _ (by simp) hd.sponge rfl hd.heard

/-- **A move of the Merkle-lazy environment keeps the driver's state sound**, in a run that ends
with the flag down. -/
theorem reach_driveLazy {A : Type} (fuel : Nat) (fallback : History → Nat × List Nat)
    (q : Move Word) (d : LazyDriver A) {st : RomState × Bool}
    {z : (q.Answer × LazyDriver A) × (RomState × Bool)}
    (hz : Reach ((driveLazy lazyOps fuel fallback q).run d) st z) (h : Inv st)
    (hflag : z.2.2 = false) (hd : DOK st.1 d) : DOK z.2.1 z.1.2 := by
  cases q with
  | send x => exact reach_drive_send fuel fallback x d hz h hflag hd
  | sample => exact reach_drive_sample fuel fallback d hz h hflag hd
  | grind => exact reach_drive_grind fuel fallback d hz h hflag hd
  | commit word => exact reach_drive_commit fuel fallback word d hz h hflag hd
  | query => exact reach_drive_query fuel fallback d hz h hflag hd
  | rows opened => exact reach_drive_rows fuel fallback opened d hz h hflag hd

/-- **The Merkle-lazy environment keeps the driver's state sound** along a script's moves, in a
run that ends with the flag down. -/
theorem reach_interp {A α : Type} (fuel : Nat) (fallback : History → Nat × List Nat)
    (c : Rpm.Free (Move Word) Move.Answer α) :
    ∀ (d : LazyDriver A) (st : RomState × Bool) (z : (α × LazyDriver A) × (RomState × Bool)),
      Reach ((c.interp (driveLazy lazyOps fuel fallback)).run d) st z → Inv st →
        z.2.2 = false → DOK st.1 d → DOK z.2.1 z.1.2 := by
  induction c with
  | pure a =>
    intro d st z hz h hflag hd
    change Reach (pure (a, d)) st z at hz
    rw [reach_pure] at hz
    subst hz
    exact hd
  | query q k ih =>
    intro d st z hz h hflag hd
    rw [Rpm.Free.interp_query, StateT.run_bind] at hz
    obtain ⟨y, hy, hz, hi, -, he2⟩ := reach_bind' hz h
    exact ih y.1.1 y.1.2 y.2 z hz hi hflag
      (reach_driveLazy fuel fallback q d hy h (he2.flag hflag) hd)

/-- **The seed of an opening is a node of `F`**, in a run that ends with the flag down. -/
theorem reach_claimSeed {shape : Shape} {commitment : Commitment} {claim : PcsClaim shape.n}
    {st : RomState × Bool} {z : KeccakState × (RomState × Bool)}
    (hz : Reach (claimSeedWith lazyOps.perm shape commitment claim) st z) (h : Inv st)
    (hflag : z.2.2 = false) : SpOK z.2.1 ⟨z.1, [], none⟩ := by
  unfold claimSeedWith at hz
  obtain ⟨y, -, hz, hi, -, -⟩ := reach_bind' hz h
  obtain ⟨hg, -⟩ := reach_perm_admissible hz hi hflag (state := Vector.replicate 25 0)
    (Or.inl toRpm_zero) (admissibleVm_seedInput _ _ _)
  exact ⟨hg, fun g hg' ↦ by cases hg'⟩

/-- **No zero challenge in a Merkle-lazy opening** whose run ends with the flag down. -/
theorem reach_lazyProve (shape : Shape) (commitment : Commitment) (claim : PcsClaim shape.n)
    (firstLevels : Array (Array Digest256)) (usedWords : List E × List E → Vector K (2 ^ shape.n))
    {st : RomState × Bool} {z : (Option Proof × ProveView) × (RomState × Bool)}
    (hz : Reach (lazyProve lazyOps shape commitment claim firstLevels none usedWords) st z)
    (h : Inv st) (hflag : z.2.2 = false) : (0 : E) ∉ challengesOf z.1.2.heard := by
  unfold lazyProve at hz
  simp only [Option.mapM_none, pure_bind] at hz
  split at hz
  · obtain ⟨⟨ood, st1⟩, -, hz, hi1, -, -⟩ := reach_bind' hz h
    obtain ⟨⟨seed, st2⟩, hy2, hz, hi2, -, -⟩ := reach_bind' hz hi1
    obtain ⟨⟨coins, st3⟩, -, hz, hi3, he3, -⟩ := reach_bind' hz hi2
    obtain ⟨⟨u, st4⟩, -, hz, hi4, he4, -⟩ := reach_bind' hz hi3
    obtain ⟨⟨⟨a, driver⟩, st5⟩, hy5, hz, hi5, he5, e5⟩ := reach_bind' hz hi4
    dsimp only at hy2 hy5 hz hi4 hi5 he3 he4 he5 e5
    have hflag5 : st5.2 = false := e5.flag hflag
    have hseed := reach_claimSeed hy2 hi1 (he3.flag (he4.flag (he5.flag hflag5)))
    have hdok := reach_interp _ _ _ _ _ _ hy5 hi4 hflag5
      ⟨hseed.mono (he3.trans he4), by simp [challengesOf]⟩
    have hzero : (0 : E) ∉ challengesOf driver.heard := fun h0 ↦ by
      rcases hdok.heard 0 h0 with h1 | h1
      · exact zero_ne_one h1
      · exact h1.ne_zero (hi5.good hflag5) rfl
    split at hz
    · rw [reach_pure] at hz
      subst hz
      exact hzero
    · obtain ⟨⟨res, st6⟩, -, hz⟩ := reach_bind.mp hz
      dsimp only at hz
      split at hz <;>
      · rw [reach_pure] at hz
        subst hz
        exact hzero
  · rw [reach_pure] at hz
    subst hz
    simp [challengesOf]

end LeanPcs.Zk

end
