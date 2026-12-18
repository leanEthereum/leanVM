module

public import LeanVM.Pcs.Zk.Steps.TrimGood
public import LeanVM.Protocol.LeanVMRpm
import Common.Keccak

/-!
# The prover's sponge in a run with the freshness flag down

A run of a computation of the Merkle-lazy game with the flag (`Reach`) keeps `Inv` (the answers of
`F` are at recorded inputs, and the state is good while the flag is down) and only extends the
state (`Ext`): `reach_inv`.

In a run that ends with the flag down, the prover's sponge (`duplex`, `absorb`, `squeeze`,
`absorbNonce`) stays at a node of `F` (`SpOK`), and every challenge it draws is the challenge of an
answer of `F` (`FChal`), which is not zero.
-/

@[expose] public section

namespace LeanPcs.Zk

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.RpmVcv
open OracleComp OracleSpec
open scoped ENNReal

/-! ## Runs with the flag -/

/-- The Merkle-lazy game's oracles with one state and the freshness flag. -/
noncomputable abbrev flagImpl : QueryImpl LSpec (StateT (RomState × Bool) ProbComp) :=
  withFlag flatImpl violation

/-- **A run of `X` from `st` can end at `z`**: its value, the last state and the flag. -/
def Reach {α : Type} (X : OracleComp LSpec α) (st : RomState × Bool)
    (z : α × (RomState × Bool)) : Prop :=
  z ∈ support ((simulateQ flagImpl X).run st)

/-- A run of a value ends there. -/
theorem reach_pure {α : Type} {a : α} {st : RomState × Bool} {z : α × (RomState × Bool)} :
    Reach (pure a) st z ↔ z = (a, st) := by
  simp [Reach]

/-- A run of a bind is a run of its first part, then one of its continuation. -/
theorem reach_bind {α β : Type} {X : OracleComp LSpec α} {f : α → OracleComp LSpec β}
    {st : RomState × Bool} {z : β × (RomState × Bool)} :
    Reach (X >>= f) st z ↔ ∃ y, Reach X st y ∧ Reach (f y.1) y.2 z := by
  simp only [Reach, simulateQ_bind, StateT.run_bind, mem_support_bind_iff]

/-- A run of one call is a step of the flagged game. -/
theorem reach_query {t : LSpec.Domain} {st : RomState × Bool}
    {z : LSpec.Range t × (RomState × Bool)} :
    Reach (liftM (LSpec.query t)) st z ↔ z ∈ support ((flagImpl t).run st) := by
  simp [Reach]

/-- **What a run keeps**: the answers of `F` are at recorded inputs, and the state is good while
the flag is down. -/
structure Inv (st : RomState × Bool) : Prop where
  keys : FKeys st.1
  good : st.2 = false → Good st.1

/-- **A run extends the state**: the flag is not lowered, and the edges and the answers of `F`
stay. -/
structure Ext (st st' : RomState × Bool) : Prop where
  flag : st'.2 = false → st.2 = false
  edges : st.1.1.edges <:+ st'.1.1.edges
  answers : ∀ x y, st.1.2 (.inr x) = some y → st'.1.2 (.inr x) = some y

/-- A state extends itself. -/
theorem Ext.refl (st : RomState × Bool) : Ext st st :=
  ⟨id, List.suffix_refl _, fun _ _ h ↦ h⟩

/-- Extensions compose. -/
theorem Ext.trans {a b c : RomState × Bool} (h : Ext a b) (h' : Ext b c) : Ext a c :=
  ⟨fun hc ↦ h.flag (h'.flag hc), h.edges.trans h'.edges,
    fun x y hxy ↦ h'.answers x y (h.answers x y hxy)⟩

/-- A state with the same simulator and the same answers of `F` is as good. -/
theorem good_congr {s s' : RomState} (h1 : s'.1 = s.1)
    (h2 : ∀ x, s'.2 (.inr x) = s.2 (.inr x)) (h : Good s) : Good s' where
  keys := fun x hx ↦ by rw [h1]; exact h.keys x (by rwa [h2] at hx)
  nodup := by rw [h1]; exact h.nodup
  chains := fun p hp ↦ by
    rw [h1] at hp
    exact (h.chains p hp).mono (by rw [h1])
  edges := fun x y older hsuf ↦ by
    rw [h1] at hsuf ⊢
    rw [h2]
    exact h.edges x y older hsuf
  nonzero := fun x y hxy ↦ h.nonzero x y (by rwa [h2] at hxy)

/-- **A step keeps `Inv` and extends the state.** -/
theorem step_inv_ext (t : LSpec.Domain) (st : RomState × Bool) (h : Inv st)
    {z : LSpec.Range t × (RomState × Bool)} (hz : z ∈ support ((flagImpl t).run st)) :
    Inv z.2 ∧ Ext st z.2 := by
  obtain ⟨r, hr, rfl⟩ := mem_support_withFlag hz
  by_cases ht : piCost t = 0
  · obtain ⟨h1, h2⟩ := flatImpl_other t ht st.1 hr
    have hviol : violation st.1 r.2 = false := violation_of_edges_eq (by rw [h1])
    refine ⟨⟨(flatImpl_step t st.1 h.keys hr).1, fun hf ↦ ?_⟩,
      ⟨fun hf ↦ ?_, by rw [h1], fun x y hxy ↦ by rw [h2]; exact hxy⟩⟩
    · exact good_congr h1 h2 (h.good (Bool.or_eq_false_iff.mp hf).1)
    · exact (Bool.or_eq_false_iff.mp hf).1
  · obtain ⟨q, rfl⟩ := exists_perm_of_piCost_ne_zero ht
    rw [flatImpl_perm_run, support_map] at hr
    obtain ⟨v, hv, rfl⟩ := hr
    obtain ⟨he, ha⟩ := ext_step _ st.1 h.keys hv
    refine ⟨⟨(simStep_support _ st.1 h.keys hv).1, fun hf ↦ ?_⟩,
      ⟨fun hf ↦ (Bool.or_eq_false_iff.mp hf).1, he, ha⟩⟩
    obtain ⟨hf1, hf2⟩ := Bool.or_eq_false_iff.mp hf
    exact good_step _ st.1 (h.good hf1) hv hf2

/-- **A run keeps `Inv` and extends the state.** -/
theorem reach_inv {α : Type} (X : OracleComp LSpec α) :
    ∀ (st : RomState × Bool) (z : α × (RomState × Bool)), Reach X st z → Inv st →
      Inv z.2 ∧ Ext st z.2 := by
  induction X using OracleComp.inductionOn with
  | pure a =>
    intro st z hz h
    rw [reach_pure] at hz
    subst hz
    exact ⟨h, Ext.refl _⟩
  | query_bind t k ih =>
    intro st z hz h
    obtain ⟨y, hy, hz⟩ := reach_bind.mp hz
    obtain ⟨h1, e1⟩ := step_inv_ext t st h (reach_query.mp hy)
    obtain ⟨h2, e2⟩ := ih y.1 y.2 z hz h1
    exact ⟨h2, e1.trans e2⟩

/-- The first state keeps `Inv`. -/
theorem inv_romInit : Inv (romInit, false) :=
  ⟨good_romInit.keys, fun _ ↦ good_romInit⟩

/-! ## The sponge -/

/-- **A challenge of an answer of `F`.** -/
def FChal (s : RomState) (c : E) : Prop :=
  ∃ x y, s.2 (.inr x) = some y ∧ c = challengeOf (KState.ofRpm y)

/-- **The sponge is at a node of `F`**, and the challenge a grind left it is one of an answer of
`F`. -/
def SpOK (s : RomState) (sp : Sponge) : Prop :=
  GNode s (KState.toRpm sp.state) ∧ ∀ g, sp.ground = some g → FChal s g

/-- A challenge of an answer of `F` stays one on a later state. -/
theorem FChal.mono {st st' : RomState × Bool} {c : E} (h : FChal st.1 c) (he : Ext st st') :
    FChal st'.1 c :=
  let ⟨x, y, hxy, hc⟩ := h
  ⟨x, y, he.answers x y hxy, hc⟩

/-- The sponge stays at a node of `F` on a later state. -/
theorem SpOK.mono {st st' : RomState × Bool} {sp : Sponge} (h : SpOK st.1 sp) (he : Ext st st') :
    SpOK st'.1 sp :=
  ⟨h.1.mono he.edges he.answers, fun g hg ↦ (h.2 g hg).mono he⟩

/-- A challenge of an answer of `F` is not zero on a good state. -/
theorem FChal.ne_zero {s : RomState} {c : E} (h : FChal s c) (hG : Good s) : c ≠ 0 := by
  obtain ⟨x, y, hxy, rfl⟩ := h
  exact hG.nonzero x y hxy

/-- **A call of the permutation one non-final block after a node of `F`**, in a run that ends with
the flag down, is answered by `F`, at a node of `F`. -/
theorem reach_perm {x : KeccakState} {st : RomState × Bool}
    {z : KeccakState × (RomState × Bool)} (hz : Reach (lazyOps.perm x) st z) (h : Inv st)
    (hflag : z.2.2 = false) {r : Common.KState} (hr : GNode st.1 r)
    (hcap : (KState.toRpm x).2 = r.2)
    (hNF : Common.keccakNF (Common.blockTo r (KState.toRpm x))) :
    GNode z.2.1 (KState.toRpm z.1) ∧ FChal z.2.1 (challengeOf z.1) := by
  obtain ⟨r', hr', rfl⟩ := mem_support_withFlag (reach_query.mp hz)
  rw [flatImpl_perm_run, support_map] at hr'
  obtain ⟨v, hv, rfl⟩ := hr'
  obtain ⟨hf1, hf2⟩ := Bool.or_eq_false_iff.mp hflag
  obtain ⟨hg, hF⟩ := gnode_step _ r st.1 (h.good hf1) hr hcap hNF hv hf2
  refine ⟨?_, KState.toRpm x, v.1.1, hF, rfl⟩
  dsimp only
  rw [toRpm_ofRpm]
  exact hg

/-- A call of the permutation at an admissible input after the sponge's state. -/
theorem reach_perm_admissible {x : KeccakState} {st : RomState × Bool}
    {z : KeccakState × (RomState × Bool)} (hz : Reach (lazyOps.perm x) st z) (h : Inv st)
    (hflag : z.2.2 = false) {state : KeccakState} (hstate : GNode st.1 (KState.toRpm state))
    (hadm : AdmissibleVm [state] x) :
    GNode z.2.1 (KState.toRpm z.1) ∧ FChal z.2.1 (challengeOf z.1) := by
  rcases admissible_toRpm hadm with ⟨hcap, hNF⟩ | ⟨y, hy, hcap, hNF⟩
  · exact reach_perm hz h hflag (Or.inl rfl) hcap hNF
  · simp only [List.map_cons, List.map_nil, List.mem_singleton] at hy
    subst hy
    exact reach_perm hz h hflag hstate hcap hNF

/-- **A duplex keeps the sponge at a node of `F`**, and the challenge of its state is one of an
answer of `F`. -/
theorem reach_duplex {sp : Sponge} {st : RomState × Bool} {z : Sponge × (RomState × Bool)}
    (hz : Reach (duplex lazyOps.perm sp) st z) (h : Inv st) (hflag : z.2.2 = false)
    (hsp : SpOK st.1 sp) :
    SpOK z.2.1 z.1 ∧ FChal z.2.1 (challengeOf z.1.state) ∧ z.1.ground = sp.ground := by
  unfold duplex at hz
  obtain ⟨y, hy, hz⟩ := reach_bind.mp hz
  rw [reach_pure] at hz
  subst hz
  obtain ⟨-, he⟩ := reach_inv _ _ _ hy h
  obtain ⟨hg, hc⟩ := reach_perm_admissible hy h hflag hsp.1
    (admissibleVm_duplexInput List.mem_cons_self)
  exact ⟨⟨hg, fun g hg' ↦ (hsp.2 g hg').mono he⟩, hc, rfl⟩

/-- **Absorbing keeps the sponge at a node of `F`.** -/
theorem reach_absorb {sp : Sponge} {x : E} {tag : Nat} {st : RomState × Bool}
    {z : Sponge × (RomState × Bool)} (hz : Reach (absorb lazyOps.perm sp x tag) st z)
    (h : Inv st) (hflag : z.2.2 = false) (hsp : SpOK st.1 sp) : SpOK z.2.1 z.1 := by
  unfold absorb at hz
  dsimp only at hz
  split at hz
  · obtain ⟨y, hy, hz⟩ := reach_bind.mp hz
    rw [reach_pure] at hz
    subst hz
    exact (reach_duplex hy h hflag hsp).1
  · rw [pure_bind, reach_pure] at hz
    subst hz
    exact hsp

/-- **Squeezing draws a challenge of an answer of `F`.** -/
theorem reach_squeeze {sp : Sponge} {st : RomState × Bool}
    {z : (E × Sponge) × (RomState × Bool)} (hz : Reach (squeeze lazyOps.perm sp) st z)
    (h : Inv st) (hflag : z.2.2 = false) (hsp : SpOK st.1 sp) :
    SpOK z.2.1 z.1.2 ∧ FChal z.2.1 z.1.1 := by
  unfold squeeze at hz
  split at hz
  · next c hc =>
    rw [reach_pure] at hz
    subst hz
    exact ⟨⟨hsp.1, fun g hg ↦ by cases hg⟩, hsp.2 c hc⟩
  · obtain ⟨y, hy, hz⟩ := reach_bind.mp hz
    rw [reach_pure] at hz
    subst hz
    obtain ⟨h1, h2, -⟩ := reach_duplex hy h hflag hsp
    exact ⟨h1, h2⟩

/-- **Absorbing a nonce keeps the sponge at a node of `F`.** -/
theorem reach_absorbNonce {sp : Sponge} {nonce : E} {st : RomState × Bool}
    {z : (UInt64 × Sponge) × (RomState × Bool)}
    (hz : Reach (absorbNonce lazyOps.perm sp nonce) st z) (h : Inv st) (hflag : z.2.2 = false)
    (hsp : SpOK st.1 sp) : SpOK z.2.1 z.1.2 := by
  unfold absorbNonce at hz
  obtain ⟨y, hy, hz⟩ := reach_bind.mp hz
  obtain ⟨w, hw, hz⟩ := reach_bind.mp hz
  rw [reach_pure] at hz
  subst hz
  obtain ⟨hi, -⟩ := reach_inv _ _ _ hy h
  obtain ⟨-, he⟩ := reach_inv _ _ _ hw hi
  have hsp1 := reach_absorb hy h (he.flag hflag) hsp
  obtain ⟨h1, h2, -⟩ := reach_duplex hw hi hflag hsp1
  exact ⟨h1.1, fun g hg ↦ by cases hg; exact h2⟩

end LeanPcs.Zk

end
