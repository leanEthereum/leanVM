module

public import LeanVM.Pcs.Complete.Coupling
public import LeanVM.Protocol.Whir.Complete.Levels

/-!
# The moves of an honest script beside a leanPCS program

`Follows` (`Coupling.lean`) composes along `bind` (`Follows.bind`). A stock program lifted to the
leanPCS language (`PcsProgram.lift`) that reads and samples only (`NoOpen`) is followed by every
script that follows it in the stock sense (`follows_lift`), which brings leanVM's simulations of
the sumcheck, the scalar lists and the query sampler (`LeanVM.Protocol.Whir.Complete`). A commitment,
an opening and a proof of work followed by the query sampler are met here.
-/

@[expose] public section

namespace LeanPcs.Complete

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Prover (Script)

@[simp] theorem PcsProgram.liftM_eq {α : Type} (p : VerifierProgram α) :
    (liftM p : PcsProgram α) = PcsProgram.lift p := rfl

namespace Follows

variable {α β γ δ : Type}

/-- A weaker result relation. -/
theorem mono {R R' : Commits → α → β → Prop} (hR : ∀ cs a b, R cs a b → R' cs a b) :
    ∀ (H : Script α) (P : PcsProgram β) (cs : Commits), Follows R H P cs → Follows R' H P cs := by
  intro H
  induction H with
  | ret a => intro P cs h; cases P <;> simp_all [Follows]
  | send x k ih => intro P cs h; cases P <;> simp_all [Follows]
  | sample k ih => intro P cs h; cases P <;> simp_all [Follows]
  | grind k ih => intro P cs h; cases P <;> simp_all [Follows]
  | commit W k ih => intro P cs h; cases P <;> simp_all [Follows]
  | query k ih =>
    intro P cs h
    cases P <;> simp only [Follows] at h ⊢
    obtain ⟨C, h1, hq, h2⟩ := h
    exact ⟨C, h1, hq, ih _ _ _ h2⟩

/-- **Simulations compose along `bind`.** -/
theorem bind {R' : Commits → α → β → Prop} {R : Commits → γ → δ → Prop}
    {F : α → Script γ} {G : β → PcsProgram δ}
    (hk : ∀ cs a b, R' cs a b → Follows R (F a) (G b) cs) :
    ∀ (H : Script α) (P : PcsProgram β) (cs : Commits), Follows R' H P cs →
      Follows R (H.bind F) (P.bind G) cs := by
  intro H
  induction H with
  | ret a =>
    intro P cs h
    cases P <;> simp only [Follows] at h
    exact hk _ _ _ h
  | send x k ih =>
    intro P cs h
    cases P <;> simp only [Follows] at h
    exact ih _ _ h
  | sample k ih =>
    intro P cs h
    cases P <;> simp only [Follows] at h
    exact fun c ↦ ih c _ _ (h c)
  | grind k ih =>
    intro P cs h
    cases P <;> simp only [Follows] at h
    obtain ⟨⟨k'', rfl⟩, h⟩ := h
    exact ⟨⟨_, rfl⟩, ih _ _ h⟩
  | commit W k ih =>
    intro P cs h
    cases P <;> simp only [Follows] at h
    exact ih _ _ h
  | query k ih =>
    intro P cs h
    cases P <;> simp only [Follows] at h
    obtain ⟨C, h1, hq, h2⟩ := h
    exact ⟨C, h1, hq, ih _ _ _ h2⟩

/-- Bind with the intermediate commitments and results pinned down. -/
theorem bind_of {R' : Commits → α → β → Prop} {R : Commits → γ → δ → Prop}
    {F : α → Script γ} {G : β → PcsProgram δ} {H : Script α} {P : PcsProgram β} {cs : Commits}
    (h : Follows R' H P cs) (hk : ∀ cs a b, R' cs a b → Follows R (F a) (G b) cs) :
    Follows R (H >>= F) (P >>= G) cs :=
  bind hk H P cs h

end Follows

/-! ## Stock programs that read and sample -/

/-- A stock program that only reads, samples and returns. -/
def NoOpen {β : Type} : VerifierProgram β → Prop
  | .ret _ => True
  | .read k => ∀ x, NoOpen (k x)
  | .sample k => ∀ c, NoOpen (k c)
  | _ => False

/-- **A stock simulation of a program that reads and samples is a leanPCS one**, the commitments
untouched. -/
theorem follows_lift {α β : Type} {R' : Whir.Complete.Commits → α → β → Prop}
    {R : Commits → α → β → Prop} (cs' : Whir.Complete.Commits) (cs : Commits)
    (hR : ∀ a b, R' cs' a b → R cs a b) :
    ∀ (H : Script α) (P : VerifierProgram β), NoOpen P → Whir.Complete.Follows R' H P cs' →
      Follows R H (PcsProgram.lift P) cs := by
  intro H
  induction H with
  | ret a =>
    intro P hn h
    cases P <;> simp only [Whir.Complete.Follows, NoOpen] at h hn
    exact hR _ _ h
  | send x k ih =>
    intro P hn h
    cases P <;> simp only [Whir.Complete.Follows, NoOpen] at h hn
    exact ih _ (hn x) h
  | sample k ih =>
    intro P hn h
    cases P <;> simp only [Whir.Complete.Follows, NoOpen] at h hn
    exact fun c ↦ ih c _ (hn c) (h c)
  | grind k ih =>
    intro P hn h
    cases P <;> simp only [Whir.Complete.Follows, NoOpen] at h hn
  | commit W k ih =>
    intro P hn h
    cases P <;> simp only [Whir.Complete.Follows, NoOpen] at h hn
  | query k ih =>
    intro P hn h
    cases P <;> simp only [Whir.Complete.Follows, NoOpen] at h hn

theorem noOpen_bind {β γ : Type} {f : β → VerifierProgram γ} (hf : ∀ b, NoOpen (f b)) :
    ∀ P : VerifierProgram β, NoOpen P → NoOpen (P.bind f)
  | .ret b, _ => hf b
  | .read k, h => fun x ↦ noOpen_bind hf (k x) (h x)
  | .sample k, h => fun c ↦ noOpen_bind hf (k c) (h c)
  | .fail, h | .grind _ _, h | .commit _ _ _ _, h | .query _ _ _, h => h.elim

theorem noOpen_ret {β : Type} (b : β) : NoOpen (VerifierProgram.ret b) := trivial

theorem noOpen_readScalars : ∀ n, NoOpen (VerifierProgram.readScalars n)
  | 0 => trivial
  | n + 1 => by
    intro x
    exact noOpen_bind (fun _ ↦ noOpen_ret _) _ (noOpen_readScalars n)

theorem noOpen_sampleChallenges : ∀ n, NoOpen (VerifierProgram.sampleChallenges n)
  | 0 => trivial
  | n + 1 => by
    intro x
    exact noOpen_bind (fun _ ↦ noOpen_ret _) _ (noOpen_sampleChallenges n)

theorem noOpen_sumcheckRoundPoly (count : Nat) (claim : E) :
    ∀ mode, NoOpen (sumcheckRoundPoly count claim mode)
  | none => by
    intro x
    exact noOpen_bind (fun _ ↦ noOpen_ret _) _ (noOpen_readScalars _)
  | some _ => noOpen_bind (fun _ ↦ noOpen_ret _) _ (noOpen_readScalars _)

theorem noOpen_sumcheck (count : Nat) : ∀ (modes : List (Option E)) (claim : E),
    NoOpen (sumcheck claim count modes)
  | [], _ => trivial
  | mode :: modes, claim => by
    simp only [sumcheck, VerifierProgram.bind_eq, VerifierProgram.pure_eq]
    refine noOpen_bind (fun message ↦ ?_) _ (noOpen_sumcheckRoundPoly count claim mode)
    intro c
    exact noOpen_bind (fun _ ↦ noOpen_ret _) _ (noOpen_sumcheck count modes _)

theorem noOpen_sampleQueriesAux (depth : Nat) : ∀ fuel rem,
    NoOpen (sampleQueriesAux depth fuel rem)
  | 0, rem => trivial
  | fuel + 1, rem => by
    by_cases h0 : rem = 0
    · simp [sampleQueriesAux, h0, NoOpen]
    · simp only [sampleQueriesAux, h0, ite_false, VerifierProgram.bind_eq,
        VerifierProgram.pure_eq, VerifierProgram.sampleChallenge, VerifierProgram.bind]
      exact fun _ ↦ noOpen_bind (fun _ ↦ noOpen_ret _) _ (noOpen_sampleQueriesAux depth fuel _)

end LeanPcs.Complete

end
