/-
  LeanVM.Guest.B1.Sig.Segments

  A segment of a function's body, linked piece by piece to reference commands.
-/

module

public import LeanVM.Guest.Ref.Link
import LeanVM.Core.Lemmas

/-!
# A segment's link, assembled

The signature checks are inline in `main`'s loops, and each segment's link (`LeanVM.Guest.Ref.Link`) is checked in
pieces, each from the values that the one before leaves known (`SegsOk`). Assembled (`SegLink`), the segment holds as
its commands: forward, the names' words (`Map.rho`) satisfy them (`SegLink.fwd`); backward, names that satisfy them
make the segment hold of their values' words (`Map.sig`, `SegLink.bwd`).
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Guest.Ref

public section

variable {X : Type} [DecidableEq X] (m : Map X)

/-- Pieces of a block from piece `j` on, calls allowed, piece `i` answering its commands exactly
from the known values `Kf i`, leaving those of `Kf (i + 1)` known. -/
def SegsOk (Kf : ℕ → ℕ) : ℕ → List (List Stmt) → List (List (Cmd X)) → Prop
  | _, [], [] => True
  | j, p :: P, q :: Q => m.segOk (Kf j) (Kf (j + 1)) p q = true ∧ SegsOk Kf (j + 1) P Q
  | _, _, _ => False

theorem segsOk_of (Kf : ℕ → ℕ) : ∀ (n j : ℕ) (P : List (List Stmt)) (Q : List (List (Cmd X))),
    P.length = n → Q.length = n →
    (∀ i < n, m.segOk (Kf (j + i)) (Kf (j + i + 1)) (P.getD i []) (Q.getD i []) = true) →
    SegsOk m Kf j P Q
  | 0, _, [], [], _, _, _ => trivial
  | n + 1, j, p :: P, q :: Q, hP, hQ, hs =>
    ⟨by simpa using hs 0 (by omega), segsOk_of Kf n (j + 1) P Q (by simpa using hP) (by simpa using hQ)
      fun i hi => by
        have h := hs (i + 1) (by omega)
        rw [show j + (i + 1) = j + 1 + i by omega] at h
        simpa using h⟩

variable {C : CallRel} {rd : Reader}

/-- **Pieces that check hold as their commands**, calls under `C`: from the known values, the rest
of the body holds and the names' words satisfy the commands. -/
theorem segs_fwd {σ : Val} {Kf : ℕ → ℕ} {rest : List Stmt} {next : Prop} {kret : List E → Prop} :
    ∀ (j : ℕ) (P : List (List Stmt)) (Q : List (List (Cmd X))), SegsOk m Kf j P Q →
      m.Known σ (Kf j) → Stmt.HoldsList C rd σ (P.flatten ++ rest) next kret →
      Stmt.HoldsList C rd σ rest next kret ∧ Cmd.SatListC C rd (m.rho σ) Q.flatten
  | _, [], [], _, _, hb => ⟨by simpa using hb, trivial⟩
  | j, p :: P, q :: Q, h, hK, hb => by
    obtain ⟨hs, hr⟩ := h
    obtain ⟨k, hk, hkc⟩ := Map.segOk_eq (m := m) hs
    rw [List.flatten_cons, List.append_assoc, holdsList_append] at hb
    obtain ⟨hK', hn, i⟩ := Map.stmts_fwd (m := m) kret p _ _ _ _ _ hk hK hb
    obtain ⟨h1, h2⟩ := segs_fwd (j + 1) P Q hr (Map.known_mono (m := m) hkc hK') hn
    exact ⟨h1, by rw [List.flatten_cons, Cmd.satListC_append]; exact ⟨i Cmd.satListC_nil, h2⟩⟩
  | _, [], _ :: _, h, _, _ | _, _ :: _, [], h, _, _ => h.elim

/-- **Pieces that check, backward**, calls under `C`: commands that hold make the pieces hold of
the words' values (`Map.sig`) before any `rest` that does. -/
theorem segs_bwd {ρ : X → E} {Kf : ℕ → ℕ} {rest : List Stmt} {next : Prop} {kret : List E → Prop} :
    ∀ (j : ℕ) (P : List (List Stmt)) (Q : List (List (Cmd X))), SegsOk m Kf j P Q →
      Cmd.SatListC C rd ρ Q.flatten → Stmt.HoldsList C rd (m.sig ρ) rest next kret →
      Stmt.HoldsList C rd (m.sig ρ) (P.flatten ++ rest) next kret
  | _, [], [], _, _, hr => by simpa using hr
  | j, p :: P, q :: Q, h, hs, hr => by
    obtain ⟨hs0, hrP⟩ := h
    obtain ⟨k, hk, -⟩ := Map.segOk_eq (m := m) hs0
    rw [List.flatten_cons, Cmd.satListC_append] at hs
    rw [List.flatten_cons, List.append_assoc, holdsList_append]
    exact Map.stmts_bwd (m := m) kret p _ _ _ _ _ hk hs.1 fun _ => segs_bwd (j + 1) P Q hrP hs.2 hr
  | _, [], _ :: _, h, _, _ | _, _ :: _, [], h, _, _ => h.elim

omit [DecidableEq X] in
/-- Blocks without calls, one after the other, call nothing. -/
theorem callsOk_flatten :
    ∀ Q : List (List (Cmd X)), (∀ i < Q.length, Cmd.noCalls (Q.getD i []) = true) →
      Cmd.CallsOk C rd Q.flatten
  | [], _ => trivial
  | q :: Q, h => by
    rw [List.flatten_cons, Cmd.callsOk_append]
    exact ⟨Cmd.callsOk_of_noCalls q (by simpa using h 0 (by simp)),
      callsOk_flatten Q fun i hi => by simpa using h (i + 1) (by simpa using hi)⟩

/-- **A segment `ss` linked to the commands `cs`** by the map `m`, the values of the names `pos` known at its start. -/
structure SegLink [Coded X] (Kf : ℕ → ℕ) (pre : List V) (pos : List (ℕ × X)) (P : List (List Stmt))
    (Q : List (List (Cmd X))) : Prop where
  distinct : distinct m.ent 0 = true
  uses : m.uses 0 pre = some (Kf 0)
  owners : ownersAt m pos = true
  segs : SegsOk m Kf 0 P Q

variable {m} [Coded X] {Kf : ℕ → ℕ} {pre : List V} {pos : List (ℕ × X)} {P : List (List Stmt)}
  {Q : List (List (Cmd X))} {rest : List Stmt} {next : Prop} {kret : List E → Prop}

theorem SegLink.owner (h : SegLink m Kf pre pos P Q) {p : ℕ × X} (hp : p ∈ pos) : m.e p.1 = (.v p.2, true) := by
  have := List.all_eq_true.mp h.owners p hp
  split at this
  · rename_i x he
    rw [← of_decide_eq_true this]
    exact he
  · cases this

/-- **A linked segment holds as its commands**: whenever it holds of `σ` before `rest`, `rest` holds, the names' words
satisfy the commands (calls under `C`), and the starting names take their values' words. -/
theorem SegLink.fwd (h : SegLink m Kf pre pos P Q) {σ : Val}
    (hb : Stmt.HoldsList C rd σ (P.flatten ++ rest) next kret) :
    Stmt.HoldsList C rd σ rest next kret ∧ Cmd.SatListC C rd (m.rho σ) Q.flatten ∧
      ∀ p ∈ pos, m.rho σ p.2 = σ (.n p.1) := by
  have hK0 : m.Known σ 0 := ⟨fun _ _ => Map.rho_owner h.distinct σ, fun k hk => by simp at hk⟩
  obtain ⟨h1, h2⟩ := segs_fwd m 0 _ _ h.segs (Map.uses_fwd h.uses hK0).1 hb
  exact ⟨h1, h2, fun p hp => Map.rho_owner h.distinct σ (h.owner hp)⟩

/-- **A linked segment, backward**: names satisfying the commands (calls under `C`) make it hold of their values' words
before any `rest` that does. -/
theorem SegLink.bwd (h : SegLink m Kf pre pos P Q) {ρ : X → E} (hs : Cmd.SatListC C rd ρ Q.flatten)
    (hr : Stmt.HoldsList C rd (m.sig ρ) rest next kret) :
    Stmt.HoldsList C rd (m.sig ρ) (P.flatten ++ rest) next kret :=
  segs_bwd m 0 _ _ h.segs hs hr

/-- The starting values' words are their names'. -/
theorem SegLink.sig_pre (h : SegLink m Kf pre pos P Q) {ρ : X → E} {p : ℕ × X} (hp : p ∈ pos) :
    m.sig ρ (.n p.1) = ρ p.2 := by
  show (m.e p.1).1.eval ρ = ρ p.2
  rw [h.owner hp]
  rfl

end
end LeanVM.Guest.B1.Sig
