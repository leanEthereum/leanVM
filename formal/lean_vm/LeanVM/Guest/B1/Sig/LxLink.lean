/-
  LeanVM.Guest.B1.Sig.LxLink

  A segment of a core body linked to commands of a reference function, in pieces.
-/

module

public import LeanVM.Guest.Ref.Link

/-!
# A segment, linked in pieces

`Map.check` links a whole function. A check inline in a loop (`verify_lean_xmss` in `main_loop2`)
is a segment of its body: statements that fall through to the rest of the body. `Map.Chain Ks P Q`
says that piece `i` of the segment answers piece `i` of the commands exactly (`Map.segOk`), from
the known values `Ks[i]` (bit sets), leaving those of `Ks[i + 1]` known.

* `Map.chain_fwd`: a valuation of the core values under which the segment holds before `next`
  gives the names their owners' words (`Map.rho`), which satisfy the commands, and `next` holds;
* `Map.chain_bwd`: a valuation of the names satisfying the commands gives the core values their
  terms' words (`Map.sig`), under which the segment holds before any true `next`;
* `Map.chain_of`: the chain from its pieces read by index, each its own kernel check.
-/

namespace LeanVM.Guest.Ref

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core

@[expose] public section

variable {X : Type} [DecidableEq X] {C : CallRel} {rd : Reader} {m : Map X}

/-- Pieces of a segment against pieces of commands: piece `i` answers its commands exactly from the
known values `Ks[i]`, leaving those of `Ks[i + 1]` known. -/
def Map.Chain (m : Map X) : List Nat → List (List Stmt) → List (List (Cmd X)) → Prop
  | _, [], [] => True
  | K :: K' :: Ks, ss :: P, rs :: Q => m.segOk K K' ss rs = true ∧ Map.Chain m (K' :: Ks) P Q
  | _, _, _ => False

private theorem segOk_eq {K Kc : Nat} {ss : List Stmt} {rs : List (Cmd X)}
    (h : m.segOk K Kc ss rs = true) : ∃ k, m.stmts K ss rs = some (k, []) ∧ k &&& Kc = Kc := by
  unfold Map.segOk at h
  split at h
  exacts [⟨_, ‹_›, by simpa using h⟩, by cases h]

omit [DecidableEq X] in
private theorem known_mono {σ : Val} {K Kc : Nat} (h : K &&& Kc = Kc) (hK : m.Known σ K) :
    m.Known σ Kc :=
  ⟨hK.1, fun k hk => hK.2 k (by
    rw [← h, Nat.testBit_and] at hk; exact ((Bool.and_eq_true _ _).mp hk).1)⟩

/-- **A segment that holds satisfies its commands**, on its names' owners' words. -/
theorem Map.chain_fwd {σ : Val} {kret : List E → Prop} :
    ∀ (Ks : List Nat) (P : List (List Stmt)) (Q : List (List (Cmd X))) (next : Prop),
      m.Chain Ks P Q → m.Known σ (Ks.headD 0) → Stmt.HoldsList C rd σ P.flatten next kret →
      Cmd.SatList rd (m.rho σ) Q.flatten ∧ next
  | _, [], [], next, _, _, hb => ⟨Cmd.satList_nil, hb⟩
  | K :: K' :: Ks, ss :: P, rs :: Q, next, h, hK, hb => by
    obtain ⟨k, hs, hk⟩ := segOk_eq h.1
    rw [List.flatten_cons, holdsList_append] at hb
    obtain ⟨hK', hn, i⟩ := Map.stmts_fwd kret ss _ _ _ _ _ hs hK hb
    obtain ⟨hr, hn'⟩ := Map.chain_fwd (K' :: Ks) P Q next h.2 (known_mono hk hK') hn
    exact ⟨by rw [List.flatten_cons, Cmd.satList_append]; exact ⟨i Cmd.satList_nil, hr⟩, hn'⟩
  | [], _ :: _, _, _, h, _, _ | [_], _ :: _, _, _, h, _, _ | _, [], _ :: _, _, h, _, _
  | _ :: _ :: _, _ :: _, [], _, h, _, _ => by simp [Map.Chain] at h

/-- **Commands satisfied make the segment hold**, on the core values' terms' words. -/
theorem Map.chain_bwd {ρ : X → E} {kret : List E → Prop} :
    ∀ (Ks : List Nat) (P : List (List Stmt)) (Q : List (List (Cmd X))) (next : Prop),
      m.Chain Ks P Q → Cmd.SatList rd ρ Q.flatten → next →
      Stmt.HoldsList C rd (m.sig ρ) P.flatten next kret
  | _, [], [], next, _, _, hn => hn
  | K :: K' :: Ks, ss :: P, rs :: Q, next, h, hs, hn => by
    obtain ⟨k, hst, -⟩ := segOk_eq h.1
    rw [List.flatten_cons, Cmd.satList_append] at hs
    rw [List.flatten_cons, holdsList_append]
    exact Map.stmts_bwd kret ss _ _ _ _ _ hst hs.1 fun _ => Map.chain_bwd (K' :: Ks) P Q next h.2 hs.2 hn
  | [], _ :: _, _, _, h, _, _ | [_], _ :: _, _, _, h, _, _ | _, [], _ :: _, _, h, _, _
  | _ :: _ :: _, _ :: _, [], _, h, _, _ => by simp [Map.Chain] at h

/-- `Map.Chain` from its pieces read by index. -/
theorem Map.chain_of :
    ∀ (n : Nat) (Ks : List Nat) (P : List (List Stmt)) (Q : List (List (Cmd X))),
      Ks.length = n + 1 → P.length = n → Q.length = n →
      (∀ i < n, m.segOk (Ks.getD i 0) (Ks.getD (i + 1) 0) (P.getD i []) (Q.getD i []) = true) →
      m.Chain Ks P Q
  | 0, Ks, P, Q, _, hP, hQ, _ => by
    rw [List.length_eq_zero_iff.mp hP, List.length_eq_zero_iff.mp hQ]
    rcases Ks with _ | ⟨_, _ | _⟩ <;> simp [Map.Chain]
  | n + 1, K :: K' :: Ks, ss :: P, rs :: Q, hK, hP, hQ, hs =>
    ⟨by simpa using hs 0 (by omega), Map.chain_of n (K' :: Ks) P Q (by simpa using hK)
      (by simpa using hP) (by simpa using hQ) fun i hi => by simpa using hs (i + 1) (by omega)⟩
  | n + 1, [], _, _, hK, _, _, _ | n + 1, [_], _, _, hK, _, _, _ => by simp at hK
  | n + 1, _ :: _ :: _, [], _, _, hP, _, _ => by simp at hP
  | n + 1, _ :: _ :: _, _ :: _, [], _, _, hQ, _ => by simp at hQ

/-- The bit set of a list of value numbers. -/
def bitsOf (l : List Nat) : Nat := l.foldr (fun k K => Nat.lor K (Nat.shiftLeft 1 k)) 0

end
end LeanVM.Guest.Ref
