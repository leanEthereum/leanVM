module

public import LeanVM.Privacy.Coordinates
import Mathlib.Data.List.Basic

/-!
# Reading sumcheck messages backwards

A list of packets records the coordinates retained in the algebraic comparison. The
old coordinates and challenges in them come from the tape. The terminal claim can
come from the array at the cut. `recover` returns an incoming claim and the exact
list of ordinary proof scalars. The packet list need never appear in a proof.
-/

@[expose] public section

namespace LeanVM.Privacy.Coordinates

open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Prover

noncomputable section

/-- The coordinates retained at a single split. -/
inductive Packet where
  /-- Two pack or segment endpoints at old coordinate `r` and challenge `x`. -/
  | ends (r x a b : E)
  /-- Three positive powers after translating a position polynomial by `x`. -/
  | powers (x b c d : E)
  /-- Two positive powers when `ρ` is a known nonzero root after translation. -/
  | rooted (x ρ c d : E)

/-- Reconstruct the incoming claim and the scalars on the wire at one split. -/
def Packet.restore (e : Packet) (w : E) : E × List E :=
  let cubic := fun x b c d ↦
    let p := translate x w b c d
    (polyEval p 0 + polyEval p 1, wire none p)
  match e with
  | .ends r x a b => (weighted r a b, wire (some r) (pack x a b w))
  | .powers x b c d => cubic x b c d
  | .rooted x ρ c d => cubic x (firstPower ρ w c d) c d

/-- Use the incoming claim from the product polynomial to save the first odd endpoint. -/
def start (r x v a : E) : Packet := .ends r x a (odd r v a)

/-- Retain the endpoints of the cofactor without the old equality factor. -/
def endpoints (r x : E) (p : List E) : Packet := .ends r x (polyEval p 0) (polyEval p 1)

/-- The one-entry first split expands to the same packet as an ordinary split. -/
theorem start_eq {r : E} (hr : r ≠ 0) (x : E) (p : List E) :
    start r x (weighted r (polyEval p 0) (polyEval p 1)) (polyEval p 0) = endpoints r x p := by
  rw [start, odd_weighted hr, endpoints]

/-- Keep two or three powers according to the public root rule. -/
def shifted (x : E) (root : Option E) (p : List E) : Packet :=
  let c := p.getD 2 0 + x * p.getD 3 0
  let d := p.getD 3 0
  match root with
  | none => .powers x (p.getD 1 0 + x ^ 2 * d) c d
  | some ρ => .rooted x ρ c d

/-- An interior challenge permits exact reconstruction at a pack or segment split. -/
theorem restore_endpoints (r x : E) (p : List E) (hp : p.length = 3)
    (hx : x * (1 + x) ≠ 0) :
    (endpoints r x p).restore (polyEval p x) =
      (weighted r (polyEval p 0) (polyEval p 1), wire (some r) p) := by
  obtain ⟨a, b, c, rfl⟩ := List.length_eq_three.mp hp
  have h0 : polyEval [a, b, c] 0 = a := by simp [polyEval]
  rw [endpoints, Packet.restore, h0, pack_eval hx]

/-- Exact reconstruction at a position split, with an optional known root. -/
theorem restore_shifted (x : E) (root : Option E) (p : List E) (hp : p.length = 4)
    (hz : ∀ ρ ∈ root, ρ ≠ 0 ∧ polyEval p (x + ρ) = 0) :
    (shifted x root p).restore (polyEval p x) =
      (polyEval p 0 + polyEval p 1, wire none p) := by
  obtain ⟨a, b, c, d, rfl⟩ := List.length_eq_four.mp hp
  cases root with
  | none =>
    change (Packet.powers x (b + x ^ 2 * d) (c + x * d) d).restore _ = _
    simp only [Packet.restore, translate_twice]
  | some ρ =>
    obtain ⟨hn, hv⟩ := hz ρ rfl
    have ht := (translate_eval x a b c d ρ).trans hv
    change (Packet.rooted x ρ (c + x * d) d).restore _ = _
    simp only [Packet.restore, firstPower_root hn
      (show polyEval [_, _, _, _] ρ = 0 from ht), translate_twice]

/-- Read packets from last to first. Accumulate ordinary scalars in proof order. -/
def recover : List Packet → E → E × List E
  | [], w => (w, [])
  | e :: es, w =>
    let tail := recover es w
    let head := e.restore tail.1
    (head.1, head.2 ++ tail.2)

/-- Two consecutive portions can be reconstructed separately at the shared claim. -/
theorem recover_append {es fs : List Packet} {v u w : E} {ys zs : List E}
    (he : recover es u = (v, ys)) (hf : recover fs w = (u, zs)) :
    recover (es ++ fs) w = (v, ys ++ zs) := by
  induction es generalizing v ys with
  | nil =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    exact hf
  | cons e es ih =>
    have ⟨a, bs, ha⟩ : ∃ a bs, recover es u = (a, bs) := ⟨_, _, rfl⟩
    have h := ih ha
    simp only [recover, ha, Prod.mk.injEq] at he
    simp only [List.cons_append, recover, h, he.1, ← he.2, List.append_assoc]

end

end LeanVM.Privacy.Coordinates
