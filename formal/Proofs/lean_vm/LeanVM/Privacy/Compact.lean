module

public import LeanVM.Privacy.LayerScript

/-!
# Public headers and exact retained coordinates

The packet representation stores challenges with the values for convenience.
All headers can be reconstructed from the public tape and root rule. The shortened
list explicitly omits the first odd endpoint. Its inverse uses the product evaluation.
-/

@[expose] public section

namespace LeanVM.Privacy.Coordinates

open LeanVM.Parameters LeanVM.Prover.KeccakGkr LeanVM.Protocol.Verifier

noncomputable section

/-- Public information about one split. -/
inductive Header where
  /-- Equality coordinate and challenge. -/
  | ends (r x : E)
  /-- A plain challenge and the optional translated root. -/
  | powers (x : E) (root : Option E)

/-- Forget the retained values, keeping only the public tape information. -/
def Packet.header : Packet → Header
  | .ends r x _ _ => .ends r x
  | .powers x _ _ _ => .powers x none
  | .rooted x ρ _ _ => .powers x (some ρ)

/-- Retain only the entries needed at one split. -/
def Packet.entries : Packet → List E
  | .ends _ _ a b => [a, b]
  | .powers _ b c d => [b, c, d]
  | .rooted _ _ c d => [c, d]

/-- The first split keeps just its even endpoint. -/
def compact : List Packet → List E
  | .ends _ _ a _ :: ps => a :: ps.flatMap Packet.entries
  | ps => ps.flatMap Packet.entries

/-- Apply the public headers to the ordinary retained coordinates after the first. -/
def unpack : List Header → List E → List Packet
  | .ends r x :: hs, a :: b :: ys => .ends r x a b :: unpack hs ys
  | .powers x none :: hs, b :: c :: d :: ys => .powers x b c d :: unpack hs ys
  | .powers x (some ρ) :: hs, c :: d :: ys => .rooted x ρ c d :: unpack hs ys
  | _, _ => []

/-- Insert the first odd endpoint using only the product evaluation and the first header. -/
def unpackFirst (v : E) : List Header → List E → List Packet
  | .ends r x :: hs, a :: ys => start r x v a :: unpack hs ys
  | hs, ys => unpack hs ys

/-- Every full packet list is recovered from the tape and the ordered field entries. -/
theorem unpack_flat (ps : List Packet) :
    unpack (ps.map Packet.header) (ps.flatMap Packet.entries) = ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih => cases p <;> simp [Packet.header, Packet.entries, unpack, ih]

/-- Generate all equality headers from the old point and new challenges. -/
def packPlan : List E → List E → List Header
  | _, [] => []
  | r, x :: xs => .ends (r.headD 0) x :: packPlan r.tail xs

/-- Public reconstruction plan for both portions of the sumcheck. -/
def plan (r xs : List E) (ds : List (E × Option E)) : List Header :=
  packPlan r xs ++ ds.map fun p ↦ .powers p.1 p.2

/-- The pack headers are public, irrespective of the data table. -/
theorem pack_headers (κ : E) (w : Array E) (st : PackState) (xs : List E) :
    (packPackets κ w st xs).map Packet.header = packPlan st.rest xs := by
  induction xs generalizing st with
  | nil => rfl
  | cons x xs ih =>
    rw [packPackets, List.map_cons, ih]
    rfl

/-- The position headers are public, including which powers were omitted. -/
theorem pos_headers (κ : E) (st : PosState) (ds : List (E × Option E)) :
    (posPackets κ st ds).map Packet.header = ds.map fun p ↦ .powers p.1 p.2 := by
  induction ds generalizing st with
  | nil => rfl
  | cons d ds ih =>
    obtain ⟨x, root⟩ := d
    rw [posPackets, List.map_cons, ih, List.map_cons]
    cases root <;> rfl

/-- No extra field value is needed to reconstruct the packet list. -/
theorem unpack_compact (κ : E) (w : List E) (st : PackState) (v : E)
    (xs : List E) (ds : List (E × Option E)) :
    unpackFirst v (plan st.rest xs ds) (compact (packets κ w st v xs ds)) =
      packets κ w st v xs ds := by
  cases xs with
  | nil =>
    cases ds with
    | nil => rfl
    | cons d ds =>
      obtain ⟨x, root⟩ := d
      have h := unpack_flat (posPackets κ (boundary w st []) ((x, root) :: ds))
      rw [pos_headers, posPackets] at h
      cases root <;> exact h
  | cons x xs =>
    have h := unpack_flat (packPackets κ w.toArray (packFold st x) xs ++
      posPackets κ (boundary w st (x :: xs)) ds)
    rw [List.map_append, pack_headers, pos_headers] at h
    exact congrArg (List.cons (start (st.rest.headD 0) x v
      (polyEval (packRound κ w.toArray st) 0))) h

/-- The number of retained position entries is fixed by the public root rule. -/
def powerCount : List (E × Option E) → ℕ
  | [] => 0
  | (_, root) :: ds => (if root.isSome then 2 else 3) + powerCount ds

/-- The number of entries used for the equality packets before omitting the first odd one. -/
theorem pack_count (κ : E) (w : Array E) (st : PackState) (xs : List E) :
    ((packPackets κ w st xs).flatMap Packet.entries).length = 2 * xs.length := by
  induction xs generalizing st with
  | nil => rfl
  | cons x xs ih =>
    simp only [packPackets, List.flatMap_cons, List.length_append, endpoints, Packet.entries,
      List.length_cons, List.length_nil, ih]
    omega

/-- The number of entries used for the retained shifted powers. -/
theorem pos_count (κ : E) (st : PosState) (ds : List (E × Option E)) :
    ((posPackets κ st ds).flatMap Packet.entries).length = powerCount ds := by
  induction ds generalizing st with
  | nil => rfl
  | cons d ds ih =>
    obtain ⟨x, root⟩ := d
    rw [posPackets, List.flatMap_cons, List.length_append, ih]
    cases root <;> rfl

/-- In the wrapper there are 35 pack entries and two segment entries, followed
by six or nine translated coefficients according to the label. -/
theorem compact_count (κ : E) (w : List E) (st : PackState) (v : E)
    (xs : List E) (ds : List (E × Option E)) (hx : xs.length = 19) :
    (compact (packets κ w st v xs ds)).length = 37 + powerCount ds := by
  cases xs with
  | nil => contradiction
  | cons x xs =>
    rw [List.length_cons] at hx
    rw [packets, withProduct, List.cons_append, start, compact, List.length_cons,
      List.flatMap_append, List.length_append, pack_count, pos_count]
    omega

end

end LeanVM.Privacy.Coordinates
