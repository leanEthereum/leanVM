module

public import LeanVM.Pcs.Sound.Moves
public import LeanVM.Protocol.EndToEnd.Sound.Statements

/-!
# The program of every shape

The random-oracle engine takes one verifier program and one doom certificate for all statements,
and the adversary of leanPCS's extraction chooses `n` with its opening. The program
(`pcsProgramI`) and its certificate (`pcsCert`) are per shape. At a rate exponent `R` they are
glued over `n`, as leanVM's are over the bytecode
(`LeanVM.Protocol.EndToEnd.Sound.anyProgram`):

* `pcsAnyProgram R`: read a scalar, then run the program of the shape it names (`shapeOf`). The
  read is never absorbed: it only indexes the shape in the program.
* `pcsAnyCert R`: past the read, the doom of the shape's certificate on the rest, at a valid
  shape; an accepting run from doom satisfies the shape's static condition past the read
  (`pcsAnyG`). `pcsAnyCert_bound`: every group's escape after its grind is at most
  `pcsEps = 2^-160`.
-/

@[expose] public section

namespace LeanVM.Protocol.Compile.Rom

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.KeccakHash

/-- A run of the node a read leads to, after the read, is a run of the read node. -/
theorem reachable_read_cons {α : Type} {k : E → VerifierProgram α} {e : E} {h : List Ev}
    (hr : (k e).Reachable h) : (VerifierProgram.read k).Reachable (Ev.read e :: h) := by
  induction hr with
  | nil => exact VerifierProgram.Reachable.read (h := []) (k := k) e .nil rfl
  | read x _ ha ih => exact VerifierProgram.Reachable.read x ih ha
  | sample c _ ha ih => exact VerifierProgram.Reachable.sample c ih ha
  | grind _ ha ih => exact VerifierProgram.Reachable.grind ih ha
  | commit word _ ha hw ih => exact VerifierProgram.Reachable.commit word ih ha hw
  | query _ ha hans ih => exact VerifierProgram.Reachable.query ih ha hans

/-- A read before a history does not change the grind that ends it. -/
theorem grindBits_read_cons (e : E) (h : List Ev) : grindBits (Ev.read e :: h) = grindBits h := by
  cases h with
  | nil => rfl
  | cons a l => simp only [grindBits, List.getLast?_cons_cons]

end LeanVM.Protocol.Compile.Rom

open scoped ENNReal

namespace LeanPcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier
open LeanVM.Protocol.Compile LeanVM.Protocol.Compile.Rom LeanVM.Protocol.EndToEnd
open LeanVM.Protocol.EndToEnd.Sound (wordE kNat limb_wordE kNat_ofBits reachable_drop esc_drop
  boundary_drop)

theorem n_lt_of_valid {shape : Shape} (hv : shape.Valid) : shape.n < 2 ^ 64 :=
  lt_of_le_of_lt hv.2.1 (by decide)

/-! ## The certificate of a shape, sealed

The certificate of a shape (`pcsCert`) is a large term. What the engine reads of it is its bound
and its doom at root histories: `pcsCertS` is a certificate with these two properties, chosen so
that nothing unfolds it. -/

/-- A valid shape has a certificate within `pcsEps` that is doomed at every root history. -/
theorem exists_cert {shape : Shape} (hv : shape.Valid) :
    ∃ C : CertG (pcsProgramI shape) (StaticG shape),
      (∀ h, (2 : ℝ≥0∞)⁻¹ ^ min (grindBits h) 64 * C.ε h ≤ pcsEps) ∧
        ∀ (W₀ : Word), WellShaped (2 ^ laneBits) W₀ → ∀ (point oodPoint : List E)
          (value oodValue : E), point.length = shape.n → oodPoint.length = shape.n →
          C.D (rootHistory shape W₀ point oodPoint value oodValue) :=
  ⟨pcsCert shape hv, pcsCert_bound_min hv, fun W₀ hW point oodPoint value oodValue hp ho ↦
    pcsCert_D_root hv W₀ hW point oodPoint value oodValue hp ho⟩

/-- **The certificate of a valid shape**, sealed. -/
noncomputable def pcsCertS (shape : Shape) (hv : shape.Valid) :
    CertG (pcsProgramI shape) (StaticG shape) :=
  (exists_cert hv).choose

/-- **The certificate's bound**: every group's escape, after the grind before it (at most `64`
bits counted), is at most `pcsEps = 2^-160`. -/
theorem pcsCertS_bound {shape : Shape} (hv : shape.Valid) (h : List Ev) :
    (2 : ℝ≥0∞)⁻¹ ^ min (grindBits h) 64 * (pcsCertS shape hv).ε h ≤ pcsEps :=
  (exists_cert hv).choose_spec.1 h

/-- **Doom holds after the statement**, whatever it is. -/
theorem pcsCertS_D_root {shape : Shape} (hv : shape.Valid) (W₀ : Word)
    (hW : WellShaped (2 ^ laneBits) W₀) (point oodPoint : List E) (value oodValue : E)
    (hpoint : point.length = shape.n) (hood : oodPoint.length = shape.n) :
    (pcsCertS shape hv).D (rootHistory shape W₀ point oodPoint value oodValue) :=
  (exists_cert hv).choose_spec.2 W₀ hW point oodPoint value oodValue hpoint hood

/-! ## The program -/

/-- **The shape a scalar names** at the rate exponent `R`: `n` is the value of its first limb. -/
def shapeOf (R : ℕ) (e : E) : Shape := ⟨kNat (e.limb 0), R⟩

/-- **The scalar that names `n`**. -/
def nScalar (n : ℕ) : E := wordE (K.ofBits n)

theorem shapeOf_nScalar {n : ℕ} (R : ℕ) (hn : n < 2 ^ 64) : shapeOf R (nScalar n) = ⟨n, R⟩ := by
  rw [shapeOf, nScalar, limb_wordE, kNat_ofBits hn]

/-- **The program of every shape** at the rate exponent `R`: read a scalar, then run the
program of the shape it names. -/
def pcsAnyProgram (R : ℕ) : VerifierProgram Bool := .read fun e ↦ pcsProgramI (shapeOf R e)

/-- Past the read of a scalar, the program is the program of the shape it names. -/
theorem after_read_pcsAnyProgram (R : ℕ) (e : E) :
    (pcsAnyProgram R).after [Ev.read e] = some (pcsProgramI (shapeOf R e)) :=
  after_nil _

/-- The rows of every commitment of the program fit its leaves. -/
theorem rowsFit_pcsAnyProgram (R : ℕ) : RowsFit (pcsAnyProgram R) := by
  intro h ht w r k ha
  rcases h with _ | ⟨_ | _ | _ | _ | _, h'⟩ <;>
    simp only [pcsAnyProgram, VerifierProgram.after, reduceCtorEq, Option.some.injEq] at ha
  exact rowsFit_pcsProgramI h' ht w r k ha



/-! ## The certificate -/

/-- **Doom for every shape**: past the read of a valid shape, its certificate's doom on the
rest. -/
def pcsAnyD (R : ℕ) (h : List Ev) : Prop :=
  ∃ e h', h = Ev.read e :: h' ∧ ∃ hv : (shapeOf R e).Valid, (pcsCertS (shapeOf R e) hv).D h'

/-- The escape bound for every shape: past the read of a valid shape, its certificate's on the
rest, `0` elsewhere. -/
noncomputable def pcsAnyε (R : ℕ) : List Ev → ℝ≥0∞
  | Ev.read e :: h' => if hv : (shapeOf R e).Valid then (pcsCertS (shapeOf R e) hv).ε h' else 0
  | _ => 0

/-- **The static condition for every shape**: past the read of a shape, its static condition on
the rest. -/
def pcsAnyG (R : ℕ) (h : List Ev) : Prop :=
  ∃ e h', h = Ev.read e :: h' ∧ StaticG (shapeOf R e) h'

theorem pcsAnyD_cons {R : ℕ} {e : E} {h' : List Ev} :
    pcsAnyD R (Ev.read e :: h') ↔ ∃ hv : (shapeOf R e).Valid, (pcsCertS (shapeOf R e) hv).D h' := by
  constructor
  · rintro ⟨e', h'', he, hD⟩
    cases he
    exact hD
  · exact fun hD ↦ ⟨e, h', rfl, hD⟩

theorem pcsAnyG_cons {R : ℕ} {e : E} {h' : List Ev} :
    pcsAnyG R (Ev.read e :: h') ↔ StaticG (shapeOf R e) h' := by
  constructor
  · rintro ⟨e', h'', he, hG⟩
    cases he
    exact hG
  · exact fun hG ↦ ⟨e, h', rfl, hG⟩

/-- Doom past the scalar of the `n` of a valid shape is the doom of its certificate. -/
theorem pcsAnyD_nScalar {R n : ℕ} (hv : Shape.Valid ⟨n, R⟩) (h' : List Ev) :
    pcsAnyD R (Ev.read (nScalar n) :: h') ↔ (pcsCertS ⟨n, R⟩ hv).D h' := by
  rw [pcsAnyD_cons]
  have hs := shapeOf_nScalar R (n_lt_of_valid hv)
  generalize shapeOf R (nScalar n) = s at hs
  subst hs
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hv, h⟩⟩

/-- The static condition past the scalar of the `n` of a valid shape is the shape's. -/
theorem pcsAnyG_nScalar {R n : ℕ} (hv : Shape.Valid ⟨n, R⟩) (h' : List Ev) :
    pcsAnyG R (Ev.read (nScalar n) :: h') ↔ StaticG ⟨n, R⟩ h' := by
  rw [pcsAnyG_cons, shapeOf_nScalar R (n_lt_of_valid hv)]

/-- **The certificate of every shape**: from doom, the program accepts only where the static
condition of the shape it read holds. -/
noncomputable def pcsAnyCert (R : ℕ) : CertG (pcsAnyProgram R) (pcsAnyG R) where
  D := pcsAnyD R
  ε := pcsAnyε R
  read := by
    rintro h k x hr ha ⟨e, h', rfl, hv, hD⟩
    exact ⟨e, _, rfl, hv, (pcsCertS _ hv).read x
      (reachable_drop (after_read_pcsAnyProgram R e) rfl hr h' rfl) ha hD⟩
  grind := by
    rintro h b k hr ha ⟨e, h', rfl, hv, hD⟩
    exact ⟨e, _, rfl, hv, (pcsCertS _ hv).grind
      (reachable_drop (after_read_pcsAnyProgram R e) rfl hr h' rfl) ha hD⟩
  commit := by
    rintro h ht w r k word hr ha hw ⟨e, h', rfl, hv, hD⟩
    exact ⟨e, _, rfl, hv, (pcsCertS _ hv).commit word
      (reachable_drop (after_read_pcsAnyProgram R e) rfl hr h' rfl) ha hw hD⟩
  group := by
    rintro h p hr hb ha hp ⟨e, h', rfl, hv, hD⟩
    have hε : pcsAnyε R (Ev.read e :: h') = (pcsCertS _ hv).ε h' := by
      simp only [pcsAnyε, hv, ↓reduceDIte]
    have hesc := esc_drop (h₀ := [Ev.read e]) (D := pcsAnyD R) (D' := (pcsCertS _ hv).D) rfl
      (fun h'' ↦ pcsAnyD_cons.trans ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hv, h⟩⟩) h' p
    rw [hε, show esc (pcsAnyD R) (Ev.read e :: h') p = _ from hesc]
    exact (pcsCertS _ hv).group (reachable_drop (after_read_pcsAnyProgram R e) rfl hr h' rfl)
      (boundary_drop (h₀ := [Ev.read e]) hb) ha hp hD
  final := by
    rintro h hr ha ⟨e, h', rfl, hv, hD⟩
    exact ⟨e, h', rfl, (pcsCertS _ hv).final
      (reachable_drop (after_read_pcsAnyProgram R e) rfl hr h' rfl) ha hD⟩

/-- **The certificate's bound**: every escape bound, discounted by the proof of work before its
group, is at most `pcsEps = 2^-160`. -/
theorem pcsAnyCert_bound (R : ℕ) (h : List Ev) :
    (2 : ℝ≥0∞)⁻¹ ^ min (grindBits h) 64 * (pcsAnyCert R).ε h ≤ pcsEps := by
  show _ * pcsAnyε R h ≤ _
  rcases h with _ | ⟨_ | _ | _ | _ | _, h'⟩ <;> simp only [pcsAnyε, mul_zero, zero_le]
  rename_i e
  rw [grindBits_read_cons]
  by_cases hv : (shapeOf R e).Valid
  · simp only [hv, ↓reduceDIte]
    exact pcsCertS_bound hv h'
  · simp only [hv, ↓reduceDIte, mul_zero, zero_le]

end LeanPcs

end
