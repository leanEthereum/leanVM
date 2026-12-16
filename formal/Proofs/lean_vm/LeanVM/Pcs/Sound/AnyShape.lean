module

public import LeanVM.Pcs.Sound.Seedings
public import LeanVM.Pcs.Sound.Cert
public import LeanVM.Pcs.Sound.VerifierRun
public import LeanVM.Protocol.Compile.Rom.SoundG
public import LeanVM.Protocol.EndToEnd.Sound.Statements
import LeanVM.Pcs.Sound.GhostRun

/-!
# The ghost program of every shape

The random-oracle engine (`romSound_logGen`, `LeanVM.Protocol.Compile.Rom.SoundG`) takes one
verifier program and one doom certificate for all statements, and the adversary of leanPCS's
extraction chooses `n` with its opening. The ghost program (`pcsProgramI`) and its certificate
(`pcsCert`) are per shape. At a rate exponent `R` they are glued over `n`, as leanVM's are over the
bytecode (`LeanVM.Protocol.EndToEnd.Sound.anyProgram`):

* `pcsAnyProgram R`: read a scalar, then run the ghost program of the shape it names (`shapeOf`).
  The read is never absorbed: it only indexes the shape in the program.
* `pcsAnyRoot R O`: the root history of a statement, the scalar of its `n` (`nScalar`), then the
  ghost's root history (`pcsRootOf`) of the word under the commitment's root, with the two
  out-of-domain points read off the table `O` that programs Keccak-256 on the out-of-domain inputs
  (`oodOf`). It is a root of the program (`rootOkGen_pcs`).
* `pcsAnyCert R`: past the read, the doom of the shape's certificate on the rest, at a valid shape;
  an accepting run from doom satisfies the shape's static condition past the read (`pcsAnyG`).
* `pcsAnyCmp R`: past the read, the shape's completion on the rest.

What the engine asks of the verifier, for a log whose out-of-domain entries hold `O`'s answers:
an accepted opening is an accepting run of the program from the statement's root history
(`acceptsGen_pcs`), and if the log is not good for the opening (`GoodLog`), the root history is
doomed and the extracted history fails `pcsAnyG` (`doomedGen_pcs`).
-/

@[expose] public section

namespace LeanVM.Protocol.Compile.Rom

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.KeccakHash

/-- **A run with completed leaves from a longer history** extends the same history, the completion
read past the added prefix. -/
theorem xrunC_append_hist {cmp cmp' : Completion} {h₀ : List Ev}
    (hc : ∀ h, cmp' (h₀ ++ h) = cmp h) (H : Bytes → Option Digest256)
    (F : KeccakState → Option KeccakState) {α : Type} :
    ∀ (p : VerifierProgram α) (s : VerifierProgramState) (h : List Ev),
      xrunC cmp' H F p s (h₀ ++ h) =
        (xrunC cmp H F p s h).map fun r ↦ (r.1, r.2.1, h₀ ++ r.2.2)
  | .ret a, s, h => rfl
  | .fail, s, h => rfl
  | .read k, s, h => by
    simp only [xrunC]
    split
    · rcases absorb (m := Option) F s.sponge _ _ with _ | sp
      · rfl
      · simp only [Option.bind_some, List.append_assoc]
        exact xrunC_append_hist hc H F _ _ _
    · rfl
  | .sample k, s, h => by
    simp only [xrunC]
    rcases squeeze (m := Option) F s.sponge with _ | r
    · rfl
    · simp only [Option.bind_some, List.append_assoc]
      exact xrunC_append_hist hc H F _ _ _
  | .grind bits k, s, h => by
    simp only [xrunC]
    split
    · rcases absorbNonce (m := Option) F s.sponge _ with _ | r
      · rfl
      · simp only [Option.bind_some]
        split
        · rw [List.append_assoc]; exact xrunC_append_hist hc H F _ _ _
        · rfl
    · rfl
  | .commit height width row k, s, h => by
    simp only [xrunC]
    split
    · rcases absorb (m := Option) F s.sponge _ _ with _ | sp0
      · rfl
      · simp only [Option.bind_some]
        rcases absorb (m := Option) F sp0 _ _ with _ | sp1
        · rfl
        · simp only [Option.bind_some]
          rw [List.append_assoc]; exact xrunC_append_hist hc H F _ _ _
    · rfl
  | .query i ps k, s, h => by
    simp only [xrunC, hc]
    split
    · split
      · rw [List.append_assoc]; exact xrunC_append_hist hc H F _ _ _
      · rfl
    · rfl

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

open OracleComp OracleSpec
open scoped ENNReal

namespace LeanPcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier LeanVM.RpmVcv
open LeanVM.Protocol.Compile LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Rom
open LeanVM.Protocol.EndToEnd.Sound (wordE kNat limb_wordE kNat_ofBits reachable_drop esc_drop
  boundary_drop)

/-! ## The levels of a shape -/

section Levels

variable {shape : Shape}

/-- A shape with levels is valid. -/
theorem valid_of_ladder {levels : List Level}
    (hl : ladder shape.n shape.logInvRate = some levels) : shape.Valid := by
  unfold ladder at hl
  split at hl
  · assumption
  · cases hl

/-- The ladder of a valid shape: level `0`, then the levels after it. -/
theorem ladder_eq_of_valid (hv : shape.Valid) :
    ladder shape.n shape.logInvRate = some (level₀ shape :: (pcsLevels shape).tail) := by
  rw [(pcsLevels_facts hv).1]
  exact congrArg some (levels_eq hv)

/-- Level `0` of a valid shape. -/
theorem levelZero_of_valid (hv : shape.Valid) : levelZero shape = some (level₀ shape) := by
  rw [levelZero, ladder_eq_of_valid hv]
  rfl

/-- A valid shape has fewer than `2^64` variables. -/
theorem n_lt_of_valid (hv : shape.Valid) : shape.n < 2 ^ 64 :=
  lt_of_le_of_lt hv.2.1 (by decide)

end Levels

/-! ## The program -/

/-- **The shape a scalar names** at the rate exponent `R`: `n` is the value of its first limb. -/
def shapeOf (R : ℕ) (e : E) : Shape := ⟨kNat (e.limb 0), R⟩

/-- **The scalar that names `n`**. -/
def nScalar (n : ℕ) : E := wordE (K.ofBits n)

theorem shapeOf_nScalar {n : ℕ} (R : ℕ) (hn : n < 2 ^ 64) : shapeOf R (nScalar n) = ⟨n, R⟩ := by
  rw [shapeOf, nScalar, limb_wordE, kNat_ofBits hn]

/-- **The ghost program of every shape** at the rate exponent `R`: read a scalar, then run the
ghost program of the shape it names. -/
def pcsAnyProgram (R : ℕ) : VerifierProgram Bool := .read fun e ↦ pcsProgramI (shapeOf R e)

/-- The rows of every commitment of the program fit its leaves. -/
theorem rowsFit_pcsAnyProgram (R : ℕ) : RowsFit (pcsAnyProgram R) := by
  intro h ht w r k ha
  rcases h with _ | ⟨_ | _ | _ | _ | _, h'⟩ <;>
    simp only [pcsAnyProgram, VerifierProgram.after, reduceCtorEq, Option.some.injEq] at ha
  exact rowsFit_pcsProgramI h' ht w r k ha

/-! ## The root histories -/

/-- **Out-of-domain point `index` of a root under the table `O`**: coordinate `b` is the one
`O`'s answer to its input gives. -/
def oodOf (O : Bytes → Digest256) (shape : Shape) (root : Digest256) (index : ℕ) : List E :=
  (List.range shape.n).map fun b ↦ oodCoordinate (O (oodInput shape root index b))

@[simp] theorem length_oodOf (O : Bytes → Digest256) (shape : Shape) (root : Digest256)
    (index : ℕ) : (oodOf O shape root index).length = shape.n := by
  rw [oodOf, List.length_map, List.length_range]

/-- **The points the answers hold are the table's**, if every answer at a 47-byte input is the
table's. -/
theorem partialPoint_eq_oodOf {H : Bytes → Option Digest256} {O : Bytes → Digest256}
    (hO : ∀ y d, y.length = 47 → H y = some d → d = O y) {shape : Shape} {root : Digest256}
    {index : ℕ} {p : List E} (h : partialPoint H shape root index = p.map some) :
    p = oodOf O shape root index := by
  apply List.map_injective_iff.mpr (Option.some_injective E)
  rw [← h, oodOf, List.map_map, partialPoint]
  refine List.map_congr_left fun b hb ↦ ?_
  have hb' : b < shape.n := List.mem_range.mp hb
  have hl : p.length = shape.n := by
    have := congrArg List.length h
    rw [partialPoint, List.length_map, List.length_range, List.length_map] at this
    exact this.symm
  have e : (partialPoint H shape root index)[b]? = some (some p[b]) := by
    rw [h, List.getElem?_map, List.getElem?_eq_getElem (hl ▸ hb')]
    rfl
  rw [partialPoint, List.getElem?_map, List.getElem?_range hb', Option.map_some] at e
  rcases hd : H (oodInput shape root index b) with _ | d
  · rw [hd] at e
    cases e
  · obtain rfl := hO _ d (length_oodInput shape root index b) hd
    rfl

/-- **The ghost's root history of a statement** at the rate exponent `R`, for the word `W₀` under
the commitment's root: the claim's point, the two out-of-domain points of the root under the
table `O`, the claim's value and the commitment's two values. -/
noncomputable def pcsRootOf (R : ℕ) (O : Bytes → Digest256) (x : PcsStatement) (W₀ : Word) :
    List Ev :=
  rootHistory ⟨x.n, R⟩ (level₀ ⟨x.n, R⟩) W₀ x.claim.point.toList
    (oodOf O ⟨x.n, R⟩ x.commitment.root 0) (oodOf O ⟨x.n, R⟩ x.commitment.root 1)
    x.claim.value x.commitment.oodValues.1 x.commitment.oodValues.2

/-- **The root history of a statement** at the rate exponent `R`: the scalar of its `n`, then the
ghost's root history of the word given for the commitment's root. A statement whose shape has no
levels gives no word, and its root history is the scalar. -/
noncomputable def pcsAnyRoot (R : ℕ) (O : Bytes → Digest256) (x : PcsStatement) :
    List Word → List Ev
  | W₀ :: _ => Ev.read (nScalar x.n) :: pcsRootOf R O x W₀
  | [] => [Ev.read (nScalar x.n)]

theorem length_pcsRootOf (R : ℕ) (O : Bytes → Digest256) (x : PcsStatement) (W₀ : Word) :
    (pcsRootOf R O x W₀).length = rootLen x.n := by
  simp only [pcsRootOf, rootHistory, rootLen, List.length_cons, List.length_map,
    List.length_append, Vector.length_toList, length_oodOf, List.length_nil]
  omega

section Roots

variable (R : ℕ) (O : Bytes → Digest256) (x : PcsStatement) (H : Bytes → Option Digest256)

/-- The statement's roots at a valid shape: the commitment's root, a tree of level `0`'s height. -/
theorem pre_pcsSeeds (root : PcsStatement → List Word → List Ev)
    (hv : Shape.Valid ⟨x.n, R⟩) :
    (pcsSeeds R root).pre x = [(x.commitment.root, (level₀ ⟨x.n, R⟩).logDomain,
      (⟨x.n, R⟩ : Shape).lanes, (⟨x.n, R⟩ : Shape).lanes)] := by
  show ((levelZero ⟨x.n, R⟩).map _).toList = _
  rw [levelZero_of_valid hv]
  rfl

/-- **The root history of a statement at a valid shape**, under the answers `H`: the scalar of
`n`, then the ghost's root history of the word extracted for the commitment's root. -/
theorem rootH_pcsSeeds (hv : Shape.Valid ⟨x.n, R⟩) :
    (pcsSeeds R (pcsAnyRoot R O)).rootH x H = Ev.read (nScalar x.n) ::
      pcsRootOf R O x (extract H x.commitment.root (level₀ ⟨x.n, R⟩).logDomain
        (⟨x.n, R⟩ : Shape).lanes) := by
  rw [SeedsGen.rootH, pre_pcsSeeds R x _ hv]
  rfl

/-- The root history of a statement at a shape without levels: the scalar of `n`. -/
theorem rootH_pcsSeeds_none (hl : ladder x.n R = none) :
    (pcsSeeds R (pcsAnyRoot R O)).rootH x H = [Ev.read (nScalar x.n)] ∧
      (pcsSeeds R (pcsAnyRoot R O)).pre x = [] := by
  have hp : (pcsSeeds R (pcsAnyRoot R O)).pre x = [] := by
    show ((levelZero ⟨x.n, R⟩).map _).toList = _
    rw [levelZero, hl]
    rfl
  rw [SeedsGen.rootH, hp]
  exact ⟨rfl, rfl⟩

/-- **Past the root history of a statement at a valid shape, the program is the ghost of the
verifier's run** on the statement's three claims. -/
theorem after_rootH_pcsSeeds (hv : Shape.Valid ⟨x.n, R⟩) :
    (pcsAnyProgram R).after ((pcsSeeds R (pcsAnyRoot R O)).rootH x H) =
      some ((verifyWhirI (pcsLevels ⟨x.n, R⟩)
        [(x.claim.point.toList, x.claim.value),
          (oodOf O ⟨x.n, R⟩ x.commitment.root 0, x.commitment.oodValues.1),
          (oodOf O ⟨x.n, R⟩ x.commitment.root 1, x.commitment.oodValues.2)]).bind fun _ ↦
        VerifierProgram.ret true) := by
  rw [rootH_pcsSeeds R O x H hv]
  show (pcsProgramI (shapeOf R (nScalar x.n))).after _ = _
  rw [shapeOf_nScalar R (n_lt_of_valid hv)]
  exact (rooted_rootHistory hv _ (wellShaped_extract ..) _ _ _ _ _ _ (Vector.length_toList ..)
    (length_oodOf ..) (length_oodOf ..)).2.2.2

/-- **The root histories of the statements are roots of the program**, their commitment the word
extracted for the commitment's root. -/
theorem rootOkGen_pcs : RootOkGen (pcsAnyProgram R) (pcsSeeds R (pcsAnyRoot R O)) := by
  intro x H
  rcases hl : ladder x.n R with _ | levels
  · obtain ⟨hroot, hpre⟩ := rootH_pcsSeeds_none R O x H hl
    rw [hroot, hpre]
    exact ⟨⟨reachable_read_cons .nil, trivial, rfl, rfl⟩, rfl, fun _ hr ↦ absurd hr List.not_mem_nil⟩
  · have hv : Shape.Valid ⟨x.n, R⟩ := valid_of_ladder hl
    have ha := after_rootH_pcsSeeds R O x H hv
    have hR := rooted_rootHistory hv _
      (wellShaped_extract H x.commitment.root (level₀ ⟨x.n, R⟩).logDomain (⟨x.n, R⟩ : Shape).lanes)
      x.claim.point.toList (oodOf O ⟨x.n, R⟩ x.commitment.root 0)
      (oodOf O ⟨x.n, R⟩ x.commitment.root 1) x.claim.value x.commitment.oodValues.1
      x.commitment.oodValues.2 (Vector.length_toList ..) (length_oodOf ..) (length_oodOf ..)
    rw [rootH_pcsSeeds R O x H hv] at ha ⊢
    rw [pre_pcsSeeds R x _ hv]
    refine ⟨⟨?_, ?_, ?_, by rw [ha]; rfl⟩, ?_, ?_⟩
    · refine reachable_read_cons ?_
      rw [shapeOf_nScalar R (n_lt_of_valid hv)]
      exact hR.1
    · rw [pcsRootOf, rootHistory_eq_concat]
      exact boundary_append_read (Ev.read (nScalar x.n) :: _) _
    · rw [pcsRootOf, rootHistory_eq_concat]
      exact grindBits_append_read (Ev.read (nScalar x.n) :: _) _
    · simp only [pcsRootOf, rootHistory, commits, EndToEnd.Sound.commits_map_read, List.map_cons,
        List.map_nil]
    · intro r hr
      obtain rfl := List.mem_singleton.mp hr
      exact le_rfl

end Roots

/-! ## The certificate -/

/-- **Doom for every shape**: past the read of a valid shape, its certificate's doom on the
rest. -/
def pcsAnyD (R : ℕ) (h : List Ev) : Prop :=
  ∃ e h', h = Ev.read e :: h' ∧ ∃ hv : (shapeOf R e).Valid, (pcsCert (shapeOf R e) hv).D h'

/-- The escape bound for every shape: past the read of a valid shape, its certificate's on the
rest, `0` elsewhere. -/
noncomputable def pcsAnyε (R : ℕ) : List Ev → ℝ≥0∞
  | Ev.read e :: h' => if hv : (shapeOf R e).Valid then (pcsCert (shapeOf R e) hv).ε h' else 0
  | _ => 0

/-- **The static condition for every shape**: past the read of a shape, its static condition on
the rest. -/
def pcsAnyG (R : ℕ) (h : List Ev) : Prop :=
  ∃ e h', h = Ev.read e :: h' ∧ StaticG (shapeOf R e) h'

theorem pcsAnyD_cons {R : ℕ} {e : E} {h' : List Ev} :
    pcsAnyD R (Ev.read e :: h') ↔ ∃ hv : (shapeOf R e).Valid, (pcsCert (shapeOf R e) hv).D h' := by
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
    pcsAnyD R (Ev.read (nScalar n) :: h') ↔ (pcsCert ⟨n, R⟩ hv).D h' := by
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
    exact ⟨e, _, rfl, hv, (pcsCert _ hv).read x
      (reachable_drop (h₀ := [Ev.read e]) rfl rfl hr h' rfl) ha hD⟩
  grind := by
    rintro h b k hr ha ⟨e, h', rfl, hv, hD⟩
    exact ⟨e, _, rfl, hv, (pcsCert _ hv).grind
      (reachable_drop (h₀ := [Ev.read e]) rfl rfl hr h' rfl) ha hD⟩
  commit := by
    rintro h ht w r k word hr ha hw ⟨e, h', rfl, hv, hD⟩
    exact ⟨e, _, rfl, hv, (pcsCert _ hv).commit word
      (reachable_drop (h₀ := [Ev.read e]) rfl rfl hr h' rfl) ha hw hD⟩
  group := by
    rintro h p hr hb ha hp ⟨e, h', rfl, hv, hD⟩
    have hε : pcsAnyε R (Ev.read e :: h') = (pcsCert _ hv).ε h' := dif_pos hv
    have hesc := esc_drop (h₀ := [Ev.read e]) (D := pcsAnyD R) (D' := (pcsCert _ hv).D) rfl
      (fun h'' ↦ pcsAnyD_cons.trans ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hv, h⟩⟩) h' p
    rw [hε, show esc (pcsAnyD R) (Ev.read e :: h') p = _ from hesc]
    exact (pcsCert _ hv).group (reachable_drop (h₀ := [Ev.read e]) rfl rfl hr h' rfl)
      (boundary_drop (h₀ := [Ev.read e]) hb) ha hp hD
  final := by
    rintro h hr ha ⟨e, h', rfl, hv, hD⟩
    exact ⟨e, h', rfl, (pcsCert _ hv).final
      (reachable_drop (h₀ := [Ev.read e]) rfl rfl hr h' rfl) ha hD⟩

/-- **The certificate's bound**: every escape bound, discounted by the proof of work before its
group, is at most `τ = 7/2^131`. -/
theorem pcsAnyCert_bound (R : ℕ) (h : List Ev) :
    (2 : ℝ≥0∞)⁻¹ ^ min (grindBits h) 64 * (pcsAnyCert R).ε h ≤ pcsTau := by
  show _ * pcsAnyε R h ≤ _
  rcases h with _ | ⟨_ | _ | _ | _ | _, h'⟩ <;> try simp only [pcsAnyε, mul_zero, zero_le]
  rename_i e
  rw [grindBits_read_cons]
  by_cases hv : (shapeOf R e).Valid
  · rw [dif_pos hv]
    exact pcsCert_bound_min hv h'
  · rw [dif_neg hv, mul_zero]
    exact zero_le _

/-! ## The completion -/

/-- **The completion of every shape**: past the read of a shape, the shape's completion on the
rest. -/
def pcsAnyCmp (R : ℕ) : Completion
  | Ev.read e :: h => pcsCmp (shapeOf R e) (pcsLevels (shapeOf R e)) h
  | _ => fun _ leaf ↦ leaf

/-- The completion fits the program. -/
theorem pcsAnyCmp_fits (R : ℕ) : Completion.Fits (pcsAnyCmp R) (pcsAnyProgram R) := by
  intro h i ps k hr ha c hc q hq leaf hl
  rcases h with _ | ⟨_ | _ | _ | _ | _, h'⟩ <;>
    simp only [pcsAnyProgram, VerifierProgram.after, reduceCtorEq, Option.some.injEq] at ha
  rename_i e
  by_cases hv : (shapeOf R e).Valid
  · exact pcsCmp_fits hv h' i ps k (reachable_drop (h₀ := [Ev.read e]) rfl rfl hr h' rfl) ha c hc
      q hq leaf hl
  · rw [pcsProgramI_eq_fail hv] at ha
    cases h' <;> simp only [VerifierProgram.after, reduceCtorEq, Option.some.injEq] at ha

/-- A run of the program's completion past a read is a run of the shape's completion. -/
theorem xrunC_pcsAnyCmp (R : ℕ) (e : E) (H : Bytes → Option Digest256)
    (F : KeccakState → Option KeccakState) {α : Type} (p : VerifierProgram α)
    (s : VerifierProgramState) (h : List Ev) :
    xrunC (pcsAnyCmp R) H F p s (Ev.read e :: h) =
      (xrunC (pcsCmp (shapeOf R e) (pcsLevels (shapeOf R e))) H F p s h).map fun r ↦
        (r.1, r.2.1, Ev.read e :: r.2.2) :=
  xrunC_append_hist (h₀ := [Ev.read e]) (fun _ ↦ rfl) H F p s h

/-! ## What the engine asks of the verifier -/

section Verifier

variable (R : ℕ) (O : Bytes → Digest256) {ℓ : Log} {x : PcsStatement} {π : Proof}

/-- The answers a log gives at the 47-byte inputs are the table's, if its programmed entries hold
the table's answers. -/
theorem lookH_of_progLog (hp : ProgLog pcsRefs.prog O ℓ) (y : Bytes) (d : Digest256)
    (hy : y.length = 47) (hd : lookH ℓ y = some d) : d = O y := by
  obtain ⟨i, hi, hei, -⟩ := (lookH_eq_some_iff ℓ y d).mp hd
  exact hp y d (hei ▸ List.getElem_mem hi) hy

/-- **An accepted opening has a valid shape, and the log holds both out-of-domain points of its
root**: the table's. -/
theorem points_of_accept (hp : ProgLog pcsRefs.prog O ℓ)
    (h : verifyWithHash (m := Option) (lookH ℓ) (lookF ℓ) ⟨x.n, R⟩ x.commitment x.claim π =
      some true) :
    Shape.Valid ⟨x.n, R⟩ ∧
      partialPoint (lookH ℓ) ⟨x.n, R⟩ x.commitment.root 0 =
        (oodOf O ⟨x.n, R⟩ x.commitment.root 0).map some ∧
      partialPoint (lookH ℓ) ⟨x.n, R⟩ x.commitment.root 1 =
        (oodOf O ⟨x.n, R⟩ x.commitment.root 1).map some := by
  obtain ⟨first, rest, o, -, -, -, hl, ho, -⟩ := accepts_of_verifyWithHash h
  obtain ⟨h0, h1⟩ := partialPoint_of_oodPoints ho
  rw [← partialPoint_eq_oodOf (lookH_of_progLog O hp) h0,
    ← partialPoint_eq_oodOf (lookH_of_progLog O hp) h1]
  exact ⟨valid_of_ladder hl, h0, h1⟩

/-- **An accepted opening is an accepting run of the program** from the statement's root history,
under a log whose out-of-domain entries hold the table's answers. -/
theorem acceptsGen_pcs (hp : ProgLog pcsRefs.prog O ℓ)
    (h : verifyWithHash (m := Option) (lookH ℓ) (lookF ℓ) ⟨x.n, R⟩ x.commitment x.claim π =
      some true) :
    AcceptsGen (pcsAnyCmp R) (pcsSeeds R (pcsAnyRoot R O)) (pcsAnyProgram R) (lookH ℓ) (lookF ℓ)
      (x, π) := by
  obtain ⟨hv, -, -⟩ := points_of_accept R O hp h
  obtain ⟨first, rest, o, seed, hl, ho, hseed, hx⟩ := xrunC_of_verifyWithHash hv h
  obtain ⟨h0, h1⟩ := partialPoint_of_oodPoints ho
  have ho0 := partialPoint_eq_oodOf (lookH_of_progLog O hp) h0
  have ho1 := partialPoint_eq_oodOf (lookH_of_progLog O hp) h1
  obtain ⟨o₀, o₁⟩ := o
  dsimp only at ho0 ho1
  subst ho0 ho1
  have hlev : pcsLevels ⟨x.n, R⟩ = first :: rest := by
    rw [pcsLevels, hl]
    rfl
  obtain rfl : level₀ ⟨x.n, R⟩ = first := by
    show (pcsLevels ⟨x.n, R⟩).getD 0 junkLevel = first
    rw [hlev]
    rfl
  obtain ⟨s', hist, hx, -⟩ := hx (extract (lookH ℓ) x.commitment.root
    (level₀ ⟨x.n, R⟩).logDomain (⟨x.n, R⟩ : Shape).lanes)
  refine ⟨seed, s', Ev.read (nScalar x.n) :: hist, by rw [← hseed]; exact pcsSeed_run _ _ R x, ?_⟩
  have ha := after_rootH_pcsSeeds R O x (lookH ℓ) hv
  rw [nodeAt, ha, Option.getD_some, rootH_pcsSeeds R O x (lookH ℓ) hv, pre_pcsSeeds R x _ hv,
    xrunC_pcsAnyCmp, shapeOf_nScalar R (n_lt_of_valid hv), hlev]
  exact congrArg (Option.map fun r ↦ (r.1, r.2.1, Ev.read (nScalar x.n) :: r.2.2)) hx

/-- **An accepted opening under a log that is not good is doomed, and its run fails the static
condition**: the statement's root history is a doomed boundary prefix of the extracted history,
which fails `pcsAnyG`, under a log whose out-of-domain entries hold the table's answers. -/
theorem doomedGen_pcs (hp : ProgLog pcsRefs.prog O ℓ)
    (h : verifyWithHash (m := Option) (lookH ℓ) (lookF ℓ) ⟨x.n, R⟩ x.commitment x.claim π =
      some true)
    (hg : ¬ GoodLog ⟨⟨x.n, R⟩, x.commitment, [], x.claim, π⟩ ℓ) :
    DoomedGen (pcsAnyCert R) (pcsAnyCmp R) (pcsSeeds R (pcsAnyRoot R O)) (lookH ℓ) (lookF ℓ)
        (x, π) ∧
      ¬ pcsAnyG R (extractedGen (pcsAnyCmp R) (pcsSeeds R (pcsAnyRoot R O)) (pcsAnyProgram R)
        (lookH ℓ) (lookF ℓ) (x, π)) := by
  obtain ⟨hv, h0, h1⟩ := points_of_accept R O hp h
  obtain ⟨seed, s, -, hx⟩ := (acceptsGen_pcs R O hp h).xrunC_eq
  have hpre := xrunC_prefix _ _ _ _ _ _ hx
  have hroot := rootH_pcsSeeds R O x (lookH ℓ) hv
  have hW := wellShaped_extract (lookH ℓ) x.commitment.root (level₀ ⟨x.n, R⟩).logDomain
    (⟨x.n, R⟩ : Shape).lanes
  refine ⟨⟨_, hpre, le_rfl, (rootOkGen_pcs R O x (lookH ℓ)).1.2.1, ?_⟩, fun hG ↦ hg ?_⟩
  · rw [hroot]
    exact (pcsAnyD_nScalar hv _).mpr (pcsCert_D_root hv _ hW _ _ _ _ _ _ (Vector.length_toList ..)
      (length_oodOf ..) (length_oodOf ..))
  · rw [hroot] at hpre
    obtain ⟨t, ht⟩ := hpre
    rw [← ht, List.cons_append, pcsAnyG_nScalar hv] at hG
    exact ⟨level₀ ⟨x.n, R⟩, _, _, levelZero_of_valid hv, h0, h1,
      hG.2 _ x.commitment x.claim _ _ hW (length_oodOf ..) (length_oodOf ..)
        (List.take_left' (length_pcsRootOf R O x _))⟩

end Verifier

end LeanPcs

end
