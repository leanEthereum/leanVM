module

public import LeanVM.Ram.Price.Extractor.AsmWords
public import LeanVM.Ram.Price.Extractor.AsmRunner

/-!
# Price models: the fast extractor

The models (`AsmKit.lean`) of `finishF` and `extractF` (`AS/Fast/Extract.lean`) and of what they
call besides the other parts (`startState`, `publicInputDigest`, `capOf`, `stackA`), on a
`Shape`: the log-sizes, the step cap, the queries and paths, the skeletons, the roots. Three
prices are the other agent's, parameters here with their bounds: the forward index `fwd`
(`fwdIndexD`, `≤ C₁·N + C₀`), the descent `desc` (`descTraceF`, `≤ C·μ²·2^μ`) and the inverse
transform `inv` `stackA` runs `64` times (`novelInv (μ - 6)`, `interp_le`'s bound).

**`extractM_le`**: on a shape the verifier admits (`Shape.Admitted`),
`extractM ≤ 2^35 + C₀ + (C + 2^15)·μ²·2^μ + (C₁ + 2^17)·N`. Per part (`A = 3`):

* the run `2^21.3` per step, at most `2^μ` steps;
* the seed `2^19` per instruction, the bytecode's words `2^14.6`, at most `2^(μ-1)`;
* the words `2^20.9` per leaf and `2^15.1` per leaf word, at most `2^μ` and `2^(μ+5)`;
* `stackA` `64·inv` and `2^10.8` per stack word;
* the transcript's index `2^16.6` per query;
* the skeleton's replay `2^17.4` per operation, at most `2^17`: `2^34.4`, most of the
  constant.
-/

namespace LeanVM.Ram.Price.Ext

open LeanVM.Ram.Price

@[expose] public section

/-! ## The models -/

/-- `startState π seed`. -/
def startStateM : ℕ := call 2 + 2 * field + ctor 3 + ctor 4 + body

/-- `publicInputDigest input`: four lanes of the input's function, the vector. -/
def pubDigestM : ℕ := call 1 + 4 * (lam + word) + arrOfList 4 + body

/-- A root of `capOf`. -/
def capRootM : ℕ := opt + call 1 + letIn + 2 * field + 2 * num + body

/-- `capOf roots` on `r` roots. -/
def capOfM : ℕ → ℕ
  | 0 => opt + body
  | r + 1 => capOfM r + capRootM

/-- `stackA μ VA`, `inv` the price of `novelInv (μ - 6)`: per lane its column read, its limbs,
the inverse transform; then per stack word two entries. -/
def stackAM (μ inv : ℕ) : ℕ :=
  call 2 + num + letIn +
    ofFn 64 (call 2 + inv + call 2 + mapArr (2 ^ (μ - 6)) (field + word) +
      ofFn (2 ^ (μ - 6)) (2 * get) + pow2) +
    letIn + ofFn (2 ^ μ) (2 * get + 2 * num + 2 * pow2) + body

/-- An extraction's shape: what the models read. -/
structure Shape where
  /-- The stack's log-size. -/
  μ : ℕ
  /-- The memory's log-size. -/
  κ : ℕ
  /-- The program's log-size. -/
  ℓ : ℕ
  /-- The step cap, `stepCapLite`. -/
  steps : ℕ
  /-- The transcript's permutation queries. -/
  queries : ℕ
  /-- The replay's paths. -/
  paths : ℕ
  /-- The skeleton's roots. -/
  roots : ℕ
  /-- The sizes' skeleton's operations. -/
  sizesOps : ℕ
  /-- The body's skeleton's operations. -/
  bodyOps : ℕ
  /-- The roots' words' shapes `(n, w, h)`: `n` columns, `2^h` leaves of `w` words. -/
  words : List (ℕ × ℕ × ℕ)

/-- `finishF` on a shape: the shape's check, the index, the words, the descent `desc`, the
stack, the run. -/
def finishM (s : Shape) (desc inv : ℕ) : ℕ :=
  call 12 + 4 * num + 2 * pow2 + 2 * gLvC + 4 * field + case + call 1 + capOfM s.roots + call 3 +
    transcriptIndexM s.queries s.paths + letIn + call 6 + wordsM s.words + desc + opt + num +
    case + call 2 + stackAM s.μ inv + call 6 + candidateM s.κ s.ℓ s.steps + 2 * ctor 2 + body

/-- **`extractF` on a shape**: the tables, the forward index `fwd`, the bytecode's words, the
seed, both replays, both decoders, the finish. -/
def extractM (s : Shape) (fwd desc inv : ℕ) : ℕ :=
  gTables + 3 * letIn + call 2 + fwd + letIn + call 1 + bytecodeWordsM s.ℓ + letIn + pubDigestM +
    call 3 + seedM s.ℓ + opt + startStateM + call 3 + gSkel + skelReplayM s.sizesOps s.roots +
    opt + (gDecSizes + 439 * (16 * 2 ^ s.ℓ)) + opt + call 3 + skelReplayM s.bodyOps s.roots +
    opt + gDecBody + opt + call 12 + finishM s desc inv + field + body

/-- The shapes the verifier admits, as the models need them: the stack holds the memory, the
bytecode and the step cap (`logMemory_lt_stackLog`, `logBytecode_lt_stackLog`,
`stepCapLite_le_stack`), the replay at most a path a query (`replayN_paths_le`), and the
skeletons' and roots' sizes over the deployed table (to be checked there). -/
structure Shape.Admitted (s : Shape) : Prop where
  stack : 16 ≤ s.μ
  memory : s.κ < s.μ
  program : s.ℓ < s.μ
  steps : s.steps ≤ 2 ^ s.μ
  paths : s.paths ≤ s.queries + 1
  roots : s.roots ≤ 64
  ops : s.sizesOps + s.bodyOps ≤ 2 ^ 17
  words : s.words.length ≤ 64
  leaves : leafCount s.words ≤ 2 ^ s.μ
  leafWords : leafWords s.words ≤ 2 ^ (s.μ + 5)
  cols : colCount s.words ≤ 2 ^ s.μ
  colWords : colWords s.words ≤ 2 ^ (s.μ + 5)

/-! ## Closed forms -/

theorem capOfM_eq (r : ℕ) : capOfM r = r * capRootM + (opt + body) :=
  rec_eq (fun _ ↦ rfl) _

/-- `stackA`'s price per stack word. -/
def stackPerM : ℕ :=
  (10 * A + 2) + (field + word) + step + (7 * A + 4) + (2 * get + step) + (7 * A + 4) +
    (2 * get + 2 * num + 2 * pow2 + step + (7 * A + 4))

/-- `stackA`'s price but its transforms' and its words'. -/
def stackBaseM : ℕ :=
  call 2 + num + letIn + 64 * (2 * call 2 + (8 * A + 5) + 2 * stop + 2 * (10 * A + 4) + pow2 +
    step) + stop + 64 * (7 * A + 4) + (10 * A + 4) + letIn + stop + (10 * A + 4) + body

/-- **`stackA`**: `64` inverse transforms, then per stack word. -/
theorem stackAM_le {μ : ℕ} (hμ : 6 ≤ μ) (inv : ℕ) :
    stackAM μ inv ≤ 64 * inv + 2 ^ μ * stackPerM + stackBaseM := by
  unfold stackAM stackPerM stackBaseM
  simp only [ofFn, mapArr, loop, arrOfList, arrToList]
  rw [show 2 ^ μ = 2 ^ (μ - 6) * 64 by
    rw [show (64 : ℕ) = 2 ^ 6 from rfl, ← pow_add, Nat.sub_add_cancel hμ]]
  generalize 2 ^ (μ - 6) = y
  ring_nf
  omega

/-- The constants the total reads. -/
theorem extract_atoms : call 1 = 33 ∧ call 2 = 45 ∧ call 3 = 57 ∧ call 6 = 93 ∧ call 12 = 165 ∧
    letIn = 12 ∧ opt = 53 ∧ field = 18 ∧ num = 24 ∧ pow2 = 22 ∧ case = 29 ∧ ctor 1 = 25 ∧
    ctor 2 = 37 ∧ body = 25 ∧ gLvC = 2 ^ 19 ∧ gTables = 2 ^ 28 ∧ gSkel = 2 ^ 29 ∧
    gDecSizes = 2 ^ 29 ∧ gDecBody = 2 ^ 29 ∧ pubDigestM = 1172 ∧ startStateM = 216 ∧
    capRootM = 207 ∧ rootM = 1049612 ∧ stackPerM = 1808 ∧ stackBaseM = 75628 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **The fast extractor's price model**, on an admitted shape, with the other agent's forward
index (`fwd`), descent (`desc`) and inverse transform (`inv`) within their bounds. -/
theorem extractM_le {s : Shape} (hs : s.Admitted) {fwd desc inv C C₁ C₀ : ℕ}
    (hfwd : fwd ≤ C₁ * s.queries + C₀) (hdesc : desc ≤ C * s.μ ^ 2 * 2 ^ s.μ)
    (hinv : inv ≤ (2059 + 1209 * (s.μ - 6)) * 2 ^ (s.μ - 6) + 49530 * (s.μ - 6) + 1081) :
    extractM s fwd desc inv ≤
      2 ^ 35 + C₀ + (C + 2 ^ 15) * s.μ ^ 2 * 2 ^ s.μ + (C₁ + 2 ^ 17) * s.queries := by
  obtain ⟨μ, κ, ℓ, S, N, P, r, n₁, n₂, rs⟩ := s
  obtain ⟨hμ, hκ, hℓ, hS, hP, hr, hn, hrs, hlc, hlw, hcc, hcw⟩ := hs
  dsimp only at *
  have hseed := seedM_le ℓ
  have hbc := bytecodeWordsM_le ℓ
  have hsk₁ := skelReplayM_le n₁ r hr
  have hsk₂ := skelReplayM_le n₂ r hr
  have hti := transcriptIndexM_le N P hP
  have hw := wordsM_le rs
  have hst := stackAM_le (by omega : 6 ≤ μ) inv
  have hcand := candidateM_le κ ℓ S
  have hcap := capOfM_eq r
  have ha : 2 * 2 ^ ℓ ≤ 2 ^ μ := by
    rw [← pow_succ']; exact Nat.pow_le_pow_right two_pos hℓ
  have hb : 2 * 2 ^ κ ≤ 2 ^ μ := by
    rw [← pow_succ']; exact Nat.pow_le_pow_right two_pos hκ
  obtain ⟨-, -, e₁, e₂, e₃, e₄, e₅⟩ := sponge_eq
  obtain ⟨-, e₆, e₇, -⟩ := nodes_eq
  obtain ⟨-, e₈, e₉, e₁₀, e₁₁⟩ := runner_eq
  obtain ⟨a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈, a₉, a₁₀, a₁₁, a₁₂, a₁₃, a₁₄, a₁₅, a₁₆, a₁₇, a₁₈, a₁₉,
    a₂₀, a₂₁, a₂₂, a₂₃, a₂₄, a₂₅⟩ := extract_atoms
  unfold extractM finishM
  simp only [e₁, e₂, e₃, e₄, e₅, e₆, e₇, e₈, e₉, e₁₀, e₁₁, a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈, a₉,
    a₁₀, a₁₁, a₁₂, a₁₃, a₁₄, a₁₅, a₁₆, a₁₇, a₁₈, a₁₉, a₂₀, a₂₁, a₂₂, a₂₃, a₂₄, a₂₅] at *
  obtain ⟨m, rfl⟩ : ∃ m, μ = m + 6 := ⟨μ - 6, by omega⟩
  rw [Nat.add_sub_cancel] at hinv
  rw [show m + 6 + 5 = m + 11 by rfl, pow_add] at hlw hcw
  rw [pow_add] at *
  have hm : m ≤ 2 ^ m := Nat.lt_two_pow_self.le
  generalize 2 ^ m = y at *
  generalize 2 ^ ℓ = a at *
  generalize 2 ^ κ = b at *
  have h₁ : 10 * y ≤ m * y := Nat.mul_le_mul_right y (by omega)
  have h₂ : 10 * (m * y) ≤ m * (m * y) := Nat.mul_le_mul_right _ (by omega)
  ring_nf at *
  omega
end

end LeanVM.Ram.Price.Ext
