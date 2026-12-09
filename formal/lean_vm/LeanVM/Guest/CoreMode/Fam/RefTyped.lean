/-
  LeanVM.Guest.CoreMode.Fam.RefTyped

  The reference's token map from two images of one tree, its token values re-chosen as `W` and as
  `W + 1` of their creators (`tauOf`): the reference run typed by it (`runTyped_two`), the other image
  running alike, the image re-tokened (`retokOk_two`), each token continued once and after its creation,
  the public input's cells holding none (`refTok_two`).
-/

module

public import LeanVM.Guest.CoreMode.Fam.RefTable
import LeanVM.Guest.CoreMode.Fam.RefRetok
import LeanVM.Prover.ExecuteCompleteLog
import LeanVM.Prover.ExecuteCompleteOp
import LeanVM.Semantics.Lemmas
import LeanVM.Parameters.Generator

/-!
# The reference's token map from two images

Two images of one tree, its token values re-chosen as `W` of their creators in the first (the reference)
and as `W + 1` in the second (`Related`): at each cell they hold one word, or a token `j` (`TokAt`), `W j`
and `W j + 1`. `tauOf` names at each cell the token the two hold there. It reads only the two words at the
cell, so two cells holding the same two words hold the same token, and a cell the two agree on holds none.

* `opTyped_of`: an instruction executing on both images at a frame is typed by `tauOf` (`Mode.OpTyped`) when
  it reads or writes as a word only cells of its frame the two agree on (`OpKinded` by the frame's token
  slots `T`, `FrameKinds`), a copy multiplies by a cell holding `1`, and a `KECCAK` creates the token of its
  index and continues one (`KTokAt`). A copy's and a `DEREF`'s two cells hold the same two words on both
  images, so the same token.
* `runTyped_two`: the reference run typed, step by step, the other image running alike (`executeWith_retok`).
* `contRef_two`, `retokOk_two`: the run's continuations are the tree's (`cont`), so the order of the chains
  `τ` names is the tree's, and the reference holds at each token cell the token word of its creator.
* `refTok_two`: `Mode.RefTok` from `TwoImg` and the `KECCAK`s' exactness.
-/

namespace LeanVM.Guest.EndExec

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Prover.Exec

@[expose] public section

/-! ## Two related images and their token map -/

section

variable {κ1 κ2 : ℕ} (W : ℕ → E) (N : ℕ) (img1 : MemoryImage κ1) (img2 : MemoryImage κ2)

/-- **Two images re-tokened by `W` and `W + 1`**: at each cell they hold one word, or the first `W j` and the
second `W j + 1` for a token `j < N`. -/
def Related : Prop :=
  ∀ c : ℕ, img2.read (g ^ c) = img1.read (g ^ c) ∨
    ∃ j < N, img1.read (g ^ c) = some (W j) ∧ img2.read (g ^ c) = some (W j + 1)

/-- The two words `x`, `y` are the token `j < N`'s. -/
def WordsTok (x y : Option E) (j : ℕ) : Prop := j < N ∧ x = some (W j) ∧ y = some (W j + 1)

open Classical in
/-- The token two words are, the least. -/
noncomputable def tokOfWords (x y : Option E) : Option ℕ :=
  if h : ∃ j, WordsTok W N x y j then some (Nat.find h) else none

/-- The cell `c` holds the token `j < N` on the two images. -/
def TokAt (c j : ℕ) : Prop := WordsTok W N (img1.read (g ^ c)) (img2.read (g ^ c)) j

/-- **The token map of two images**: at a cell holding a token on both, the least such token. -/
noncomputable def tauOf (c : ℕ) : Option ℕ := tokOfWords W N (img1.read (g ^ c)) (img2.read (g ^ c))

end

section

variable {κ1 κ2 : ℕ} {W : ℕ → E} {N : ℕ} {img1 : MemoryImage κ1} {img2 : MemoryImage κ2}

open Classical in
theorem tauOf_some {c j : ℕ} (h : tauOf W N img1 img2 c = some j) : TokAt W N img1 img2 c j := by
  unfold tauOf tokOfWords at h
  split_ifs at h with hc
  cases h
  exact Nat.find_spec hc

/-- A cell the two images agree on holds no token. -/
theorem tauOf_of_eq {c : ℕ} (h : img2.read (g ^ c) = img1.read (g ^ c)) : tauOf W N img1 img2 c = none := by
  unfold tauOf tokOfWords
  split_ifs with hc
  · exfalso
    obtain ⟨j, -, h1, h2⟩ := hc
    rw [h, h1, Option.some.injEq] at h2
    exact zero_ne_one (add_left_cancel ((add_zero _).trans h2))
  · rfl

/-- On related images, a cell with no token holds one word. -/
theorem tauOf_none (hR : Related W N img1 img2) {c : ℕ} (h : tauOf W N img1 img2 c = none) :
    img2.read (g ^ c) = img1.read (g ^ c) := by
  rcases hR c with e | ⟨j, hj, h1, h2⟩
  · exact e
  · unfold tauOf tokOfWords at h
    split_ifs at h with hc
    exact absurd ⟨j, hj, h1, h2⟩ hc

open Classical in
/-- With `W` injective below `N`, a cell holding the token `j` names it. -/
theorem tauOf_eq (hinj : Set.InjOn W (Set.Iio N)) {c j : ℕ} (h : TokAt W N img1 img2 c j) :
    tauOf W N img1 img2 c = some j := by
  unfold tauOf tokOfWords
  split_ifs with hc
  · obtain ⟨h0, h1, -⟩ := Nat.find_spec hc
    obtain ⟨hj, h1', -⟩ := h
    exact congrArg some (hinj h0 hj (Option.some.inj (h1.symm.trans h1')))
  · exact absurd ⟨j, h⟩ hc

/-- Two cells holding the same words on both images hold the same token. -/
theorem tauOf_congr {c c' : ℕ} (h1 : img1.read (g ^ c) = img1.read (g ^ c'))
    (h2 : img2.read (g ^ c) = img2.read (g ^ c')) : tauOf W N img1 img2 c = tauOf W N img1 img2 c' := by
  unfold tauOf
  rw [h1, h2]

end

/-! ## One instruction -/

/-- **An instruction kinded by its frame's token slots `T`**, `O` the offsets holding `1`: what it reads or writes
as a word lies at no token slot, but a `MUL` by a cell holding `1` (a copy) and a `KECCAK`'s token cells. -/
def OpKinded (T O : ℕ → Bool) : Op → Bool
  | .xor a b c => !T a && !T b && !T c
  | .mul a b c => (!T a && !T b && !T c) || (!T b && O b) || (!T a && O a)
  | .set o _ => !T o
  | .deref a _ _ _ => !T a
  | .jump c d f => !T c && !T d && !T f
  | .keccak ins _ out _ fl => (List.finRange 9).all (fun c => fl.skips c || !T (ins.getD c.val 0)) &&
      (!(fl.sw.isSome || fl.w0) || !T out) && (!(fl.sw.isSome || fl.w1) || !T (out + 1))

section

variable {κ1 κ2 : ℕ} (W : ℕ → E) (N : ℕ) (img1 : MemoryImage κ1) (img2 : MemoryImage κ2)

/-- **The frame at `fp` by its token slots `T`**: the two images agree at its offsets outside `T`, and the
reference holds `1` at the offsets `O`. -/
structure FrameKinds (fp : ℕ) (T O : ℕ → Bool) : Prop where
  data : ∀ x, T x = false → img2.read (g ^ (fp + x)) = img1.read (g ^ (fp + x))
  one : ∀ x, O x = true → refMem img1 (fp + x) = 1

/-- **A `KECCAK`'s token cells** at frame `fp`, `j` its index, `cont` the step it continues: under `more` the
cell it creates holds the token `j`, a linked one's token cell the token `cont`, none for one not linked. -/
def KTokAt (fp j : ℕ) (cont : Option ℕ) : Op → Prop
  | .keccak _ tok out _ fl => (fl.more = true → TokAt W N img1 img2 (fp + (out + 2)) j) ∧
      (fl.linked = true → ∃ w, cont = some w ∧ TokAt W N img1 img2 (fp + tok) w) ∧
      (fl.linked = false → cont = none)
  | _ => True

end

private theorem guard_of {p : Prop} [Decidable p] {u : Unit} (h : (guard p : Option Unit) = some u) : p := by
  unfold guard at h
  split_ifs at h with hp
  exact hp

section

variable {κ1 κ2 : ℕ} {W : ℕ → E} {N : ℕ} {img1 : MemoryImage κ1} {img2 : MemoryImage κ2}

/-- **An instruction executing on both images is typed by their token map**: kinded by its frame's token slots,
the frame's other cells agreeing, its multiplier `1` in a copy, a `KECCAK`'s token cells its own. -/
theorem opTyped_of (hκ : κ1 ≤ 28) (hinj : Set.InjOn W (Set.Iio N)) {pc : K} {fp : ℕ} (hfp : fp < maxCells)
    {ins : LeanIsaInstruction} {op : Op} (hio : OpOf ins op) (hsm : OpSmall op) {T O : ℕ → Bool}
    (hk : OpKinded T O op = true) (hF : FrameKinds img1 img2 fp T O) {j : ℕ} {cont : Option ℕ}
    (hK : KTokAt W N img1 img2 fp j cont op) {R1 R2 : Registers K}
    (h1 : executeWith img1.read ⟨pc, g ^ fp⟩ ins = some R1) (h2 : executeWith img2.read ⟨pc, g ^ fp⟩ ins = some R2) :
    Mode.OpTyped (tauOf W N img1 img2) (refMem img1) fp j op := by
  have nz : ∀ x, T x = false → tauOf W N img1 img2 (fp + x) = none := fun x hx ↦ tauOf_of_eq (hF.data x hx)
  have hrd := refRd_img hκ img1
  -- the frame's cells, as `executeWith` reads them
  have dat : ∀ x, T x = false → img2.read (g ^ fp * g ^ x) = img1.read (g ^ fp * g ^ x) := fun x hx ↦ by
    rw [← pow_add]; exact hF.data x hx
  -- two cells holding the same words on both images
  have same : ∀ x y, img1.read (g ^ fp * g ^ x) = img1.read (g ^ fp * g ^ y) →
      img2.read (g ^ fp * g ^ x) = img2.read (g ^ fp * g ^ y) →
      tauOf W N img1 img2 (fp + x) = tauOf W N img1 img2 (fp + y) := fun x y e1 e2 ↦ by
    rw [← pow_add, ← pow_add] at e1 e2
    exact tauOf_congr e1 e2
  cases op with
  | xor a b c =>
    simp only [OpKinded, Bool.and_eq_true, Bool.not_eq_true'] at hk
    exact ⟨nz a hk.1.1, nz b hk.1.2, nz c hk.2⟩
  | set o k =>
    simp only [OpKinded, Bool.not_eq_true'] at hk
    exact nz o hk
  | jump c d f =>
    simp only [OpKinded, Bool.and_eq_true, Bool.not_eq_true'] at hk
    exact ⟨nz c hk.1.1, nz d hk.1.2, nz f hk.2⟩
  | mul a b c =>
    cases ins <;> simp only [OpOf] at hio
    obtain ⟨rfl, rfl, rfl⟩ := hio
    simp only [executeWith, Option.bind_eq_bind, Option.bind_eq_some_iff] at h1 h2
    obtain ⟨vA, hA, vB, hB, vC, hC, u, hg, -⟩ := h1
    obtain ⟨vA', hA', vB', hB', vC', hC', u', hg', -⟩ := h2
    have e1 := guard_of hg
    have e2 := guard_of hg'
    simp only [OpKinded, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hk
    rcases hk with (⟨⟨ha, hb⟩, hc⟩ | ⟨hb, ho⟩) | ⟨ha, ho⟩
    · exact Or.inl ⟨nz a ha, nz b hb, nz c hc⟩
    · -- a copy of `a` by the `1` at `b`
      have hM : refMem img1 (fp + b) = 1 := hF.one b ho
      have h1B : vB = 1 := by rw [← (hrd.at hfp hsm.2.1 hB).2, hM]
      have h2B : vB' = 1 := by rw [dat b hb, hB, Option.some.injEq] at hB'; rw [← hB', h1B]
      rw [h1B, mul_one] at e1
      rw [h2B, mul_one] at e2
      refine Or.inr (Or.inl ⟨nz b hb, hM, same c a ?_ ?_⟩)
      · rw [hC, hA, e1]
      · rw [hC', hA', e2]
    · have hM : refMem img1 (fp + a) = 1 := hF.one a ho
      have h1A : vA = 1 := by rw [← (hrd.at hfp hsm.1 hA).2, hM]
      have h2A : vA' = 1 := by rw [dat a ha, hA, Option.some.injEq] at hA'; rw [← hA', h1A]
      rw [h1A, one_mul] at e1
      rw [h2A, one_mul] at e2
      refine Or.inr (Or.inr ⟨nz a ha, hM, same c b ?_ ?_⟩)
      · rw [hC, hB, e1]
      · rw [hC', hB', e2]
  | deref a o o3 mode =>
    cases ins <;> simp only [OpOf] at hio
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hio
    simp only [OpKinded, Bool.not_eq_true'] at hk
    simp only [executeWith, Option.bind_eq_bind, Option.bind_eq_some_iff] at h1 h2
    obtain ⟨p, hp, -, -, v3, h3, v2, hv2, u, hg, -⟩ := h1
    obtain ⟨p', hp', -, -, v3', h3', v2', hv2', u', hg', -⟩ := h2
    have hM : refMem img1 (fp + a) = p := (hrd.at hfp hsm.1 hp).2
    have hpp : p' = p := by rw [dat a hk, hp, Option.some.injEq] at hp'; exact hp'.symm
    subst hpp
    refine ⟨nz a hk, fun i hi ↦ ?_⟩
    rw [hM] at hi
    rw [hi] at hv2 hv2'
    have e1 := guard_of hg
    have e2 := guard_of hg'
    cases mode with
    | cell =>
      change tauOf W N img1 img2 i = tauOf W N img1 img2 (fp + o3)
      rw [← pow_add] at h3 h3'
      exact tauOf_congr (by rw [hv2, h3, e1]; rfl) (by rw [hv2', h3', e2]; rfl)
    | pc =>
      change tauOf W N img1 img2 i = none
      exact tauOf_of_eq (by rw [hv2, hv2', e1, e2]; rfl)
    | fp =>
      change tauOf W N img1 img2 i = none
      exact tauOf_of_eq (by rw [hv2, hv2', e1, e2]; rfl)
  | keccak ins' tok out imm flags =>
    simp only [OpKinded, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.all_eq_true,
      List.mem_finRange, true_implies] at hk
    obtain ⟨⟨hm, hw0⟩, hw1⟩ := hk
    obtain ⟨hmore, hlink, -⟩ := hK
    refine ⟨fun c hc ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ tauOf_eq hinj (hmore h), fun h ↦ ?_⟩
    · rcases hm c with e | e
      · rw [hc] at e; cases e
      · exact nz _ e
    · rcases hw0 with e | e
      · simp only [Bool.or_eq_true] at h; exact absurd h (by simpa using e)
      · exact nz _ e
    · rcases hw1 with e | e
      · simp only [Bool.or_eq_true] at h; exact absurd h (by simpa using e)
      · exact nz _ e
    · obtain ⟨w, -, hw⟩ := hlink h
      exact ⟨w, tauOf_eq hinj hw⟩

end

/-! ## The run -/

/-- A run that reaches the final state steps from each state it passes before. -/
theorem step_some_of_run {κ : ℕ} {prog : LeanIsaProgram} {L : MemoryImage κ} {k m : ℕ} {R : Registers K}
    (hk : run prog L k Registers.initial = some R) (hm : run prog L m Registers.initial = some (Registers.final prog))
    (hne : R ≠ Registers.final prog) : ∃ R', LeanVM.Semantics.step prog L R = some R' := by
  rcases Nat.lt_or_ge k m with hlt | hge
  · obtain ⟨d, rfl⟩ : ∃ d, m = k + (d + 1) := ⟨m - k - 1, by omega⟩
    obtain ⟨R1, h1, h2⟩ := run_prefix hm
    rw [hk, Option.some.injEq] at h1
    subst h1
    rw [run_succ_of_ne_final hne, Option.bind_eq_bind, Option.bind_eq_some_iff] at h2
    obtain ⟨R', hs, -⟩ := h2
    exact ⟨R', hs⟩
  · obtain ⟨d, rfl⟩ : ∃ d, k = m + d := ⟨k - m, by omega⟩
    rw [run_add, hm] at hk
    cases d with
    | zero => exact absurd (Option.some.inj hk).symm hne
    | succ d =>
      change run prog L (d + 1) (Registers.final prog) = some R at hk
      rw [run_succ_of_eq rfl] at hk
      cases hk

/-- A state before a run's last is not the final state. -/
theorem ne_final_of_lt {κ : ℕ} {prog : LeanIsaProgram} {L : MemoryImage κ} {k n : ℕ} {R R' : Registers K}
    (hk : run prog L k Registers.initial = some R) (hn : run prog L n Registers.initial = some R') (hlt : k < n) :
    R ≠ Registers.final prog := by
  obtain ⟨R1, h1, h2⟩ := run_intermediate hn hlt
  rw [hk, Option.some.injEq] at h1
  rw [h1]; exact h2

section

variable {κ1 κ2 : ℕ} (prog : LeanIsaProgram) (C : Ctx) (W : ℕ → E) (N : ℕ) (img1 : MemoryImage κ1)
  (img2 : MemoryImage κ2) (n : ℕ) (cont : ℕ → Option ℕ)

/-- **A reference and its shadow**: two images re-tokened by `W` and `W + 1` (`Related`), `W` injective below
the `N` `KECCAK` steps of the reference's run of `n` steps; both runs halt, the reference's at frames below
`maxCells`; each instruction of the reference run kinded by its frame's token slots, the frame's other cells
agreeing; where the shadow's run agrees so far, a `KECCAK`'s token cells its own and the step it continues `cont`
of its index; `cont` continues an
earlier step, each at most once; the final state no linked `KECCAK`; the public input's cells agreeing. -/
structure TwoImg : Prop where
  rel : Related W N img1 img2
  inj : Set.InjOn W (Set.Iio N)
  small : κ1 ≤ 28
  run1 : run prog img1 n Registers.initial = some (Registers.final prog)
  run2 : ∃ n2, run prog img2 n2 Registers.initial = some (Registers.final prog)
  len : (keccakStepsInRun prog img1 n Registers.initial).length = N
  frames : ∀ k < n, ∀ rg, run prog img1 k Registers.initial = some rg → ∃ fp < maxCells, rg.fp = g ^ fp
  step : ∀ k < n, ∀ pc fp op, fp < maxCells → run prog img1 k Registers.initial = some ⟨g ^ pc, g ^ fp⟩ →
    C.ops[pc]? = some op → ∃ T O, OpKinded T O op = true ∧ FrameKinds img1 img2 fp T O
  ktok : ∀ k < n, run prog img2 k Registers.initial = run prog img1 k Registers.initial →
    keccakStepsInRun prog img2 k Registers.initial = keccakStepsInRun prog img1 k Registers.initial →
    ∀ pc fp op, fp < maxCells → run prog img1 k Registers.initial = some ⟨g ^ pc, g ^ fp⟩ → C.ops[pc]? = some op →
      KTokAt W N img1 img2 fp (Mode.kIdx prog img1 k) (cont (Mode.kIdx prog img1 k)) op
  before : ∀ j w, cont j = some w → w < j
  linear : ∀ j j' w, cont j = some w → cont j' = some w → j = j'
  final : ∀ pc fp, run prog img1 n Registers.initial = some ⟨g ^ pc, g ^ fp⟩ →
    ∀ ins tok out imm fl, C.ops[pc]? = some (.keccak ins tok out imm fl) → fl.linked = false
  input : img2.read (g ^ 0) = img1.read (g ^ 0) ∧ img2.read (g ^ 1) = img1.read (g ^ 1)

end

section

variable {κ1 κ2 : ℕ} {prog : LeanIsaProgram} {adv : Advice} {C : Ctx} {W : ℕ → E} {N : ℕ}
  {img1 : MemoryImage κ1} {img2 : MemoryImage κ2} {n : ℕ} {cont : ℕ → Option ℕ}

/-- **One step of the reference run**: where the shadow's run agrees, its instruction is typed and the shadow
steps as the reference does. -/
theorem two_step (hC : Ctx.of prog adv = .ok C) (h : TwoImg prog C W N img1 img2 n cont) {k : ℕ} (hk : k < n)
    (heq : run prog img2 k Registers.initial = run prog img1 k Registers.initial)
    (hks : keccakStepsInRun prog img2 k Registers.initial = keccakStepsInRun prog img1 k Registers.initial)
    {pc fp : ℕ} {op : Op}
    (hfp : fp < maxCells) (hR : run prog img1 k Registers.initial = some ⟨g ^ pc, g ^ fp⟩)
    (hop : C.ops[pc]? = some op) :
    Mode.OpTyped (tauOf W N img1 img2) (refMem img1) fp (Mode.kIdx prog img1 k) op ∧
      LeanVM.Semantics.step prog img2 ⟨g ^ pc, g ^ fp⟩ = LeanVM.Semantics.step prog img1 ⟨g ^ pc, g ^ fp⟩ := by
  obtain ⟨ins, hf, hio, hsm⟩ := op_fetch hC hop
  have hne := ne_final_of_lt hR h.run1 hk
  obtain ⟨R1, hs1⟩ := step_some_of_run hR h.run1 hne
  obtain ⟨n2, hrun2⟩ := h.run2
  obtain ⟨R2, hs2⟩ := step_some_of_run (heq.trans hR) hrun2 hne
  rw [step_of_fetch_eq_some hf] at hs1 hs2
  obtain ⟨T, O, hkd, hF⟩ := h.step k hk pc fp op hfp hR hop
  have hK := h.ktok k hk heq hks pc fp op hfp hR hop
  have hty := opTyped_of h.small h.inj hfp hio hsm hkd hF hK hs1 hs2
  refine ⟨hty, ?_⟩
  rw [step_of_fetch_eq_some hf, step_of_fetch_eq_some hf]
  refine (executeWith_retok h.small (fun c hc ↦ tauOf_none h.rel hc) (fun c c' w hc hc' ↦ ?_) hfp hio hsm hty
    hs1).trans hs1.symm
  obtain ⟨-, -, e⟩ := tauOf_some hc
  obtain ⟨-, -, e'⟩ := tauOf_some hc'
  rw [e, e']
  exact ⟨rfl, rfl⟩

/-- **The shadow runs as the reference does**, step by step, its `KECCAK` steps the reference's. -/
theorem run_two (hC : Ctx.of prog adv = .ok C) (h : TwoImg prog C W N img1 img2 n cont) :
    ∀ k ≤ n, run prog img2 k Registers.initial = run prog img1 k Registers.initial ∧
      keccakStepsInRun prog img2 k Registers.initial = keccakStepsInRun prog img1 k Registers.initial := by
  intro k hk
  induction k with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    obtain ⟨heq, hks⟩ := ih (by omega)
    obtain ⟨R, hR, -⟩ := run_intermediate h.run1 (show k < n by omega)
    obtain ⟨fp, hfp, hfpR⟩ := h.frames k (by omega) R hR
    have hne := ne_final_of_lt hR h.run1 (by omega)
    obtain ⟨R1, hs⟩ := step_some_of_run hR h.run1 hne
    obtain ⟨ins, hf⟩ : ∃ ins, prog.fetch R.pc = some ins := by
      cases hf : prog.fetch R.pc with
      | none => rw [step_eq_none_of_fetch_eq_none hf] at hs; cases hs
      | some ins => exact ⟨ins, rfl⟩
    obtain ⟨i, op, hpc, hop, -, -⟩ := fetch_op hC hf
    obtain ⟨Rpc, Rfp⟩ := R
    obtain rfl : Rpc = g ^ i := hpc
    obtain rfl : Rfp = g ^ fp := hfpR
    have hst := (two_step hC h (by omega) heq hks hfp hR hop).2
    refine ⟨?_, ?_⟩
    · rw [run_add k 1, run_add k 1, heq, hR]
      show run prog img2 1 _ = run prog img1 1 _
      rw [run_succ_of_ne_final hne, run_succ_of_ne_final hne, hst]
      rfl
    · rw [keccakStepsInRun_add (n := 1) hR, keccakStepsInRun_add (n := 1) (heq.trans hR), hks]
      simp only [keccakStepsInRun, hst]

/-- **The reference run typed by the token map of the two images.** -/
theorem runTyped_two (hC : Ctx.of prog adv = .ok C) (h : TwoImg prog C W N img1 img2 n cont) :
    ∀ k < n, ∀ pc fp op, fp < maxCells → run prog img1 k Registers.initial = some ⟨g ^ pc, g ^ fp⟩ →
      C.ops[pc]? = some op → Mode.OpTyped (tauOf W N img1 img2) (refMem img1) fp (Mode.kIdx prog img1 k) op :=
  fun k hk _ _ _ hfp hR hop ↦
    (two_step hC h hk (run_two hC h k hk.le).1 (run_two hC h k hk.le).2 hfp hR hop).1

/-- A `KECCAK`'s token cells at a step of the reference run. -/
theorem ktok_two (hC : Ctx.of prog adv = .ok C) (h : TwoImg prog C W N img1 img2 n cont) {k : ℕ} (hk : k < n)
    {pc fp : ℕ} {op : Op} (hfp : fp < maxCells) (hR : run prog img1 k Registers.initial = some ⟨g ^ pc, g ^ fp⟩)
    (hop : C.ops[pc]? = some op) :
    KTokAt W N img1 img2 fp (Mode.kIdx prog img1 k) (cont (Mode.kIdx prog img1 k)) op :=
  h.ktok k hk (run_two hC h k hk.le).1 (run_two hC h k hk.le).2 pc fp op hfp hR hop

/-! ## The continuations -/

/-- An instruction the executor decodes as a `KECCAK` is one. -/
theorem opcode_of_keccak {ins : LeanIsaInstruction} {ks : Array ℕ} {tok out : ℕ} {imm : K} {fl : KeccakFlags}
    (h : OpOf ins (.keccak ks tok out imm fl)) : ins.opcode = .keccak := by
  cases ins <;> simp only [OpOf] at h
  rfl

/-- A `KECCAK` decodes as one. -/
theorem keccak_of_opcode {ins : LeanIsaInstruction} {op : Op} (hk : ins.opcode = .keccak) (h : OpOf ins op) :
    ∃ ks tok out imm fl, op = .keccak ks tok out imm fl := by
  cases ins <;> simp only [LeanIsaInstruction.opcode, reduceCtorEq] at hk
  cases op <;> simp only [OpOf] at h
  exact ⟨_, _, _, _, _, rfl⟩

/-- **A continuation of the reference run is the tree's**: a step continuing the token `w` (`Mode.ContAt`) is a
`KECCAK` step of the run, its index below `N`, continuing `cont` of its index. -/
theorem contAt_two (hC : Ctx.of prog adv = .ok C) (h : TwoImg prog C W N img1 img2 n cont) {k w : ℕ}
    (hc : Mode.ContAt prog C img1 (tauOf W N img1 img2) k w) :
    k < n ∧ Mode.kIdx prog img1 k < N ∧ cont (Mode.kIdx prog img1 k) = some w ∧
      ∃ R, run prog img1 k Registers.initial = some R ∧ ∃ i, prog.fetch R.pc = some i ∧ i.opcode = .keccak := by
  obtain ⟨pc, fp, ins, tok, out, imm, fl, hfp, hR, hop, hl, hw⟩ := hc
  obtain ⟨i, hf, hio, -⟩ := op_fetch hC hop
  have hkk : ∃ i, prog.fetch (⟨g ^ pc, g ^ fp⟩ : Registers K).pc = some i ∧ i.opcode = .keccak :=
    ⟨i, hf, opcode_of_keccak hio⟩
  have hk : k < n := by
    by_contra hge
    obtain ⟨d, rfl⟩ : ∃ d, k = n + d := ⟨k - n, by omega⟩
    rw [run_add, h.run1] at hR
    cases d with
    | zero =>
      have := h.final pc fp (by rw [h.run1]; exact hR) ins tok out imm fl hop
      rw [hl] at this; cases this
    | succ d =>
      change run prog img1 (d + 1) (Registers.final prog) = _ at hR
      rw [run_succ_of_eq rfl] at hR
      cases hR
  have hK := ktok_two hC h hk hfp hR hop
  obtain ⟨w', hcw, hw'⟩ := hK.2.1 hl
  rw [tauOf_eq h.inj hw'] at hw
  cases hw
  have hlt := kIdx_lt hk hR hkk h.run1
  have hN : Mode.kIdx prog img1 n = N := h.len
  exact ⟨hk, hN ▸ hlt, hcw, _, hR, hkk⟩

/-- **The tree's continuation is the reference run's**: the `j`-th `KECCAK` step continuing `cont j` continues it
(`Mode.ContAt`). -/
theorem cont_contAt (hC : Ctx.of prog adv = .ok C) (h : TwoImg prog C W N img1 img2 n cont) {j w : ℕ} (hj : j < N)
    (hw : cont j = some w) : ∃ k, Mode.ContAt prog C img1 (tauOf W N img1 img2) k w ∧ Mode.kIdx prog img1 k = j := by
  have hj' : j < (keccakStepsInRun prog img1 n Registers.initial).length := by rw [h.len]; exact hj
  obtain ⟨k, hkn, hR, hlen, ins, hf, hkk⟩ := keccakStepsInRun_get n Registers.initial h.run1 j hj'
  obtain ⟨fp, hfp, hfpR⟩ := h.frames k hkn _ hR
  obtain ⟨i, op, hpc, hop, hio, -⟩ := fetch_op hC hf
  obtain ⟨ks, tok, out, imm, fl, rfl⟩ := keccak_of_opcode hkk hio
  have hR' : run prog img1 k Registers.initial = some ⟨g ^ i, g ^ fp⟩ := by
    rw [hR, ← hpc, ← hfpR]
  have hkj : Mode.kIdx prog img1 k = j := hlen
  have hK := ktok_two hC h hkn hfp hR' hop
  rw [hkj] at hK
  cases hl : fl.linked
  · rw [hK.2.2 hl] at hw; cases hw
  · obtain ⟨w', hcw, hw'⟩ := hK.2.1 hl
    rw [hw, Option.some.injEq] at hcw
    subst hcw
    exact ⟨k, ⟨i, fp, ks, tok, out, imm, fl, hfp, hR', hop, hl, tauOf_eq h.inj hw'⟩, hkj⟩

/-- **The reference run's continuations are the tree's**, below `N` (`contRef`). -/
theorem contRef_two (hC : Ctx.of prog adv = .ok C) (h : TwoImg prog C W N img1 img2 n cont) {j : ℕ} (hj : j < N) :
    contRef prog C img1 (tauOf W N img1 img2) j = cont j := by
  unfold contRef
  rcases hcj : cont j with _ | w
  · split_ifs with hex
    · exfalso
      obtain ⟨k, w, hc, rfl⟩ := hex
      rw [(contAt_two hC h hc).2.2.1] at hcj
      cases hcj
    · rfl
  · have hP : ∀ k w', Mode.ContAt prog C img1 (tauOf W N img1 img2) k w' ∧ Mode.kIdx prog img1 k = j → w' = w := by
      rintro k w' ⟨hc, hkj⟩
      have e := (contAt_two hC h hc).2.2.1
      rw [hkj, hcj, Option.some.injEq] at e
      exact e.symm
    split_ifs with hex
    · exact congrArg some (hP _ _ hex.choose_spec.choose_spec)
    · obtain ⟨k, hk, hkj⟩ := cont_contAt hC h hj hcj
      exact absurd ⟨k, w, hk, hkj⟩ hex

/-- **Each token continued once.** -/
theorem linear_two (hC : Ctx.of prog adv = .ok C) (h : TwoImg prog C W N img1 img2 n cont) {k k' w : ℕ}
    (hc : Mode.ContAt prog C img1 (tauOf W N img1 img2) k w)
    (hc' : Mode.ContAt prog C img1 (tauOf W N img1 img2) k' w) : k = k' := by
  obtain ⟨-, -, e, R, hR, hf⟩ := contAt_two hC h hc
  obtain ⟨-, -, e', R', hR', hf'⟩ := contAt_two hC h hc'
  exact kIdx_inj hR hf hR' hf' (h.linear _ _ _ e e')

/-- **Each token continued after its creation.** -/
theorem before_two (hC : Ctx.of prog adv = .ok C) (h : TwoImg prog C W N img1 img2 n cont) {k w : ℕ}
    (hc : Mode.ContAt prog C img1 (tauOf W N img1 img2) k w) : w < Mode.kIdx prog img1 k :=
  h.before _ _ (contAt_two hC h hc).2.2.1

/-! ## The re-tokened image -/

/-- The order of the chains from the continuations alone. -/
private def orderOf (l : List (Option ℕ)) : List ℕ :=
  let next := l.zipIdx.foldl (fun next (c, j) ↦ match c with
    | some w => next.set! w (some j)
    | none => next) (Array.replicate l.length none)
  (l.zipIdx.filter (·.1.isNone)).flatMap fun (_, j) ↦ chainFrom next l.length j

private theorem keccakOrder_orderOf (ks : Array KStep) : keccakOrder ks = orderOf (ks.toList.map KStep.continues) := by
  unfold keccakOrder orderOf
  simp only [List.zipIdx_map, List.foldl_map, List.filter_map, List.flatMap_map, List.length_map,
    Array.length_toList, Function.comp_def, Prod.map]
  rfl

/-- **The order of the chains reads only the continuations.** -/
theorem orderPos_congr {ks ks' : Array KStep} (h : ks.toList.map KStep.continues = ks'.toList.map KStep.continues)
    (j : ℕ) : orderPos ks j = orderPos ks' j := by
  have hs : ks.size = ks'.size := by
    have := congrArg List.length h
    simpa using this
  unfold orderPos
  rw [keccakOrder_orderOf, keccakOrder_orderOf, h, hs]

/-- **A step's token word is one of its own**: below `2^30` steps of chains that each continue an earlier step at
most once, two steps' token words differ. -/
theorem tokWord_injOn {ks : Array KStep} (hc : ChainOk ks) (hN : ks.size ≤ 2 ^ 30) :
    Set.InjOn (tokWord ks) (Set.Iio ks.size) := by
  intro a ha b hb e
  have ha' := orderPos_lt hc ha
  have hb' := orderPos_lt hc hb
  have e' := gpow_injOn (by simp only [Set.mem_Iio]; omega) (by simp only [Set.mem_Iio]; omega) (ofK_injective e)
  have := getElem?_orderPos hc ha
  rw [show orderPos ks a = orderPos ks b by omega, getElem?_orderPos hc hb, Option.some.injEq] at this
  exact this.symm

/-- **The chains of `N` steps continuing `cont`**, the registers and hinted values left out. -/
def ksOf (N : ℕ) (cont : ℕ → Option ℕ) : Array KStep := Array.ofFn fun j : Fin N ↦ ⟨0, 0, cont j, true, default⟩

theorem ksOf_continues (N : ℕ) (cont : ℕ → Option ℕ) :
    (ksOf N cont).toList.map KStep.continues = List.ofFn fun j : Fin N ↦ cont j := by
  apply List.ext_getElem
  · simp [ksOf]
  · intro i h1 h2
    simp [ksOf]

/-- **Chains continuing earlier steps, each once**, are chains (`ChainOk`). -/
theorem chainOk_ksOf {N : ℕ} {cont : ℕ → Option ℕ} (hb : ∀ j w, cont j = some w → w < j)
    (hl : ∀ j j' w, cont j = some w → cont j' = some w → j = j') : ChainOk (ksOf N cont) := by
  have hk : ∀ j w, kPred (ksOf N cont) j = some w → cont j = some w := fun j w h ↦ by
    unfold kPred at h
    rcases hj : (ksOf N cont).toList[j]? with _ | k
    · rw [hj] at h; cases h
    · rw [hj, Option.bind_some] at h
      have hlt := (List.getElem?_eq_some_iff.mp hj).1
      simp only [ksOf, Array.toList_ofFn, List.length_ofFn] at hlt hj
      simp only [List.getElem?_ofFn, hlt, dite_true, Option.some.injEq] at hj
      rw [← hj] at h
      exact h
  exact ⟨fun j w h ↦ hb j w (hk j w h), fun j j' w h h' ↦ hl j j' w (hk j w h) (hk j' w h')⟩

/-- **The reference run's chains are the tree's**: the reference's continuations are `cont`'s. -/
theorem ksRef_continues (hC : Ctx.of prog adv = .ok C) (h : TwoImg prog C W N img1 img2 n cont)
    (V : ℕ → Vector UInt8 18) :
    (ksRef prog C img1 (tauOf W N img1 img2) V n).toList.map KStep.continues = List.ofFn fun j : Fin N ↦ cont j := by
  apply List.ext_getElem
  · simp [ksRef, h.len]
  · intro i h1 h2
    simp only [ksRef, List.getElem_map, Array.getElem_toList, Array.getElem_ofFn, List.getElem_ofFn]
    exact contRef_two hC h (by simpa using h2)

end

/-- **The reference re-tokened**: on a reference and its shadow (`TwoImg`), `W` the token words of chains with
the tree's continuations (`ks`), the reference holds at each cell its token map names the token word of its
creator in the order of the reference run's chains (`RetokOk`). -/
theorem retokOk_two {r : Ref} {C : Ctx} (hC : Ctx.of guestProgram r.adv = .ok C) {κ2 : ℕ}
    {img2 : MemoryImage κ2} {W : ℕ → E} {N : ℕ} {cont : ℕ → Option ℕ}
    (h : TwoImg guestProgram C W N r.img img2 r.n cont) {ks : Array KStep}
    (hks : ks.toList.map KStep.continues = List.ofFn fun j : Fin N ↦ cont j) (hW : ∀ j < N, W j = tokWord ks j)
    (V : ℕ → Vector UInt8 18) :
    RetokOk r (tauOf W N r.img img2) (ksRef guestProgram C r.img (tauOf W N r.img img2) V r.n) := by
  intro c w hc
  obtain ⟨hw, h1, -⟩ := tauOf_some hc
  rw [addressOfIndex, h1, hW w hw, tokWord, orderPos_congr ((ksRef_continues hC h V).trans hks.symm)]

section

variable {κ1 κ2 : ℕ} {prog : LeanIsaProgram} {adv : Advice} {C : Ctx} {W : ℕ → E} {N : ℕ}
  {img1 : MemoryImage κ1} {img2 : MemoryImage κ2} {n : ℕ} {cont : ℕ → Option ℕ}

/-- **The reference's token map** (`Mode.RefTok`) on a reference and its shadow: the run typed, each token
continued once and after its creation, the public input's cells holding none; each `KECCAK` agreeing with the
reference (`exact`) and the cells a hint writes agreeing on the two images (`hints`) given. -/
theorem refTok_two (hC : Ctx.of prog adv = .ok C) (h : TwoImg prog C W N img1 img2 n cont)
    {S : ℕ → KeccakState} {V : ℕ → Vector UInt8 18}
    (exact : ∀ k < n, ∀ pc fp ins tok out imm flags, fp < maxCells →
      run prog img1 k Registers.initial = some ⟨g ^ pc, g ^ fp⟩ →
      C.ops[pc]? = some (.keccak ins tok out imm flags) →
      Mode.KRef (tauOf W N img1 img2) (refMem img1) S fp (Mode.kIdx prog img1 k) ins tok out imm flags
        (V (Mode.kIdx prog img1 k)))
    (hints : ∀ s : St, (∀ c v, s.mem.get c = some v → refMem img1 c = v) →
      (∃ k < n, run prog img1 k Registers.initial = some ⟨g ^ s.pc, g ^ s.fp⟩) →
      ∀ hh ∈ (C.hints[s.pc]?).getD [], ∀ c, Mode.HintDests s hh c → img2.read (g ^ c) = img1.read (g ^ c)) :
    Mode.RefTok prog C img1 (tauOf W N img1 img2) n S V where
  typed := runTyped_two hC h
  exact := exact
  linear _ _ _ hc hc' := linear_two hC h hc hc'
  before _ _ hc := before_two hC h hc
  hints s hs hk hh hm c hd := tauOf_of_eq (hints s hs hk hh hm c hd)
  input := ⟨tauOf_of_eq h.input.1, tauOf_of_eq h.input.2⟩

end

end

end LeanVM.Guest.EndExec
