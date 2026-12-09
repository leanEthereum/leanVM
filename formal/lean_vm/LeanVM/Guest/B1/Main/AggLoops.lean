/-
  LeanVM.Guest.B1.Main.AggLoops

  `aggregate_claims`' loops and `batch_sumcheck__L23`, complete at the free reader.
-/

module

public import LeanVM.Guest.B1.Main.AggAbsorb
public import LeanVM.Guest.B1.Sumcheck.MeaningP
import LeanVM.Guest.B1.Sumcheck.Batch
import LeanVM.Guest.B1.Common.Vc
import LeanVM.Guest.B1.Common.Find
import LeanVM.Guest.Vc
import LeanVM.Guest.Value.Bits
import LeanVM.Guest.Value.FieldBits
import LeanVM.KernelRfl

/-!
# `aggregate_claims`' callees, completely

At the free reader every `PermV` holds by its first disjunct, so a permutation's outputs are
free: a token is the word the memory holds where the guest stores it.

* `l26_iff`, `l27_iff`: an iteration of `aggregate_claims_loop1` (the records of `bc_chain`) and
  of `aggregate_claims_loop2` (the weights) is its condition, as `vc` computes it.
* `l25_complete`: `aggregate_claims_loop0` from `1` below `g^m`, on rows `absRow` of the
  absorbing table (a token, then the rate cells `absRate`: the count and three zeros, then each
  child's last two carried words and two zeros) and the children's words.
* `l26_complete`: `aggregate_claims_loop1`, on records `[P c, A c]` that follow the loop's
  recurrence.
* `l27_complete`: `aggregate_claims_loop2`, on weights `W c` that follow the loop's recurrence
  (`eqProd`, the equality factors `x + (1 + r)` multiplied in order).
* `bs_complete`: `batch_sumcheck__L23` on rounds whose words the memory holds and whose
  challenges (`bsRun`'s) it holds at the point, returning any token and `bsRun`'s claim.
-/

namespace LeanVM.Guest.B1.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

/-! ## The conditions -/

/-- **An iteration of `aggregate_claims_loop1` at depth `d + 1`**, as `vc` computes it: record `x`
of `bc_chain` (the power `pw`, the running claim `acc`), the next record, the loop's next call. -/
def L26V (rd : Reader) (d : ℕ) (x N ch lf lc lsq lam : E) : Prop :=
  ∃ pw, LoadHolds rd.read (ch * (x * x)) 0 pw ∧ ∃ pf, LoadHolds rd.read (lf * x) 0 pf ∧
  ∃ pc, LoadHolds rd.read (lc * x) 0 pc ∧ LoadHolds rd.read (ch * (x * x)) 2 (pw * lsq) ∧
  ∃ acc, LoadHolds rd.read (ch * (x * x)) 1 acc ∧ ∃ fv, LoadHolds rd.read pf 23 fv ∧
  ∃ cv, LoadHolds rd.read pc 23 cv ∧ LoadHolds rd.read (ch * (x * x)) 3 (acc + pw * (fv + lam * cv)) ∧
  IsInK (x * gen + N) ∧
  (x * gen + N ≠ 0 → coreProgram.relN rd d fn_idx% «aggregate_claims_loop1» [x * gen, N, ch, lf, lc, lsq, lam] []) ∧
  True

theorem l26_iff (rd : Reader) (d : ℕ) (x N ch lf lc lsq lam : E) :
    coreProgram.relN rd (d + 1) fn_idx% «aggregate_claims_loop1» [x, N, ch, lf, lc, lsq, lam] [] ↔
      L26V rd d x N ch lf lc lsq lam := by
  rw [B1.relN_succ_iff_fnSem (coreProgram_find?_nth (j := idx% «aggregate_claims_loop1»)
    (f := fn% «aggregate_claims_loop1») (by kernel_rfl) (by kernel_rfl))]
  vc [B1.word_gen, word_zero, word_one]
  kernel_rfl

/-- From coordinate `k`, `n` coordinates of the point plus one (`pt1`) and of the claims' points
(`pf`, `pc`) read, the equality factors multiplied into `ef` and `ec`, then `K`. -/
def L27C (rd : Reader) (pt1 pf pc : E) (K : E → E → Prop) : ℕ → ℕ → E → E → Prop
  | _, 0, ef, ec => K ef ec
  | k, n + 1, ef, ec => ∃ a, LoadHolds rd.read pt1 k a ∧ ∃ b, LoadHolds rd.read pf k b ∧
      ∃ c, LoadHolds rd.read pc k c ∧ L27C rd pt1 pf pc K (k + 1) n (ef * (b + a)) (ec * (c + a))

/-- The weight at `x` of `bc_wsum` and the next one, then the loop's next call. -/
def L27Tail (rd : Reader) (d : ℕ) (x N lf lc pt1 ch w lam : E) (ef ec : E) : Prop :=
  ∃ s, LoadHolds rd.read (w * x) 0 s ∧ ∃ pw, LoadHolds rd.read (ch * (x * x)) 0 pw ∧
    LoadHolds rd.read (w * x) 1 (s + pw * (ef + lam * ec)) ∧ IsInK (x * gen + N) ∧
    (x * gen + N ≠ 0 →
      coreProgram.relN rd d fn_idx% «aggregate_claims_loop2» [x * gen, N, lf, lc, pt1, ch, w, lam] []) ∧ True

/-- **An iteration of `aggregate_claims_loop2` at depth `d + 1`**, as `vc` computes it. -/
def L27V (rd : Reader) (d : ℕ) (x N lf lc pt1 ch w lam : E) : Prop :=
  ∃ pf, LoadHolds rd.read (lf * x) 0 pf ∧ ∃ pc, LoadHolds rd.read (lc * x) 0 pc ∧
  ∃ a, LoadHolds rd.read pt1 0 a ∧ ∃ b, LoadHolds rd.read pf 0 b ∧ ∃ c, LoadHolds rd.read pc 0 c ∧
    L27C rd pt1 pf pc (L27Tail rd d x N lf lc pt1 ch w lam) 1 22 (b + a) (c + a)

theorem l27_iff (rd : Reader) (d : ℕ) (x N lf lc pt1 ch w lam : E) :
    coreProgram.relN rd (d + 1) fn_idx% «aggregate_claims_loop2» [x, N, lf, lc, pt1, ch, w, lam] [] ↔
      L27V rd d x N lf lc pt1 ch w lam := by
  rw [B1.relN_succ_iff_fnSem (coreProgram_find?_nth (j := idx% «aggregate_claims_loop2»)
    (f := fn% «aggregate_claims_loop2») (by kernel_rfl) (by kernel_rfl))]
  vc [B1.word_gen, word_zero, word_one]
  kernel_rfl

/-! ## The honest words -/

/-- The rate cells of row `c` of the absorbing table: the count `g^m` and three zeros, then child
`c - 1`'s last two carried words (`cw`) and two zeros, each with the tag `1`. -/
def absRate (m : ℕ) (cw : ℕ → List E) : ℕ → List E
  | 0 => [gen ^ m, word 0 1, 0, word 0 1, 0, word 0 1, 0, word 0 1]
  | c + 1 => [(cw c).getD 22 0, word 0 1, (cw c).getD 23 0, word 0 1, 0, word 0 1, 0, word 0 1]

/-- Row `c` of the absorbing table: the token `tk c`, then its rate cells. -/
def absRow (m : ℕ) (cw : ℕ → List E) (tk : ℕ → E) (c : ℕ) : List E := tk c :: absRate m cw c

/-- The factors `u_j + v_j` for `j` in `range' k n` multiplied into `e`, in order. -/
def eqFold (u v : List E) (k n : ℕ) (e : E) : E :=
  (List.range' k n).foldl (fun e j => e * (u.getD j 0 + v.getD j 0)) e

/-- The equality factors `u_j + v_j` of `u`'s coordinates multiplied in order, from the first. -/
def eqProd (u v : List E) : E := eqFold u v 1 (u.length - 1) (u.getD 0 0 + v.getD 0 0)

variable {rd : Reader}

theorem readsAt_load {p : E} {ws : List E} (h : ReadsAt rd p ws) {k : ℕ} (hk : k < ws.length) :
    LoadHolds rd.read p k (ws.getD k 0) := by
  rw [List.getD_eq_getElem _ _ hk]; exact h k hk

theorem gen_last_add (m : ℕ) (hm : 0 < m) : gen ^ (m - 1) * gen + gen ^ m = 0 := by
  rw [← pow_succ, Nat.sub_add_cancel hm, e_add_self]

theorem isInK_step (c m : ℕ) : IsInK (gen ^ c * gen + gen ^ m) := by
  rw [← pow_succ]; exact isInK_add (gen_pow_isInK _) (gen_pow_isInK _)

private theorem congr2 {I : ℕ → ℕ → Prop} {a b a' b' : ℕ} (h : I a b) (ha : a = a') (hb : b = b') :
    I a' b' := ha ▸ hb ▸ h

/-- A loop from `1` below `g^m`: its iterations `c < m` at depth `m - c`, each from the next. -/
theorem loop_complete {m : ℕ} (hm0 : 0 < m) {I : ℕ → ℕ → Prop}
    (hstep : ∀ c < m, (c + 1 < m → I (m - (c + 1)) (c + 1)) → I (m - c) c) : I m 0 := by
  have key : ∀ t < m, I (t + 1) (m - 1 - t) := by
    intro t
    induction t with
    | zero =>
      intro _
      exact congr2 (hstep (m - 1) (by omega) fun h => absurd h (by omega)) (by omega) (by omega)
    | succ t ih =>
      intro ht
      exact congr2 (hstep (m - 1 - (t + 1)) (by omega) fun _ =>
        congr2 (ih (by omega)) (by omega) (by omega)) (by omega) (by omega)
  exact congr2 (key (m - 1) (by omega)) (by omega) (by omega)

/-! ## `aggregate_claims_loop0` -/

/-- **Blocks read and permuted, completely**: at the free reader, the chain's tokens all `t`, the
words at the sources existing, `K t`. -/
theorem l25Blocks_complete (hf : rd.free = true) {src : ℕ → E × ℕ} {K : E → Prop} {t : E} (hK : K t) :
    ∀ {n k : ℕ}, (∀ w, 4 * k ≤ w → w < 4 * (k + n) → ∃ v, LoadHolds rd.read (src w).1 (src w).2 v) →
      L25Blocks rd src K k n t
  | 0, _, _ => hK
  | n + 1, k, hs => by
    obtain ⟨a, ha⟩ := hs (4 * k) (by omega) (by omega)
    obtain ⟨b, hb⟩ := hs (4 * k + 1) (by omega) (by omega)
    obtain ⟨c, hc⟩ := hs (4 * k + 2) (by omega) (by omega)
    obtain ⟨e, he⟩ := hs (4 * k + 3) (by omega) (by omega)
    exact ⟨a, ha, b, hb, c, hc, e, he, le_rfl, 0, 0, t, Or.inl hf,
      l25Blocks_complete hf hK fun w h1 h2 => hs w (by omega) (by omega)⟩

theorem absRow_length (m : ℕ) (cw : ℕ → List E) (tk : ℕ → E) (c : ℕ) : (absRow m cw tk c).length = 9 := by
  cases c <;> rfl

/-- **`aggregate_claims_loop0`, completely**: at the free reader, on `m` children whose words the
memory holds from `cpi·g^(2c)`, `cf·g^(24c)`, `cc·g^(24c)` (`cc`'s being `cw c`), the pointer
tables `lf`, `lc` and the rows `absRow` of the absorbing table at `ab`. -/
theorem l25_complete (hf : rd.free = true) {m : ℕ} (hm0 : 0 < m)
    {ab cf lf cc lc cpi : E} {cw : ℕ → List E} {tk : ℕ → E}
    (hpi : ∀ c < m, ∀ k < 2, ∃ v, LoadHolds rd.read cpi (2 * c + k) v)
    (hfr : ∀ c < m, ∀ k < 24, ∃ v, LoadHolds rd.read (cf * gen ^ (24 * c)) k v)
    (hcw : ∀ c < m, (cw c).length = 24 ∧ ReadsAt rd (cc * gen ^ (24 * c)) (cw c))
    (hlf : ∀ c < m, LoadHolds rd.read (lf * gen ^ c) 0 (cf * gen ^ (24 * c)))
    (hlc : ∀ c < m, LoadHolds rd.read (lc * gen ^ c) 0 (cc * gen ^ (24 * c)))
    (hrow : ∀ c ≤ m, ReadsAt rd (ab * gen ^ (9 * c)) (absRow m cw tk c)) :
    coreProgram.Rel rd fn_idx% «aggregate_claims_loop0» [1, gen ^ m, ab, cf, lf, cc, lc, cpi] [] := by
  suffices h : coreProgram.relN rd m fn_idx% «aggregate_claims_loop0»
      [gen ^ 0, gen ^ m, ab, cf, lf, cc, lc, cpi] [] from ⟨_, by rwa [pow_zero] at h⟩
  refine loop_complete (I := fun d c => coreProgram.relN rd d fn_idx% «aggregate_claims_loop0»
    [gen ^ c, gen ^ m, ab, cf, lf, cc, lc, cpi] []) hm0 fun c hc hnext => ?_
  beta_reduce at hnext ⊢
  rw [show m - c = (m - (c + 1)) + 1 by omega, l25_iff]
  have hx9 : ab * p9 (gen ^ c) = ab * gen ^ (9 * c) := by rw [p9_eq, ← pow_mul, Nat.mul_comm]
  have hx24 : p24 (gen ^ c) = gen ^ (24 * c) := by rw [p24_eq, ← pow_mul, Nat.mul_comm]
  have R : ∀ k < 9, LoadHolds rd.read (ab * p9 (gen ^ c)) k ((absRow m cw tk c).getD k 0) := fun k hk => by
    rw [hx9]; exact readsAt_load (hrow c (by omega)) (by rw [absRow_length]; exact hk)
  have R' : ∀ k < 9, LoadHolds rd.read (ab * p9 (gen ^ c)) (9 + k) ((absRow m cw tk (c + 1)).getD k 0) := by
    intro k hk
    rw [hx9, ← loadHolds_mul_gen_pow, mul_assoc, ← pow_add, show 9 * c + 9 = 9 * (c + 1) by ring]
    exact readsAt_load (hrow (c + 1) (by omega)) (by rw [absRow_length]; exact hk)
  obtain ⟨hcl, hcr⟩ := hcw c hc
  have C : ∀ k < 24, LoadHolds rd.read (cc * p24 (gen ^ c)) k ((cw c).getD k 0) := fun k hk => by
    rw [hx24]; exact readsAt_load hcr (by omega)
  have hsrc : ∀ w, 4 * 0 ≤ w → w < 4 * (0 + 12) → ∃ v, LoadHolds rd.read
      (l25Src cpi cf cc (gen ^ c) w).1 (l25Src cpi cf cc (gen ^ c) w).2 v := by
    intro w _ hw
    unfold l25Src
    split_ifs with h1 h2
    · obtain ⟨v, hv⟩ := hpi c hc w h1
      exact ⟨v, by rw [← pow_add, ← two_mul, loadHolds_mul_gen_pow]; exact hv⟩
    · obtain ⟨v, hv⟩ := hfr c hc (w - 2) (by omega)
      exact ⟨v, by rw [hx24]; exact hv⟩
    · exact ⟨_, C (w - 26) (by omega)⟩
  have hK : L25Tail rd (m - (c + 1)) (gen ^ c) (gen ^ m) ab cf lf cc lc cpi (tk (c + 1)) := by
    refine ⟨_, C 22 (by omega), _, C 23 (by omega), R' 0 (by omega), R' 1 (by omega), R' 2 (by omega),
      R' 3 (by omega), R' 4 (by omega), R' 5 (by omega), R' 6 (by omega), R' 7 (by omega), R' 8 (by omega),
      isInK_step c m, fun hne => ?_, trivial⟩
    rw [← pow_succ]
    refine hnext (Nat.lt_of_le_of_ne (by omega) fun he => hne ?_)
    rw [show c = m - 1 by omega]; exact gen_last_add m hm0
  exact ⟨_, R 0 (by omega), _, R 1 (by omega), _, R 2 (by omega), _, R 3 (by omega), _, R 4 (by omega),
    _, R 5 (by omega), _, R 6 (by omega), _, R 7 (by omega), _, R 8 (by omega), le_rfl, 0, 0, tk (c + 1),
    Or.inl hf, by rw [hx24]; exact hlf c hc, by rw [hx24]; exact hlc c hc,
    l25Blocks_complete hf hK hsrc⟩

/-! ## `aggregate_claims_loop1` -/

/-- **`aggregate_claims_loop1`, completely**: on the pointer tables `lf`, `lc` at the claims
`pf c`, `pc c` whose values (word `23`) are `fv c`, `cv c`, and records `[P c, A c]` of
`bc_chain` at `ch` that follow the loop: `P (c + 1) = P c · lsq`, `A (c + 1) = A c + P c (fv c + λ cv c)`. -/
theorem l26_complete {m : ℕ} (hm0 : 0 < m) {ch lf lc lsq lam : E}
    {pf pc fv cv P A : ℕ → E}
    (hlf : ∀ c < m, LoadHolds rd.read (lf * gen ^ c) 0 (pf c))
    (hlc : ∀ c < m, LoadHolds rd.read (lc * gen ^ c) 0 (pc c))
    (hfv : ∀ c < m, LoadHolds rd.read (pf c) 23 (fv c)) (hcv : ∀ c < m, LoadHolds rd.read (pc c) 23 (cv c))
    (hrec : ∀ c ≤ m, ReadsAt rd (ch * gen ^ (2 * c)) [P c, A c])
    (hP : ∀ c < m, P (c + 1) = P c * lsq) (hA : ∀ c < m, A (c + 1) = A c + P c * (fv c + lam * cv c)) :
    coreProgram.Rel rd fn_idx% «aggregate_claims_loop1» [1, gen ^ m, ch, lf, lc, lsq, lam] [] := by
  suffices h : coreProgram.relN rd m fn_idx% «aggregate_claims_loop1»
      [gen ^ 0, gen ^ m, ch, lf, lc, lsq, lam] [] from ⟨_, by rwa [pow_zero] at h⟩
  refine loop_complete (I := fun d c => coreProgram.relN rd d fn_idx% «aggregate_claims_loop1»
    [gen ^ c, gen ^ m, ch, lf, lc, lsq, lam] []) hm0 fun c hc hnext => ?_
  beta_reduce at hnext ⊢
  rw [show m - c = (m - (c + 1)) + 1 by omega, l26_iff]
  have hx : ch * (gen ^ c * gen ^ c) = ch * gen ^ (2 * c) := by rw [← pow_add, two_mul]
  have R : ∀ k < 2, LoadHolds rd.read (ch * (gen ^ c * gen ^ c)) k ([P c, A c].getD k 0) := fun k hk => by
    rw [hx]; exact readsAt_load (hrec c (by omega)) (by simpa using hk)
  have R' : ∀ k < 2, LoadHolds rd.read (ch * (gen ^ c * gen ^ c)) (2 + k) ([P (c + 1), A (c + 1)].getD k 0) := by
    intro k hk
    rw [hx, ← loadHolds_mul_gen_pow, mul_assoc, ← pow_add, show 2 * c + 2 = 2 * (c + 1) by ring]
    exact readsAt_load (hrec (c + 1) (by omega)) (by simpa using hk)
  have r2 := R' 0 (by omega)
  have r3 := R' 1 (by omega)
  simp only [List.getD_cons_zero, List.getD_cons_succ, hP c hc, hA c hc] at r2 r3
  refine ⟨_, R 0 (by omega), _, hlf c hc, _, hlc c hc, r2, _, R 1 (by omega), _, hfv c hc, _, hcv c hc, r3,
    isInK_step c m, fun hne => ?_, trivial⟩
  rw [← pow_succ]
  refine hnext (Nat.lt_of_le_of_ne (by omega) fun he => hne ?_)
  rw [show c = m - 1 by omega]; exact gen_last_add m hm0

/-! ## `aggregate_claims_loop2` -/

/-- The coordinates from `k` read, completely: `K` of the factors multiplied in. -/
theorem l27C_complete {pt1 pf pc : E} {r1 fp cp : List E} {K : E → E → Prop} :
    ∀ {n k : ℕ} {ef ec : E},
      (∀ j < n, LoadHolds rd.read pt1 (k + j) (r1.getD (k + j) 0) ∧
        LoadHolds rd.read pf (k + j) (fp.getD (k + j) 0) ∧ LoadHolds rd.read pc (k + j) (cp.getD (k + j) 0)) →
      K (eqFold fp r1 k n ef) (eqFold cp r1 k n ec) → L27C rd pt1 pf pc K k n ef ec
  | 0, _, _, _, _, hK => hK
  | n + 1, k, ef, ec, hl, hK => by
    obtain ⟨h1, h2, h3⟩ := hl 0 (by omega)
    simp only [Nat.add_zero] at h1 h2 h3
    refine ⟨_, h1, _, h2, _, h3, l27C_complete (r1 := r1) (fp := fp) (cp := cp) (fun j hj => ?_) hK⟩
    have := hl (j + 1) (by omega)
    rwa [show k + (j + 1) = k + 1 + j by omega] at this

/-- **`aggregate_claims_loop2`, completely**: on the pointer tables `lf`, `lc` at the claims
`pf c`, `pc c` whose points (`23` words) are `fp c`, `cp c`, the point plus one `r1` at `pt1`, the
records' powers `P c` of `bc_chain` at `ch`, and weights `W c` at `w` that follow the loop:
`W (c + 1) = W c + P c (eqProd (fp c) r1 + λ eqProd (cp c) r1)`. -/
theorem l27_complete {m : ℕ} (hm0 : 0 < m) {lf lc pt1 ch w lam : E}
    {pf pc P W : ℕ → E} {fp cp : ℕ → List E} {r1 : List E} (hr1 : ReadsAt rd pt1 r1) (hr1l : r1.length = 23)
    (hlf : ∀ c < m, LoadHolds rd.read (lf * gen ^ c) 0 (pf c))
    (hlc : ∀ c < m, LoadHolds rd.read (lc * gen ^ c) 0 (pc c))
    (hfp : ∀ c < m, (fp c).length = 23 ∧ ReadsAt rd (pf c) (fp c))
    (hcp : ∀ c < m, (cp c).length = 23 ∧ ReadsAt rd (pc c) (cp c))
    (hrec : ∀ c < m, LoadHolds rd.read (ch * gen ^ (2 * c)) 0 (P c))
    (hw : ∀ c ≤ m, LoadHolds rd.read (w * gen ^ c) 0 (W c))
    (hW : ∀ c < m, W (c + 1) = W c + P c * (eqProd (fp c) r1 + lam * eqProd (cp c) r1)) :
    coreProgram.Rel rd fn_idx% «aggregate_claims_loop2» [1, gen ^ m, lf, lc, pt1, ch, w, lam] [] := by
  suffices h : coreProgram.relN rd m fn_idx% «aggregate_claims_loop2»
      [gen ^ 0, gen ^ m, lf, lc, pt1, ch, w, lam] [] from ⟨_, by rwa [pow_zero] at h⟩
  refine loop_complete (I := fun d c => coreProgram.relN rd d fn_idx% «aggregate_claims_loop2»
    [gen ^ c, gen ^ m, lf, lc, pt1, ch, w, lam] []) hm0 fun c hc hnext => ?_
  beta_reduce at hnext ⊢
  rw [show m - c = (m - (c + 1)) + 1 by omega, l27_iff]
  obtain ⟨hfl, hfr⟩ := hfp c hc
  obtain ⟨hcl, hcr⟩ := hcp c hc
  have L : ∀ j < 23, LoadHolds rd.read pt1 j (r1.getD j 0) ∧ LoadHolds rd.read (pf c) j ((fp c).getD j 0) ∧
      LoadHolds rd.read (pc c) j ((cp c).getD j 0) := fun j hj =>
    ⟨readsAt_load hr1 (by omega), readsAt_load hfr (by omega), readsAt_load hcr (by omega)⟩
  have hw1 : LoadHolds rd.read (w * gen ^ c) 1 (W (c + 1)) :=
    (loadHolds_mul_gen_pow rd.read w c 1 (W (c + 1))).mpr
      ((loadHolds_mul_gen_pow rd.read w (c + 1) 0 (W (c + 1))).mp (hw (c + 1) (by omega)))
  have hx : ch * (gen ^ c * gen ^ c) = ch * gen ^ (2 * c) := by rw [← pow_add, two_mul]
  have e1 : eqProd (fp c) r1 = eqFold (fp c) r1 1 22 ((fp c).getD 0 0 + r1.getD 0 0) := by rw [eqProd, hfl]
  have e2 : eqProd (cp c) r1 = eqFold (cp c) r1 1 22 ((cp c).getD 0 0 + r1.getD 0 0) := by rw [eqProd, hcl]
  rw [hW c hc, e1, e2] at hw1
  have hK : L27Tail rd (m - (c + 1)) (gen ^ c) (gen ^ m) lf lc pt1 ch w lam
      (eqFold (fp c) r1 1 22 ((fp c).getD 0 0 + r1.getD 0 0))
      (eqFold (cp c) r1 1 22 ((cp c).getD 0 0 + r1.getD 0 0)) := by
    refine ⟨_, hw c (by omega), _, by rw [hx]; exact hrec c hc, hw1, isInK_step c m, fun hne => ?_, trivial⟩
    rw [← pow_succ]
    refine hnext (Nat.lt_of_le_of_ne (by omega) fun he => hne ?_)
    rw [show c = m - 1 by omega]; exact gen_last_add m hm0
  exact ⟨_, hlf c hc, _, hlc c hc, _, (L 0 (by omega)).1, _, (L 0 (by omega)).2.1, _, (L 0 (by omega)).2.2,
    l27C_complete (r1 := r1) (fp := fp c) (cp := cp c) (fun j hj => L (1 + j) (by omega)) hK⟩

/-! ## `batch_sumcheck__L23` -/

theorem bsRun_cons (g1 gInf claim : E) (rest : List (E × E)) (S : Fs) :
    bsRun ((g1, gInf) :: rest) claim S =
      ((((S.absorb g1 dsObserve).absorb gInf dsObserve).squeeze.1 ::
          (bsRun rest ((gInf * ((S.absorb g1 dsObserve).absorb gInf dsObserve).squeeze.1 +
            (claim + g1 + g1 + gInf)) * ((S.absorb g1 dsObserve).absorb gInf dsObserve).squeeze.1 +
              (claim + g1)) ((S.absorb g1 dsObserve).absorb gInf dsObserve).squeeze.2).1.1,
        (bsRun rest ((gInf * ((S.absorb g1 dsObserve).absorb gInf dsObserve).squeeze.1 +
            (claim + g1 + g1 + gInf)) * ((S.absorb g1 dsObserve).absorb gInf dsObserve).squeeze.1 +
              (claim + g1)) ((S.absorb g1 dsObserve).absorb gInf dsObserve).squeeze.2).1.2),
        (bsRun rest ((gInf * ((S.absorb g1 dsObserve).absorb gInf dsObserve).squeeze.1 +
            (claim + g1 + g1 + gInf)) * ((S.absorb g1 dsObserve).absorb gInf dsObserve).squeeze.1 +
              (claim + g1)) ((S.absorb g1 dsObserve).absorb gInf dsObserve).squeeze.2).2) := rfl

theorem bsRunR_cons (g1 gInf claim t : E) (rest : List (E × E)) (rs : List E) (fin t' : E) :
    BsRunR rd ((g1, gInf) :: rest) claim t rs fin t' ↔
      ∃ r d t1 rs', PermR rd t (obsMsgs [g1, gInf] dsObserve) r d t1 ∧ rs = r :: rs' ∧
        BsRunR rd rest ((gInf * r + (claim + g1 + g1 + gInf)) * r + (claim + g1)) t1 rs' fin t' := by
  rw [BsRunR]

/-- The claim the rounds fold to at the challenges `rs`. -/
def bsFin : List (E × E) → E → List E → E
  | (g1, gInf) :: rest, claim, r :: rs => bsFin rest ((gInf * r + (claim + g1 + g1 + gInf)) * r + (claim + g1)) rs
  | _, claim, _ => claim

/-- **The rounds' run, completely**: at the free reader, from any token, at any challenges, the
claim they fold to, and any last token. -/
theorem bsRunR_fin (hf : rd.free = true) (rounds : List (E × E)) :
    ∀ (claim t : E) (rs : List E) (t' : E), rs.length = rounds.length → rounds ≠ [] →
      BsRunR rd rounds claim t rs (bsFin rounds claim rs) t' := by
  induction rounds with
  | nil => intro _ _ _ _ _ h; exact absurd rfl h
  | cons g rest ih =>
    intro claim t rs t' hl _
    obtain ⟨g1, gInf⟩ := g
    obtain ⟨r, rs, rfl⟩ : ∃ r rs', rs = r :: rs' := by
      cases rs with
      | nil => simp at hl
      | cons r rs => exact ⟨r, rs, rfl⟩
    rw [bsRunR_cons, bsFin]
    cases rest with
    | nil =>
      obtain rfl : rs = [] := List.eq_nil_of_length_eq_zero (by simpa using hl)
      exact ⟨r, 0, t', [], PermR.free hf _ _ _ _ _, rfl, rfl, rfl, rfl⟩
    | cons g' rest' =>
      exact ⟨r, 0, t, rs, PermR.free hf _ _ _ _ _, rfl, ih _ t rs t' (by simpa using hl) (List.cons_ne_nil _ _)⟩

theorem bsRun_fin (rounds : List (E × E)) :
    ∀ (claim : E) (S : Fs), (bsRun rounds claim S).1.2 = bsFin rounds claim (bsRun rounds claim S).1.1 := by
  induction rounds with
  | nil => intro _ _; rfl
  | cons g rest ih =>
    intro claim S
    obtain ⟨g1, gInf⟩ := g
    rw [bsRun_cons]
    dsimp only
    rw [bsFin]
    exact ih _ _
/-- **`batch_sumcheck__L23`, completely**: at the free reader, on the `23` rounds' words at `msgs`
and `bsRun`'s challenges at `point`, from any token, returning any token and `bsRun`'s claim. -/
theorem bs_complete (hf : rd.free = true) {rounds : List (E × E)} (hl : rounds.length = 23)
    {msgs point claim t tabs t' : E} (S : Fs) (hm : ReadsAt rd msgs (rounds.flatMap fun g ↦ [g.1, g.2]))
    (hp : ReadsAt rd point (bsRun rounds claim S).1.1) :
    coreProgram.Rel rd fn_idx% «batch_sumcheck__L23» [t, msgs, claim, point, tabs] [t', (bsRun rounds claim S).1.2] := by
  rw [bsRun_fin]
  exact (batch_sumcheck_holds rd _ _).mpr ⟨rounds, hl, hm, _, _, t',
    bsRunR_fin hf rounds claim t _ t' (bsRun_len _ _ _) (List.ne_nil_of_length_pos (by omega)), hp, rfl⟩

end
end LeanVM.Guest.B1.Main
