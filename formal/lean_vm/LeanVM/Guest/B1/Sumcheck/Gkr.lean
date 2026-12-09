/-
  LeanVM.Guest.B1.Sumcheck.Gkr

  The radix-four GKR layer's loop (`gkr_layer`'s `__loop0`): eight equality-mode sumcheck rounds
  between round records an iteration, soundly.
-/

module

public import LeanVM.Guest.B1.Gkr.Rounds
public import LeanVM.Guest.CoreData
public import LeanVM.Guest.Data.NameStrings
import LeanVM.Guest.B1.Common.Vc
import LeanVM.Guest.B1.Common.Find
import LeanVM.Guest.B1.Tables.Basic
import LeanVM.Guest.Vc
import LeanVM.Guest.ValRef
import LeanVM.KernelRfl
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

/-!
# The layer loop

`gkr_layer__L{p}_L{o}`'s loop (`guests/lean_ethereum.py`, `gkr_layer`'s `for y in mul_range(1,
x_m)`), at `(y, x_m, head, qrow, nqrow, tabs)`, reads the record `head·y^3` (`ROUND_SLOTS = 3`: the
token, the cursor, the claim), runs eight rounds (`gkr_round`, inlined: four words at the cursor
absorbed, the permutation and its challenge, the eq factor `qrow·y^8[q]`, the challenge stored at
`nqrow·y^8[q]`, the claim folded), stores the token, the cursor `32` words on and the claim in the
next record, and runs on at `y·g` below `x_m`. Each round's grind is of `0` bits as deployed, a
plain permutation, and `tabs` goes unread.

`vc` computes an iteration's condition, which the kernel compares with `GlIterV` (`kernel_rfl`);
`GkLoopV.sound` reads its rounds as `GkrRunR`, so an iteration is `GkRoundsOut 8 1`
(`glIter_sound`), and the loop from `g^k` to `x_m = g^m` the iterations `k ≤ j < m`
(`glLoop_sound`).
-/

namespace LeanVM.Guest.B1.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

/-- `gkr_layer__L{p}_L{o}`'s loop. -/
def glLoopName : ℕ → ℕ → FnId
  | 0, 0 => fn_idx% «gkr_layer__L0_L0_loop0»
  | 1, 0 => fn_idx% «gkr_layer__L1_L0_loop0»
  | 2, 0 => fn_idx% «gkr_layer__L2_L0_loop0»
  | 3, 0 => fn_idx% «gkr_layer__L3_L0_loop0»
  | 0, _ => fn_idx% «gkr_layer__L0_L1_loop0»
  | 1, _ => fn_idx% «gkr_layer__L1_L1_loop0»
  | 2, _ => fn_idx% «gkr_layer__L2_L1_loop0»
  | _, _ => fn_idx% «gkr_layer__L3_L1_loop0»

/-- `n` rounds from round `q` on the claim `claim` and the token `t`, as `vc` computes them: each
round's four words at `cur[4q ..]`, its permutation (`PermV`), its eq factor at `pt[q]`, its
challenge at `npt[noff + q]`, the claim folded; then `post` of the final claim and token. -/
def GkLoopV (rd : Reader) (cur pt npt : E) (noff : ℕ) (post : E → E → Prop) : ℕ → ℕ → E → E → Prop
  | _, 0, claim, t => post claim t
  | q, n + 1, claim, t =>
    ∃ a, LoadHolds rd.read cur (4 * q) a ∧ ∃ b, LoadHolds rd.read cur (4 * q + 1) b ∧
      ∃ c, LoadHolds rd.read cur (4 * q + 2) c ∧ ∃ e, LoadHolds rd.read cur (4 * q + 3) e ∧ 3 ≤ 3 ∧
        ∃ r d t1, PermV rd [a, word 0 1, b, word 0 1, c, word 0 1, e, word 0 1, 0] t r d t1 ∧
          ∃ f, LoadHolds rd.read pt q f ∧ LoadHolds rd.read npt (noff + q) r ∧
            GkLoopV rd cur pt npt noff post (q + 1) n
              (claim + f * (a + b + c + e) + r * (a + r * (b + r * (c + r * e)))) t1

/-- An iteration of the loop `nm` at depth `d + 1`, as `vc` computes it. -/
def GlIterV (rd : Reader) (d : ℕ) (nm : FnId) (y xm head qrow nqrow tabs : E) : Prop :=
  ∃ t, LoadHolds rd.read (head * (y * y * y)) 0 t ∧
    ∃ cur, LoadHolds rd.read (head * (y * y * y)) 1 cur ∧
      ∃ claim, LoadHolds rd.read (head * (y * y * y)) 2 claim ∧
        GkLoopV rd cur (qrow * (y * y * (y * y) * (y * y * (y * y))))
          (nqrow * (y * y * (y * y) * (y * y * (y * y)))) 0
          (fun claim' t' ↦ LoadHolds rd.read (head * (y * y * y)) 3 t' ∧
            LoadHolds rd.read (head * (y * y * y)) 4 (cur * word 4294967296 0) ∧
            LoadHolds rd.read (head * (y * y * y)) 5 claim' ∧ IsInK (y * gen + xm) ∧
            (y * gen + xm ≠ 0 → coreProgram.relN rd d nm [y * gen, xm, head, qrow, nqrow, tabs] []) ∧
            True) 0 8 claim t

private theorem glLoop_iff00 (rd : Reader) (d : ℕ) (y xm head qrow nqrow tabs : E) :
    coreProgram.relN rd (d + 1) fn_idx% «gkr_layer__L0_L0_loop0» [y, xm, head, qrow, nqrow, tabs] [] ↔
      GlIterV rd d fn_idx% «gkr_layer__L0_L0_loop0» y xm head qrow nqrow tabs := by
  rw [B1.relN_succ_iff_fnSem (coreProgram_find?_nth (j := idx% «gkr_layer__L0_L0_loop0») (f := fn% «gkr_layer__L0_L0_loop0»)
    (by kernel_rfl) (by kernel_rfl))]
  vc [B1.word_gen, word_zero, word_one]
  kernel_rfl

private theorem glLoop_iff10 (rd : Reader) (d : ℕ) (y xm head qrow nqrow tabs : E) :
    coreProgram.relN rd (d + 1) fn_idx% «gkr_layer__L1_L0_loop0» [y, xm, head, qrow, nqrow, tabs] [] ↔
      GlIterV rd d fn_idx% «gkr_layer__L1_L0_loop0» y xm head qrow nqrow tabs := by
  rw [B1.relN_succ_iff_fnSem (coreProgram_find?_nth (j := idx% «gkr_layer__L1_L0_loop0») (f := fn% «gkr_layer__L1_L0_loop0»)
    (by kernel_rfl) (by kernel_rfl))]
  vc [B1.word_gen, word_zero, word_one]
  kernel_rfl

private theorem glLoop_iff20 (rd : Reader) (d : ℕ) (y xm head qrow nqrow tabs : E) :
    coreProgram.relN rd (d + 1) fn_idx% «gkr_layer__L2_L0_loop0» [y, xm, head, qrow, nqrow, tabs] [] ↔
      GlIterV rd d fn_idx% «gkr_layer__L2_L0_loop0» y xm head qrow nqrow tabs := by
  rw [B1.relN_succ_iff_fnSem (coreProgram_find?_nth (j := idx% «gkr_layer__L2_L0_loop0») (f := fn% «gkr_layer__L2_L0_loop0»)
    (by kernel_rfl) (by kernel_rfl))]
  vc [B1.word_gen, word_zero, word_one]
  kernel_rfl

private theorem glLoop_iff30 (rd : Reader) (d : ℕ) (y xm head qrow nqrow tabs : E) :
    coreProgram.relN rd (d + 1) fn_idx% «gkr_layer__L3_L0_loop0» [y, xm, head, qrow, nqrow, tabs] [] ↔
      GlIterV rd d fn_idx% «gkr_layer__L3_L0_loop0» y xm head qrow nqrow tabs := by
  rw [B1.relN_succ_iff_fnSem (coreProgram_find?_nth (j := idx% «gkr_layer__L3_L0_loop0») (f := fn% «gkr_layer__L3_L0_loop0»)
    (by kernel_rfl) (by kernel_rfl))]
  vc [B1.word_gen, word_zero, word_one]
  kernel_rfl

private theorem glLoop_iff01 (rd : Reader) (d : ℕ) (y xm head qrow nqrow tabs : E) :
    coreProgram.relN rd (d + 1) fn_idx% «gkr_layer__L0_L1_loop0» [y, xm, head, qrow, nqrow, tabs] [] ↔
      GlIterV rd d fn_idx% «gkr_layer__L0_L1_loop0» y xm head qrow nqrow tabs := by
  rw [B1.relN_succ_iff_fnSem (coreProgram_find?_nth (j := idx% «gkr_layer__L0_L1_loop0») (f := fn% «gkr_layer__L0_L1_loop0»)
    (by kernel_rfl) (by kernel_rfl))]
  vc [B1.word_gen, word_zero, word_one]
  kernel_rfl

private theorem glLoop_iff11 (rd : Reader) (d : ℕ) (y xm head qrow nqrow tabs : E) :
    coreProgram.relN rd (d + 1) fn_idx% «gkr_layer__L1_L1_loop0» [y, xm, head, qrow, nqrow, tabs] [] ↔
      GlIterV rd d fn_idx% «gkr_layer__L1_L1_loop0» y xm head qrow nqrow tabs := by
  rw [B1.relN_succ_iff_fnSem (coreProgram_find?_nth (j := idx% «gkr_layer__L1_L1_loop0») (f := fn% «gkr_layer__L1_L1_loop0»)
    (by kernel_rfl) (by kernel_rfl))]
  vc [B1.word_gen, word_zero, word_one]
  kernel_rfl

private theorem glLoop_iff21 (rd : Reader) (d : ℕ) (y xm head qrow nqrow tabs : E) :
    coreProgram.relN rd (d + 1) fn_idx% «gkr_layer__L2_L1_loop0» [y, xm, head, qrow, nqrow, tabs] [] ↔
      GlIterV rd d fn_idx% «gkr_layer__L2_L1_loop0» y xm head qrow nqrow tabs := by
  rw [B1.relN_succ_iff_fnSem (coreProgram_find?_nth (j := idx% «gkr_layer__L2_L1_loop0») (f := fn% «gkr_layer__L2_L1_loop0»)
    (by kernel_rfl) (by kernel_rfl))]
  vc [B1.word_gen, word_zero, word_one]
  kernel_rfl

private theorem glLoop_iff31 (rd : Reader) (d : ℕ) (y xm head qrow nqrow tabs : E) :
    coreProgram.relN rd (d + 1) fn_idx% «gkr_layer__L3_L1_loop0» [y, xm, head, qrow, nqrow, tabs] [] ↔
      GlIterV rd d fn_idx% «gkr_layer__L3_L1_loop0» y xm head qrow nqrow tabs := by
  rw [B1.relN_succ_iff_fnSem (coreProgram_find?_nth (j := idx% «gkr_layer__L3_L1_loop0») (f := fn% «gkr_layer__L3_L1_loop0»)
    (by kernel_rfl) (by kernel_rfl))]
  vc [B1.word_gen, word_zero, word_one]
  kernel_rfl

/-- **The loop's iteration is its condition.** -/
theorem glLoop_iff (p o : ℕ) (hp : p < 4) (ho : o < 2) (rd : Reader) (d : ℕ)
    (y xm head qrow nqrow tabs : E) :
    coreProgram.relN rd (d + 1) (glLoopName p o) [y, xm, head, qrow, nqrow, tabs] [] ↔
      GlIterV rd d (glLoopName p o) y xm head qrow nqrow tabs :=
  match p, o, hp, ho with
  | 0, 0, _, _ => glLoop_iff00 rd d y xm head qrow nqrow tabs
  | 1, 0, _, _ => glLoop_iff10 rd d y xm head qrow nqrow tabs
  | 2, 0, _, _ => glLoop_iff20 rd d y xm head qrow nqrow tabs
  | 3, 0, _, _ => glLoop_iff30 rd d y xm head qrow nqrow tabs
  | 0, 1, _, _ => glLoop_iff01 rd d y xm head qrow nqrow tabs
  | 1, 1, _, _ => glLoop_iff11 rd d y xm head qrow nqrow tabs
  | 2, 1, _, _ => glLoop_iff21 rd d y xm head qrow nqrow tabs
  | 3, 1, _, _ => glLoop_iff31 rd d y xm head qrow nqrow tabs

/-! ## The rounds -/

/-- The guest's Horner form of a round polynomial. -/
theorem gk_eval (claim e c1 c2 c3 c4 r : E) :
    claim + e * (c1 + c2 + c3 + c4) + r * (c1 + r * (c2 + r * (c3 + r * c4))) =
      polyEval ((claim + e * sumE [c1, c2, c3, c4]) :: [c1, c2, c3, c4]) r := by
  simp only [polyEval, List.foldr, sumE, List.foldl, zero_add, zero_mul]
  ring

theorem permV_gk {rd : Reader} (a b c e t r d t1 : E) :
    PermV rd [a, word 0 1, b, word 0 1, c, word 0 1, e, word 0 1, 0] t r d t1 ↔
      PermR rd t (obsMsgs [a, b, c, e] dsObserve) r d t1 := by
  rw [permV_iff rfl]
  rfl

/-- Four words at `p·g^(4q)`. -/
theorem readsAt_four {rd : Reader} {p a b c e : E} {q : ℕ} (ha : LoadHolds rd.read p (4 * q) a)
    (hb : LoadHolds rd.read p (4 * q + 1) b) (hc : LoadHolds rd.read p (4 * q + 2) c)
    (he : LoadHolds rd.read p (4 * q + 3) e) : ReadsAt rd (p * gen ^ (4 * q)) [a, b, c, e] := by
  intro k hk
  rw [loadHolds_mul_gen_pow]
  simp only [List.length_cons, List.length_nil] at hk
  interval_cases k
  · exact ha
  · exact hb
  · exact hc
  · exact he

/-- **`GkLoopV` is `n` rounds of `GkrRunR`**, their words at `cur·g^(4q)`, their eq factors at
`pt·g^q`, their challenges at `npt·g^q`. -/
theorem GkLoopV.sound {rd : Reader} {cur pt npt : E} {noff : ℕ} {post : E → E → Prop} :
    ∀ {n q : ℕ} {claim t : E}, GkLoopV rd cur pt npt noff post q n claim t →
      ∃ (cs : List (List E)) (es : List E), cs.length = n ∧ (∀ c ∈ cs, c.length = 4) ∧
        ReadsAt rd (cur * gen ^ (4 * q)) cs.flatten ∧ es.length = n ∧ ReadsAt rd (pt * gen ^ q) es ∧
        ∃ (rs : List E) (fin t' : E), GkrRunR rd cs es claim t rs fin t' ∧
          ReadsAt rd (npt * gen ^ (noff + q)) rs ∧ post fin t'
  | 0, _, claim, t, h => ⟨[], [], rfl, by simp, readsAt_nil _ _, rfl, readsAt_nil _ _, [], claim, t,
      ⟨rfl, rfl, rfl⟩, readsAt_nil _ _, h⟩
  | n + 1, q, claim, t, ⟨a, ha, b, hb, c, hc, e, he, _, r, d, t1, hp, f, hf, hr, hrest⟩ => by
    obtain ⟨cs, es, hl, h4, hcs, hel, hes, rs, fin, t', hrun, hrs, hpost⟩ := GkLoopV.sound hrest
    rw [gk_eval] at hrun
    refine ⟨[a, b, c, e] :: cs, f :: es, by simp [hl], fun c' hc' => ?_, ?_, by simp [hel], ?_,
      r :: rs, fin, t', ⟨r, d, t1, rs, (permV_gk a b c e t r d t1).mp hp, rfl, hrun⟩, ?_, hpost⟩
    · rcases List.mem_cons.mp hc' with rfl | h
      · rfl
      · exact h4 c' h
    · rw [List.flatten_cons, tbReadsAt_append]
      refine ⟨readsAt_four ha hb hc he, ?_⟩
      rw [mul_assoc, ← pow_add, show 4 * q + [a, b, c, e].length = 4 * (q + 1) by simp; ring]
      exact hcs
    · rw [tbReadsAt_cons, loadHolds_mul_gen_pow, Nat.add_zero, mul_assoc, ← pow_succ]
      exact ⟨hf, hes⟩
    · rw [tbReadsAt_cons, loadHolds_mul_gen_pow, Nat.add_zero, mul_assoc, ← pow_succ,
        Nat.add_assoc]
      exact ⟨hr, hrs⟩

/-! ## The iteration and the loop -/

theorem word_g32 : word 4294967296 0 = gen ^ 32 := by
  rw [show (4294967296 : ℕ) = 2 ^ 32 by norm_num]
  exact B1.word_two_pow (by norm_num)

/-- **An iteration** at `y = g^j`: eight rounds from the record `head·g^(3j)` to the next, their
eq factors at `qrow·g^(8j)`, their challenges at `nqrow·g^(8j)`; and the guard and the next call. -/
theorem glIter_sound {rd : Reader} {d : ℕ} {nm : FnId} {j : ℕ} {xm head qrow nqrow tabs : E}
    (h : GlIterV rd d nm (gen ^ j) xm head qrow nqrow tabs) :
    GkRoundsOut 8 1 rd (head * gen ^ (3 * j)) (qrow * gen ^ (8 * j)) (nqrow * gen ^ (8 * j)) ∧
      (gen ^ j * gen + xm ≠ 0 →
        coreProgram.relN rd d nm [gen ^ j * gen, xm, head, qrow, nqrow, tabs] []) := by
  obtain ⟨t, ht, cur, hcur, claim, hcl, hv⟩ := h
  obtain ⟨cs, es, hl, h4, hcs, hel, hes, rs, fin, t', hrun, hrs, h3, h4', h5, -, hcall, -⟩ :=
    GkLoopV.sound hv
  have e3 : gen ^ j * gen ^ j * gen ^ j = gen ^ (3 * j) := by ring
  have e8 : gen ^ j * gen ^ j * (gen ^ j * gen ^ j) * (gen ^ j * gen ^ j * (gen ^ j * gen ^ j)) =
      gen ^ (8 * j) := by ring
  rw [e3] at ht hcur hcl h3 h4' h5
  rw [e8] at hes hrs
  simp only [Nat.mul_zero, Nat.add_zero, pow_zero, mul_one] at hcs hes hrs
  rw [word_g32] at h4'
  exact ⟨⟨t, cur, claim, cs, es, ht, hcur, hcl, hl, h4, hcs, hel, hes, rs, fin, t', hrun, hrs, h3,
    h4', h5⟩, hcall⟩

/-- **The loop from `g^k`**: it ends at `x_m = g^m`, `k < m`, and every iteration `k ≤ j < m` is
eight rounds between records. -/
theorem glLoop_sound {p o : ℕ} (hp : p < 4) (ho : o < 2) {rd : Reader} {k : ℕ}
    {xm head qrow nqrow tabs : E}
    (h : coreProgram.Rel rd (glLoopName p o) (gen ^ k :: [xm, head, qrow, nqrow, tabs]) []) :
    ∃ m, k < m ∧ xm = gen ^ m ∧ ∀ j, k ≤ j → j < m →
      GkRoundsOut 8 1 rd (head * gen ^ (3 * j)) (qrow * gen ^ (8 * j)) (nqrow * gen ^ (8 * j)) := by
  refine tb_loop_sound (B := fun x ↦ ∀ j, x = gen ^ j →
    GkRoundsOut 8 1 rd (head * gen ^ (3 * j)) (qrow * gen ^ (8 * j)) (nqrow * gen ^ (8 * j)))
    (fun d x hx => ?_) k h |>.imp fun m ⟨h1, h2, h3⟩ => ⟨h1, h2, fun j hj1 hj2 => h3 j hj1 hj2 j rfl⟩
  rw [glLoop_iff p o hp ho] at hx
  refine ⟨fun j hj => ?_, fun hne => ?_⟩
  · subst hj
    exact (glIter_sound hx).1
  · obtain ⟨t, ht, cur, hcur, claim, hcl, hv⟩ := hx
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hcall, -⟩ := GkLoopV.sound hv
    exact hcall hne

/-- Iterations `k ≤ j ≤ k + n` in sequence: `8(n + 1)` rounds from the record `head·g^(3k)`. -/
theorem glIters_append {rd : Reader} {head qrow nqrow : E} {k : ℕ} :
    ∀ n, (∀ j, k ≤ j → j ≤ k + n →
      GkRoundsOut 8 1 rd (head * gen ^ (3 * j)) (qrow * gen ^ (8 * j)) (nqrow * gen ^ (8 * j))) →
      GkRoundsOut (8 * (n + 1)) (n + 1) rd (head * gen ^ (3 * k)) (qrow * gen ^ (8 * k))
        (nqrow * gen ^ (8 * k))
  | 0, h => h k le_rfl (by omega)
  | n + 1, h => by
    have h1 := glIters_append n fun j h1 h2 => h j h1 (by omega)
    have h2 := h (k + (n + 1)) (by omega) le_rfl
    have e1 : head * gen ^ (3 * (k + (n + 1))) = head * gen ^ (3 * k) * gen ^ (3 * (n + 1)) := by
      rw [mul_assoc, ← pow_add]; ring_nf
    have e2 : ∀ x : E, x * gen ^ (8 * (k + (n + 1))) = x * gen ^ (8 * k) * gen ^ (8 * (n + 1)) :=
      fun x => by rw [mul_assoc, ← pow_add]; ring_nf
    rw [e1, e2, e2] at h2
    have := gkRoundsOut_append h1 h2
    rwa [show 8 * (n + 1) + 8 = 8 * (n + 1 + 1) by ring] at this

end
end LeanVM.Guest.B1.Tables
