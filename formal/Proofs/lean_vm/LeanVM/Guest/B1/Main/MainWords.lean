/-
  LeanVM.Guest.B1.Main.MainWords

  `main`'s words on an honest run (`Bmain`) bounded by a budget linear in the work
  (`End.Linear`): its buffers and each callee's bound, every bound linear in the claims, the raw
  signatures, the raw leanPCS statement and its opening proofs, the checked blob matrix's rows and the children.
-/

module

public import LeanVM.Guest.B1.Main.MainHonestBudgetB
public import LeanVM.Guest.B1.Main.WordsDefs
public import LeanVM.Guest.Budget.RawLeanPcsCount
public import LeanVM.Guest.Complete
public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.GuestConst
-- Private: `guest_const%` inserts literals, so importers need not see the guest's source.
import LeanVM.Guest.Data.Consts
import LeanVM.Guest.LitRef
import LeanVM.Facts.NodeRelation
import Clean.Circuit.Explicit
import Mathlib.Tactic.Linarith

/-!
# `main`'s words, linear in the work

Component bounds: `dvB_le` (`da_verify`, linear in its blobs and padded blobs), `clB_le`, `ccBM_le` (the claim lists'
digests, linear in the list's length), `kidStB_le` (the children's loop, linear in the children and their claims),
`kidPfB_le` (the children's proofs' loop, linear in the children and their `verify_sub` bounds), `sum_range_le_affine`
(the raw leanPCS statements' bounds, linear in the statements and their opening proofs; the loop's words are
`SlotLoop.B_le`). `mainWords`: the budget; `Bmain_le`: `Bmain` at `0` within it. The constants
are `WordsDefs.lean`'s.
-/

namespace LeanVM.Guest.B1.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Guest.Value LeanVM.Core.Memory LeanVM.Guest.Memory
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier LeanVM.Node
open LeanVM.Guest.B1 (Kid kidsBoundL)
open LeanVM.Protocol.Compile (Bytes Proof)

@[expose] public section

variable (fs SB SK : FnId → ℕ)

/-! ## `da_verify` -/

theorem le_cdiv_mul (a d : ℕ) (hd : 0 < d) : a ≤ (a + d - 1) / d * d := by
  have h1 := Nat.div_add_mod (a + d - 1) d
  have h2 := Nat.mod_lt (a + d - 1) hd
  have h3 : d * ((a + d - 1) / d) = (a + d - 1) / d * d := Nat.mul_comm _ _
  omega

/-- **The tree over the blob roots within `dlK` words per row of the padded matrix.** -/
theorem dl_le : SB Da.dlTop ≤ dlK SB * guest_const% DA_MAX_ROWS :=
  le_cdiv_mul (SB Da.dlTop) _ (by norm_num)

/-- **`r` rows of a loop and `P - r` of another within `r · (a - b) + P · b`**, with equality when
`b ≤ a`: the row and padding loops share the padded height. -/
theorem rows_gap_le {a b r P : ℕ} (h : r ≤ P) : r * a + (P - r) * b ≤ r * (a - b) + P * b := by
  rcases le_total b a with hab | hab
  · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hab
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]
    exact le_of_eq (by ring)
  · have e : r * b + (P - r) * b = P * b := by rw [← Nat.add_mul, Nat.add_sub_cancel' h]
    have : r * a ≤ r * b := Nat.mul_le_mul_left _ hab
    rw [Nat.sub_eq_zero_of_le hab, Nat.mul_zero, Nat.zero_add]
    omega

theorem dvB_le {r L : ℕ} (hr : r ≤ 2 ^ L) (hL : L = guest_const% DA_LOG_MAX_ROWS) :
    Da.dvB fs SB SK r L ≤ dvC fs SB + r * dvS fs SK + 2 ^ L * dvP fs SB SK := by
  unfold Da.dvB Da.dvKB Da.padB dvC dvS dvP Da.dvSizes
  generalize iterK fs SK fn_idx% «da_verify_loop0» = k1
  generalize iterK fs SK fn_idx% «da_pad_loop0» = kp
  have hp : (if 2 ^ L - r ≠ 0 then (2 ^ L - r) * kp + fs fn_idx% «da_pad_loop0» else fs
      fn_idx% «da_pad_loop0») ≤ (2 ^ L - r) * kp + fs fn_idx% «da_pad_loop0» := by
    split <;> omega
  have hg := rows_gap_le (a := k1) (b := kp) hr
  have hd : SB (Da.daLevelsName L) ≤ dlK SB * 2 ^ L := by subst hL; exact dl_le SB
  simp only [List.sum_cons, List.sum_nil]
  have e : 2 ^ L * (4 + kp + dlK SB) = 4 * 2 ^ L + 2 ^ L * kp + dlK SB * 2 ^ L := by ring
  omega

/-! ## The claim lists

A claim list's digest takes a record per frame of `CLAIM_BIG` claims and per group of `CLAIM_GROUP`,
and a loop iteration of `K` words per frame or group: `(n / d) · K ≤ n · ⌈K / d⌉` (`div_mul_le_ceil`),
so the words per claim are `1 + ⌈K₀ / CLAIM_BIG⌉ + ⌈K₁ / CLAIM_GROUP⌉`. -/

theorem div_mul_le_ceil (n K d : ℕ) (hd : 0 < d) : n / d * K ≤ n * ((K + d - 1) / d) :=
  calc n / d * K ≤ n / d * ((K + d - 1) / d * d) := Nat.mul_le_mul_left _ (le_cdiv_mul K d hd)
    _ = n / d * d * ((K + d - 1) / d) := by ring
    _ ≤ n * ((K + d - 1) / d) := Nat.mul_le_mul_right _ (Nat.div_mul_le_self n d)

open B1.Digest (bigsOf groupsOf frames lastIdx) in
/-- The big frames' and the groups' iterations of `K₀`, `K₁` words within `n` times their ceilings. -/
theorem frames_mul_le (n K₀ K₁ : ℕ) :
    bigsOf n * K₀ ≤ n * ((K₀ + guest_const% CLAIM_BIG - 1) / guest_const% CLAIM_BIG) ∧
      groupsOf n * K₁ ≤ n * ((K₁ + guest_const% CLAIM_GROUP - 1) / guest_const% CLAIM_GROUP) :=
  ⟨div_mul_le_ceil n K₀ _ (by decide),
    (Nat.mul_le_mul_right _ (show groupsOf n ≤ n / guest_const% CLAIM_GROUP by
      unfold groupsOf; exact Nat.div_le_div_right (Nat.mod_le _ _))).trans (div_mul_le_ceil n K₁ _ (by decide))⟩

open B1.Digest (bigsOf groupsOf frames) in
/-- A list's records, `r ≤ MONO_REC` words a frame, within one record and a word per claim. -/
theorem recs_le {r : ℕ} (hr : r ≤ guest_const% MONO_REC) (n : ℕ) : r * frames n ≤ r + n := by
  have e : r * frames n = r + r * bigsOf n + r * groupsOf n := by unfold frames; ring
  have h1 := Nat.mul_le_mul_right (bigsOf n) hr
  have h2 := Nat.mul_le_mul_right (groupsOf n) hr
  have e1 : bigsOf n = n / guest_const% CLAIM_BIG := rfl
  have e2 : groupsOf n = n % guest_const% CLAIM_BIG / guest_const% CLAIM_GROUP := rfl
  omega

open B1.Digest (bigsOf groupsOf frames) in
theorem clB_le (htk : ∀ f, fs (tailKey f) ≤ fs f) (n : ℕ) :
    B1.Digest.clB fs SB SK n ≤ clC fs SB + n * clS fs SK := by
  have t0 := htk fn_idx% «claim_list_chain_loop0»
  have t1 := htk fn_idx% «claim_list_chain_loop1»
  have hr := recs_le (r := guest_const% KECCAK_STATE) (by decide) n
  have m := frames_mul_le n (iterK fs SK fn_idx% «claim_list_chain_loop0»)
    (iterK fs SK fn_idx% «claim_list_chain_loop1»)
  unfold B1.Digest.clB B1.Digest.chB B1.Digest.chLoopB clC clS
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
  split_ifs <;> omega

open B1.Digest (bigsOf groupsOf frames lastIdx walkB walkLoopB) in
/-- **A walk's words**: its frame `F`, its records (`r ≤ MONO_REC` words a frame), its loops of frames
within `B₀`, `B₁` (the big frames', the groups') and its last helper's within `S`. -/
theorem walkB_le (htk : ∀ f, fs (tailKey f) ≤ fs f) {F r B₀ B₁ S : ℕ} {big group : FnId}
    {names : List FnId} (n : ℕ) (hr : r ≤ guest_const% MONO_REC) (h0 : fs big ≤ B₀) (h1 : fs group ≤ B₁)
    (hS : fs (names.getD (lastIdx n) 0) ≤ S) :
    walkB fs F r big group names n ≤ F + guest_const% MONO_REC + 2 * B₀ + 2 * B₁ + S +
      n * (1 + (B₀ + guest_const% CLAIM_BIG - 1) / guest_const% CLAIM_BIG +
        (B₁ + guest_const% CLAIM_GROUP - 1) / guest_const% CLAIM_GROUP) := by
  have t0 := htk big
  have t1 := htk group
  have hrec := recs_le hr n
  have m := frames_mul_le n B₀ B₁
  have p0 : bigsOf n * fs big ≤ bigsOf n * B₀ := Nat.mul_le_mul_left _ h0
  have p1 : groupsOf n * fs group ≤ groupsOf n * B₁ := Nat.mul_le_mul_left _ h1
  unfold walkB walkLoopB
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
  omega

theorem nameSum_getD {names : List FnId} {k m : ℕ} (hk : k < m) (hl : k < names.length) :
    fs (names.getD k 0) ≤ nameSum (fun g => fs g) names m := by
  have h1 := le_nameSum (g := fun g => fs g) (names := names) (n := m) (j := k) hk
  have hg : names.getD k 0 = names[k]! := by
    rw [List.getD_eq_getElem _ _ hl, getElem!_pos names k hl]
  rw [hg]
  exact h1

theorem ccBM_le (htk : ∀ f, fs (tailKey f) ≤ fs f) (mono : Bool) (n : ℕ) :
    B1.Digest.ccBM fs SB mono n ≤ ccC fs SB + n * ccS fs := by
  have hF := le_max_left (fs fn_idx% «child_claim_list_any») (fs fn_idx% «child_claim_list_mono»)
  have hF' := le_max_right (fs fn_idx% «child_claim_list_any») (fs fn_idx% «child_claim_list_mono»)
  have hS := le_max_left (nameSum (fun g => fs g) B1.Digest.cclNames guest_const% CLAIM_GROUP)
    (nameSum (fun g => fs g) B1.Digest.mlNames guest_const% CLAIM_GROUP)
  have hS' := le_max_right (nameSum (fun g => fs g) B1.Digest.cclNames guest_const% CLAIM_GROUP)
    (nameSum (fun g => fs g) B1.Digest.mlNames guest_const% CLAIM_GROUP)
  have hx := nameSum_getD fs (names := B1.Digest.cclNames) (B1.Digest.lastIdx_lt n)
    ((B1.Digest.lastIdx_lt n).trans_le (by decide))
  have hm := nameSum_getD fs (names := B1.Digest.mlNames) (B1.Digest.lastIdx_lt n)
    ((B1.Digest.lastIdx_lt n).trans_le (by decide))
  unfold B1.Digest.ccBM ccC ccS
  split
  · omega
  · cases mono
    · have hw := walkB_le fs htk (F := fs fn_idx% «child_claim_list_any») (r := guest_const% KECCAK_STATE)
        (big := fn_idx% «child_claim_list_any_loop0») (group := fn_idx% «child_claim_list_any_loop1»)
        (names := B1.Digest.cclNames) n (by decide)
        (le_max_left _ (fs fn_idx% «child_claim_list_mono_loop0»))
        (le_max_left _ (fs fn_idx% «child_claim_list_mono_loop1»)) (hx.trans hS)
      simp only [Bool.false_eq_true, ↓reduceIte, B1.Digest.anyB]
      omega
    · have hw := walkB_le fs htk (F := fs fn_idx% «child_claim_list_mono») (r := guest_const% MONO_REC)
        (big := fn_idx% «child_claim_list_mono_loop0») (group := fn_idx% «child_claim_list_mono_loop1»)
        (names := B1.Digest.mlNames) n le_rfl
        (le_max_right (fs fn_idx% «child_claim_list_any_loop0») _)
        (le_max_right (fs fn_idx% «child_claim_list_any_loop1») _) (hm.trans hS')
      simp only [↓reduceIte, B1.Digest.monoB]
      omega

/-! ## The children's loop -/

theorem sum_range_getD : ∀ l : List ℕ, ∑ i ∈ Finset.range l.length, l.getD i 0 = l.sum
  | [] => rfl
  | a :: l => by
    rw [List.length_cons, Finset.sum_range_succ', List.sum_cons]
    simp only [List.getD_cons_succ, List.getD_cons_zero, sum_range_getD l]
    omega

theorem kid_counts (w : NodeWitness) (c : ℕ) : hEx w c + hEs w c + hEp w c =
    (w.children.map fun ch => ch.statement.claims.xmss.length +
      ch.statement.claims.sphincs.length + ch.statement.claims.leanPcs.length).getD c 0 := by
  simp only [hEx, hEs, hEp, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases w.children[c]? <;> rfl

/-- **The children's loop's words**: a constant, each child's constant and a slope per child's
claim, each of a child's three lists' digests within the lists' constant and slope on its entries. -/
theorem kidStB_le {s : NodeStatement} {w : NodeWitness} (hnc : w.children.length ≠ 0) {Bxs Bss Bps : ℕ → ℕ}
    (hx : ∀ c, Bxs c ≤ ccC fs SB + hEx w c * ccS fs) (hs : ∀ c, Bss c ≤ ccC fs SB + hEs w c * ccS fs)
    (hp : ∀ c, Bps c ≤ ccC fs SB + hEp w c * ccS fs) :
    kidStB fs SB Bxs Bss Bps w ≤
      kidStA0 fs + w.children.length * kidStA1 fs SB + kidStA2 fs * (End.work s w).childClaims := by
  unfold kidStB
  have h := loopChain_le fs fn_idx% «main_loop7» (fun c => kidStK SB (Bxs c) (Bss c) (Bps c))
    (w.children.length - 1) 0
  rw [show w.children.length - 1 + 1 = w.children.length by omega] at h
  have hK : ∀ c, kidStK SB (Bxs c) (Bss c) (Bps c) ≤
      kidStA1 fs SB - fs fn_idx% «main_loop7» + kidStA2 fs * (hEx w c + hEs w c + hEp w c) := by
    intro c
    have h1 := hx c
    have h2 := hs c
    have h3 := hp c
    unfold kidStK kidStA1 kidStA2
    have e : ccS fs * (hEx w c + hEs w c + hEp w c) =
        hEx w c * ccS fs + hEs w c * ccS fs + hEp w c * ccS fs := by ring
    omega
  have hs' := Finset.sum_le_sum fun c (_ : c ∈ Finset.range w.children.length) => hK c
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, ← Finset.mul_sum] at hs'
  have hcc : ∑ c ∈ Finset.range w.children.length, (hEx w c + hEs w c + hEp w c) =
      (End.work s w).childClaims := by
    simp only [kid_counts]
    rw [show w.children.length = (w.children.map fun ch => ch.statement.claims.xmss.length +
      ch.statement.claims.sphincs.length + ch.statement.claims.leanPcs.length).length by simp, sum_range_getD]
    simp only [End.work]
  rw [hcc] at hs'
  simp only [Nat.zero_add] at h
  have hA : fs fn_idx% «main_loop7» ≤ kidStA1 fs SB := by unfold kidStA1; omega
  unfold kidStA0
  have e : w.children.length * kidStA1 fs SB =
      w.children.length * (kidStA1 fs SB - fs fn_idx% «main_loop7») + w.children.length * fs
          fn_idx% «main_loop7» := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hA]
  omega

/-- **The children's proofs' loop's words**: its last call's phantom, each child's frame and
`verify_sub`'s bound `Bv c`. -/
theorem kidPfB_le (Bv : ℕ → ℕ) {w : NodeWitness} (hnc : w.children.length ≠ 0) :
    kidPfB fs Bv w ≤ kidPfA0 fs + w.children.length * fs fn_idx% «main_loop8» +
      ∑ c ∈ Finset.range w.children.length, Bv c := by
  have h := loopChain_le fs fn_idx% «main_loop8» Bv (w.children.length - 1) 0
  rw [show w.children.length - 1 + 1 = w.children.length by omega] at h
  simp only [Nat.zero_add] at h
  unfold kidPfB kidPfA0
  omega

/-! ## The raw leanPCS statement's loop -/

/-- Bounds `Bw j`, each within `a` and `b` per unit of `f` at entry `j` of a list, within `a` per entry and `b`
per unit of `f` over the list. -/
theorem sum_range_le_affine {α : Type} (f : α → ℕ) (a b : ℕ) : ∀ (l : List α) (Bw : ℕ → ℕ),
    (∀ j (hj : j < l.length), Bw j ≤ a + b * f l[j]) →
    ∑ j ∈ Finset.range l.length, Bw j ≤ l.length * a + b * (l.map f).sum
  | [], _, _ => by simp
  | x :: l, Bw, h => by
    have h0 := h 0 (by simp)
    have ih : ∑ j ∈ Finset.range l.length, Bw (j + 1) ≤ l.length * a + b * (l.map f).sum :=
      sum_range_le_affine f a b l (fun j => Bw (j + 1)) fun j hj => by
        have h1 := h (j + 1) (Nat.succ_lt_succ hj)
        rwa [List.getElem_cons_succ] at h1
    rw [List.length_cons, Finset.sum_range_succ', List.map_cons, List.sum_cons, Nat.add_mul, Nat.mul_add]
    simp only [List.getElem_cons_zero] at h0
    omega

/-! ## `da_verify` at the direct witness, `aggregate_claims` -/

theorem hDvB_le {bytecode : List K} {iv : Digest256} {s : NodeStatement} {w : NodeWitness}
    (hr : NodeRelation bytecode iv s w) :
    hDvB fs SB SK w ≤ (End.work s w).rawDa * dvC fs SB + (End.work s w).rawDaRows * dvS fs SK +
      (End.work s w).rawDaPad * dvP fs SB SK := by
  have hda := hr.daDigestHeld
  unfold hDvB
  simp only [End.work]
  cases hw : w.daMatrix with
  | none => simp
  | some p =>
    rw [DaDigestHeld, hw] at hda
    have hw' : p.2.Opens p.1.daRoot p.1.membershipChallenge := hda.2
    have hm := hw'.2.1
    simp only [Option.map_some, Option.getD_some, Nat.one_mul]
    refine (dvB_le fs SB SK (r := p.2.rows.length) (L := Da.wLog p.2) hm rfl).trans (le_of_eq ?_)
    unfold Da.wLog LeanDa.maxRows
    ring

theorem aggB_le (htk : ∀ f, fs (tailKey f) ≤ fs f) {m : ℕ} (hm : 1 ≤ m) :
    aggB fs SB SK m ≤ agA0 fs SB + agA1 fs SK * m := by
  unfold aggB aggKB agA0 agA1 aggSizes
  simp only [List.sum_cons, List.sum_nil]
  have t0 := htk fn_idx% «aggregate_claims_loop0»
  generalize fs fn_idx% «aggregate_claims_loop0» = f0 at t0 ⊢
  generalize iterK fs SK fn_idx% «aggregate_claims_loop1» = k34
  generalize iterK fs SK fn_idx% «aggregate_claims_loop2» = k35
  have e : (18 + (f0 + f0) + (k34 + fs fn_idx% «aggregate_claims_loop1») +
      (k35 + fs fn_idx% «aggregate_claims_loop2»)) * m =
      18 * m + m * f0 + m * k34 + m * k35 +
        (f0 + fs fn_idx% «aggregate_claims_loop1» + fs fn_idx% «aggregate_claims_loop2») * m := by ring
  have h := Nat.le_mul_of_pos_right (f0 + fs fn_idx% «aggregate_claims_loop1» +
    fs fn_idx% «aggregate_claims_loop2») hm
  omega

/-! ## `main`'s callees' words -/

/-- Child `c`'s `verify_sub` words, `Bvf` at its announced stack log and rate (`childShape`). -/
noncomputable def childBv (Bvf : ℕ → ℕ → ℕ) (w : NodeWitness) (c : ℕ) : ℕ :=
  (w.children.map fun ch => Bvf (childShape End.bytecode ch).1 (childShape End.bytecode ch).2).getD c 0

theorem sum_childBv (Bvf : ℕ → ℕ → ℕ) (s : NodeStatement) (w : NodeWitness) :
    ∑ c ∈ Finset.range w.children.length, childBv Bvf w c =
      ((End.work s w).childShapes.map fun p => Bvf p.1 p.2).sum := by
  have h := sum_range_getD (w.children.map fun ch =>
    Bvf (childShape End.bytecode ch).1 (childShape End.bytecode ch).2)
  simp only [List.length_map] at h
  unfold childBv
  rw [h]
  simp only [End.work, List.map_map]
  rfl

/-- **`main`'s words budget**, linear in the work: `main`'s frame and buffers, `exponent_tables`',
and each callee's frame and bound, child `c`'s `verify_sub` within `Bvf` at its announced stack log
and rate, a raw leanPCS statement's `verify_lean_pcs_statement` within `leanPcsW` and `leanPcsWS` per
opening proof, a merge's `merge_lean_pcs_statements` within `mergeW`. -/
def mainWords (Bvf : ℕ → ℕ → ℕ) (leanPcsW leanPcsWS mergeW : ℕ) : End.Linear where
  base := fs fn_idx% «main» + 27 + fs fn_idx% «exponent_tables» +
    3 * (clC fs SB + fs fn_idx% «claim_list_digest») +
    fs fn_idx% «main_loop0» + fs fn_idx% «main_loop1» + fs fn_idx% «main_loop2» + fs fn_idx% «main_loop3» +
    fs fn_idx% «main_loop4» + (rawPA0 fs + fs fn_idx% «main_loop5») + fs fn_idx% «main_loop6» +
    (kidStA0 fs + fs fn_idx% «main_loop7») +
    (kidPfA0 fs + fs fn_idx% «main_loop8») + (agA0 fs SB + fs fn_idx% «aggregate_claims») +
    SB fn_idx% «statement_digest» + fs fn_idx% «statement_digest» + fs (tailKey fn_idx% «main_loop9»)
  declared := clS fs SK
  coverage := B1.Digest.slotCells +
    max (iterK fs SK fn_idx% «main_loop0») (max (iterK fs SK fn_idx% «main_loop1») (iterK fs SK fn_idx% «main_loop2»)) +
    iterK fs SK fn_idx% «main_loop6»
  rawXmss := iterK fs SK fn_idx% «main_loop3»
  rawSphincs := iterK fs SK fn_idx% «main_loop4»
  rawLeanPcs := fs fn_idx% «main_loop5» + leanPcsW
  rawLeanPcsOpeningProofs := leanPcsWS
  merges := fs fn_idx% «main_loop9» + mergeW
  rawDa := dvC fs SB + fs fn_idx% «da_verify»
  rawDaRows := dvS fs SK
  rawDaPad := dvP fs SB SK
  children := 53 + kidStA1 fs SB + fs fn_idx% «main_loop8» + agA1 fs SK
  childClaims := kidStA2 fs
  childShape := Bvf

/-- `main`'s buffers' words: an entry's cells and its mark per slot, `53` per child, and `27`: the deferred
claim's `24`, the own DA digest's `2` and the last running count's. -/
theorem mSizes_sum (iv : Digest256) (s : NodeStatement) (w : NodeWitness) :
    (mSizes (hData iv s w)).sum =
      B1.Digest.slotCells * Coverage.planSlots s w + 53 * w.children.length + 27 := by
  rw [coverage_eq]
  simp only [mSizes, MainData.X, MainData.Y, MainData.P, hData, List.sum_cons,
    List.sum_nil, List.length_append]
  ring

/-- A callee's term, taken or not, within its bound `a + x` when its frame is within `x`. -/
private theorem ite_le_add (c : Bool) {a x y : ℕ} (h : y ≤ x) : (if c = true then a + x else y) ≤ a + x := by
  split <;> omega

/-- A callee's term, taken when `p` fails. -/
private theorem ite_not (p : Prop) [Decidable p] (a y : ℕ) :
    (if decide (¬p) = true then a else y) = if p then y else a := by
  by_cases h : p <;> simp [h]

/-- **`main`'s callees' words**: each callee's bound and frame, the raw leanPCS statement's loop's last call's
phantom alone when there is no raw statement, the children's loops' frames alone when there is no child. -/
theorem kidsBoundL_mKids (htk : ∀ f, fs (tailKey f) ≤ fs f) (m : MainIn) (L : Layout) (b : MainBs) :
    kidsBoundL fs (mKids m L) (mBs fs SB SK m b) ≤
      b.Bx + b.Bs + b.Bp + 3 * fs fn_idx% «claim_list_digest» +
      m.nxd * iterK fs SK fn_idx% «main_loop0» + fs fn_idx% «main_loop0» +
      m.nsd * iterK fs SK fn_idx% «main_loop1» + fs fn_idx% «main_loop1» +
      m.npd * iterK fs SK fn_idx% «main_loop2» + fs fn_idx% «main_loop2» +
      m.nrx * iterK fs SK fn_idx% «main_loop3» + fs fn_idx% «main_loop3» +
      m.nrs * iterK fs SK fn_idx% «main_loop4» + fs fn_idx% «main_loop4» +
      (if m.nrp = 0 then rawPA0 fs else b.Br) +
      (m.npc + m.npd) * iterK fs SK fn_idx% «main_loop6» + fs fn_idx% «main_loop6» +
      (if m.nd = 1 then b.Bd + fs fn_idx% «da_verify» else 0) +
      (if m.nc = 0 then fs fn_idx% «main_loop7» + fs fn_idx% «main_loop8» else b.B5 + fs fn_idx% «main_loop7» +
          b.B6 + fs fn_idx% «main_loop8» + b.Ba + fs fn_idx% «aggregate_claims») +
      (if m.nm = 0 then fs (tailKey fn_idx% «main_loop9») else b.Bm) +
      SB fn_idx% «statement_digest» + fs fn_idx% «statement_digest» := by
  have t0 := htk fn_idx% «main_loop0»
  have t1 := htk fn_idx% «main_loop1»
  have tp := htk fn_idx% «main_loop2»
  have t2 := htk fn_idx% «main_loop3»
  have t3 := htk fn_idx% «main_loop4»
  have tq := htk fn_idx% «main_loop6»
  have t4 := htk fn_idx% «main_loop7»
  have t5 := htk fn_idx% «main_loop8»
  -- each loop's term, taken or not, within its bound; `linarith` closes the sums below, where `omega` runs past
  -- the heartbeat limit
  have i0 := ite_le_add (c := decide ¬m.nxd = 0) (a := m.nxd * iterK fs SK fn_idx% «main_loop0») t0
  have i1 := ite_le_add (c := decide ¬m.nsd = 0) (a := m.nsd * iterK fs SK fn_idx% «main_loop1») t1
  have ip := ite_le_add (c := decide ¬m.npd = 0) (a := m.npd * iterK fs SK fn_idx% «main_loop2») tp
  have i2 := ite_le_add (c := decide ¬m.nrx = 0) (a := m.nrx * iterK fs SK fn_idx% «main_loop3») t2
  have i3 := ite_le_add (c := decide ¬m.nrs = 0) (a := m.nrs * iterK fs SK fn_idx% «main_loop4») t3
  have iq := ite_le_add (c := decide ¬m.npc + m.npd = 0) (a := (m.npc + m.npd) * iterK fs SK fn_idx% «main_loop6») tq
  have ir := ite_not (m.nrp = 0) b.Br (fs (tailKey fn_idx% «main_loop5»))
  have im := ite_not (m.nm = 0) b.Bm (fs (tailKey fn_idx% «main_loop9»))
  unfold mKids mBs rawPA0
  by_cases hnd : m.nd = 1 <;> by_cases hnc : m.nc = 0 <;>
    simp only [hnd, hnc, ↓reduceIte, List.append_nil, List.cons_append, List.nil_append,
      kidsBoundL, List.headD_cons, List.tail_cons, ne_eq, not_true_eq_false, not_false_eq_true,
      decide_false, decide_true, Bool.false_eq_true] <;>
    linarith

/-- **`main`'s words on the honest run within the budget**, child `c`'s `verify_sub` within
`childBv Bvf w c`, raw leanPCS statement `j`'s `verify_lean_pcs_statement` within `Bw j`, itself within `leanPcsW` and
`leanPcsWS` per opening proof of the statement. -/
theorem Bmain_le (Bvf : ℕ → ℕ → ℕ) {Bw Bm : ℕ → ℕ} {leanPcsW leanPcsWS mergeW : ℕ}
    (htk : ∀ f, fs (tailKey f) ≤ fs f) {bytecode : List K} {iv : Digest256} {s : NodeStatement}
    {w : NodeWitness} (hr : NodeRelation bytecode iv s w) (hl : GuestLimits s w)
    (hq : ∀ j (hj : j < w.rawLeanPcs.length), Bw j ≤ leanPcsW + leanPcsWS * w.rawLeanPcs[j].2.length)
    (hmw : ∀ j, j < (hMergeP s w).length → Bm j ≤ mergeW) :
    Bmain fs SB SK Bw (childBv Bvf w) Bm 0 iv s w ≤
      (mainWords fs SB SK Bvf leanPcsW leanPcsWS mergeW).eval (End.work s w) := by
  have hmsz := mSizes_sum iv s w
  have hX := clB_le fs SB SK htk s.claims.xmss.length
  have hS := clB_le fs SB SK htk s.claims.sphincs.length
  have hP := clB_le fs SB SK htk s.claims.leanPcs.length
  have hD := hDvB_le fs SB SK hr
  have hcov := coverage_eq (s := s) (w := w)
  simp only [List.length_append] at hcov
  -- the duplicates: each takes a coverage slot of its own, and runs one of the three loops
  have c123 : (xPlan s w).duplicates.length * iterK fs SK fn_idx% «main_loop0» +
      (sPlan s w).duplicates.length * iterK fs SK fn_idx% «main_loop1» +
      (pPlan s w).duplicates.length * iterK fs SK fn_idx% «main_loop2» ≤ Coverage.planSlots s w *
        max (iterK fs SK fn_idx% «main_loop0»)
          (max (iterK fs SK fn_idx% «main_loop1») (iterK fs SK fn_idx% «main_loop2»)) := by
    have h1 : iterK fs SK fn_idx% «main_loop0» ≤ max (iterK fs SK fn_idx% «main_loop0»)
        (max (iterK fs SK fn_idx% «main_loop1») (iterK fs SK fn_idx% «main_loop2»)) := le_max_left _ _
    have h2 : iterK fs SK fn_idx% «main_loop1» ≤ max (iterK fs SK fn_idx% «main_loop0»)
        (max (iterK fs SK fn_idx% «main_loop1») (iterK fs SK fn_idx% «main_loop2»)) :=
      le_trans (le_max_left _ _) (le_max_right _ _)
    have h3 : iterK fs SK fn_idx% «main_loop2» ≤ max (iterK fs SK fn_idx% «main_loop0»)
        (max (iterK fs SK fn_idx% «main_loop1») (iterK fs SK fn_idx% «main_loop2»)) :=
      le_trans (le_max_right _ _) (le_max_right _ _)
    refine le_trans (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ h1) (Nat.mul_le_mul_left _ h2))
      (Nat.mul_le_mul_left _ h3)) ?_
    rw [← Nat.add_mul, ← Nat.add_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  have c4 : (s.claims.leanPcs.length + (pPlan s w).duplicates.length) * iterK fs SK fn_idx% «main_loop6» ≤
      Coverage.planSlots s w * iterK fs SK fn_idx% «main_loop6» :=
    Nat.mul_le_mul_right _ (by omega)
  have hK := kidsBoundL_mKids fs SB SK htk (hm fs 0 iv s w) (hLmain fs 0 iv s w)
    (mainBsH fs SB SK Bw (childBv Bvf w) Bm s w)
  have hB : Bmain fs SB SK Bw (childBv Bvf w) Bm 0 iv s w = fs fn_idx% «main» + (mSizes (hData iv s w)).sum +
      (fs fn_idx% «exponent_tables» + kidsBoundL fs (mKids (hm fs 0 iv s w) (hLmain fs 0 iv s w))
        (mBs fs SB SK (hm fs 0 iv s w) (mainBsH fs SB SK Bw (childBv Bvf w) Bm s w))) := rfl
  generalize kidsBoundL fs (mKids (hm fs 0 iv s w) (hLmain fs 0 iv s w))
    (mBs fs SB SK (hm fs 0 iv s w) (mainBsH fs SB SK Bw (childBv Bvf w) Bm s w)) = KB at hK hB
  rw [hB]
  have hd : (hm fs 0 iv s w).nd ≤ 1 := (hData_bounds hl fs 0).nd
  have hcl : s.claims.xmss.length + s.claims.sphincs.length + s.claims.leanPcs.length ≤ (End.work s w).declared := by
    simp only [End.work]; omega
  have hcl2 := Nat.mul_le_mul_right (clS fs SK) hcl
  have hcov' : Coverage.planSlots s w = (End.work s w).coverage := rfl
  have e1 : (hm fs 0 iv s w).nxd = (xPlan s w).duplicates.length := rfl
  have e2 : (hm fs 0 iv s w).nsd = (sPlan s w).duplicates.length := rfl
  have e2p : (hm fs 0 iv s w).npd = (pPlan s w).duplicates.length := rfl
  have e2q : (hm fs 0 iv s w).npc = s.claims.leanPcs.length := rfl
  have e3 : (hm fs 0 iv s w).nrx = (End.work s w).rawXmss := rfl
  have e4 : (hm fs 0 iv s w).nrs = (End.work s w).rawSphincs := rfl
  have e5 : (hm fs 0 iv s w).nrp = (End.work s w).rawLeanPcs := rfl
  have e5' : w.rawLeanPcs.length = (End.work s w).rawLeanPcs := rfl
  have e6 : w.children.length = (End.work s w).children := rfl
  have e7 : (mainBsH fs SB SK Bw (childBv Bvf w) Bm s w).Bx = B1.Digest.clB fs SB SK s.claims.xmss.length :=
    rfl
  have e8 : (mainBsH fs SB SK Bw (childBv Bvf w) Bm s w).Bs =
      B1.Digest.clB fs SB SK s.claims.sphincs.length := rfl
  have e8p : (mainBsH fs SB SK Bw (childBv Bvf w) Bm s w).Bp =
      B1.Digest.clB fs SB SK s.claims.leanPcs.length := rfl
  have e9 : (mainBsH fs SB SK Bw (childBv Bvf w) Bm s w).Bd = hDvB fs SB SK w := rfl
  have e10 : (mainBsH fs SB SK Bw (childBv Bvf w) Bm s w).Ba = aggB fs SB SK w.children.length := rfl
  have e11 : (mainBsH fs SB SK Bw (childBv Bvf w) Bm s w).B5 = kidStB fs SB
      (fun c => B1.Digest.ccBM fs SB (hMonoX s w c) (hKid s w c).ex)
      (fun c => B1.Digest.ccBM fs SB (hMonoS s w c) (hKid s w c).es)
      (fun c => B1.Digest.ccBM fs SB (hMonoP s w c) (hKid s w c).ep) w := rfl
  have e12 : (mainBsH fs SB SK Bw (childBv Bvf w) Bm s w).B6 = kidPfB fs (childBv Bvf w) w := rfl
  have e13 : (mainBsH fs SB SK Bw (childBv Bvf w) Bm s w).Br =
      lpLoop.B fs Bw (End.work s w).rawLeanPcs := rfl
  have e14 : (mainBsH fs SB SK Bw (childBv Bvf w) Bm s w).Bm = mgLoop.B fs Bm (End.work s w).merges := rfl
  have e15 : (hm fs 0 iv s w).nm = (End.work s w).merges := rfl
  rw [e1, e2, e2p, e2q, e3, e4, e5, e7, e8, e8p, e9, e10, e11, e12, e13, e14, e15] at hK
  rw [hcov'] at c123 c4 hmsz
  rw [e6] at hmsz
  simp only [End.Linear.eval, mainWords, kidStA0, kidPfA0]
  have r1 : clS fs SK * (End.work s w).declared = (End.work s w).declared * clS fs SK := Nat.mul_comm _ _
  have r2 : (s.claims.xmss.length + s.claims.sphincs.length + s.claims.leanPcs.length) * clS fs SK =
      s.claims.xmss.length * clS fs SK + s.claims.sphincs.length * clS fs SK +
        s.claims.leanPcs.length * clS fs SK := by ring
  have r3 : (B1.Digest.slotCells +
      max (iterK fs SK fn_idx% «main_loop0») (max (iterK fs SK fn_idx% «main_loop1») (iterK fs SK fn_idx% «main_loop2»)) +
      iterK fs SK fn_idx% «main_loop6») * (End.work s w).coverage =
      B1.Digest.slotCells * (End.work s w).coverage +
        (End.work s w).coverage *
          max (iterK fs SK fn_idx% «main_loop0»)
            (max (iterK fs SK fn_idx% «main_loop1») (iterK fs SK fn_idx% «main_loop2»)) +
        (End.work s w).coverage * iterK fs SK fn_idx% «main_loop6» := by ring
  have r4 : iterK fs SK fn_idx% «main_loop3» * (End.work s w).rawXmss = (End.work s w).rawXmss *
      iterK fs SK fn_idx% «main_loop3» :=
    Nat.mul_comm _ _
  have r5 : iterK fs SK fn_idx% «main_loop4» * (End.work s w).rawSphincs = (End.work s w).rawSphincs
      * iterK fs SK fn_idx% «main_loop4» :=
    Nat.mul_comm _ _
  have r6 : dvS fs SK * (End.work s w).rawDaRows = (End.work s w).rawDaRows * dvS fs SK :=
    Nat.mul_comm _ _
  have r6' : dvP fs SB SK * (End.work s w).rawDaPad = (End.work s w).rawDaPad * dvP fs SB SK :=
    Nat.mul_comm _ _
  have r8 : (dvC fs SB + fs fn_idx% «da_verify») * (End.work s w).rawDa =
      (End.work s w).rawDa * dvC fs SB + (End.work s w).rawDa * fs fn_idx% «da_verify» := by ring
  have erd : (End.work s w).rawDa = (hm fs 0 iv s w).nd := rfl
  have r7 : (53 + kidStA1 fs SB + fs fn_idx% «main_loop8» + agA1 fs SK) * (End.work s w).children =
      53 * (End.work s w).children + (End.work s w).children * kidStA1 fs SB +
        (End.work s w).children * fs fn_idx% «main_loop8» + agA1 fs SK * (End.work s w).children := by ring
  have r10 : (fs fn_idx% «main_loop5» + leanPcsW) * (End.work s w).rawLeanPcs =
      (End.work s w).rawLeanPcs * fs fn_idx% «main_loop5» + (End.work s w).rawLeanPcs * leanPcsW := by ring
  -- the raw leanPCS statement's loop, entered or not
  have hRaw : (if (End.work s w).rawLeanPcs = 0 then rawPA0 fs else lpLoop.B fs Bw (End.work s w).rawLeanPcs) ≤
      rawPA0 fs + (End.work s w).rawLeanPcs * fs fn_idx% «main_loop5» + (End.work s w).rawLeanPcs * leanPcsW +
        leanPcsWS * (End.work s w).rawLeanPcsOpeningProofs := by
    split_ifs with h0
    · omega
    · have h1 : lpLoop.B fs Bw (End.work s w).rawLeanPcs ≤ rawPA0 fs +
          (End.work s w).rawLeanPcs * fs fn_idx% «main_loop5» + ∑ j ∈ Finset.range (End.work s w).rawLeanPcs, Bw j :=
        SlotLoop.B_le fs lpLoop Bw h0
      have h2 := sum_range_le_affine (fun p => p.2.length) leanPcsW leanPcsWS w.rawLeanPcs Bw hq
      have e : (w.rawLeanPcs.map fun p => p.2.length).sum = (End.work s w).rawLeanPcsOpeningProofs := rfl
      rw [e, e5'] at h2
      omega
  generalize (if (End.work s w).rawLeanPcs = 0 then rawPA0 fs else lpLoop.B fs Bw (End.work s w).rawLeanPcs) = RB at hK hRaw
  -- the merge's loop, entered or not
  have hMg : (if (End.work s w).merges = 0 then fs (tailKey fn_idx% «main_loop9») else mgLoop.B fs Bm (End.work s w).merges) ≤
      fs (tailKey fn_idx% «main_loop9») + (fs fn_idx% «main_loop9» + mergeW) * (End.work s w).merges := by
    split_ifs with h0
    · omega
    · have h1 : mgLoop.B fs Bm (End.work s w).merges ≤ fs (tailKey fn_idx% «main_loop9») +
          (End.work s w).merges * fs fn_idx% «main_loop9» + ∑ j ∈ Finset.range (End.work s w).merges, Bm j :=
        SlotLoop.B_le fs mgLoop Bm h0
      have h2 : ∑ j ∈ Finset.range (End.work s w).merges, Bm j ≤ (End.work s w).merges * mergeW := by
        calc ∑ j ∈ Finset.range (End.work s w).merges, Bm j ≤ ∑ _j ∈ Finset.range (End.work s w).merges, mergeW :=
              Finset.sum_le_sum fun j hj => hmw j (Finset.mem_range.mp hj)
          _ = (End.work s w).merges * mergeW := by simp
      have h3 : (fs fn_idx% «main_loop9» + mergeW) * (End.work s w).merges =
          (End.work s w).merges * fs fn_idx% «main_loop9» + (End.work s w).merges * mergeW := by ring
      omega
  generalize (if (End.work s w).merges = 0 then fs (tailKey fn_idx% «main_loop9») else mgLoop.B fs Bm (End.work s w).merges) =
    MB at hK hMg
  have t4 := htk fn_idx% «main_loop7»
  have t5 := htk fn_idx% «main_loop8»
  by_cases hnc : w.children.length = 0
  · have hnc' : (hm fs 0 iv s w).nc = 0 := hnc
    rw [e6] at hnc
    simp only [hnc', ↓reduceIte] at hK
    rw [hnc] at hmsz ⊢
    simp only [Nat.mul_zero, Nat.add_zero] at hmsz ⊢
    split_ifs at hK with hnd
    · have r9 : (End.work s w).rawDa * fs fn_idx% «da_verify» = fs fn_idx% «da_verify» := by
        rw [erd, hnd, Nat.one_mul]
      omega
    · omega
  · have hnc' : ¬ (hm fs 0 iv s w).nc = 0 := hnc
    have hA := aggB_le fs SB SK htk (m := w.children.length) (Nat.pos_of_ne_zero hnc)
    have h5 := kidStB_le fs SB (s := s) hnc
      (fun c => ccBM_le fs SB htk (hMonoX s w c) (hKid s w c).ex)
      (fun c => ccBM_le fs SB htk (hMonoS s w c) (hKid s w c).es)
      (fun c => ccBM_le fs SB htk (hMonoP s w c) (hKid s w c).ep)
    have h6 := kidPfB_le fs (childBv Bvf w) hnc
    rw [sum_childBv Bvf s w] at h6
    simp only [kidStA0, kidPfA0] at h5 h6
    simp only [hnc', ↓reduceIte] at hK
    rw [e6] at hA h5 h6 hK
    split_ifs at hK with hnd
    · have r9 : (End.work s w).rawDa * fs fn_idx% «da_verify» = fs fn_idx% «da_verify» := by
        rw [erd, hnd, Nat.one_mul]
      omega
    · omega
end
end LeanVM.Guest.B1.Main
