/-
  LeanVM.Guest.B1.Main.MainWords

  `main`'s words on an honest run (`Bmain`) bounded by a budget linear in the work
  (`End.Linear`): its buffers and each callee's bound, every bound linear in the claims, the raw
  signatures, the checked blob matrix's rows and the children.
-/

module

public import LeanVM.Guest.B1.Main.MainHonestBudgetB
public import LeanVM.Guest.B1.Main.WordsDefs
public import LeanVM.Guest.Complete
public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.GuestConst
-- Private: `guest_const%` inserts literals, so importers need not see the guest's source.
import LeanVM.Guest.Data.Consts
import LeanVM.Guest.LitRef
import Clean.Circuit.Explicit

/-!
# `main`'s words, linear in the work

Component bounds: `dvB_le` (`da_verify`, linear in its blobs and padded blobs),
`clB_le`, `ccBM_le` (the claim lists' digests, linear in the list's length), `l5Chain_le` (the
children's loop, linear in the children and their claims). `mainWords`: the budget;
`Bmain_le`: `Bmain` at `0` within it. The constants are `WordsDefs.lean`'s.
-/

namespace LeanVM.Guest.B1.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier LeanVM.Node
open LeanVM.Guest.B1 (Kid kidsBoundL)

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
so the words per claim are `1 + ⌈K₁ / CLAIM_BIG⌉` and the larger of the groups' loops' `⌈K / CLAIM_GROUP⌉`. -/

theorem div_mul_le_ceil (n K d : ℕ) (hd : 0 < d) : n / d * K ≤ n * ((K + d - 1) / d) :=
  calc n / d * K ≤ n / d * ((K + d - 1) / d * d) := Nat.mul_le_mul_left _ (le_cdiv_mul K d hd)
    _ = n / d * d * ((K + d - 1) / d) := by ring
    _ ≤ n * ((K + d - 1) / d) := Nat.mul_le_mul_right _ (Nat.div_mul_le_self n d)

open B1.Digest (bigsOf groupsOf frames lastIdx) in
/-- The big frames' and the groups' iterations of `K₁`, `K₂` words within `n` times their ceilings. -/
theorem frames_mul_le (n K₁ K₂ : ℕ) :
    bigsOf n * K₁ ≤ n * ((K₁ + guest_const% CLAIM_BIG - 1) / guest_const% CLAIM_BIG) ∧
      groupsOf n * K₂ ≤ n * ((K₂ + guest_const% CLAIM_GROUP - 1) / guest_const% CLAIM_GROUP) :=
  ⟨div_mul_le_ceil n K₁ _ (by decide),
    (Nat.mul_le_mul_right _ (show groupsOf n ≤ n / guest_const% CLAIM_GROUP by
      unfold groupsOf; exact Nat.div_le_div_right (Nat.mod_le _ _))).trans (div_mul_le_ceil n K₂ _ (by decide))⟩

open B1.Digest (bigsOf groupsOf frames) in
/-- A list's records, `r ≤ MONO_REC` words a frame, within one record and a word per claim. -/
theorem recs_le {r : ℕ} (hr : r ≤ guest_const% MONO_REC) (n : ℕ) : r * frames n ≤ r + n := by
  have e : r * frames n = r + r * bigsOf n + r * groupsOf n := by unfold frames; ring
  have h1 := Nat.mul_le_mul_right (bigsOf n) hr
  have h2 := Nat.mul_le_mul_right (groupsOf n) hr
  have e1 : bigsOf n = n / guest_const% CLAIM_BIG := rfl
  have e2 : groupsOf n = n % guest_const% CLAIM_BIG / guest_const% CLAIM_GROUP := rfl
  omega

/-- `n` times the larger ceiling is at least `n` times either. -/
theorem mul_max_ge (n a b : ℕ) : n * a ≤ n * max a b ∧ n * b ≤ n * max a b :=
  ⟨Nat.mul_le_mul_left _ (le_max_left _ _), Nat.mul_le_mul_left _ (le_max_right _ _)⟩

open B1.Digest (bigsOf groupsOf frames) in
theorem clB_le (htk : ∀ f, fs (tailKey f) ≤ fs f) (n : ℕ) :
    B1.Digest.clB fs SB SK n ≤ clC fs SB + n * clS fs SK := by
  have t0 := htk fn_idx% «claim_list_chain_loop0»
  have t1 := htk fn_idx% «claim_list_chain_loop1»
  have t2 := htk fn_idx% «claim_list_chain_loop2»
  have hr := recs_le (r := guest_const% KECCAK_STATE) (by decide) n
  have m1 := frames_mul_le n (iterK fs SK fn_idx% «claim_list_chain_loop1»)
    (iterK fs SK fn_idx% «claim_list_chain_loop2»)
  have m0 := frames_mul_le n 0 (iterK fs SK fn_idx% «claim_list_chain_loop0»)
  have mx := mul_max_ge n
    ((iterK fs SK fn_idx% «claim_list_chain_loop2» + guest_const% CLAIM_GROUP - 1) / guest_const% CLAIM_GROUP)
    ((iterK fs SK fn_idx% «claim_list_chain_loop0» + guest_const% CLAIM_GROUP - 1) / guest_const% CLAIM_GROUP)
  have hT := le_max_left (SB fn_idx% «claim_list_tail__L0») (SB fn_idx% «claim_list_tail__L1»)
  have hT' := le_max_right (SB fn_idx% «claim_list_tail__L0») (SB fn_idx% «claim_list_tail__L1»)
  unfold B1.Digest.clB B1.Digest.chB B1.Digest.chLoopB clC clS
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
  have e1 : bigsOf n = n / guest_const% CLAIM_BIG := rfl
  have e2 : groupsOf n = n % guest_const% CLAIM_BIG / guest_const% CLAIM_GROUP := rfl
  split_ifs <;> omega

open B1.Digest (bigsOf groupsOf frames lastIdx walkB walkLoopB) in
/-- **A walk's words**: its frame `F`, its records (`r ≤ MONO_REC` words a frame), its loops of frames
within `B₁`, `B₂`, `B₀` (the big frames', the groups' after them, the groups' alone) and its last
helper's within `S`. -/
theorem walkB_le (htk : ∀ f, fs (tailKey f) ≤ fs f) {F r B₁ B₂ B₀ S : ℕ} {big g0 g2 : FnId}
    {names : List FnId} (n : ℕ) (hr : r ≤ guest_const% MONO_REC) (h1 : fs big ≤ B₁) (h2 : fs g2 ≤ B₂)
    (h0 : fs g0 ≤ B₀) (hS : fs (names.getD (lastIdx n) 0) ≤ S) :
    walkB fs F r big g0 g2 names n ≤ F + guest_const% MONO_REC + 2 * B₁ + 2 * B₂ + 2 * B₀ + S +
      n * (1 + (B₁ + guest_const% CLAIM_BIG - 1) / guest_const% CLAIM_BIG +
        max ((B₂ + guest_const% CLAIM_GROUP - 1) / guest_const% CLAIM_GROUP)
          ((B₀ + guest_const% CLAIM_GROUP - 1) / guest_const% CLAIM_GROUP)) := by
  have t1 := htk big
  have t2 := htk g2
  have t0 := htk g0
  have hrec := recs_le hr n
  have m1 := frames_mul_le n B₁ B₂
  have m0 := frames_mul_le n 0 B₀
  have mx := mul_max_ge n ((B₂ + guest_const% CLAIM_GROUP - 1) / guest_const% CLAIM_GROUP)
    ((B₀ + guest_const% CLAIM_GROUP - 1) / guest_const% CLAIM_GROUP)
  have p1 : (bigsOf n - 1) * fs big ≤ bigsOf n * B₁ := Nat.mul_le_mul (Nat.sub_le _ _) h1
  have p2 : (groupsOf n - 0) * fs g2 ≤ groupsOf n * B₂ := Nat.mul_le_mul (Nat.sub_le _ _) h2
  have p0 : (groupsOf n - 1) * fs g0 ≤ groupsOf n * B₀ := Nat.mul_le_mul (Nat.sub_le _ _) h0
  unfold walkB walkLoopB
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
  split_ifs <;> omega

theorem nameSum_getD {names : List FnId} {k m : ℕ} (hk : k < m) (hl : k < names.length) :
    fs (names.getD k 0) ≤ nameSum (fun g => fs g) names m := by
  have h1 := le_nameSum (g := fun g => fs g) (names := names) (n := m) (j := k) hk
  have hg : names.getD k 0 = names[k]! := by
    rw [List.getD_eq_getElem _ _ hl, getElem!_pos names k hl]
  rw [hg]
  exact h1

theorem lastIdx_lt (n : ℕ) : B1.Digest.lastIdx n < 2 * guest_const% CLAIM_GROUP := by
  unfold B1.Digest.lastIdx
  split <;> omega

theorem ccBM_le (htk : ∀ f, fs (tailKey f) ≤ fs f) (mono : Bool) (n : ℕ) :
    B1.Digest.ccBM fs SB mono n ≤ ccC fs SB + n * ccS fs := by
  have hF := le_max_left (fs fn_idx% «child_claim_list_any») (fs fn_idx% «child_claim_list_mono»)
  have hF' := le_max_right (fs fn_idx% «child_claim_list_any») (fs fn_idx% «child_claim_list_mono»)
  have hS := le_max_left (nameSum (fun g => fs g) B1.Digest.cclNames (2 * guest_const% CLAIM_GROUP))
    (nameSum (fun g => fs g) B1.Digest.mlNames (2 * guest_const% CLAIM_GROUP))
  have hS' := le_max_right (nameSum (fun g => fs g) B1.Digest.cclNames (2 * guest_const% CLAIM_GROUP))
    (nameSum (fun g => fs g) B1.Digest.mlNames (2 * guest_const% CLAIM_GROUP))
  have hx := nameSum_getD fs (names := B1.Digest.cclNames) (lastIdx_lt n)
    ((lastIdx_lt n).trans_le (by decide))
  have hm := nameSum_getD fs (names := B1.Digest.mlNames) (lastIdx_lt n)
    ((lastIdx_lt n).trans_le (by decide))
  unfold B1.Digest.ccBM ccC ccS
  split
  · omega
  · cases mono
    · have hw := walkB_le fs htk (F := fs fn_idx% «child_claim_list_any») (r := guest_const% KECCAK_STATE)
        (big := fn_idx% «child_claim_list_any_loop1») (g0 := fn_idx% «child_claim_list_any_loop0»)
        (g2 := fn_idx% «child_claim_list_any_loop2») (names := B1.Digest.cclNames) n (by decide)
        (le_max_left _ (fs fn_idx% «child_claim_list_mono_loop1»))
        (le_max_left _ (fs fn_idx% «child_claim_list_mono_loop2»))
        (le_max_left _ (fs fn_idx% «child_claim_list_mono_loop0»)) (hx.trans hS)
      simp only [Bool.false_eq_true, ↓reduceIte, B1.Digest.anyB]
      omega
    · have hw := walkB_le fs htk (F := fs fn_idx% «child_claim_list_mono») (r := guest_const% MONO_REC)
        (big := fn_idx% «child_claim_list_mono_loop1») (g0 := fn_idx% «child_claim_list_mono_loop0»)
        (g2 := fn_idx% «child_claim_list_mono_loop2») (names := B1.Digest.mlNames) n le_rfl
        (le_max_right (fs fn_idx% «child_claim_list_any_loop1») _)
        (le_max_right (fs fn_idx% «child_claim_list_any_loop2») _)
        (le_max_right (fs fn_idx% «child_claim_list_any_loop0») _) (hm.trans hS')
      simp only [↓reduceIte, B1.Digest.monoB]
      omega

/-! ## The children's loop -/

theorem l5Chain_le (K : ℕ → ℕ) : ∀ t c, l5ChainB fs K t c ≤
    (t + 1) * fs fn_idx% «main_loop4» + fs (tailKey fn_idx% «main_loop4») + ∑ i ∈ Finset.range (t + 1), K (c + i)
  | 0, c => by simp [l5ChainB]
  | t + 1, c => by
    have ih := l5Chain_le K t (c + 1)
    rw [l5ChainB, Finset.sum_range_succ']
    have e : ∑ i ∈ Finset.range (t + 1), K (c + 1 + i) = ∑ i ∈ Finset.range (t + 1), K (c + (i + 1)) :=
      Finset.sum_congr rfl fun i _ => by rw [Nat.add_right_comm, Nat.add_assoc]
    rw [e] at ih
    have e2 : (t + 1 + 1) * fs fn_idx% «main_loop4» = fs fn_idx% «main_loop4» + (t + 1) * fs
        fn_idx% «main_loop4» := by ring
    simp only [Nat.add_zero]
    omega

theorem sum_range_getD : ∀ l : List ℕ, ∑ i ∈ Finset.range l.length, l.getD i 0 = l.sum
  | [] => rfl
  | a :: l => by
    rw [List.length_cons, Finset.sum_range_succ', List.sum_cons]
    simp only [List.getD_cons_succ, List.getD_cons_zero, sum_range_getD l]
    omega

theorem kid_counts (w : NodeWitness) (c : ℕ) : hEx w c + hEs w c =
    (w.children.map fun ch => ch.statement.claims.xmss.length +
      ch.statement.claims.sphincs.length).getD c 0 := by
  simp only [hEx, hEs, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases w.children[c]? <;> rfl

/-- **The children's loop's words**: a constant, each child's constant and `verify_sub`'s bound
`Bv c`, and a slope per child's claim. -/
theorem l5B_le (htk : ∀ f, fs (tailKey f) ≤ fs f) (Bv : ℕ → ℕ) {s : NodeStatement} {w : NodeWitness}
    (hnc : w.children.length ≠ 0) :
    l5B fs SB (fun c => B1.Digest.ccBM fs SB (hMonoX s w c) (hKid s w c).ex)
      (fun c => B1.Digest.ccBM fs SB (hMonoS s w c) (hKid s w c).es)
      Bv w ≤ l5A0 fs + w.children.length * l5A1 fs SB +
        ∑ c ∈ Finset.range w.children.length, Bv c + l5A2 fs * (End.work s w).childClaims := by
  unfold l5B
  have h := l5Chain_le fs (fun c => l5K SB (B1.Digest.ccBM fs SB (hMonoX s w c) (hKid s w c).ex)
    (B1.Digest.ccBM fs SB (hMonoS s w c) (hKid s w c).es) (Bv c)) (w.children.length - 1) 0
  rw [show w.children.length - 1 + 1 = w.children.length by omega] at h
  have hK : ∀ c, l5K SB (B1.Digest.ccBM fs SB (hMonoX s w c) (hKid s w c).ex)
      (B1.Digest.ccBM fs SB (hMonoS s w c) (hKid s w c).es) (Bv c) ≤ ((l5A1 fs SB - fs fn_idx% «main_loop4» + Bv c) + l5A2 fs * (hEx w c + hEs w c)) := by
    intro c
    have h1 := ccBM_le fs SB htk (hMonoX s w c) (hKid s w c).ex
    have h2 := ccBM_le fs SB htk (hMonoS s w c) (hKid s w c).es
    unfold l5K l5A1 l5A2
    simp only [hKid] at h1 h2 ⊢
    have e : ccS fs * (hEx w c + hEs w c) = hEx w c * ccS fs + hEs w c * ccS fs := by ring
    omega
  have hs := Finset.sum_le_sum fun c (_ : c ∈ Finset.range w.children.length) => hK c
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
    smul_eq_mul, ← Finset.mul_sum] at hs
  have hcc : ∑ c ∈ Finset.range w.children.length, (hEx w c + hEs w c) =
      (End.work s w).childClaims := by
    simp only [kid_counts]
    rw [show w.children.length = (w.children.map fun ch => ch.statement.claims.xmss.length +
      ch.statement.claims.sphincs.length).length by simp, sum_range_getD]
    simp only [End.work]
  rw [hcc] at hs
  simp only [Nat.zero_add] at h
  have hA : fs fn_idx% «main_loop4» ≤ l5A1 fs SB := by unfold l5A1; omega
  unfold l5A0
  have e : w.children.length * l5A1 fs SB =
      w.children.length * (l5A1 fs SB - fs fn_idx% «main_loop4») + w.children.length * fs
          fn_idx% «main_loop4» := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hA]
  beta_reduce at h hs ⊢
  omega

/-! ## `da_verify` at the direct witness, `aggregate_claims` -/

theorem hDvB_le {bytecode : List K} {iv : Digest256} {s : NodeStatement} {w : NodeWitness}
    (hr : NodeRelation bytecode iv s w) :
    hDvB fs SB SK w ≤ (End.work s w).rawDa * dvC fs SB + (End.work s w).rawDaRows * dvS fs SK +
      (End.work s w).rawDaPad * dvP fs SB SK := by
  obtain ⟨-, hda, -, -⟩ := hr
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

theorem aggB_le {m : ℕ} (hm : 1 ≤ m) : aggB fs SB SK m ≤ agA0 fs SB + agA1 fs SK * m := by
  unfold aggB aggKB agA0 agA1 aggSizes
  simp only [List.sum_cons, List.sum_nil]
  generalize iterK fs SK fn_idx% «aggregate_claims_loop0» = k33
  generalize iterK fs SK fn_idx% «aggregate_claims_loop1» = k34
  generalize iterK fs SK fn_idx% «aggregate_claims_loop2» = k35
  have e : (18 + (k33 + fs fn_idx% «aggregate_claims_loop0») + (k34 + fs
      fn_idx% «aggregate_claims_loop1») + (k35 + fs fn_idx% «aggregate_claims_loop2»)) * m =
      18 * m + m * k33 + m * k34 + m * k35 +
        (fs fn_idx% «aggregate_claims_loop0» + fs fn_idx% «aggregate_claims_loop1» + fs
            fn_idx% «aggregate_claims_loop2») * m := by ring
  have h := Nat.le_mul_of_pos_right (fs fn_idx% «aggregate_claims_loop0» + fs
      fn_idx% «aggregate_claims_loop1» + fs fn_idx% «aggregate_claims_loop2») hm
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
and rate. -/
def mainWords (Bvf : ℕ → ℕ → ℕ) : End.Linear where
  base := fs fn_idx% «main» + 283 + fs fn_idx% «exponent_tables» + lit% B1.expTabN + 2 * (clC fs SB + fs fn_idx% «claim_list_digest») +
    fs fn_idx% «main_loop0» + fs fn_idx% «main_loop1» +
    fs fn_idx% «main_loop2» + fs fn_idx% «main_loop3» + (l5A0 fs + fs fn_idx% «main_loop4») + (agA0 fs SB + fs
        fn_idx% «aggregate_claims») + SB fn_idx% «statement_digest» +
    fs fn_idx% «statement_digest»
  declared := clS fs SK
  coverage := B1.Digest.claimCells + 1 + iterK fs SK fn_idx% «main_loop0» + iterK fs SK fn_idx% «main_loop1»
  rawXmss := iterK fs SK fn_idx% «main_loop2»
  rawSphincs := iterK fs SK fn_idx% «main_loop3»
  rawDa := dvC fs SB + fs fn_idx% «da_verify»
  rawDaRows := dvS fs SK
  rawDaPad := dvP fs SB SK
  children := 53 + l5A1 fs SB + agA1 fs SK
  childClaims := l5A2 fs
  childShape := Bvf

theorem mSizes_sum (iv : Digest256) (s : NodeStatement) (w : NodeWitness) :
    (mSizes (hData iv s w)).sum =
      (B1.Digest.claimCells + 1) * Coverage.planSlots s w + 53 * w.children.length + 283 := by
  rw [coverage_eq]
  simp only [mSizes, MainData.T, MainData.X, MainData.Y, hData, List.sum_cons,
    List.sum_nil, List.length_append]
  ring

/-- A callee's term, taken or not, within its bound `a + x` when its frame is within `x`. -/
private theorem ite_le_add (c : Bool) {a x y : ℕ} (h : y ≤ x) : (if c = true then a + x else y) ≤ a + x := by
  split <;> omega

/-- **`main`'s callees' words**: each callee's bound and frame, the children's loop's frame
alone when there is no child. -/
theorem kidsBoundL_mKids (htk : ∀ f, fs (tailKey f) ≤ fs f) (m : MainIn) (L : Layout) (b : MainBs) :
    kidsBoundL fs (mKids m L) (mBs fs SB SK m b) ≤
      b.Bx + b.Bs + 2 * fs fn_idx% «claim_list_digest» + m.nxd * iterK fs SK fn_idx% «main_loop0» + fs
          fn_idx% «main_loop0» +
      m.nsd * iterK fs SK fn_idx% «main_loop1» + fs fn_idx% «main_loop1» + m.nrx * iterK fs SK
          fn_idx% «main_loop2» + fs fn_idx% «main_loop2» +
      m.nrs * iterK fs SK fn_idx% «main_loop3» + fs fn_idx% «main_loop3» +
      (if m.nd = 1 then b.Bd + fs fn_idx% «da_verify» else 0) +
      (if m.nc = 0 then fs fn_idx% «main_loop4» else b.B5 + fs fn_idx% «main_loop4» + b.Ba + fs
          fn_idx% «aggregate_claims») +
      SB fn_idx% «statement_digest» + fs fn_idx% «statement_digest» := by
  have t0 := htk fn_idx% «main_loop0»
  have t1 := htk fn_idx% «main_loop1»
  have t2 := htk fn_idx% «main_loop2»
  have t3 := htk fn_idx% «main_loop3»
  have t4 := htk fn_idx% «main_loop4»
  -- each loop's term, taken or not, within its bound
  have i0 := ite_le_add (c := decide ¬m.nxd = 0) (a := m.nxd * iterK fs SK fn_idx% «main_loop0») t0
  have i1 := ite_le_add (c := decide ¬m.nsd = 0) (a := m.nsd * iterK fs SK fn_idx% «main_loop1») t1
  have i2 := ite_le_add (c := decide ¬m.nrx = 0) (a := m.nrx * iterK fs SK fn_idx% «main_loop2») t2
  have i3 := ite_le_add (c := decide ¬m.nrs = 0) (a := m.nrs * iterK fs SK fn_idx% «main_loop3») t3
  unfold mKids mBs
  by_cases hnd : m.nd = 1 <;> by_cases hnc : m.nc = 0 <;>
    simp only [hnd, hnc, ↓reduceIte, List.append_nil, List.cons_append, List.nil_append,
      kidsBoundL, List.headD_cons, List.tail_cons, ne_eq, not_true_eq_false, not_false_eq_true,
      decide_false, decide_true, Bool.false_eq_true] <;>
    omega

/-- **`main`'s words on the honest run within the budget**, child `c`'s `verify_sub` within
`childBv Bvf w c`. -/
theorem Bmain_le (Bvf : ℕ → ℕ → ℕ) (htk : ∀ f, fs (tailKey f) ≤ fs f) {bytecode : List K} {iv : Digest256} {s : NodeStatement}
    {w : NodeWitness} (hr : NodeRelation bytecode iv s w) (hl : GuestLimits s w) :
    Bmain fs SB SK (childBv Bvf w) 0 iv s w ≤ (mainWords fs SB SK Bvf).eval (End.work s w) := by
  have hmsz := mSizes_sum iv s w
  have hX := clB_le fs SB SK htk s.claims.xmss.length
  have hS := clB_le fs SB SK htk s.claims.sphincs.length
  have hD := hDvB_le fs SB SK hr
  have hcov := coverage_eq (s := s) (w := w)
  simp only [List.length_append] at hcov
  have c1 : (xPlan s w).duplicates.length * iterK fs SK fn_idx% «main_loop0» ≤ Coverage.planSlots s w
      * iterK fs SK fn_idx% «main_loop0» :=
    Nat.mul_le_mul_right _ (by omega)
  have c2 : (sPlan s w).duplicates.length * iterK fs SK fn_idx% «main_loop1» ≤ Coverage.planSlots s w
      * iterK fs SK fn_idx% «main_loop1» :=
    Nat.mul_le_mul_right _ (by omega)
  have hK := kidsBoundL_mKids fs SB SK htk (hm fs 0 iv s w) (hLmain fs 0 iv s w)
    (mainBsH fs SB SK (childBv Bvf w) s w)
  have hB : Bmain fs SB SK (childBv Bvf w) 0 iv s w = fs fn_idx% «main» + (mSizes (hData iv s w)).sum +
      (fs fn_idx% «exponent_tables» + lit% B1.expTabN + kidsBoundL fs (mKids (hm fs 0 iv s w) (hLmain fs 0 iv s w))
        (mBs fs SB SK (hm fs 0 iv s w) (mainBsH fs SB SK (childBv Bvf w) s w))) := rfl
  generalize kidsBoundL fs (mKids (hm fs 0 iv s w) (hLmain fs 0 iv s w))
    (mBs fs SB SK (hm fs 0 iv s w) (mainBsH fs SB SK (childBv Bvf w) s w)) = KB at hK hB
  rw [hB, hmsz]
  have hd : (hm fs 0 iv s w).nd ≤ 1 := (hData_bounds hl fs 0).nd
  have hcl : s.claims.xmss.length + s.claims.sphincs.length ≤ (End.work s w).declared := by
    simp only [End.work]; omega
  have hcl2 := Nat.mul_le_mul_right (clS fs SK) hcl
  have hcov' : Coverage.planSlots s w = (End.work s w).coverage := rfl
  have e1 : (hm fs 0 iv s w).nxd = (xPlan s w).duplicates.length := rfl
  have e2 : (hm fs 0 iv s w).nsd = (sPlan s w).duplicates.length := rfl
  have e3 : (hm fs 0 iv s w).nrx = (End.work s w).rawXmss := rfl
  have e4 : (hm fs 0 iv s w).nrs = (End.work s w).rawSphincs := rfl
  have e6 : w.children.length = (End.work s w).children := rfl
  have e7 : (mainBsH fs SB SK (childBv Bvf w) s w).Bx = B1.Digest.clB fs SB SK s.claims.xmss.length := rfl
  have e8 : (mainBsH fs SB SK (childBv Bvf w) s w).Bs = B1.Digest.clB fs SB SK s.claims.sphincs.length :=
    rfl
  have e9 : (mainBsH fs SB SK (childBv Bvf w) s w).Bd = hDvB fs SB SK w := rfl
  have e10 : (mainBsH fs SB SK (childBv Bvf w) s w).Ba = aggB fs SB SK w.children.length := rfl
  have e11 : (mainBsH fs SB SK (childBv Bvf w) s w).B5 = l5B fs SB
      (fun c => B1.Digest.ccBM fs SB (hMonoX s w c) (hKid s w c).ex)
      (fun c => B1.Digest.ccBM fs SB (hMonoS s w c) (hKid s w c).es) (childBv Bvf w) w := rfl
  rw [e1, e2, e3, e4, e7, e8, e9, e10, e11] at hK
  rw [hcov'] at c1 c2 ⊢
  rw [e6]
  simp only [End.Linear.eval, mainWords, l5A0]
  have r1 : clS fs SK * (End.work s w).declared = (End.work s w).declared * clS fs SK := Nat.mul_comm _ _
  have r2 : (s.claims.xmss.length + s.claims.sphincs.length) * clS fs SK =
      s.claims.xmss.length * clS fs SK + s.claims.sphincs.length * clS fs SK := Nat.add_mul _ _ _
  have r3 : (B1.Digest.claimCells + 1 + iterK fs SK fn_idx% «main_loop0» + iterK fs SK fn_idx% «main_loop1») *
      (End.work s w).coverage =
      (B1.Digest.claimCells + 1) * (End.work s w).coverage +
        (End.work s w).coverage * iterK fs SK fn_idx% «main_loop0» +
        (End.work s w).coverage * iterK fs SK fn_idx% «main_loop1» := by ring
  have r4 : iterK fs SK fn_idx% «main_loop2» * (End.work s w).rawXmss = (End.work s w).rawXmss *
      iterK fs SK fn_idx% «main_loop2» :=
    Nat.mul_comm _ _
  have r5 : iterK fs SK fn_idx% «main_loop3» * (End.work s w).rawSphincs = (End.work s w).rawSphincs
      * iterK fs SK fn_idx% «main_loop3» :=
    Nat.mul_comm _ _
  have r6 : dvS fs SK * (End.work s w).rawDaRows = (End.work s w).rawDaRows * dvS fs SK :=
    Nat.mul_comm _ _
  have r6' : dvP fs SB SK * (End.work s w).rawDaPad = (End.work s w).rawDaPad * dvP fs SB SK :=
    Nat.mul_comm _ _
  have r8 : (dvC fs SB + fs fn_idx% «da_verify») * (End.work s w).rawDa =
      (End.work s w).rawDa * dvC fs SB + (End.work s w).rawDa * fs fn_idx% «da_verify» := by ring
  have erd : (End.work s w).rawDa = (hm fs 0 iv s w).nd := rfl
  have r7 : (53 + l5A1 fs SB + agA1 fs SK) * (End.work s w).children =
      53 * (End.work s w).children + (End.work s w).children * l5A1 fs SB +
        agA1 fs SK * (End.work s w).children := by ring
  by_cases hnc : w.children.length = 0
  · have hnc' : (hm fs 0 iv s w).nc = 0 := hnc
    rw [e6] at hnc
    simp only [hnc', ↓reduceIte] at hK
    rw [hnc]
    simp only [Nat.mul_zero, Nat.add_zero]
    split_ifs at hK with hnd
    · have r9 : (End.work s w).rawDa * fs fn_idx% «da_verify» = fs fn_idx% «da_verify» := by
        rw [erd, hnd, Nat.one_mul]
      omega
    · omega
  · have hnc' : ¬ (hm fs 0 iv s w).nc = 0 := hnc
    have hA := aggB_le fs SB SK (m := w.children.length) (Nat.pos_of_ne_zero hnc)
    have h5 := l5B_le fs SB htk (childBv Bvf w) (s := s) hnc
    rw [sum_childBv Bvf s w] at h5
    simp only [l5A0] at h5
    simp only [hnc', ↓reduceIte] at hK
    rw [e6] at hA h5 hK
    split_ifs at hK with hnd
    · have r9 : (End.work s w).rawDa * fs fn_idx% «da_verify» = fs fn_idx% «da_verify» := by
        rw [erd, hnd, Nat.one_mul]
      omega
    · omega
end
end LeanVM.Guest.B1.Main
