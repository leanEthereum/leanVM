/-
  LeanVM.Guest.B1.Main.MainWords

  `main`'s words on an honest run (`Bmain`) bounded by a budget linear in the work
  (`End.Linear`): its buffers and each callee's bound, every bound linear in the claims, the raw
  signatures, the raw leanPCS statements and their openings, the checked blob matrix's rows and the children.
-/

module

public import LeanVM.Guest.B1.Main.MainHonestBudgetB
public import LeanVM.Guest.B1.Main.WordsDefs
public import LeanVM.Guest.Budget.RawPcsCount
public import LeanVM.Guest.Complete
public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.GuestConst
-- Private: `guest_const%` inserts literals, so importers need not see the guest's source.
import LeanVM.Guest.Data.Consts
import LeanVM.Guest.LitRef
import LeanVM.Facts.NodeRelation
import Clean.Circuit.Explicit

/-!
# `main`'s words, linear in the work

Component bounds: `dvB_le` (`da_verify`, linear in its blobs and padded blobs), `clB_le`, `ccBM_le` (the claim lists' digests at each entry size, linear in the list's length), `l5B_le` (the children's loop, linear in the children and their claims), `l6B_le` (the children's proofs' loop, linear in the children and their `verify_sub` bounds), `sum_range_le_affine` (the raw leanPCS statements' bounds, linear in the statements and their openings; the loop's words are `Budget/RawPcsCount.lean`'s `lpB_le`). `mainWords`: the budget; `Bmain_le`: `Bmain` at `0` within it. The constants are `WordsDefs.lean`'s.
-/

namespace LeanVM.Guest.B1.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier LeanVM.Node
open LeanVM.Guest.B1 (Kid kidsBoundL)
open LeanVM.Guest.B1.Digest (ListFns listFnsAll listFns5 listFns3 listFns5_mem listFns3_mem)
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
/-- A claim list's digest's words at the entry size `W`, linear in its entries. -/
theorem clB_leOf (htk : ∀ f, fs (tailKey f) ≤ fs f) (W : ListFns) (n : ℕ) :
    B1.Digest.clB W fs SB SK n ≤ clCOf fs SB W + n * clSOf fs SK W := by
  have t0 := htk W.chainLoop0
  have t1 := htk W.chainLoop1
  have hr := recs_le (r := guest_const% KECCAK_STATE) (by decide) n
  have m := frames_mul_le n (iterK fs SK W.chainLoop0) (iterK fs SK W.chainLoop1)
  unfold B1.Digest.clB B1.Digest.chB B1.Digest.chLoopB clCOf clSOf
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
  split_ifs <;> omega

/-- **A claim list's digest's words** at a compiled entry size, within the constants of every size. -/
theorem clB_le (htk : ∀ f, fs (tailKey f) ≤ fs f) {W : ListFns} (hW : W ∈ listFnsAll) (n : ℕ) :
    B1.Digest.clB W fs SB SK n ≤ clC fs SB + n * clS fs SK :=
  (clB_leOf fs SB SK htk W n).trans
    (Nat.add_le_add (le_sizeMax (g := clCOf fs SB) hW) (Nat.mul_le_mul_left _ (le_sizeMax (g := clSOf fs SK) hW)))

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

/-- A compiled size's last digests are one a count of entries left. -/
theorem lastNames_length {W : ListFns} (hW : W ∈ listFnsAll) :
    W.childLast.length = guest_const% CLAIM_GROUP ∧ W.monoLast.length = guest_const% CLAIM_GROUP := by
  rcases ListFns.eq_of_mem hW with rfl | rfl <;> exact ⟨rfl, rfl⟩

/-- A child's claim list's digest's words at the entry size `W`, linear in its entries. -/
theorem ccBM_leOf (htk : ∀ f, fs (tailKey f) ≤ fs f) {W : ListFns} (hW : W ∈ listFnsAll) (mono : Bool) (n : ℕ) :
    B1.Digest.ccBM W fs SB mono n ≤ ccCOf fs SB W + n * ccSOf fs W := by
  obtain ⟨hlc, hlm⟩ := lastNames_length hW
  have hF := le_max_left (fs W.any) (fs W.mono)
  have hF' := le_max_right (fs W.any) (fs W.mono)
  have hS := le_max_left (nameSum (fun g => fs g) W.childLast guest_const% CLAIM_GROUP)
    (nameSum (fun g => fs g) W.monoLast guest_const% CLAIM_GROUP)
  have hS' := le_max_right (nameSum (fun g => fs g) W.childLast guest_const% CLAIM_GROUP)
    (nameSum (fun g => fs g) W.monoLast guest_const% CLAIM_GROUP)
  have hx := nameSum_getD fs (names := W.childLast) (B1.Digest.lastIdx_lt n)
    ((B1.Digest.lastIdx_lt n).trans_le (le_of_eq hlc.symm))
  have hm := nameSum_getD fs (names := W.monoLast) (B1.Digest.lastIdx_lt n)
    ((B1.Digest.lastIdx_lt n).trans_le (le_of_eq hlm.symm))
  unfold B1.Digest.ccBM ccCOf ccSOf
  split
  · omega
  · cases mono
    · have hw := walkB_le fs htk (F := fs W.any) (r := guest_const% KECCAK_STATE)
        (big := W.anyLoop0) (group := W.anyLoop1)
        (names := W.childLast) n (by decide)
        (le_max_left _ (fs W.monoLoop0))
        (le_max_left _ (fs W.monoLoop1)) (hx.trans hS)
      simp only [Bool.false_eq_true, ↓reduceIte, B1.Digest.anyB]
      omega
    · have hw := walkB_le fs htk (F := fs W.mono) (r := guest_const% MONO_REC)
        (big := W.monoLoop0) (group := W.monoLoop1)
        (names := W.monoLast) n le_rfl
        (le_max_right (fs W.anyLoop0) _)
        (le_max_right (fs W.anyLoop1) _) (hm.trans hS')
      simp only [↓reduceIte, B1.Digest.monoB]
      omega

/-- **A child's claim list's digest's words** at a compiled entry size, within the constants of every size. -/
theorem ccBM_le (htk : ∀ f, fs (tailKey f) ≤ fs f) {W : ListFns} (hW : W ∈ listFnsAll) (mono : Bool) (n : ℕ) :
    B1.Digest.ccBM W fs SB mono n ≤ ccC fs SB + n * ccS fs :=
  (ccBM_leOf fs SB htk hW mono n).trans
    (Nat.add_le_add (le_sizeMax (g := ccCOf fs SB) hW) (Nat.mul_le_mul_left _ (le_sizeMax (g := ccSOf fs) hW)))

/-! ## The children's loop -/

theorem loopChain_le (g : FnId) (K : ℕ → ℕ) : ∀ t c, loopChainB fs g K t c ≤
    (t + 1) * fs g + fs (tailKey g) + ∑ i ∈ Finset.range (t + 1), K (c + i)
  | 0, c => by simp [loopChainB]
  | t + 1, c => by
    have ih := loopChain_le g K t (c + 1)
    rw [loopChainB, Finset.sum_range_succ']
    have e : ∑ i ∈ Finset.range (t + 1), K (c + 1 + i) = ∑ i ∈ Finset.range (t + 1), K (c + (i + 1)) :=
      Finset.sum_congr rfl fun i _ => by rw [Nat.add_right_comm, Nat.add_assoc]
    rw [e] at ih
    have e2 : (t + 1 + 1) * fs g = fs g + (t + 1) * fs g := by ring
    simp only [Nat.add_zero]
    omega

theorem sum_range_getD : ∀ l : List ℕ, ∑ i ∈ Finset.range l.length, l.getD i 0 = l.sum
  | [] => rfl
  | a :: l => by
    rw [List.length_cons, Finset.sum_range_succ', List.sum_cons]
    simp only [List.getD_cons_succ, List.getD_cons_zero, sum_range_getD l]
    omega

theorem kid_counts (w : NodeWitness) (c : ℕ) : hEx w c + hEs w c + hEp w c =
    (w.children.map fun ch => ch.statement.claims.xmss.length +
      ch.statement.claims.sphincs.length + ch.statement.claims.pcs.length).getD c 0 := by
  simp only [hEx, hEs, hEp, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases w.children[c]? <;> rfl

/-- **The children's loop's words**: a constant, each child's constant and a slope per child's
claim, each of a child's three lists' digests within the lists' constant and slope on its entries. -/
theorem l5B_le {s : NodeStatement} {w : NodeWitness} (hnc : w.children.length ≠ 0) {Bxs Bss Bps : ℕ → ℕ}
    (hx : ∀ c, Bxs c ≤ ccC fs SB + hEx w c * ccS fs) (hs : ∀ c, Bss c ≤ ccC fs SB + hEs w c * ccS fs)
    (hp : ∀ c, Bps c ≤ ccC fs SB + hEp w c * ccS fs) :
    l5B fs SB Bxs Bss Bps w ≤
      l5A0 fs + w.children.length * l5A1 fs SB + l5A2 fs * (End.work s w).childClaims := by
  unfold l5B
  have h := loopChain_le fs fn_idx% «main_loop6» (fun c => l5K SB (Bxs c) (Bss c) (Bps c))
    (w.children.length - 1) 0
  rw [show w.children.length - 1 + 1 = w.children.length by omega] at h
  have hK : ∀ c, l5K SB (Bxs c) (Bss c) (Bps c) ≤
      l5A1 fs SB - fs fn_idx% «main_loop6» + l5A2 fs * (hEx w c + hEs w c + hEp w c) := by
    intro c
    have h1 := hx c
    have h2 := hs c
    have h3 := hp c
    unfold l5K l5A1 l5A2
    have e : ccS fs * (hEx w c + hEs w c + hEp w c) =
        hEx w c * ccS fs + hEs w c * ccS fs + hEp w c * ccS fs := by ring
    omega
  have hs' := Finset.sum_le_sum fun c (_ : c ∈ Finset.range w.children.length) => hK c
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, ← Finset.mul_sum] at hs'
  have hcc : ∑ c ∈ Finset.range w.children.length, (hEx w c + hEs w c + hEp w c) =
      (End.work s w).childClaims := by
    simp only [kid_counts]
    rw [show w.children.length = (w.children.map fun ch => ch.statement.claims.xmss.length +
      ch.statement.claims.sphincs.length + ch.statement.claims.pcs.length).length by simp, sum_range_getD]
    simp only [End.work]
  rw [hcc] at hs'
  simp only [Nat.zero_add] at h
  have hA : fs fn_idx% «main_loop6» ≤ l5A1 fs SB := by unfold l5A1; omega
  unfold l5A0
  have e : w.children.length * l5A1 fs SB =
      w.children.length * (l5A1 fs SB - fs fn_idx% «main_loop6») + w.children.length * fs
          fn_idx% «main_loop6» := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hA]
  omega

/-- **The children's proofs' loop's words**: its last call's phantom, each child's frame and
`verify_sub`'s bound `Bv c`. -/
theorem l6B_le (Bv : ℕ → ℕ) {w : NodeWitness} (hnc : w.children.length ≠ 0) :
    l6B fs Bv w ≤ l6A0 fs + w.children.length * fs fn_idx% «main_loop7» +
      ∑ c ∈ Finset.range w.children.length, Bv c := by
  have h := loopChain_le fs fn_idx% «main_loop7» Bv (w.children.length - 1) 0
  rw [show w.children.length - 1 + 1 = w.children.length by omega] at h
  simp only [Nat.zero_add] at h
  unfold l6B l6A0
  omega

/-! ## The raw leanPCS statements' loop -/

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
and rate, a raw leanPCS statement's `verify_lean_pcs_statement` within `pcsW` and `pcsWS` per opening. -/
def mainWords (Bvf : ℕ → ℕ → ℕ) (pcsW pcsWS : ℕ) : End.Linear where
  base := fs fn_idx% «main» + 28 + fs fn_idx% «exponent_tables» + lit% B1.expTabN +
    (2 * (clC fs SB + fs fn_idx% «claim_list_digest__L5») + (clC fs SB + fs fn_idx% «claim_list_digest__L3»)) +
    fs fn_idx% «main_loop0» + fs fn_idx% «main_loop1» + fs fn_idx% «main_loop2» + fs fn_idx% «main_loop3» +
    fs fn_idx% «main_loop4» + (lpA0 fs + fs fn_idx% «main_loop5») + (l5A0 fs + fs fn_idx% «main_loop6») +
    (l6A0 fs + fs fn_idx% «main_loop7») + (agA0 fs SB + fs fn_idx% «aggregate_claims») +
    SB fn_idx% «statement_digest» + fs fn_idx% «statement_digest»
  declared := clS fs SK
  coverage := B1.Digest.claimCells + 1 + iterK fs SK fn_idx% «main_loop0» + iterK fs SK fn_idx% «main_loop1» +
    iterK fs SK fn_idx% «main_loop2»
  rawXmss := iterK fs SK fn_idx% «main_loop3»
  rawSphincs := iterK fs SK fn_idx% «main_loop4»
  rawPcs := 1 + fs fn_idx% «main_loop5» + pcsW
  rawPcsOpenings := pcsWS
  rawDa := dvC fs SB + fs fn_idx% «da_verify»
  rawDaRows := dvS fs SK
  rawDaPad := dvP fs SB SK
  children := 53 + l5A1 fs SB + fs fn_idx% «main_loop7» + agA1 fs SK
  childClaims := l5A2 fs
  childShape := Bvf

/-- `main`'s buffers' words: a claim's cells and its coverage word per signature slot, a statement's per leanPCS
slot, `53` per child, a cell of the chain `pcs_opened` per raw leanPCS statement, and `28`: the deferred claim's
`24`, the own DA digest's `2`, the last running count's and the chain's first cell. -/
theorem mSizes_sum (iv : Digest256) (s : NodeStatement) (w : NodeWitness) :
    (mSizes (hData iv s w)).sum =
      (B1.Digest.claimCells + 1) * ((s.claims.xmss ++ (xPlan s w).duplicates).length +
          (s.claims.sphincs ++ (sPlan s w).duplicates).length) +
        (B1.Digest.pcsCells + 1) * (s.claims.pcs ++ (pPlan s w).duplicates).length +
        53 * w.children.length + w.pcsStatements.length + 28 := by
  simp only [mSizes, MainData.T, MainData.X, MainData.Y, MainData.P, hData, hRawP, List.sum_cons,
    List.sum_nil, List.length_append]
  ring

/-- `main`'s buffers' words within a signature slot's price per coverage slot. -/
theorem mSizes_sum_le (iv : Digest256) (s : NodeStatement) (w : NodeWitness) :
    (mSizes (hData iv s w)).sum ≤
      (B1.Digest.claimCells + 1) * Coverage.planSlots s w + 53 * w.children.length +
        w.pcsStatements.length + 28 := by
  rw [mSizes_sum, coverage_eq]
  generalize (s.claims.xmss ++ (xPlan s w).duplicates).length = A
  generalize (s.claims.sphincs ++ (sPlan s w).duplicates).length = B
  generalize (s.claims.pcs ++ (pPlan s w).duplicates).length = C
  have h : (B1.Digest.pcsCells + 1) * C ≤ (B1.Digest.claimCells + 1) * C := Nat.mul_le_mul_right _ (by decide)
  have e : (B1.Digest.claimCells + 1) * (A + B + C) =
      (B1.Digest.claimCells + 1) * (A + B) + (B1.Digest.claimCells + 1) * C := Nat.mul_add _ _ _
  omega

/-- A callee's term, taken or not, within its bound `a + x` when its frame is within `x`. -/
private theorem ite_le_add (c : Bool) {a x y : ℕ} (h : y ≤ x) : (if c = true then a + x else y) ≤ a + x := by
  split <;> omega

/-- A callee's term, taken when `p` fails. -/
private theorem ite_not (p : Prop) [Decidable p] (a y : ℕ) :
    (if decide (¬p) = true then a else y) = if p then y else a := by
  by_cases h : p <;> simp [h]

/-- **`main`'s callees' words**: each callee's bound and frame, the raw leanPCS statements' loop's last call's
phantom alone when there is no raw statement, the children's loops' frames alone when there is no child. -/
theorem kidsBoundL_mKids (htk : ∀ f, fs (tailKey f) ≤ fs f) (m : MainIn) (L : Layout) (b : MainBs) :
    kidsBoundL fs (mKids m L) (mBs fs SB SK m b) ≤
      b.Bx + b.Bs + b.Bp + (2 * fs fn_idx% «claim_list_digest__L5» + fs fn_idx% «claim_list_digest__L3») +
      m.nxd * iterK fs SK fn_idx% «main_loop0» + fs fn_idx% «main_loop0» +
      m.nsd * iterK fs SK fn_idx% «main_loop1» + fs fn_idx% «main_loop1» +
      m.npd * iterK fs SK fn_idx% «main_loop2» + fs fn_idx% «main_loop2» +
      m.nrx * iterK fs SK fn_idx% «main_loop3» + fs fn_idx% «main_loop3» +
      m.nrs * iterK fs SK fn_idx% «main_loop4» + fs fn_idx% «main_loop4» +
      (if m.nrp = 0 then lpA0 fs else b.Br) +
      (if m.nd = 1 then b.Bd + fs fn_idx% «da_verify» else 0) +
      (if m.nc = 0 then fs fn_idx% «main_loop6» + fs fn_idx% «main_loop7» else b.B5 + fs fn_idx% «main_loop6» +
          b.B6 + fs fn_idx% «main_loop7» + b.Ba + fs fn_idx% «aggregate_claims») +
      SB fn_idx% «statement_digest» + fs fn_idx% «statement_digest» := by
  have t0 := htk fn_idx% «main_loop0»
  have t1 := htk fn_idx% «main_loop1»
  have tp := htk fn_idx% «main_loop2»
  have t2 := htk fn_idx% «main_loop3»
  have t3 := htk fn_idx% «main_loop4»
  have t4 := htk fn_idx% «main_loop6»
  have t5 := htk fn_idx% «main_loop7»
  -- each loop's term, taken or not, within its bound
  have i0 := ite_le_add (c := decide ¬m.nxd = 0) (a := m.nxd * iterK fs SK fn_idx% «main_loop0») t0
  have i1 := ite_le_add (c := decide ¬m.nsd = 0) (a := m.nsd * iterK fs SK fn_idx% «main_loop1») t1
  have ip := ite_le_add (c := decide ¬m.npd = 0) (a := m.npd * iterK fs SK fn_idx% «main_loop2») tp
  have i2 := ite_le_add (c := decide ¬m.nrx = 0) (a := m.nrx * iterK fs SK fn_idx% «main_loop3») t2
  have i3 := ite_le_add (c := decide ¬m.nrs = 0) (a := m.nrs * iterK fs SK fn_idx% «main_loop4») t3
  have ir := ite_not (m.nrp = 0) b.Br (fs (tailKey fn_idx% «main_loop5»))
  unfold mKids mBs lpA0
  by_cases hnd : m.nd = 1 <;> by_cases hnc : m.nc = 0 <;>
    simp only [hnd, hnc, ↓reduceIte, List.append_nil, List.cons_append, List.nil_append,
      kidsBoundL, List.headD_cons, List.tail_cons, ne_eq, not_true_eq_false, not_false_eq_true,
      decide_false, decide_true, Bool.false_eq_true] <;>
    omega

/-- **`main`'s words on the honest run within the budget**, child `c`'s `verify_sub` within
`childBv Bvf w c`, raw leanPCS statement `j`'s `verify_lean_pcs_statement` within `Bw j`, itself within `pcsW` and
`pcsWS` per opening of the statement. -/
theorem Bmain_le (Bvf : ℕ → ℕ → ℕ) {Bw : ℕ → ℕ} {pcsW pcsWS : ℕ}
    (htk : ∀ f, fs (tailKey f) ≤ fs f) {bytecode : List K} {iv : Digest256} {s : NodeStatement}
    {w : NodeWitness} (hr : NodeRelation bytecode iv s w) (hl : GuestLimits s w)
    (hq : ∀ j (hj : j < w.pcsStatements.length), Bw j ≤ pcsW + pcsWS * w.pcsStatements[j].2.length) :
    Bmain fs SB SK Bw (childBv Bvf w) 0 iv s w ≤ (mainWords fs SB SK Bvf pcsW pcsWS).eval (End.work s w) := by
  have hmsz := mSizes_sum_le iv s w
  have hX := clB_le fs SB SK htk listFns5_mem s.claims.xmss.length
  have hS := clB_le fs SB SK htk listFns5_mem s.claims.sphincs.length
  have hP := clB_le fs SB SK htk listFns3_mem s.claims.pcs.length
  have hD := hDvB_le fs SB SK hr
  have hcov := coverage_eq (s := s) (w := w)
  simp only [List.length_append] at hcov
  have c1 : (xPlan s w).duplicates.length * iterK fs SK fn_idx% «main_loop0» ≤ Coverage.planSlots s w
      * iterK fs SK fn_idx% «main_loop0» :=
    Nat.mul_le_mul_right _ (by omega)
  have c2 : (sPlan s w).duplicates.length * iterK fs SK fn_idx% «main_loop1» ≤ Coverage.planSlots s w
      * iterK fs SK fn_idx% «main_loop1» :=
    Nat.mul_le_mul_right _ (by omega)
  have c3 : (pPlan s w).duplicates.length * iterK fs SK fn_idx% «main_loop2» ≤ Coverage.planSlots s w
      * iterK fs SK fn_idx% «main_loop2» :=
    Nat.mul_le_mul_right _ (by omega)
  have hK := kidsBoundL_mKids fs SB SK htk (hm fs 0 iv s w) (hLmain fs 0 iv s w)
    (mainBsH fs SB SK Bw (childBv Bvf w) s w)
  have hB : Bmain fs SB SK Bw (childBv Bvf w) 0 iv s w = fs fn_idx% «main» + (mSizes (hData iv s w)).sum +
      (fs fn_idx% «exponent_tables» + lit% B1.expTabN + kidsBoundL fs (mKids (hm fs 0 iv s w) (hLmain fs 0 iv s w))
        (mBs fs SB SK (hm fs 0 iv s w) (mainBsH fs SB SK Bw (childBv Bvf w) s w))) := rfl
  generalize kidsBoundL fs (mKids (hm fs 0 iv s w) (hLmain fs 0 iv s w))
    (mBs fs SB SK (hm fs 0 iv s w) (mainBsH fs SB SK Bw (childBv Bvf w) s w)) = KB at hK hB
  rw [hB]
  have hd : (hm fs 0 iv s w).nd ≤ 1 := (hData_bounds hl fs 0).nd
  have hcl : s.claims.xmss.length + s.claims.sphincs.length + s.claims.pcs.length ≤ (End.work s w).declared := by
    simp only [End.work]; omega
  have hcl2 := Nat.mul_le_mul_right (clS fs SK) hcl
  have hcov' : Coverage.planSlots s w = (End.work s w).coverage := rfl
  have e1 : (hm fs 0 iv s w).nxd = (xPlan s w).duplicates.length := rfl
  have e2 : (hm fs 0 iv s w).nsd = (sPlan s w).duplicates.length := rfl
  have e2p : (hm fs 0 iv s w).npd = (pPlan s w).duplicates.length := rfl
  have e3 : (hm fs 0 iv s w).nrx = (End.work s w).rawXmss := rfl
  have e4 : (hm fs 0 iv s w).nrs = (End.work s w).rawSphincs := rfl
  have e5 : (hm fs 0 iv s w).nrp = (End.work s w).rawPcs := rfl
  have e5' : w.pcsStatements.length = (End.work s w).rawPcs := rfl
  have e6 : w.children.length = (End.work s w).children := rfl
  have e7 : (mainBsH fs SB SK Bw (childBv Bvf w) s w).Bx = B1.Digest.clB listFns5 fs SB SK s.claims.xmss.length :=
    rfl
  have e8 : (mainBsH fs SB SK Bw (childBv Bvf w) s w).Bs =
      B1.Digest.clB listFns5 fs SB SK s.claims.sphincs.length := rfl
  have e8p : (mainBsH fs SB SK Bw (childBv Bvf w) s w).Bp =
      B1.Digest.clB listFns3 fs SB SK s.claims.pcs.length := rfl
  have e9 : (mainBsH fs SB SK Bw (childBv Bvf w) s w).Bd = hDvB fs SB SK w := rfl
  have e10 : (mainBsH fs SB SK Bw (childBv Bvf w) s w).Ba = aggB fs SB SK w.children.length := rfl
  have e11 : (mainBsH fs SB SK Bw (childBv Bvf w) s w).B5 = l5B fs SB
      (fun c => B1.Digest.ccBM listFns5 fs SB (hMonoX s w c) (hKid s w c).ex)
      (fun c => B1.Digest.ccBM listFns5 fs SB (hMonoS s w c) (hKid s w c).es)
      (fun c => B1.Digest.ccBM listFns3 fs SB (hMonoP s w c) (hKid s w c).ep) w := rfl
  have e12 : (mainBsH fs SB SK Bw (childBv Bvf w) s w).B6 = l6B fs (childBv Bvf w) w := rfl
  have e13 : (mainBsH fs SB SK Bw (childBv Bvf w) s w).Br =
      lpB fs Bw (End.work s w).rawPcs := rfl
  rw [e1, e2, e2p, e3, e4, e5, e7, e8, e8p, e9, e10, e11, e12, e13] at hK
  rw [hcov'] at c1 c2 c3 hmsz
  rw [e6, e5'] at hmsz
  simp only [End.Linear.eval, mainWords, l5A0, l6A0]
  have r1 : clS fs SK * (End.work s w).declared = (End.work s w).declared * clS fs SK := Nat.mul_comm _ _
  have r2 : (s.claims.xmss.length + s.claims.sphincs.length + s.claims.pcs.length) * clS fs SK =
      s.claims.xmss.length * clS fs SK + s.claims.sphincs.length * clS fs SK +
        s.claims.pcs.length * clS fs SK := by ring
  have r3 : (B1.Digest.claimCells + 1 + iterK fs SK fn_idx% «main_loop0» + iterK fs SK fn_idx% «main_loop1» +
      iterK fs SK fn_idx% «main_loop2») * (End.work s w).coverage =
      (B1.Digest.claimCells + 1) * (End.work s w).coverage +
        (End.work s w).coverage * iterK fs SK fn_idx% «main_loop0» +
        (End.work s w).coverage * iterK fs SK fn_idx% «main_loop1» +
        (End.work s w).coverage * iterK fs SK fn_idx% «main_loop2» := by ring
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
  have r7 : (53 + l5A1 fs SB + fs fn_idx% «main_loop7» + agA1 fs SK) * (End.work s w).children =
      53 * (End.work s w).children + (End.work s w).children * l5A1 fs SB +
        (End.work s w).children * fs fn_idx% «main_loop7» + agA1 fs SK * (End.work s w).children := by ring
  have r10 : (1 + fs fn_idx% «main_loop5» + pcsW) * (End.work s w).rawPcs =
      (End.work s w).rawPcs + (End.work s w).rawPcs * fs fn_idx% «main_loop5» +
        (End.work s w).rawPcs * pcsW := by ring
  -- the raw leanPCS statements' loop, entered or not
  have hRaw : (if (End.work s w).rawPcs = 0 then lpA0 fs else lpB fs Bw (End.work s w).rawPcs) ≤
      lpA0 fs + (End.work s w).rawPcs * fs fn_idx% «main_loop5» + (End.work s w).rawPcs * pcsW +
        pcsWS * (End.work s w).rawPcsOpenings := by
    split_ifs with h0
    · omega
    · have h1 := Budget.lpB_le fs Bw (n := (End.work s w).rawPcs) h0
      have h2 := sum_range_le_affine (fun p => p.2.length) pcsW pcsWS w.pcsStatements Bw hq
      have e : (w.pcsStatements.map fun p => p.2.length).sum = (End.work s w).rawPcsOpenings := rfl
      rw [e, e5'] at h2
      omega
  generalize (if (End.work s w).rawPcs = 0 then lpA0 fs else lpB fs Bw (End.work s w).rawPcs) = RB at hK hRaw
  have t4 := htk fn_idx% «main_loop6»
  have t5 := htk fn_idx% «main_loop7»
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
    have h5 := l5B_le fs SB (s := s) hnc
      (fun c => ccBM_le fs SB htk listFns5_mem (hMonoX s w c) (hKid s w c).ex)
      (fun c => ccBM_le fs SB htk listFns5_mem (hMonoS s w c) (hKid s w c).es)
      (fun c => ccBM_le fs SB htk listFns3_mem (hMonoP s w c) (hKid s w c).ep)
    have h6 := l6B_le fs (childBv Bvf w) hnc
    rw [sum_childBv Bvf s w] at h6
    simp only [l5A0, l6A0] at h5 h6
    simp only [hnc', ↓reduceIte] at hK
    rw [e6] at hA h5 h6 hK
    split_ifs at hK with hnd
    · have r9 : (End.work s w).rawDa * fs fn_idx% «da_verify» = fs fn_idx% «da_verify» := by
        rw [erd, hnd, Nat.one_mul]
      omega
    · omega
end
end LeanVM.Guest.B1.Main
