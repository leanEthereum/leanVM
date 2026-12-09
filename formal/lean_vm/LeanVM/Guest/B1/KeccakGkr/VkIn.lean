/-
  LeanVM.Guest.B1.KeccakGkr.VkIn

  `verify_keccak`'s inputs: the pack's and the slot's plain rounds, `μ(low)`, the slices.
-/

module

import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.verify_keccak
import LeanVM.Protocol.Whir.Complete.Tables
public import LeanVM.Guest.B1.KeccakGkr.VkT
public import LeanVM.Guest.B1.KeccakGkr.InterfaceP
import LeanVM.Guest.StmtsAppend
import LeanVM.Guest.B1.KeccakGkr.PackChain
import LeanVM.Guest.B1.KeccakGkr.Plain
import LeanVM.Protocol.Verifier.EqKernel
import Mathlib.Data.List.GetD
import Mathlib.Logic.Equiv.PartialEquiv

/-!
# `verify_keccak`'s inputs

* `pairsDotT_holds`, `eqtreeT_last`: the dot products of loaded words and an `eqtree`'s leaves;
* `slicesT_holds`: the 64 slices read at the cursor, stored and absorbed four to a permutation;
* `plain_call`: `keccak_plain_rounds` through its call;
* `vkInT_holds`: the section `vkInT`.
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakGkr Finset

@[expose] public section

variable {C : CallRel} {rd : Reader} {σ : Val}

/-! ## Dot products of loaded words -/

/-- **A dot product of loaded pairs**: the words at `p`, `q` the offsets give are `P k`, `Q k`. -/
theorem pairsDotT_holds {p q : V} {offs : List (ℕ × ℕ)} {b : ℕ} {P Q : ℕ → E}
    (hP : ∀ k < offs.length, ∀ v, LoadHolds rd (σ p) (offs.getD k (0, 0)).1 v → v = P k)
    (hQ : ∀ k < offs.length, ∀ v, LoadHolds rd (σ q) (offs.getD k (0, 0)).2 v → v = Q k)
    (h2 : 2 ≤ offs.length) {next : Prop} {kret : List E → Prop}
    (h : Stmt.HoldsList C rd σ (pairsDotT p q offs b) next kret) :
    σ (.n (pairsDotV b offs.length)) = ∑ k ∈ range offs.length, P k * Q k ∧ next := by
  rw [pairsDotT, holdsList_range_flatten _ _ (fun k ↦ by split <;> rfl)] at h
  obtain ⟨hall, hn⟩ := h
  have acc : ∀ k, 1 ≤ k → k < offs.length →
      σ (.n (b + 4 * k + 2)) = ∑ j ∈ range (k + 1), P j * Q j := by
    intro k
    induction k with
    | zero => intro h; omega
    | succ k ih =>
      intro _ hk
      have hb := hall (k + 1) hk
      simp only [show k + 1 ≠ 0 by omega, ↓reduceIte, Stmt.HoldsList, Stmt.Holds, Atom.Holds,
        and_true] at hb
      obtain ⟨l1, l2, m, a⟩ := hb
      rw [show b + 4 * (k + 1) + 2 = b + 4 * (k + 1) + 2 from rfl, a, m,
        hP (k + 1) hk _ l1, hQ (k + 1) hk _ l2, Finset.sum_range_succ _ (k + 1)]
      congr 1
      rcases Nat.eq_zero_or_pos k with rfl | hk0
      · have h0 := hall 0 (by omega)
        simp only [↓reduceIte, Stmt.HoldsList, Stmt.Holds, Atom.Holds, and_true] at h0
        obtain ⟨l1', l2', m'⟩ := h0
        simp only [↓reduceIte, zero_add, Finset.sum_range_one]
        rw [m', hP 0 (by omega) _ l1', hQ 0 (by omega) _ l2']
      · simp only [show ¬ (k + 1 = 1) by omega, ↓reduceIte]
        rw [show b + 4 * (k + 1) - 2 = b + 4 * k + 2 by omega]
        exact ih (by omega) (by omega)
  refine ⟨?_, hn⟩
  rw [pairsDotV, acc (offs.length - 1) (by omega) (by omega), show offs.length - 1 + 1 =
    offs.length by omega]

/-! ## Equality trees on the heap -/

/-- An `eqtree`'s last level: from the point's words `rs` at `p` (from `po`), the weights
`eqKernel rs` at `o` from `2^n - 2`. -/
theorem eqtreeT_last {p o : V} {po b n : ℕ} (hn : 1 ≤ n) {rs : List E} (hrs : rs.length = n)
    (hpt : ∀ t < n, LoadHolds rd (σ p) (po + t) (rs.getD t 0)) {next : Prop}
    {kret : List E → Prop} (h : Stmt.HoldsList C rd σ (eqtreeT p o po b n) next kret) :
    (∀ i < 2 ^ n, LoadHolds rd (σ o) (2 ^ n - 2 + i) ((eqKernel rs).getD i 0)) ∧ next := by
  obtain ⟨hA, hnx⟩ := (holdsList_atoms (eqtreeT_atoms p o po b n) next kret).1 h
  refine ⟨fun i hi ↦ ?_, hnx⟩
  have := eqtree_sound hn hA hrs hpt n hn le_rfl i hi
  rwa [show rs.take n = rs by rw [← hrs]; exact List.take_length] at this

/-! ## The slices -/

theorem absorbAll_append (s : Fs) (xs ys : List E) (t : ℕ) :
    s.absorbAll (xs ++ ys) t = (s.absorbAll xs t).absorbAll ys t := by
  simp [Fs.absorbAll, List.foldl_append]

/-- The cells of group `g`'s four reads. -/
def slGroup (b g : ℕ) : List (V × V) :=
  (List.range 4).map fun j ↦ (.n (slB b (4 * g + j) + 1), .n (slB b (4 * g + j) + 2))

theorem slGroup_cells (b g : ℕ) : pendCellsV (slGroup b g) = slCells b g := by
  simp [pendCellsV, slGroup, slCells, List.range_succ]

/-- The words of group `g`. -/
def slWords (σ : Val) (b g : ℕ) : List E := (List.range 4).map fun j ↦ σ (.n (slB b (4 * g + j)))

/-- Four reads onto an empty queue. -/
theorem group_absorb {cap : List E} {capV : List V} (hc : cap = capV.map σ) {b g : ℕ}
    (hp : ∀ j < 4, FsPackOk σ (.n (slB b (4 * g + j))) (slB b (4 * g + j) + 1) dsObserve) :
    SpOk σ ((⟨cap, []⟩ : Fs).absorbAll (slWords σ b g) dsObserve) (capV, slGroup b g) := by
  rw [absorbAll_short _ _ _ (by simp [slWords])]
  refine ⟨hc, ?_⟩
  simp only [slWords, slGroup, List.range_succ, List.range_zero, List.nil_append, List.map_cons,
    List.map_nil, List.cons_append, PendOk]
  exact ⟨fsPackT_cells (hp 0 (by omega)), fsPackT_cells (hp 1 (by omega)),
    fsPackT_cells (hp 2 (by omega)), fsPackT_cells (hp 3 (by omega)), trivial⟩

theorem absorbAll_full {s : Fs} (h : s.pend.length = 4) (x : E) (xs : List E) (t : ℕ) :
    s.absorbAll (x :: xs) t = (⟨capOf s.perm, []⟩ : Fs).absorbAll (x :: xs) t := by
  simp only [Fs.absorbAll, List.foldl_cons]
  congr 1
  simp [Fs.absorb, h, rateScalars]

theorem slWords_cons (σ : Val) (b g : ℕ) :
    slWords σ b g = σ (.n (slB b (4 * g))) :: (List.range 3).map fun j ↦ σ (.n (slB b (4 * g + 1 + j))) := by
  simp [slWords, List.range_succ, Nat.add_assoc]

theorem range_map_take (f : ℕ → E) (g : ℕ) :
    (List.range (4 * (g + 1))).map f = (List.range (4 * g)).map f ++
      (List.range 4).map fun j ↦ f (4 * g + j) := by
  rw [show 4 * (g + 1) = 4 * g + 4 by ring, List.range_add, List.map_append, List.map_map]
  rfl

/-- **The slices**. -/
theorem slicesT_holds {cur : V} {capb b : ℕ} {next : Prop} {kret : List E → Prop}
    (h : Stmt.HoldsList C rd σ (slicesT cur capb b) next kret) :
    ReadsAt rd (σ cur) ((List.range 64).map fun z ↦ σ (.n (slB b z))) ∧
      (∀ z < 64, LoadHolds rd (σ (.n (val% «verify_keccak» "slices"))) z (σ (.n (slB b z)))) ∧
      ((⟨(cap5 capb).map σ, []⟩ : Fs).absorbAll ((List.range 64).map fun z ↦ σ (.n (slB b z)))
        dsObserve).pend.length = rateScalars ∧
      capOf ((⟨(cap5 capb).map σ, []⟩ : Fs).absorbAll ((List.range 64).map fun z ↦ σ (.n (slB b z)))
        dsObserve).perm = (cap5 (slP b 16 + 8)).map σ ∧ next := by
  rw [slicesT, holdsList_append, holdsList_range_flatten _ _ (fun g ↦ by
    rw [noRetList_append, noRetList_flatten_map _ (fun j ↦ rfl)]; split <;> rfl)] at h
  obtain ⟨hg, hfin⟩ := h
  simp only [keccakA, Stmt.HoldsList, Stmt.Holds] at hfin
  obtain ⟨hkf, hn⟩ := hfin
  -- each group
  have G : ∀ g < 16, (g ≠ 0 → (Atom.keccak (slCells b (g - 1) ++ cap5 (slCap capb b (g - 1)))
        ((List.range 13).map fun k ↦ .n (slP b g + k)) false false).Holds rd σ) ∧
      ∀ j < 4, (LoadHolds rd (σ cur) (4 * g + j) (σ (.n (slB b (4 * g + j)))) ∧
        FsPackOk σ (.n (slB b (4 * g + j))) (slB b (4 * g + j) + 1) dsObserve) ∧
        LoadHolds rd (σ (.n (val% «verify_keccak» "slices"))) (4 * g + j) (σ (.n (slB b (4 * g + j)))) := by
    intro g hg16
    have hgg := hg g hg16
    rw [holdsList_append, holdsList_range_flatten _ _ (fun j ↦ rfl)] at hgg
    refine ⟨fun hg0 ↦ ?_, fun j hj ↦ ?_⟩
    · simp only [hg0, ↓reduceIte, keccakA, Stmt.HoldsList, Stmt.Holds] at hgg
      exact hgg.1
    · have hr : Stmt.HoldsList C rd σ (fsNextT cur (4 * g + j) (slB b (4 * g + j)) ⧺
          [.atom (.load (.n (slB b (4 * g + j))) (.n (val% «verify_keccak» "slices")) (4 * g + j))]) True kret := by
        split at hgg
        · exact hgg.1 j hj
        · simp only [Stmt.HoldsList] at hgg
          exact hgg.2.1 j hj
      rw [holdsList_append, holds_fsNextT] at hr
      simp only [Stmt.HoldsList, Stmt.Holds, Atom.Holds, and_true] at hr
      exact ⟨hr.1, hr.2⟩
  set f : ℕ → E := fun z ↦ σ (.n (slB b z)) with hf
  have hw : ∀ g, slWords σ b g = (List.range 4).map fun j ↦ f (4 * g + j) := fun g ↦ rfl
  -- the invariant
  have inv : ∀ g < 16, SpOk σ ((⟨(cap5 capb).map σ, []⟩ : Fs).absorbAll
      ((List.range (4 * (g + 1))).map f) dsObserve) (cap5 (slCap capb b g), slGroup b g) := by
    intro g
    induction g with
    | zero =>
      intro _
      have := group_absorb (b := b) (g := 0) (rfl : (cap5 capb).map σ = (cap5 capb).map σ)
        (fun j hj ↦ ((G 0 (by omega)).2 j hj).1.2)
      simpa [slCap, slWords, hf] using this
    | succ g ih =>
      intro hg1
      have hs := ih (by omega)
      have hlen : ((⟨(cap5 capb).map σ, []⟩ : Fs).absorbAll ((List.range (4 * (g + 1))).map f)
          dsObserve).pend.length = 4 := by
        rw [pendOk_length hs.2]; simp [slGroup]
      obtain ⟨hperm, hout⟩ := spOk_perm hs ((G (g + 1) hg1).1 (by omega)) (zs := [])
        (by simp [slGroup_cells]) (by simp [slGroup]) (by simp [slGroup])
      rw [range_map_take, absorbAll_append, ← hw, slWords_cons, absorbAll_full hlen, ← slWords_cons]
      have hcap : capOf ((⟨(cap5 capb).map σ, []⟩ : Fs).absorbAll ((List.range (4 * (g + 1))).map f)
          dsObserve).perm = (cap5 (slCap capb b (g + 1))).map σ := by
        rw [capOf_outs hout]
        simp [capOuts, cap5, slCap, List.range_succ, Nat.add_assoc]
      rw [hcap]
      exact group_absorb rfl (fun j hj ↦ ((G (g + 1) hg1).2 j hj).1.2)
  have hz : ∀ z < 64, (LoadHolds rd (σ cur) z (f z) ∧ FsPackOk σ (.n (slB b z)) (slB b z + 1)
      dsObserve) ∧ LoadHolds rd (σ (.n (val% «verify_keccak» "slices"))) z (f z) := by
    intro z hz
    have := (G (z / 4) (by omega)).2 (z % 4) (Nat.mod_lt _ (by norm_num))
    rwa [Nat.div_add_mod] at this
  have hs := inv 15 (by omega)
  simp only [show 4 * (15 + 1) = 64 from rfl] at hs
  generalize (⟨(cap5 capb).map σ, []⟩ : Fs).absorbAll (List.map f (List.range 64)) dsObserve = S
    at hs ⊢
  obtain ⟨hperm, hout⟩ := spOk_perm hs hkf (zs := []) (by simp [slGroup_cells, slCap])
    (by simp [slGroup]) (by simp [slGroup])
  refine ⟨fun z hz' ↦ ?_, fun z hz' ↦ (hz z (by simpa using hz')).2, ?_, ?_, hn⟩
  · simp only [List.length_map, List.length_range] at hz'
    simpa using (hz z hz').1.1
  · exact (pendOk_length hs.2).trans rfl
  · rw [capOf_outs hout]
    simp [capOuts, cap5, List.range_succ, Nat.add_assoc]

/-! ## Plain rounds -/

theorem plainRun_cons_snd (c0 c2 : E) (rest : List (E × E)) (v : E) (s : Fs) :
    (plainRun ((c0, c2) :: rest) v s).2.2 =
      (plainRun rest (c0 + ((s.absorb c0 dsObserve).absorb c2 dsObserve).squeeze.1 *
        ((v + c2) + ((s.absorb c0 dsObserve).absorb c2 dsObserve).squeeze.1 * c2))
        ((s.absorb c0 dsObserve).absorb c2 dsObserve).squeeze.2).2.2 := rfl

theorem squeeze_pend (s : Fs) : s.squeeze.2.pend = [] := rfl

theorem plainRun_pend (ms : List (E × E)) : ∀ (v : E) (s : Fs), ms ≠ [] →
    (plainRun ms v s).2.2.pend = [] := by
  induction ms with
  | nil => intro _ _ h; exact absurd rfl h
  | cons m ms ih =>
    intro v s _
    obtain ⟨c0, c2⟩ := m
    rw [plainRun_cons_snd]
    rcases ms with _ | ⟨m', ms'⟩
    · simp only [plainRun]
      exact squeeze_pend _
    · exact ih _ _ (by simp)

theorem plainRun_length : ∀ (ms : List (E × E)) (v : E) (s : Fs), (plainRun ms v s).1.length = ms.length
  | [], _, _ => rfl
  | m :: ms, v, s => by simp [plainRun, plainRun_length ms]

/-- The multilinear extension of `2^4` values at four coordinates. -/
theorem multilinearEval_eqAt (t p : List E) (ht : t.length = 16) (hp : p.length = 4) :
    multilinearEval t p = ∑ i ∈ range 16, eqAt p i * t.getD i 0 := by
  rw [Whir.Complete.multilinearEval_eq_sum 4 t p ht hp]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [← hp, ← Whir.Complete.getD_eqKernel p i (by rw [hp]; exact Finset.mem_range.1 hi), eqKernel_getD]
  simp only [hp, show i < 2 ^ 4 from Finset.mem_range.1 hi, ↓reduceIte]
  ring

/-- A run's result from its parts, the sponge with nothing waiting. -/
theorem run_eq {R : List E × E × Fs} {v : E} {cap : List E} (hv : R.2.1 = v)
    (hc : R.2.2.cap = cap) (hp : R.2.2.pend = []) : R = (R.1, v, ⟨cap, []⟩) := by
  obtain ⟨a, b, ⟨c', p⟩⟩ := R
  simp_all

/-- `keccak_plain_rounds__L{n}` through its call: the rounds' messages at the cursor, their
challenges at the point, the returns. -/
theorem plain_call {n : ℕ} (hn : n ∈ [4, 5]) {cap : List E} (hcap : cap.length = 5)
    {cur v pt tb : E} {rets : List E}
    (h : coreProgram.Rel rd (plainName n) (cap ++ [cur, v, pt, tb]) rets) :
    ∃ ms : List (E × E), ms.length = n ∧ ReadsAt rd cur (ms.flatMap fun c ↦ [c.1, c.2]) ∧
      ReadsAt rd pt (plainRun ms v ⟨cap, []⟩).1 ∧
      rets = (plainRun ms v ⟨cap, []⟩).2.2.cap ++
        [cur * gen ^ (2 * n), (plainRun ms v ⟨cap, []⟩).2.1] := by
  have hm := keccak_plain_rounds_holds n hn rd _ rets h
  match cap, hcap with
  | [f0, f1, f2, f3, f4], _ =>
    simp only [List.cons_append, List.nil_append, MeaningPlainRounds] at hm
    exact hm

/-- A call's seven returns from `B`: the capacity, then two words. -/
theorem rets7 {B : ℕ} {cap : List E} {x y : E}
    (h : ((List.range 7).map fun j ↦ V.n (B + j)).map σ = cap ++ [x, y]) :
    (cap5 B).map σ = cap ∧ σ (.n (B + 5)) = x ∧ σ (.n (B + 6)) = y := by
  have e : ((List.range 7).map fun j ↦ V.n (B + j)).map σ =
      (cap5 B).map σ ++ [σ (.n (B + 5)), σ (.n (B + 6))] := by
    simp [cap5, List.range_succ]
  rw [e] at h
  obtain ⟨h1, h2⟩ := List.append_inj' h rfl
  simp only [List.cons.injEq, and_true] at h2
  exact ⟨h1, h2.1, h2.2⟩

/-- The slices' words, as `slicesT` reads them. -/
def vkSlices (σ : Val) : List E :=
  (List.range 64).map fun z ↦ σ (.n (slB (val% «verify_keccak» "s43.i0:fs_cap.s0#0" + 5) z))

theorem vkSlices_length (σ : Val) : (vkSlices σ).length = 64 := by simp [vkSlices]

/-- **The inputs**: the pack's rounds on the last claim's value, `μ(low)`, the slot's rounds at
`in_point·g^τ`, the slices. -/
theorem vkInT_holds {τ : ℕ} (htg : σ (.n (val% «verify_keccak» "tau_g")) = gen ^ τ)
    {c : KeccakClaim}
    (hc : ClaimRec rd false (σ (.n (val% «verify_keccak» "claims")) * gen ^ 528) c (τ - 4))
    {next : Prop} {kret : List E → Prop}
    (h : Stmt.HoldsList (coreProgram.Rel rd) rd σ vkInT next kret) :
    ∃ (mI mS : List (E × E)) (low slot : List E), mI.length = 4 ∧ mS.length = keccakLaneBits ∧
      plainRun mI c.value ⟨(cap5 (val% «verify_keccak» "fs0@25")).map σ, []⟩ =
        (low, σ (.n (val% «verify_keccak» "low_value")), ⟨(cap5 (val% «verify_keccak» "fs0@26")).map σ, []⟩) ∧
      plainRun mS (σ (.n (val% «verify_keccak» "low_value")))
          ⟨(cap5 (val% «verify_keccak» "fs0@26")).map σ, []⟩ =
        (slot, σ (.n (val% «verify_keccak» "in_value")), ⟨(cap5 (val% «verify_keccak» "fs0@27")).map σ, []⟩) ∧
      ReadsAt rd (σ (.n (val% «verify_keccak» "cursor@25"))) (mI.flatMap fun m ↦ [m.1, m.2]) ∧
      ReadsAt rd (σ (.n (val% «verify_keccak» "cursor@25")) * gen ^ 8) (mS.flatMap fun m ↦ [m.1, m.2]) ∧
      ReadsAt rd (σ (.n (val% «verify_keccak» "cursor@25")) * gen ^ 8 * gen ^ 10) (vkSlices σ) ∧
      σ (.n (val% «verify_keccak» "cursor@27")) = σ (.n (val% «verify_keccak» "cursor@25")) * gen ^ 8 * gen ^ 10 ∧
      ReadsAt rd (σ (.n (val% «verify_keccak» "in_point"))) low ∧
      ReadsAt rd (σ (.n (val% «verify_keccak» "in_point")) * gen ^ τ) slot ∧
      σ (.n (val% «verify_keccak» "in_slot")) = σ (.n (val% «verify_keccak» "in_point")) * gen ^ τ ∧
      low.length = 4 ∧ slot.length = keccakLaneBits ∧
      σ (.n (val% «verify_keccak» "mu_at_low@16")) = multilinearEval c.mu low ∧
      (∀ z < 64, LoadHolds rd (σ (.n (val% «verify_keccak» "slices"))) z ((vkSlices σ).getD z 0)) ∧
      ((⟨(cap5 (val% «verify_keccak» "fs0@27")).map σ, []⟩ : Fs).absorbAll (vkSlices σ)
        dsObserve).pend.length = rateScalars ∧
      capOf ((⟨(cap5 (val% «verify_keccak» "fs0@27")).map σ, []⟩ : Fs).absorbAll (vkSlices σ)
        dsObserve).perm = (cap5 (val% «verify_keccak» "nxt[8]@22")).map σ ∧ next := by
  obtain ⟨hmuL, -, hval, -, hmus, -⟩ := hc
  rw [vkInT] at h
  generalize hEQ : eqtreeT (.n (val% «verify_keccak» "in_point")) (.n (val% «verify_keccak» "low_tree")) 0
    (val% «verify_keccak» "low_tree" + 1) 4 = EQ at h
  generalize hPD : pairsDotT (.n (val% «verify_keccak» "low_tree")) (.n (val% «verify_keccak» "claims"))
    (consecOffs 14 534 16) (eqtreeS (val% «verify_keccak» "low_tree" + 1) 4) = PD at h
  generalize hSL : slicesT (.n (val% «verify_keccak» "cursor@27")) (val% «verify_keccak» "s43.i0:fs_cap.s0#0")
    (val% «verify_keccak» "s43.i0:fs_cap.s0#0" + 5) = SL at h
  generalize hCP : (List.range 5).map (fun j ↦ Stmt.atom (.copy (.n ((val% «verify_keccak» "s43.i0:fs_cap.s0#0") + j))
    (.n ((val% «verify_keccak» "fs0@27") + j)))) = CP at h
  simp only [holdsList_append, Stmt.HoldsList, Stmt.Holds, Atom.Holds] at h
  obtain ⟨l1045, hcall1, -, h⟩ := h
  have hv : σ (.n (val% «verify_keccak» "s36#7")) = c.value :=
    loadHolds_unique l1045 (by simpa using (loadHolds_mul_gen_pow rd _ _ _ _).1 hval)
  -- the pack's rounds
  simp only [List.map_append, List.map_cons, List.map_nil] at hcall1
  obtain ⟨mI, hmL, hmR, hpt1, hrets1⟩ := plain_call (n := 4) (by simp) (by simp [cap5]) hcall1
  rw [hv] at hpt1 hrets1
  obtain ⟨hc26, hcur26, hlv⟩ := rets7 hrets1
  set R1 := plainRun mI c.value ⟨(cap5 (val% «verify_keccak» "fs0@25")).map σ, []⟩ with hR1
  have hR1s : R1 = (R1.1, σ (.n (val% «verify_keccak» "low_value")),
      ⟨(cap5 (val% «verify_keccak» "fs0@26")).map σ, []⟩) :=
    run_eq hlv.symm hc26.symm (plainRun_pend mI _ _ (by rintro rfl; simp at hmL))
  have hlowL : R1.1.length = 4 := by rw [hR1, plainRun_length, hmL]
  -- the low tree and `μ` at the low point
  rw [← hEQ] at h
  obtain ⟨hlt, h⟩ := eqtreeT_last (rs := R1.1) (n := 4) (by omega) hlowL (fun t ht ↦ by
    rw [List.getD_eq_getElem _ _ (by omega), zero_add]
    exact hpt1 t (by omega)) h
  rw [← hPD] at h
  obtain ⟨hmu, h⟩ := pairsDotT_holds (P := fun i ↦ (eqKernel R1.1).getD i 0)
    (Q := fun i ↦ c.mu.getD i 0) (fun k hk v hv ↦ by
      simp only [consecOffs, List.length_map, List.length_range] at hk
      simp only [consecOffs, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk,
        Option.map_some, Option.getD_some] at hv
      have := hlt k (by norm_num; omega)
      simp only [show 2 ^ 4 - 2 = 14 from rfl] at this
      exact loadHolds_unique hv (by simpa [List.getD_eq_getElem?_getD] using this))
    (fun k hk v hv ↦ by
      simp only [consecOffs, List.length_map, List.length_range] at hk
      simp only [consecOffs, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk,
        Option.map_some, Option.getD_some] at hv
      have := (loadHolds_mul_gen_pow rd _ _ _ _).1 (hmus k (by simp [pack]; omega))
      exact loadHolds_unique hv (by
        rw [List.getD_eq_getElem?_getD] at this ⊢
        simpa [show 528 + (6 + k) = 534 + k by omega] using this))
    (by simp [consecOffs]) h
  rw [show (consecOffs 14 534 16).length = 16 from rfl,
    show pairsDotV (eqtreeS (val% «verify_keccak» "low_tree" + 1) 4) 16 =
      val% «verify_keccak» "mu_at_low@16" from rfl] at hmu
  have hmle : σ (.n (val% «verify_keccak» "mu_at_low@16")) = multilinearEval c.mu R1.1 := by
    rw [hmu, multilinearEval_eqAt c.mu R1.1 (by simpa [pack] using hmuL) hlowL]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi' : i < 16 := Finset.mem_range.1 hi
    rw [eqKernel_getD]
    simp [hlowL, hi']
  -- the slot's rounds
  obtain ⟨eslot, hcall2, h⟩ := h
  simp only [List.map_append, List.map_cons, List.map_nil] at hcall2
  rw [show (val% «verify_keccak» "cursor@26") = val% «verify_keccak» "fs0@26" + 5 from rfl,
    show (val% «verify_keccak» "low_value") = val% «verify_keccak» "fs0@26" + 6 from rfl] at hcall2
  obtain ⟨mS, hsL, hsR, hpt2, hrets2⟩ := plain_call (n := 5) (by simp) (by simp [cap5]) hcall2
  rw [hlv] at hpt2 hrets2
  rw [hcur26] at hsR hrets2
  obtain ⟨hc27, hcur27, hiv⟩ := rets7 hrets2
  set R2 := plainRun mS R1.2.1 ⟨(cap5 (val% «verify_keccak» "fs0@26")).map σ, []⟩ with hR2
  have hR2s : R2 = (R2.1, σ (.n (val% «verify_keccak» "in_value")),
      ⟨(cap5 (val% «verify_keccak» "fs0@27")).map σ, []⟩) :=
    run_eq hiv.symm hc27.symm (plainRun_pend mS _ _ (by rintro rfl; simp at hsL))
  have hslotL : R2.1.length = keccakLaneBits := by rw [hR2, plainRun_length, hsL]; rfl
  -- the copies and the slices
  rw [← hCP, holdsList_map_atoms] at h
  obtain ⟨hcp, h⟩ := h
  simp only [Atom.Holds] at hcp
  rw [← hSL] at h
  obtain ⟨hrs, hst, hpl, hsc, hn⟩ := slicesT_holds h
  have hc5 : (cap5 (val% «verify_keccak» "s43.i0:fs_cap.s0#0")).map σ =
      (cap5 (val% «verify_keccak» "fs0@27")).map σ := by
    have h0 := hcp 0 (by omega)
    have h1 := hcp 1 (by omega)
    have h2 := hcp 2 (by omega)
    have h3 := hcp 3 (by omega)
    have h4 := hcp 4 (by omega)
    simp only [Nat.add_zero] at h0
    simp only [cap5, List.map_cons, List.map_nil, h0, h1, h2, h3, h4]
  rw [hc5] at hpl hsc
  have hcur : σ (.n (val% «verify_keccak» "cursor@27")) =
      σ (.n (val% «verify_keccak» "cursor@25")) * gen ^ 8 * gen ^ 10 := by
    rw [show (val% «verify_keccak» "cursor@27") = val% «verify_keccak» "fs0@27" + 5 from rfl, hcur27]
  refine ⟨mI, mS, R1.1, R2.1, hmL, hsL, hR1s, ?_, hmR, hsR, ?_, hcur, hpt1, ?_, eslot.trans
    (by rw [htg]), hlowL, hslotL, hmle, fun z hz ↦ ?_, hpl, ?_, hn⟩
  · rw [show σ (.n (val% «verify_keccak» "low_value")) = R1.2.1 from hlv]; exact hR2s
  · rw [← hcur]; exact hrs
  · rw [← htg, ← eslot]; exact hpt2
  · rw [vkSlices, List.getD_eq_getElem _ _ (by simpa using hz), List.getElem_map,
      List.getElem_range]
    exact hst z hz
  · exact hsc.trans rfl

end
end LeanVM.Guest.B1.VerifySub
