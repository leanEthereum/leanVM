/-
  Guest.Functions.KeccakGkr.VkIn

  `verify_keccak`'s inputs' opening up to the slices.
-/

module

import Guest.ValRef
import Guest.Data.ValNames.«verify_keccak»
public import Guest.Functions.KeccakGkr.VkSpec
public import Guest.Functions.KeccakGkr.KFormMath
public import Guest.Functions.KeccakGkr.FormT
public import Iop.Verifier.Tables
public import Guest.Functions.KeccakGkr.VkHead
public import Guest.Functions.KeccakGkr.VkFirst
public import Guest.Functions.KeccakGkr.VkT
import Guest.StmtsAppend

/-!
`verify_keccak`'s 64 slices: read at the cursor, stored, absorbed four to a
  permutation, then the ring map's first challenge squeezed.
-/

namespace LeanVM.Guest.Functions.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Functions
  Common.Parameters
open LeanVM.Protocol Common.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
  Common.Transcript

@[expose] public section

variable {C : CallRel} {rd : Reader} {σ : Val}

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

end
end LeanVM.Guest.Functions.VerifySub
/-!
`verify_keccak`'s openings' lane weights (`keccak_slot_lanes`) and dot products.
-/

namespace LeanVM.Guest.Functions.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Functions
  Common.Parameters
open LeanVM.Protocol Common.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakGkr Finset

@[expose] public section

variable {C : CallRel} {rd : Reader} {σ : Val}

/-- **A dot product of values with loaded words.** -/
theorem dotLoadsT_holds {xs : List ℕ} {p : V} {off b : ℕ} {P : ℕ → E}
    (hP : ∀ k < xs.length, ∀ v, LoadHolds rd (σ p) (off + k) v → v = P k)
    (h2 : 2 ≤ xs.length) {next : Prop} {kret : List E → Prop}
    (h : Stmt.HoldsList C rd σ (dotLoadsT xs p off b) next kret) :
    σ (.n (dotLoadsV b xs.length)) = ∑ k ∈ range xs.length, σ (.n (xs.getD k 0)) * P k ∧ next := by
  rw [dotLoadsT, holdsList_range_flatten _ _ (fun k ↦ by split <;> rfl)] at h
  obtain ⟨hall, hn⟩ := h
  have acc : ∀ k, 1 ≤ k → k < xs.length →
      σ (.n (b + 3 * k + 1)) = ∑ j ∈ range (k + 1), σ (.n (xs.getD j 0)) * P j := by
    intro k
    induction k with
    | zero => intro h; omega
    | succ k ih =>
      intro _ hk
      have hb := hall (k + 1) hk
      simp only [show k + 1 ≠ 0 by omega, ↓reduceIte, Stmt.HoldsList, Stmt.Holds, Atom.Holds,
        and_true] at hb
      obtain ⟨l1, m, a⟩ := hb
      rw [a, m, hP (k + 1) hk _ l1, Finset.sum_range_succ _ (k + 1)]
      congr 1
      rcases Nat.eq_zero_or_pos k with rfl | hk0
      · have h0 := hall 0 (by omega)
        simp only [↓reduceIte, Stmt.HoldsList, Stmt.Holds, Atom.Holds, and_true] at h0
        obtain ⟨l1', m'⟩ := h0
        simp only [↓reduceIte, zero_add, Finset.sum_range_one]
        have e0 := hP 0 (by omega) _ (by simpa using l1')
        rw [m', e0]
      · simp only [show ¬ (k + 1 = 1) by omega, ↓reduceIte]
        rw [show b + 3 * (k + 1) - 2 = b + 3 * k + 1 by omega]
        exact ih (by omega) (by omega)
  refine ⟨?_, hn⟩
  simp only [dotLoadsV, show ¬ (xs.length = 1) by omega, ↓reduceIte]
  rw [show b + 3 * (xs.length - 1) + 1 = b + 3 * (xs.length - 1) + 1 from rfl,
    acc (xs.length - 1) (by omega) (by omega),
    show xs.length - 1 + 1 = xs.length by omega]

/-- **An opening's lane weights** (`keccak_slot_lanes`): the slot point's six words at `slot`,
the segment coordinate at `segp`, and per lane the segments' slot weights. -/
theorem slotLanesT_holds {slot segp b first count : ℕ} (hc : count = 1 ∨ count = 2)
    (hfc : first + count ≤ 2)
    {next : Prop} {kret : List E → Prop}
    (h : Stmt.HoldsList C rd σ (slotLanesT slot segp b first count) next kret) :
    ∃ rs : List E, rs.length = 6 ∧ (∀ t (ht : t < rs.length), LoadHolds rd (σ (.n slot)) t rs[t]) ∧
      ∃ r : E, LoadHolds rd (σ (.n segp)) 0 r ∧
      (∀ lane < 25, σ (.n (slotLaneV b count lane)) =
        ∑ m ∈ range count, eqAt [r] m * eqAt rs (25 * (first + m) + lane)) ∧ next := by
  rw [slotLanesT, holdsList_append, holdsList_append] at h
  obtain ⟨⟨rs, hrsL, hrs, hent⟩, h⟩ := eqfT_holds (by omega) (by omega) (by decide) (by decide) h
  obtain ⟨⟨lr, hseg⟩, h⟩ := eqfLevel0T_holds h
  rw [holdsList_range_flatten _ _ (fun k ↦ by split <;> rfl)] at h
  obtain ⟨hall, hn⟩ := h
  refine ⟨rs, hrsL, fun t ht ↦ by simpa using hrs t ht, σ (.n (b + 129)), lr, fun lane hl ↦ ?_, hn⟩
  have hw : ∀ m < 2, σ (.n (b + 129 + 2 + m)) = eqAt [σ (.n (b + 129))] m := hseg
  rcases hc with rfl | rfl
  · have hb := hall lane hl
    simp only [↓reduceIte, Stmt.HoldsList, Stmt.Holds, Atom.Holds, and_true] at hb
    obtain ⟨e1, e2⟩ := hb
    simp only [slotLaneV, ↓reduceIte, Finset.sum_range_one, Nat.add_zero]
    rw [e2, e1, show b + 131 = b + 129 + 2 + 0 by omega, hw 0 (by omega),
      hent _ (by omega)]
  · have hb := hall lane hl
    simp only [show (2 : ℕ) ≠ 1 by decide, ↓reduceIte, Stmt.HoldsList, Stmt.Holds, Atom.Holds,
      and_true] at hb
    obtain ⟨e1, e2, e3, e4⟩ := hb
    simp only [slotLaneV, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte, Finset.sum_range_succ,
      Finset.sum_range_zero, zero_add, Nat.add_zero]
    rw [e4, e3, e1, e2, show b + 131 = b + 129 + 2 + 0 by omega,
      show b + 132 = b + 129 + 2 + 1 by omega, hw 0 (by omega), hw 1 (by omega),
      hent _ (by omega), hent _ (by omega)]

end
end LeanVM.Guest.Functions.VerifySub
/-!
`verify_keccak`'s committed outputs' opening.
-/

namespace LeanVM.Guest.Functions.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Functions
  Common.Parameters
open LeanVM.Protocol Common.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
  Common.Parameters Common.Transcript
open LeanVM.Protocol.KeccakGkr Finset

@[expose] public section

variable {rd : Reader} {σ : Val}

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

/-- Plain rounds through their call: the rounds' messages, the run, the challenges stored, the
returns. -/
theorem plain_call {n k0 : ℕ} (hk : k0 < 2) (hn : n = plainCount k0) {cap : List E}
    (hcap : cap.length = 5) {p0 p1 cur v pt tb : E} {rets : List E}
    (h : coreProgram.Rel rd (plainName k0) (cap ++ [p0, p1, cur, v, pt, tb]) rets) :
    ∃ ms : List (E × E), ms.length = n ∧ ReadsAt rd cur (ms.flatMap fun c ↦ [c.1, c.2]) ∧
      ∀ w : E, (k0 = 1 → (p0, p1) = Keccak.scalarCells w dsObserve) →
        ReadsAt rd pt (plainRun ms v (plainStart k0 cap w)).1 ∧
        rets = (plainRun ms v (plainStart k0 cap w)).2.2.cap ++
          [cur * gen ^ (2 * n), (plainRun ms v (plainStart k0 cap w)).2.1] := by
  have hm := keccak_plain_rounds_holds k0 hk rd _ rets h
  match cap, hcap with
  | [f0, f1, f2, f3, f4], _ =>
    simp only [List.cons_append, List.nil_append, MeaningPlainRounds] at hm
    obtain ⟨ms, hl, hr, hall⟩ := hm
    subst hn
    exact ⟨ms, hl, hr, fun w hw ↦ hall w hw⟩

/-- **The committed outputs' opening**. -/
theorem vkOutT_holds {τ : ℕ} (hτ1 : 9 ≤ τ) (hτ2 : τ ≤ 28) (h6 : σ (.n (val% «verify_keccak» "tau_g")) = gen ^ τ)
    (h17 : σ (.n (val% «verify_keccak» "pack_g")) = gen ^ (τ - 4)) {L : ℕ → E}
    (hL : ∀ lane < 25, ∀ v, LoadHolds rd (σ (.n (val% «verify_keccak» "lane_tree"))) (30 + lane) v → v = L lane)
    (h64 : σ (.n (val% «verify_keccak» "segment")) = σ (.n (val% «verify_keccak» "point")) * σ (.n (val% «verify_keccak» "pack_g"))) (h89 : LoadHolds rd (σ (.n (val% «verify_keccak» "segment"))) 0 (σ (.n (val% «verify_keccak» "nxt[0]@1"))))
    {next : Prop} {kret : List E → Prop}
    (h : Stmt.HoldsList (coreProgram.Rel rd) rd σ vkOutT next kret) :
    ∃ (mO : List (E × E)) (slotO : List E), mO.length = 6 ∧
      ReadsAt rd (σ (.n (val% «verify_keccak» "cursor@13"))) (mO.flatMap fun c ↦ [c.1, c.2]) ∧
      plainRun mO (σ (.n (val% «verify_keccak» "x@1")))
        ⟨[σ (.n (val% «verify_keccak» "fs0@13")), σ (.n (val% «verify_keccak» "fs1@13")), σ (.n (val% «verify_keccak» "fs2@13")), σ (.n (val% «verify_keccak» "fs3@13")), σ (.n (val% «verify_keccak» "fs4@13"))], []⟩ =
        (slotO, σ (.n (val% «verify_keccak» "out_value")),
          ⟨[σ (.n (val% «verify_keccak» "fs0@14")), σ (.n (val% «verify_keccak» "fs1@14")), σ (.n (val% «verify_keccak» "fs2@14")), σ (.n (val% «verify_keccak» "fs3@14")), σ (.n (val% «verify_keccak» "fs4@14"))], []⟩) ∧
      ReadsAt rd (σ (.n (val% «verify_keccak» "z_vals")) * gen ^ τ) slotO ∧
      σ (.n (val% «verify_keccak» "cursor@14")) = σ (.n (val% «verify_keccak» "cursor@13")) * gen ^ 12 ∧
      (LoadHolds rd (σ (.n (val% «verify_keccak» "cursor@14"))) 0 (σ (.n (val% «verify_keccak» "x@2"))) ∧ FsPackOk σ (.n (val% «verify_keccak» "x@2")) (926 + 1) dsObserve) ∧
      (∑ lane ∈ range 25, (∑ m ∈ range 1, eqAt [σ (.n (val% «verify_keccak» "nxt[0]@1"))] m * eqAt slotO (25 * (1 + m) + lane)) *
        L lane) * σ (.n (val% «verify_keccak» "x@2")) = σ (.n (val% «verify_keccak» "out_value")) ∧
      (∀ j < τ - 4, ∃ v, LoadHolds rd (σ (.n (val% «verify_keccak» "point"))) j v ∧ LoadHolds rd (σ (.n (val% «verify_keccak» "z_vals")) * gen ^ 4) j v) ∧
      next := by
  rw [vkOutT] at h
  simp only [holdsList_append, Stmt.HoldsList, Stmt.Holds, Atom.Holds, List.map_cons,
    List.map_nil] at h
  obtain ⟨e3691, z0, z1, hcall, h⟩ := h
  -- the slot's rounds
  obtain ⟨mO, hmL, hmR, hrun⟩ := plain_call (k0 := 0) (n := 6) (by omega) rfl
    (cap := [σ (.n (val% «verify_keccak» "fs0@13")), σ (.n (val% «verify_keccak» "fs1@13")), σ (.n (val% «verify_keccak» "fs2@13")), σ (.n (val% «verify_keccak» "fs3@13")), σ (.n (val% «verify_keccak» "fs4@13"))]) rfl
    (by simpa [List.range_succ, plainName] using hcall)
  obtain ⟨hpt, hrets⟩ := hrun 0 (fun h ↦ absurd h (by decide))
  simp only [plainStart, show ¬ ((0 : ℕ) = 1) by decide, ↓reduceIte] at hpt hrets
  have hpend := plainRun_pend mO (σ (.n (val% «verify_keccak» "x@1")))
    ⟨[σ (.n (val% «verify_keccak» "fs0@13")), σ (.n (val% «verify_keccak» "fs1@13")), σ (.n (val% «verify_keccak» "fs2@13")), σ (.n (val% «verify_keccak» "fs3@13")), σ (.n (val% «verify_keccak» "fs4@13"))], []⟩
    (by rintro rfl; simp at hmL)
  set R := plainRun mO (σ (.n (val% «verify_keccak» "x@1")))
    ⟨[σ (.n (val% «verify_keccak» "fs0@13")), σ (.n (val% «verify_keccak» "fs1@13")), σ (.n (val% «verify_keccak» "fs2@13")), σ (.n (val% «verify_keccak» "fs3@13")), σ (.n (val% «verify_keccak» "fs4@13"))], []⟩ with hR
  rw [show [σ (.n (val% «verify_keccak» "fs0@14")), σ (.n (val% «verify_keccak» "fs1@14")), σ (.n (val% «verify_keccak» "fs2@14")), σ (.n (val% «verify_keccak» "fs3@14")), σ (.n (val% «verify_keccak» "fs4@14")), σ (.n (val% «verify_keccak» "cursor@14")),
      σ (.n (val% «verify_keccak» "out_value"))] = [σ (.n (val% «verify_keccak» "fs0@14")), σ (.n (val% «verify_keccak» "fs1@14")), σ (.n (val% «verify_keccak» "fs2@14")), σ (.n (val% «verify_keccak» "fs3@14")), σ (.n (val% «verify_keccak» "fs4@14"))] ++
      [σ (.n (val% «verify_keccak» "cursor@14")), σ (.n (val% «verify_keccak» "out_value"))] from rfl] at hrets
  obtain ⟨hcapR, hlast⟩ := List.append_inj' hrets rfl
  simp only [List.cons.injEq, and_true] at hlast
  obtain ⟨h3699, h3700⟩ := hlast
  have hRs : R = (R.1, σ (.n (val% «verify_keccak» "out_value")),
      ⟨[σ (.n (val% «verify_keccak» "fs0@14")), σ (.n (val% «verify_keccak» "fs1@14")), σ (.n (val% «verify_keccak» "fs2@14")), σ (.n (val% «verify_keccak» "fs3@14")), σ (.n (val% «verify_keccak» "fs4@14"))], []⟩) := by
    rw [h3700, hcapR, ← hpend]
  have hslotL : R.1.length = 6 := by rw [hR, plainRun_length, hmL]
  -- the word
  obtain ⟨⟨lw, pw⟩, h⟩ := (holds_fsNextT _ _ _ _ _).1 h
  obtain ⟨e3711, h⟩ := h
  -- the slot's lane weights
  obtain ⟨rs, hrsL, hrs, r, hr, hlanes, h⟩ := slotLanesT_holds (Or.inl rfl) (by norm_num) h
  have hrs' : rs = R.1 := by
    apply List.ext_getElem (by rw [hrsL, hslotL])
    intro k h1 h2
    have := hpt k h2
    rw [e3691, h6] at hrs
    exact loadHolds_unique (hrs k h1) (by rw [e3691, h6] at this; exact this)
  have hr' : r = σ (.n (val% «verify_keccak» "nxt[0]@1")) := by
    rw [e3711, ← h64] at hr
    exact loadHolds_unique hr h89
  obtain ⟨hdot, h⟩ := dotLoadsT_holds (xs := (List.range 25).map (slotLaneV 930 1)) (P := L)
    (fun k hk v hv ↦ hL k (by simpa using hk) v hv) (by simp) h
  obtain ⟨e3969, heq, c70, e71, c72, c73, e74, -, hcall12, hn⟩ := h
  simp only [List.length_map, List.length_range] at hdot
  refine ⟨mO, R.1, hmL, hmR, hRs, by rw [← h6]; rw [e3691] at hpt; exact hpt,
    h3699.trans (by norm_num), ⟨lw, pw⟩, ?_, ?_, hn⟩
  · rw [← eq_of_add_eq_zero' heq, e3969]
    have hd : σ (.n (val% «verify_keccak» "lanes_sum@25")) = ∑ lane ∈ range 25,
        (∑ m ∈ range 1, eqAt [σ (.n (val% «verify_keccak» "nxt[0]@1"))] m * eqAt R.1 (25 * (1 + m) + lane)) * L lane := by
      rw [show (1186 : ℕ) = dotLoadsV 1113 25 from rfl, hdot]
      refine Finset.sum_congr rfl fun lane hl ↦ ?_
      rw [List.getD_eq_getElem _ _ (by simpa using hl), List.getElem_map, List.getElem_range,
        hlanes lane (Finset.mem_range.1 hl), hrs', hr']
    rw [hd]
  · have hne : 1 + σ (.n (val% «verify_keccak» "pack_g")) ≠ 0 := by rw [h17]; exact gen_pow_ne_one (by omega) (by unfold ordG; omega)
    have hc := hcall12 (by rw [e71, c70, word_one]; exact hne)
    simp only [c72, e74, c73, word_one, word_16] at hc
    exact copyLoop_sound find_copyLoop12 copyLoop_body12 rfl h17 (by unfold ordG; omega) hc

end
end LeanVM.Guest.Functions.VerifySub
/-!
The openings of `q_keccak` in `verifyKeccak`: the folded slot weights through the
  slots' lane weights.
-/

namespace LeanVM.Guest.Functions.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Verifier Iop
  Common.Parameters
open LeanVM.Protocol.KeccakGkr Finset

@[expose] public section

/-- The slot weights summed along the slot's equality weights, through the lanes. -/
theorem slotW_sum (segs w slot : List E) {first count : ℕ}
    (hc : (first = 1 ∧ count = 1) ∨ (first = 0 ∧ count = 2)) {z : ℕ} (hz : z < 64) :
    ∑ o ∈ range 64, eqAt slot o * slotW segs w first count o z =
      ∑ lane ∈ range 25, (∑ m ∈ range count, segs.getD m 0 * eqAt slot (25 * (first + m) + lane)) *
        w.getD (64 * lane + z) 0 := by
  rw [show (64 : ℕ) = 25 + (25 + 14) from rfl, Finset.sum_range_add, Finset.sum_range_add]
  rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have h1 : ∑ x ∈ range 25, eqAt slot x * slotW segs w 1 1 x z = 0 :=
      Finset.sum_eq_zero fun x hx ↦ by
        have := Finset.mem_range.1 hx
        simp [slotW, show ¬ (25 ≤ x) by omega]
    have h3 : ∑ x ∈ range 14, eqAt slot (25 + (25 + x)) * slotW segs w 1 1 (25 + (25 + x)) z = 0 :=
      Finset.sum_eq_zero fun x hx ↦ by
        simp [slotW, show ¬ (25 + (25 + x) < 50) by omega]
    rw [h1, h3, zero_add, add_zero]
    refine Finset.sum_congr rfl fun lane hl ↦ ?_
    have := Finset.mem_range.1 hl
    simp only [slotW, show 25 * 1 ≤ 25 + lane by omega, show 25 + lane < 25 * (1 + 1) by omega,
      hz, and_self, ↓reduceIte, show (25 + lane) / 25 - 1 = 0 by omega,
      show (25 + lane) % 25 = lane by omega, Finset.sum_range_one, Nat.add_zero,
      show 25 * (1 + 0) + lane = 25 + lane by omega]
    ring
  · have h3 : ∑ x ∈ range 14, eqAt slot (25 + (25 + x)) * slotW segs w 0 2 (25 + (25 + x)) z = 0 :=
      Finset.sum_eq_zero fun x hx ↦ by
        simp only [slotW]
        rw [ite_eq_right_iff.2 (fun h ↦ absurd h.2.1 (by omega)), mul_zero]
    rw [h3, add_zero, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun lane hl ↦ ?_
    have := Finset.mem_range.1 hl
    simp only [slotW, show 25 * 0 ≤ lane by omega, show lane < 25 * (0 + 2) by omega,
      show 25 * 0 ≤ 25 + lane by omega, show 25 + lane < 25 * (0 + 2) by omega,
      hz, and_self, ↓reduceIte, show lane / 25 - 0 = 0 by omega, show lane % 25 = lane by omega,
      show (25 + lane) / 25 - 0 = 1 by omega, show (25 + lane) % 25 = lane by omega,
      Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      show 25 * (0 + 0) + lane = lane by omega, show 25 * (0 + 1) + lane = 25 + lane by omega]
    ring

/-- **An opening's weight at slice `z`**. -/
theorem openWeights_getD (τ : ℕ) (c : KeccakClaim) {first count : ℕ}
    (hc : (first = 1 ∧ count = 1) ∨ (first = 0 ∧ count = 2)) (slot : List E)
    (hs : slot.length = 6) {z : ℕ} (hz : z < 64) :
    ((foldAll slot (keccakSlotWeights τ c first count)).headD []).getD z 0 =
      ∑ lane ∈ range 25, (∑ m ∈ range count, (eqKernel (c.point.drop (τ - 4))).getD m 0 *
        eqAt slot (25 * (first + m) + lane)) * c.weights.getD (64 * lane + z) 0 := by
  have hfc : first + count ≤ 2 := by omega
  obtain ⟨-, -, hf⟩ := foldAll_eq slot (keccakSlotWeights τ c first count)
    (by rw [slotWeights_length _ _ _ _ hfc, hs]; rfl)
    (fun o ho ↦ slotWeights_row_length _ _ _ _ hfc (by rwa [slotWeights_length _ _ _ _ hfc] at ho))
  rw [hf z hz, hs, show (2 : ℕ) ^ 6 = 64 from rfl]
  rw [← slotW_sum _ _ slot hc hz]
  refine Finset.sum_congr rfl fun o ho ↦ ?_
  rw [slotWeights_getD _ _ _ _ hfc (Finset.mem_range.1 ho)]

/-- The multilinear extension of `2^4` values at four coordinates. -/
theorem multilinearEval_eqAt (t p : List E) (ht : t.length = 16) (hp : p.length = 4) :
    multilinearEval t p = ∑ i ∈ range 16, eqAt p i * t.getD i 0 := by
  rw [multilinearEval_eq_sum 4 t p ht hp]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [← hp, ← getD_eqKernel p i (by rw [hp]; exact Finset.mem_range.1 hi), eqKernel_getD]
  simp only [hp, show i < 2 ^ 4 from Finset.mem_range.1 hi, ↓reduceIte]
  ring

end
end LeanVM.Guest.Functions.VerifySub
namespace LeanVM.Guest.Functions.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Functions
  Common.Parameters
open LeanVM.Protocol Common.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier Iop
  Common.Parameters Common.Transcript
open LeanVM.Protocol.KeccakGkr Finset

@[expose] public section

variable {rd : Reader} {σ : Val}

theorem word_2p39 : word 549755813888 0 = gen ^ 39 := by
  rw [show (549755813888 : ℕ) = 2 ^ 39 from rfl]; exact word_two_pow (by decide)

/-- **The inputs' opening up to the slices**. -/
theorem vkInT_holds {τ : ℕ} (h6 : σ (.n (val% «verify_keccak» "tau_g")) = gen ^ τ)
    {c : KeccakClaim} (hc : ClaimRec rd ((0 : ℕ) = 1) (σ (.n (val% «verify_keccak» "claims")) * gen ^ (22 * 12)) c (τ - 3))
    (hw : FsPackOk σ (.n (val% «verify_keccak» "x@2")) (926 + 1) dsObserve)
    {next : Prop} {kret : List E → Prop}
    (h : Stmt.HoldsList (coreProgram.Rel rd) rd σ vkInT next kret) :
    ∃ (mI mS : List (E × E)) (low slotI : List E), mI.length = 4 ∧
      ReadsAt rd (σ (.n (val% «verify_keccak» "cursor@14")) * gen) (mI.flatMap fun c ↦ [c.1, c.2]) ∧
      plainRun mI c.value
        ((⟨[σ (.n (val% «verify_keccak» "fs0@14")), σ (.n (val% «verify_keccak» "fs1@14")), σ (.n (val% «verify_keccak» "fs2@14")), σ (.n (val% «verify_keccak» "fs3@14")), σ (.n (val% «verify_keccak» "fs4@14"))], []⟩ : Fs).absorb
          (σ (.n (val% «verify_keccak» "x@2"))) dsObserve) =
        (low, σ (.n (val% «verify_keccak» "low_value")), ⟨[σ (.n (val% «verify_keccak» "fs0@15")), σ (.n (val% «verify_keccak» "fs1@15")), σ (.n (val% «verify_keccak» "fs2@15")), σ (.n (val% «verify_keccak» "fs3@15")), σ (.n (val% «verify_keccak» "fs4@15"))], []⟩) ∧
      ReadsAt rd (σ (.n (val% «verify_keccak» "z_vals")) * gen ^ 39) low ∧ σ (.n (val% «verify_keccak» "cursor@15")) = σ (.n (val% «verify_keccak» "cursor@14")) * gen * gen ^ 8 ∧
      σ (.n (val% «verify_keccak» "mu_at_low@16")) = multilinearEval c.mu low ∧
      mS.length = 6 ∧ ReadsAt rd (σ (.n (val% «verify_keccak» "cursor@15"))) (mS.flatMap fun c ↦ [c.1, c.2]) ∧
      plainRun mS (σ (.n (val% «verify_keccak» "low_value")))
        ⟨[σ (.n (val% «verify_keccak» "fs0@15")), σ (.n (val% «verify_keccak» "fs1@15")), σ (.n (val% «verify_keccak» "fs2@15")), σ (.n (val% «verify_keccak» "fs3@15")), σ (.n (val% «verify_keccak» "fs4@15"))], []⟩ =
        (slotI, σ (.n (val% «verify_keccak» "in_value")),
          ⟨[σ (.n (val% «verify_keccak» "fs0@16")), σ (.n (val% «verify_keccak» "fs1@16")), σ (.n (val% «verify_keccak» "fs2@16")), σ (.n (val% «verify_keccak» "fs3@16")), σ (.n (val% «verify_keccak» "fs4@16"))], []⟩) ∧
      ReadsAt rd (σ (.n (val% «verify_keccak» "in_slot"))) slotI ∧ σ (.n (val% «verify_keccak» "in_slot")) = σ (.n (val% «verify_keccak» "z_vals")) * gen ^ 39 * gen ^ τ ∧
      σ (.n (val% «verify_keccak» "cursor@16")) = σ (.n (val% «verify_keccak» "cursor@15")) * gen ^ 12 ∧
      ReadsAt rd (σ (.n (val% «verify_keccak» "cursor@16"))) ((List.range 64).map fun z ↦ σ (.n (slB 1340 z))) ∧
      (∀ z < 64, LoadHolds rd (σ (.n (val% «verify_keccak» "slices"))) z (σ (.n (slB 1340 z)))) ∧
      ((⟨[σ (.n (val% «verify_keccak» "fs0@16")), σ (.n (val% «verify_keccak» "fs1@16")), σ (.n (val% «verify_keccak» "fs2@16")), σ (.n (val% «verify_keccak» "fs3@16")), σ (.n (val% «verify_keccak» "fs4@16"))], []⟩ : Fs).absorbAll
        ((List.range 64).map fun z ↦ σ (.n (slB 1340 z))) dsObserve).pend.length = rateScalars ∧
      capOf ((⟨[σ (.n (val% «verify_keccak» "fs0@16")), σ (.n (val% «verify_keccak» "fs1@16")), σ (.n (val% «verify_keccak» "fs2@16")), σ (.n (val% «verify_keccak» "fs3@16")), σ (.n (val% «verify_keccak» "fs4@16"))], []⟩ : Fs).absorbAll
        ((List.range 64).map fun z ↦ σ (.n (slB 1340 z))) dsObserve).perm =
        [σ (.n (val% «verify_keccak» "nxt[8]@22")), σ (.n (val% «verify_keccak» "nxt[9]@22")), σ (.n (val% «verify_keccak» "nxt[10]@22")), σ (.n (val% «verify_keccak» "nxt[11]@22")), σ (.n (val% «verify_keccak» "nxt[12]@22"))] ∧
      σ (.n (val% «verify_keccak» "fs0@15~11")) = σ (.n (val% «verify_keccak» "z_vals")) * gen ^ 39 ∧ next := by
  obtain ⟨hmuL, hptL, hval, -, hmus, -⟩ := hc
  rw [vkInT] at h
  generalize hEQ : eqtreeT (.n (val% «verify_keccak» "z_vals")) (.n (val% «verify_keccak» "low_tree")) 39 1206 4 = EQ at h
  generalize hPD : pairsDotT (.n (val% «verify_keccak» "low_tree")) (.n (val% «verify_keccak» "claims")) (consecOffs 14 270 16) 1260 = PD at h
  generalize hSL : slicesT (.n (val% «verify_keccak» "cursor@16")) 1335 1340 = SL at h
  generalize hCP : (List.range 5).map (fun j ↦ Stmt.atom (.copy (.n ((val% «verify_keccak» "sp[0]@2") + j)) (.n ((val% «verify_keccak» "fs0@16") + j)))) = CP at h
  simp only [holdsList_append, Stmt.HoldsList, Stmt.Holds, Atom.Holds, List.map_cons,
    List.map_nil] at h
  obtain ⟨e75, e76, l77, e78, e79, hcall1, -, h⟩ := h
  -- the pack's rounds
  obtain ⟨mI, hmL, hmR, hrun⟩ := plain_call (k0 := 1) (n := 4) (by omega) rfl
    (cap := [σ (.n (val% «verify_keccak» "fs0@14")), σ (.n (val% «verify_keccak» "fs1@14")), σ (.n (val% «verify_keccak» "fs2@14")), σ (.n (val% «verify_keccak» "fs3@14")), σ (.n (val% «verify_keccak» "fs4@14"))]) rfl
    (by simpa [List.range_succ, plainName] using hcall1)
  obtain ⟨hpt1, hrets1⟩ := hrun (σ (.n (val% «verify_keccak» "x@2"))) (fun _ ↦ fsPackT_cells hw)
  simp only [plainStart, ↓reduceIte] at hpt1 hrets1
  have hval' : σ (.n (val% «verify_keccak» "fs0@15~9")) = c.value := by
    have := (loadHolds_mul_gen_pow rd _ _ _ _).1 hval
    exact loadHolds_unique l77 (by simpa using this)
  rw [hval'] at hpt1 hrets1
  have hpend1 := plainRun_pend mI c.value
    ⟨[σ (.n (val% «verify_keccak» "fs0@14")), σ (.n (val% «verify_keccak» "fs1@14")), σ (.n (val% «verify_keccak» "fs2@14")), σ (.n (val% «verify_keccak» "fs3@14")), σ (.n (val% «verify_keccak» "fs4@14"))], [(σ (.n (val% «verify_keccak» "x@2")), dsObserve)]⟩
    (by rintro rfl; simp at hmL)
  set R1 := plainRun mI c.value
    ⟨[σ (.n (val% «verify_keccak» "fs0@14")), σ (.n (val% «verify_keccak» "fs1@14")), σ (.n (val% «verify_keccak» "fs2@14")), σ (.n (val% «verify_keccak» "fs3@14")), σ (.n (val% «verify_keccak» "fs4@14"))], [(σ (.n (val% «verify_keccak» "x@2")), dsObserve)]⟩
    with hR1
  rw [show [σ (.n (val% «verify_keccak» "fs0@15")), σ (.n (val% «verify_keccak» "fs1@15")), σ (.n (val% «verify_keccak» "fs2@15")), σ (.n (val% «verify_keccak» "fs3@15")), σ (.n (val% «verify_keccak» "fs4@15")), σ (.n (val% «verify_keccak» "cursor@15")),
      σ (.n (val% «verify_keccak» "low_value"))] = [σ (.n (val% «verify_keccak» "fs0@15")), σ (.n (val% «verify_keccak» "fs1@15")), σ (.n (val% «verify_keccak» "fs2@15")), σ (.n (val% «verify_keccak» "fs3@15")), σ (.n (val% «verify_keccak» "fs4@15"))] ++
      [σ (.n (val% «verify_keccak» "cursor@15")), σ (.n (val% «verify_keccak» "low_value"))] from rfl] at hrets1
  obtain ⟨hcap1, hlast1⟩ := List.append_inj' hrets1 rfl
  simp only [List.cons.injEq, and_true] at hlast1
  obtain ⟨h3985, h3986⟩ := hlast1
  have hR1s : R1 = (R1.1, σ (.n (val% «verify_keccak» "low_value")),
      ⟨[σ (.n (val% «verify_keccak» "fs0@15")), σ (.n (val% «verify_keccak» "fs1@15")), σ (.n (val% «verify_keccak» "fs2@15")), σ (.n (val% «verify_keccak» "fs3@15")), σ (.n (val% «verify_keccak» "fs4@15"))], []⟩) := by
    rw [h3986, hcap1, ← hpend1]
  have hlowL : R1.1.length = 4 := by rw [hR1, plainRun_length, hmL]
  have h3979 : σ (.n (val% «verify_keccak» "fs0@15~11")) = σ (.n (val% «verify_keccak» "z_vals")) * gen ^ 39 := by rw [e79, e78, word_2p39]
  -- the low tree and μ at the low point
  rw [← hEQ] at h
  obtain ⟨hlt, h⟩ := eqtreeT_last (rs := R1.1) (n := 4) (by omega) hlowL (fun t ht ↦ by
    have := hpt1 t (by omega)
    rw [h3979, loadHolds_mul_gen_pow] at this
    rw [List.getD_eq_getElem _ _ (by omega)]
    exact this) h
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
        simpa [show 22 * 12 + (6 + k) = 270 + k by omega] using this))
    (by simp [consecOffs]) h
  simp only [consecOffs, List.length_map, List.length_range, pairsDotV] at hmu
  have hmle : σ (.n (val% «verify_keccak» "mu_at_low@16")) = multilinearEval c.mu R1.1 := by
    rw [show (1322 : ℕ) = 1260 + 4 * (16 - 1) + 2 from rfl, hmu,
      multilinearEval_eqAt c.mu R1.1 (by simpa [pack] using hmuL) hlowL]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi' : i < 16 := Finset.mem_range.1 hi
    rw [eqKernel_getD]
    simp [hlowL, hi']
  -- the slot's rounds
  obtain ⟨e5, e6, e7, -, -, hcall2, h⟩ := h
  obtain ⟨mS, hsL, hsR, hrun2⟩ := plain_call (k0 := 0) (n := 6) (by omega) rfl
    (cap := [σ (.n (val% «verify_keccak» "fs0@15")), σ (.n (val% «verify_keccak» "fs1@15")), σ (.n (val% «verify_keccak» "fs2@15")), σ (.n (val% «verify_keccak» "fs3@15")), σ (.n (val% «verify_keccak» "fs4@15"))]) rfl
    (by simpa [List.range_succ, plainName] using hcall2)
  obtain ⟨hpt2, hrets2⟩ := hrun2 0 (fun h ↦ absurd h (by decide))
  simp only [plainStart, show ¬ ((0 : ℕ) = 1) by decide, ↓reduceIte] at hpt2 hrets2
  have hpend2 := plainRun_pend mS (σ (.n (val% «verify_keccak» "low_value")))
    ⟨[σ (.n (val% «verify_keccak» "fs0@15")), σ (.n (val% «verify_keccak» "fs1@15")), σ (.n (val% «verify_keccak» "fs2@15")), σ (.n (val% «verify_keccak» "fs3@15")), σ (.n (val% «verify_keccak» "fs4@15"))], []⟩
    (by rintro rfl; simp at hsL)
  set R2 := plainRun mS (σ (.n (val% «verify_keccak» "low_value")))
    ⟨[σ (.n (val% «verify_keccak» "fs0@15")), σ (.n (val% «verify_keccak» "fs1@15")), σ (.n (val% «verify_keccak» "fs2@15")), σ (.n (val% «verify_keccak» "fs3@15")), σ (.n (val% «verify_keccak» "fs4@15"))], []⟩ with hR2
  rw [show [σ (.n (val% «verify_keccak» "fs0@16")), σ (.n (val% «verify_keccak» "fs1@16")), σ (.n (val% «verify_keccak» "fs2@16")), σ (.n (val% «verify_keccak» "fs3@16")), σ (.n (val% «verify_keccak» "fs4@16")), σ (.n (val% «verify_keccak» "cursor@16")),
      σ (.n (val% «verify_keccak» "in_value"))] = [σ (.n (val% «verify_keccak» "fs0@16")), σ (.n (val% «verify_keccak» "fs1@16")), σ (.n (val% «verify_keccak» "fs2@16")), σ (.n (val% «verify_keccak» "fs3@16")), σ (.n (val% «verify_keccak» "fs4@16"))] ++
      [σ (.n (val% «verify_keccak» "cursor@16")), σ (.n (val% «verify_keccak» "in_value"))] from rfl] at hrets2
  obtain ⟨hcap2, hlast2⟩ := List.append_inj' hrets2 rfl
  simp only [List.cons.injEq, and_true] at hlast2
  obtain ⟨h4115, h4116⟩ := hlast2
  have hR2s : R2 = (R2.1, σ (.n (val% «verify_keccak» "in_value")),
      ⟨[σ (.n (val% «verify_keccak» "fs0@16")), σ (.n (val% «verify_keccak» "fs1@16")), σ (.n (val% «verify_keccak» "fs2@16")), σ (.n (val% «verify_keccak» "fs3@16")), σ (.n (val% «verify_keccak» "fs4@16"))], []⟩) := by
    rw [h4116, hcap2, ← hpend2]
  -- the copies and the slices
  rw [← hCP, holdsList_map_atoms] at h
  obtain ⟨hcp, h⟩ := h
  simp only [Atom.Holds] at hcp
  rw [← hSL] at h
  obtain ⟨hrs, hst, hpl, hsc, hn⟩ := slicesT_holds h
  have hc5 : (cap5 1335).map σ = [σ (.n (val% «verify_keccak» "fs0@16")), σ (.n (val% «verify_keccak» "fs1@16")), σ (.n (val% «verify_keccak» "fs2@16")), σ (.n (val% «verify_keccak» "fs3@16")), σ (.n (val% «verify_keccak» "fs4@16"))] := by
    simp only [cap5, List.map_cons, List.map_nil]
    rw [hcp 0 (by omega), hcp 1 (by omega), hcp 2 (by omega), hcp 3 (by omega), hcp 4 (by omega)]
  rw [hc5] at hpl hsc
  refine ⟨mI, mS, R1.1, R2.1, hmL, ?_, ?_, ?_, ?_, hmle, hsL, ?_, hR2s, hpt2, ?_, h4115.trans
    (by norm_num), hrs, hst, hpl, by simpa [cap5, slP] using hsc, h3979, hn⟩
  · rw [e76, e75, word_gen] at hmR; exact hmR
  · rw [show (⟨[σ (.n (val% «verify_keccak» "fs0@14")), σ (.n (val% «verify_keccak» "fs1@14")), σ (.n (val% «verify_keccak» "fs2@14")), σ (.n (val% «verify_keccak» "fs3@14")), σ (.n (val% «verify_keccak» "fs4@14"))], []⟩ : Fs).absorb
      (σ (.n (val% «verify_keccak» "x@2"))) dsObserve = ⟨[σ (.n (val% «verify_keccak» "fs0@14")), σ (.n (val% «verify_keccak» "fs1@14")), σ (.n (val% «verify_keccak» "fs2@14")), σ (.n (val% «verify_keccak» "fs3@14")), σ (.n (val% «verify_keccak» "fs4@14"))],
        [(σ (.n (val% «verify_keccak» "x@2")), dsObserve)]⟩ from rfl]
    exact hR1s
  · rw [← h3979]; exact hpt1
  · rw [h3985, e76, e75, word_gen]
  · exact hsR
  · rw [e7, e6, e5, word_2p39, h6]

end
end LeanVM.Guest.Functions.VerifySub
