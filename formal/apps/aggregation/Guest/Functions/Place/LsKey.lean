/-
  Guest.Functions.Place.LsKey

  `level_residual_slow` placed at every entry of `lrsTable`, its sum's buffer honest.
-/

module

public import Guest.Functions.Place.LsLoops
public import Guest.Functions.Place.LrProof
import Guest.StmtsAppend

/-!
# `level_residual_slow`, placed

`level_residual_slow` at `fp` allocates nothing: at a zero flag it returns it (`lrs_relAtIn0`), else it calls its sum
at `fp + fs name` (`lrs_relAtIn1`). The sum is `level_residual`'s body (`resBody true`, `res_key`): one buffer of
states `(acc, pw)` from `(0, λ²)` (`resW`), its loops placed after it (`lrsLoop1_complete`, `lrsLoop2_complete`).

* `lsKey`: at a flag `z ∈ {0, 1}`, the helper by its frame, its sum's frame and buffer (`lsLb`) and the loops'
  trees, on every memory holding the buffer and the caller's words.
-/

namespace LeanVM.Guest.Functions

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
  Common.Parameters
open LeanVM.Guest.Functions.Main (Layout MemL RegionL)
open LeanVM.Guest.Functions.Whir
open Common.Parameters
open Common.Parameters (gen)

@[expose] public section

/-! ## The helper, placed -/

/-- `level_residual_slow`'s body before its `ret`. -/
theorem lrsBody_split (sum : FnId) :
    lrsBody sum = [.ite (.n 4) [.atom (.copy (.n 7) (.n 4))]
      [.call sum [.n 0, .n 1, .n 2, .n 3, .n 5, .n 6] [.n 7]], .atom (.copy (.n 8) (.n 7))] ⧺ [.ret [.n 8]] := rfl

/-- **`level_residual_slow` at a zero flag, placed** at `fp`: its frame alone. -/
theorem lrs_relAtIn0 {name sum : FnId} (hl : FnIs name (osParams 7) (lrsBody sum))
    (fs : FnId → ℕ) (cert : FnId → V → ℕ) {rd : Reader} {R : ℕ → Prop} {fp : ℕ} {P F T lam gb gr : E} :
    RelAtIn coreProgram fs cert rd R (fun _ ↦ False) fp (fs name) name [P, F, T, lam, 0, gb, gr] [0] := by
  obtain ⟨fn, hf, hps, hb⟩ := hl
  set σ := lrVal [P, F, T, lam, 0, gb, gr, 0, 0] with hσ
  have h4 : σ (.n 4) = 0 := rfl
  set es : List Ev := [.inK (.n 4), .atom (.copy (.n 7) (.n 4)), .atom (.copy (.n 8) (.n 7))] with hes
  have hw : walk σ fn.body = .ret es [.n 8] := by
    rw [hb]
    simp [lrsBody, walk, walk1, Out.seq, Out.pre, h4, hes]
  have hal : allocs σ es = [] := rfl
  have h := relAtIn_of_walk (P := coreProgram) (fs := fs) (cert := cert) (σ := σ) (rd := rd)
    coreProgram_wf (R := R) (D := fun _ ↦ False) (Dk := fun _ ↦ False) (fp := fp) (N := 0)
    (args := [P, F, T, lam, 0, gb, gr]) (rets := [0])
    hf (Or.inl (lr_notLoop hf (by simp) (hb.trans (lrsBody_split sum)))) (by rw [hps]; rfl) hw rfl
    (fun e he ↦ ?_) (by rw [hal]; rfl) (fun q hq ↦ by simp [hes, addrs, Ev.addr?] at hq)
    (by rw [show calls es = [] from rfl]; exact lr_kidsFromIn_nil)
    (fun A hA ↦ by simp [hes, loadAddrs, Ev.loadAddr?] at hA) (fun _ h ↦ h.elim)
  · rwa [hal, List.sum_nil, Nat.add_zero, Nat.add_zero] at h
  · simp only [hes, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · show IsInK (σ (.n 4)); rw [h4, ← ofK_zero]; exact ofK_isInK 0
    · rfl
    · rfl

/-- **`level_residual_slow` at the flag `1`, placed** at `fp`: its frame, then its sum's tree of `m`
words at `fp + fs name`. -/
theorem lrs_relAtIn1 {name sum : FnId} (hl : FnIs name (osParams 7) (lrsBody sum))
    (fs : FnId → ℕ) (cert : FnId → V → ℕ) {rd : Reader} {R Rk : ℕ → Prop} {fp m : ℕ}
    {P F T lam gb gr r : E}
    (hS : RelAtIn coreProgram fs cert rd Rk (fun _ ↦ False) (fp + fs name) m sum [P, F, T, lam, gb, gr] [r])
    (hRk : ∀ i, Rk i → R i) :
    RelAtIn coreProgram fs cert rd R (fun _ ↦ False) fp (fs name + m) name [P, F, T, lam, 1, gb, gr] [r] := by
  obtain ⟨fn, hf, hps, hb⟩ := hl
  set σ := lrVal [P, F, T, lam, 1, gb, gr, r, r] with hσ
  have h4 : σ (.n 4) = 1 := rfl
  set es : List Ev := [.inK (.n 4), .call sum [.n 0, .n 1, .n 2, .n 3, .n 5, .n 6] [.n 7],
    .atom (.copy (.n 8) (.n 7))] with hes
  have hw : walk σ fn.body = .ret es [.n 8] := by
    rw [hb]
    simp [lrsBody, walk, walk1, Out.seq, Out.pre, h4, hes]
  have hal : allocs σ es = [] := rfl
  have h := relAtIn_of_walk (P := coreProgram) (fs := fs) (cert := cert) (σ := σ) (rd := rd)
    coreProgram_wf (R := R) (D := fun _ ↦ False) (Dk := fun _ ↦ False) (fp := fp) (N := m + 0)
    (args := [P, F, T, lam, 1, gb, gr]) (rets := [r])
    hf (Or.inl (lr_notLoop hf (by simp) (hb.trans (lrsBody_split sum)))) (by rw [hps]; rfl) hw rfl
    (fun e he ↦ ?_) (by rw [hal]; rfl) (fun q hq ↦ by simp [hes, addrs, Ev.addr?] at hq) ?_
    (fun A hA ↦ by simp [hes, loadAddrs, Ev.loadAddr?] at hA) (fun _ h ↦ h.elim)
  · rwa [hal, List.sum_nil, Nat.add_zero, Nat.add_zero] at h
  · simp only [hes, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · show IsInK (σ (.n 4)); rw [h4, ← pow_zero gen]; exact gen_pow_isInK 0
    · trivial
    · rfl
  · rw [show calls es = [⟨sum, [.n 0, .n 1, .n 2, .n 3, .n 5, .n 6], [.n 7], true⟩] from rfl, hal]
    refine ⟨m, 0, Rk, fun _ ↦ False, rfl, fun i hi ↦ Or.inl (Or.inl (hRk i hi)), ?_, ?_⟩
    · simp only [↓reduceIte, List.sum_nil, Nat.add_zero]
      exact hS
    · exact lr_kidsFromIn_nil

/-! ## The key -/

/-- The sum's buffer at the flag `z`: none at `0`, else its states (`resW`) after the helper's and the sum's
frames. -/
def lsLb (fs : FnId → ℕ) (name sum : FnId) (F : E × E → E → E × E) (lam : E) (p : ℕ → E) (Q : ℕ) (z : E)
    (fp : ℕ) : Layout :=
  if z = 0 then [] else resLb fs sum F (0, lam * lam) p Q (fp + fs name)

/-- The words of `level_residual_slow`'s tree beyond the loops': its frame, and at a nonzero flag its sum's frame
and buffer. -/
def lsN (fs : FnId → ℕ) (name sum : FnId) (Q : ℕ) (z : E) : ℕ :=
  if z = 0 then fs name else fs name + (fs sum + (resSizes Q).sum)

theorem lsLb_within (fs : FnId → ℕ) (name sum : FnId) (F : E × E → E → E × E) (lam : E) (p : ℕ → E)
    (Q : ℕ) (z : E) (fp : ℕ) : Within (lsLb fs name sum F lam p Q z fp) fp (lsN fs name sum Q z) := by
  unfold lsLb lsN
  split
  · intro q hq; simp at hq
  · intro e he
    simp only [resLb, List.mem_singleton] at he
    subst he
    simp only [resW_length, resSizes, List.sum_cons, List.sum_nil]
    omega

theorem lsLb_disj (fs : FnId → ℕ) (name sum : FnId) (F : E × E → E → E × E) (lam : E) (p : ℕ → E)
    (Q : ℕ) (z : E) (fp : ℕ) : DisjL (lsLb fs name sum F lam p Q z fp) := by
  unfold lsLb
  split
  · exact .nil
  · simp [resLb, DisjL]

/-- Every entry of `lrsTable` reads few challenges, by the kernel. -/
theorem lrsTable_small : ∀ e ∈ lrsTable, e.2.1 + e.2.2.1 ≤ 2 ^ 20 := by decide +kernel

/-- **`level_residual_slow` at `fp`, its sum's buffer honest**: by its frame, its sum's frame and buffer and its
loops' trees of `m` words, on every memory holding the buffer and the caller's words. -/
theorem lsKey {e : FnId × ℕ × ℕ × ℕ × FnId × FnId × FnId × FnId} (he : e ∈ lrsTable)
    (fs : FnId → ℕ) (cert : FnId → V → ℕ) (κ : ℕ) {Q : ℕ} (hQ8 : resBatch ≤ Q) (hQo : Q < ordG)
    {Lin : Layout} {P F T lam z : E} {p cs : ℕ → E} (hz : z = 0 ∨ z = 1)
    (hreg : RegPtrs [(0, Q), (1, e.2.1), (2, e.2.2.1)]
      [P, F, T, lam, z, gen ^ (Q / resBatch), gen ^ (Q % resBatch)] (RegionL Lin))
    (hmem : ∀ rd, LowDef κ rd → MemL rd Lin →
      (∀ k < Q, LoadHolds rd P k (p k)) ∧ (∀ t < e.2.1, LoadHolds rd F t (cs t)) ∧
        ∀ j < e.2.2.1, LoadHolds rd T j (cs (e.2.1 + j))) (fp : ℕ) :
    ∃ m, ∀ rd, LowDef κ rd →
      MemL rd (lsLb fs e.1 e.2.2.2.2.1 (lrsStep (rqsW (e.2.1 + e.2.2.1) e.2.2.2.1 cs) lam) lam p Q z fp ++ Lin) →
      RelAtIn coreProgram fs cert rd (RegionL Lin) (fun _ ↦ False) fp
        (lsN fs e.1 e.2.2.2.2.1 Q z + m) e.1 [P, F, T, lam, z, gen ^ (Q / resBatch), gen ^ (Q % resBatch)]
        [slowVal Q (e.2.1 + e.2.2.1) e.2.2.2.1 p cs lam z] := by
  obtain ⟨⟨fo, hfo, hpo, hbo⟩, hsum, hl1, hl2⟩ := lrsTable_ok e he
  have hrqT := lrsTable_shapes e he
  obtain ⟨name, pre, yr, vo, sum, loop1, loop2, rq⟩ := e
  simp only at hfo hpo hbo hsum hl1 hl2 hrqT hreg hmem ⊢
  have hlrs : FnIs name (osParams 7) (lrsBody sum) := ⟨fo, hfo, hpo, hbo⟩
  rcases hz with rfl | rfl
  · refine ⟨0, fun rd _ _ ↦ ?_⟩
    simp only [lsN, slowVal, ↓reduceIte, Nat.add_zero]
    exact lrs_relAtIn0 hlrs fs cert
  have h10 : (1 : E) ≠ 0 := one_ne_zero
  obtain ⟨fr, hfr, hpr, hbr⟩ := rqsTable_ok _ hrqT
  obtain ⟨hpre, hinv⟩ := rqsTable_shapes _ hrqT
  have hrqF : FnIs rq (osParams 3) (rqsBody pre yr vo) := ⟨fr, hfr, hpr, hbr⟩
  have hrq : ∀ rd, (∀ t < pre, LoadHolds rd F t (cs t)) → (∀ j < yr, LoadHolds rd T j (cs (pre + j))) →
      ∀ x, coreProgram.Rel rd rq [x, F, T] [rqsW (pre + yr) vo cs x] := fun rd hf hy x ↦
    ⟨1, (Functions.relN_succ_iff_fnSem hfr 0 _ _).mpr (rqs_complete hpre hinv (hpr.trans osParams_three) hbr hf hy)⟩
  obtain ⟨m, hm⟩ := res_key (sm := true) (lsumBody_res loop1 loop2 ▸ hsum)
    (ls_pureIn hl1 (lrsLoop1_pure rq loop1) hrqF) List.mem_cons_self
    (ls_pureIn hl2 (lrsLoop2_pure rq loop2) hrqF) List.mem_cons_self
    (F := lrsStep (rqsW (pre + yr) vo cs) lam) (f1 := cs) (f2 := fun j ↦ cs (pre + j)) hQo fs cert κ
    (Lin := Lin) (P := P) (X1 := F) (X2 := T) (X3 := lam) (n1 := pre) (n2 := yr) (fun q hq t ht ↦ by
      obtain ⟨i, h1, h2⟩ := hreg q hq t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl <;> exact ⟨i, h1, h2⟩) hmem
    (fun rd _ hP hF hT hrc hg ↦ lrsLoop1_complete hl1 (Nat.div_pos hQ8 (by norm_num [resBatch]))
      (hrq rd hF hT) hP hrc hg)
    (fun rd _ hP hF hT hrs hg ↦ lrsLoop2_complete hl2 (pos_of_guard hg) (hrq rd hF hT)
      (fun k hk ↦ by
        have := Nat.div_add_mod Q resBatch
        rw [loadHolds_mul_gen_pow]; exact hP _ (by omega)) hrs hg) (fp + fs name)
  refine ⟨m, fun rd hl hL ↦ ?_⟩
  have hS := hm rd hl (by rwa [lsLb, ite_eq_right h10] at hL)
  have hret : resOut true (resAt (lrsStep (rqsW (pre + yr) vo cs) lam) (0, resZ true lam) p Q) =
      [slowVal Q (pre + yr) vo p cs lam 1] := by
    simp only [resOut, resZ, resAt, lrs_fold, slowVal, ite_eq_right h10, lrsAcc]
    rfl
  rw [hret] at hS
  have h := lrs_relAtIn1 hlrs fs cert hS (fun i hi ↦ hi)
  rw [lsN, ite_eq_right h10, show fs name + (fs sum + (resSizes Q).sum) + m =
    fs name + (fs sum + (resSizes Q).sum + m) by omega]
  exact h

end
end LeanVM.Guest.Functions
