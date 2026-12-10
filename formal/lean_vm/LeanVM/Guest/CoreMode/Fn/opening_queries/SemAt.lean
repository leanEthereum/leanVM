/-
  LeanVM.Guest.CoreMode.Fn.opening_queries.SemAt

  The opening functions' semantic contracts' obligations at their honest instances, from the level's marks there
  (`OqM`), its records (`OqQ`) and the paths of a loop's remaining iterations (`oq_sub`).
-/

module

import LeanVM.Guest.CoreMode.Fn.opening_queries.SemMain
import LeanVM.Guest.CoreMode.Fn.opening_queries.Sub
public import LeanVM.Guest.CoreMode.Fn.opening_queries.OqMDefs
public import LeanVM.Guest.CoreMode.CoreRes
import LeanVM.Guest.EndExecDefs
import LeanVM.Guest.EndExecW
import LeanVM.Guest.CoreMode.Fam.MonoChain
import LeanVM.Guest.B1.Whir.LqMarks
import LeanVM.Guest.StmtsAppend
public import LeanVM.Guest.CoreMode.Fn.opening_queries.OqQDefs
import LeanVM.Guest.CoreMode.Fn.opening_queries.SemLoop
import LeanVM.Guest.CoreMode.Fn.opening_queries.Count
import LeanVM.Guest.CoreMode.Fam.RefAll
import LeanVM.Guest.B1.Opening.QueriesFns
import Clean.Circuit.Explicit

/-!
# The opening functions at their honest instances

* `loop_hR`: a loop iteration's split of the marked queries among the top `c·(N - i)` by position (`top_split`), from
  the counts (`MarksAt`), the paths before its link cell (`LinkBefore`) and those of the iterations from `i` on
  (`oq_sub`);
* `loop_at`: the same at an honest instance, the own queries those of its records;
* `oqLoop_semAt`: the loop's obligations (`oqLoop0_semF`, `oqLoop1_semF`) at an honest instance.
-/

namespace LeanVM.Guest.CoreMode.Own.opening_queries

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.B1
open LeanVM.Guest.EndExec
open LeanVM.Guest.Value
open LeanVM.Protocol.Verifier (gen eOfNat)

public section

/-- **A loop iteration's split of the marked queries**: at most `k + c·(N - i)` are marked, `k` of them at or below
the run before (at `link`), and the iterations from `i` on open `c·(N - i)` at increasing positions above it from
`sl 0`'s. A marked query among the top `c·(N - i)` is among the top `c·(N - i - 1)` or is at `sl m`'s position,
`m < c`. -/
theorem loop_hR {rd : Reader} {Q link : E} {n N i c k pd cd : ℕ}
    (hT : (marked rd Q n).card ≤ k + c * (N - i)) (hLB : LinkBefore rd pd Q link n k)
    (hv : ∃ v, LoadHolds rd link 0 v) (hrecs : QueryRecsOk rd Q n (pd + cd) cd) (hd : pd + cd ≤ 64)
    {sl : ℕ → ℕ} (hsl : ∀ m < c * (N - i), sl m < n ∧ Mk rd Q (sl m))
    (hinc : ∀ m m', m < m' → m' < c * (N - i) → posOf rd Q (sl m) < posOf rd Q (sl m'))
    (hbelow : ∀ v, LoadHolds rd link 0 v → ∀ w0 : QW, w0.1 < 2 ^ (pd + cd) → RunHolds rd v pd cd w0 →
      w0.1 < posOf rd Q (sl 0))
    {j : ℕ} (hj : j < n) (hm : Mk rd Q j) (hge : geCnt rd Q n j ≤ c * (N - i)) :
    geCnt rd Q n j ≤ c * (N - (i + 1)) ∨ ∃ m < c, posOf rd Q j = posOf rd Q (sl m) := by
  -- the paths before lie below `sl 0`'s position
  have hlt : k ≤ ltCnt rd Q n (sl 0) := by
    obtain ⟨v, hv⟩ := hv
    rcases hLB v hv with ⟨-, rfl⟩ | ⟨cd', w0, s, hd', hw', hrun, hs, hrec, ⟨bp, hbp⟩, hk⟩
    · exact Nat.zero_le _
    · have hw64 : w0.1 < 2 ^ 64 := lt_of_lt_of_le hw' (Nat.pow_le_pow_right (by norm_num) hd')
      have hwcd : w0.1 < 2 ^ (pd + cd) := pos_lt_of_recs hrecs hd hs hbp hw64 hrec
      exact le_trans hk (card_le_ltCnt (hbelow v hv w0 hwcd ((runHolds_cd hw' hwcd).mp hrun)))
  rcases top_split (c := c) hsl hinc hlt hT hj hm hge with h | ⟨m, hmc, -, h⟩
  · left
    rwa [← Nat.sub_sub, Nat.mul_sub_one]
  · exact .inr ⟨m, hmc, h⟩

/-- `posOf` at a record pointer. -/
theorem posOf_eq {rd : Reader} {Q x : E} {s : ℕ} (h : x = Q * gen ^ s) : recPos rd x = posOf rd Q s := by
  rw [h]; rfl

/-- **A loop's honest instance**: `n_last = g^(n-1)`, `N = g^N`, `x = g^i`, `i < N`, and a marked query among the top
`c·(N - i)` by position is among the top `c·(N - i - 1)` or is the iteration's own: its first record's (cell `16`
deeper, `17` at level 0) or, at level 0, its second's (cell `24`). -/
theorem loop_at {r : Ref} (hr : r.Ok) {I : Inst}
    (hI : I ∈ honestInsts coreProgram B2C.fs B2C.H r.hdr r.T)
    (hM : OqM r I) (hQ : OqQ r I) {p : FnId × FnId × FnId × OqShape} (hp : p ∈ openingQueriesLoops)
    {σ : Val} {bufs : List ℕ} {kids : List Tree} (hIt : I.t = .node p.2.1 σ bufs kids) :
    ∃ n N i, N < 2 ^ 32 ∧ n ≤ 2 ^ 32 ∧ 1 ≤ n ∧ σ (.n oqNLast) = gen ^ (n - 1) ∧ σ (.n oqN) = gen ^ N ∧
      σ (.n oqX) = gen ^ i ∧ i < N ∧
      ∀ j < n, Mk r.img.read (σ (.n oqQueries)) j →
        geCnt r.img.read (σ (.n oqQueries)) n j ≤ oqC p.2.2.2.base * (N - i) →
        geCnt r.img.read (σ (.n oqQueries)) n j ≤ oqC p.2.2.2.base * (N - (i + 1)) ∨
          σ (.n (if p.2.2.2.base = 1 then 17 else 16)) = σ (.n oqQueries) * gen ^ j ∨
          (p.2.2.2.base = 1 ∧ σ (.n 24) = σ (.n oqQueries) * gen ^ j) := by
  have hκ : r.κ ≤ 28 := logMemorySize_le_28 (e := r.exec) hr.size
  obtain ⟨n, N, odd, i, hNo, hNn, hNv, hi, hx, hodd, ⟨hn1, hn11, hnl, hT, hU⟩, hLB⟩ :=
    (hM _ σ bufs kids hIt p hp).2.1 rfl
  obtain ⟨n', cd, hrec, -⟩ := (hQ _ σ bufs kids hIt p hp).2.1 rfl
  obtain ⟨hn1', hn11', -, hcd8, hnl', hrecs, -, -⟩ := id hrec
  obtain rfl : n = n' := by
    have := exp_inj (a := n' - 1) (b := n - 1) (by omega) (by omega) (hnl'.symm.trans hnl)
    omega
  obtain ⟨-, hb01, -, -, hpd24⟩ := oqSide_all p hp
  have hN32 : N < 2 ^ 32 := by omega
  -- the instance's body, in the program's relation, at a frame map naming its valuation
  obtain ⟨fm, fl, -, -, -, hfl, hpl, htail⟩ := oqFns_all p hp
  obtain ⟨args, rets, hv⟩ := hr.instValid hI hIt
  obtain ⟨-, hb⟩ := Res.holds_of_valid Res.fs_pos hv hfl
  have hb' : Stmt.HoldsList (coreProgram.Rel r.img.read) r.img.read σ fl.body False (· = rets) :=
    holdsList_mono (fun _ _ _ h ↦ Res.KidRel.rel h) _ id (fun _ h ↦ h) hb
  have hps : fl.params.map σ = [σ (.n 0), σ (.n 1), σ (.n 2), σ (.n 3), σ (.n 4), σ (.n 5), σ (.n 6),
      σ (.n 7), σ (.n 8), σ (.n 9)] := by rw [hpl]; rfl
  -- the body: a flat block, the next call, `ret []`; the own slots
  obtain ⟨A, g, hbody, hFC, hlk, hslA, hslB⟩ : ∃ (A : List Stmt) (g : ℕ), fl.body = A ⧺ oqNextT g p.2.1 ∧
      FlatC A ∧ (BlockOkC (fun _ _ _ ↦ True) r.img.read σ A →
        ∃ v, LoadHolds r.img.read (σ (.n oqLinks) * σ (.n oqX) ^ oqC p.2.2.2.base) 0 v) ∧
      (BlockOkC (fun _ _ _ ↦ True) r.img.read σ A → ∃ s < n,
        σ (.n (if p.2.2.2.base = 1 then 17 else 16)) = σ (.n oqQueries) * gen ^ s ∧
        Mk r.img.read (σ (.n oqQueries)) s) ∧
      (BlockOkC (fun _ _ _ ↦ True) r.img.read σ A → p.2.2.2.base = 1 → ∃ s < n,
        σ (.n 24) = σ (.n oqQueries) * gen ^ s ∧ Mk r.img.read (σ (.n oqQueries)) s) := by
    rcases hb01 with hb0 | hb1
    · have hne1 : ¬ p.2.2.2.base = 1 := by omega
      have hbody : fl.body = oqLoop0T p.2.2.2.oq p.2.1 := by
        have h := htail; unfold OqTail at h; rw [hb0] at h; exact h
      refine ⟨_, _, hbody, flatC_of_flat (oqLoop0A_flat _), fun hA ↦ ?_, fun hA ↦ ?_, fun _ h ↦ by omega⟩
      · have h10 : σ (.n 10) = σ (.n oqLinks) * σ (.n oqX) := hA.atom oqLoop0A_mem_link
        refine ⟨σ (oqPv p.2.2.2.oq (oqA0 p.2.2.2.oq)), ?_⟩
        simp only [oqC, hne1, ↓reduceIte, pow_one, ← h10]
        exact (hA.mono fun a ha ↦ oqLoop0A_mem_walk ha).blockOk (oqWalkT_flat _ _ _ _ _ _ _ _ _ _ _ _ _ _)
          |>.atom oqWalkT_mem_prev
      · obtain ⟨s, hs, h16, hmk⟩ := oqSlot_sound (L := r.img) (by omega) rfl hn1 (by omega)
          (fun a ha ↦ hA.atom (oqLoop0A_mem_slot ha)) hnl
        exact ⟨s, hs, by simp only [hne1, ↓reduceIte]; exact h16, hmk⟩
    · have hbody : fl.body = oqLoop1T p.2.2.2.oq level0RowsFns p.2.1 := by
        have h := htail; unfold OqTail at h; rw [hb1] at h; exact h.1
      refine ⟨_, _, hbody, oqLoop1A_flatC _ _, fun hA ↦ ?_, fun hA ↦ ?_, fun hA _ ↦ ?_⟩
      · have h10 : σ (.n 10) = σ (.n oqLinks) * σ (.n oqX) :=
          hA.atom (a := .mul (.n 10) (.n oqLinks) (.n oqX)) (by unfold oqLoop1A; simp)
        have h11 : σ (.n 11) = σ (.n 10) * σ (.n oqX) :=
          hA.atom (a := .mul (.n 11) (.n 10) (.n oqX)) (by unfold oqLoop1A; simp)
        refine ⟨σ (oqPv p.2.2.2.oq oqAa), ?_⟩
        simp only [oqC, hb1, ↓reduceIte]
        rw [show σ (.n oqLinks) * σ (.n oqX) ^ 2 = σ (.n 11) by rw [h11, h10]; ring]
        exact (hA.mono fun a ha ↦ oqLoop1A_mem_walkA ha).blockOk (oqWalkT_flat _ _ _ _ _ _ _ _ _ _ _ _ _ _)
          |>.atom oqWalkT_mem_prev
      · obtain ⟨s, hs, h17, hmk⟩ := oqSlot_sound (L := r.img) (k := 12) (by omega) rfl hn1 (by omega)
          (fun a ha ↦ hA.atom (by unfold oqLoop1A; simp only [List.mem_append]; tauto)) hnl
        exact ⟨s, hs, by simp only [hb1, ↓reduceIte]; exact h17, hmk⟩
      · obtain ⟨s, hs, h24, hmk⟩ := oqSlot_sound (L := r.img) (k := 19) (by omega) rfl hn1 (by omega)
          (fun a ha ↦ hA.atom (by unfold oqLoop1A; simp only [List.mem_append]; tauto)) hnl
        exact ⟨s, hs, h24, hmk⟩
  -- the block holds; the loop returns `[]`
  rw [hbody, holdsList_append, holdsList_flatC hFC] at hb'
  obtain ⟨hA, hnext⟩ := hb'
  have hrets : rets = [] := by
    simp only [oqNextT, Stmt.HoldsList, Stmt.Holds, List.map_nil] at hnext
    exact hnext.2.2.symm
  subst hrets
  -- the iterations from `i` on, at a frame map naming the instance
  have hb'' : Stmt.HoldsList (coreProgram.Rel r.img.read) r.img.read σ fl.body False (· = []) := by
    rw [hbody, holdsList_append, holdsList_flatC hFC]
    exact ⟨hA, hnext⟩
  obtain ⟨V, hUV, hV⟩ := Whir.frameMap_at hfl rfl hb''
  have hc : coreProgram.Rel r.img.read p.2.1 [gen ^ i, gen ^ N, σ (.n 2), σ (.n 3), σ (.n 4), σ (.n 5),
      σ (.n 6), σ (.n 7), σ (.n 8), σ (.n 9)] [] := by
    rw [← hx, ← hNv, ← hps]
    exact (rel_iff_sem hfl _ _).mpr ⟨σ, rfl, hb''⟩
  have hVσ : V p.2.1 [gen ^ i, gen ^ N, σ (.n 2), σ (.n 3), σ (.n 4), σ (.n 5), σ (.n 6), σ (.n 7), σ (.n 8),
      σ (.n 9)] [] = σ := by rw [← hx, ← hNv, ← hps]; exact hV
  obtain ⟨sl, hsl, hinc, hp0, hp1, hbelow⟩ := oq_sub (by omega) r.img rfl hp hUV hi hNo hc hrec
  rw [hVσ] at hp0 hp1
  have hAC : BlockOkC (fun _ _ _ ↦ True) r.img.read σ A := hA.monoC fun _ _ _ _ ↦ trivial
  obtain ⟨sa, hsa, ha, hma⟩ := hslA hAC
  refine ⟨n, N, i, hN32, by omega, hn1, hnl, hNv, hx, hi, fun j hj hm hge ↦ ?_⟩
  rcases loop_hR (by
      rw [show odd + oqC p.2.2.2.base * i + oqC p.2.2.2.base * (N - i) = odd + oqC p.2.2.2.base * N by
        rw [Nat.add_assoc, ← Nat.mul_add, Nat.add_sub_cancel' hi.le]]
      exact hT) hLB (hlk hAC) hrecs (by omega) hsl hinc (by rw [hx]; exact hbelow) hj hm hge with h | ⟨m, hmc, h⟩
  · exact .inl h
  · right
    rcases Nat.lt_or_ge m 1 with hm0 | hm1
    · obtain rfl : m = 0 := by omega
      rw [hp0, posOf_eq ha] at h
      obtain rfl := hU j hj sa hsa hm hma h
      exact .inl ha
    · -- `c = 2`: level 0, the second record
      have hb1 : p.2.2.2.base = 1 := by
        by_contra h'
        have : oqC p.2.2.2.base = 1 := by simp only [oqC, h', ↓reduceIte]
        omega
      obtain rfl : m = 1 := by rw [hb1] at hmc; simp at hmc; omega
      obtain ⟨sb, hsb, hbb, hmb⟩ := hslB hAC hb1
      rw [hp1 hb1, posOf_eq hbb] at h
      obtain rfl := hU j hj sb hsb hm hmb h
      exact .inr ⟨hb1, hbb⟩

/-! ## At the deployed functions -/

/-- A loop's ghost words: the run before's pointer (loaded from the links), the tie. -/
@[expose] def oqLoopVg (p : FnId × FnId × FnId × OqShape) : List ℕ :=
  [oqWp p.2.2.2.oq (if p.2.2.2.base = 1 then oqAa else oqA0 p.2.2.2.oq) + 1, if p.2.2.2.base = 1 then 13 else 12]

/-- What the wrappers read of each row: three distinct functions, and the loop's ghost words' values below `GB`. -/
theorem oq_rows : ∀ p ∈ openingQueriesLoops, p.2.1 ≠ p.1 ∧ p.2.2.1 ≠ p.1 ∧ p.2.2.1 ≠ p.2.1 ∧
    oqWp p.2.2.2.oq (if p.2.2.2.base = 1 then oqAa else oqA0 p.2.2.2.oq) + 1 < GB ∧
    oqWp p.2.2.2.oq oqAf + 1 < GB := by
  decide +kernel

/-- **The loop's obligations at an honest instance**, for core data of the deployed loop with the registry's
contracts, its exempt runs those its entry allows, its ghost words the run before's pointer and the tie. -/
theorem oqLoop_semAt {r : Ref} (hr : r.Ok) {I : Inst}
    (hI : I ∈ honestInsts coreProgram B2C.fs B2C.H r.hdr r.T)
    (hM : OqM r I) (hQ : OqQ r I) {p : FnId × FnId × FnId × OqShape} (hp : p ∈ openingQueriesLoops)
    {σ : Val} {bufs : List ℕ} {kids : List Tree} (hIt : I.t = .node p.2.1 σ bufs kids) {Cf : CFun}
    (hfind : coreProgram.find? p.2.1 = some Cf.fn) (hsm : Cf.sm p.2.1 = some (oqLoopSem p.2.2.2.base p.2.2.2.pd))
    (hsmR : ∀ f ∈ level0RowsFns, Cf.sm f = some l0RowsSem) (hvk : vgK Cf.fn = some (oqLoopVg p))
    (hxpre : ∀ q ∈ Cf.xpre, oqXpre 10 p.2.2.2.pd q = true) (hxpost : ∀ q ∈ Cf.xpost, false = true)
    (hwo : Cf.H.wordOnly = true) {σ' : Val} (hag : ∀ v : V, v.idx < GB → σ' v = σ v)
    (hvg : ∀ vs, vgK Cf.fn = some vs → Cf.H.sig.ghosts = vs.length ∧
      ∀ j v, vs[j]? = some v → σ' (.n (GB + j)) = σ (.n v))
    (hB : HonB r.img Cf I.fp σ') : SemF Cf r.img.read σ' := by
  obtain ⟨n, N, i, hN, hn, hn1, hnl, hNv, hx, hi, hR⟩ := loop_at hr hI hM hQ hp hIt
  obtain ⟨-, hb01, -, -, hpd24⟩ := oqSide_all p hp
  obtain ⟨-, -, -, hvb, -⟩ := oq_rows p hp
  obtain ⟨fm, fl, -, -, -, hfl, hpl, htail⟩ := oqFns_all p hp
  obtain rfl : fl = Cf.fn := Option.some.inj (hfl.symm.trans hfind)
  have hid : Cf.fn.id = p.2.1 := Program.id_of_find? hfind
  obtain ⟨hgh, hσg⟩ := hvg _ hvk
  have hxpost' : Cf.xpost = [] := List.eq_nil_iff_forall_not_mem.mpr fun q hq ↦ Bool.false_ne_true (hxpost q hq)
  obtain ⟨es0, vs0, -, hw0, -⟩ := hB.path
  have hag' : ∀ k, k ≤ 24 → σ' (.n k) = σ (.n k) := fun k hk ↦ hag (.n k) (by show k < GB; unfold GB; omega)
  have hQ' : σ' (.n oqQueries) = σ (.n oqQueries) := hag' _ (by decide)
  have hnl' : σ' (.n oqNLast) = gen ^ (n - 1) := (hag' _ (by decide)).trans hnl
  have hNv' : σ' (.n oqN) = gen ^ N := (hag' _ (by decide)).trans hNv
  have hx' : σ' (.n oqX) = gen ^ i := (hag' _ (by decide)).trans hx
  have hg0 : σ' (.n GB) = σ' (.n (oqWp p.2.2.2.oq (if p.2.2.2.base = 1 then oqAa else oqA0 p.2.2.2.oq) + 1)) :=
    (hσg 0 _ rfl).trans (hag (.n _) hvb).symm
  have hg1 : σ' (.n (GB + 1)) = σ' (.n (if p.2.2.2.base = 1 then 13 else 12)) :=
    (hσg 1 _ rfl).trans (hag' _ (by split_ifs <;> decide)).symm
  rcases hb01 with hb0 | hb1
  · have hne1 : ¬ p.2.2.2.base = 1 := by omega
    have hbody : Cf.fn.body = oqLoop0T p.2.2.2.oq Cf.fn.id := by
      have h := htail; unfold OqTail at h; rw [hb0] at h; rw [hid]; exact h
    simp only [hne1, ↓reduceIte] at hg0 hg1 hR
    refine oqLoop0_semF r.img (rd := r.img.read) rfl hpd24 hbody hpl (by rw [hid, hsm, hb0]; rfl) hxpre hxpost' hwo
      (by rw [hgh]; rfl) hg0
      hg1 ⟨es0, vs0, hw0⟩ hB.holds hN hn hn1 hnl' hNv' hx' hi fun j hj hm hge ↦ ?_
    rw [hQ'] at hm hge ⊢
    have h := hR j hj hm (by rw [hb0, oqC_zero, one_mul]; exact hge)
    rw [hb0] at h
    simp only [oqC_zero, one_mul] at h
    rcases h with h | h | ⟨h, -⟩
    · exact .inl h
    · exact .inr (by rw [hag' 16 (by decide)]; exact h)
    · exact h.elim
  · have hbody : Cf.fn.body = oqLoop1T p.2.2.2.oq level0RowsFns Cf.fn.id := by
      have h := htail; unfold OqTail at h; rw [hb1] at h; rw [hid]; exact h.1
    simp only [hb1, ↓reduceIte] at hg0 hg1 hR
    refine oqLoop1_semF r.img (rd := r.img.read) rfl hpd24 hbody hpl (by rw [hid, hsm, hb1]; rfl) hsmR hxpre hxpost'
      (by rw [hgh]; rfl)
      hg0 hg1 ⟨es0, vs0, hw0⟩ hB.holds hN hn hn1 hnl' hNv' hx' hi fun j hj hm hge ↦ ?_
    rw [hQ'] at hm hge ⊢
    have h := hR j hj hm (by rw [oqC_one]; exact hge)
    simp only [oqC_one] at h
    rcases h with h | h | ⟨-, h⟩
    · exact .inl h
    · exact .inr (.inl (by rw [hag' 17 (by decide)]; exact h))
    · exact .inr (.inr (by rw [hag' 24 (by decide)]; exact h))

/-- **`opening_queries`' obligations at an honest instance**, for core data of the deployed specialization with the
registry's contracts (its own, its loop's, at level 0 `opening_first`'s), no run exempt. -/
theorem oqMain_semAt {r : Ref} {I : Inst} (hM : OqM r I) {p : FnId × FnId × FnId × OqShape}
    (hp : p ∈ openingQueriesLoops) {σ : Val} {bufs : List ℕ} {kids : List Tree}
    (hIt : I.t = .node p.1 σ bufs kids) {Cf : CFun} (hfind : coreProgram.find? p.1 = some Cf.fn)
    (hsm : Cf.sm p.1 = some oqSem) (hsml : Cf.sm p.2.1 = some (oqLoopSem p.2.2.2.base p.2.2.2.pd))
    (hsmf : p.2.2.2.base = 1 → Cf.sm p.2.2.1 = some (oqFirstSem p.2.2.2.pd))
    (hxpre : ∀ q ∈ Cf.xpre, false = true) (hxpost : ∀ q ∈ Cf.xpost, false = true)
    {σ' : Val} (hag : ∀ v : V, v.idx < GB → σ' v = σ v) (hB : HonB r.img Cf I.fp σ') :
    SemF Cf r.img.read σ' := by
  obtain ⟨n, N, odd, hNo, hNn, hNv, hodd, hoddv, ⟨hn1, hn11, hnl, hT, -⟩⟩ := (hM _ σ bufs kids hIt p hp).1 rfl
  obtain ⟨-, hb01, -, -, -⟩ := oqSide_all p hp
  obtain ⟨hlm, hfm', hfl, -, -⟩ := oq_rows p hp
  obtain ⟨fm, fl, hfm, hpm, hbm, -⟩ := oqFns_all p hp
  obtain rfl : fm = Cf.fn := Option.some.inj (hfm.symm.trans hfind)
  have hid : Cf.fn.id = p.1 := Program.id_of_find? hfind
  have hxpre' : Cf.xpre = [] := List.eq_nil_iff_forall_not_mem.mpr fun q hq ↦ Bool.false_ne_true (hxpre q hq)
  have hxpost' : Cf.xpost = [] := List.eq_nil_iff_forall_not_mem.mpr fun q hq ↦ Bool.false_ne_true (hxpost q hq)
  have hag' : ∀ k, k ≤ 24 → σ' (.n k) = σ (.n k) := fun k hk ↦ hag (.n k) (by show k < GB; unfold GB; omega)
  have hnl' : σ' (.n oqMNLast) = gen ^ (n - 1) := (hag' _ (by decide)).trans hnl
  have hNv' : σ' (.n oqMN) = gen ^ N := (hag' _ (by decide)).trans hNv
  have hT' : (marked r.img.read (σ' (.n oqMQueries)) n).card ≤ odd + oqC p.2.2.2.base * N := by
    rw [hag' _ (by decide)]; exact hT
  rcases hb01 with hb0 | hb1
  · obtain rfl : odd = 0 := by omega
    rw [hb0, oqC_zero, one_mul, Nat.zero_add] at hT'
    exact oqMain0_semF hb0 hbm hpm (by rw [hid]; exact hsm) (by rw [hsml, hb0]; rfl) (by rw [hid]; exact hlm)
      hxpre' hxpost' hB.holds (by omega) (by omega) hn1 hnl' hNv' hT'
  · rw [hb1, oqC_one] at hT'
    exact oqMain1_semF hb1 hbm hpm (by rw [hid]; exact hsm) (hsmf hb1) (by rw [hsml, hb1]; rfl)
      (by rw [hid]; exact hfm') (by rw [hid]; exact hlm) hfl hxpre' hxpost' hB.holds (by omega) (by omega) hn1
      hnl' hNv' (by omega) ((hag' _ (by decide)).trans (hoddv hb1)) hT'

end

end LeanVM.Guest.CoreMode.Own.opening_queries
