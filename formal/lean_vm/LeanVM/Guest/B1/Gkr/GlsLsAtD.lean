/-
  LeanVM.Guest.B1.Gkr.GlsLsAtD

  `gkr_layers__L{o}` complete and placed with demands: its loop's radix-four layers, then the last
  layers, the sponge's run handed on between them.
-/

module

public import LeanVM.Guest.B1.Gkr.GlsLoopAtD
import LeanVM.Guest.B1.Common.Find
import LeanVM.Guest.Memory.GuestWf
import LeanVM.Guest.Memory.Straight
import LeanVM.Guest.Value.Bits
import Mathlib.Tactic.IntervalCases
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.gkr_layers__L

/-!
# `gkr_layers__L{o}`, placed

At `n_four = g^n`, `rem_g = g^r` (`J = 4n + r = (depth - 1) / 2` radix-four layers), the loop
`gkr_layers__L{o}_loop0`, entered iff `n ≠ 0`, calls the layers `0 .. 4n - 1`, then
`gkr_last_layers__L{r}_L{o}` the layers `4n .. J - 1` from the loop's last returned run (`prevT`).
It loads nothing and keeps no run; its results and demands are its layers' (`GOut`).

* `glsl_completeAtDem`: the loop entered at `1` below `g^n`;
* `gls_completeAtDem`: `gkr_layers__L{o}` within `glsPB`.
-/

namespace LeanVM.Guest.B1.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Guest.Memory
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ}

/-- **The loop entered at `1` below `g^n`**, `0 < n`: the layers `0 .. 4n - 1` from the sponge's
run at `et`, nothing returned, their layout and demand their results (`GOut`). -/
theorem glsl_completeAtDem (hfit : Lift.RunsFit fs cert)
    (hinj : ∀ f fn, coreProgram.find? f = some fn → ∀ p r rs p' r' rs', Atom.frameAddr p (r :: rs) ∈ Lift.blockAtoms fn.body → Atom.frameAddr p' (r' :: rs') ∈ Lift.blockAtoms fn.body → ∀ (k : ℕ) (hk : k < (r :: rs).length) (k' : ℕ) (hk' : k' < (r' :: rs').length), cert f r + k = cert f r' + k' → (r :: rs)[k] = (r' :: rs')[k'])
    (κ : ℕ) {depth : ℕ} (hd : depth ≤ 32)
    {S : KeccakState} {xs : List E} {rr : E × List E × List E} {sF : Fs}
    (hrun : RunsTo (gkrPhase depth) ⟨S, []⟩ xs rr sF) {n : ℕ} (hn : 0 < n) (hJ : 4 * n ≤ (depth - 1) / 2)
    (eL eR eP ec et : ℕ) (gmu tabs stream : E) :
    CompleteAtDem fs cert κ (glcLsLN (depth % 2)) (fun _ => gkLinR S xs (depth % 2) eL eP ec et 0 (4 * n))
      (glslA (depth % 2) 0 n eL eR eP gmu tabs stream)
      (fun _ rets Lout Ldem => rets = [] ∧ GOut S xs (depth % 2) 0 (4 * n) eL eR ec Lout Ldem)
      (fun _ _ => True) (glLW fs (depth % 2) 0 n) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  exact completeAt_ofLRDem (glsl_LR hfit hinj κ hd hrun hJ eL eR eP ec gmu tabs stream k 0 et (by omega))
    fun _ h => h

/-- `gkr_layers__L{o}`'s kernel facts: not a loop, its statements loading nothing, no frame run,
no load. -/
noncomputable def glsChk (o : ℕ) : Bool :=
  (coreProgram[glcLsIdx o]?.any fun fn => !fn.loop && fn.id == glcLsN o) &&
    (glcLsBody o).dropLast.all noLoadIte &&
    ((glcLsBody o).dropLast.filterMap Main.Stmt.addrS).isEmpty &&
    ((glcLsBody o).dropLast.filterMap Stmt.loadS).isEmpty

theorem gls_chk : ∀ o < 2, glsChk o = true := by decide +kernel

/-- `gkr_layers__L{o}`'s loop as a callee: entered iff `n ≠ 0`, the layers `0 .. 4n - 1`. -/
noncomputable def glsLoopKid (S : KeccakState) (xs : List E) (o n eL eR eP ec et : ℕ) (gmu tabs stream : E) :
    KidO where
  f := glcLsLN o
  taken := decide (0 < n)
  args := fun _ => glslA o 0 n eL eR eP gmu tabs stream
  Lin := fun _ _ _ => gkLinR S xs o eL eP ec et 0 (4 * n)
  Out := fun _ rets Lout Ldem => rets = [] ∧ GOut S xs o 0 (4 * n) eL eR ec Lout Ldem

/-- `gkr_last_layers__L{r}_L{o}` as a callee: the layers `4n .. 4n + r - 1` from the loop's last
returned run, else `et`. -/
noncomputable def glsLastKid (S : KeccakState) (xs : List E) (o n r eL eR eP ec et : ℕ) (gmu tabs stream : E) :
    KidO where
  f := glcLastN r o
  taken := true
  args := fun _ => [ofK (addressOfIndex eL), ofK (addressOfIndex eR), ofK (addressOfIndex eP), gen ^ n,
    gen ^ (4 * n), gen ^ (2 - o), gmu, tabs, stream]
  Lin := fun _ po _ => gkLinR S xs o eL eP ec (prevT et po) (4 * n) r
  Out := fun _ rets Lout Ldem => rets = [0] ∧ GOut S xs o (4 * n) r eL eR ec Lout Ldem

/-- `gkr_layers__L{o}`'s honest valuation at `n_four = g^n`. -/
def glsσ (args : List E) (n : ℕ) : Val := fun v =>
  if v.idx < 9 then args.getD v.idx 0
  else [1, 1 + gen ^ n, 1, gen ^ n * gen ^ n, gen ^ n * gen ^ n * (gen ^ n * gen ^ n), 0, 0].getD (v.idx - 9) 0

theorem one_add_gen_pow_ne_zero {n : ℕ} (hn : n < 2 ^ 64 - 1) : (1 : E) + gen ^ n ≠ 0 ↔ 0 < n := by
  rw [← pow_zero gen, gen_pow_add_ne_zero (by omega) hn]
  omega

/-- **`gkr_layers__L{o}` is complete, placed, with its layers' demands**: at `1 ≤ depth ≤ 32`,
`n_four = g^n`, `rem_g = g^r` (`4n + r = (depth - 1) / 2`), the radix-four layers of an accepting run
of `gkrPhase depth`, the first's sponge's run at `et`; it returns `0`, its layout and demand the
layers' (`GOut`). -/
theorem gls_completeAtDem (hfit : Lift.RunsFit fs cert)
    (hinj : ∀ f fn, coreProgram.find? f = some fn → ∀ p r rs p' r' rs', Atom.frameAddr p (r :: rs) ∈ Lift.blockAtoms fn.body → Atom.frameAddr p' (r' :: rs') ∈ Lift.blockAtoms fn.body → ∀ (k : ℕ) (hk : k < (r :: rs).length) (k' : ℕ) (hk' : k' < (r' :: rs').length), cert f r + k = cert f r' + k' → (r :: rs)[k] = (r' :: rs')[k'])
    (κ : ℕ) {depth : ℕ} (hd : depth ≤ 32)
    {S : KeccakState} {xs : List E} {rr : E × List E × List E} {sF : Fs}
    (hrun : RunsTo (gkrPhase depth) ⟨S, []⟩ xs rr sF) (eL eR eP ec et : ℕ) (gmu tabs stream : E) :
    CompleteAtDem fs cert κ (glcLsN (depth % 2))
      (fun _ => gkLinR S xs (depth % 2) eL eP ec et 0 ((depth - 1) / 2))
      [ofK (addressOfIndex eL), ofK (addressOfIndex eR), ofK (addressOfIndex eP), gen ^ ((depth - 1) / 8),
        gen ^ ((depth - 1) / 2 % 4), gen ^ (2 - depth % 2), gmu, tabs, stream]
      (fun _ rets Lout Ldem => rets = [0] ∧ GOut S xs (depth % 2) 0 ((depth - 1) / 2) eL eR ec Lout Ldem)
      (fun _ _ => True) (glsPB fs (depth % 2) ((depth - 1) / 8) ((depth - 1) / 2 % 4)) := by
  set o := depth % 2 with hodef
  have ho : o < 2 := Nat.mod_lt _ (by omega)
  set n := (depth - 1) / 8 with hndef
  set r := (depth - 1) / 2 % 4 with hrdef
  have hJ : (depth - 1) / 2 = 4 * n + r := by omega
  have hr : r < 4 := Nat.mod_lt _ (by omega)
  have hn3 : n ≤ 3 := by omega
  rw [hJ]
  obtain ⟨fn, hf, hps, hbody⟩ := glcFnCheck_sound (glc_layers_check o ho).1
  have hk := gls_chk o ho
  simp only [glsChk, Bool.and_eq_true, List.isEmpty_iff] at hk
  obtain ⟨⟨⟨hloop, hnl⟩, hadd⟩, hlds⟩ := hk
  have hl : coreProgram.loop (glcLsN o) = false := by
    cases hj : coreProgram[glcLsIdx o]? with
    | none => rw [hj] at hloop; simp at hloop
    | some fn' =>
      rw [hj] at hloop
      simp only [Option.any_some, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, beq_iff_eq] at hloop
      rw [Program.loop_of_find? (coreProgram_find?_at hj hloop.2), hloop.1]
  set args : List E := [ofK (addressOfIndex eL), ofK (addressOfIndex eR), ofK (addressOfIndex eP), gen ^ n,
    gen ^ r, gen ^ (2 - o), gmu, tabs, stream] with hargs
  set σ := glsσ args n with hσdef
  have hpar : fn.params.map σ = args := by rw [hps]; rfl
  have hn64 : n < 2 ^ 64 - 1 := by omega
  have htk : (σ (.n (valf% «gkr_layers» "s0#1")) ≠ 0) ↔ 0 < n := one_add_gen_pow_ne_zero hn64
  have hrg : σ (.n (valf% «gkr_layers» "rem_g")) = ofK (addressOfIndex r) := gen_pow_eq_ofK r
  have hlog : logG (σ (.n (valf% «gkr_layers» "rem_g"))) = r := by
    rw [show σ (.n (valf% «gkr_layers» "rem_g")) = gen ^ r from rfl, logG_gen_pow (by omega)]
  refine (completeAt_flatDemO (fs := fs) (cert := cert) hf hl κ
    (fun _ => gkLinR S xs o eL eP ec et 0 (4 * n + r)) args (pre := (glcLsBody o).dropLast)
    (vs := [.n (valf% «gkr_layers» "s3#0")]) (by rw [hbody]; exact gls_split o) (gls_flat o ho) hnl
    [] (fun _ _ => []) (fun _ _ => []) (fun _ _ => by simp [Within]) (fun _ _ => disj_nil)
    (fun _ => [glsLoopKid S xs o n eL eR eP ec et gmu tabs stream,
      glsLastKid S xs o n r eL eR eP ec et gmu tabs stream])
    [glLW fs o 0 n, fs (glcLastN r o) + (glHBs fs o (4 * n) r).sum]
    ((if 0 < n then glLW fs o 0 n else fs (tailKey (glcLsLN o))) +
      (fs (glcLastN r o) + (glHBs fs o (4 * n) r).sum)) (fun _ _ => True)
    (fun _ => ⟨fun ht _ _ _ => glsl_completeAtDem hfit hinj κ hd hrun (by simpa [glsLoopKid] using ht)
        (by omega) eL eR eP ec et gmu tabs stream,
      fun _ _ os _ => gll_completeAtDem hfit hinj κ hd hrun hr (by omega) eL eR eP ec (prevT et os) gmu tabs
        stream, trivial⟩)
    (fun _ => by simp [kidsOBound, glsLoopKid, glsLastKid])
    (fun _ _ _ _ => []) (fun _ _ _ _ => .nil) (fun _ _ _ _ => [0]) (fun _ _ _ dems => dems.flatten)
    (fun _ rets Lout Ldem => rets = [0] ∧ GOut S xs o 0 (4 * n + r) eL eR ec Lout Ldem) (fun _ _ _ _ => True)
    ?_).mono (fun _ _ _ => trivial) (by simp [glsPB])
  intro fp fps outs dems hl1 hl2 hl3 _ hok hsk
  match fps, outs, dems, hl1, hl2, hl3 with
  | [p1, p2], [o1, o2], [d1, d2], _, _, _ =>
  simp only [atAllO, KidO.at, glsLoopKid, glsLastKid, List.nil_append, List.cons_append] at hok
  simp only [SkipNil, glsLoopKid, glsLastKid, decide_eq_false_iff_not, Bool.true_eq_false, false_implies,
    and_true] at hsk
  obtain ⟨h1, h2, -⟩ := hok
  obtain ⟨hr2, hG2⟩ := h2 rfl
  -- the loop's results, its last run and next slot
  have hL1 : ∃ L1, GOut S xs o 0 (4 * n) eL eR ec L1 d1 ∧
      (if decide (0 < n) = true then o1.2 else []) = L1 ∧ (decide (0 < n) = true → o1.1 = []) ∧
      (0 < n → gkSlotE S xs o (4 * n) eL ec (prevT et [o1]) ∈ d1 ∧
        (prevT et [o1], cellsList (gkSl S xs o (4 * n + 1 - o)).1.state) ∈ L1) ∧
      (n = 0 → prevT et [o1] = et) := by
    by_cases hn0 : 0 < n
    · obtain ⟨hr1, hG1⟩ := h1 (by simpa using hn0)
      obtain ⟨k, hk⟩ : ∃ k, 4 * n = k + 1 := ⟨4 * n - 1, by omega⟩
      refine ⟨o1.2, hG1, by simp [hn0], fun _ => hr1, fun _ => ?_, fun h => absurd h (by omega)⟩
      rw [hk] at hG1
      obtain ⟨t, hlast, hslot⟩ := gOut_last hG1
      have ht : prevT et [o1] = t := by simp [prevT, hlast]
      rw [ht]
      refine ⟨by simpa [hk] using hslot, ?_⟩
      have := List.mem_of_getLast? hlast
      rw [gkNext_eq, show 0 + k + 1 + 1 - o = 4 * n + 1 - o by omega] at this
      exact this
    · obtain ⟨e1, e2⟩ := hsk hn0
      have hn0' : n = 0 := by omega
      refine ⟨[], ?_, by simp [hn0], fun h => absurd (by simpa using h) hn0, fun h => absurd h hn0,
        fun _ => by simp [prevT, e1]⟩
      rw [hn0', e2]
      exact gOut_nil 0 eL eR ec
  obtain ⟨L1, hG1, hT1, hr1, hpl, hp0⟩ := hL1
  set LinC := gkLinR S xs o eL eP ec et 0 (4 * n + r) with hLinC
  -- the words each callee reads
  have hpre : ∀ q ∈ gkLinR S xs o eL eP ec et 0 (4 * n), q ∈ LinC := by
    intro q hq
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · rw [h0] at hq; simp [gkLinR] at hq
    · obtain ⟨k, hk⟩ : ∃ k, 4 * n = k + 1 := ⟨4 * n - 1, by omega⟩
      rw [hLinC, hk, gkLinR_add]
      rw [hk] at hq
      exact List.mem_append_left _ hq
  have hm1 : ∀ q ∈ gkLinR S xs o eL eP ec et 0 (4 * n) ++ d1, q ∈ LinC ++ (d1 ++ d2) := by
    intro q hq
    rcases List.mem_append.mp hq with h | h
    · exact List.mem_append_left _ (hpre q h)
    · exact List.mem_append_right _ (List.mem_append_left _ h)
  have hm2 : ∀ q ∈ gkLinR S xs o eL eP ec (prevT et [o1]) (4 * n) r ++ d2,
      q ∈ LinC ++ (d1 ++ d2) ∨ (0 < n ∧ q ∈ o1.2) := by
    intro q hq
    rcases List.mem_append.mp hq with h | h
    · rcases Nat.eq_zero_or_pos n with h0 | h0
      · rw [hp0 h0, h0] at h
        rw [hLinC, h0]
        exact Or.inl (List.mem_append_left _ (by simpa using h))
      · obtain ⟨r', hr'⟩ : ∃ r', r = r' + 1 := by
          rcases Nat.eq_zero_or_pos r with hr0 | hr0
          · rw [hr0] at h; simp [gkLinR] at h
          · exact ⟨r - 1, by omega⟩
        rw [hr'] at h
        obtain ⟨k, hk⟩ : ∃ k, 4 * n = k + 1 := ⟨4 * n - 1, by omega⟩
        have hS : ∀ q ∈ gkLinS S xs o eL eP ec (4 * n) (r' + 1), q ∈ LinC := by
          intro q hq
          rw [hLinC, hr', hk, gkLinR_add]
          exact List.mem_append_right _ (by rw [← hk]; simpa using hq)
        rw [gkLinR, gkLin_split] at h
        simp only [List.cons_append, List.mem_cons] at h
        rcases h with rfl | rfl | h
        · exact Or.inl (List.mem_append_right _ (List.mem_append_left _ (hpl h0).1))
        · have := (hpl h0).2
          simp only [h0, decide_true, ↓reduceIte] at hT1
          exact Or.inr ⟨h0, hT1 ▸ this⟩
        · exact Or.inl (List.mem_append_left _ (hS _ (by simpa [gkLinS, gkLinT] using h)))
    · exact Or.inl (List.mem_append_right _ (List.mem_append_right _ h))
  refine ⟨⟨rfl, ?_⟩, fun rd _ _ _ hLin hDem hTO => ⟨?_, ?_, σ, hpar, ?_, ?_, rfl, rfl,
    by rw [hadd]; simp, fun i hi => by obtain ⟨_, hq, _⟩ := hi; simp at hq, ?_, by rw [hlds]; simp, trivial⟩⟩
  · simp only [atAllO, KidO.at, glsLoopKid, glsLastKid, takenOuts, ↓reduceIte, List.append_nil, hT1,
      List.flatten_cons, List.flatten_nil, List.nil_append]
    exact gOut_append hG1 (by simpa using hG2)
  · -- the callees' words are in memory
    simp only [atAllO, KidO.at, glsLoopKid, glsLastKid, Kid.lins, List.flatMap_cons, List.flatMap_nil,
      List.append_nil] at hTO ⊢
    intro q hq
    rcases List.mem_append.mp hq with h | h
    · rcases List.mem_append.mp (hm1 q h) with h' | h'
      · exact hLin q h'
      · exact hDem q (by simpa using h')
    · rcases hm2 q h with h' | ⟨h0, h'⟩
      · rcases List.mem_append.mp h' with h' | h'
        · exact hLin q h'
        · exact hDem q (by simpa using h')
      · exact hTO q (List.mem_append_left _ (by simpa [h0] using h'))
  · -- the callees read their caller's words, its demand and the loop's runs
    simp only [atAllO, KidO.at, glsLoopKid, glsLastKid, RegionsOk, List.nil_append]
    refine ⟨fun _ i hi => Or.inl ?_, fun _ i hi => ?_, trivial⟩
    · have := regionL_sub hm1 hi
      rw [regionL_append_eq] at this
      rcases this with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl (by simpa using h))
    · obtain ⟨q, hq, hqi⟩ := hi
      rcases hm2 q hq with h' | ⟨h0, h'⟩
      · rcases List.mem_append.mp h' with h' | h'
        · exact Or.inl (Or.inl ⟨q, h', hqi⟩)
        · exact Or.inl (Or.inr (Or.inl ⟨q, by simpa using h', hqi⟩))
      · exact Or.inr (Or.inr ⟨by simpa using h0, ⟨q, h', hqi⟩⟩)
  · -- the dispatch's selector
    intro s hs
    simp only [glcLsBody, List.dropLast, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | trivial
      | exact ⟨r, by simp; omega, by omega, hrg⟩
  · -- the body
    rw [hbody, glcLsBody]
    simp only [Stmt.HoldsList, Stmt.Holds, Atom.Holds, List.map_cons, List.map_nil]
    refine ⟨by simp [hσdef, glsσ, word_one], by simp [hσdef, glsσ, hargs], by simp [hσdef, glsσ, word_one], ?_,
      fun _ => trivial, by simp [hσdef, glsσ, hargs], by simp [hσdef, glsσ], ⟨r, by simp; omega, hrg, trivial⟩,
      by simp [hσdef, glsσ, word_zero], by simp [hσdef, glsσ]⟩
    simp only [hσdef, glsσ]; norm_num
    exact isInK_add glc_isInK_one (gen_pow_isInK _)
  · -- the calls
    rw [gls_flatCalls]
    simp only [atAllO, KidO.at, glsLoopKid, glsLastKid, CallsMatch, List.nil_append, List.map_cons, List.map_nil]
    have htk' : decide (σ (.n (valf% «gkr_layers» "s0#1")) ≠ 0) = decide (0 < n) := by simp only [decide_eq_decide]; exact htk
    refine ⟨trivial, htk', fun ht => ⟨?_, by rw [hr1 ht]⟩, ?_, trivial, fun _ => ⟨?_, ?_⟩, trivial⟩
    · simp [hσdef, glsσ, hargs, glslA]
    · rw [hlog]
      interval_cases r <;> rfl
    · simp [hσdef, glsσ, hargs, glc_pow4]
    · rw [hr2]; simp [hσdef, glsσ]

end
end LeanVM.Guest.B1.Tables
