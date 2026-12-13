/-
  Guest.Functions.Gkr.GlLoopP

  A radix-four layer's loop `gkr_layer__L{p}_L{o}_loop0` complete and placed: iteration `k` keeps
  the state after its eight rounds in a run of its frame, and the next round record points at it.
-/

module

public import Guest.Functions.KeccakGkr.LoopRuns
public import Guest.Functions.Gkr.GlC
public import Guest.Memory.LiftPure
import Guest.Functions.Tables.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# A layer's loop, placed

The eight loops share one body: `glLA`, then the guarded call of the next iteration and the
return (`glLoop_body`). In layer `j = 4m + p`, iteration `k < m` reads round record `k` at
`hE + 3k` (a pointer `a` to the run of `glSt k`, the state after `2p + 8k` rounds of the step, the
cursor and the claim), runs eight rounds on the step's words at `ec`, their eq factors in the point
row at `rowE + 2p + 8k`, their challenges stored `42` cells on, keeps the state after them in a run
of its frame and writes round record `k + 1`, its pointer that run's address (`glRecW`, `glRecs`,
`glLoopLin`).

* `glIter_placed`: iteration `k` on a valuation of its relation (`glLoop_sem`, `glIter_complete`):
  its atoms hold, its guard, next argument and run's address, its loads in its words or its run;
* `glLoop_completeAtDem`: the loop from `g^0` to `x_m = g^m` complete and placed, returning its
  iterations' runs (`loopOut`), by `loopRuns_completeAtLR`.
-/

namespace LeanVM.Guest.Functions.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Functions
open LeanVM.Guest.Memory
open LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.Functions.Main (MemL RegionL)
open LeanVM.Guest.Functions.VerifySub (ptr ptr_add ptr_mul_gen_limb loopBody loopParams loopOut
  loopRuns_completeAtLR)
open Common.Parameters
open Common

@[expose] public section

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ}

/-! ## Small facts -/

theorem gl_mem_blockAtoms {a : Atom} : ∀ {ss : List Stmt}, Stmt.atom a ∈ ss → a ∈ Lift.blockAtoms ss
  | [], h => absurd h (by simp)
  | s :: ss, h => by
    rcases List.mem_cons.mp h with rfl | h
    · simp [Lift.blockAtoms, Lift.stmtAtoms]
    · simp [Lift.blockAtoms, gl_mem_blockAtoms h]

/-- The statement at index `i` of a list, compared structurally, is in it. -/
theorem gl_mem_of_eqb {l : List Stmt} {s : Stmt} (i : ℕ)
    (h : (l[i]?.map fun t ↦ stmtEqb t s) = some true) : s ∈ l := by
  cases hl : l[i]? with
  | none => rw [hl] at h; exact absurd h (by simp)
  | some t =>
    rw [hl, Option.map_some, Option.some.injEq] at h
    rw [← stmtEqb_sound h]
    exact List.mem_of_getElem? hl

theorem gl_ptr_limb (b off : ℕ) : (ptr b).limb 0 * addressOfIndex off = addressOfIndex (b + off) := by
  simpa using ptr_mul_gen_limb b 0 off

theorem gl_regionL {L : Main.Layout} {b : ℕ} {xs : List E} (hq : (b, xs) ∈ L) {i : ℕ} (h1 : b ≤ i)
    (h2 : i < b + xs.length) : RegionL L i :=
  ⟨(b, xs), hq, h1, h2⟩

theorem gl_ptrAt_cells {rd : Reader} {q : E} {S : KeccakState} (hq : ReadsAt rd q (cellsList S)) :
    PtrAt rd q S := by
  intro j hj
  interval_cases j
  exacts [hq 8 (by simp [cellsList]), hq 9 (by simp [cellsList]), hq 10 (by simp [cellsList]),
    hq 11 (by simp [cellsList]), hq 12 (by simp [cellsList])]

theorem gl_stateAt_cells {rd : Reader} {q : E} {S : KeccakState} (hq : ReadsAt rd q (cellsList S)) :
    StateAt rd q S :=
  ⟨(hq 0 (by simp [cellsList])).1, fun k hk w hw => by
    have := (hq k (by simpa [cellsList] using hk)).2
    rw [hw.2] at this
    rw [Option.some.inj this]
    interval_cases k <;> rfl⟩

/-- A run at `ptr b` read from `ptr (b + k)` on. -/
theorem gl_readsAt_ptr {rd : Reader} {b k : ℕ} {ws : List E} :
    ReadsAt rd (ptr (b + k)) ws ↔ ∀ i (hi : i < ws.length), LoadHolds rd (ptr b) (k + i) ws[i] := by
  rw [ptr_add]
  exact tbReadsAt_gen_pow_mul

theorem gl_st'_point_length {D : GkStepD} {s : Fs} {st : GkrState} (hcl : D.cs.length = st.point.length) :
    (D.st' s st 2).point.length = 2 + st.point.length := by
  show (D.ys s st 2 ++ (D.run s st).1).length = _
  rw [List.length_append, tb_ys_length, GkStepD.run, tb_gkrRun_length _ _ _ _ hcl]

theorem gl_xs_length {D : GkStepD} (h4 : ∀ c ∈ D.cs, c.length = 4) : 4 * D.cs.length ≤ D.xs.length := by
  rw [GkStepD.xs, List.length_append, flatten_length_four h4]
  omega

/-! ## The loops' body -/

/-- The eight loops' body before the guarded call of the next iteration and the return. -/
noncomputable def glLA : List Stmt := (glLoopFn 0 0).body.take 256

private theorem glLoop_bodyB : ∀ p < 4, ∀ o < 2,
    stmtsEqb (glLoopFn p o).body (loopBody glLA 344 346 (glLoopName p o)) = true := by
  decide +kernel

theorem glLoop_body {p o : ℕ} (hp : p < 4) (ho : o < 2) :
    (glLoopFn p o).body = loopBody glLA 344 346 (glLoopName p o) :=
  stmtsEqb_sound (glLoop_bodyB p hp o ho)

private theorem glLoop_paramsB : ∀ p < 4, ∀ o < 2, (glLoopFn p o).params = loopParams := by
  decide +kernel

theorem glLoop_params {p o : ℕ} (hp : p < 4) (ho : o < 2) : (glLoopFn p o).params = loopParams :=
  glLoop_paramsB p hp o ho

private theorem glLoop_loopB : ∀ p < 4, ∀ o < 2, coreProgram.loop (glLoopName p o) = true := by
  decide +kernel

theorem glLA_atoms : AllAtoms glLA := by
  have h : glLA.all (fun s ↦ match s with | .atom _ => true | _ => false) = true := by
    decide +kernel
  intro s hs
  have := List.all_eq_true.mp h s hs
  cases s with
  | atom a => exact ⟨a, rfl⟩
  | _ => simp at this

theorem glLA_addrS : glLA.filterMap Main.Stmt.addrS = [(.n 339, .n 312)] := by decide +kernel

theorem glLA_allocSz : glLA.filterMap Main.Stmt.allocSz = [] := by decide +kernel

theorem glLA_noLoadIte : glLA.all noLoadIte = true := by decide +kernel

theorem glLA_run : Stmt.atom (.frameAddr (.n 339) (vRun 312 13)) ∈ glLA :=
  gl_mem_of_eqb 245 (by decide +kernel)

/-- The loops' loads: the record (`8`), the cursor's words (`15`), the capacity through the
record's pointer (`14`), the eq factors (`12`) and the challenges' cells (`13`). -/
def glLoadB (q : V × ℕ) : Bool :=
  (decide (q.1 = .n 8) && decide (q.2 < 6)) || (decide (q.1 = .n 15) && decide (q.2 < 32)) ||
    (decide (q.1 = .n 14) && decide (8 ≤ q.2) && decide (q.2 < 13)) ||
    (decide (q.1 = .n 12) && decide (q.2 < 8)) || (decide (q.1 = .n 13) && decide (q.2 < 8))

theorem glLA_loads : (glLA.filterMap Stmt.loadS).all glLoadB = true := by decide +kernel

/-! ## Round records -/

section
variable (s : Fs) (st : GkrState) (D : GkStepD) (p ec : ℕ)

/-- The state after the head's `2p` rounds and `k` iterations' eight. -/
noncomputable def glSt (k : ℕ) : KeccakState := (gkRunL s st D (2 * p + 8 * k)).2.2.state

/-- Round record `k`: a pointer to the run at `t`, the cursor past the words of `2p + 8k` rounds,
the claim after them. -/
noncomputable def glRecW (k t : ℕ) : List E :=
  [ptr t, ptr ec * gen ^ (4 * (2 * p + 8 * k)), (gkRunL s st D (2 * p + 8 * k)).2.1]

end

/-- The round records `k` to `m` iteration `k` of the loop `f` sees: record `k` pointing at `a`,
record `k + 1 + i` at the run of iteration `k + i`, its frame `i` frames on from `fp`. -/
noncomputable def glRecs (fs : FnId → ℕ) (cert : FnId → V → ℕ) (f : FnId) (s : Fs) (st : GkrState)
    (D : GkStepD) (p ec m k a fp : ℕ) : List E :=
  glRecW s st D p ec k a ++ (List.range (m - k)).flatMap fun i ↦
    glRecW s st D p ec (k + 1 + i) (fp + i * fs f + cert f (.n 312))

section
variable {f : FnId} {s : Fs} {st : GkrState} {D : GkStepD} {p ec m : ℕ}

theorem glRecs_succ {k : ℕ} (hk : k < m) (a fp : ℕ) :
    glRecs fs cert f s st D p ec m k a fp = glRecW s st D p ec k a ++
      glRecs fs cert f s st D p ec m (k + 1) (fp + cert f (.n 312)) (fp + fs f) := by
  unfold glRecs
  congr 1
  rw [show m - k = m - (k + 1) + 1 by omega, List.range_succ_eq_map, List.flatMap_cons,
    List.flatMap_map]
  congr 1
  · simp
  · congr 1
    funext i
    rw [show k + 1 + Nat.succ i = k + 1 + 1 + i by omega,
      show fp + Nat.succ i * fs f + cert f (.n 312) = fp + fs f + i * fs f + cert f (.n 312) by
        rw [Nat.succ_mul]; ring]

theorem glRecs_length : ∀ (d k : ℕ), m - k = d → ∀ a fp,
    (glRecs fs cert f s st D p ec m k a fp).length = 3 * (d + 1)
  | 0, k, h, a, fp => by
    unfold glRecs
    rw [h]
    rfl
  | d + 1, k, h, a, fp => by
    rw [glRecs_succ (by omega), List.length_append, glRecs_length d (k + 1) (by omega)]
    simp [glRecW]
    ring

end

/-- **Iteration `k`'s words in its caller's memory**: the run at `a` of `glSt k`, the records `k`
to `m` from `hE + 3k` (`glRecs`), the step's words at `ec`, the point row at `rowE` and the next
row at `rowE + 40`. -/
noncomputable def glLoopLin (fs : FnId → ℕ) (cert : FnId → V → ℕ) (f : FnId) (s : Fs) (st : GkrState)
    (D : GkStepD) (p m hE ec rowE : ℕ) (nrow : List E) (k a fp : ℕ) : Main.Layout :=
  [(a, cellsList (glSt s st D p k)), (hE + 3 * k, glRecs fs cert f s st D p ec m k a fp), (ec, D.xs),
    (rowE, st.point), (rowE + 40, nrow)]

/-! ## An iteration -/

section
variable {s : Fs} {st : GkrState} {D : GkStepD} {p o m : ℕ}

/-- **Iteration `k`, placed**: on a memory holding its words and its run, a valuation of its
relation has its atoms holding, its guard and next argument, its run's address, and its loads in
its words or its run. -/
theorem glIter_placed (hp : p < 4) (ho : o < 2) (hcl : D.cs.length = st.point.length)
    (h4 : ∀ c ∈ D.cs, c.length = 4) (hlen : 2 * p + 8 * m ≤ st.point.length) (hE ec rowE : ℕ)
    {nrow : List E} (hnrow : ∃ rest, nrow = (D.st' s st 2).point ++ rest) (tabs : E) :
    ∀ k < m, ∀ a fp rd, MemL rd (glLoopLin fs cert (glLoopName p o) s st D p m hE ec rowE nrow k a fp) →
      ReadsAt rd (ptr (fp + cert (glLoopName p o) (.n 312))) (cellsList (glSt s st D p (k + 1))) →
      ∃ σ : Val, loopParams.map σ = [gen ^ k, gen ^ m, ptr hE, ptr (rowE + 2 * p),
          ptr (rowE + 42 + 2 * p), tabs] ∧
        (∀ x, Stmt.atom x ∈ glLA → x.Holds rd σ) ∧ σ (.n 344) = gen ^ k * gen + gen ^ m ∧
        σ (.n 346) = gen ^ k * gen ∧ σ (.n 339) = ptr (fp + cert (glLoopName p o) (.n 312)) ∧
        ∀ q ∈ glLA.filterMap Stmt.loadS, ∃ i, (σ q.1).limb 0 * addressOfIndex q.2 = addressOfIndex i ∧
          (RegionL (glLoopLin fs cert (glLoopName p o) s st D p m hE ec rowE nrow k a fp) i ∨
            RegionL [(fp + cert (glLoopName p o) (.n 312), cellsList (glSt s st D p (k + 1)))] i) := by
  intro k hk a fp rd hL hrun
  set f := glLoopName p o with hf
  set Lin := glLoopLin fs cert f s st D p m hE ec rowE nrow k a fp with hLin
  set t' := fp + cert f (.n 312) with ht'
  obtain ⟨rest, rfl⟩ := hnrow
  -- the words
  have mA : (a, cellsList (glSt s st D p k)) ∈ Lin := .head _
  have mR : (hE + 3 * k, glRecs fs cert f s st D p ec m k a fp) ∈ Lin := .tail _ (.head _)
  have mC : (ec, D.xs) ∈ Lin := .tail _ (.tail _ (.head _))
  have mP : (rowE, st.point) ∈ Lin := .tail _ (.tail _ (.tail _ (.head _)))
  have mN : (rowE + 40, (D.st' s st 2).point ++ rest) ∈ Lin := .tail _ (.tail _ (.tail _ (.tail _ (.head _))))
  have hra : ReadsAt rd (ptr a) (cellsList (glSt s st D p k)) := hL _ mA
  have hrec : ReadsAt rd (ptr (hE + 3 * k)) (glRecs fs cert f s st D p ec m k a fp) := hL _ mR
  have hcur : ReadsAt rd (ptr ec) D.xs := hL _ mC
  have hrow : ReadsAt rd (ptr rowE) st.point := hL _ mP
  have hnr : ReadsAt rd (ptr (rowE + 40)) ((D.st' s st 2).point ++ rest) := hL _ mN
  have hwc : ReadsAt rd (ptr ec) D.cs.flatten := (tbReadsAt_append.mp hcur).1
  have hnrow : ReadsAt rd (ptr rowE * gen ^ 40) (D.st' s st 2).point := by
    rw [← ptr_add]; exact (tbReadsAt_append.mp hnr).1
  -- records `k` and `k + 1`
  have erec : glRecs fs cert f s st D p ec m k a fp = glRecW s st D p ec k a ++
      (glRecW s st D p ec (k + 1) t' ++ (List.range (m - (k + 1))).flatMap fun i ↦
        glRecW s st D p ec (k + 1 + 1 + i) (fp + fs f + i * fs f + cert f (.n 312))) := by
    rw [glRecs_succ hk]
    rfl
  have hrec' := hrec
  rw [erec] at hrec'
  obtain ⟨hr0, hr1⟩ := tbReadsAt_append.mp hrec'
  have hr1' := (tbReadsAt_append.mp hr1).1
  have toH : ∀ j w, LoadHolds rd (ptr (hE + 3 * k)) j w → LoadHolds rd (ptr hE) (3 * k + j) w :=
    fun j w h ↦ by rw [ptr_add, loadHolds_mul_gen_pow] at h; exact h
  have toH1 : ∀ j w, LoadHolds rd (ptr (hE + 3 * k) * gen ^ (glRecW s st D p ec k a).length) j w →
      LoadHolds rd (ptr hE) (3 * k + (3 + j)) w :=
    fun j w h ↦ toH _ _ ((loadHolds_mul_gen_pow _ _ _ _ _).mp h)
  have R0 : LoadHolds rd (ptr hE) (3 * k) (ptr a) := toH 0 _ (hr0 0 (by simp [glRecW]))
  have R1 : LoadHolds rd (ptr hE) (3 * k + 1) (ptr ec * gen ^ (4 * (2 * p + 8 * k))) :=
    toH 1 _ (hr0 1 (by simp [glRecW]))
  have R2 : LoadHolds rd (ptr hE) (3 * k + 2) (gkRunL s st D (2 * p + 8 * k)).2.1 :=
    toH 2 _ (hr0 2 (by simp [glRecW]))
  have R3 : LoadHolds rd (ptr hE) (3 * k + 3) (ptr t') := toH1 0 _ (hr1' 0 (by simp [glRecW]))
  have R4 : LoadHolds rd (ptr hE) (3 * k + 4) (ptr ec * gen ^ (4 * (2 * p + 8 * (k + 1)))) :=
    toH1 1 _ (hr1' 1 (by simp [glRecW]))
  have R5 : LoadHolds rd (ptr hE) (3 * k + 5) (gkRunL s st D (2 * p + 8 * (k + 1))).2.1 :=
    toH1 2 _ (hr1' 2 (by simp [glRecW]))
  -- the rounds
  have hL8 : 2 * p + 8 * k + 8 ≤ st.point.length := by omega
  obtain ⟨il, il', i4, iw, ie, ic⟩ := seg_mem (s := s) hcl h4 (a := 2 * p + 8 * k) (n := 8) hL8 hwc hrow
    hnrow
  have hsg := (gkSeg_facts (s := s) hcl hL8).1
  rw [gkSeg_eq] at hsg ic
  have hI : GlItM rd (ptr hE) (ptr (rowE + 2 * p)) (ptr (rowE + 42 + 2 * p)) k := by
    refine ⟨ptr a, ptr ec * gen ^ (4 * (2 * p + 8 * k)), (gkRunL s st D (2 * p + 8 * k)).2.1, ptr t',
      (D.cs.drop (2 * p + 8 * k)).take 8, (st.point.drop (2 * p + 8 * k)).take 8, glSt s st D p k, il,
      by rw [← il']; exact il, i4, R0, gl_ptrAt_cells hra, R1, R2, iw, ?_, ?_, R3, ?_, ?_, ?_⟩
    · rw [ptr_add, mul_assoc, ← pow_add]; exact ie
    · rw [show rowE + 42 + 2 * p = rowE + (42 + 2 * p) by ring, ptr_add, mul_assoc, ← pow_add,
        Nat.add_assoc]
      exact ic
    · unfold glSt
      rw [hsg]
      have e : 2 * p + 8 * k + 8 = 2 * p + 8 * (k + 1) := by ring
      rw [e]
      exact gl_stateAt_cells hrun
    · rw [mul_assoc, ← pow_add, show 4 * (2 * p + 8 * k) + 32 = 4 * (2 * p + 8 * (k + 1)) by ring]
      exact R4
    · unfold glSt
      rw [hsg, show 2 * p + 8 * k + 8 = 2 * p + 8 * (k + 1) by ring]
      exact R5
  -- the valuation
  have hV := glIter_complete (C := fun _ _ _ ↦ True) (nm := f) (tabs := tabs) (gen_pow_isInK m) hI fun _ ↦ trivial
  obtain ⟨σ, hpar, hH⟩ := (glLoop_sem p o hp ho _ rd _ _ _ _ _ _).mpr hV
  rw [glLoop_body hp ho, loopBody, holdsList_append] at hH
  have hA : ∀ x, Stmt.atom x ∈ glLA → x.Holds rd σ := ((holdsList_atoms glLA_atoms _ _).1 hH).1
  rw [glLoop_params hp ho] at hpar
  have hpar' := hpar
  simp only [loopParams, List.map_cons, List.map_nil, List.cons.injEq] at hpar'
  obtain ⟨p0, p1, p2, p3, p4, -, -⟩ := hpar'
  have m6 : σ (.n 6) = σ (.n 0) * σ (.n 0) := hA (.mul (.n 6) (.n 0) (.n 0)) (gl_mem_of_eqb 0 (by decide +kernel))
  have m7 : σ (.n 7) = σ (.n 6) * σ (.n 0) := hA (.mul (.n 7) (.n 6) (.n 0)) (gl_mem_of_eqb 1 (by decide +kernel))
  have m8 : σ (.n 8) = σ (.n 2) * σ (.n 7) := hA (.mul (.n 8) (.n 2) (.n 7)) (gl_mem_of_eqb 2 (by decide +kernel))
  have m9 : σ (.n 9) = σ (.n 0) * σ (.n 0) := hA (.mul (.n 9) (.n 0) (.n 0)) (gl_mem_of_eqb 3 (by decide +kernel))
  have m10 : σ (.n 10) = σ (.n 9) * σ (.n 9) := hA (.mul (.n 10) (.n 9) (.n 9)) (gl_mem_of_eqb 4 (by decide +kernel))
  have m11 : σ (.n 11) = σ (.n 10) * σ (.n 10) := hA (.mul (.n 11) (.n 10) (.n 10)) (gl_mem_of_eqb 5 (by decide +kernel))
  have m12 : σ (.n 12) = σ (.n 3) * σ (.n 11) := hA (.mul (.n 12) (.n 3) (.n 11)) (gl_mem_of_eqb 6 (by decide +kernel))
  have m13 : σ (.n 13) = σ (.n 4) * σ (.n 11) := hA (.mul (.n 13) (.n 4) (.n 11)) (gl_mem_of_eqb 7 (by decide +kernel))
  have l14 : LoadHolds rd (σ (.n 8)) 0 (σ (.n 14)) := hA (.load (.n 14) (.n 8) 0) (gl_mem_of_eqb 8 (by decide +kernel))
  have l15 : LoadHolds rd (σ (.n 8)) 1 (σ (.n 15)) := hA (.load (.n 15) (.n 8) 1) (gl_mem_of_eqb 9 (by decide +kernel))
  have l339 : LoadHolds rd (σ (.n 8)) 3 (σ (.n 339)) := hA (.load (.n 339) (.n 8) 3) (gl_mem_of_eqb 246 (by decide +kernel))
  have c342 : σ (.n 342) = word 2 0 := hA (.const (.n 342) (word 2 0)) (gl_mem_of_eqb 251 (by decide +kernel))
  have m343 : σ (.n 343) = σ (.n 0) * σ (.n 342) := hA (.mul (.n 343) (.n 0) (.n 342)) (gl_mem_of_eqb 252 (by decide +kernel))
  have a344 : σ (.n 344) = σ (.n 343) + σ (.n 1) := hA (.add (.n 344) (.n 343) (.n 1)) (gl_mem_of_eqb 253 (by decide +kernel))
  have c345 : σ (.n 345) = word 2 0 := hA (.const (.n 345) (word 2 0)) (gl_mem_of_eqb 254 (by decide +kernel))
  have m346 : σ (.n 346) = σ (.n 0) * σ (.n 345) := hA (.mul (.n 346) (.n 0) (.n 345)) (gl_mem_of_eqb 255 (by decide +kernel))
  -- the pointers
  have P8 : σ (.n 8) = ptr (hE + 3 * k) := by
    rw [m8, m7, m6, p2, p0, ptr_add]; ring
  have P11 : σ (.n 11) = gen ^ (8 * k) := by rw [m11, m10, m9, p0]; ring
  have P12 : σ (.n 12) = ptr (rowE + 2 * p + 8 * k) := by rw [m12, P11, p3, ptr_add (rowE + 2 * p)]
  have P13 : σ (.n 13) = ptr (rowE + 42 + 2 * p + 8 * k) := by
    rw [m13, P11, p4, ptr_add (rowE + 42 + 2 * p)]
  have P14 : σ (.n 14) = ptr a := by
    rw [P8] at l14
    exact loadHolds_unique l14 (by rw [ptr_add]; exact (loadHolds_mul_gen_pow _ _ _ _ _).mpr R0)
  have P15 : σ (.n 15) = ptr (ec + 4 * (2 * p + 8 * k)) := by
    rw [P8] at l15
    rw [ptr_add]
    exact loadHolds_unique l15 (by rw [ptr_add]; exact (loadHolds_mul_gen_pow _ _ _ _ _).mpr R1)
  have P339 : σ (.n 339) = ptr t' := by
    rw [P8] at l339
    exact loadHolds_unique l339 (by rw [ptr_add]; exact (loadHolds_mul_gen_pow _ _ _ _ _).mpr R3)
  refine ⟨σ, hpar, hA, by rw [a344, m343, c342, word_gen, p0, p1], by rw [m346, c345, word_gen, p0],
    P339, fun q hq ↦ ?_⟩
  -- the loads
  have hb := List.all_eq_true.mp glLA_loads q hq
  have hxl := gl_xs_length (D := D) h4
  have hnl := gl_st'_point_length (s := s) hcl
  have hRl := glRecs_length (fs := fs) (cert := cert) (f := f) (s := s) (st := st) (D := D) (p := p)
    (ec := ec) (m := m) (m - k) k rfl a fp
  simp only [glLoadB, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, or_assoc, and_assoc] at hb
  rcases hb with ⟨e, h⟩ | ⟨e, h⟩ | ⟨e, h1, h⟩ | ⟨e, h⟩ | ⟨e, h⟩ <;> rw [e]
  · exact ⟨_, by rw [P8, gl_ptr_limb], Or.inl (gl_regionL mR (by omega) (by omega))⟩
  · exact ⟨_, by rw [P15, gl_ptr_limb], Or.inl (gl_regionL mC (by omega) (by omega))⟩
  · exact ⟨_, by rw [P14, gl_ptr_limb], Or.inl (gl_regionL mA (by omega)
      (by rw [show (cellsList (glSt s st D p k)).length = 13 from rfl]; omega))⟩
  · exact ⟨_, by rw [P12, gl_ptr_limb], Or.inl (gl_regionL mP (by omega) (by omega))⟩
  · exact ⟨_, by rw [P13, gl_ptr_limb], Or.inl (gl_regionL mN (by omega)
      (by rw [List.length_append, hnl]; omega))⟩

/-! ## The loop -/

/-- **The loop, complete and placed**: from `g^0` to `x_m = g^m`, `1 ≤ m`, its first record
pointing at the run at `a`, it returns its `m` iterations' runs (`loopOut`), within its `m` frames
and the phantom frame of its tail. -/
theorem glLoop_completeAtDem (hfit : Lift.RunsFit fs cert) (κ : ℕ) (hp : p < 4) (ho : o < 2)
    (hcl : D.cs.length = st.point.length) (h4 : ∀ c ∈ D.cs, c.length = 4) (hm1 : 0 < m)
    (hm : m < 2 ^ 64 - 1) (hlen : 2 * p + 8 * m ≤ st.point.length) (hE ec rowE : ℕ) {nrow : List E}
    (hnrow : ∃ rest, nrow = (D.st' s st 2).point ++ rest) (tabs : E) (a : ℕ) :
    CompleteAtDem fs cert κ (glLoopName p o)
      (glLoopLin fs cert (glLoopName p o) s st D p m hE ec rowE nrow 0 a)
      [1, gen ^ m, ptr hE, ptr (rowE + 2 * p), ptr (rowE + 42 + 2 * p), tabs]
      (fun fp rets Lout Ldem ↦ (rets = [] ∧ Lout = loopOut fs cert (glLoopName p o) 312 (glSt s st D p) m 0 fp) ∧
        Ldem = [])
      (fun _ _ ↦ True) (m * fs (glLoopName p o) + fs (tailKey (glLoopName p o))) := by
  have hrun : cert (glLoopName p o) (.n 312) + 13 ≤ fs (glLoopName p o) := by
    have := hfit _ _ (glLoop_find p o hp ho) _ _ _ (by
      rw [glLoop_body hp ho, loopBody]
      exact gl_mem_blockAtoms (List.mem_append_left _ glLA_run))
    simpa using this
  have h := loopRuns_completeAtLR (glLoop_find p o hp ho) (glLoop_loopB p hp o ho) κ
    (glLoop_body hp ho) (glLoop_params hp ho) glLA_atoms glLA_run glLA_addrS glLA_allocSz glLA_noLoadIte
    hrun hm (ptr hE) (ptr (rowE + 2 * p)) (ptr (rowE + 42 + 2 * p)) tabs (glSt s st D p)
    (glLoopLin fs cert (glLoopName p o) s st D p m hE ec rowE nrow)
    (glIter_placed hp ho hcl h4 hlen hE ec rowE hnrow tabs) ?_ ?_ 0 (by omega) a
  · have h' := completeAt_ofLRDem (B := m * fs (glLoopName p o) + fs (tailKey (glLoopName p o))) h
      (fun x hx ↦ by simpa using hx)
    simpa using h'
  · -- the next iteration's words
    intro k hk a fp rd hL hR q hq
    simp only [glLoopLin, List.mem_cons, List.not_mem_nil, or_false] at hq
    have hr : ReadsAt rd (ptr (hE + 3 * k)) (glRecs fs cert (glLoopName p o) s st D p ec m k a fp) :=
      hL _ (.tail _ (.head _))
    rw [glRecs_succ (by omega)] at hr
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact hR
    · have := (tbReadsAt_append.mp hr).2
      rwa [show (glRecW s st D p ec k a).length = 3 from rfl, ← ptr_add,
        show hE + 3 * k + 3 = hE + 3 * (k + 1) by ring] at this
    · exact hL _ (.tail _ (.tail _ (.head _)))
    · exact hL _ (.tail _ (.tail _ (.tail _ (.head _))))
    · exact hL _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
  · -- the next iteration's regions
    intro k hk a fp i hi
    obtain ⟨q, hq, h1, h2⟩ := hi
    simp only [glLoopLin, List.mem_cons, List.not_mem_nil, or_false] at hq
    have hl := glRecs_length (fs := fs) (cert := cert) (f := glLoopName p o) (s := s) (st := st) (D := D)
      (p := p) (ec := ec) (m := m) (m - (k + 1)) (k + 1) rfl (fp + cert (glLoopName p o) (.n 312))
      (fp + fs (glLoopName p o))
    have hl0 := glRecs_length (fs := fs) (cert := cert) (f := glLoopName p o) (s := s) (st := st) (D := D)
      (p := p) (ec := ec) (m := m) (m - k) k rfl a fp
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact Or.inr (gl_regionL (.head _) h1 h2)
    · refine Or.inl (gl_regionL (.tail _ (.head _)) (by dsimp only at h1; omega) ?_)
      dsimp only at h1 h2
      omega
    · exact Or.inl (gl_regionL (.tail _ (.tail _ (.head _))) h1 h2)
    · exact Or.inl (gl_regionL (.tail _ (.tail _ (.tail _ (.head _)))) h1 h2)
    · exact Or.inl (gl_regionL (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) h1 h2)

end

end
end LeanVM.Guest.Functions.Tables
