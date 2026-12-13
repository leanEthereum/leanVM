/-
  Guest.Functions.Gkr.GlAtD

  A radix-four layer `gkr_layer__L{p}_L{o}` complete and placed with demands: the round records and
  the next slot it writes into `verify_bus_gkr`'s buffers, the next slot's pointer the run of the
  step's last state it returns.
-/

module

public import Guest.Functions.Common.Demands
public import Guest.Functions.Gkr.GlC
public import Guest.Functions.Gkr.GlLayP
public import Guest.Memory.LiftPure
import Guest.Functions.Common.Vc
import Guest.Functions.Tables.Basic
import Guest.Value.FieldBits
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# A radix-four layer, placed with demands

Layer `j` at the parity `o` (`gkr_layer__L{j % 4}_L{o}`, `L = 2j + 2 - o` rounds) reads
`glLin`: its slot in `layers` at `g^eL` (its pointer `g^et`), the run at `et` of the sponge's
state, the point rows `j + 1` and `j + 2` of `gkr_pts` at `g^eP` (the next row with its zero at an
odd `o`) and the step's words at `g^ec`. It writes (`GlOutD`) the `j / 4 + 1` round records from
record `P` of `rounds` at `g^eR`, their pointers runs in its own tree, and the next slot, its pointer
the run `tN` of the step's last state, which it returns as its layout.

* `glRecA`, `glKid`, `glDem`: record `i`'s pointer (the head run, then the loop's iterations' runs),
  the call of the loop, the demand;
* `gkr_layer_completeAtDem`: complete with that demand, within its frame, its loop's `j / 4`
  iterations and the loop's phantom frame, by `completeAt_flatDem`: the valuation of the layer's
  relation (`gl_complete`) on the memory, its pointers pinned by the loads of the records and slots.
-/

namespace LeanVM.Guest.Functions.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Functions
open LeanVM.Guest.Memory
open LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.Functions.Main (MemL RegionL)
open LeanVM.Guest.Functions.VerifySub (ptr ptr_add loopOut cellsList_length)
open Common.Parameters
open Common

@[expose] public section

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ}

/-- **Layer `j`'s words in its caller's memory**: its slot (the pointer `g^et`, the cursor `g^ec`,
the values, the first record's position), the run at `et` of the sponge's state, the point row
`j + 1`, the next point row (and its zero at an odd `o`) and the step's words. -/
noncomputable def glLin (o j : ℕ) (s : Fs) (st : GkrState) (D : GkStepD) (P eL eP ec et : ℕ) : Main.Layout :=
  [(eL + 6 * (2 * j + 2 - o),
      [ofK (addressOfIndex et), ofK (addressOfIndex ec)] ++ st.values ++ [gen ^ (3 * P)]),
    (et, cellsList s.state),
    (eP + 40 * (j + 1), st.point),
    (eP + 40 * (j + 2), (D.st' s st 2).point ++ if o = 1 then [0] else []),
    (ec, D.xs)]

/-- **What layer `j` returns and writes**: nothing returned; the run at `tN` of the step's last
state its layout; its demand the `j / 4 + 1` round records from record `P` (their words its tree's)
and the next slot, its pointer `g^tN`. -/
def GlOutD (o j : ℕ) (s : Fs) (st : GkrState) (D : GkStepD) (P eL eR ec : ℕ) :
    List E → Main.Layout → Main.Layout → Prop :=
  fun rets Lout Ldem ↦ rets = [] ∧ ∃ (tN : ℕ) (ws : List E),
    Lout = [(tN, cellsList (D.s' s st 2).state)] ∧
    Ldem = [(eR + 3 * P, ws),
      (eL + 6 * (2 * j + 4 - o), [ofK (addressOfIndex tN), ofK (addressOfIndex ec) * gen ^ (4 * (2 * j + 2 - o) + 12)] ++
        (D.st' s st 2).values ++ [gen ^ (3 * (P + j / 4 + 1))])] ∧
    ws.length = 3 * (j / 4 + 1)

/-! ## Records, the loop's call, the demand -/

/-- Round record `i`'s pointer: the head run at `a`, then the run of the loop `f`'s iteration
`i - 1`, its frames from `fpL`. -/
def glRecA (fs : FnId → ℕ) (cert : FnId → V → ℕ) (f : FnId) (a fpL : ℕ) : ℕ → ℕ
  | 0 => a
  | i + 1 => fpL + i * fs f + cert f (.n 312)

/-- Layer `j`'s call of its loop at `x_m = g^m` (`j = 4m + p`), the head run at `a`. -/
noncomputable def glKid (fs : FnId → ℕ) (cert : FnId → V → ℕ) (p o m j : ℕ) (s : Fs) (st : GkrState)
    (D : GkStepD) (P eR eP ec : ℕ) (tabs : E) (a : ℕ) : KidDem :=
  ⟨glLoopName p o, decide (1 + gen ^ m ≠ 0),
    fun _ ↦ [1, gen ^ m, ptr (eR + 3 * P), ptr (eP + 40 * (j + 1) + 2 * p),
      ptr (eP + 40 * (j + 1) + 42 + 2 * p), tabs],
    fun ps ↦ glLoopLin fs cert (glLoopName p o) s st D p m (eR + 3 * P) ec (eP + 40 * (j + 1))
      ((D.st' s st 2).point ++ if o = 1 then [0] else []) 0 a (ps.getLastD 0),
    fun ps rets Lout Ldem ↦ (rets = [] ∧
      Lout = loopOut fs cert (glLoopName p o) 312 (glSt s st D p) m 0 (ps.getLastD 0)) ∧ Ldem = []⟩

/-- Layer `j`'s demand: the records from `P`, the head run at `a`, the loop's frames from `fpL`, and
the next slot, its pointer `g^tN`. -/
noncomputable def glDem (fs : FnId → ℕ) (cert : FnId → V → ℕ) (p o m j : ℕ) (s : Fs) (st : GkrState)
    (D : GkStepD) (P eL eR ec a fpL tN : ℕ) : Main.Layout :=
  [(eR + 3 * P, glRecs fs cert (glLoopName p o) s st D p ec m 0 a fpL),
    (eL + 6 * (2 * j + 4 - o), [ptr tN, ptr ec * gen ^ (4 * (2 * j + 2 - o) + 12)] ++
      (D.st' s st 2).values ++ [gen ^ (3 * (P + m + 1))])]

/-! ## Small facts -/

theorem gla_recA_succ (f : FnId) (a fpL i : ℕ) :
    glRecA fs cert f a fpL (i + 1) = glRecA fs cert f (fpL + cert f (.n 312)) (fpL + fs f) i := by
  cases i with
  | zero => simp [glRecA]
  | succ i => simp only [glRecA]; ring

/-- **The records, one at a time.** -/
theorem gla_recs_read {rd : Reader} {f : FnId} {s : Fs} {st : GkrState} {D : GkStepD} {p ec m hE : ℕ} :
    ∀ (d k a fp : ℕ), m - k = d → ReadsAt rd (ptr (hE + 3 * k)) (glRecs fs cert f s st D p ec m k a fp) →
      ∀ i ≤ d, ReadsAt rd (ptr (hE + 3 * (k + i))) (glRecW s st D p ec (k + i) (glRecA fs cert f a fp i))
  | 0, k, a, fp, hd, h, i, hi => by
    obtain rfl : i = 0 := by omega
    unfold glRecs at h
    exact (tbReadsAt_append.mp h).1
  | d + 1, k, a, fp, hd, h, i, hi => by
    rw [glRecs_succ (by omega)] at h
    obtain ⟨h0, h1⟩ := tbReadsAt_append.mp h
    rcases i with _ | i
    · exact h0
    · have h1' : ReadsAt rd (ptr (hE + 3 * (k + 1)))
          (glRecs fs cert f s st D p ec m (k + 1) (fp + cert f (.n 312)) (fp + fs f)) := by
        rw [show hE + 3 * (k + 1) = hE + 3 * k + 3 by ring, ptr_add (hE + 3 * k) 3]
        exact h1
      have := gla_recs_read d (k + 1) _ _ (by omega) h1' i (by omega)
      rw [show k + 1 + i = k + (i + 1) by ring] at this
      rw [gla_recA_succ]
      exact this

theorem gla_vRun13 (r : ℕ) : vRun r 13 = .n r :: vRun (r + 1) 12 := by
  simp [vRun, List.range_succ_eq_map, Nat.add_comm, Nat.add_left_comm]

theorem gla_run_get (r k : ℕ) (hk : k < 13) :
    (V.n r :: vRun (r + 1) 12)[k]'(by simp; omega) = .n (r + k) := by
  interval_cases k <;> rfl

theorem gla_runs_mem {σ : Val} {pre : List Stmt} {p r : ℕ} (h : Stmt.atom (.frameAddr (.n p) (vRun r 13)) ∈ pre) :
    (V.n r, 13) ∈ runs (pre.flatMap (flEvs σ)) :=
  List.mem_filterMap.mpr ⟨.atom (.frameAddr (.n p) (vRun r 13)),
    List.mem_flatMap.mpr ⟨_, h, List.mem_singleton_self _⟩, by rw [gla_vRun13]; rfl⟩

theorem gla_mem_loopOut {f : FnId} {r : ℕ} {St : ℕ → KeccakState} {m fp i : ℕ} (hi : i < m) :
    (fp + i * fs f + cert f (.n r), cellsList (St (0 + i + 1))) ∈ loopOut fs cert f r St m 0 fp :=
  List.mem_map.mpr ⟨i, List.mem_range.mpr (by omega), rfl⟩

theorem gla_getLastD (ps : List ℕ) (p : ℕ) : (ps ++ [p]).getLastD 0 = p := by
  simp [List.getLastD_eq_getLast?]

theorem gla_taken_pos {m : ℕ} (h : decide (1 + gen ^ m ≠ 0) = true) : 0 < m := by
  rcases Nat.eq_zero_or_pos m with h0 | h0
  · subst h0
    exact absurd (e_add_eq_zero_iff.mpr (pow_zero gen).symm) (by simpa using h)
  · exact h0

theorem gla_taken_of_pos {m : ℕ} (h0 : 0 < m) (h : m < 16) : decide (1 + gen ^ m ≠ 0) = true := by
  refine decide_eq_true fun h1 ↦ ?_
  have := gen_pow_inj (by omega) (by decide) ((e_add_eq_zero_iff.mp h1).symm.trans (pow_zero gen).symm)
  omega

theorem gla_padLen {o : ℕ} (ho : o < 2) : (if o = 1 then [(0 : E)] else []).length = o := by
  rcases (by omega : o = 0 ∨ o = 1) with rfl | rfl <;> rfl

/-- The layer's body sets up one frame: its loop's. -/
theorem gla_calls {p o : ℕ} (hp : p < 4) (ho : o < 2) (σ : Val) :
    (glLA1 p o ++ [glCallS p o] ++ glLA2 p o).filterMap (Stmt.callSF σ) =
      [(some (.n (glCI p)), glLoopName p o, glArgsV p, [])] := by
  have hnil : ∀ l : List Stmt, AllAtoms l → l.filterMap (Stmt.callSF σ) = [] := by
    intro l hl
    induction l with
    | nil => rfl
    | cons s l ih =>
      obtain ⟨a, rfl⟩ := hl s List.mem_cons_self
      exact ih fun t ht ↦ hl t (List.mem_cons_of_mem _ ht)
  rw [List.filterMap_append, List.filterMap_append, hnil _ (glLA1_atoms hp ho), hnil _ (glLA2_atoms hp ho)]
  rfl

theorem gla_flat {p o : ℕ} (hp : p < 4) (ho : o < 2) :
    (glLA1 p o ++ [glCallS p o] ++ glLA2 p o).all LeanVM.Guest.Core.Stmt.flat = true := by
  refine List.all_eq_true.mpr fun s hs ↦ ?_
  simp only [List.mem_append, List.mem_singleton] at hs
  rcases hs with (hs | rfl) | hs
  · obtain ⟨a, rfl⟩ := glLA1_atoms hp ho s hs; rfl
  · rfl
  · obtain ⟨a, rfl⟩ := glLA2_atoms hp ho s hs; rfl

theorem gla_disp {p o : ℕ} (hp : p < 4) (ho : o < 2) (σ : Val) :
    ∀ s ∈ glLA1 p o ++ [glCallS p o] ++ glLA2 p o, DispOk σ s := by
  intro s hs
  simp only [List.mem_append, List.mem_singleton] at hs
  rcases hs with (hs | rfl) | hs
  · obtain ⟨a, rfl⟩ := glLA1_atoms hp ho s hs; trivial
  · trivial
  · obtain ⟨a, rfl⟩ := glLA2_atoms hp ho s hs; trivial

/-- Any tree, within a larger bound. -/
theorem gla_mono {κ : ℕ} {f : FnId} {Lin : ℕ → Main.Layout} {args : List E}
    {Out : ℕ → List E → Main.Layout → Main.Layout → Prop} {T : Reader → Tree → Prop} {B B' : ℕ}
    (h : CompleteAtDem fs cert κ f Lin args Out T B) (hB : B ≤ B') :
    CompleteAtDem fs cert κ f Lin args Out (fun _ _ ↦ True) B' := by
  intro fp
  obtain ⟨n, Lown, rets, Lout, Ldem, hn, ho, hw, hd, hr⟩ := h fp
  exact ⟨n, Lown, rets, Lout, Ldem, hn.trans hB, ho, hw, hd, fun rd hl hm ↦
    let ⟨t, ht, _⟩ := hr rd hl hm; ⟨t, ht, trivial⟩⟩

/-- **The call's guard and arguments and the tail's pointers**, from the atoms of `glNeedT`. -/
theorem gla_tvals {rd : Reader} {σ : Val} {p m : ℕ} (hp : p < 4) {hE rowE : ℕ} {tabs : E}
    (hA : ∀ a ∈ glNeedT p, a.Holds rd σ) (a3 : σ (.n 3) = gen ^ m) (a7 : σ (.n 7) = tabs)
    (V52 : σ (.n 52) = ptr rowE) (V53 : σ (.n 53) = ptr hE) :
    σ (.n (glCI p)) = 1 + gen ^ m ∧
      (glArgsV p).map σ = [1, gen ^ m, ptr hE, ptr (rowE + 2 * p), ptr (rowE + 42 + 2 * p), tabs] ∧
      σ (.n (glRdL p)) = ptr (hE + 3 * m) ∧ σ (.n (glTpt p)) = ptr (rowE + 2 * p + 8 * m) ∧
      σ (.n (glNtpt p)) = ptr (rowE + 42 + 2 * p + 8 * m) := by
  by_cases hp0 : p = 0
  · subst hp0
    simp only [glNeedT, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, Atom.Holds] at hA
    obtain ⟨c59, a60, c61, c62, m63, m64, m65, m66, m67, m68, m69, m70, c71, m72, m73⟩ := hA
    have w59 : σ (.n 59) = 1 := c59.trans word_one
    have w61 : σ (.n 61) = 1 := c61.trans word_one
    have w62 : σ (.n 62) = gen ^ 42 := c62.trans (word_two_pow (by norm_num))
    have w71 : σ (.n 71) = gen ^ 42 := c71.trans (word_two_pow (by norm_num))
    show σ (.n 60) = _ ∧ [σ (.n 61), σ (.n 3), σ (.n 53), σ (.n 52), σ (.n 63), σ (.n 7)] = _ ∧
      σ (.n 66) = _ ∧ σ (.n 70) = _ ∧ σ (.n 73) = _
    simp only [Nat.mul_zero, Nat.add_zero]
    refine ⟨by rw [a60, w59, a3], ?_, ?_, ?_, ?_⟩
    · rw [m63, w61, w62, a3, V53, V52, a7, ptr_add rowE 42]
    · rw [m66, m65, m64, V53, a3, ptr_add hE (3 * m)]; ring
    · rw [m70, m69, m68, m67, V52, a3, ptr_add rowE (8 * m)]; ring
    · rw [m73, m72, m69, m68, m67, w71, V52, a3, ptr_add (rowE + 42) (8 * m), ptr_add rowE 42]
      ring
  · simp only [glNeedT, hp0, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, Atom.Holds] at hA
    obtain ⟨c61, a62, c63, c64, m65, c66, m67, m68, m69, m70, m71, m72, m73, c74, m75, m76, c77, m78,
      m79⟩ := hA
    have eCI : glCI p = 62 + 78 * p := by simp [glCI, hp0]
    have eArgs : glArgsV p = [.n (63 + 78 * p), .n 3, .n 53, .n (65 + 78 * p), .n (67 + 78 * p), .n 7] := by
      simp [glArgsV, hp0]
    have eRdL : glRdL p = 70 + 78 * p := by simp only [glRdL, glDA, hp0, ↓reduceIte]; omega
    have eTpt : glTpt p = 76 + 78 * p := by simp only [glTpt, glDB, hp0, ↓reduceIte]; omega
    have eNtpt : glNtpt p = 79 + 78 * p := by simp only [glNtpt, glDB, hp0, ↓reduceIte]; omega
    rw [eCI, eArgs, eRdL, eTpt, eNtpt]
    simp only [List.map_cons, List.map_nil]
    have w1 : σ (.n (61 + 78 * p)) = 1 := c61.trans word_one
    have w1' : σ (.n (63 + 78 * p)) = 1 := c63.trans word_one
    have w2 : σ (.n (64 + 78 * p)) = gen ^ (2 * p) := c64.trans (word_two_pow (by omega))
    have w2' : σ (.n (74 + 78 * p)) = gen ^ (2 * p) := c74.trans (word_two_pow (by omega))
    have w42 : σ (.n (66 + 78 * p)) = gen ^ (42 + 2 * p) := c66.trans (word_two_pow (by omega))
    have w42' : σ (.n (77 + 78 * p)) = gen ^ (42 + 2 * p) := c77.trans (word_two_pow (by omega))
    have x8 : σ (.n (73 + 78 * p)) = gen ^ (8 * m) := by rw [m73, m72, m71, a3]; ring
    refine ⟨by rw [a62, w1, a3], ?_, ?_, ?_, ?_⟩
    · rw [w1', a3, V53, m65, m67, w2, w42, V52, a7, ptr_add rowE (2 * p),
        show rowE + 42 + 2 * p = rowE + (42 + 2 * p) by ring, ptr_add rowE (42 + 2 * p)]
    · rw [m70, m69, m68, V53, a3, ptr_add hE (3 * m)]; ring
    · rw [m76, m75, x8, w2', V52, ptr_add (rowE + 2 * p) (8 * m), ptr_add rowE (2 * p)]
    · rw [m79, m78, x8, w42', V52, ptr_add (rowE + 42 + 2 * p) (8 * m),
        show rowE + 42 + 2 * p = rowE + (42 + 2 * p) by ring, ptr_add rowE (42 + 2 * p)]

/-! ## The layer -/

/-- **Layer `j` is complete, placed, with its demand** (`GlOutD`), on the step `D` from the sponge
`s` (nothing waiting) and the state `st`, within its frame, its loop's `j / 4` iterations and the
loop's phantom frame. -/
theorem gkr_layer_completeAtDem (hfit : Lift.RunsFit fs cert)
    (hinj : ∀ f fn, coreProgram.find? f = some fn → ∀ p r rs p' r' rs',
      Atom.frameAddr p (r :: rs) ∈ Lift.blockAtoms fn.body →
      Atom.frameAddr p' (r' :: rs') ∈ Lift.blockAtoms fn.body →
      ∀ (k : ℕ) (hk : k < (r :: rs).length) (k' : ℕ) (hk' : k' < (r' :: rs').length),
        cert f r + k = cert f r' + k' → (r :: rs)[k] = (r' :: rs')[k']) (κ : ℕ) {o j : ℕ} (ho : o < 2) (hj : j < 64)
    {s : Fs} {st : GkrState} {D : GkStepD} (hok : D.Ok s st 2) (hpend : s.pend = [])
    (hplen : st.point.length = 2 * j + 2 - o) (hvlen : st.values.length = 3)
    (P eL eR eP ec et : ℕ) (gmu tabs stream : E) :
    CompleteAtDem fs cert κ (glLayerName (j % 4) o) (fun _ ↦ glLin o j s st D P eL eP ec et)
      [ofK (addressOfIndex eL), ofK (addressOfIndex eR), ofK (addressOfIndex eP), gen ^ (j / 4), gen ^ j,
        gen ^ (2 - o), gmu, tabs, stream]
      (fun _ ↦ GlOutD o j s st D P eL eR ec) (fun _ _ ↦ True)
      (fs (glLayerName (j % 4) o) + (j / 4 * fs (glLoopName (j % 4) o) + fs (tailKey (glLoopName (j % 4) o)))) := by
  obtain ⟨p, m, hp, hpj, hmj⟩ : ∃ p m, p < 4 ∧ j % 4 = p ∧ j / 4 = m :=
    ⟨_, _, Nat.mod_lt _ (by norm_num), rfl, rfl⟩
  have hjm : j = 4 * m + p := by omega
  have hm16 : m < 16 := by omega
  rw [hpj, hmj]
  obtain ⟨hcl, h4, hc0l, hc1l, hc2l, -⟩ := id hok
  have hxl : D.xs.length = 4 * (2 * j + 2 - o) + 12 := by
    have e := flatten_length_four h4
    rw [hcl, hplen] at e
    unfold GkStepD.xs
    rw [List.length_append, List.length_append, List.length_append, e, hc0l, hc1l, hc2l]
    norm_num
  have hnl := gl_st'_point_length (s := s) hcl
  rw [hplen] at hnl
  have hpad := gla_padLen ho
  have hfind := glLayer_find hp ho
  set r0 := cert (glLayerName p o) (.n (glHR p))
  set rN := cert (glLayerName p o) (.n (glNA p o - 13))
  -- the two frame runs: in the body, fitting the frame, apart
  have mHr : Atom.frameAddr (.n (glHA p)) (vRun (glHR p) 13) ∈ glNeed p o :=
    List.mem_append_left _ (by simp [glNeedC])
  have mNr : Atom.frameAddr (.n (glNA p o)) (vRun (glNA p o - 13) 13) ∈ glNeed p o :=
    List.mem_append_left _ (by simp [glNeedC])
  have memP : ∀ {a : Atom}, a ∈ glNeed p o → Stmt.atom a ∈ glLA1 p o ++ [glCallS p o] ++ glLA2 p o :=
    fun ha ↦ by
      have := glNeed_mem hp ho ha
      simp only [List.mem_append, List.mem_singleton] at this ⊢
      tauto
  have inBody : ∀ {a : Atom}, a ∈ glNeed p o → a ∈ Lift.blockAtoms (glLayerFn p o).body := fun ha ↦ by
    rw [glLayer_body hp ho]
    exact gl_mem_blockAtoms (List.mem_append_left _ (memP ha))
  have bH := inBody mHr
  have bN := inBody mNr
  rw [gla_vRun13] at bH bN
  have fitH : r0 + 13 ≤ fs (glLayerName p o) := by simpa using hfit _ _ hfind _ _ _ bH
  have fitN : rN + 13 ≤ fs (glLayerName p o) := by simpa using hfit _ _ hfind _ _ _ bN
  have hgap : glHR p + 13 ≤ glNA p o - 13 := by unfold glHR glNA glDB; split_ifs <;> omega
  have apart : r0 + 13 ≤ rN ∨ rN + 13 ≤ r0 := by
    by_contra hc
    rcases le_total r0 rN with h | h
    · have e := hinj _ _ hfind _ _ _ _ _ _ bH bN (rN - r0) (by simp; omega) 0 (by simp) (by omega)
      rw [gla_run_get _ _ (by omega), gla_run_get _ _ (by omega)] at e
      have := congrArg V.idx e
      simp only at this
      omega
    · have e := hinj _ _ hfind _ _ _ _ _ _ bN bH (r0 - rN) (by simp; omega) 0 (by simp) (by omega)
      rw [gla_run_get _ _ (by omega), gla_run_get _ _ (by omega)] at e
      have := congrArg V.idx e
      simp only at this
      omega
  refine gla_mono (completeAt_flatDem (fs := fs) (cert := cert) hfind (glLayer_loop hp ho) κ _ _
    (glLayer_body hp ho) (gla_flat hp ho) (glLayer_noLoadIte hp ho) []
    (fun fp _ ↦ [(fp + rN, cellsList (D.s' s st 2).state)])
    (fun fp _ ↦ [(fp + r0, cellsList (glSt s st D p 0))]) ?_ ?_
    (fun fp ↦ [glKid fs cert p o m j s st D P eR eP ec tabs (fp + r0)])
    [m * fs (glLoopName p o) + fs (tailKey (glLoopName p o))]
    (m * fs (glLoopName p o) + fs (tailKey (glLoopName p o))) (fun _ _ ↦ True) ?_ ?_
    (fun _ _ _ _ ↦ []) (fun _ _ _ _ ↦ .nil) (fun _ _ _ _ ↦ [])
    (fun fp fps _ _ ↦ glDem fs cert p o m j s st D P eL eR ec (fp + r0) (fps.getD 0 0) (fp + rN))
    (fun _ ↦ GlOutD o j s st D P eL eR ec) (fun _ _ _ _ ↦ True) ?_) (by simp)
  · -- the runs in the frame
    intro fp _ q hq
    simp only [List.singleton_append, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> exact ⟨by dsimp only; omega, by dsimp only; rw [cellsList_length]; omega⟩
  · -- apart
    intro fp _
    simp only [DisjL, List.singleton_append, List.pairwise_pair, cellsList_length]
    omega
  · -- the loop
    intro fp
    refine ⟨fun ht ps ↦ ?_, trivial⟩
    simp only [glKid, gla_getLastD, List.headD_cons]
    exact glLoop_completeAtDem hfit κ hp ho hcl h4 (gla_taken_pos ht) (lt_of_lt_of_le hm16 (by norm_num))
      (by omega) (eR + 3 * P) ec (eP + 40 * (j + 1)) ⟨_, rfl⟩ tabs (fp + r0)
  · -- the callee's words
    intro fp
    simp only [kidsDBound, glKid, List.headD_cons]
    by_cases ht : decide (1 + gen ^ m ≠ 0) = true
    · simp only [ht, ↓reduceIte]; omega
    · simp only [ht, Bool.false_eq_true, ↓reduceIte]; omega
  -- the honest valuation
  intro fp fps outs dems hlen hdlen _ ho'
  obtain ⟨fpL, rfl⟩ : ∃ a, fps = [a] := by
    rcases fps with _ | ⟨a, _ | ⟨_, _⟩⟩ <;> simp at hlen
    exact ⟨a, rfl⟩
  obtain ⟨dL, rfl⟩ : ∃ d, dems = [d] := by
    rcases dems with _ | ⟨d, _ | ⟨_, _⟩⟩ <;> simp at hdlen
    exact ⟨d, rfl⟩
  obtain ⟨oL, rfl⟩ : ∃ a, outs = [a] := by
    rcases outs with _ | ⟨a, _ | ⟨_, _⟩⟩
    · exact (show False from ho').elim
    · exact ⟨a, rfl⟩
    · exact (show _ ∧ False from ho').2.elim
  have hoL : decide (1 + gen ^ m ≠ 0) = true → (oL.1 = [] ∧
      oL.2 = loopOut fs cert (glLoopName p o) 312 (glSt s st D p) m 0 fpL) ∧ dL = [] := ho'.1
  have hRl : (glRecs fs cert (glLoopName p o) s st D p ec m 0 (fp + r0) fpL).length = 3 * (m + 1) :=
    glRecs_length m 0 (Nat.sub_zero m) _ _
  have hRl' : (glRecs fs cert (glLoopName p o) s st D p ec m 0 (fp + r0) ([fpL].getD 0 0)).length =
      3 * (m + 1) := hRl
  refine ⟨⟨rfl, _, _, rfl, by rw [hmj]; rfl, by rw [hmj]; exact hRl⟩, ?_⟩
  intro rd _ hRL _ hLin hDem hto
  -- the memory
  obtain ⟨v0, v1, v2, hv⟩ := tb_list3_eq hvlen
  have mSlot : ReadsAt rd (ptr (eL + 6 * (2 * j + 2 - o))) [ptr et, ptr ec, v0, v1, v2, gen ^ (3 * P)] := by
    have := hLin _ (.head _)
    rw [hv] at this
    exact this
  have mS : ReadsAt rd (ptr et) (cellsList s.state) := hLin _ (.tail _ (.head _))
  have mRow : ReadsAt rd (ptr (eP + 40 * (j + 1))) st.point := hLin _ (.tail _ (.tail _ (.head _)))
  have mNrow : ReadsAt rd (ptr (eP + 40 * (j + 2))) ((D.st' s st 2).point ++ if o = 1 then [0] else []) :=
    hLin _ (.tail _ (.tail _ (.tail _ (.head _))))
  have mXs : ReadsAt rd (ptr ec) D.xs := hLin _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
  have mRec : ReadsAt rd (ptr (eR + 3 * P)) (glRecs fs cert (glLoopName p o) s st D p ec m 0 (fp + r0) fpL) :=
    hDem _ (.head _)
  have mNext : ReadsAt rd (ptr (eL + 6 * (2 * j + 4 - o)))
      ([ptr (fp + rN), ptr ec * gen ^ (4 * (2 * j + 2 - o) + 12)] ++ (D.st' s st 2).values ++
        [gen ^ (3 * (P + m + 1))]) := hDem _ (.tail _ (.head _))
  have mN : ReadsAt rd (ptr (fp + rN)) (cellsList (D.s' s st 2).state) := hRL _ (List.mem_append_left _ (.head _))
  have mH : ReadsAt rd (ptr (fp + r0)) (cellsList (glSt s st D p 0)) := hRL _ (List.mem_append_right _ (.head _))
  have hRec : ∀ i ≤ m, ReadsAt rd (ptr (eR + 3 * (P + i)))
      (glRecW s st D p ec i (glRecA fs cert (glLoopName p o) (fp + r0) fpL i)) := by
    intro i hi
    have := gla_recs_read (hE := eR + 3 * P) m 0 (fp + r0) fpL (Nat.sub_zero m)
      (by rw [Nat.mul_zero, Nat.add_zero]; exact mRec) i hi
    rw [Nat.zero_add, show eR + 3 * P + 3 * i = eR + 3 * (P + i) by ring] at this
    exact this
  have hk : cond (decide (1 + gen ^ m ≠ 0)) dL [] = [] := by
    cases ht : decide (1 + gen ^ m ≠ 0)
    · rfl
    · exact (hoL ht).2
  have mLoop : ∀ i < m, ReadsAt rd (ptr (fpL + i * fs (glLoopName p o) + cert (glLoopName p o) (.n 312)))
      (cellsList (glSt s st D p (i + 1))) := by
    intro i hi
    have ht := gla_taken_of_pos (m := m) (by omega) hm16
    have hto' : MemL rd ((if decide (1 + gen ^ m ≠ 0) = true then oL.2 else []) ++ []) := hto
    simp only [ht, ↓reduceIte] at hto'
    rw [(hoL ht).1.2] at hto'
    have := hto' _ (List.mem_append_left _ (gla_mem_loopOut (fs := fs) (cert := cert) hi))
    rwa [Nat.zero_add] at this
  have hRS : ∀ i ≤ m, ReadsAt rd (ptr (glRecA fs cert (glLoopName p o) (fp + r0) fpL i))
      (cellsList (glSt s st D p i)) := by
    intro i hi
    cases i with
    | zero => exact mH
    | succ i => exact mLoop i (by omega)
  -- the layer's relation
  have hGM : GlM rd o j (ptr eL) (ptr eR) (ptr eP) (ptr ec) s st D P
      (fun L ↦ if L = 2 * j + 2 - o then ptr et else ptr (fp + rN))
      (fun x ↦ ptr (glRecA fs cert (glLoopName p o) (fp + r0) fpL (x - P))) := by
    have hne : 2 * j + 4 - o ≠ 2 * j + 2 - o := by omega
    refine ⟨hok, hpend, hplen, hvlen, ?_, ?_, ?_, ?_, ?_, mXs, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [↓reduceIte]
      rw [show ptr eL * gen ^ (6 * (2 * j + 2 - o)) = ptr (eL + 6 * (2 * j + 2 - o)) from
        (ptr_add _ _).symm, hv]
      exact mSlot
    · simp only [↓reduceIte]
      exact gl_ptrAt_cells mS
    · rw [show ptr eP * gen ^ (40 * (j + 1)) = ptr (eP + 40 * (j + 1)) from (ptr_add _ _).symm]
      exact mRow
    · rw [show ptr eP * gen ^ (40 * (j + 2)) = ptr (eP + 40 * (j + 2)) from (ptr_add _ _).symm]
      exact (tbReadsAt_append.mp mNrow).1
    · intro ho1
      have h1 := (tbReadsAt_append.mp mNrow).2
      simp only [ho1, ↓reduceIte] at h1
      have h0 := h1 0 (by simp)
      rw [loadHolds_mul_gen_pow, hnl] at h0
      rw [show ptr eP * gen ^ (40 * (j + 2)) = ptr (eP + 40 * (j + 2)) from (ptr_add _ _).symm,
        show 2 * j + 4 - o = 2 + (2 * j + 2 - o) + 0 by omega]
      exact h0
    · intro i hi
      rw [hmj] at hi
      rw [hpj, show ptr eR * gen ^ (3 * (P + i)) = ptr (eR + 3 * (P + i)) from (ptr_add _ _).symm]
      simp only [Nat.add_sub_cancel_left]
      exact hRec i hi
    · intro i hi
      rw [hmj] at hi
      rw [hpj]
      simp only [Nat.add_sub_cancel_left]
      exact gl_ptrAt_cells (hRS i hi)
    · intro i hi
      rw [hmj] at hi
      rw [hpj]
      simp only [Nat.add_sub_cancel_left]
      exact gl_stateAt_cells (hRS i hi)
    · simp only [hne, ↓reduceIte]
      rw [hmj, show ptr eL * gen ^ (6 * (2 * j + 4 - o)) = ptr (eL + 6 * (2 * j + 4 - o)) from
        (ptr_add _ _).symm]
      exact mNext
    · simp only [hne, ↓reduceIte]
      exact gl_stateAt_cells mN
  have hRel := gl_complete (gmu := gmu) (tabs := tabs) (stream := stream) ho hGM
  unfold GlLay at hRel
  rw [hpj, hmj, rel_iff_fnSem hfind] at hRel
  obtain ⟨σ, hpar, hH⟩ := hRel
  have hHT : Stmt.HoldsList (fun _ _ _ ↦ True) rd σ (glLayerFn p o).body False (fun r ↦ r = []) :=
    holdsList_mono (fun _ _ _ _ ↦ trivial) _ id (fun _ h ↦ h) hH
  -- the atoms
  have hH2 := hHT
  rw [glLayer_body hp ho, holdsList_append, holdsList_append, holdsList_append] at hH2
  obtain ⟨hA1, hc⟩ := (holdsList_atoms (glLA1_atoms hp ho) _ _).mp hH2
  have hA2 := ((holdsList_atoms (glLA2_atoms hp ho) _ _).mp hc.2.2).1
  have hA : ∀ a ∈ glNeed p o, a.Holds rd σ := fun a ha ↦ by
    rcases List.mem_append.mp (glNeed_mem hp ho ha) with h | h
    exacts [hA1 a h, hA2 a h]
  have hAC : ∀ a ∈ glNeedC p o, a.Holds rd σ := fun a ha ↦ hA a (List.mem_append_left _ ha)
  have hAT : ∀ a ∈ glNeedT p, a.Holds rd σ := fun a ha ↦ hA a (List.mem_append_right _ ha)
  simp only [glNeedC, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    Atom.Holds] at hAC
  obtain ⟨m9, m10, m11, m12, m13, m14, l15, l16, l43, c44, m45, m46, m47, m48, m49, m50, m51, m52, m53, -,
    lHA, -, lNA, lTT, lTCur⟩ := hAC
  have hpar0 := hpar
  rw [glLayer_params hp ho] at hpar
  have hpar' : [σ (.n 0), σ (.n 1), σ (.n 2), σ (.n 3), σ (.n 4), σ (.n 5), σ (.n 6), σ (.n 7), σ (.n 8)] =
      [ptr eL, ptr eR, ptr eP, gen ^ m, gen ^ j, gen ^ (2 - o), gmu, tabs, stream] := hpar
  simp only [List.cons.injEq, and_true] at hpar'
  obtain ⟨a0, a1, a2, a3, a4, a5, -, a7, -⟩ := hpar'
  -- the pointers
  have V14 : σ (.n 14) = ptr (eL + 6 * (2 * j + 2 - o)) := by
    rw [m14, m13, m12, m11, m10, m9, a0, a4, a5, ptr_add eL, show 2 * j + 2 - o = j + j + (2 - o) by omega]
    ring
  rw [V14] at l15 l16 l43 lNA
  have V15 : σ (.n 15) = ptr et := loadHolds_unique l15 (mSlot 0 (by simp))
  have V16 : σ (.n 16) = ptr ec := loadHolds_unique l16 (mSlot 1 (by simp))
  have V43 : σ (.n 43) = gen ^ (3 * P) := loadHolds_unique l43 (mSlot 5 (by simp))
  have V52 : σ (.n 52) = ptr (eP + 40 * (j + 1)) := by
    rw [m52, m51, m50, m49, m48, m47, m46, m45, c44, word_gen, a2, a4, ptr_add eP]
    ring
  have V53 : σ (.n 53) = ptr (eR + 3 * P) := by
    rw [m53, a1, V43, ptr_add eR]
  obtain ⟨Vguard, Vargs, VRdL, VTpt, VNtpt⟩ := gla_tvals hp hAT a3 a7 V52 V53
  have R0 := hRec 0 (Nat.zero_le _)
  rw [Nat.add_zero] at R0
  rw [V53] at lHA
  have VHA : σ (.n (glHA p)) = ptr (fp + r0) := loadHolds_unique lHA (R0 0 (by simp [glRecW]))
  have VNA : σ (.n (glNA p o)) = ptr (fp + rN) := by
    have n0 := mNext 0 (by simp)
    rw [show eL + 6 * (2 * j + 4 - o) = eL + 6 * (2 * j + 2 - o) + 12 by omega,
      ptr_add (eL + 6 * (2 * j + 2 - o)) 12, loadHolds_mul_gen_pow] at n0
    exact loadHolds_unique lNA n0
  have Rm := hRec m le_rfl
  rw [show eR + 3 * (P + m) = eR + 3 * P + 3 * m by ring] at Rm
  rw [VRdL] at lTT lTCur
  have VTT : σ (.n (glTT p)) = ptr (glRecA fs cert (glLoopName p o) (fp + r0) fpL m) :=
    loadHolds_unique lTT (Rm 0 (by simp [glRecW]))
  have VTCur : σ (.n (glTCur p)) = ptr (ec + 4 * (2 * p + 8 * m)) := by
    rw [ptr_add ec]
    exact loadHolds_unique lTCur (Rm 1 (by simp [glRecW]))
  refine ⟨?_, ⟨fun _ i hi ↦ Or.inl ?_, trivial⟩, σ, hpar0, gla_disp hp ho σ, hHT, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
  · -- the loop's words in memory
    intro q hq
    have hq' : q ∈ glLoopLin fs cert (glLoopName p o) s st D p m (eR + 3 * P) ec (eP + 40 * (j + 1))
        ((D.st' s st 2).point ++ if o = 1 then [0] else []) 0 (fp + r0) fpL ++
        cond (decide (1 + gen ^ m ≠ 0)) dL [] ++ [] := hq
    rw [hk, List.append_nil, List.append_nil] at hq'
    simp only [glLoopLin, List.mem_cons, List.not_mem_nil, or_false] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl
    · exact mH
    · show ReadsAt rd (ptr (eR + 3 * P + 3 * 0)) _
      rw [Nat.mul_zero, Nat.add_zero]
      exact mRec
    · exact mXs
    · exact mRow
    · show ReadsAt rd (ptr (eP + 40 * (j + 1) + 40)) _
      rw [show eP + 40 * (j + 1) + 40 = eP + 40 * (j + 2) by ring]
      exact mNrow
  · -- the loop's words' regions
    obtain ⟨q, hq, h1, h2⟩ := hi
    have hq' : q ∈ glLoopLin fs cert (glLoopName p o) s st D p m (eR + 3 * P) ec (eP + 40 * (j + 1))
        ((D.st' s st 2).point ++ if o = 1 then [0] else []) 0 (fp + r0) fpL ++
        cond (decide (1 + gen ^ m ≠ 0)) dL [] := hq
    rw [hk, List.append_nil] at hq'
    simp only [glLoopLin, List.mem_cons, List.not_mem_nil, or_false] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl <;> dsimp only at h1 h2
    · exact Or.inr (Or.inr (Or.inl (gl_regionL (List.mem_append_right _ (.head _)) h1 h2)))
    · exact Or.inr (Or.inl (gl_regionL (.head _) (by omega) (by have := hRl; have := hRl'; omega)))
    · exact Or.inl (gl_regionL (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) h1 h2)
    · exact Or.inl (gl_regionL (.tail _ (.tail _ (.head _))) h1 h2)
    · exact Or.inl (gl_regionL (.tail _ (.tail _ (.tail _ (.head _)))) (by omega) (by omega))
  · -- no buffer
    rw [glLayer_allocSz hp ho]; rfl
  · rw [glLayer_allocSz hp ho]; rfl
  · -- the frame runs' addresses
    rw [glLayer_addrS hp ho]
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact VHA
    · exact VNA
  · -- the runs' cells
    intro i ⟨q, hq, h1, h2⟩
    simp only [List.singleton_append, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> dsimp only at h1 h2 <;> rw [cellsList_length] at h2
    · exact ⟨_, gla_runs_mem (memP mNr), h1, h2⟩
    · exact ⟨_, gla_runs_mem (memP mHr), h1, h2⟩
  · -- the call
    unfold flatCalls
    rw [gla_calls hp ho σ]
    refine ⟨rfl, ?_, fun ht ↦ ⟨?_, ?_⟩, trivial⟩
    · show decide (σ (.n (glCI p)) ≠ 0) = decide (1 + gen ^ m ≠ 0)
      rw [Vguard]
    · exact Vargs
    · exact ((hoL ht).1.1).symm
  · -- the loads
    intro q hq
    have hb := glLayer_loads hp ho hq
    simp only [glLoadOk, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, or_assoc, and_assoc] at hb
    rcases hb with ⟨e, h | ⟨h1, h2⟩⟩ | ⟨e, h1, h2⟩ | ⟨e, h⟩ | ⟨e, h | ⟨h1, h2⟩⟩ | ⟨e, h⟩ | ⟨e, h⟩ |
      ⟨e, h1, h2⟩ | ⟨e, h⟩ | ⟨e, h⟩ | ⟨e, h⟩ <;> rw [e]
    · -- the slot
      exact ⟨_, by rw [V14, gl_ptr_limb], Or.inl (gl_regionL (.head _) (by omega)
        (by simp only [List.length_append, List.length_cons, List.length_nil, hvlen]; omega))⟩
    · -- the next slot
      refine ⟨_, by rw [V14, gl_ptr_limb], Or.inr (Or.inl (gl_regionL (.tail _ (.head _)) (by omega) ?_))⟩
      simp only [List.length_append, List.length_cons, List.length_nil]
      rw [show (D.st' s st 2).values.length = 3 from rfl]
      omega
    · -- the sponge's state
      exact ⟨_, by rw [V15, gl_ptr_limb], Or.inl (gl_regionL (.tail _ (.head _)) (by omega)
        (by rw [cellsList_length]; omega))⟩
    · -- the head's words
      exact ⟨_, by rw [V16, gl_ptr_limb], Or.inl (gl_regionL (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
        (by omega) (by rw [hxl]; omega))⟩
    · -- the point row
      exact ⟨_, by rw [V52, gl_ptr_limb], Or.inl (gl_regionL (.tail _ (.tail _ (.head _))) (by omega)
        (by rw [hplen]; omega))⟩
    · -- the next row's cells
      refine ⟨_, by rw [V52, gl_ptr_limb], Or.inl (gl_regionL (.tail _ (.tail _ (.tail _ (.head _))))
        (by omega) ?_)⟩
      rw [List.length_append, hnl, hpad]
      omega
    · -- the head record
      exact ⟨_, by rw [V53, gl_ptr_limb], Or.inr (Or.inl (gl_regionL (.head _) (by omega) (by rw [hRl']; omega)))⟩
    · -- the last record
      exact ⟨_, by rw [VRdL, gl_ptr_limb], Or.inr (Or.inl (gl_regionL (.head _) (by omega) (by rw [hRl']; omega)))⟩
    · -- the last record's state: the head run or the loop's last run
      rw [VTT, gl_ptr_limb]
      rcases Nat.eq_zero_or_pos m with hm0 | hm0
      · subst hm0
        exact ⟨_, rfl, Or.inr (Or.inr (Or.inl (gl_regionL (List.mem_append_right _ (.head _))
          (by simp only [glRecA]; omega) (by simp only [glRecA, cellsList_length]; omega))))⟩
      · have ht := gla_taken_of_pos hm0 hm16
        obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
        have hr : RegionL oL.2 (glRecA fs cert (glLoopName p o) (fp + r0) fpL (m' + 1) + q.2) := by
          rw [(hoL ht).1.2]
          exact gl_regionL (gla_mem_loopOut (i := m') (by omega)) (by simp only [glRecA]; omega)
            (by simp only [glRecA, cellsList_length]; omega)
        exact ⟨_, rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ht, hr⟩))))⟩
    · -- the tail's words
      exact ⟨_, by rw [VTCur, gl_ptr_limb], Or.inl (gl_regionL (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
        (by omega) (by rw [hxl]; omega))⟩
    · -- the tail's eq factors
      exact ⟨_, by rw [VTpt, gl_ptr_limb], Or.inl (gl_regionL (.tail _ (.tail _ (.head _))) (by omega)
        (by rw [hplen]; omega))⟩
    · -- the tail's challenges' cells
      refine ⟨_, by rw [VNtpt, gl_ptr_limb], Or.inl (gl_regionL (.tail _ (.tail _ (.tail _ (.head _))))
        (by omega) ?_)⟩
      rw [List.length_append, hnl, hpad]
      omega

end
end LeanVM.Guest.Functions.Tables
