/-
  Guest.Functions.KeccakGkr.LayerCLoop

  `keccak_layer`'s two pack loops, complete and placed, each iteration's state run in its frame.
-/

module

public import Guest.Functions.KeccakGkr.LoopRuns
public import Guest.Functions.KeccakGkr.LayerCG
public import Guest.Memory.LiftPure
import Guest.Exact.FreeVk
import Guest.StmtsAppend
import Mathlib.Data.List.GetD
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# The pack loops, placed

The eight-round loop runs on records `0 ..= ⌊y/8⌋`, the remainder loop on records
`⌊y/8⌋ ..= ⌊y/8⌋ + y mod 8` (`j0` the first, `m` iterations). Iteration `k` keeps the state after
its rounds in a run of its frame (value `224`, resp. `27`) and stores its address into record
`j0 + k + 1`.

* `recL`: records `lo ..= hi` field by field; `recAt_of_recL`: a record of them in memory.
* `loopRp`: the records' state pointers from iteration `k` on, the run `a` up to record `j0 + k`,
  then the iterations' runs.
* `packLin`: what iterations `k ..< m` read: the records, the state at `a`, the claim's point, the
  stream and the challenges.
* `packLoop_completeAtFBT`, `remLoop_completeAtFBT`: each loop entered from record `j0` on the run
  `a`, complete within `m` frames and its last tail frame, returning its iterations' runs
  (`loopOut`), by trees exact at every node.
-/

namespace LeanVM.Guest.Functions.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Functions
open LeanVM.Guest.Memory LeanVM.Protocol LeanVM.Protocol.Verifier
open LeanVM.Guest.Functions.Main (MemL RegionL)
open Common.Parameters

@[expose] public section

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ}

/-! ## Rows of words in memory -/

theorem loadAt_row {rd : Reader} {b o lo n b' : ℕ} {g : ℕ → E} (he : b' = b + o + lo)
    (h : ReadsAt rd (ptr b') ((List.range n).map g)) {j : ℕ} (h1 : lo ≤ j) (h2 : j < lo + n) :
    LoadHolds rd (ptr b * gen ^ j) o (g (j - lo)) := by
  subst he
  have := h (j - lo) (by simp; omega)
  simp only [List.getElem_map, List.getElem_range] at this
  rw [show b + o + lo = b + (o + lo) by omega, loadHolds_ptr_add] at this
  rw [loadHolds_mul_gen_pow, show j + o = o + lo + (j - lo) by omega]
  exact this

theorem readsAt_row_succ {rd : Reader} {x n : ℕ} {g g' : ℕ → E}
    (h : ReadsAt rd (ptr x) ((List.range (n + 1)).map g)) (hg : ∀ i < n, g' i = g (i + 1)) :
    ReadsAt rd (ptr (x + 1)) ((List.range n).map g') := by
  intro i hi
  simp only [List.length_map, List.length_range] at hi
  have := h (i + 1) (by simp; omega)
  simp only [List.getElem_map, List.getElem_range] at this ⊢
  rw [hg i hi, loadHolds_ptr_add, show 1 + i = i + 1 by omega]
  exact this

theorem regionL_of_mem {L : Main.Layout} {b : ℕ} {ws : List E} (hq : (b, ws) ∈ L) {i : ℕ}
    (h1 : b ≤ i) (h2 : i < b + ws.length) : RegionL L i :=
  ⟨(b, ws), hq, h1, h2⟩

/-! ## The records -/

namespace LayerData

variable (D : LayerData) (first : ℕ)

/-- Field `f` of records `lo ..= hi`. -/
def recRow (cur : E) (rp : ℕ → E) (f lo hi : ℕ) : List E :=
  (List.range (hi + 1 - lo)).map fun i ↦ D.recField first cur rp f (lo + i)

/-- **Records `lo ..= hi`**, field by field, of the records' buffer at `rb`. -/
def recL (rb : ℕ) (cur : E) (rp : ℕ → E) (lo hi : ℕ) : Main.Layout :=
  [(rb + lo, D.recRow first cur rp 0 lo hi), (rb + 11 + lo, D.recRow first cur rp 1 lo hi),
    (rb + 22 + lo, D.recRow first cur rp 2 lo hi)]

theorem recRow_length {cur : E} {rp : ℕ → E} {f lo hi : ℕ} :
    (D.recRow first cur rp f lo hi).length = hi + 1 - lo := by simp [recRow]

variable {D first}

/-- **A record of `recL` in memory.** -/
theorem recAt_of_recL {rd : Reader} {rb : ℕ} {cur : E} {rp : ℕ → E} {lo hi : ℕ}
    (h : MemL rd (D.recL first rb cur rp lo hi)) {j : ℕ} (h1 : lo ≤ j) (h2 : j ≤ hi) :
    D.RecAt first rd (ptr rb) cur rp j := by
  have e : lo + (j - lo) = j := by omega
  have row : ∀ f o, (rb + o + lo, D.recRow first cur rp f lo hi) ∈ D.recL first rb cur rp lo hi →
      LoadHolds rd (ptr rb * gen ^ j) o (D.recField first cur rp f (lo + (j - lo))) := fun f o hm ↦
    loadAt_row (g := fun i ↦ D.recField first cur rp f (lo + i)) rfl (h _ hm) h1 (by omega)
  have l0 := row 0 0 (by simp [recL])
  have l1 := row 1 11 (by simp [recL])
  have l2 := row 2 22 (by simp [recL])
  simp only [e, recField, ↓reduceIte, show (1 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 0 by decide,
    show (2 : ℕ) ≠ 1 by decide] at l0 l1 l2
  exact ⟨l0, l1, l2⟩

/-- **Records `lo + 1 ..= hi` from records `lo ..= hi`**, the state pointers agreeing past `lo`. -/
theorem recL_succ {rd : Reader} {rb : ℕ} {cur : E} {rp rp' : ℕ → E} {lo hi : ℕ} (hlh : lo < hi)
    (h : MemL rd (D.recL first rb cur rp lo hi)) (hrp : ∀ j, lo < j → j ≤ hi → rp' j = rp j) :
    MemL rd (D.recL first rb cur rp' (lo + 1) hi) := by
  have key : ∀ f, ∀ i < hi - lo, D.recField first cur rp' f (lo + 1 + i) =
      D.recField first cur rp f (lo + (i + 1)) := by
    intro f i hi'
    rw [show lo + 1 + i = lo + (i + 1) by omega]
    unfold recField
    split_ifs
    · exact hrp _ (by omega) (by omega)
    all_goals rfl
  have row : ∀ f o, (rb + o + lo, D.recRow first cur rp f lo hi) ∈ D.recL first rb cur rp lo hi →
      ReadsAt rd (ptr (rb + o + (lo + 1))) (D.recRow first cur rp' f (lo + 1) hi) := by
    intro f o hm
    have hr := h _ hm
    unfold recRow at hr ⊢
    rw [show hi + 1 - lo = hi - lo + 1 by omega] at hr
    rw [show hi + 1 - (lo + 1) = hi - lo by omega, show rb + o + (lo + 1) = rb + o + lo + 1 by omega]
    exact readsAt_row_succ hr (key f)
  intro q hq
  simp only [recL, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact row 0 0 (by simp [recL])
  · exact row 1 11 (by simp [recL])
  · exact row 2 22 (by simp [recL])

theorem recL_region_succ {rb : ℕ} {cur : E} {rp rp' : ℕ → E} {lo hi i : ℕ}
    (h : RegionL (D.recL first rb cur rp' (lo + 1) hi) i) : RegionL (D.recL first rb cur rp lo hi) i := by
  obtain ⟨q, hq, h1, h2⟩ := h
  simp only [recL, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> simp only [recRow_length] at h1 h2
  · exact regionL_of_mem (b := rb + lo) (ws := D.recRow first cur rp 0 lo hi) (by simp [recL]) (by omega)
      (by rw [recRow_length]; omega)
  · exact regionL_of_mem (b := rb + 11 + lo) (ws := D.recRow first cur rp 1 lo hi) (by simp [recL]) (by omega)
      (by rw [recRow_length]; omega)
  · exact regionL_of_mem (b := rb + 22 + lo) (ws := D.recRow first cur rp 2 lo hi) (by simp [recL]) (by omega)
      (by rw [recRow_length]; omega)

/-- The cells a record's loads and stores touch: its three fields and the next record's. -/
theorem recL_region {rb : ℕ} {cur : E} {rp : ℕ → E} {lo hi j off : ℕ} (h1 : lo ≤ j) (h2 : j + 1 ≤ hi)
    (hoff : off ∈ [0, 11, 22, 1, 12, 23]) : RegionL (D.recL first rb cur rp lo hi) (rb + j + off) := by
  have m0 : (rb + lo, D.recRow first cur rp 0 lo hi) ∈ D.recL first rb cur rp lo hi := by simp [recL]
  have m1 : (rb + 11 + lo, D.recRow first cur rp 1 lo hi) ∈ D.recL first rb cur rp lo hi := by simp [recL]
  have m2 : (rb + 22 + lo, D.recRow first cur rp 2 lo hi) ∈ D.recL first rb cur rp lo hi := by simp [recL]
  have l : ∀ f, (D.recRow first cur rp f lo hi).length = hi + 1 - lo := fun _ ↦ recRow_length D first
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hoff
  rcases hoff with rfl | rfl | rfl | rfl | rfl | rfl
  · exact regionL_of_mem m0 (by omega) (by rw [l]; omega)
  · exact regionL_of_mem m1 (by omega) (by rw [l]; omega)
  · exact regionL_of_mem m2 (by omega) (by rw [l]; omega)
  · exact regionL_of_mem m0 (by omega) (by rw [l]; omega)
  · exact regionL_of_mem m1 (by omega) (by rw [l]; omega)
  · exact regionL_of_mem m2 (by omega) (by rw [l]; omega)

end LayerData

/-! ## A loop's words -/

/-- The records' state pointers for iterations `k` on of a loop on records from `j0`: the run `a`
up to record `j0 + k`, then iteration `k + i`'s run at `fp + i·fs f + cert f r`. -/
noncomputable def loopRp (fs : FnId → ℕ) (cert : FnId → V → ℕ) (f : FnId) (r j0 k a fp j : ℕ) : E :=
  if j ≤ j0 + k then ptr a else ptr (fp + (j - (j0 + k) - 1) * fs f + cert f (.n r))

theorem loopRp_next {f : FnId} {r j0 k a fp j : ℕ} (h1 : j0 + k < j) :
    loopRp fs cert f r j0 (k + 1) (fp + cert f (.n r)) (fp + fs f) j = loopRp fs cert f r j0 k a fp j := by
  unfold loopRp
  have hn : ¬ j ≤ j0 + k := by omega
  by_cases hj : j ≤ j0 + (k + 1)
  · simp only [hj, hn, ↓reduceIte]
    rw [show j - (j0 + k) - 1 = 0 by omega, Nat.zero_mul, Nat.add_zero]
  · simp only [hj, hn, ↓reduceIte]
    rw [show j - (j0 + k) - 1 = (j - (j0 + (k + 1)) - 1) + 1 by omega,
      show fp + fs f + (j - (j0 + (k + 1)) - 1) * fs f = fp + (j - (j0 + (k + 1)) - 1 + 1) * fs f by ring]

namespace LayerData

variable (D : LayerData) (first : ℕ)

/-- **What iterations `k ..< m` of a pack loop read**, on records `j0 + k ..= j0 + m` at `rb`
(iteration `k`'s frame at `fp`, the run `a` it starts from): the records, the state at `a`, the
claim's point at `bpp`, the stream at `bcur`, the challenges at `b`. -/
noncomputable def packLin (fs : FnId → ℕ) (cert : FnId → V → ℕ) (f : FnId) (r rb bpp bcur b j0 m k a fp : ℕ) :
    Main.Layout :=
  D.recL first rb (ptr bcur) (loopRp fs cert f r j0 k a fp) (j0 + k) (j0 + m) ++
    [(a, cellsList (D.run first (D.recK (j0 + k))).2.state), (bpp, D.c.point), (bcur, D.xs),
      (b, D.chs first)]

variable {D first}

theorem packLin_mem {f : FnId} {r rb bpp bcur b j0 m k a fp : ℕ} {rd : Reader} (hk : k + 1 < m)
    (h : MemL rd (D.packLin first fs cert f r rb bpp bcur b j0 m k a fp))
    (hR : ReadsAt rd (ptr (fp + cert f (.n r))) (cellsList (D.run first (D.recK (j0 + (k + 1)))).2.state)) :
    MemL rd (D.packLin first fs cert f r rb bpp bcur b j0 m (k + 1) (fp + cert f (.n r)) (fp + fs f)) := by
  obtain ⟨hr, hs⟩ := Main.memL_append.mp h
  refine Main.memL_append.mpr ⟨recL_succ (show j0 + k < j0 + m by omega) hr fun j h1 _ ↦ loopRp_next h1, ?_⟩
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact hR
  · exact hs _ (by simp)
  · exact hs _ (by simp)
  · exact hs _ (by simp)

theorem packLin_reg {f : FnId} {r rb bpp bcur b j0 m k a fp i : ℕ}
    (h : RegionL (D.packLin first fs cert f r rb bpp bcur b j0 m (k + 1) (fp + cert f (.n r)) (fp + fs f)) i) :
    RegionL (D.packLin first fs cert f r rb bpp bcur b j0 m k a fp) i ∨
      RegionL [(fp + cert f (.n r), cellsList (D.run first (D.recK (j0 + (k + 1)))).2.state)] i := by
  obtain ⟨q, hq, h1, h2⟩ := h
  rcases List.mem_append.mp hq with hq | hq
  · obtain ⟨q', hq', h'⟩ := recL_region_succ (rp := loopRp fs cert f r j0 k a fp) ⟨q, hq, h1, h2⟩
    exact Or.inl ⟨q', List.mem_append_left _ hq', h'⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact Or.inr ⟨_, List.mem_singleton_self _, h1, h2⟩
    all_goals exact Or.inl ⟨_, List.mem_append_right _ (by simp), h1, h2⟩

end LayerData

/-! ## The loops' facts -/

theorem mem_blockAtoms {a : Atom} : ∀ {ss : List Stmt}, Stmt.atom a ∈ ss → a ∈ Lift.blockAtoms ss
  | [], h => by cases h
  | s :: ss, h => by
    rw [Lift.blockAtoms, List.mem_append]
    rcases List.mem_cons.mp h with rfl | h
    · exact Or.inl (by simp [Lift.stmtAtoms])
    · exact Or.inr (mem_blockAtoms h)

theorem vRun_13 (r : ℕ) : vRun r 13 = .n r :: vRun (r + 1) 12 := by
  simp [vRun, List.range_succ_eq_map, Nat.add_comm, Nat.add_left_comm]

/-- A run of a loop's body fits its frame. -/
theorem runFit {f : FnId} {fn : Fn} (hrf : Lift.RunsFit fs cert) (hf : coreProgram.find? f = some fn)
    {p r : ℕ} (h : Stmt.atom (.frameAddr (.n p) (vRun r 13)) ∈ fn.body) : cert f (.n r) + 13 ≤ fs f := by
  rw [vRun_13] at h
  have := hrf f fn hf _ _ _ (mem_blockAtoms h)
  simpa using this

theorem packLoop_loop {first : ℕ} (hf : first < 2) : coreProgram.loop (packLoopName first) = true := by
  interval_cases first <;> decide +kernel

theorem remLoop_loop {first : ℕ} (hf : first < 2) : coreProgram.loop (remLoopName first) = true := by
  interval_cases first <;> decide +kernel

theorem packLoop_exactOk (first : ℕ) : ExactOk (packLoopName first) := by
  unfold packLoopName
  split
  · exact .free layer1_loop0_exactFree
  · exact .free layer0_loop0_exactFree

theorem remLoop_exactOk (first : ℕ) : ExactOk (remLoopName first) := by
  unfold remLoopName
  split
  · exact .free layer1_loop1_exactFree
  · exact .free layer0_loop1_exactFree

theorem pack8_run : Stmt.atom (.frameAddr (.n 244) (vRun 224 13)) ∈ pack8Pre := by
  simp [pack8Pre, pk8Tail, addrT]

theorem packRem_run : Stmt.atom (.frameAddr (.n 42) (vRun 27 13)) ∈ packRemPre := by
  simp [packRemPre, addrT]

theorem pack8_kernel : pack8Pre.filterMap Main.Stmt.addrS = [(.n 244, .n 224)] ∧
    pack8Pre.filterMap Main.Stmt.allocSz = [] ∧ pack8Pre.all noLoadIte = true := by
  decide +kernel

theorem packRem_kernel : packRemPre.filterMap Main.Stmt.addrS = [(.n 42, .n 27)] ∧
    packRemPre.filterMap Main.Stmt.allocSz = [] ∧ packRemPre.all noLoadIte = true := by
  decide +kernel

/-- The eight-round loop's loads: the record, the state, the coordinates, the stream, the
challenges. -/
def pack8LoadOk (q : V × ℕ) : Bool :=
  (decide (q.1 = .n 6) && [0, 11, 22, 1, 12, 23].contains q.2) ||
    (decide (q.1 = .n 15) && decide (8 ≤ q.2 ∧ q.2 < 13)) || (decide (q.1 = .n 10) && decide (q.2 < 8)) ||
    (decide (q.1 = .n 16) && decide (q.2 < 16)) || (decide (q.1 = .n 14) && decide (q.2 < 8))

theorem pack8_loads : (pack8Pre.filterMap Stmt.loadS).all pack8LoadOk = true := by decide +kernel

/-- The remainder loop's loads. -/
def packRemLoadOk (q : V × ℕ) : Bool :=
  (decide (q.1 = .n 6) && [0, 11, 22, 1, 12, 23].contains q.2) ||
    (decide (q.1 = .n 9) && decide (8 ≤ q.2 ∧ q.2 < 13)) || (decide (q.1 = .n 7) && decide (q.2 = 0)) ||
    (decide (q.1 = .n 10) && decide (q.2 < 2)) || (decide (q.1 = .n 40) && decide (q.2 = 0))

theorem packRem_loads : (packRemPre.filterMap Stmt.loadS).all packRemLoadOk = true := by decide +kernel

/-! ## An iteration -/

namespace LayerData

variable {D : LayerData} {first : ℕ}

/-- The four static words of `packLin`, and the records'. -/
theorem packLin_facts {f : FnId} {r rb bpp bcur b j0 m k a fp : ℕ} {rd : Reader}
    (h : MemL rd (D.packLin first fs cert f r rb bpp bcur b j0 m k a fp)) :
    MemL rd (D.recL first rb (ptr bcur) (loopRp fs cert f r j0 k a fp) (j0 + k) (j0 + m)) ∧
      ReadsAt rd (ptr a) (cellsList (D.run first (D.recK (j0 + k))).2.state) ∧
      ReadsAt rd (ptr bpp) D.c.point ∧ ReadsAt rd (ptr bcur) D.xs ∧ ReadsAt rd (ptr b) (D.chs first) := by
  obtain ⟨hr, hs⟩ := Main.memL_append.mp h
  exact ⟨hr, hs (a, _) List.mem_cons_self, hs (bpp, _) (List.mem_cons_of_mem _ List.mem_cons_self),
    hs (bcur, _) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)),
    hs (b, _) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))⟩

theorem packLin_static {f : FnId} {r rb bpp bcur b j0 m k a fp : ℕ} {e : ℕ × List E}
    (he : e = (a, cellsList (D.run first (D.recK (j0 + k))).2.state) ∨ e = (bpp, D.c.point) ∨
      e = (bcur, D.xs) ∨ e = (b, D.chs first)) :
    e ∈ D.packLin first fs cert f r rb bpp bcur b j0 m k a fp := by
  refine List.mem_append_right _ ?_
  rcases he with rfl | rfl | rfl | rfl <;> simp

/-- **An iteration of the eight-round loop on its words.** -/
theorem pack8_it (hpl : D.product.length = 47) (hpm : D.packMsgs.length = D.y)
    (hlm : D.localMsgs.length = 11) {f : FnId} {rb bpp bcur b tbE : ℕ} {k : ℕ} (hk : k < D.y / 8)
    (a fp : ℕ) {rd : Reader} (hL : MemL rd (D.packLin first fs cert f 224 rb bpp bcur b 0 (D.y / 8) k a fp))
    (hR : ReadsAt rd (ptr (fp + cert f (.n 224))) (cellsList (D.run first (D.recK (0 + (k + 1)))).2.state)) :
    ∃ σ : Val, loopParams.map σ = [gen ^ k, gen ^ (D.y / 8), ptr rb, ptr bpp, ptr b, ptr tbE] ∧
      (∀ x, Stmt.atom x ∈ pack8Pre → x.Holds rd σ) ∧ σ (.n 249) = gen ^ k * gen + gen ^ (D.y / 8) ∧
      σ (.n 251) = gen ^ k * gen ∧ σ (.n 244) = ptr (fp + cert f (.n 224)) ∧
      ∀ q ∈ pack8Pre.filterMap Stmt.loadS, ∃ i, (σ q.1).limb 0 * addressOfIndex q.2 = addressOfIndex i ∧
        (RegionL (D.packLin first fs cert f 224 rb bpp bcur b 0 (D.y / 8) k a fp) i ∨
          RegionL [(fp + cert f (.n 224), cellsList (D.run first (D.recK (0 + (k + 1)))).2.state)] i) := by
  have hy : D.y = D.c.point.length := rfl
  obtain ⟨hrec, hpa, hpp, hxs, hpt⟩ := packLin_facts hL
  rw [Nat.zero_add] at hrec hpa hR
  have e0 : loopRp fs cert f 224 0 k a fp k = ptr a := by simp [loopRp]
  have e1 : loopRp fs cert f 224 0 k a fp (k + 1) = ptr (fp + cert f (.n 224)) := by simp [loopRp]
  have r0 := recAt_of_recL hrec (j := k) le_rfl (by omega)
  have r1 := recAt_of_recL hrec (j := k + 1) (by omega) (by omega)
  have hs := pack8_honest hpl hpm r0 r1 (by rw [e0]; exact hpa) (by rw [e1]; exact hR) hpp hxs hpt hk
  rw [e1] at hs
  obtain ⟨σ, hp, hall, v6, v10, v14, l15, l16, v244, v249, v251⟩ :=
    pack8Block_complete (N := gen ^ (D.y / 8)) (tb := ptr tbE)
      (fun i ↦ if i = 244 then ptr (fp + cert f (.n 224)) else 0) (by simp) hs
  have e15 : σ (.n 15) = ptr a := by rw [← e0]; exact loadHolds_unique l15 r0.1
  have hk0 : D.recK k = 8 * k := by unfold recK; split <;> omega
  have e16 : σ (.n 16) = ptr bcur * gen ^ (48 + 16 * k) := by
    rw [loadHolds_unique l16 r0.2.1, recCur, hk0, show 48 + 2 * (8 * k) = 48 + 16 * k by ring]
  have hxl := xs_length hpl hpm hlm
  have hcl := chs_length (D := D) (first := first) hpm
  refine ⟨σ, hp, hall, v249, v251, v244, fun q hq ↦ ?_⟩
  have hg := List.all_eq_true.mp pack8_loads q hq
  obtain ⟨v, off⟩ := q
  simp only [pack8LoadOk, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    List.contains_iff_mem] at hg
  rcases hg with ((((⟨rfl, h⟩ | ⟨rfl, h⟩) | ⟨rfl, h⟩) | ⟨rfl, h⟩) | ⟨rfl, h⟩)
  · rw [v6]
    obtain ⟨e, he, hr⟩ := recL_region (D := D) (first := first) (rb := rb) (cur := ptr bcur)
      (rp := loopRp fs cert f 224 0 k a fp) (lo := 0 + k) (hi := 0 + D.y / 8) (j := k) (by omega) (by omega) h
    exact ⟨rb + k + off, ptr_mul_gen_limb rb k off, Or.inl ⟨e, List.mem_append_left _ he, hr⟩⟩
  · rw [e15]
    exact ⟨a + off, ptr_limb a off, Or.inl (regionL_of_mem (packLin_static (Or.inl rfl)) (by omega)
      (by rw [cellsList_length]; omega))⟩
  · rw [v10, ← pow_mul]
    exact (inR_entry (packLin_static (Or.inr (Or.inl rfl))) (by omega)).imp fun _ h ↦ ⟨h.1, Or.inl h.2⟩
  · rw [e16]
    exact (inR_entry (packLin_static (Or.inr (Or.inr (Or.inl rfl)))) (by omega)).imp
      fun _ h ↦ ⟨h.1, Or.inl h.2⟩
  · rw [v14, ← pow_mul]
    exact (inR_entry (packLin_static (Or.inr (Or.inr (Or.inr rfl)))) (by omega)).imp
      fun _ h ↦ ⟨h.1, Or.inl h.2⟩

/-- **An iteration of the remainder loop on its words.** -/
theorem packRem_it (hpl : D.product.length = 47) (hpm : D.packMsgs.length = D.y)
    (hlm : D.localMsgs.length = 11) {f : FnId} {rb bpp bcur b tbE : ℕ} {k : ℕ} (hk : k < D.y % 8)
    (a fp : ℕ) {rd : Reader}
    (hL : MemL rd (D.packLin first fs cert f 27 rb bpp bcur b (D.y / 8) (D.y % 8) k a fp))
    (hR : ReadsAt rd (ptr (fp + cert f (.n 27)))
      (cellsList (D.run first (D.recK (D.y / 8 + (k + 1)))).2.state)) :
    ∃ σ : Val, loopParams.map σ = [gen ^ k, gen ^ (D.y % 8), ptr rb * gen ^ (D.y / 8),
        ptr bpp * (gen ^ (D.y / 8)) ^ 8, ptr tbE, ptr b * (gen ^ (D.y / 8)) ^ 8] ∧
      (∀ x, Stmt.atom x ∈ packRemPre → x.Holds rd σ) ∧ σ (.n 54) = gen ^ k * gen + gen ^ (D.y % 8) ∧
      σ (.n 56) = gen ^ k * gen ∧ σ (.n 42) = ptr (fp + cert f (.n 27)) ∧
      ∀ q ∈ packRemPre.filterMap Stmt.loadS, ∃ i, (σ q.1).limb 0 * addressOfIndex q.2 = addressOfIndex i ∧
        (RegionL (D.packLin first fs cert f 27 rb bpp bcur b (D.y / 8) (D.y % 8) k a fp) i ∨
          RegionL [(fp + cert f (.n 27), cellsList (D.run first (D.recK (D.y / 8 + (k + 1)))).2.state)] i) := by
  have hy : D.y = D.c.point.length := rfl
  obtain ⟨hrec, hpa, hpp, hxs, hpt⟩ := packLin_facts hL
  have e0 : loopRp fs cert f 27 (D.y / 8) k a fp (D.y / 8 + k) = ptr a := by simp [loopRp]
  have e1 : loopRp fs cert f 27 (D.y / 8) k a fp (D.y / 8 + k + 1) = ptr (fp + cert f (.n 27)) := by
    simp [loopRp]
  have r0 := recAt_of_recL hrec (j := D.y / 8 + k) le_rfl (by omega)
  have r1 := recAt_of_recL hrec (j := D.y / 8 + k + 1) (by omega) (by omega)
  have hs := packRem_honest hpl hpm r0 r1 (by rw [e0]; exact hpa) (by rw [e1]; exact hR) hpp hxs hpt hk
  rw [e1] at hs
  obtain ⟨σ, hp, hall, v6, v7, v40, l9, l10, v42, v54, v56⟩ :=
    packRemBlock_complete (N := gen ^ (D.y % 8)) (tb := ptr tbE)
      (fun i ↦ if i = 42 then ptr (fp + cert f (.n 27)) else 0) (by simp) hs
  have hrx : ptr rb * gen ^ (D.y / 8) * gen ^ k = ptr rb * gen ^ (D.y / 8 + k) := by
    rw [mul_assoc, ← pow_add]
  rw [hrx] at l9 l10 v6
  have e9 : σ (.n 9) = ptr a := by rw [← e0]; exact loadHolds_unique l9 r0.1
  have hk0 : D.recK (D.y / 8 + k) = 8 * (D.y / 8) + k := by unfold recK; split <;> omega
  have e10 : σ (.n 10) = ptr bcur * gen ^ (48 + 2 * (8 * (D.y / 8) + k)) := by
    rw [loadHolds_unique l10 r0.2.1, recCur, hk0]
  have hpw : ∀ p : E, p * (gen ^ (D.y / 8)) ^ 8 * gen ^ k = p * gen ^ (D.y / 8 * 8 + k) := fun p ↦ by
    rw [mul_assoc, ← pow_mul, ← pow_add]
  rw [hpw] at v7 v40
  have hxl := xs_length hpl hpm hlm
  have hcl := chs_length (D := D) (first := first) hpm
  refine ⟨σ, hp, hall, v54, v56, v42, fun q hq ↦ ?_⟩
  have hg := List.all_eq_true.mp packRem_loads q hq
  obtain ⟨v, off⟩ := q
  simp only [packRemLoadOk, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    List.contains_iff_mem] at hg
  rcases hg with ((((⟨rfl, h⟩ | ⟨rfl, h⟩) | ⟨rfl, h⟩) | ⟨rfl, h⟩) | ⟨rfl, h⟩)
  · rw [v6]
    obtain ⟨e, he, hr⟩ := recL_region (D := D) (first := first) (rb := rb) (cur := ptr bcur)
      (rp := loopRp fs cert f 27 (D.y / 8) k a fp) (lo := D.y / 8 + k) (hi := D.y / 8 + D.y % 8)
      (j := D.y / 8 + k) le_rfl (by omega) h
    exact ⟨rb + (D.y / 8 + k) + off, ptr_mul_gen_limb rb _ off, Or.inl ⟨e, List.mem_append_left _ he, hr⟩⟩
  · rw [e9]
    exact ⟨a + off, ptr_limb a off, Or.inl (regionL_of_mem (packLin_static (Or.inl rfl)) (by omega)
      (by rw [cellsList_length]; omega))⟩
  · rw [v7, h]
    exact (inR_entry (packLin_static (Or.inr (Or.inl rfl))) (by omega)).imp fun _ h ↦ ⟨h.1, Or.inl h.2⟩
  · rw [e10]
    exact (inR_entry (packLin_static (Or.inr (Or.inr (Or.inl rfl)))) (by omega)).imp
      fun _ h ↦ ⟨h.1, Or.inl h.2⟩
  · rw [v40, h]
    exact (inR_entry (packLin_static (Or.inr (Or.inr (Or.inr rfl)))) (by omega)).imp
      fun _ h ↦ ⟨h.1, Or.inl h.2⟩

end LayerData

/-! ## The loops -/

/-- **The eight-round loop entered on the run `a`**: within `⌊y/8⌋` frames and its last tail
frame, returning its iterations' runs. -/
theorem packLoop_completeAtFBT {first : ℕ} (hf : first < 2) (hrf : Lift.RunsFit fs cert) (κ : ℕ)
    (D : LayerData) (hpl : D.product.length = 47) (hpm : D.packMsgs.length = D.y)
    (hlm : D.localMsgs.length = 11) (hm0 : 0 < D.y / 8) (hy : D.y ≤ 30) (rb bpp bcur b tbE a : ℕ) :
    CompleteAtFBT fs cert κ (packLoopName first)
      (fun fp ↦ D.packLin first fs cert (packLoopName first) 224 rb bpp bcur b 0 (D.y / 8) 0 a fp)
      [1, gen ^ (D.y / 8), ptr rb, ptr bpp, ptr b, ptr tbE]
      (fun fp rets Lout ↦ rets = [] ∧ Lout = loopOut fs cert (packLoopName first) 224
        (fun k ↦ (D.run first (D.recK (0 + k))).2.state) (D.y / 8) 0 fp) exT
      (D.y / 8 * fs (packLoopName first) + fs (tailKey (packLoopName first))) := by
  obtain ⟨fn, hfind, hbody, hpar⟩ := find_pack8 hf
  obtain ⟨ha, hal, hnl⟩ := pack8_kernel
  have H := loopRuns_completeAtLR (fs := fs) (cert := cert) hfind (packLoop_loop hf) κ (c0 := 249) (cx := 251)
    (by rw [hbody]; rfl) hpar (allAtoms_of_all pack8Pre_atoms) pack8_run ha hal hnl
    (runFit hrf hfind (by rw [hbody]; exact List.mem_append_left _ pack8_run)) (m := D.y / 8) (by omega)
    (ptr rb) (ptr bpp) (ptr b) (ptr tbE) (fun k ↦ (D.run first (D.recK (0 + k))).2.state)
    (fun k a fp ↦ D.packLin first fs cert (packLoopName first) 224 rb bpp bcur b 0 (D.y / 8) k a fp)
    (fun k hk a fp _ hL hR ↦ LayerData.pack8_it hpl hpm hlm hk a fp hL hR)
    (fun k hk a fp _ hL hR ↦ LayerData.packLin_mem hk hL hR)
    (fun k _ a fp i hi ↦ LayerData.packLin_reg hi) 0 hm0 a
  rw [pow_zero, Nat.sub_zero] at H
  exact CompleteAtFBT.toE (CompleteAtDem.toFBT (completeAt_ofLRDem H fun _ hx ↦ hx)) (packLoop_exactOk first)

/-- **The remainder loop entered on the run `a`**: within `y mod 8` frames and its last tail
frame, returning its iterations' runs. -/
theorem remLoop_completeAtFBT {first : ℕ} (hf : first < 2) (hrf : Lift.RunsFit fs cert) (κ : ℕ)
    (D : LayerData) (hpl : D.product.length = 47) (hpm : D.packMsgs.length = D.y)
    (hlm : D.localMsgs.length = 11) (hm0 : 0 < D.y % 8) (rb bpp bcur b tbE a : ℕ) :
    CompleteAtFBT fs cert κ (remLoopName first)
      (fun fp ↦ D.packLin first fs cert (remLoopName first) 27 rb bpp bcur b (D.y / 8) (D.y % 8) 0 a fp)
      [1, gen ^ (D.y % 8), ptr rb * gen ^ (D.y / 8), ptr bpp * (gen ^ (D.y / 8)) ^ 8, ptr tbE,
        ptr b * (gen ^ (D.y / 8)) ^ 8]
      (fun fp rets Lout ↦ rets = [] ∧ Lout = loopOut fs cert (remLoopName first) 27
        (fun k ↦ (D.run first (D.recK (D.y / 8 + k))).2.state) (D.y % 8) 0 fp) exT
      (D.y % 8 * fs (remLoopName first) + fs (tailKey (remLoopName first))) := by
  obtain ⟨fn, hfind, hbody, hpar⟩ := find_packRem hf
  obtain ⟨ha, hal, hnl⟩ := packRem_kernel
  have H := loopRuns_completeAtLR (fs := fs) (cert := cert) hfind (remLoop_loop hf) κ (c0 := 54) (cx := 56)
    (by rw [hbody]; rfl) hpar (allAtoms_of_all packRemPre_atoms) packRem_run ha hal hnl
    (runFit hrf hfind (by rw [hbody]; exact List.mem_append_left _ packRem_run)) (m := D.y % 8) (by omega)
    (ptr rb * gen ^ (D.y / 8)) (ptr bpp * (gen ^ (D.y / 8)) ^ 8) (ptr tbE) (ptr b * (gen ^ (D.y / 8)) ^ 8)
    (fun k ↦ (D.run first (D.recK (D.y / 8 + k))).2.state)
    (fun k a fp ↦ D.packLin first fs cert (remLoopName first) 27 rb bpp bcur b (D.y / 8) (D.y % 8) k a fp)
    (fun k hk a fp _ hL hR ↦ LayerData.packRem_it hpl hpm hlm hk a fp hL hR)
    (fun k hk a fp _ hL hR ↦ LayerData.packLin_mem hk hL hR)
    (fun k _ a fp i hi ↦ LayerData.packLin_reg hi) 0 hm0 a
  rw [pow_zero, Nat.sub_zero] at H
  exact CompleteAtFBT.toE (CompleteAtDem.toFBT (completeAt_ofLRDem H fun _ hx ↦ hx)) (remLoop_exactOk first)

end
end LeanVM.Guest.Functions.VerifySub
