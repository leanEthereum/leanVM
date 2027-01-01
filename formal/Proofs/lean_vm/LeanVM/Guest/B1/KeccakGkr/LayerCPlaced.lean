/-
  LeanVM.Guest.B1.KeccakGkr.LayerCPlaced

  `keccak_layer` is complete, placed, within its words.
-/

module

public import LeanVM.Guest.B1.KeccakGkr.LayerCLift
public import LeanVM.Guest.B1.KeccakGkr.LayerCLift1
public import LeanVM.Guest.B1.KeccakGkr.LayerCLoop
public import LeanVM.Guest.B1.KeccakGkr.FlatGRBE
public import LeanVM.Guest.Memory.LiftPure
import LeanVM.Guest.LitRef
import LeanVM.Guest.ValRef
import LeanVM.Guest.B1.KeccakGkr.LayerCG
import LeanVM.Guest.B1.KeccakGkr.LayerCC
import LeanVM.Guest.B1.KeccakGkr.LayerCSpec
import LeanVM.Guest.B1.KeccakGkr.LayerCG1
import LeanVM.Guest.B1.KeccakGkr.LayerW
import LeanVM.Guest.B1.KeccakGkr.LocalRounds
import LeanVM.Guest.B1.KeccakGkr.StoreFacts
import LeanVM.Guest.B1.KeccakGkr.PackChain
import LeanVM.Guest.Exact.Free
import LeanVM.Guest.Memory.GuestWf
import LeanVM.Core.Value.Bits
import LeanVM.Core.Value.FieldBits
import LeanVM.Core.StmtsAppend
import Mathlib.Data.List.GetD
import LeanVM.Protocol.Keccak.Rmfe
import Mathlib.Tactic.IntervalCases
public import LeanVM.Core.Memory.Atoms
import LeanVM.Guest.Data.ValNames.«keccak_layer__L0»
import LeanVM.Guest.Data.ValNames.«keccak_layer__L1»

/-!
# `keccak_layer`, complete and placed

`layerWords`: the layer's frame, its buffers, the two loops' runs. `layer_completeAtFBE`: on the
caller's words (`layerLin`), the layer's honest run returns the address of `β`'s run
(`layRunAt`) and the cursor past the words it reads, and leaves its buffers (`layerBufs`, the
records' state pointers some `rp`) and `β`'s run holding the state after `β`, by a tree exact at
every node, within `layerWords`.

The proof is `completeAt_flatGRBE`'s: the frame runs of `s` (`sRunAt`, record `0`'s state) and of
`β` (`layRunAt`, returned); the callees the two pack loops (`layerKids`), each iteration's run in
its frame (`packLoop_completeAtFBT`, `remLoop_completeAtFBT`), record `j`'s pointer `layerRp`
naming `s`'s run, an eight-round iteration's or a remainder iteration's; the honest valuation
`layerσ` with the oracle `layerW` (the buffers' bases, the frame runs' addresses) satisfies the
body (`layer_body_complete`).
-/

namespace LeanVM.Guest.B1.VerifySub

set_option guest.valFn "keccak_layer__L1"

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Guest.B1
open LeanVM.Core.Memory LeanVM.Guest.Memory LeanVM.Guest.B1.Fwd
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Main (MemL RegionL)

@[expose] public section

/-- **`keccak_layer`'s words**: its frame, its buffers (`y + 33 + 11 + 25 + 7`), the eight-round
pack loop's (its frame and `⌊y/8⌋` iterations of at most `KP` words) and the remainder loop's (its
frame and `y % 8` iterations of at most `KR` words). -/
def layerWords (fs : FnId → ℕ) (first y KP KR : ℕ) : ℕ :=
  fs (layerName first) + (y + 76) + (fs (packLoopName first) + y / 8 * KP) +
    (fs (remLoopName first) + y % 8 * KR)

/-! ## The layout of the runs -/

/-- Iteration `i`'s run of the eight-round loop entered at `fpP`. -/
def packRunAt (fs : FnId → ℕ) (cert : FnId → V → ℕ) (first fpP i : ℕ) : ℕ :=
  fpP + i * fs (packLoopName first) + cert (packLoopName first) (.n lit% pkRunV)

/-- Iteration `i`'s run of the remainder loop entered at `fpR`. -/
def remRunAt (fs : FnId → ℕ) (cert : FnId → V → ℕ) (first fpR i : ℕ) : ℕ :=
  fpR + i * fs (remLoopName first) + cert (remLoopName first) (.n lit% remRunV)

/-- The run record `⌊y/8⌋` names: `s`'s when the eight-round loop is skipped, else its last
iteration's. -/
def midRunAt (fs : FnId → ℕ) (cert : FnId → V → ℕ) (D : LayerData) (first fp fpP : ℕ) : ℕ :=
  if D.y / 8 = 0 then sRunAt cert first fp else packRunAt fs cert first fpP (D.y / 8 - 1)

/-- **The records' state pointers**, the layer at `fp`, the loops entered at `fpP` and `fpR`. -/
noncomputable def layerRp (fs : FnId → ℕ) (cert : FnId → V → ℕ) (D : LayerData)
    (first fp fpP fpR j : ℕ) : E :=
  if j = 0 then ptr (sRunAt cert first fp)
  else if j ≤ D.y / 8 then ptr (packRunAt fs cert first fpP (j - 1))
  else ptr (remRunAt fs cert first fpR (j - D.y / 8 - 1))

/-- The states the eight-round loop's iterations start from, and the remainder loop's. -/
noncomputable def packSt (D : LayerData) (first k : ℕ) : KeccakState := (D.run first (D.recK (0 + k))).2.state
noncomputable def remSt (D : LayerData) (first k : ℕ) : KeccakState :=
  (D.run first (D.recK (D.y / 8 + k))).2.state

/-- **The layer's callees** at `fp`, its buffers from `fp + fs (layerName first)`: the eight-round
loop on records `0 ..= ⌊y/8⌋`, from `s`'s run, and the remainder loop on records
`⌊y/8⌋ ..= ⌊y/8⌋ + y mod 8`, from `midRunAt`. -/
noncomputable def layerKids (fs : FnId → ℕ) (cert : FnId → V → ℕ) (D : LayerData) (first : ℕ)
    (CL : ClaimLay) (bcur fp : ℕ) : List KidG :=
  [⟨packLoopName first, decide (1 + gen ^ (D.y / 8) ≠ 0),
    fun _ ↦ [1, gen ^ (D.y / 8), ptr (fp + fs (layerName first) + D.y), ptr CL.bpp,
      ptr (fp + fs (layerName first))],
    fun ps ↦ D.packLin first fs cert (packLoopName first) lit% pkRunV (fp + fs (layerName first) + D.y) CL.bpp
      bcur (fp + fs (layerName first)) 0 (D.y / 8) 0 (sRunAt cert first fp) (ps.getLastD 0),
    fun ps rets Lout ↦ rets = [] ∧
      Lout = loopOut fs cert (packLoopName first) lit% pkRunV (packSt D first) (D.y / 8) 0 (ps.getLastD 0)⟩,
   ⟨remLoopName first, decide (1 + gen ^ (D.y % 8) ≠ 0),
    fun _ ↦ [1, gen ^ (D.y % 8), ptr (fp + fs (layerName first) + D.y) * gen ^ (D.y / 8),
      ptr CL.bpp * (gen ^ (D.y / 8)) ^ 8, ptr (fp + fs (layerName first)) * (gen ^ (D.y / 8)) ^ 8],
    fun ps ↦ D.packLin first fs cert (remLoopName first) lit% remRunV (fp + fs (layerName first) + D.y) CL.bpp
      bcur (fp + fs (layerName first)) (D.y / 8) (D.y % 8) 0
      (midRunAt fs cert D first fp (ps.dropLast.getLastD 0)) (ps.getLastD 0),
    fun ps rets Lout ↦ rets = [] ∧
      Lout = loopOut fs cert (remLoopName first) lit% remRunV (remSt D first) (D.y % 8) 0 (ps.getLastD 0)⟩]

/-- **The oracle**: the buffers' bases and the frame runs' addresses. -/
noncomputable def layerW (fs : FnId → ℕ) (cert : FnId → V → ℕ) (D : LayerData) (first fp i : ℕ) : E :=
  if i = layOff first + v% "points" then ptr (fp + fs (layerName first))
  else if i = layOff first + v% "rounds" then ptr (fp + fs (layerName first) + D.y)
  else if i = layOff first + v% "s_addr" then ptr (sRunAt cert first fp)
  else if i = layOff first + v% "local_point" then ptr (fp + fs (layerName first) + D.y + 33)
  else if i = tW first + 24 then ptr (fp + fs (layerName first) + D.y + 44)
  else if i = topV (tW first + 12) + 3 then ptr (fp + fs (layerName first) + D.y + 69)
  else if i = topV (tW first + 12) + 305 then ptr (layRunAt cert first fp)
  else 0

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ}

theorem layer_idx {first : ℕ} (hf : first < 2) :
    layOff first ≤ 15 ∧ locOff first + val% «keccak_layer__L0» "t_cell[5]" < tW first ∧
        tW first + 24 < topV (tW first + 12) := by
  interval_cases first <;> exact ⟨by decide, by decide +kernel, by decide +kernel⟩

set_option hygiene false in
/-- A value of the oracle, by the cells' order (`layer_idx`). -/
local macro "layerW_tac" : tactic => `(tactic| (
  obtain ⟨h0, h1, h2⟩ := layer_idx hf
  unfold layerW
  generalize topV (tW first + 12) = U at *
  generalize tW first = T at *
  generalize layOff first = o at *
  split_ifs <;> first | omega | rfl))

theorem layerW_Point {first : ℕ} (hf : first < 2) (D : LayerData) (fp : ℕ) :
    layerW fs cert D first fp (layOff first + v% "points") = ptr (fp + fs (layerName first)) := by layerW_tac

theorem layerW_Rounds {first : ℕ} (hf : first < 2) (D : LayerData) (fp : ℕ) :
    layerW fs cert D first fp (layOff first + v% "rounds") = ptr (fp + fs (layerName first) + D.y) := by layerW_tac

theorem layerW_RunAddr {first : ℕ} (hf : first < 2) (D : LayerData) (fp : ℕ) :
    layerW fs cert D first fp (layOff first + v% "s_addr") = ptr (sRunAt cert first fp) := by layerW_tac

theorem layerW_Local {first : ℕ} (hf : first < 2) (D : LayerData) (fp : ℕ) :
    layerW fs cert D first fp (layOff first + v% "local_point") = ptr (fp + fs (layerName first) + D.y + 33) := by
        layerW_tac

theorem layerW_Lanes {first : ℕ} (hf : first < 2) (D : LayerData) (fp : ℕ) :
    layerW fs cert D first fp (tW first + 24) = ptr (fp + fs (layerName first) + D.y + 44) := by layerW_tac

theorem layerW_Flips {first : ℕ} (hf : first < 2) (D : LayerData) (fp : ℕ) :
    layerW fs cert D first fp (topV (tW first + 12) + 3) = ptr (fp + fs (layerName first) + D.y + 69) := by layerW_tac

theorem layerW_Beta {first : ℕ} (hf : first < 2) (D : LayerData) (fp : ℕ) :
    layerW fs cert D first fp (topV (tW first + 12) + 305) = ptr (layRunAt cert first fp) := by layerW_tac

/-! ## The callees' words from the layer's -/

namespace LayerData

variable {D : LayerData} {first : ℕ}

/-- **Records `lo ..= hi` from the records' buffer**, their state pointers agreeing. -/
theorem recL_of_recWords {rd : Reader} {rb : ℕ} {cur : E} {rp rp' : ℕ → E} {lo hi : ℕ}
    (h : ReadsAt rd (ptr rb) (D.recWords first cur rp)) (hhi : hi ≤ D.y / 8 + D.y % 8)
    (h11 : hi < 11) (hrp : ∀ j, lo ≤ j → j ≤ hi → rp' j = rp j) :
    MemL rd (D.recL first rb cur rp' lo hi) := by
  have key : ∀ f < 3, ∀ i < hi + 1 - lo, LoadHolds rd (ptr rb) (11 * f + lo + i)
      (D.recField first cur rp' f (lo + i)) := by
    intro f hf i hi'
    have := h (11 * f + lo + i) (by rw [recWords_length]; omega)
    simp only [recWords, List.getElem_map, List.getElem_range] at this
    rw [show (11 * f + lo + i) % 11 = lo + i by omega, show (11 * f + lo + i) / 11 = f by omega] at this
    simp only [show lo + i ≤ D.y / 8 + D.y % 8 by omega, ↓reduceIte] at this
    have e : D.recField first cur rp' f (lo + i) = D.recField first cur rp f (lo + i) := by
      unfold recField
      split_ifs
      · exact hrp _ (by omega) (by omega)
      all_goals rfl
    rw [e]
    exact this
  have row : ∀ f < 3, ReadsAt rd (ptr (rb + 11 * f + lo)) (D.recRow first cur rp' f lo hi) := by
    intro f hf i hi'
    rw [recRow_length] at hi'
    simp only [recRow, List.getElem_map, List.getElem_range]
    rw [show rb + 11 * f + lo = rb + (11 * f + lo) by omega, loadHolds_ptr_add,
      show 11 * f + lo + i = 11 * f + lo + i from rfl]
    exact key f hf i hi'
  intro q hq
  simp only [recL, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact row 0 (by norm_num)
  · exact row 1 (by norm_num)
  · exact row 2 (by norm_num)

theorem recL_region_words {rb : ℕ} {cur : E} {rp rp' : ℕ → E} {lo hi i : ℕ} (h11 : hi < 11)
    (h : RegionL (D.recL first rb cur rp' lo hi) i) :
    RegionL [(rb, D.recWords first cur rp)] i := by
  obtain ⟨q, hq, h1, h2⟩ := h
  simp only [recL, List.mem_cons, List.not_mem_nil, or_false] at hq
  refine ⟨_, List.mem_singleton_self _, ?_, ?_⟩ <;> simp only [recWords_length]
  all_goals rcases hq with rfl | rfl | rfl <;> simp only [recRow_length] at h1 h2 <;> omega

end LayerData

theorem getLastD_snoc (ps : List ℕ) (p : ℕ) : (ps ++ [p]).getLastD 0 = p := by
  simp [List.getLastD_eq_getLast?]

theorem dropLast_snoc (ps : List ℕ) (p : ℕ) : (ps ++ [p]).dropLast = ps := List.dropLast_concat

theorem packLoop_ne_rem (first : ℕ) : packLoopName first ≠ remLoopName first := by
  unfold packLoopName remLoopName; split <;> decide

theorem taken_pos {m : ℕ} (h : decide (1 + gen ^ m ≠ 0) = true) : 0 < m := by
  rcases Nat.eq_zero_or_pos m with h0 | h0
  · subst h0
    exact absurd (e_add_eq_zero_iff.mpr (pow_zero gen).symm) (by simpa using h)
  · exact h0

theorem taken_of_pos {m : ℕ} (h0 : 0 < m) (h : m ≤ 30) : decide (1 + gen ^ m ≠ 0) = true := by
  simpa using gen_pow_ne_one h0 (by unfold ordG; omega)

/-! ## The calls -/

theorem callSF_of_not_disp (σ : Val) {s : Stmt} (h : dispB s = false) :
    s.callSF σ = Main.Stmt.callS s := by
  cases s <;> simp_all [dispB, Stmt.callSF]

theorem layerPre_callSF {first : ℕ} (hf : first < 2) (σ : Val) :
    (layerPre first).filterMap (Stmt.callSF σ) = layerCalls first := by
  obtain ⟨-, -, -, hd, hc, -⟩ := layerPre_kernel hf
  rw [← hc]
  refine List.filterMap_congr fun s hs ↦ callSF_of_not_disp σ ?_
  have := List.all_eq_true.mp hd s hs
  simpa using this

theorem layerPre_noLoadIte {first : ℕ} (hf : first < 2) : (layerPre first).all noLoadIte = true := by
  interval_cases first <;> decide +kernel

theorem alloc_good {rd : Reader} {S : List Atom} {w : ℕ → E} {σ : Val} {pre : List Stmt}
    (hg : ∀ s ∈ pre, GoodS rd S w σ s) :
    ∀ x ∈ pre.filterMap Main.Stmt.allocSz, σ x.1 = w x.1.idx := by
  intro x hx
  obtain ⟨s, hs, hsx⟩ := List.mem_filterMap.mp hx
  have h := hg s hs
  cases s with
  | atom a =>
    cases a with
    | hint hh =>
      cases hh with
      | alloc d n =>
        simp only [Main.Stmt.allocSz, Option.some.injEq] at hsx
        subst hsx
        exact h
      | allocDyn d sz =>
        simp only [Main.Stmt.allocSz, Option.some.injEq] at hsx
        subst hsx
        exact h
      | _ => simp [Main.Stmt.allocSz] at hsx
    | _ => simp [Main.Stmt.allocSz] at hsx
  | _ => simp [Main.Stmt.allocSz] at hsx

theorem s_run_mem {first : ℕ} : Stmt.atom (.frameAddr (.n (layOff first + v% "s_addr"))
    (vRun (layOff first + v% "s_run") 12)) ∈
    layerPre first := by
  simp [layerPre, packSetupT, addrT]

theorem beta_run_mem {first : ℕ} :
    Stmt.atom (.frameAddr (.n (topV (tW first + 12) + 305)) (vRun (tW first + 5) 12)) ∈ layerPre first := by
  simp [layerPre, tailPre, tailA3, addrT]

theorem runs_mem {σ : Val} {pre : List Stmt} {p r : ℕ} (h : Stmt.atom (.frameAddr (.n p) (vRun r 12)) ∈ pre) :
    (V.n r, 12) ∈ runs (pre.flatMap (flEvs σ)) :=
  List.mem_filterMap.mpr ⟨.atom (.frameAddr (.n p) (vRun r 12)),
    List.mem_flatMap.mpr ⟨_, h, List.mem_singleton_self _⟩, by rw [vRun_12]; rfl⟩

theorem inR0 {L : Main.Layout} {b : ℕ} {ws : List E} (hq : (b, ws) ∈ L) {off : ℕ} (h : off < ws.length) :
    ∃ i, (ptr b).limb 0 * addressOfIndex off = addressOfIndex i ∧ RegionL L i :=
  ⟨b + off, ptr_limb b off, regionL_of_mem hq (by omega) (by omega)⟩

theorem inRj {L : Main.Layout} {b : ℕ} {ws : List E} (hq : (b, ws) ∈ L) {j off : ℕ} (h : j + off < ws.length) :
    ∃ i, (ptr b * gen ^ j).limb 0 * addressOfIndex off = addressOfIndex i ∧ RegionL L i :=
  ⟨b + j + off, ptr_mul_gen_limb b j off, regionL_of_mem hq (by omega) (by omega)⟩

/-- **A `limbs` hint satisfying its equation is exact.** -/
theorem limbs_exact {rd : Reader} {S : List Atom} {w : ℕ → E} {σ : Val} {v : V} {ds : List V}
    (h : GoodS rd S w σ (.atom (.hint (.limbs v ds)))) : (Atom.hint (.limbs v ds)).Exact rd σ := by
  simp only [GoodS, Good] at h
  show ds.map σ = (List.range ds.length).map fun j ↦
    ofK ([(σ v).limb 0, (σ v).limb 1, (σ v).limb 2].getD j 0)
  refine List.ext_getElem (by simp) fun j h1 h2 ↦ ?_
  simp only [List.getElem_map, List.getElem_range]
  rw [h j (by simpa using h1), limbAt]
  split
  · rename_i hj
    interval_cases j <;> rfl
  · rename_i hj
    rw [List.getD_eq_default _ _ (by simp; omega)]
    simp

/-- **The layer complete and placed within `layerWords`**, by a tree exact at every node. -/
theorem layer_completeAtFBE {first : ℕ} (hf : first < 2) {κ : ℕ} (D : LayerData)
    (CL : ClaimLay) (spE bcur bout : ℕ) {p0 p1 iota st : E} {KP KR : ℕ}
    (hrf : Lift.RunsFit fs cert)
    (hri : ∀ f fn, coreProgram.find? f = some fn → ∀ p r rs p' r' rs',
      Atom.frameAddr p (r :: rs) ∈ blockAtoms fn.body →
      Atom.frameAddr p' (r' :: rs') ∈ blockAtoms fn.body →
      ∀ (k : ℕ) (hk : k < (r :: rs).length) (k' : ℕ) (hk' : k' < (r' :: rs').length),
        cert f r + k = cert f r' + k' → (r :: rs)[k] = (r' :: rs')[k'])
    (hKP : fs (packLoopName first) ≤ KP) (hKR : fs (remLoopName first) ≤ KR)
    (hD : D.Ok first iota p0 p1)
    (hCL : CL.Ok first D.c D.y) (htk : ∀ f, fs (tailKey f) ≤ fs f) :
    CompleteAtFBT fs cert κ (layerName first)
      (fun fp ↦ layerLin D first CL spE bcur bout (fp + fs (layerName first)))
      [ptr spE, p0, p1, ptr bcur, gen ^ D.y, gen ^ (D.y / 8), gen ^ (D.y % 8), ptr CL.bclaim,
        ptr bout, iota, st]
      (fun fp rets Lout ↦ rets = D.rets (ptr bcur) (ptr (layRunAt cert first fp)) ∧
        ∃ rp : ℕ → E, Lout = layerBufs D first (ptr bcur) rp (fp + fs (layerName first)) ++
          [(layRunAt cert first fp, cellsList (D.betaSt first))])
      exT (layerWords fs first D.y KP KR) := by
  have hy1 := hD.y_pos
  have hy30 := hD.y_le
  have hpl := hD.product_len
  have hpm := hD.pack_len
  have hlm := hD.local_len
  obtain ⟨fn, hfind, hbody, hparams⟩ := layer_fn hf
  obtain ⟨hflat, haddrs, halloc, -, -, hloads⟩ := layerPre_kernel hf
  obtain ⟨hO, hT1, hT2⟩ := layer_idx hf
  have hlocL : (D.locPt first).length = 11 := by
    rw [LayerData.locPt, LayerData.loc, layerLocal, localRunF_length, hlm]
  have hchsL := LayerData.chs_length (D := D) (first := first) hpm
  have hxl := LayerData.xs_length hpl hpm hlm
  have hbody' : fn.body = layerPre first ⧺ [.ret (layerVs first)] := hbody.trans (layerT_pre first)
  -- the frame runs fit and lie apart
  have mS : Stmt.atom (.frameAddr (.n (layOff first + v% "s_addr")) (vRun (layOff first + v% "s_run") 12)) ∈ fn.body :=
      by
    rw [hbody']; exact List.mem_append_left _ s_run_mem
  have mB : Stmt.atom (.frameAddr (.n (topV (tW first + 12) + 305)) (vRun (tW first + 5) 12)) ∈ fn.body := by
    rw [hbody']; exact List.mem_append_left _ beta_run_mem
  have fitS := runFit hrf hfind mS
  have fitB := runFit hrf hfind mB
  have apart : cert (layerName first) (.n (layOff first + v% "s_run")) + 12 ≤ cert (layerName first)
      (.n (tW first + 5)) ∨
      cert (layerName first) (.n (tW first + 5)) + 12 ≤ cert (layerName first) (.n (layOff first + v% "s_run")) := by
    rw [vRun_12] at mS mB
    by_contra hc
    rcases le_total (cert (layerName first) (.n (layOff first + v% "s_run")))
        (cert (layerName first) (.n (tW first + 5)))
      with h | h
    · have e := hri _ _ hfind _ _ _ _ _ _ (mem_blockAtoms mS) (mem_blockAtoms mB)
        (cert (layerName first) (.n (tW first + 5)) - cert (layerName first) (.n (layOff first + v% "s_run")))
        (by simp; omega) 0 (by simp) (by omega)
      rw [vRun12_get _ _ (by omega), vRun12_get _ _ (by omega)] at e
      have := congrArg V.idx e
      simp only at this
      omega
    · have e := hri _ _ hfind _ _ _ _ _ _ (mem_blockAtoms mB) (mem_blockAtoms mS)
        (cert (layerName first) (.n (layOff first + v% "s_run")) - cert (layerName first) (.n (tW first + 5)))
        (by simp; omega) 0 (by simp) (by omega)
      rw [vRun12_get _ _ (by omega), vRun12_get _ _ (by omega)] at e
      have := congrArg V.idx e
      simp only at this
      omega
  have hne := packLoop_ne_rem first
  refine CompleteAtFBT.mono_bound ?_ (show fs (layerName first) + (layerSizes D).sum +
      (fs (packLoopName first) + D.y / 8 * KP + (fs (remLoopName first) + D.y % 8 * KR)) ≤
        layerWords fs first D.y KP KR by
    simp only [layerSizes, layerWords, List.sum_cons, List.sum_nil]; omega)
  refine completeAt_flatGRBE (fs := fs) (cert := cert) hfind (layer_loop hf) κ _ _ hbody' hflat
    (layerPre_noLoadIte hf) (layerSizes D)
    (fun fp fps ↦ layerOwn D first (ptr bcur) (layerRp fs cert D first fp (fps.getD 0 0) (fps.getD 1 0)))
    (fun _ _ ↦ ?_)
    (fun fp _ ↦ [(layRunAt cert first fp, cellsList (D.betaSt first))])
    (fun fp _ ↦ [(sRunAt cert first fp, cellsList (D.stS first))])
    (fun fp _ q hq ↦ ?_) (fun fp _ ↦ ?_)
    (fun fp _ ↦ D.rets (ptr bcur) (ptr (layRunAt cert first fp))) _
    (fun fp fps ↦ ⟨rfl, _, rfl⟩)
    (fun fp ↦ layerKids fs cert D first CL bcur fp)
    [D.y / 8 * fs (packLoopName first) + fs (tailKey (packLoopName first)),
      D.y % 8 * fs (remLoopName first) + fs (tailKey (remLoopName first))]
    (fs (packLoopName first) + D.y / 8 * KP + (fs (remLoopName first) + D.y % 8 * KR))
    (fun fp ↦ ⟨fun ht ps ↦ ?_, fun ht ps ↦ ?_, trivial⟩) (fun fp ↦ ?_) ?_
  · -- the buffers' words fit
    simp only [layerOwn, layerSizes, List.forall₂_cons, List.Forall₂.nil, and_true]
    exact ⟨by rw [hchsL], by rw [recWords_length], by rw [hlocL], by rw [lanesOut_length],
      by simp [flipsOf]⟩
  · -- the runs in the frame
    simp only [List.mem_append, List.mem_singleton] at hq
    rcases hq with rfl | rfl <;> simp only [layRunAt, sRunAt, cellsList_length] <;> exact ⟨by omega, by omega⟩
  · -- apart
    simp only [List.singleton_append, DisjL, List.pairwise_pair, layRunAt, sRunAt, cellsList_length]
    omega
  · -- the eight-round loop
    simp only [getLastD_snoc, List.headD_cons]
    exact packLoop_completeAtFBT hf hrf κ D hpl hpm hlm (taken_pos ht) hy30 _ _ _ _ _
  · -- the remainder loop
    simp only [getLastD_snoc, dropLast_snoc, List.tail_cons, List.headD_cons]
    exact remLoop_completeAtFBT hf hrf κ D hpl hpm hlm (taken_pos ht) _ _ _ _ _
  · -- the callees' words
    have h1 := htk (packLoopName first)
    have h2 := htk (remLoopName first)
    have m1 := Nat.mul_le_mul_left (D.y / 8) hKP
    have m2 := Nat.mul_le_mul_left (D.y % 8) hKR
    simp only [layerKids, kidsGBound, List.headD_cons, List.tail_cons]
    split_ifs <;> omega
  -- the honest valuation
  intro fp fps outs hlen _ ho rd hlow hRL hB hLin hto
  obtain ⟨fpP, fpR, rfl⟩ : ∃ a c, fps = [a, c] := by
    rcases fps with _ | ⟨a, _ | ⟨c, _ | ⟨_, _⟩⟩⟩ <;> simp [layerKids] at hlen
    exact ⟨a, c, rfl⟩
  obtain ⟨o1, o2, rfl⟩ : ∃ a c, outs = [a, c] := by
    rcases outs with _ | ⟨a, _ | ⟨c, _ | ⟨_, _⟩⟩⟩
    all_goals first | exact ⟨a, c, rfl⟩ | exact (show False from ho).elim |
      exact (show _ ∧ False from ho).2.elim | exact (show _ ∧ _ ∧ False from ho).2.2.elim
  obtain ⟨ho1, ho2, -⟩ : (decide (1 + gen ^ (D.y / 8) ≠ 0) = true → o1.1 = [] ∧
      o1.2 = loopOut fs cert (packLoopName first) lit% pkRunV (packSt D first) (D.y / 8) 0 fpP) ∧
    (decide (1 + gen ^ (D.y % 8) ≠ 0) = true → o2.1 = [] ∧
      o2.2 = loopOut fs cert (remLoopName first) lit% remRunV (remSt D first) (D.y % 8) 0 fpR) ∧ True := ho
  have hto' : MemL rd ((if decide (1 + gen ^ (D.y / 8) ≠ 0) then o1.2 else []) ++
      ((if decide (1 + gen ^ (D.y % 8) ≠ 0) then o2.2 else []) ++ [])) := hto
  simp only [List.getD_cons_zero, List.getD_cons_succ] at hB
  set b := fp + fs (layerName first) with hb
  set rpL := layerRp fs cert D first fp fpP fpR with hrpL
  have hB' : MemL rd (layerBufs D first (ptr bcur) rpL b) := hB
  rw [layerBufs_eq] at hB'
  -- the memory
  have mChs : ReadsAt rd (ptr b) (D.chs first) := hB' (b, _) List.mem_cons_self
  have mRec : ReadsAt rd (ptr (b + D.y)) (D.recWords first (ptr bcur) rpL) := hB' (b + D.y, _)
      (List.mem_cons_of_mem _ List.mem_cons_self)
  have mLoc : ReadsAt rd (ptr (b + D.y + 33)) (D.locPt first) := hB' (b + D.y + 33, _)
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have mLan : ReadsAt rd (ptr (b + D.y + 44)) (lanesOut (D.locPt first) (D.beta first).1) :=
    hB' (b + D.y + 44, _) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  have mFl : ReadsAt rd (ptr (b + D.y + 69)) (flipsOf (laterWeights (lanesOut (D.locPt first) (D.beta first).1)
      (eqKernel ((D.locPt first).take 6)))) := hB' (b + D.y + 69, _)
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ List.mem_cons_self))))
  have mSp : ReadsAt rd (ptr spE) (cellsList D.S) := hLin (spE, _) (List.mem_append_left _ List.mem_cons_self)
  have mOut : ReadsAt rd (ptr bout) (D.outW first (ptr b) (ptr (b + D.y + 44)) (ptr (b + D.y + 33))
      (ptr (b + D.y + 69))) := hLin (bout, _) (List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have mXs : ReadsAt rd (ptr bcur) D.xs := hLin (bcur, _) (List.mem_append_left _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  have mCL : MemL rd (CL.L first D.c) := fun q hq ↦ hLin q (List.mem_append_right _ hq)
  have mCw : ReadsAt rd (ptr CL.bclaim) CL.cw := mCL (CL.bclaim, _) (List.mem_append_left _ List.mem_cons_self)
  have mPp : ReadsAt rd (ptr CL.bpp) D.c.point := mCL (CL.bpp, _)
      (List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have mBeta : ReadsAt rd (ptr (layRunAt cert first fp)) (cellsList (D.betaSt first)) :=
    hRL (layRunAt cert first fp, _) (List.mem_append_left _ List.mem_cons_self)
  have mS : ReadsAt rd (ptr (sRunAt cert first fp)) (cellsList (D.stS first)) :=
    hRL (sRunAt cert first fp, _) (List.mem_append_right _ List.mem_cons_self)
  have hk0 : D.recK 0 = 0 := by simp [LayerData.recK]
  -- the records' states
  have hrp : ∀ j ≤ D.y / 8 + D.y % 8, ReadsAt rd (rpL j) (cellsList (D.run first (D.recK j)).2.state) := by
    intro j hj
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · simp only [hrpL, layerRp, ↓reduceIte, hk0, LayerData.run_zero]
      exact mS
    by_cases hjp : j ≤ D.y / 8
    · have ht := taken_of_pos (m := D.y / 8) (by omega) (by omega)
      have hm := hto' _ (List.mem_append_left _
        (by simp only [ht, ↓reduceIte, (ho1 ht).2]; exact mem_loopOut (i := j - 1) (by omega)))
      simp only [packSt, show 0 + (0 + (j - 1) + 1) = j by omega] at hm
      simp only [hrpL, layerRp, show j ≠ 0 by omega, hjp, ↓reduceIte, packRunAt]
      exact hm
    · have ht := taken_of_pos (m := D.y % 8) (by omega) (by omega)
      have hm := hto' _ (List.mem_append_right _ (List.mem_append_left _
        (by simp only [ht, ↓reduceIte, (ho2 ht).2]; exact mem_loopOut (i := j - D.y / 8 - 1) (by omega))))
      simp only [remSt, show D.y / 8 + (0 + (j - D.y / 8 - 1) + 1) = j by omega] at hm
      simp only [hrpL, layerRp, show j ≠ 0 by omega, hjp, ↓reduceIte, remRunAt]
      exact hm
  have hmid : rpL (D.y / 8) = ptr (midRunAt fs cert D first fp fpP) := by
    simp only [hrpL, layerRp, midRunAt]
    split_ifs <;> first | rfl | omega
  -- the callees' words
  have hrecP : ∀ j, 0 + 0 ≤ j → j ≤ 0 + D.y / 8 →
      loopRp fs cert (packLoopName first) lit% pkRunV 0 0 (sRunAt cert first fp) fpP j = rpL j := by
    intro j _ hj
    simp only [loopRp, hrpL, layerRp, packRunAt]
    split_ifs <;> first | rfl | omega
  have hrecR : ∀ j, D.y / 8 + 0 ≤ j → j ≤ D.y / 8 + D.y % 8 →
      loopRp fs cert (remLoopName first) lit% remRunV (D.y / 8) 0 (midRunAt fs cert D first fp fpP) fpR j = rpL j := by
    intro j h1 _
    by_cases hj : j = D.y / 8
    · subst hj; rw [hmid]; simp [loopRp]
    simp only [loopRp, hrpL, layerRp, remRunAt]
    split_ifs <;> first | rfl | omega
  have hmidS : ReadsAt rd (ptr (midRunAt fs cert D first fp fpP))
      (cellsList (D.run first (D.recK (D.y / 8 + 0))).2.state) := by
    rw [← hmid]; exact hrp _ (by omega)
  have hsS : ReadsAt rd (ptr (sRunAt cert first fp)) (cellsList (D.run first (D.recK (0 + 0))).2.state) := by
    simp only [Nat.add_zero, hk0, LayerData.run_zero]; exact mS
  have hpLin : MemL rd (D.packLin first fs cert (packLoopName first) lit% pkRunV (b + D.y) CL.bpp bcur b 0 (D.y / 8) 0
      (sRunAt cert first fp) fpP) := by
    refine Main.memL_append.mpr ⟨LayerData.recL_of_recWords mRec (by omega) (by omega) hrecP, ?_⟩
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact hsS
    · exact mPp
    · exact mXs
    · exact mChs
  have hrLin : MemL rd (D.packLin first fs cert (remLoopName first) lit% remRunV (b + D.y) CL.bpp bcur b (D.y / 8)
      (D.y % 8) 0 (midRunAt fs cert D first fp fpP) fpR) := by
    refine Main.memL_append.mpr ⟨LayerData.recL_of_recWords mRec (by omega) (by omega) hrecR, ?_⟩
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact hmidS
    · exact mPp
    · exact mXs
    · exact mChs
  refine ⟨?_, ?_, ?_⟩
  · show MemL rd (D.packLin first fs cert (packLoopName first) lit% pkRunV (b + D.y) CL.bpp bcur b 0 (D.y / 8) 0
      (sRunAt cert first fp) fpP ++ (D.packLin first fs cert (remLoopName first) lit% remRunV (b + D.y) CL.bpp bcur b
        (D.y / 8) (D.y % 8) 0 (midRunAt fs cert D first fp fpP) fpR ++ []))
    rw [List.append_nil]
    exact Main.memL_append.mpr ⟨hpLin, hrLin⟩
  · have hbufE : bufL (fp + fs (layerName first)) (layerSizes D) (layerOwn D first (ptr bcur)
        (layerRp fs cert D first fp ([fpP, fpR].getD 0 0) ([fpP, fpR].getD 1 0))) =
        layerBufs D first (ptr bcur) rpL b := rfl
    have rRec : ∀ i, RegionL [(b + D.y, D.recWords first (ptr bcur) rpL)] i →
        RegionL (bufL (fp + fs (layerName first)) (layerSizes D) (layerOwn D first (ptr bcur)
          (layerRp fs cert D first fp ([fpP, fpR].getD 0 0) ([fpP, fpR].getD 1 0)))) i := by
      intro i ⟨q, hq, h1, h2⟩
      rw [List.mem_singleton] at hq
      subst hq
      rw [hbufE, layerBufs_eq]
      exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, h1, h2⟩
    have rChs : ∀ i, b ≤ i → i < b + (D.chs first).length →
        RegionL (bufL (fp + fs (layerName first)) (layerSizes D) (layerOwn D first (ptr bcur)
          (layerRp fs cert D first fp ([fpP, fpR].getD 0 0) ([fpP, fpR].getD 1 0)))) i := by
      intro i h1 h2
      rw [hbufE, layerBufs_eq]
      exact ⟨_, List.mem_cons_self, h1, h2⟩
    have rLin : ∀ e ∈ [(CL.bpp, D.c.point), (bcur, D.xs)], ∀ i, e.1 ≤ i → i < e.1 + e.2.length →
        RegionL (layerLin D first CL spE bcur bout b) i := by
      intro e he i h1 h2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact ⟨_, List.mem_append_right _ (List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self)),
          h1, h2⟩
      · exact ⟨_, List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)),
          h1, h2⟩
    refine ⟨fun _ i hi ↦ ?_, fun _ i hi ↦ ?_, trivial⟩
    · obtain ⟨q, hq, h1, h2⟩ := hi
      rcases List.mem_append.mp hq with hq | hq
      · exact Or.inl (Or.inr (Or.inr (rRec i (LayerData.recL_region_words (by omega) ⟨q, hq, h1, h2⟩))))
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl
        · refine Or.inl (Or.inr (Or.inl ⟨_, List.mem_append_right _ List.mem_cons_self, h1, ?_⟩))
          simp only [cellsList_length] at h2 ⊢; exact h2
        · exact Or.inl (Or.inl (rLin _ List.mem_cons_self i h1 h2))
        · exact Or.inl (Or.inl (rLin _ (List.mem_cons_of_mem _ List.mem_cons_self) i h1 h2))
        · exact Or.inl (Or.inr (Or.inr (rChs i h1 h2)))
    · obtain ⟨q, hq, h1, h2⟩ := hi
      rcases List.mem_append.mp hq with hq | hq
      · exact Or.inl (Or.inr (Or.inr (rRec i (LayerData.recL_region_words (by omega) ⟨q, hq, h1, h2⟩))))
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl
        · simp only [cellsList_length] at h2
          by_cases h8 : D.y / 8 = 0
          · simp only [midRunAt, h8, ↓reduceIte] at h1 h2
            refine Or.inl (Or.inr (Or.inl ⟨_, List.mem_append_right _ List.mem_cons_self, h1, ?_⟩))
            simp only [cellsList_length]; exact h2
          · simp only [midRunAt, h8, ↓reduceIte] at h1 h2
            have ht := taken_of_pos (m := D.y / 8) (by omega) (by omega)
            refine Or.inr (Or.inr ⟨ht, ?_⟩)
            rw [(ho1 ht).2]
            refine ⟨_, mem_loopOut (i := D.y / 8 - 1) (by omega), ?_, ?_⟩
            · simp only [packRunAt] at h1; exact h1
            · simp only [packRunAt] at h2; simp only [cellsList_length]; exact h2
        · exact Or.inl (Or.inl (rLin _ List.mem_cons_self i h1 h2))
        · exact Or.inl (Or.inl (rLin _ (List.mem_cons_of_mem _ List.mem_cons_self) i h1 h2))
        · exact Or.inl (Or.inr (Or.inr (rChs i h1 h2)))
  · -- the honest valuation
    have hcr := ClaimLay.claimRec hCL mCL
    obtain ⟨hcwL, -, -, -, -, h2, h3, -, hwt⟩ := hCL
    have w1003 := layerW_Point (fs := fs) (cert := cert) hf D fp
    have w1004 := layerW_Rounds (fs := fs) (cert := cert) hf D fp
    have w1005 := layerW_RunAddr (fs := fs) (cert := cert) hf D fp
    have w1027 := layerW_Local (fs := fs) (cert := cert) hf D fp
    have wLan := layerW_Lanes (fs := fs) (cert := cert) hf D fp
    have wFl := layerW_Flips (fs := fs) (cert := cert) hf D fp
    have wBeta := layerW_Beta (fs := fs) (cert := cert) hf D fp
    obtain ⟨hV, hH⟩ := layer_body_complete (C := fun _ _ _ ↦ True) hf D (rd := rd)
      (w := layerW fs cert D first fp) (rp := rpL) (sp := ptr spE) (cur := ptr bcur)
      (claim := ptr CL.bclaim) (out := ptr bout) (st := st) (cw := CL.cw) hD mSp hcr mCw
      (by omega) mXs (by rw [w1003]; exact mChs) (by rw [w1004]; exact mRec) hrp
      (by rw [w1005]; simp [hrpL, layerRp]) (by rw [w1027]; exact mLoc) (by rw [wLan]; exact mLan)
      (by rw [wFl]; exact mFl) (by rw [w1003, wLan, w1027, wFl]; exact mOut) (by rw [wBeta]; exact mBeta)
      (fun _ ↦ trivial) (fun _ ↦ trivial)
    have hl : [ptr spE, p0, p1, ptr bcur, gen ^ D.y, gen ^ (D.y / 8), gen ^ (D.y % 8), ptr CL.bclaim,
        ptr bout, iota, st].length = 11 := rfl
    have hG := layer_good (rd := rd) (w := layerW fs cert D first fp) hf hl
    have hpar := fun i (hi : i < 11) ↦ layer_param (rd := rd) (w := layerW fs cert D first fp) hf hl hi
    generalize layerσ rd (layerW fs cert D first fp) [ptr spE, p0, p1, ptr bcur, gen ^ D.y,
      gen ^ (D.y / 8), gen ^ (D.y % 8), ptr CL.bclaim, ptr bout, iota, st] first = σ
      at hV hH hG hpar
    obtain ⟨v1002, v1023, v1024, v1025, v1734, v1735⟩ := hV
    have a0 : σ (.n v% "sp@1") = ptr spE := hpar 0 (by norm_num)
    have a3 : σ (.n v% "cursor@1") = ptr bcur := hpar 3 (by norm_num)
    have a4 : σ (.n v% "y_g") = gen ^ D.y := hpar 4 (by norm_num)
    have a5 : σ (.n v% "step_g") = gen ^ (D.y / 8) := hpar 5 (by norm_num)
    have a6 : σ (.n v% "rem_g") = gen ^ (D.y % 8) := hpar 6 (by norm_num)
    have a7 : σ (.n v% "claim") = ptr CL.bclaim := hpar 7 (by norm_num)
    have a8 : σ (.n v% "out") = ptr bout := hpar 8 (by norm_num)
    have hGpre : ∀ s ∈ layerPre first, GoodS rd (layerSt first) (layerW fs cert D first fp) σ s :=
      fun s hs ↦ hG s (by rw [layerT_pre]; exact List.mem_append_left _ hs)
    have ga := alloc_good hGpre
    have ga1003 : σ (.n (layOff first + v% "points")) = layerW fs cert D first fp (layOff first + v% "points") :=
      ga _ (by rw [halloc]; exact List.mem_cons_self)
    have ga1004 : σ (.n (layOff first + v% "rounds")) = layerW fs cert D first fp (layOff first + v% "rounds") :=
      ga _ (by rw [halloc]; exact List.mem_cons_of_mem _ List.mem_cons_self)
    have ga1027 : σ (.n (layOff first + v% "local_point")) = layerW fs cert D first fp
        (layOff first + v% "local_point") :=
      ga _ (by rw [halloc]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    have gaLan : σ (.n (tW first + 24)) = layerW fs cert D first fp (tW first + 24) :=
      ga _ (by rw [halloc]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ List.mem_cons_self)))
    have gaFl : σ (.n (topV (tW first + 12) + 3)) = layerW fs cert D first fp (topV (tW first + 12) + 3) :=
      ga _ (by rw [halloc]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
    have g1005 : σ (.n (layOff first + v% "s_addr")) = layerW fs cert D first fp (layOff first + v% "s_addr") :=
      hGpre _ s_run_mem
    have gBeta : σ (.n (topV (tW first + 12) + 305)) =
        layerW fs cert D first fp (topV (tW first + 12) + 305) := hGpre _ beta_run_mem
    have gP : ∀ s ∈ packSetupT (layOff first) first, GoodS rd (layerSt first) (layerW fs cert D first fp) σ s :=
      fun s hs ↦ hG s (by rw [layerT_sections]; simp [hs])
    obtain ⟨-, -, -, e1008, e1009, e1010, e1011, e1012, e1013, e1014, e1015, e1016, e1017, e1018, e1019, e1020, e1021,
      e1022⟩ := packSetup_goods gP
    have hHB : Stmt.HoldsList (fun _ _ _ ↦ True) rd σ fn.body False
        (fun r ↦ r = D.rets (ptr bcur) (ptr (layRunAt cert first fp))) := by
      rw [wBeta, ← hbody] at hH
      exact hH
    refine ⟨σ, ?_, layerPre_disp hf σ, hHB, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- the parameters
      rw [hparams]
      refine List.ext_getElem (by simp) fun i h1 h2 ↦ ?_
      simp only [List.length_map, List.length_range] at h1
      simp only [List.getElem_map, List.getElem_range]
      rw [hpar i h1, List.getD_eq_getElem _ _ h2]
    · -- the sizes
      rw [halloc]
      simp only [List.map_cons, List.map_nil, Sum.elim_inl, Sum.elim_inr, id, layerSizes, a4,
        gen_pow_eq_ofK]
      rw [logG_spec (by omega)]
    · -- the bases
      rw [halloc]
      simp only [List.map_cons, List.map_nil, ga1003, ga1004, ga1027, gaLan, gaFl, w1003, w1004, w1027, wLan,
        wFl, layerSizes, bases]
      rw [show b + D.y + 33 + 11 = b + D.y + 44 by omega, show b + D.y + 33 + 11 + 25 = b + D.y + 69 by omega]
    · -- the frame runs' addresses
      rw [haddrs]
      intro q hq
      simp only [layerAddrs, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact g1005.trans w1005
      · exact gBeta.trans wBeta
    · -- the runs' cells
      intro i ⟨q, hq, h1, h2⟩
      rcases List.mem_append.mp hq with hq | hq <;> rw [List.mem_singleton] at hq <;> subst hq <;>
        simp only [cellsList_length, layRunAt, sRunAt] at h1 h2
      · exact ⟨_, runs_mem beta_run_mem, h1, h2⟩
      · exact ⟨_, runs_mem s_run_mem, h1, h2⟩
    · -- the calls
      unfold flatCalls
      rw [layerPre_callSF hf σ]
      have h8 : σ (.n (layOff first + v% "rem_prev~2")) = (gen ^ (D.y / 8)) ^ 8 := by
        rw [← a5]; exact gen_pow_eight_of _ _ _ _ e1012 e1013 e1014
      have h8' : σ (.n (layOff first + v% "rem_point~2")) = (gen ^ (D.y / 8)) ^ 8 := by
        rw [← a5]; exact gen_pow_eight_of _ _ _ _ e1016 e1017 e1018
      refine ⟨rfl, ?_, fun ht ↦ ⟨?_, ?_⟩, rfl, ?_, fun ht ↦ ⟨?_, ?_⟩, trivial⟩
      · show decide (σ (.n (layOff first + v% "pack_more")) ≠ 0) = _
        rw [e1009, e1008, word_one, a5]
      · show [σ (.n (layOff first + v% "pack_one")), σ (.n v% "step_g"), σ (.n (layOff first + v% "rounds")),
          σ (.n (layOff first + v% "prev_point")), σ (.n (layOff first + v% "points"))] = _
        rw [e1010, word_one, a5, ga1004, w1004, v1002, h2, ga1003, w1003]
      · exact ((ho1 ht).1).symm
      · show decide (σ (.n (layOff first + v% "rem_more")) ≠ 0) = _
        rw [e1021, e1020, word_one, a6]
      · show [σ (.n (layOff first + v% "rem_one")), σ (.n v% "rem_g"), σ (.n (layOff first + v% "rem_rounds")),
          σ (.n (layOff first + v% "rem_prev")), σ (.n (layOff first + v% "rem_point"))] = _
        rw [e1022, word_one, a6, e1011, ga1004, w1004, a5, e1015, v1002, h2, h8, e1019, ga1003, w1003, h8']
      · exact ((ho2 ht).1).symm
    · -- the loads
      have hbufE : bufL (fp + fs (layerName first)) (layerSizes D) (layerOwn D first (ptr bcur)
          (layerRp fs cert D first fp ([fpP, fpR].getD 0 0) ([fpP, fpR].getD 1 0))) =
          layerBufs D first (ptr bcur) rpL b := rfl
      have toLin : ∀ {p : E} {off : ℕ}, (∃ i, p.limb 0 * addressOfIndex off = addressOfIndex i ∧
          RegionL (layerLin D first CL spE bcur bout b) i) →
          ∃ i, p.limb 0 * addressOfIndex off = addressOfIndex i ∧
            (RegionL (layerLin D first CL spE bcur bout b) i ∨
              RegionL ([(layRunAt cert first fp, cellsList (D.betaSt first))] ++
                [(sRunAt cert first fp, cellsList (D.stS first))]) i ∨
              RegionL (bufL (fp + fs (layerName first)) (layerSizes D) (layerOwn D first (ptr bcur)
                (layerRp fs cert D first fp ([fpP, fpR].getD 0 0) ([fpP, fpR].getD 1 0)))) i ∨
              outRegion (atAllG [] (layerKids fs cert D first CL bcur fp) [fpP, fpR]) [o1, o2] i) :=
        fun h ↦ h.imp fun _ h ↦ ⟨h.1, Or.inl h.2⟩
      have toBuf : ∀ {p : E} {off : ℕ}, (∃ i, p.limb 0 * addressOfIndex off = addressOfIndex i ∧
          RegionL (layerBufs D first (ptr bcur) rpL b) i) →
          ∃ i, p.limb 0 * addressOfIndex off = addressOfIndex i ∧
            (RegionL (layerLin D first CL spE bcur bout b) i ∨
              RegionL ([(layRunAt cert first fp, cellsList (D.betaSt first))] ++
                [(sRunAt cert first fp, cellsList (D.stS first))]) i ∨
              RegionL (bufL (fp + fs (layerName first)) (layerSizes D) (layerOwn D first (ptr bcur)
                (layerRp fs cert D first fp ([fpP, fpR].getD 0 0) ([fpP, fpR].getD 1 0)))) i ∨
              outRegion (atAllG [] (layerKids fs cert D first CL bcur fp) [fpP, fpR]) [o1, o2] i) :=
        fun h ↦ h.imp fun _ h ↦ ⟨h.1, Or.inr (Or.inr (Or.inl (by rw [hbufE]; exact h.2)))⟩
      have bMem : ∀ {e}, e ∈ [(b, D.chs first), (b + D.y, D.recWords first (ptr bcur) rpL),
          (b + D.y + 33, D.locPt first), (b + D.y + 44, lanesOut (D.locPt first) (D.beta first).1),
          (b + D.y + 69, flipsOf (laterWeights (lanesOut (D.locPt first) (D.beta first).1)
            (eqKernel ((D.locPt first).take 6))))] → e ∈ layerBufs D first (ptr bcur) rpL b := fun h ↦ by
        rw [layerBufs_eq]; exact h
      have lMem : ∀ {e}, e ∈ [(spE, cellsList D.S), (bout, D.outW first (ptr b) (ptr (b + D.y + 44))
          (ptr (b + D.y + 33)) (ptr (b + D.y + 69))), (bcur, D.xs)] → e ∈ layerLin D first CL spE bcur bout b :=
        fun h ↦ List.mem_append_left _ h
      have cMem : ∀ {e}, e ∈ CL.L first D.c → e ∈ layerLin D first CL spE bcur bout b :=
        fun h ↦ List.mem_append_right _ h
      intro q hq
      have hg := List.all_eq_true.mp hloads q hq
      simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hg
      obtain ⟨p, off⟩ := q
      obtain ⟨g, hgm, hg1, hg2⟩ := hg
      simp only at hg1 hg2 ⊢
      subst hg1
      simp only [layerGroups, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hgm
      rcases hgm with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | hgm
      · rw [a3]; exact toLin (inR0 (lMem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
            (by simp only at hg2; omega))
      · rw [a7]; exact toLin (inR0 (cMem (List.mem_append_left _ List.mem_cons_self)) (by simp only at hg2; omega))
      · rw [a8]; exact toLin (inR0 (lMem (List.mem_cons_of_mem _ List.mem_cons_self))
          (by simp [LayerData.outW, LayerData.next, layerClaim,
              LeanVM.Protocol.KeccakGkr.keccakInstanceWeights_length]; omega))
      · rw [a0]; exact toLin (inR0 (lMem List.mem_cons_self) (by simp only at hg2; rw [cellsList_length]; omega))
      · rw [ga1004, w1004]; exact toBuf (inR0 (bMem (List.mem_cons_of_mem _ List.mem_cons_self))
            (by rw [recWords_length]; simp only at hg2; omega))
      · rw [v1023, w1004, mul_assoc, ← pow_add]
        exact toBuf (inRj (bMem (List.mem_cons_of_mem _ List.mem_cons_self))
            (by rw [recWords_length]; simp only at hg2; omega))
      · -- the last record's state, in a loop's run
        rw [v1024]
        simp only at hg2
        by_cases hr : D.y % 8 = 0
        · have ht := taken_of_pos (m := D.y / 8) (by omega) (by omega)
          have e : rpL (D.y / 8 + D.y % 8) = ptr (packRunAt fs cert first fpP (D.y / 8 - 1)) := by
            simp only [hrpL, layerRp, hr, Nat.add_zero, show D.y / 8 ≠ 0 by omega, le_refl, ↓reduceIte]
          rw [e]
          refine ⟨_, ptr_limb _ off, Or.inr (Or.inr (Or.inr (Or.inl ⟨ht, ?_⟩)))⟩
          rw [(ho1 ht).2]
          exact regionL_of_mem (mem_loopOut (i := D.y / 8 - 1) (by omega)) (by simp only [packRunAt]; omega)
            (by simp only [packRunAt, cellsList_length]; omega)
        · have ht := taken_of_pos (m := D.y % 8) (by omega) (by omega)
          have e : rpL (D.y / 8 + D.y % 8) = ptr (remRunAt fs cert first fpR (D.y % 8 - 1)) := by
            simp only [hrpL, layerRp, show D.y / 8 + D.y % 8 ≠ 0 by omega,
              show ¬ D.y / 8 + D.y % 8 ≤ D.y / 8 by omega, ↓reduceIte,
              show D.y / 8 + D.y % 8 - D.y / 8 - 1 = D.y % 8 - 1 by omega]
          rw [e]
          refine ⟨_, ptr_limb _ off, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ht, ?_⟩))))⟩
          rw [(ho2 ht).2]
          exact regionL_of_mem (mem_loopOut (i := D.y % 8 - 1) (by omega)) (by simp only [remRunAt]; omega)
            (by simp only [remRunAt, cellsList_length]; omega)
      · rw [v1025]; exact toLin (inRj (lMem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
            (by simp only at hg2; omega))
      · rw [v1734, h3]
        simp only at hg2
        by_cases h1 : first = 1
        · simp only [h1, ↓reduceIte] at hwt hg2
          exact toLin (inR0 (cMem (List.mem_append_left _ (List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ List.mem_cons_self)))) (by omega))
        · simp only [h1, ↓reduceIte] at hwt hg2
          exact toLin (inR0 (cMem (List.mem_append_left _ (List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ List.mem_cons_self)))) (by omega))
      · rw [ga1027, w1027]; exact toBuf (inR0 (bMem (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ List.mem_cons_self))) (by simp only at hg2; omega))
      · rw [gaLan, wLan]
        exact toBuf (inR0 (bMem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ List.mem_cons_self)))) (by rw [lanesOut_length]; simp only at hg2; omega))
      · rw [gaFl, wFl]; exact toBuf (inR0 (bMem (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
            (by simp [flipsOf]; simp only at hg2; omega))
      · split at hgm
        · simp at hgm
        · rename_i hf1
          simp only [List.mem_singleton] at hgm
          subst hgm
          simp only at hg2
          have hf0 : first = 0 := by omega
          simp only [hf1, ↓reduceIte] at hwt
          obtain ⟨-, h4, -, hlcl, -⟩ := hwt
          rw [v1735 hf0, h4]
          exact toLin (inR0 (cMem (List.mem_append_right _ (by simp only [hf1, ↓reduceIte]; exact List.mem_cons_self)))
              (by omega))
    · -- the path is exact: the `limbs` hints by their equations
      have hw : walk σ (layerT first) = .ret ((layerPre first).flatMap (flEvs σ)) (layerVs first) :=
        (congrArg (walk σ) (layerT_pre first)).trans (walk_flat σ _ _ hflat (layerPre_disp hf σ))
      have hsat := walk_sat (P := coreProgram) fn.body
        (coreProgram_wf fn (List.mem_of_find?_eq_some hfind)) hHB
      rw [(congrArg (walk σ) hbody).trans hw] at hsat
      have hes : ∀ e ∈ (layerPre first).flatMap (flEvs σ), e.Holds rd σ := fun e he ↦ (hsat.1 e he).1
      refine exact_of_sites (layer_pinnedSites hf) hw hes fun a ha _ ↦ ?_
      obtain ⟨s, hs, hsa⟩ := List.mem_filterMap.mp ha
      split at hsa
      · obtain rfl := Option.some.inj hsa
        exact limbs_exact (hG _ hs)
      · exact absurd hsa (by simp)

end
end LeanVM.Guest.B1.VerifySub
