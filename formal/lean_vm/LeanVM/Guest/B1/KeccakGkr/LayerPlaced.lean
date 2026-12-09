/-
  LeanVM.Guest.B1.KeccakGkr.LayerPlaced

  `keccak_layer`'s layout: where the caller keeps a claim, the layer's buffers, the caller's words,
  and its two loops placed.
-/

module

public import LeanVM.Guest.B1.KeccakGkr.LayerComplete
public import LeanVM.Guest.B1.KeccakGkr.WinTab
public import LeanVM.Guest.B1.KeccakGkr.FlatGBE
public import LeanVM.Guest.Memory.LoopPre
public import LeanVM.Guest.Memory.SizeTotal
import LeanVM.Guest.B1.KeccakGkr.PackFree
import LeanVM.Guest.B1.KeccakGkr.LayerW
import LeanVM.Guest.Memory.Straight
import LeanVM.Guest.B1.Fwd.PureIn
import LeanVM.Guest.Exact.FreeVk
import LeanVM.Guest.Value.Bits
public import LeanVM.Guest.B1.KeccakGkr.LayerCLift1
import LeanVM.Guest.B1.Bits.GrindPlaced
import LeanVM.Guest.B1.Bits.GrindRc
import LeanVM.Guest.Exact.Free
public import LeanVM.Guest.Exact.Atoms
import LeanVM.Guest.Memory.GuestWf
import LeanVM.Protocol.Keccak.Rmfe
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.keccak_layer__L
import Mathlib.Tactic.IntervalCases

/-!
# `keccak_layer`, placed

* `ClaimLay`: where the caller keeps a claim's record and the buffers it points to
  (`ClaimLay.L`), and what they hold (`ClaimLay.Ok`); `ClaimLay.claimRec`: a memory holding them
  holds the claim's record (`ClaimRec`).
* `layerBufs D first cur b`: the layer's buffers from `b` (`layerSizes`: the pack challenges, the
  round records, the local point, the next claim's lanes and flips); `layerLin`: the caller's words,
  the next claim's record at `out` pointing into `layerBufs`, the stream, the claim's layout and the
  window tables at `tbE`.
* `layerKids`: the eight-round loop and the remainder loop, each entered when its count is not
  zero; `layerKids_complete`: each complete where the layer places it, within its run's words, by a
  tree exact at every node.
* `layer_obl`: the honest valuation (`layerσ` of the oracle `D.orc` with the buffers' bases, any
  returned token `t'`) meets `completeAt_flatOutFBE`'s obligation: its body holds
  (`layer_holds`), its buffers, calls and loads are where the layout says, its path is exact (the
  inlined `grind_check`'s windows those of the grind's word `0`); `layer_oblW` at any oracle giving the
  words the body reads (`LayerOrcOk`).
* `layer_completeAtFBE`: the layer complete and placed within `layerWords`, by a tree exact at every
  node.
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Guest.Memory LeanVM.Guest.B1.Fwd LeanVM.Protocol.KeccakGkr
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Main (MemL RegionL)

@[expose] public section

/-! ## The claim's record -/

/-- Where the caller keeps a claim's record (`cw` at `bclaim`) and its buffers: the point, the
lanes and, for a later claim, the local point and the flips. -/
structure ClaimLay where
  bclaim : ℕ
  cw : List E
  bpp : ℕ
  blp : ℕ
  lanes : List E
  blc : ℕ
  locC : List E
  bfl : ℕ

namespace ClaimLay

/-- The record, the point, the lanes and, for a later claim, the local point and the flips. -/
def L (CL : ClaimLay) (first : ℕ) (c : KeccakClaim) : Main.Layout :=
  [(CL.bclaim, CL.cw), (CL.bpp, c.point), (CL.blp, CL.lanes)] ++
    if first = 1 then [] else [(CL.blc, CL.locC), (CL.bfl, flipsOf c.weights)]

/-- What the record holds (`KC_*`). -/
def Ok (CL : ClaimLay) (first : ℕ) (c : KeccakClaim) (y : ℕ) : Prop :=
  CL.cw.length = 22 ∧ c.mu.length = pack ∧ c.point.length = y ∧ CL.cw.getD 0 0 = c.value ∧
    CL.cw.getD 1 0 = sumE c.mu ∧ CL.cw.getD 2 0 = ptr CL.bpp ∧ CL.cw.getD 3 0 = ptr CL.blp ∧
    (∀ i < pack, CL.cw.getD (6 + i) 0 = c.mu.getD i 0) ∧
    if first = 1 then CL.lanes.length = keccakOutputWords ∧ c.weights = firstWeights CL.lanes
    else CL.lanes.length = 25 ∧ CL.cw.getD 4 0 = ptr CL.blc ∧ CL.cw.getD 5 0 = ptr CL.bfl ∧
      CL.locC.length = keccakLocalBits ∧ c.weights = laterWeights CL.lanes (eqKernel (CL.locC.take 6))

theorem getD_load {rd : Reader} {p : E} {ws : List E} (h : ReadsAt rd p ws) {k : ℕ}
    (hk : k < ws.length) : LoadHolds rd p k (ws.getD k 0) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]; exact h k hk

/-- **A memory holding the claim's layout holds its record.** -/
theorem claimRec {CL : ClaimLay} {first : ℕ} {c : KeccakClaim} {y : ℕ} (h : CL.Ok first c y)
    {rd : Reader} (hm : MemL rd (CL.L first c)) :
    ClaimRec rd (first = 1) (ptr CL.bclaim) c y := by
  obtain ⟨hl, hmu, hpt, h0, h1, h2, h3, h6, hw⟩ := h
  have hpk : pack = 16 := rfl
  have hcw := memL_entry hm (b := CL.bclaim) (ws := CL.cw) (by simp [L])
  have hpp := memL_entry hm (b := CL.bpp) (ws := c.point) (by simp [L])
  have hlp := memL_entry hm (b := CL.blp) (ws := CL.lanes) (by simp [L])
  refine ⟨hmu, hpt, by rw [← h0]; exact getD_load hcw (by omega),
    by rw [← h1]; exact getD_load hcw (by omega),
    fun i hi ↦ by rw [← h6 i hi]; exact getD_load hcw (by omega),
    ⟨ptr CL.bpp, by rw [← h2]; exact getD_load hcw (by omega), hpp⟩,
    ptr CL.blp, CL.lanes, by rw [← h3]; exact getD_load hcw (by omega), hlp, ?_⟩
  by_cases hf : first = 1
  · simp only [hf, decide_true, ↓reduceIte] at hw ⊢
    exact hw
  · simp only [hf, decide_false, Bool.false_eq_true, ↓reduceIte] at hw ⊢
    obtain ⟨hll, h4, h5, hlc, hwt⟩ := hw
    have hlcR := memL_entry hm (b := CL.blc) (ws := CL.locC) (by simp [L, hf])
    have hslR := memL_entry hm (b := CL.bfl) (ws := flipsOf c.weights) (by simp [L, hf])
    exact ⟨hll, ptr CL.blc, ptr CL.bfl, CL.locC, by rw [← h4]; exact getD_load hcw (by omega), hlc,
      hlcR, by rw [← h5]; exact getD_load hcw (by omega), hslR, hwt⟩

end ClaimLay

/-! ## The layer's layout -/

/-- The sizes of the layer's buffers: the pack challenges, the round records, the local point, the
next claim's lanes and flips. -/
def layerSizes (D : LayerData) : List ℕ := [D.y, 33, 11, 25, 7]

/-- The words of the layer's buffers, the round records' tokens `0`. -/
noncomputable def layerOwn (D : LayerData) (first : ℕ) (cur : E) : List (List E) :=
  [D.chs first, D.recWords first cur (fun _ ↦ 0), D.locPt first, D.lanes first, D.flips first]

/-- **The layer's buffers from `b`.** -/
noncomputable def layerBufs (D : LayerData) (first : ℕ) (cur : E) (b : ℕ) : Main.Layout :=
  bufL b (layerSizes D) (layerOwn D first cur)

theorem layerBufs_eq (D : LayerData) (first : ℕ) (cur : E) (b : ℕ) :
    layerBufs D first cur b = [(b, D.chs first), (b + D.y, D.recWords first cur (fun _ ↦ 0)),
      (b + D.y + 33, D.locPt first), (b + D.y + 44, D.lanes first),
      (b + D.y + 69, D.flips first)] := by
  simp [layerBufs, bufL, layerSizes, layerOwn, bases]

/-- **The caller's words**: the next claim's record at `out` (its pointers into `layerBufs` from
`b`), the stream at `cur`, the claim's layout, the window tables at `tbE`. -/
noncomputable def layerLin (D : LayerData) (first : ℕ) (CL : ClaimLay) (bcur bout tbE b : ℕ) :
    Main.Layout :=
  [(bout, D.outW first (ptr b) (ptr (b + D.y + 44)) (ptr (b + D.y + 33)) (ptr (b + D.y + 69))),
    (bcur, D.xs)] ++ CL.L first D.c ++ [(tbE, winTabWords)]

theorem recWords_length (D : LayerData) (first : ℕ) (cur : E) (tr : ℕ → E) :
    (D.recWords first cur tr).length = 33 := by simp [LayerData.recWords]

theorem layerOwn_fit {D : LayerData} {first : ℕ} (hpm : D.packMsgs.length = D.y)
    (hlm : D.localMsgs.length = 11) (cur : E) :
    List.Forall₂ (fun c s ↦ c.length ≤ s) (layerOwn D first cur) (layerSizes D) := by
  simp only [layerOwn, layerSizes, List.forall₂_cons, List.Forall₂.nil, and_true]
  refine ⟨(LayerData.chs_length hpm).le, (recWords_length ..).le, ?_, ?_, ?_⟩
  · simp [LayerData.locPt, LayerData.loc, layerLocal, localRunF_length, hlm]
  · simp [LayerData.lanes, lanesOut_length]
  · simp [LayerData.flips, flipsOf]

/-! ## The loops -/

/-- The layer's callees, placed from `b`: the eight-round loop and the remainder loop. -/
noncomputable def layerKids (D : LayerData) (first : ℕ) (CL : ClaimLay) (bcur bout tbE b : ℕ) :
    List Kid :=
  [⟨packLoopName first, decide (1 + gen ^ (D.y / 8) ≠ 0),
    [1, gen ^ (D.y / 8), ptr (b + D.y), ptr CL.bpp, ptr b, ptr tbE],
    layerLin D first CL bcur bout tbE b ++ layerBufs D first (ptr bcur) b, Returns []⟩,
   ⟨remLoopName first, decide (1 + gen ^ (D.y % 8) ≠ 0),
    [1, gen ^ (D.y % 8), ptr (b + D.y) * gen ^ (D.y / 8), ptr CL.bpp * (gen ^ (D.y / 8)) ^ 8,
      ptr tbE, ptr b * (gen ^ (D.y / 8)) ^ 8],
    layerLin D first CL bcur bout tbE b ++ layerBufs D first (ptr bcur) b, Returns []⟩]

/-- The layer's loops. -/
def layerKidS : List FnId := [fn_idx% «keccak_layer__L1_loop0», fn_idx% «keccak_layer__L1_loop1»,
    fn_idx% «keccak_layer__L0_loop0», fn_idx% «keccak_layer__L0_loop1»]

theorem layerKidS_pure : coreProgram.PureIn layerKidS :=
  Tables.pureIn_of_pureInB (by decide +kernel)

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

theorem pos_of_taken {m : ℕ} (h : decide (1 + gen ^ m ≠ 0) = true) : 0 < m :=
  pos_of_one_add_ne (of_decide_eq_true h)

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ}

/-- **The layer's loops, complete where it places them**, within their runs' words (`KP`, `KR` an
iteration and the run's one phantom frame), by trees exact at every node. -/
theorem layerKids_complete {first : ℕ} (hf : first < 2) {κ : ℕ} (D : LayerData) {iota : E}
    (hD : D.Ok first iota) (CL : ClaimLay) (hCL : CL.Ok first D.c D.y) (bcur bout tbE b : ℕ)
    {KP KR : ℕ}
    (hP : TotalLeOn coreProgram fs (packLoopName first) LoopPre
      (fun a ↦ logG (a.getD 1 0) * KP + fs (packLoopName first)))
    (hR : TotalLeOn coreProgram fs (remLoopName first) LoopPre
      (fun a ↦ logG (a.getD 1 0) * KR + fs (remLoopName first))) :
    ∀ k ∈ layerKids D first CL bcur bout tbE b, k.taken = true →
      CompleteAtDTBR fs cert κ k.f k.Lin k.args k.Out exT
        (if k.f = packLoopName first then D.y / 8 * KP + fs (packLoopName first)
          else D.y % 8 * KR + fs (remLoopName first)) := by
  have hpm := hD.pack_len
  have hy := hD.y_lt
  have hpl := hD.product_len
  have hne : packLoopName first ≠ remLoopName first := by
    interval_cases first <;> decide +kernel
  -- the layout's words the loops read
  have hrd : ∀ rd : Reader, MemL rd (layerLin D first CL bcur bout tbE b ++
      layerBufs D first (ptr bcur) b) →
      ReadsAt rd (ptr (b + D.y)) (D.recWords first (ptr bcur) (fun _ ↦ 0)) ∧
      ReadsAt rd (ptr CL.bpp) D.c.point ∧
      ReadsAt rd (ptr bcur * gen ^ 48) (D.packMsgs.flatMap fun m ↦ [m.1, m.2]) ∧
      ReadsAt rd (ptr b) (D.chs first) := fun rd hm ↦ by
    refine ⟨memL_entry hm (by simp [layerBufs_eq]), memL_entry hm (by simp [layerLin, ClaimLay.L]),
      (LayerData.xs_split hpl hpm (memL_entry hm (by simp [layerLin]))).2.2.1,
      memL_entry hm (by simp [layerBufs_eq])⟩
  have hlt : ∀ m, m < 32 → m < 2 ^ 64 - 1 := fun m hm ↦ by omega
  intro k hk ht
  simp only [layerKids, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl
  · have hm0 := pos_of_taken ht
    simp only [↓reduceIte]
    refine CompleteAtB.toDTBE (completeAt_of_rel_pureBatF layerKidS_pure
      (by unfold packLoopName; split <;> simp [layerKidS]) (fun rd hfr hm ↦ ?_) κ
      (fun rd t hn hv hb ↦ ?_)) (packLoop_exactOk first)
    · obtain ⟨r1, r2, r3, r4⟩ := hrd rd hm
      exact pack8Loop_rel hfr hf hm0 fun j hj ↦ LayerData.pack8_free hpm hy r1 r2 r3 r4 hj
    · have := hP rd t _ _ hn (loopPre_gen hm0 (hlt _ (by omega)) _) hv hb
      simp only [List.getD_cons_succ, List.getD_cons_zero] at this
      rwa [Memory.logG_gen_pow (hlt _ (by omega))] at this
  · have hm0 := pos_of_taken ht
    simp only [hne.symm, ↓reduceIte]
    refine CompleteAtB.toDTBE (completeAt_of_rel_pureBatF layerKidS_pure
      (by unfold remLoopName; split <;> simp [layerKidS]) (fun rd hfr hm ↦ ?_) κ
      (fun rd t hn hv hb ↦ ?_)) (remLoop_exactOk first)
    · obtain ⟨r1, r2, r3, r4⟩ := hrd rd hm
      exact packRemLoop_rel hfr hf hm0 fun i hi ↦ LayerData.packRem_free hpm hy r1 r2 r3 r4 hi
    · have := hR rd t _ _ hn (loopPre_gen hm0 (hlt _ (by omega)) _) hv hb
      simp only [List.getD_cons_succ, List.getD_cons_zero] at this
      rwa [Memory.logG_gen_pow (hlt _ (by omega))] at this

/-! ## The honest valuation, placed -/

/-- The allocations' values are the oracle's. -/
theorem allocSz_good {rd : Reader} {S : List Atom} {w : ℕ → E} {σ : Val} {pre : List Stmt}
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

/-- The pack rounds' setup: the loops' conditions, counters and pointers. -/
theorem packSetup_vals {o first : ℕ} (ho : LayOff o) {rd : Reader} {S : List Atom} {w : ℕ → E}
    {σ : Val} (hg : ∀ s ∈ packSetupT o first, GoodS rd S w σ s) :
    σ (.n (o + 662)) = 1 + σ (.n (valf% «keccak_layer» "step_g")) ∧ σ (.n (o + 663)) = 1 ∧
      σ (.n (o + 664)) = σ (.n (o + 658)) * σ (.n (valf% «keccak_layer» "step_g")) ∧
      σ (.n (o + 668)) = σ (.n (o + 656)) * σ (.n (valf% «keccak_layer» "step_g")) ^ 8 ∧
      σ (.n (o + 672)) = σ (.n (o + 657)) * σ (.n (valf% «keccak_layer» "step_g")) ^ 8 ∧
      σ (.n (o + 674)) = 1 + σ (.n (valf% «keccak_layer» "rem_g")) ∧ σ (.n (o + 675)) = 1 := by
  have h8 : ∀ x : E, x * x * (x * x) * (x * x * (x * x)) = x ^ 8 := fun x ↦ by ring
  rcases ho with rfl | rfl <;>
  · simp only [packSetupT, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
      implies_true, and_true] at hg
    obtain ⟨-, -, -, -, -, -, -, -, e661, e662, e663, -, g664, g665, g666, g667, g668,
      g669, g670, g671, g672, e673, e674, e675, -⟩ := hg
    simp only [GoodS, Good] at e661 e662 e663 e673 e674 e675
    have e664 := goodS_mul_lt g664 (by decide) (by decide)
    have e665 := goodS_mul_lt g665 (by decide) (by decide)
    have e666 := goodS_mul_lt g666 (by decide) (by decide)
    have e667 := goodS_mul_lt g667 (by decide) (by decide)
    have e668 := goodS_mul_lt g668 (by decide) (by decide)
    have e669 := goodS_mul_lt g669 (by decide) (by decide)
    have e670 := goodS_mul_lt g670 (by decide) (by decide)
    have e671 := goodS_mul_lt g671 (by decide) (by decide)
    have e672 := goodS_mul_lt g672 (by decide) (by decide)
    refine ⟨by rw [e662, e661, word_one], by rw [e663, word_one], e664,
      by rw [e668, e667, e666, e665, h8], by rw [e672, e671, e670, e669, h8],
      by rw [e674, e673, word_one], by rw [e675, word_one]⟩

/-- The inlined `grind_check`'s computed hints, its windows: the body's only computed hints not
pinned by their next atom. -/
def layerSites (first : ℕ) : List Atom :=
  (gcInlineT 3 (layOff first + 419) (.n (layOff first + 417))
    (.n (valf% «keccak_layer» "tabs"))).filterMap fun s ↦ match s with
      | .atom a => if isComputed a then some a else none
      | _ => none

theorem layer_pinnedSites {first : ℕ} (hf : first < 2) :
    Stmt.blockNextOk (fun a ↦ isComputed a && !decide (a ∈ layerSites first)) pinsInverse
      (layerT first) = true := by
  interval_cases first <;> decide +kernel

theorem layerPre_noLoadIte {first : ℕ} (hf : first < 2) :
    (layerPre first).all noLoadIte = true := by
  interval_cases first <;> decide +kernel

theorem inR_split {A B : Main.Layout} {p : E} {off : ℕ} (h : InR (RegionL (A ++ B)) p off) :
    ∃ i, p.limb 0 * Parameters.addressOfIndex off = Parameters.addressOfIndex i ∧ (RegionL A i ∨
        RegionL B i) := by
  obtain ⟨i, hi, q, hq, h1, h2⟩ := h
  rcases List.mem_append.mp hq with hq | hq
  · exact ⟨i, hi, Or.inl ⟨q, hq, h1, h2⟩⟩
  · exact ⟨i, hi, Or.inr ⟨q, hq, h1, h2⟩⟩

theorem layerKids_lin {D : LayerData} {first : ℕ} {CL : ClaimLay} {bcur bout tbE b : ℕ} :
    ∀ k ∈ layerKids D first CL bcur bout tbE b,
      k.Lin = layerLin D first CL bcur bout tbE b ++ layerBufs D first (ptr bcur) b := by
  intro k hk
  simp only [layerKids, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl <;> rfl

theorem tabs_mem {D : LayerData} {first : ℕ} {CL : ClaimLay} {bcur bout tbE b : ℕ} :
    (tbE, winTabWords) ∈ layerLin D first CL bcur bout tbE b := by
  simp [layerLin]

/-- The layer's honest oracle with its buffers from `b`. -/
noncomputable def layerOrc (D : LayerData) (first : ℕ) (t' : E) (b : ℕ) : ℕ → E :=
  D.orc first (fun _ ↦ 0) t' (ptr b) (ptr (b + D.y)) (ptr (b + D.y + 33)) (ptr (b + D.y + 44))
    (ptr (b + D.y + 69))

/-- **The layer's loads but through its records' pointers** (`layOff + 658`, `layOff + 676`): in the caller's
words, or in its buffers past the records (`b + y + 33 ..< b + y + 76`). -/
def LayerLoadsK (D : LayerData) (first : ℕ) (CL : ClaimLay) (bcur bout tbE b : ℕ) (σ : Val) : Prop :=
  ∀ q ∈ (layerPre first).filterMap Stmt.loadS, q.1 ≠ .n (layOff first + 658) → q.1 ≠ .n (layOff first + 676) →
    ∃ i, (σ q.1).limb 0 * Parameters.addressOfIndex q.2 = Parameters.addressOfIndex i ∧
      (RegionL (layerLin D first CL bcur bout tbE b) i ∨ (b + D.y + 33 ≤ i ∧ i < b + D.y + 76))

-- The linter puts each named binder's type in weak head normal form: here the layer's body.
set_option linter.constructorNameAsVariable false in
/-- **The layer's honest valuation, placed from `b`**: the obligation `completeAt_flatOutFBE`
asks of the body, on a memory holding the caller's words and the buffers, for any returned
token `t'`, at an oracle giving the words the body reads (the grind's word `g` passing its grind);
the valuation is the oracle's at every statement, the words it absorbs the data's, its loads but
through its records' pointers off the records (`LayerLoadsK`). -/
theorem layer_oblW {first : ℕ} (hf : first < 2) {κ : ℕ} (hκ : 11 ≤ κ) (D : LayerData)
    (CL : ClaimLay) (bcur bout tbE : ℕ) {fs0 p0 p1 iota st t' : E}
    (hD : D.Ok first iota) (hCL : CL.Ok first D.c D.y) (b : ℕ)
    (outs : List (List E × Main.Layout))
    (hout : OutsOk (layerKids D first CL bcur bout tbE b) outs) (rd : Reader) (hlow : LowDef κ rd)
    (hB : MemL rd (layerBufs D first (ptr bcur) b))
    (hLin : MemL rd (layerLin D first CL bcur bout tbE b)) (w : ℕ → E) {g : E}
    (hw : LayerOrcOk D first w g 0 (ptr b) (ptr (b + D.y)) (ptr (b + D.y + 33)) t' (ptr (b + D.y + 44))
      (ptr (b + D.y + 69))) (hgl : (g.limb 0).lane.toNat % 2 ^ 3 = 0) :
    ∃ σ : Val, ((List.range 12).map V.n).map σ = [fs0, p0, p1, ptr bcur, gen ^ D.y,
        gen ^ (D.y / 8), gen ^ (D.y % 8), ptr CL.bclaim, ptr bout, iota, ptr tbE, st] ∧
      (∀ s ∈ layerPre first, DispOk σ s) ∧
      Stmt.HoldsList (coreProgram.Rel rd) rd σ (layerT first) False
        (fun r => r = [t', ptr bcur * gen ^ D.xs.length]) ∧
      ((layerPre first).filterMap Main.Stmt.allocSz).map
        (fun x => x.2.elim id fun s => logG (σ s)) = layerSizes D ∧
      (((layerPre first).filterMap Main.Stmt.allocSz).map Prod.fst).map σ =
        (bases b (layerSizes D)).map (fun b => ofK (Parameters.addressOfIndex b)) ∧
      CallsMatch σ (((layerPre first).filterMap (Stmt.callSF σ)).map (Main.mkCall σ))
        (layerKids D first CL bcur bout tbE b) outs ∧
      (∀ q ∈ (layerPre first).filterMap Stmt.loadS, ∃ i, (σ q.1).limb 0 *
          Parameters.addressOfIndex q.2 = Parameters.addressOfIndex i ∧
        (RegionL (layerLin D first CL bcur bout tbE b) i ∨
          RegionL (layerBufs D first (ptr bcur) b) i)) ∧
      (∀ e ∈ (layerPre first).flatMap (flEvs σ), e.Exact rd σ) ∧
      (∀ s ∈ layerT first, GoodS rd (layerSt first) w σ s) ∧ LayerVals D first σ ∧
      LayerLoadsK D first CL bcur bout tbE b σ := by
  have hy32 := hD.y_lt
  have hpl := hD.product_len
  have hpm := hD.pack_len
  have hlm := hD.local_len
  obtain ⟨ho5, hoW, hWt⟩ := layer_nums hf
  obtain ⟨hflat, -, halloc, -, -, hloads⟩ := layerPre_kernel hf
  have hlocL : (D.locPt first).length = 11 := by
    rw [LayerData.locPt, LayerData.loc, layerLocal, localRunF_length, hlm]
  have hm : MemL rd (layerLin D first CL bcur bout tbE b ++ layerBufs D first (ptr bcur) b) :=
    Main.memL_append.mpr ⟨hLin, hB⟩
  obtain ⟨hcwL, -, -, -, -, h2, h3, -, hwt⟩ := id hCL
  have hCLm : MemL rd (CL.L first D.c) := fun q hq ↦ hLin q (by simp [layerLin, hq])
  have hcr := ClaimLay.claimRec hCL hCLm
  have mB : ∀ {bb ws}, (bb, ws) ∈ layerBufs D first (ptr bcur) b → ReadsAt rd (ptr bb) ws :=
    fun {bb ws} hq ↦ memL_entry hm (List.mem_append_right _ hq)
  have mL : ∀ {bb ws}, (bb, ws) ∈ layerLin D first CL bcur bout tbE b → ReadsAt rd (ptr bb) ws :=
    fun {bb ws} hq ↦ memL_entry hm (List.mem_append_left _ hq)
  have hcw : ReadsAt rd (ptr CL.bclaim) CL.cw := mL (by simp [layerLin, ClaimLay.L])
  have hxs : ReadsAt rd (ptr bcur) D.xs := mL (by simp [layerLin])
  have hrec : ReadsAt rd (ptr (b + D.y)) (D.recWords first (ptr bcur) (fun _ ↦ 0)) :=
    mB (by simp [layerBufs_eq])
  have hrc := gcRc_of_lowDef hκ hlow
  have htabs : WinTabs rd (ptr tbE) := winTabs_of_memL hm (List.mem_append_left _ tabs_mem)
  obtain ⟨hp, hH, hV⟩ := layer_holdsW hlow.free_eq hf D hD (fun _ ↦ 0) (p0 := p0) (p1 := p1)
    (cur := ptr bcur) (claim := ptr CL.bclaim) (out := ptr bout) (tabs := ptr tbE) (pt := ptr b)
    (rec := ptr (b + D.y)) (lc := ptr (b + D.y + 33)) (lan := ptr (b + D.y + 44))
    (fl := ptr (b + D.y + 69)) hcr hcw (by omega) hxs (mB (by simp [layerBufs_eq])) hrec
    (mB (by simp [layerBufs_eq])) (mB (by simp [layerBufs_eq])) (mB (by simp [layerBufs_eq]))
    (mL (by simp [layerLin])) hrc htabs fs0 st t' w hw hgl
  -- the valuation's equations
  set args : List E := [fs0, p0, p1, ptr bcur, gen ^ D.y, gen ^ (D.y / 8), gen ^ (D.y % 8),
    ptr CL.bclaim, ptr bout, iota, ptr tbE, st] with hargs
  have hl : args.length = 12 := rfl
  have hG := layer_good (rd := rd) (w := w) hf hl
  have hpar := fun i (hi : i < 12) ↦ layer_param (rd := rd) (w := w) hf hl hi
  obtain ⟨-, w417, -, wwin, w657, w658, w680, -, -, -, w12, wfl⟩ := hw
  have hGi := hG
  change Stmt.HoldsList (coreProgram.Rel rd) rd (layerσ rd w args first)
    (layerT first) False _ at hH
  change (List.range 12).map (layerσ rd w args first ∘ V.n) = args at hp
  change LayerVals D first (layerσ rd w args first) at hV
  have hσ : ∀ v, layerσ rd w args first v =
      layerσ rd w args first (.n v.idx) := fun v ↦ layerσ_idx v
  generalize layerσ rd w args first = σ at hG hGi hpar hH hp hσ hV ⊢
  have hGpre : ∀ s ∈ layerPre first, GoodS rd (layerSt first) w σ s :=
    fun s hs ↦ hG s (by rw [layerT_pre]; exact List.mem_append_left _ hs)
  have ga := allocSz_good hGpre
  rw [halloc] at ga
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at ga
  obtain ⟨a657, a658, a680, a12, afl⟩ := ga
  simp only [V.n] at a657 a658 a680 a12 afl
  rw [w657] at a657
  rw [w658] at a658
  rw [w680] at a680
  rw [w12] at a12
  rw [wfl] at afl
  rw [layerT_split] at hG
  obtain ⟨gA, hG⟩ := List.forall_mem_append.mp hG
  obtain ⟨-, hG⟩ := List.forall_mem_append.mp hG
  obtain ⟨-, hG⟩ := List.forall_mem_append.mp hG
  obtain ⟨gP, hG⟩ := List.forall_mem_append.mp hG
  obtain ⟨gL, hG⟩ := List.forall_mem_append.mp hG
  obtain ⟨-, hG⟩ := List.forall_mem_append.mp hG
  obtain ⟨gW, -⟩ := List.forall_mem_append.mp hG
  have a3 : σ (.n (valf% «keccak_layer» "cursor@1")) = ptr bcur := hpar 3 (by norm_num)
  have a4 : σ (.n (valf% «keccak_layer» "y_g")) = gen ^ D.y := hpar 4 (by norm_num)
  have a5 : σ (.n (valf% «keccak_layer» "step_g")) = gen ^ (D.y / 8) := hpar 5 (by norm_num)
  have a6 : σ (.n (valf% «keccak_layer» "rem_g")) = gen ^ (D.y % 8) := hpar 6 (by norm_num)
  have a7 : σ (.n (valf% «keccak_layer» "claim")) = ptr CL.bclaim := hpar 7 (by norm_num)
  have a8 : σ (.n (valf% «keccak_layer» "out")) = ptr bout := hpar 8 (by norm_num)
  have a10 : σ (.n (valf% «keccak_layer» "tabs")) = ptr tbE := hpar 10 (by norm_num)
  have hS7 := notVia hf (p := .n (valf% «keccak_layer» "claim")) (by simp)
  have hS676 := notVia hf (p := .n (layOff first + 676)) (by simp)
  -- the grind's word, its windows
  have gA2 : ∀ s ∈ secA2 first, GoodS rd (layerSt first) w σ s :=
    fun s hs ↦ gA s (List.mem_append_right _ hs)
  rw [secA2] at gA2
  obtain ⟨-, e417, -⟩ := sq_orc hf (List.forall_mem_append.mp gA2).2
  rw [w417] at e417
  rw [← gcW_three] at wwin
  have hwin : ∀ j ≤ gcW 3, w (layOff first + 419 + j) =
      gcWin 3 (σ (.n (layOff first + 417))) j := fun j hj ↦ by rw [e417]; exact wwin j hj
  have hgc : ∀ s ∈ gcInlineT 3 (layOff first + 419) (.n (layOff first + 417))
      (.n (valf% «keccak_layer» "tabs")), GoodS rd (layerSt first) w σ s :=
    fun s hs ↦ hGi s (gcInline_mem_layerT hf s hs)
  have hwo : (V.n (layOff first + 417)).idx < layOff first + 419 := by
    show layOff first + 417 < layOff first + 419; omega
  have hto : (V.n (valf% «keccak_layer» "tabs")).idx < layOff first + 419 :=
    lt_of_lt_of_le (show (V.n (valf% «keccak_layer» "tabs")).idx < 419 by decide)
      (Nat.le_add_left _ _)
  obtain ⟨gp0, gpI⟩ := gcInline_ptrs_of_good (by decide) hwo hto hgc (layerSt_noGrind hf) hrc
    (by rw [a10]; exact htabs) hwin
  have GX := gcInline_exact_of_good (by decide) hwo hto hgc (layerSt_noGrind hf) hrc
    (by rw [a10]; exact htabs) hwin
  rw [a10] at gp0 gpI
  -- the setup's and the last record's values
  obtain ⟨e662, e663, e664, e668, e672, e674, e675⟩ := packSetup_vals (layOff_ok' hf) gP
  have e656 : σ (.n (layOff first + 656)) = ptr CL.bpp := by
    have g : GoodS rd (layerSt first) w σ
        (.atom (.load (.n (layOff first + 656)) (.n (valf% «keccak_layer» "claim")) 2)) :=
      gP _ List.mem_cons_self
    rw [← h2]
    exact load_val (w := w) g (hS7 _ _)
      (by rw [a7]; exact ClaimLay.getD_load hcw (by omega))
  have hkL : D.recK (D.y / 8 + D.y % 8) = D.y := by unfold LayerData.recK; split <;> omega
  have rL := LayerData.recWords_rec hrec (j := D.y / 8 + D.y % 8) (by omega)
  rw [hkL] at rL
  obtain ⟨e676, -, e678, -, -⟩ := last_free (C := coreProgram.Rel rd) (layOff_ok' hf) hσ gL hS676 (by
    rw [e664, a658, a5, a6, mul_assoc, ← pow_add]
    exact rL)
  have e979 : σ (.n (layOff first + 979)) = ptr CL.blp := by
    have g : GoodS rd (layerSt first) w σ
        (.atom (.load (.n (layOff first + 979)) (.n (valf% «keccak_layer» "claim")) 3)) :=
      gW _ (by unfold weightT; split <;> simp)
    rw [← h3]
    exact load_val (w := w) g (hS7 _ _)
      (by rw [a7]; exact ClaimLay.getD_load hcw (by omega))
  -- the loads: in the caller's words, or in the buffers, past the records but through the records' pointers
  have hLd : ∀ q ∈ (layerPre first).filterMap Stmt.loadS, ∃ i, (σ q.1).limb 0 * Parameters.addressOfIndex q.2 =
      Parameters.addressOfIndex i ∧ (RegionL (layerLin D first CL bcur bout tbE b) i ∨
        (RegionL (layerBufs D first (ptr bcur) b) i ∧ ((q.1 = .n (layOff first + 658) ∨
          q.1 = .n (layOff first + 676)) ∨ (b + D.y + 33 ≤ i ∧ i < b + D.y + 76)))) := by
    have finL : ∀ {bb : ℕ} {ws : List E} {j off : ℕ} {Y : ℕ → Prop},
        (bb, ws) ∈ layerLin D first CL bcur bout tbE b → j + off < ws.length →
        ∃ i, (ptr bb * gen ^ j).limb 0 * Parameters.addressOfIndex off = Parameters.addressOfIndex i ∧
          (RegionL (layerLin D first CL bcur bout tbE b) i ∨ Y i) :=
      fun hq h ↦ let ⟨i, e, hi⟩ := inR_entry hq h; ⟨i, e, Or.inl hi⟩
    have finL0 : ∀ {bb : ℕ} {ws : List E} {off : ℕ} {Y : ℕ → Prop},
        (bb, ws) ∈ layerLin D first CL bcur bout tbE b → off < ws.length →
        ∃ i, (ptr bb).limb 0 * Parameters.addressOfIndex off = Parameters.addressOfIndex i ∧
          (RegionL (layerLin D first CL bcur bout tbE b) i ∨ Y i) := fun {bb ws off Y} hq h ↦ by
      have := finL (Y := Y) (j := 0) (off := off) hq (by omega)
      simpa using this
    have finB : ∀ {bb : ℕ} {ws : List E} {j off : ℕ} {Y : Prop},
        (bb, ws) ∈ layerBufs D first (ptr bcur) b → j + off < ws.length →
        (Y ∨ (b + D.y + 33 ≤ bb ∧ bb + ws.length ≤ b + D.y + 76)) →
        ∃ i, (ptr bb * gen ^ j).limb 0 * Parameters.addressOfIndex off = Parameters.addressOfIndex i ∧
          (RegionL (layerLin D first CL bcur bout tbE b) i ∨ (RegionL (layerBufs D first (ptr bcur) b) i ∧
            (Y ∨ (b + D.y + 33 ≤ i ∧ i < b + D.y + 76)))) :=
      fun {bb ws j off Y} hq h hY ↦ ⟨bb + j + off, ptr_mul_gen_limb bb j off,
        Or.inr ⟨⟨(bb, ws), hq, by dsimp only; omega, by dsimp only; omega⟩,
          hY.imp_right fun h' ↦ ⟨by omega, by omega⟩⟩⟩
    have finB0 : ∀ {bb : ℕ} {ws : List E} {off : ℕ} {Y : Prop},
        (bb, ws) ∈ layerBufs D first (ptr bcur) b → off < ws.length →
        (Y ∨ (b + D.y + 33 ≤ bb ∧ bb + ws.length ≤ b + D.y + 76)) →
        ∃ i, (ptr bb).limb 0 * Parameters.addressOfIndex off = Parameters.addressOfIndex i ∧
          (RegionL (layerLin D first CL bcur bout tbE b) i ∨ (RegionL (layerBufs D first (ptr bcur) b) i ∧
            (Y ∨ (b + D.y + 33 ≤ i ∧ i < b + D.y + 76)))) := fun {bb ws off Y} hq h hY ↦ by
      have := finB (Y := Y) (j := 0) (off := off) hq (by omega) hY
      simpa using this
    have hxl := LayerData.xs_length hpl hpm hlm
    intro q hq
    have hg := List.all_eq_true.mp hloads q hq
    simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq,
      decide_eq_true_eq] at hg
    rcases hg with hg | ⟨hgp, hg0⟩
    pick_goal 2
    · -- the inlined `grind_check`'s table reads
      obtain ⟨p, off⟩ := q
      simp only at hgp hg0 ⊢
      subst hg0
      have hwl : winTabWords.length = 2 ^ 11 := by simp [winTabWords, winTabBits]
      simp only [grindPtrs, List.mem_cons, List.mem_map, List.mem_range] at hgp
      rcases hgp with rfl | ⟨i, hi, rfl⟩
      · obtain ⟨e, he, hpe⟩ := gp0
        rw [hpe]
        exact finL (bb := tbE) (ws := winTabWords) (j := e) (off := 0) tabs_mem (by omega)
      · obtain ⟨e, he, hpe⟩ := gpI i hi
        rw [hpe]
        exact finL (bb := tbE) (ws := winTabWords) (j := e) (off := 0) tabs_mem (by omega)
    obtain ⟨g, hgm, hg1, hg2⟩ := hg
    obtain ⟨p, off⟩ := q
    simp only at hg1 hg2 ⊢
    subst hg1
    simp only [layerGroups, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hgm
    rcases hgm with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | hgm
    · rw [a3]; exact finL0 (bb := bcur) (ws := D.xs) (by simp [layerLin]) (by simp only at hg2; omega)
    · rw [a7]; exact finL0 (bb := CL.bclaim) (ws := CL.cw) (by simp [layerLin, ClaimLay.L])
        (by simp only at hg2; omega)
    · rw [a8]; exact finL0 (bb := bout) (ws := D.outW first (ptr b) (ptr (b + D.y + 44))
        (ptr (b + D.y + 33)) (ptr (b + D.y + 69))) (by simp [layerLin])
        (by simp only at hg2
            simp [LayerData.outW, LayerData.next, layerClaim, keccakInstanceWeights_length]; omega)
    · rw [a658]; exact finB0 (bb := b + D.y) (ws := D.recWords first (ptr bcur) (fun _ ↦ 0))
        (by simp [layerBufs_eq]) (by rw [recWords_length]; simp only at hg2; omega) (Or.inl (Or.inl rfl))
    · rw [e676, e664, a658, a5, a6, mul_assoc, ← pow_add]
      exact finB (bb := b + D.y) (ws := D.recWords first (ptr bcur) (fun _ ↦ 0))
        (by simp [layerBufs_eq]) (by rw [recWords_length]; simp only at hg2; omega) (Or.inl (Or.inr rfl))
    · rw [e678]; exact finL (bb := bcur) (ws := D.xs) (by simp [layerLin]) (by simp only at hg2; omega)
    · rw [e979]
      refine finL0 (bb := CL.blp) (ws := CL.lanes) (by simp [layerLin, ClaimLay.L]) ?_
      simp only at hg2
      by_cases h1 : first = 1
      · rw [ite_eq_left h1] at hwt hg2; rw [hwt.1]; exact hg2
      · rw [ite_eq_right h1] at hwt hg2; rw [hwt.1]; exact hg2
    · rw [a680]; exact finB0 (bb := b + D.y + 33) (ws := D.locPt first) (by simp [layerBufs_eq])
        (by simp only at hg2; omega) (Or.inr ⟨by omega, by omega⟩)
    · rw [a12]
      have hlan : (D.lanes first).length = 25 := by simp only [LayerData.lanes, lanesOut_length]
      exact finB0 (bb := b + D.y + 44) (ws := D.lanes first)
        (by simp [layerBufs_eq]) (by simp only at hg2; omega) (Or.inr ⟨by omega, by omega⟩)
    · rw [afl]
      have hfl : (D.flips first).length = 7 := by simp [LayerData.flips, flipsOf]
      exact finB0 (bb := b + D.y + 69) (ws := D.flips first)
        (by simp [layerBufs_eq]) (by simp only at hg2; omega) (Or.inr ⟨by omega, by omega⟩)
    · split at hgm
      · simp at hgm
      · rename_i hf1
        simp only [List.mem_singleton] at hgm
        subst hgm
        rw [ite_eq_right hf1] at hwt
        obtain ⟨-, h4, -, hlcl, -⟩ := hwt
        have g : GoodS rd (layerSt first) w σ
            (.atom (.load (.n (layOff first + 980)) (.n (valf% «keccak_layer» "claim")) 4)) :=
          gW _ (by unfold weightT; simp [hf1])
        rw [load_val (w := w) g (hS7 _ _)
          (by rw [a7]; exact ClaimLay.getD_load hcw (by omega)), h4]
        exact finL0 (bb := CL.blc) (ws := CL.locC) (by simp [layerLin, ClaimLay.L, hf1])
          (by simp only at hg2; rw [hlcl]; simp only [keccakLocalBits]; omega)
  refine ⟨σ, ?_, layerPre_disp hf σ, hH, ?_, ?_, ?_, fun q hq ↦ ?_, ?_, hGi, hV, fun q hq h1 h2 ↦ ?_⟩
  · -- the parameters
    rw [List.map_map]; exact hp
  · -- the sizes
    rw [halloc]
    simp only [List.map_cons, List.map_nil, Sum.elim_inl, Sum.elim_inr, id, layerSizes, a4,
      gen_pow_eq_ofK]
    rw [logG_spec (by omega)]
  · -- the bases
    rw [halloc]
    simp only [List.map_cons, List.map_nil, a657, a658, a680, a12, afl, layerSizes, bases]
  · -- the calls
    rw [layerPre_callSF hf σ]
    rw [a5] at e662 e668 e672
    rw [a6] at e674
    simp only [layerCalls, layerKids, List.map_cons, List.map_nil] at hout ⊢
    match outs, hout with
    | [o1, o2], ⟨ho1, ho2, _⟩ =>
      refine ⟨rfl, by simp [Main.mkCall, e662], fun ht ↦ ⟨?_, ?_⟩, rfl, by simp [Main.mkCall, e674],
        fun ht ↦ ⟨?_, ?_⟩, trivial⟩
      · simp [Main.mkCall, e663, a5, a658, e656, a657, a10]
      · simp only [Main.mkCall, List.map_nil]; exact ((ho1 ht).1).symm
      · simp [Main.mkCall, e675, a6, e664, e668, e672, a5, a658, e656, a657, a10]
      · simp only [Main.mkCall, List.map_nil]; exact ((ho2 ht).1).symm
  · -- the loads, in the layout
    obtain ⟨i, e, h⟩ := hLd q hq
    exact ⟨i, e, h.imp_right And.left⟩
  · -- the path is exact: the inlined `grind_check`'s windows by `gcInline_exact_of_good`
    obtain ⟨fn, hfind, hbody, -⟩ := layer_fn hf
    have hw : walk σ (layerT first) = .ret ((layerPre first).flatMap (flEvs σ)) (layerVs first) := by
      rw [layerT_pre]; exact walk_flat σ _ _ hflat (layerPre_disp hf σ)
    rw [← hbody] at hH
    have hsat := walk_sat (P := coreProgram) fn.body
      (coreProgram_wf fn (List.mem_of_find?_eq_some hfind)) hH
    rw [hbody, hw] at hsat
    have hes : ∀ e ∈ (layerPre first).flatMap (flEvs σ), e.Holds rd σ := fun e he ↦ (hsat.1 e he).1
    refine exact_of_sites (layer_pinnedSites hf) hw hes fun a ha _ ↦ ?_
    obtain ⟨s, hs, hsa⟩ := List.mem_filterMap.mp ha
    cases s
    case atom a' =>
      dsimp only at hsa
      split at hsa
      · obtain rfl := Option.some.inj hsa
        exact GX a' hs
      · exact absurd hsa (by simp)
    all_goals exact absurd hsa (by simp)
  · -- the loads but through the records' pointers, off the records
    obtain ⟨i, e, h⟩ := hLd q hq
    exact ⟨i, e, h.imp_right fun h' ↦ h'.2.resolve_left fun h3 ↦ h3.elim h1 h2⟩

-- The linter puts each named binder's type in weak head normal form: here the layer's body.
set_option linter.constructorNameAsVariable false in
/-- **The layer's honest valuation, placed from `b`**: `layer_oblW` at the oracle `layerOrc`. -/
theorem layer_obl {first : ℕ} (hf : first < 2) {κ : ℕ} (hκ : 11 ≤ κ) (D : LayerData)
    (CL : ClaimLay) (bcur bout tbE : ℕ) {fs0 p0 p1 iota st t' : E}
    (hD : D.Ok first iota) (hCL : CL.Ok first D.c D.y) (b : ℕ)
    (outs : List (List E × Main.Layout))
    (hout : OutsOk (layerKids D first CL bcur bout tbE b) outs) (rd : Reader) (hlow : LowDef κ rd)
    (hB : MemL rd (layerBufs D first (ptr bcur) b))
    (hLin : MemL rd (layerLin D first CL bcur bout tbE b)) :
    ∃ σ : Val, ((List.range 12).map V.n).map σ = [fs0, p0, p1, ptr bcur, gen ^ D.y,
        gen ^ (D.y / 8), gen ^ (D.y % 8), ptr CL.bclaim, ptr bout, iota, ptr tbE, st] ∧
      (∀ s ∈ layerPre first, DispOk σ s) ∧
      Stmt.HoldsList (coreProgram.Rel rd) rd σ (layerT first) False
        (fun r => r = [t', ptr bcur * gen ^ D.xs.length]) ∧
      ((layerPre first).filterMap Main.Stmt.allocSz).map
        (fun x => x.2.elim id fun s => logG (σ s)) = layerSizes D ∧
      (((layerPre first).filterMap Main.Stmt.allocSz).map Prod.fst).map σ =
        (bases b (layerSizes D)).map (fun b => ofK (Parameters.addressOfIndex b)) ∧
      CallsMatch σ (((layerPre first).filterMap (Stmt.callSF σ)).map (Main.mkCall σ))
        (layerKids D first CL bcur bout tbE b) outs ∧
      (∀ q ∈ (layerPre first).filterMap Stmt.loadS, ∃ i, (σ q.1).limb 0 *
          Parameters.addressOfIndex q.2 = Parameters.addressOfIndex i ∧
        (RegionL (layerLin D first CL bcur bout tbE b) i ∨
          RegionL (layerBufs D first (ptr bcur) b) i)) ∧
      ∀ e ∈ (layerPre first).flatMap (flEvs σ), e.Exact rd σ :=
  let ⟨σ, h1, h2, h3, h4, h5, h6, h7, h8, _⟩ := layer_oblW hf hκ D CL bcur bout tbE (fs0 := fs0) (p0 := p0)
    (p1 := p1) (st := st) hD hCL b outs hout rd hlow hB hLin (layerOrc D first t' b)
    (LayerData.orc_ok hf (fun _ ↦ 0) t' _ _ _ _ _) rfl
  ⟨σ, h1, h2, h3, h4, h5, h6, h7, h8⟩

/-! ## The layer, placed within a bound -/

/-- **`keccak_layer`'s words**: its frame, its buffers (`y + 33 + 11 + 25 + 7`), the eight-round
pack loop's (its frame and `⌊y/8⌋` iterations of at most `KP` words) and the remainder loop's (its
frame and `y % 8` iterations of at most `KR` words). -/
def layerWords (fs : FnId → ℕ) (first y KP KR : ℕ) : ℕ :=
  fs (layerName first) + (y + 76) + (fs (packLoopName first) + y / 8 * KP) +
    (fs (remLoopName first) + y % 8 * KR)

theorem packLoopName_ne_rem (first : ℕ) : packLoopName first ≠ remLoopName first := by
  unfold packLoopName remLoopName; split <;> decide

/-- The callees' bounds: the pack loop's run (its iterations and its one phantom frame), the
remainder loop's. -/
def layerKidBd (fs : FnId → ℕ) (first y KP KR : ℕ) (k : Kid) : ℕ :=
  if k.f = packLoopName first then y / 8 * KP + fs (packLoopName first)
  else y % 8 * KR + fs (remLoopName first)

/-- The words of the layer's callees, an entered one's bound, a skipped one's frame. -/
theorem layerKids_bound (fs : FnId → ℕ) (D : LayerData) (first : ℕ)
    (CL : ClaimLay) (bcur bout tbE b KP KR : ℕ) (htk : ∀ f, fs (tailKey f) ≤ fs f) :
    kidsBound fs (layerKidBd fs first D.y KP KR) (layerKids D first CL bcur bout tbE b) ≤
      fs (packLoopName first) + D.y / 8 * KP + (fs (remLoopName first) + D.y % 8 * KR) := by
  have hne := packLoopName_ne_rem first
  simp only [kidsBound, layerKids, layerKidBd, hne.symm, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, ↓reduceIte]
  have h1 := htk (packLoopName first)
  have h2 := htk (remLoopName first)
  split_ifs <;> omega

/-- **The layer complete and placed within `layerWords`**, by a tree exact at every node, for any
returned token `t'`: the caller's words `layerLin` (the next claim's record pointing into the
buffers from `fp + fs (layerName first)`), the result `[t', cur·g^|xs|]` and the buffers. -/
theorem layer_completeAtFBE {first : ℕ} (hf : first < 2) {κ : ℕ} (hκ : 11 ≤ κ) (D : LayerData)
    (CL : ClaimLay) (bcur bout tbE : ℕ) {fs0 p0 p1 iota st t' : E} {KP KR : ℕ}
    (hP : TotalLeOn coreProgram fs (packLoopName first) LoopPre
      fun a ↦ logG (a.getD 1 0) * KP + fs (packLoopName first))
    (hR : TotalLeOn coreProgram fs (remLoopName first) LoopPre
      fun a ↦ logG (a.getD 1 0) * KR + fs (remLoopName first))
    (hD : D.Ok first iota) (hCL : CL.Ok first D.c D.y) (htk : ∀ f, fs (tailKey f) ≤ fs f) :
    CompleteAtFBT fs cert κ (layerName first)
      (fun fp ↦ layerLin D first CL bcur bout tbE (fp + fs (layerName first)))
      [fs0, p0, p1, ptr bcur, gen ^ D.y, gen ^ (D.y / 8), gen ^ (D.y % 8), ptr CL.bclaim,
        ptr bout, iota, ptr tbE, st]
      (fun fp rets Lout ↦ rets = [t', ptr bcur * gen ^ D.xs.length] ∧
        Lout = layerBufs D first (ptr bcur) (fp + fs (layerName first)))
      exT (layerWords fs first D.y KP KR) := by
  obtain ⟨fn, hfind, hbody, hparams⟩ := layer_fn hf
  obtain ⟨hflat, haddrs, -, -, -, -⟩ := layerPre_kernel hf
  refine CompleteAtFBT.mono_bound ?_ (show fs (layerName first) + (layerSizes D).sum +
      (fs (packLoopName first) + D.y / 8 * KP + (fs (remLoopName first) + D.y % 8 * KR)) ≤
        layerWords fs first D.y KP KR by
    simp only [layerSizes, layerWords, List.sum_cons, List.sum_nil]; omega)
  refine completeAt_flatOutFBE (fs := fs) (cert := cert) hfind (layer_loop hf) κ _ _
    (fun _ ↦ [t', ptr bcur * gen ^ D.xs.length]) _ (hbody.trans (layerT_pre first)) hflat haddrs
    (layerPre_noLoadIte hf) (layerSizes D) (fun _ ↦ layerOwn D first (ptr bcur))
    (fun _ ↦ layerOwn_fit hD.pack_len hD.local_len _) (fun _ ↦ ⟨rfl, rfl⟩)
    (fun fp ↦ layerKids D first CL bcur bout tbE (fp + fs (layerName first)))
    (layerKidBd fs first D.y KP KR)
    (fs (packLoopName first) + D.y / 8 * KP + (fs (remLoopName first) + D.y % 8 * KR))
    (fun fp ↦ layerKids_complete hf D hD CL hCL bcur bout tbE _ hP hR)
    (fun fp ↦ layerKids_bound fs D first CL bcur bout tbE _ KP KR htk) ?_ ?_ ?_
  · intro fp k hk _ i hi
    rw [layerKids_lin k hk] at hi
    obtain ⟨q, hq, h1, h2⟩ := hi
    rcases List.mem_append.mp hq with hq | hq
    · exact Or.inl ⟨q, hq, h1, h2⟩
    · exact Or.inr ⟨q, hq, h1, h2⟩
  · intro fp rd hB hLin k hk
    rw [layerKids_lin k hk]
    exact Main.memL_append.mpr ⟨hLin, hB⟩
  · -- the honest valuation
    intro fp outs hout rd hlow hB hLin
    rw [hparams, hbody]
    exact layer_obl hf hκ D CL bcur bout tbE hD hCL _ outs hout rd hlow hB hLin

end
end LeanVM.Guest.B1.VerifySub
