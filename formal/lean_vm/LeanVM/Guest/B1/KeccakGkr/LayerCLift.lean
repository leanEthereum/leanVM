/-
  LeanVM.Guest.B1.KeccakGkr.LayerCLift

  `keccak_layer` complete, placed: the caller's words (its claim, the stream, the next claim's
  record with pointers to the layer's buffers) at the frame pointer, the layer's buffers returned.
-/

module

public import LeanVM.Guest.B1.KeccakGkr.PackComplete
public import LeanVM.Guest.B1.KeccakGkr.RecIn
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.keccak_layer__L_loop0
import LeanVM.Guest.Data.ValNames.keccak_layer__L_loop1
import LeanVM.Guest.StmtsAppend
public import LeanVM.Guest.B1.KeccakGkr.LayerCHon
public import LeanVM.Guest.Memory.Uniform
public import LeanVM.Guest.B1.KeccakGkr.Algebra
import LeanVM.Guest.B1.KeccakGkr.LayerCG
import LeanVM.Guest.Memory.GuestWf
import LeanVM.Guest.Value.Bits
import LeanVM.Guest.Value.FieldBits
import Mathlib.Data.List.GetD
import Mathlib.Logic.Equiv.PartialEquiv

/-!
# `keccak_layer`, placed

* `ClaimLay`: where the caller keeps a claim's record and its buffers (`ClaimLay.L`), and what
  they hold (`ClaimLay.Ok`); `ClaimLay.claimRec`: a memory holding them holds the claim's record.
* `layerBufs D cur b`: the layer's buffers from `b`: the pack challenges, the round records,
  the local point, the next claim's lanes and flips. `layerLin`: the caller's words, the next
  claim's record at `out` pointing into `layerBufs`, and the grind's window tables
  (`winTabWords`, at `tbE`).
* `layer_kids`: on a memory holding both, the eight-round loop and the remainder loop hold,
  loading from them.
-/

/-!
# The pack rounds' loops, their loads placed

An iteration of the eight-round loop at `x` loads the record `rec·x` (the offsets
`roundRecOffs`), the coordinates at `pp·x⁸`, the challenges' slots at `pt·x⁸` and sixteen stream
words at the record's cursor (`Pack8Regions`); one of the remainder loop loads the record, the
coordinate at `pp·x`, the challenge's slot at `pt·x` and two stream words (`PackRemRegions`).
With those words in a region `R` at every counter, each loop's relation loads from `R`
(`pack8Loop_relIn`, `packRemLoop_relIn`): one tree per iteration (`Memory.relIn_of_walk`,
`loop6_relIn_step`), its only callee the next iteration.
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Guest.Memory
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

/-! ## A loop of six parameters, one iteration -/

/-- **One iteration on its loads' region**, the next one (if any) given: a body of atoms `pre`
then the self-call guarded by `c` with the counter `nx`, its atoms holding on `σ`. -/
theorem loop6_relIn_step {name : FnId} {fn : Fn} (hf : coreProgram.find? name = some fn)
    {pre : List Stmt} {c nx : ℕ}
    (hb : fn.body = pre ⧺ [.callIf (.n c) name [.n nx, .n 1, .n 2, .n 3, .n 4, .n 5], .ret []])
    (hpar : fn.params = loopParams) (hat : pre.all isAtom = true)
    {rd : Reader} {R : ℕ → Prop} {a2 a3 a4 a5 : E} {m k : ℕ} (hk : k < m) {σ : Val}
    (hp : [σ (.n 0), σ (.n 1), σ (.n 2), σ (.n 3), σ (.n 4), σ (.n 5)] =
      [gen ^ k, gen ^ m, a2, a3, a4, a5])
    (hblk : ∀ a, Stmt.atom a ∈ pre → a.Holds rd σ) (hc : σ (.n c) = gen ^ k * gen + gen ^ m)
    (hn : σ (.n nx) = gen ^ k * gen)
    (hL : ∀ q ∈ pre.filterMap Stmt.loadS, InR R (σ q.1) q.2)
    (hnext : k + 1 < m → coreProgram.RelIn rd R name [gen ^ (k + 1), gen ^ m, a2, a3, a4, a5] []) :
    coreProgram.RelIn rd R name [gen ^ k, gen ^ m, a2, a3, a4, a5] [] := by
  have hpreS : pre.all Stmt.straight = true := List.all_eq_true.2 fun s hs ↦ by
    have := List.all_eq_true.1 hat s hs
    cases s with
    | atom a => rfl
    | _ => simp [isAtom] at this
  have hst : (pre ++ [Stmt.callIf (.n c) name [.n nx, .n 1, .n 2, .n 3, .n 4, .n 5]]).all
      Stmt.straight = true := by
    rw [List.all_append]
    simp only [Bool.and_eq_true]
    exact ⟨hpreS, rfl⟩
  have hw : walk σ fn.body = .ret ((pre ++ [Stmt.callIf (.n c) name
      [.n nx, .n 1, .n 2, .n 3, .n 4, .n 5]]).flatMap (slEvs σ)) [] := by
    rw [hb, show pre ++ [Stmt.callIf (.n c) name [.n nx, .n 1, .n 2, .n 3, .n 4, .n 5], .ret []] =
      (pre ++ [Stmt.callIf (.n c) name [.n nx, .n 1, .n 2, .n 3, .n 4, .n 5]]) ⧺ [.ret []] by simp]
    exact walk_straight σ [] _ hst
  have hcalls : pre.filterMap Stmt.callS = [] := by
    rw [List.filterMap_eq_nil_iff]
    intro s hs
    have := List.all_eq_true.1 hat s hs
    cases s with
    | atom a => rfl
    | _ => simp [isAtom] at this
  refine relIn_of_walk coreProgram_wf hf (by rw [hpar, loopParams]; exact hp) hw rfl
    (fun e he ↦ ?_) (fun A hA ↦ ?_) (fun c' hc' ht ↦ ?_)
  · rw [List.flatMap_append, List.mem_append] at he
    rcases he with he | he
    · obtain ⟨s, hs', hes⟩ := List.mem_flatMap.1 he
      have hat' := List.all_eq_true.1 hat s hs'
      cases s with
      | atom a =>
        simp only [slEvs, List.mem_singleton] at hes
        subst hes
        exact hblk a hs'
      | _ => simp [isAtom] at hat'
    · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, slEvs,
        List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · show IsInK (σ (.n c))
        rw [hc, ← pow_succ]
        exact isInK_add (gen_pow_isInK _) (gen_pow_isInK _)
      · split <;> trivial
  · rw [loadAddrs_straight σ _ hst, List.filterMap_append] at hA
    simp only [Stmt.loadS, List.filterMap_cons, List.filterMap_nil, List.append_nil,
      List.mem_map] at hA
    obtain ⟨q, hq, rfl⟩ := hA
    exact hL q hq
  · rw [(straight_parts σ _ hst).2.2.2, List.filterMap_append, hcalls] at hc'
    simp only [List.nil_append, Stmt.callS, List.filterMap_cons, List.filterMap_nil,
      List.map_cons, List.map_nil, List.mem_singleton] at hc'
    subst hc'
    simp only [mkCall, decide_eq_true_eq] at ht
    simp only [List.cons.injEq, and_true] at hp
    obtain ⟨-, h1, h2, h3, h4, h5⟩ := hp
    have hk1 : k + 1 < m := by
      by_contra hge
      apply ht
      rw [hc, ← pow_succ, show k + 1 = m by omega]
      exact e_add_eq_zero_iff.mpr rfl
    show coreProgram.RelIn rd R name [σ (.n nx), σ (.n 1), σ (.n 2), σ (.n 3), σ (.n 4), σ (.n 5)] []
    rw [hn, h1, h2, h3, h4, h5, ← pow_succ]
    exact hnext hk1

/-- **A loop of six parameters runs from `1`**, every iteration given its successor. -/
theorem loop6_relIn_guard {name : FnId} {rd : Reader} {R : ℕ → Prop} {a2 a3 a4 a5 : E} {m : ℕ}
    (hstep : ∀ k < m, (k + 1 < m → coreProgram.RelIn rd R name
      [gen ^ (k + 1), gen ^ m, a2, a3, a4, a5] []) →
        coreProgram.RelIn rd R name [gen ^ k, gen ^ m, a2, a3, a4, a5] []) :
    IsInK (1 + gen ^ m) ∧
      (1 + gen ^ m ≠ 0 → coreProgram.RelIn rd R name [1, gen ^ m, a2, a3, a4, a5] []) := by
  refine ⟨by rw [← pow_zero gen]; exact isInK_add (gen_pow_isInK _) (gen_pow_isInK _),
    fun hne ↦ ?_⟩
  have key : ∀ t k, k + 1 + t = m →
      coreProgram.RelIn rd R name [gen ^ k, gen ^ m, a2, a3, a4, a5] [] := by
    intro t
    induction t with
    | zero =>
      intro k hk
      exact hstep k (by omega) (fun h ↦ absurd h (by omega))
    | succ t ih =>
      intro k hk
      exact hstep k (by omega) (fun _ ↦ ih (k + 1) (by omega))
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · exact absurd (e_add_eq_zero_iff.mpr (pow_zero gen).symm) hne
  · have := key (m - 1) 0 (by omega)
    rwa [pow_zero] at this

/-! ## The eight-round loop -/

/-- The words an iteration of the eight-round loop at `x` loads lie in `R`. -/
def Pack8Regions (R : ℕ → Prop) (rd : Reader) (rec pp pt x : E) : Prop :=
  (∀ k ∈ roundRecOffs, InR R (rec * x) k) ∧ (∀ q < 8, InR R (pp * x ^ 8) q) ∧
    (∀ q < 8, InR R (pt * x ^ 8) q) ∧
    ∀ cur, LoadHolds rd (rec * x) 55 cur → ∀ k < 16, InR R cur k

/-- The eight-round loop's loads: the record, the coordinates, the stream words, the slots. -/
def pack8LoadOk (q : V × ℕ) : Bool :=
  (decide (q.1 = .n (valf% «keccak_layer» «_loop0» "rd")) && roundRecOffs.contains q.2) || (decide (q.1 = .n (valf% «keccak_layer» «_loop0» "pp")) && decide (q.2 < 8)) ||
    (decide (q.1 = .n (valf% «keccak_layer» «_loop0» "cur_i")) && decide (q.2 < 16)) || (decide (q.1 = .n (valf% «keccak_layer» «_loop0» "pt")) && decide (q.2 < 8))

theorem pack8_loads : (pack8Pre.filterMap Stmt.loadS).all pack8LoadOk = true := by decide +kernel

/-- **The eight-round loop is complete, its loads placed**: an honest iteration at every `g^j`,
`j < m`, its words in `R`, gives the guard and the loop run of `keccak_layer`'s call loading from
`R`. -/
theorem pack8Loop_relIn {first : ℕ} (hfirst : first < 2) {rd : Reader} {R : ℕ → Prop}
    {rec pp pt tb : E} {m : ℕ} (hs : ∀ j < m, Pack8Hon rd rec pp pt (gen ^ j))
    (hR : ∀ j < m, Pack8Regions R rd rec pp pt (gen ^ j)) :
    IsInK (1 + gen ^ m) ∧ (1 + gen ^ m ≠ 0 →
      coreProgram.RelIn rd R (packLoopName first) [1, gen ^ m, rec, pp, pt, tb] []) := by
  obtain ⟨fn, hf, hb, hpar⟩ := find_pack8 hfirst
  refine loop6_relIn_guard fun k hk hnext ↦ ?_
  obtain ⟨σ, hp, hblk, v5, v9, v13, l19, v447, v449⟩ :=
    pack8Block_complete (N := gen ^ m) (tb := tb) (hs k hk)
  obtain ⟨r5, r9, r13, r19⟩ := hR k hk
  refine loop6_relIn_step hf (hb.trans rfl) hpar pack8Pre_atoms hk hp hblk v447 v449 (fun q hq ↦ ?_)
    hnext
  have := List.all_eq_true.1 pack8_loads q hq
  simp only [pack8LoadOk, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    List.contains_iff_mem] at this
  rcases this with (((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩)
  · rw [h1, v5]; exact r5 _ h2
  · rw [h1, v9]; exact r9 _ h2
  · rw [h1]; exact r19 _ l19 _ h2
  · rw [h1, v13]; exact r13 _ h2

/-! ## The remainder loop -/

/-- The words an iteration of the remainder loop at `x` loads lie in `R`. -/
def PackRemRegions (R : ℕ → Prop) (rd : Reader) (rec pp pt x : E) : Prop :=
  (∀ k ∈ roundRecOffs, InR R (rec * x) k) ∧ InR R (pp * x) 0 ∧ InR R (pt * x) 0 ∧
    ∀ cur, LoadHolds rd (rec * x) 55 cur → ∀ k < 2, InR R cur k

/-- The remainder loop's loads. -/
def packRemLoadOk (q : V × ℕ) : Bool :=
  (decide (q.1 = .n (valf% «keccak_layer» «_loop1» "rd")) && roundRecOffs.contains q.2) || (decide (q.1 = .n (valf% «keccak_layer» «_loop1» "r_eq~0")) && decide (q.2 = 0)) ||
    (decide (q.1 = .n (valf% «keccak_layer» «_loop1» "cur_i")) && decide (q.2 < 2)) || (decide (q.1 = .n (valf% «keccak_layer» «_loop1» "s8#0")) && decide (q.2 = 0))

theorem packRem_loads : (packRemPre.filterMap Stmt.loadS).all packRemLoadOk = true := by
  decide +kernel

/-- **The remainder loop is complete, its loads placed.** -/
theorem packRemLoop_relIn {first : ℕ} (hfirst : first < 2) {rd : Reader} {R : ℕ → Prop}
    {rec pp tb pt : E} {m : ℕ} (hs : ∀ j < m, PackRemHon rd rec pp pt (gen ^ j))
    (hR : ∀ j < m, PackRemRegions R rd rec pp pt (gen ^ j)) :
    IsInK (1 + gen ^ m) ∧ (1 + gen ^ m ≠ 0 →
      coreProgram.RelIn rd R (remLoopName first) [1, gen ^ m, rec, pp, tb, pt] []) := by
  obtain ⟨fn, hf, hb, hpar⟩ := find_packRem hfirst
  refine loop6_relIn_guard fun k hk hnext ↦ ?_
  obtain ⟨σ, hp, hblk, v5, v6, v59, l13, v77, v79⟩ :=
    packRemBlock_complete (N := gen ^ m) (tb := tb) (hs k hk)
  obtain ⟨r5, r6, r59, r13⟩ := hR k hk
  refine loop6_relIn_step hf (hb.trans rfl) hpar packRemPre_atoms hk hp hblk v77 v79 (fun q hq ↦ ?_)
    hnext
  have := List.all_eq_true.1 packRem_loads q hq
  simp only [packRemLoadOk, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    List.contains_iff_mem] at this
  rcases this with (((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩)
  · rw [h1, v5]; exact r5 _ h2
  · rw [h1, v6, h2]; exact r6
  · rw [h1]; exact r13 _ l13 _ h2
  · rw [h1, v59, h2]; exact r59

end
end LeanVM.Guest.B1.VerifySub

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Guest.Memory
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Main (MemL RegionL)

@[expose] public section

/-- The address word of `Parameters.addressOfIndex b`. -/
noncomputable abbrev ptr (b : ℕ) : E := ofK (Parameters.addressOfIndex b)

theorem ptr_mul_gen_limb (b j off : ℕ) : (ptr b * gen ^ j).limb 0 * Parameters.addressOfIndex off = Parameters.addressOfIndex (b + j + off) := by
  have e : ptr b * gen ^ j = ofK (Parameters.addressOfIndex (b + j)) := by
    rw [gen_pow_eq_ofK, ← ofK_mul, Parameters.addressOfIndex, Parameters.addressOfIndex,
        Parameters.addressOfIndex, pow_add]
  rw [e, Main.addr_ofK]

/-- A load at `ptr b·g^j + off` inside an entry `(b, ws)` of a layout. -/
theorem inR_entry {L : Main.Layout} {b : ℕ} {ws : List E} (hq : (b, ws) ∈ L) {j off : ℕ}
    (h : j + off < ws.length) : InR (RegionL L) (ptr b * gen ^ j) off :=
  ⟨b + j + off, ptr_mul_gen_limb b j off, ⟨(b, ws), hq, by simp; omega, by simp; omega⟩⟩

theorem memL_entry {rd : Reader} {L : Main.Layout} (h : MemL rd L) {b : ℕ} {ws : List E}
    (hq : (b, ws) ∈ L) : ReadsAt rd (ptr b) ws := h (b, ws) hq

/-- The window tables' words (`WinTabs`). -/
def winTabWords : List E := (List.range (2 ^ winTabBits)).map eOfNat

/-- **A memory holding the window tables' words at `tbE` holds the window tables there.** -/
theorem winTabs_of_memL {rd : Reader} {L : Main.Layout} {tbE : ℕ} (h : MemL rd L)
    (hq : (tbE, winTabWords) ∈ L) : WinTabs rd (ptr tbE) := by
  intro n hn
  have := memL_entry h hq n (by simp [winTabWords]; omega)
  simpa [winTabWords] using this

/-! ## The claim's record -/

/-- Where the caller keeps a claim's record and its buffers. -/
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
  CL.cw.length = 22 ∧ c.mu.length = 16 ∧ c.point.length = y ∧ CL.cw.getD 0 0 = c.value ∧
    CL.cw.getD 1 0 = sumE c.mu ∧ CL.cw.getD 2 0 = ptr CL.bpp ∧ CL.cw.getD 3 0 = ptr CL.blp ∧
    (∀ i < 16, CL.cw.getD (6 + i) 0 = c.mu.getD i 0) ∧
    if first = 1 then CL.lanes.length = 34 ∧ c.weights = firstWeights CL.lanes
    else CL.lanes.length = 25 ∧ CL.cw.getD 4 0 = ptr CL.blc ∧ CL.cw.getD 5 0 = ptr CL.bfl ∧ CL.locC.length = 11 ∧
      c.weights = laterWeights CL.lanes (eqKernel (CL.locC.take 6))

/-- The claim's word or lane table's length: `34` words for the first claim, `25` lanes later. -/
theorem Ok.lanes_length {CL : ClaimLay} {first : ℕ} {c : KeccakClaim} {y : ℕ} (h : CL.Ok first c y) :
    CL.lanes.length = if first = 1 then 34 else 25 := by
  obtain ⟨-, -, -, -, -, -, -, -, hw⟩ := h
  split_ifs at hw ⊢ <;> exact hw.1

theorem getD_load {rd : Reader} {p : E} {ws : List E} (h : ReadsAt rd p ws) {k : ℕ}
    (hk : k < ws.length) : LoadHolds rd p k (ws.getD k 0) := by
  rw [List.getD_eq_getElem _ _ hk]; exact h k hk

/-- **A memory holding the claim's layout holds its record.** -/
theorem claimRec {CL : ClaimLay} {first : ℕ} {c : KeccakClaim} {y : ℕ} (h : CL.Ok first c y)
    {rd : Reader} (hm : MemL rd (CL.L first c)) :
    ClaimRec rd (first = 1) (ptr CL.bclaim) c y := by
  obtain ⟨hl, hmu, hpt, h0, h1, h2, h3, h6, hw⟩ := h
  have hcw := memL_entry hm (b := CL.bclaim) (ws := CL.cw) (by simp [L])
  have hpp := memL_entry hm (b := CL.bpp) (ws := c.point) (by simp [L])
  have hlp := memL_entry hm (b := CL.blp) (ws := CL.lanes) (by simp [L])
  refine ⟨hmu, hpt, by rw [← h0]; exact getD_load hcw (by omega),
    by rw [← h1]; exact getD_load hcw (by omega),
    fun i hi ↦ by
      have hi' : i < 16 := hi
      rw [← h6 i hi']; exact getD_load hcw (by omega),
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

/-- The sizes of the layer's buffers. -/
def layerSizes (D : LayerData) : List ℕ := [D.y, 77, 11, 25, 7]

/-- The words of the layer's buffers. -/
def layerOwn (D : LayerData) (cur : E) : List (List E) :=
  [D.chs, D.recWords cur, D.locPt, lanesOut (D.locPt) (D.beta).1,
    flipsOf (laterWeights (lanesOut (D.locPt) (D.beta).1)
      (eqKernel ((D.locPt).take 6)))]

/-- **The layer's buffers from `b`.** -/
def layerBufs (D : LayerData) (cur : E) (b : ℕ) : Main.Layout :=
  bufL b (layerSizes D) (layerOwn D cur)

theorem layerBufs_eq (D : LayerData) (cur : E) (b : ℕ) :
    layerBufs D cur b = [(b, D.chs), (b + D.y, D.recWords cur),
      (b + D.y + 77, D.locPt), (b + D.y + 88, lanesOut (D.locPt) (D.beta).1),
      (b + D.y + 113, flipsOf (laterWeights (lanesOut (D.locPt) (D.beta).1)
        (eqKernel ((D.locPt).take 6))))] := by
  simp [layerBufs, bufL, layerSizes, layerOwn, bases]

/-- **The caller's words**: the next claim's record at `out` (its pointers into `layerBufs` from
`b`), the stream at `cur`, the claim's layout, the window tables at `tbE`. -/
noncomputable def layerLin (D : LayerData) (first : ℕ) (CL : ClaimLay) (bcur bout tbE b : ℕ) :
    Main.Layout :=
  [(bout, D.outW (ptr b) (ptr (b + D.y + 88)) (ptr (b + D.y + 77)) (ptr (b + D.y + 113))),
    (bcur, D.xs)] ++ CL.L first D.c ++ [(tbE, winTabWords)]

theorem recWords_length (D : LayerData) (cur : E) :
    (D.recWords cur).length = 77 := by simp [LayerData.recWords]

/-- **The callees, honestly and loading from the layout**: on a memory holding the caller's words
and the buffers, the eight-round loop and the remainder loop hold. -/
theorem layer_kids {first : ℕ} (hf : first < 2) (D : LayerData) (CL : ClaimLay) (bcur bout tbE b : ℕ)
    (hy30 : D.y ≤ 30) (hpl : D.product.length = 47)
    (hpm : D.packMsgs.length = D.y) (hlm : D.localMsgs.length = 11) {rd : Reader}
    (hm : MemL rd (layerLin D first CL bcur bout tbE b ++ layerBufs D (ptr bcur) b)) :
    (1 + gen ^ (D.y / 8) ≠ 0 → coreProgram.RelIn rd
      (RegionL (layerLin D first CL bcur bout tbE b ++ layerBufs D (ptr bcur) b))
      (packLoopName first) [1, gen ^ (D.y / 8), ptr (b + D.y), ptr CL.bpp, ptr b, ptr tbE] []) ∧
    (1 + gen ^ (D.y % 8) ≠ 0 → coreProgram.RelIn rd
      (RegionL (layerLin D first CL bcur bout tbE b ++ layerBufs D (ptr bcur) b))
      (remLoopName first) [1, gen ^ (D.y % 8), ptr (b + D.y) * gen ^ (D.y / 8),
        ptr CL.bpp * (gen ^ (D.y / 8)) ^ 8, ptr tbE, ptr b * (gen ^ (D.y / 8)) ^ 8] []) := by
  have hy' : D.y = D.c.point.length := rfl
  set L := layerLin D first CL bcur bout tbE b ++ layerBufs D (ptr bcur) b with hL
  have mRec : (b + D.y, D.recWords (ptr bcur)) ∈ L := by
    simp [hL, layerBufs_eq]
  have mPp : (CL.bpp, D.c.point) ∈ L := by simp [hL, layerLin, ClaimLay.L]
  have mXs : (bcur, D.xs) ∈ L := by simp [hL, layerLin]
  have mPt : (b, D.chs) ∈ L := by simp [hL, layerBufs_eq]
  have hrec := memL_entry hm mRec
  have hpp := memL_entry hm mPp
  have hxs := memL_entry hm mXs
  have hpt := memL_entry hm mPt
  have hrl := recWords_length D (ptr bcur)
  have hcl := LayerData.chs_length (D := D) hpm
  have hxl := LayerData.xs_length hpl hpm hlm
  -- record `j`'s cursor
  have hcur : ∀ j < 11, j ≤ D.y / 8 + D.y % 8 → ∀ c', LoadHolds rd (ptr (b + D.y) * gen ^ j) 55 c' →
      c' = ptr bcur * gen ^ (48 + 2 * D.recK j) := by
    intro j hj hjy c' hc'
    have := (LayerData.recWords_rec hrec hj hjy).2.1
    simp only [krCap] at this
    exact loadHolds_unique hc' this
  have hrecR : ∀ j ≤ 9, ∀ k ∈ roundRecOffs, InR (RegionL L) (ptr (b + D.y) * gen ^ j) k := by
    intro j hj k hk
    refine inR_entry mRec ?_
    simp only [roundRecOffs, List.mem_cons, List.not_mem_nil, or_false] at hk
    rw [hrl]
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl <;> omega
  have hpow : ∀ (p : E) (a c : ℕ), p * (gen ^ a) ^ 8 * gen ^ c = p * gen ^ (8 * a + c) := by
    intro p a c
    rw [mul_assoc, ← pow_mul, ← pow_add, show a * 8 = 8 * a by ring]
  refine ⟨fun hne ↦ ?_, fun hne ↦ ?_⟩
  · refine (pack8Loop_relIn hf (m := D.y / 8) (tb := ptr tbE)
      (fun j hj ↦ LayerData.pack8_honest hpl hpm hrec hpp hxs hpt hy30 hj)
      (fun j hj ↦ ⟨hrecR j (by omega), fun q hq ↦ ?_, fun q hq ↦ ?_, fun c' hc' k hk ↦ ?_⟩)).2 hne
    · rw [← pow_mul]; exact inR_entry mPp (by omega)
    · rw [← pow_mul]; exact inR_entry mPt (by omega)
    · rw [hcur j (by omega) (by omega) c' hc']
      refine inR_entry mXs ?_
      have : D.recK j = 8 * j := by unfold LayerData.recK; split <;> omega
      rw [this]
      omega
  · refine (packRemLoop_relIn hf (m := D.y % 8) (tb := ptr tbE)
      (fun i hi ↦ LayerData.packRem_honest hpl hpm hrec hpp hxs hpt hy30 hi)
      (fun i hi ↦ ⟨?_, ?_, ?_, fun c' hc' k hk ↦ ?_⟩)).2 hne
    · rw [mul_assoc, ← pow_add]; exact hrecR _ (by omega)
    · rw [hpow, show 8 * (D.y / 8) + i = 8 * (D.y / 8) + i + 0 from rfl]
      exact inR_entry mPp (by omega)
    · rw [hpow]; exact inR_entry mPt (by omega)
    · rw [mul_assoc, ← pow_add] at hc'
      rw [hcur _ (by omega) (by omega) c' hc']
      refine inR_entry mXs ?_
      have : D.recK (D.y / 8 + i) = 8 * (D.y / 8) + i := by
        unfold LayerData.recK; split <;> omega
      rw [this]
      omega

end
end LeanVM.Guest.B1.VerifySub
