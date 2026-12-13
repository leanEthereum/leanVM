/-
  Guest.Functions.Main.AggAtTB

  `aggregate_claims` complete, placed, within a bound before the memory (`CompleteAtDTBR`), its tree
  of honest shape, popping the batching's hints, every node exact.
-/

module

public import Guest.Functions.Main.AggL0
public import Guest.Functions.Main.AggLoops
public import Guest.CompletenessBounds.BoundedWalk
public import Guest.Memory.LoopPre
public import Guest.Functions.Main.IterK
public import Guest.Functions.Main.Interface
public import Guest.Exact.Free
public import Guest.Functions.Main.BatchPops
public import Guest.Functions.FiatShamir.LeafPlaced
public import Guest.Functions.Opening.QueriesPlacedD1
import Guest.Functions.Bits.GrindWin
import Guest.Memory.SizeTotal
import Guest.ValRef
import Guest.Data.ValNames.aggregate_claims
import Guest.Functions.Bits.GrindRc
import Guest.Functions.Common.Find
import Guest.Memory.GuestWf
import Guest.Memory.LowDef
import Guest.Value.Bits
import Guest.Value.FieldBits
import Common.KernelRfl

/-!
# `aggregate_claims`, placed and bounded

At `fp`, `aggregate_claims` holds two frame runs, the seed's at `aggQ0 cert fp` and the nonce's
permutation's at `aggQN cert fp`, and allocates from `b0 = fp + fs fn_idx% «aggregate_claims»` its
buffers (`aggSizes`), holding `aggConts`: the absorbing table names the runs of
`aggregate_claims_loop0`'s iterations, so its words follow where that loop lies (`absWords`). Its
callees, placed on their own (`aggKids`, `Common.Demands.KidDem`): `aggregate_claims_loop0`
(`l25_completeAt`), returning its last run; `aggregate_claims_loop1`, `aggregate_claims_loop2`, which
place nothing (`l26_completeAtDem`, `l27_completeAtDem`); `batch_sumcheck__L23`, a leaf returning its
run (`bs_completeAtDem`).

`aggregate_claims_completeAtTBR`: complete within `aggB`, by a node of honest shape (`aggHonest`:
its valuation holds the children's count, the hinted value and the grind's windows, `AggQ`) that
pops the batching's hints and is exact at every node, from `completeAt_flatDem` on the valuation the
pinned body gives (`aggW_complete`, `aggW_val`); the path's buffers, runs, calls and loads are the
body's (`aggP_*`, by `decide`).

`aggHonest_exact`: a valid tree of honest shape is exact. The body's computed hints are pinned by
the next atom but the grind's two `windows` hints (`aggSites`), exact at a valuation holding the
windows of the proof of work's word (`AggWins`, in `AggQ`); the callees pass `exactFree`.
-/

namespace LeanVM.Guest.Functions.Main

open LeanVM.Parameters Common.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
  Common.Parameters
open LeanVM.Protocol.Verifier (BytecodeClaim)
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile
open Common.Parameters (gen)
open LeanVM.Guest.Functions.Digest LeanVM.Node
open LeanVM.Guest.Functions (CompleteAtDTB CompleteAtDTBR CompleteAtFBT CompleteAtDem KidDem KidsDem kidsDBound atAllD
  Returns Kid OutsOk CallsMatch RegionsOk outRegion takenOuts DisjL Within RunOut RunsInj LowDef
  completeAt_flatDem completeAt_of_rel_pureBat completeAtDTB_of_runLeafOk runLeafOk_of bufL bufL_region
  stateAt_of_readsCells flatCalls DispOk)
open LeanVM.Guest.Budget (NodeHonest)
open Common

@[expose] public section

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ}

/-! ## The frame runs and the buffers -/

/-- The seed's run's first cell, `aggregate_claims` framed at `fp`. -/
def aggQ0 (cert : FnId → V → ℕ) (fp : ℕ) : ℕ :=
  fp + cert fn_idx% «aggregate_claims» (.n (val% «aggregate_claims» "s5#0"))

/-- The nonce's permutation's run's first cell, `aggregate_claims` framed at `fp`. -/
def aggQN (cert : FnId → V → ℕ) (fp : ℕ) : ℕ :=
  fp + cert fn_idx% «aggregate_claims» (.n (val% «aggregate_claims» "fs_perm.nxt[0]"))

/-- The records of `bc_chain`: `[λ^(2c), bcClaimAt c]` for `c ≤ m`. -/
def chainWords (m : ℕ) (cs : List ChildClaims) (h : BatchingHints) : List E :=
  (List.range (m + 1)).flatMap fun c => [lamA cs h ^ (2 * c), bcClaimAt cs h c]

/-- The batching's hints, as `bc_sumcheck_msgs` holds them. -/
def msgsWords (h : BatchingHints) : List E :=
  h.lambdaGrindNonce :: h.sumcheckMessages.flatMap fun g => [g.1, g.2]

/-- **The words an honest run leaves in `aggregate_claims`' buffers**, framed at `fp`, its absorbing loop
framed from `p0`. -/
def aggConts (fs : FnId → ℕ) (cert : FnId → V → ℕ) (m fp p0 : ℕ) (cf cc : E) (cs : List ChildClaims)
    (h : BatchingHints) : List (List E) :=
  [msgsWords h, ptrTab m cf, ptrTab m cc, absWords fs cert m (aggQ0 cert fp) p0 cs, chainWords m cs h,
    (aggRun cs h).1.1, (aggRun cs h).1.1.map (1 + ·), (List.range (m + 1)).map (bcWeightAt cs h)]

theorem absWords_length (m q0 p : ℕ) (cs : List ChildClaims) : (absWords fs cert m q0 p cs).length = 9 * (m + 1) := by
  simp [absWords, rowWords, List.length_flatMap, rateOf, Nat.mul_comm]

theorem aggConts_fit {m fp p0 : ℕ} {cf cc : E} {cs : List ChildClaims} {h : BatchingHints}
    (hrl : h.sumcheckMessages.length = 23) :
    List.Forall₂ (fun c s => c.length ≤ s) (aggConts fs cert m fp p0 cf cc cs h) (aggSizes m) := by
  have hr : (aggRun cs h).1.1.length = 23 := by rw [aggRun, bsRun_len, hrl]
  simp only [aggConts, aggSizes, List.forall₂_cons, List.Forall₂.nil, and_true]
  refine ⟨?_, by simp [ptrTab], by simp [ptrTab], by rw [absWords_length], ?_, by rw [hr], by rw [List.length_map, hr],
    by simp⟩
  · simp [msgsWords]; omega
  · simp [chainWords, List.length_flatMap]; omega

/-- The buffers' layout, entry by entry. -/
theorem aggBufL (m fp p0 : ℕ) (cf cc : E) (cs : List ChildClaims) (h : BatchingHints) :
    bufL (fp + fs fn_idx% «aggregate_claims») (aggSizes m) (aggConts fs cert m fp p0 cf cc cs h) =
      [(fp + fs fn_idx% «aggregate_claims», msgsWords h),
        (axLf (fp + fs fn_idx% «aggregate_claims»), ptrTab m cf),
        (axLc m (fp + fs fn_idx% «aggregate_claims»), ptrTab m cc),
        (axAbs m (fp + fs fn_idx% «aggregate_claims»), absWords fs cert m (aggQ0 cert fp) p0 cs),
        (axCh m (fp + fs fn_idx% «aggregate_claims»), chainWords m cs h),
        (axPt m (fp + fs fn_idx% «aggregate_claims»), (aggRun cs h).1.1),
        (axPt1 m (fp + fs fn_idx% «aggregate_claims»), (aggRun cs h).1.1.map (1 + ·)),
        (axW m (fp + fs fn_idx% «aggregate_claims»), (List.range (m + 1)).map (bcWeightAt cs h))] := rfl

theorem reads_of_memL {rd : Reader} {L : Layout} (h : MemL rd L) {b : ℕ} {xs : List E}
    (hq : (b, xs) ∈ L) : ReadsAt rd (gen ^ b) xs := by
  rw [gen_pow_eq_ofK]; exact h (b, xs) hq

theorem readsAt_rows {rd : Reader} {p : E} {n w : ℕ} {f : ℕ → List E}
    (hw : ∀ c, (f c).length = w) (h : ReadsAt rd p ((List.range n).flatMap f)) :
    ∀ c < n, ReadsAt rd (p * gen ^ (w * c)) (f c) := by
  intro c hc
  have := Main.readsAt_flatMap_of (List.range n) (fun c _ => hw c) h c (by simpa using hc)
  simpa using this

theorem loadAt_map {rd : Reader} {p : E} {n : ℕ} {f : ℕ → E}
    (h : ReadsAt rd p ((List.range n).map f)) : ∀ c < n, LoadHolds rd (p * gen ^ c) 0 (f c) := by
  intro c hc
  have := h c (by simpa using hc)
  simp only [List.getElem_map, List.getElem_range] at this
  rw [loadHolds_mul_gen_pow, Nat.add_zero]
  exact this

/-- **`AggMem` off a memory holding `aggregate_claims`' buffers, its two runs, its absorbing loop's last
run and the claim at `dst`.** -/
theorem aggMem_of_memL {rd : Reader} {m fp p0 : ℕ} {cf cc dst : E} {cs : List ChildClaims}
    {h : BatchingHints}
    (hm : MemL rd (bufL (fp + fs fn_idx% «aggregate_claims») (aggSizes m) (aggConts fs cert m fp p0 cf cc cs h)))
    (h0 : ReadsAt rd (gen ^ aggQ0 cert fp) (cellsList (aggRow cs 0).state))
    (hN : ReadsAt rd (gen ^ aggQN cert fp) (cellsList (aggN cs h.lambdaGrindNonce)))
    (hl : ReadsAt rd (gen ^ rowRun fs cert (aggQ0 cert fp) p0 m) (cellsList (aggRow cs m).state))
    (hdst : ReadsAt rd dst (aggOut cs h).toWords) :
    AggMem rd m (fp + fs fn_idx% «aggregate_claims») dst cs h
      (fun c => gen ^ rowRun fs cert (aggQ0 cert fp) p0 c) (gen ^ aggQN cert fp) := by
  have M : ∀ {b : ℕ} {xs : List E}, (b, xs) ∈ bufL (fp + fs fn_idx% «aggregate_claims») (aggSizes m)
      (aggConts fs cert m fp p0 cf cc cs h) → ReadsAt rd (gen ^ b) xs := fun hq => reads_of_memL hm hq
  rw [aggBufL] at M
  have m0 := @List.mem_cons_self
  have mc := @List.mem_cons_of_mem
  have hrow : ∀ c ≤ m, ReadsAt rd (gen ^ axAbs m (fp + fs fn_idx% «aggregate_claims») * gen ^ (9 * c))
      (rowWords (rowRun fs cert (aggQ0 cert fp) p0 c) (aggRow cs c)) := fun c hc =>
    readsAt_rows (f := fun c => rowWords (rowRun fs cert (aggQ0 cert fp) p0 c) (aggRow cs c))
      (fun _ => by simp [rowWords, rateOf]) (M (mc _ (mc _ (mc _ (m0 ..))))) c (by omega)
  refine ⟨M (m0 ..), fun c hc => ?_, by simpa [rowRun] using h0, hl, hN, fun c hc => ?_,
    M (mc _ (mc _ (mc _ (mc _ (mc _ (m0 ..)))))), M (mc _ (mc _ (mc _ (mc _ (mc _ (mc _ (m0 ..))))))),
    fun c hc => loadAt_map (M (mc _ (mc _ (mc _ (mc _ (mc _ (mc _ (mc _ (m0 ..))))))))) c (by omega), hdst⟩
  · have r := hrow c hc
    simp only [rowWords] at r
    rw [gen_pow_eq_ofK (rowRun _ _ _ _ _)]
    exact ⟨(r 0 (by simp)), readsAt_tail r⟩
  · exact readsAt_rows (f := fun c => [lamA cs h ^ (2 * c), bcClaimAt cs h c]) (fun _ => rfl)
      (M (mc _ (mc _ (mc _ (mc _ (m0 ..)))))) c (by omega)

theorem limb0_genPow (b k : ℕ) : (gen ^ b).limb 0 * addressOfIndex k = addressOfIndex (b + k) := by
  rw [gen_pow_eq_ofK, Main.addr_ofK]

/-- A layout within another: its memory and its region. -/
theorem memL_sub {rd : Reader} {L L' : Layout} (h : MemL rd L') (hs : ∀ q ∈ L, q ∈ L') : MemL rd L :=
  fun q hq => h q (hs q hq)

theorem regionL_sub {L L' : Layout} (hs : ∀ q ∈ L, q ∈ L') {i : ℕ} (h : RegionL L i) : RegionL L' i := by
  obtain ⟨q, hq, h1, h2⟩ := h
  exact ⟨q, hs q hq, h1, h2⟩

/-! ## The callees, placed -/

/-- `aggregate_claims`' callees that place nothing. -/
def aggPureSet : List FnId := [fn_idx% «aggregate_claims_loop1», fn_idx% «aggregate_claims_loop2»]

/-- Every member's body places nothing and calls members only. -/
noncomputable def aggPureOk : Bool :=
  aggPureSet.all fun g => match coreProgram.find? g with
    | some fn => Stmt.pureList aggPureSet fn.body
    | none => true

theorem aggPure_ok : aggPureOk = true := by decide +kernel

theorem aggPure : coreProgram.PureIn aggPureSet := by
  intro g hg fn hf
  have h := List.all_eq_true.mp aggPure_ok g hg
  rw [hf] at h
  exact h

/-- A loop's static bound at `g^m`, `1 ≤ m`. -/
theorem loopTotal {SK : FnId → ℕ} {g : FnId} (hT : TotalLeOn coreProgram fs g LoopPre
      (fun a => logG (a.getD 1 0) * iterK fs SK g + fs g)) {m : ℕ} (hm1 : 1 ≤ m) (hm : m < 2 ^ 64 - 1)
    (rest rets : List E) : ∀ (rd : Reader) (t : Tree), t.name = g →
      t.Valid coreProgram rd ((1 : E) :: gen ^ m :: rest) rets → t.BufsOk coreProgram →
      t.total fs ≤ m * iterK fs SK g + fs g := fun rd t hn hv hb => by
  have := hT rd t _ rets hn (loopPre_gen (by omega) hm rest) hv hb
  simp only [List.getD_cons_succ, List.getD_cons_zero] at this
  rwa [logG_gen_pow hm] at this

/-- A child's claims from the caller's words: their points and values at `cf·g^(24c)`, `cc·g^(24c)`. -/
theorem kid_claims {rd : Reader} {cs : List ChildClaims} {cpi cf cc : E}
    (hcw : ∀ c (hc : c < cs.length), ChildWordsAt rd cpi cf cc c cs[c]) (c : ℕ) (hc : c < cs.length) :
    ReadsAt rd (cf * gen ^ (24 * c)) (cs[c].freshClaim.bytecodePoint ++ [cs[c].freshClaim.bytecodeValue]) ∧
    ReadsAt rd (cc * gen ^ (24 * c)) (cs[c].carriedClaim.bytecodePoint ++ [cs[c].carriedClaim.bytecodeValue]) ∧
    cs[c].freshClaim.bytecodePoint.length = 23 ∧ cs[c].carriedClaim.bytecodePoint.length = 23 :=
  ⟨(hcw c hc).2.2.2.2.1, (hcw c hc).2.2.2.2.2, (hcw c hc).1, (hcw c hc).2.1⟩

/-- The words `aggregate_claims_loop1` reads, the buffers from `b0`. -/
def l1Lin (m b0 : ℕ) (cf cc : E) (cs : List ChildClaims) (h : BatchingHints) (Lc : Layout) : Layout :=
  (axCh m b0, chainWords m cs h) :: (axLf b0, ptrTab m cf) :: (axLc m b0, ptrTab m cc) :: Lc

/-- **`aggregate_claims_loop1`, placed**: it places nothing. -/
theorem l26_completeAtDem {SK : FnId → ℕ} (κ : ℕ) (h26 : TotalLeOn coreProgram fs fn_idx% «aggregate_claims_loop1» LoopPre
      (fun a => logG (a.getD 1 0) * iterK fs SK fn_idx% «aggregate_claims_loop1» + fs fn_idx% «aggregate_claims_loop1»))
    {m : ℕ} (hm1 : 1 ≤ m) (hm : m < 2 ^ 64 - 1) {cs : List ChildClaims} (hcl : cs.length = m) (h : BatchingHints)
    {cpi cf cc : E} {Lc : Layout} (hcw : ∀ rd, MemL rd Lc → ∀ c (hc : c < cs.length), ChildWordsAt rd cpi cf cc c cs[c])
    (b0 : ℕ) :
    CompleteAtDem fs cert κ fn_idx% «aggregate_claims_loop1» (fun _ => l1Lin m b0 cf cc cs h Lc)
      [1, gen ^ m, gen ^ axCh m b0, gen ^ axLf b0, gen ^ axLc m b0, lamA cs h * lamA cs h, lamA cs h]
      (fun _ rets Lout Ldem => Returns [] rets Lout ∧ Ldem = []) (fun _ _ => True)
      (m * iterK fs SK fn_idx% «aggregate_claims_loop1» + fs fn_idx% «aggregate_claims_loop1») := by
  refine CompleteAtDem.ofFBT (Out := fun _ => Returns []) fun fp => ?_
  refine (completeAt_of_rel_pureBat aggPure (by simp [aggPureSet]) (fun rd hL => ?_) κ
    (loopTotal h26 hm1 hm _ _)).toDTB fp
  have hC := reads_of_memL hL (List.mem_cons_self ..)
  have hF := reads_of_memL hL (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have hR := reads_of_memL hL (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  have K := kid_claims (hcw rd (memL_sub hL fun q hq => by simp [l1Lin, hq]))
  refine l26_complete (pf := fun c => cf * gen ^ (24 * c)) (pc := fun c => cc * gen ^ (24 * c))
    (fv := fun c => (cs.map fun cc => cc.freshClaim.bytecodeValue).getD c 0)
    (cv := fun c => (cs.map fun cc => cc.carriedClaim.bytecodeValue).getD c 0)
    (P := fun c => lamA cs h ^ (2 * c)) (A := bcClaimAt cs h) (by omega) (loadAt_map hF) (loadAt_map hR)
    (fun c hc => ?_) (fun c hc => ?_)
    (fun c hc => readsAt_rows (w := 2) (f := fun c => [lamA cs h ^ (2 * c), bcClaimAt cs h c]) (fun _ => rfl) hC c
      (by omega))
    (fun c _ => by rw [show 2 * (c + 1) = 2 * c + 2 by ring, pow_add, pow_two])
    (fun c hc => by rw [bcClaimAt_succ (by omega), getD_map0 _ (by omega), getD_map0 _ (by omega)])
  · obtain ⟨hf, -, hl, -⟩ := K c (by omega)
    have := readsAt_load hf (k := 23) (by simp [hl])
    rwa [List.getD_append_right _ _ _ _ (by rw [hl]), hl, Nat.sub_self, List.getD_cons_zero,
      ← getD_map0 (fun cc : ChildClaims => cc.freshClaim.bytecodeValue) (by omega)] at this
  · obtain ⟨-, hf, -, hl⟩ := K c (by omega)
    have := readsAt_load hf (k := 23) (by simp [hl])
    rwa [List.getD_append_right _ _ _ _ (by rw [hl]), hl, Nat.sub_self, List.getD_cons_zero,
      ← getD_map0 (fun cc : ChildClaims => cc.carriedClaim.bytecodeValue) (by omega)] at this

/-- The words `aggregate_claims_loop2` reads, the buffers from `b0`. -/
def l2Lin (m b0 : ℕ) (cf cc : E) (cs : List ChildClaims) (h : BatchingHints) (Lc : Layout) : Layout :=
  (axPt1 m b0, (aggRun cs h).1.1.map (1 + ·)) :: (axCh m b0, chainWords m cs h) ::
    (axW m b0, (List.range (m + 1)).map (bcWeightAt cs h)) :: (axLf b0, ptrTab m cf) :: (axLc m b0, ptrTab m cc) :: Lc

/-- **`aggregate_claims_loop2`, placed**: it places nothing. -/
theorem l27_completeAtDem {SK : FnId → ℕ} (κ : ℕ) (h27 : TotalLeOn coreProgram fs fn_idx% «aggregate_claims_loop2» LoopPre
      (fun a => logG (a.getD 1 0) * iterK fs SK fn_idx% «aggregate_claims_loop2» + fs fn_idx% «aggregate_claims_loop2»))
    {m : ℕ} (hm1 : 1 ≤ m) (hm : m < 2 ^ 64 - 1) {cs : List ChildClaims} (hcl : cs.length = m) {h : BatchingHints}
    (hrl : h.sumcheckMessages.length = 23)
    {cpi cf cc : E} {Lc : Layout} (hcw : ∀ rd, MemL rd Lc → ∀ c (hc : c < cs.length), ChildWordsAt rd cpi cf cc c cs[c])
    (b0 : ℕ) :
    CompleteAtDem fs cert κ fn_idx% «aggregate_claims_loop2» (fun _ => l2Lin m b0 cf cc cs h Lc)
      [1, gen ^ m, gen ^ axLf b0, gen ^ axLc m b0, gen ^ axPt1 m b0, gen ^ axCh m b0, gen ^ axW m b0, lamA cs h]
      (fun _ rets Lout Ldem => Returns [] rets Lout ∧ Ldem = []) (fun _ _ => True)
      (m * iterK fs SK fn_idx% «aggregate_claims_loop2» + fs fn_idx% «aggregate_claims_loop2») := by
  refine CompleteAtDem.ofFBT (Out := fun _ => Returns []) fun fp => ?_
  refine (completeAt_of_rel_pureBat aggPure (by simp [aggPureSet]) (fun rd hL => ?_) κ
    (loopTotal h27 hm1 hm _ _)).toDTB fp
  have m0 := @List.mem_cons_self
  have mc := @List.mem_cons_of_mem
  have hP1 := reads_of_memL hL (m0 ..)
  have hC := reads_of_memL hL (mc _ (m0 ..))
  have hW := reads_of_memL hL (mc _ (mc _ (m0 ..)))
  have hF := reads_of_memL hL (mc _ (mc _ (mc _ (m0 ..))))
  have hR := reads_of_memL hL (mc _ (mc _ (mc _ (mc _ (m0 ..)))))
  have K := kid_claims (hcw rd (memL_sub hL fun q hq => by simp [l2Lin, hq]))
  have hrs : (aggRun cs h).1.1.length = 23 := by rw [aggRun, bsRun_len, hrl]
  refine l27_complete (pf := fun c => cf * gen ^ (24 * c)) (pc := fun c => cc * gen ^ (24 * c))
    (fp := fun c => (cs.map fun cc => cc.freshClaim.bytecodePoint).getD c [])
    (cp := fun c => (cs.map fun cc => cc.carriedClaim.bytecodePoint).getD c [])
    (P := fun c => lamA cs h ^ (2 * c)) (W := bcWeightAt cs h) (by omega) hP1 (by simp [hrs])
    (loadAt_map hF) (loadAt_map hR) (fun c hc => ?_) (fun c hc => ?_)
    (fun c hc => readsAt_load (readsAt_rows (f := fun c => [lamA cs h ^ (2 * c), bcClaimAt cs h c]) (fun _ => rfl)
      hC c (by omega)) (k := 0) (by simp)) (fun c hc => loadAt_map hW c (by omega)) (fun c hc => ?_)
  · obtain ⟨hf, -, hl, -⟩ := K c (by omega)
    rw [getD_mapL _ (by omega)]
    exact ⟨hl, readsAt_prefix hf⟩
  · obtain ⟨-, hf, -, hl⟩ := K c (by omega)
    rw [getD_mapL _ (by omega)]
    exact ⟨hl, readsAt_prefix hf⟩
  · obtain ⟨-, -, hfl, hcl'⟩ := K c (by omega)
    rw [bcWeightAt_succ (by omega), getD_mapL _ (by omega), getD_mapL _ (by omega),
      eqProd_eq (by rw [hfl, hrs]) (List.ne_nil_of_length_pos (by rw [hfl]; omega)),
      eqProd_eq (by rw [hcl', hrs]) (List.ne_nil_of_length_pos (by rw [hcl']; omega))]

/-- The words `batch_sumcheck__L23` reads: the nonce's permutation's run at `qN`, the rounds after the
nonce from `b0 + 1`, the point at `pt`. -/
def bsLin (qN b0 pt : ℕ) (cs : List ChildClaims) (h : BatchingHints) : Layout :=
  [(qN, cellsList (aggN cs h.lambdaGrindNonce)), (b0 + 1, h.sumcheckMessages.flatMap fun g => [g.1, g.2]),
    (pt, (aggRun cs h).1.1)]

/-- `batch_sumcheck__L23`'s body: a straight leaf returning the address of its one frame run. -/
theorem bs_runLeaf : Functions.RunLeafOk fn_idx% «batch_sumcheck__L23» [(0, 13), (1, 46), (3, 23)] 613 593 614 0 13 :=
  runLeafOk_of (coreProgram_find?_at (j := idx% «batch_sumcheck__L23») rfl) (by decide +kernel)

/-- **`batch_sumcheck__L23`, placed**: from the nonce's permutation's run, returning its own run of its
last state and `bsRun`'s claim. -/
theorem bs_completeAtDem {SB : FnId → ℕ} (hrf : LeanVM.Guest.Lift.RunsFit fs cert) (κ : ℕ)
    (hbs : fs fn_idx% «batch_sumcheck__L23» ≤ SB fn_idx% «batch_sumcheck__L23») {m : ℕ}
    {cs : List ChildClaims} (hcl : cs.length = m) {h : BatchingHints} (hrl : h.sumcheckMessages.length = 23)
    (qN b0 pt : ℕ) (tabs : E) :
    CompleteAtDem fs cert κ fn_idx% «batch_sumcheck__L23» (fun _ => bsLin qN b0 pt cs h)
      [gen ^ qN, gen ^ b0 * gen, bcClaimAt cs h m, gen ^ pt, tabs]
      (fun _ rets Lout Ldem => RunOut (aggRun cs h).2.state [] [(aggRun cs h).1.2] rets Lout ∧ Ldem = [])
      (fun _ _ => True) (SB fn_idx% «batch_sumcheck__L23») := by
  refine CompleteAtDem.ofFBT (Out := fun _ => RunOut (aggRun cs h).2.state [] [(aggRun cs h).1.2]) fun fp => ?_
  have hg : gen ^ b0 * gen = gen ^ (b0 + 1) := (pow_succ gen b0).symm
  refine (completeAtDTB_of_runLeafOk bs_runLeaf κ hbs (fun q hq t ht => ?_) hrf fun fp' => ?_) fp
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨qN + t, by simp only [List.getD_cons_zero]; rw [limb0_genPow],
        ⟨_, List.mem_cons_self .., by simp, by simp [cellsList]; omega⟩⟩
    · refine ⟨b0 + 1 + t, by simp only [List.getD_cons_succ, List.getD_cons_zero]; rw [hg, limb0_genPow], _,
        List.mem_cons_of_mem _ (List.mem_cons_self ..), by simp, ?_⟩
      simp [List.length_flatMap, hrl]; omega
    · have hrs : (aggRun cs h).1.1.length = 23 := by rw [aggRun, bsRun_len, hrl]
      exact ⟨pt + t, by simp only [List.getD_cons_succ, List.getD_cons_zero]; rw [limb0_genPow],
        ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)), Nat.le_add_right _ _,
          by dsimp only; rw [hrs]; omega⟩⟩
  · refine ⟨[ofK (addressOfIndex (fp' + cert _ (.n 593))), (aggRun cs h).1.2], cellsList (aggRun cs h).2.state,
      ⟨_, rfl, rfl⟩, by simp [cellsList], rfl, fun rd _ hL => ?_⟩
    have hN := reads_of_memL hL (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have hM := reads_of_memL hL (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    have hP := reads_of_memL hL (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_self ..))))
    have hT := reads_of_memL hL (List.mem_cons_self ..)
    rw [← gen_pow_eq_ofK, bcClaimAt_last hcl, hg]
    exact bs_complete hrl (ptrAt_of_reads hN) hM hP (stateAt_of_readsCells hT)

/-! ## The path -/

/-- `aggregate_claims`' body but its `ret`. -/
noncomputable def aggP : List Stmt := (fn% «aggregate_claims»).body.dropLast

theorem agg_last : (fn% «aggregate_claims»).body.getLast? = some (.ret []) := by kernel_rfl

theorem agg_shape : (fn% «aggregate_claims»).body = aggP ++ [.ret []] := by
  have h := agg_last
  rw [List.getLast?_eq_some_iff] at h
  obtain ⟨l, hl⟩ := h
  rw [aggP, hl, List.dropLast_concat]

theorem aggP_straight : aggP.all Stmt.straight = true := by decide +kernel

theorem aggP_flat : aggP.all Core.Stmt.flat = true := by decide +kernel

theorem aggP_noLoadIte : aggP.all Functions.noLoadIte = true := by decide +kernel

theorem aggP_allocs : aggP.filterMap Stmt.allocSz = [(pv 0, .inl 47), (pv 2, .inr (prm 0)), (pv 3, .inr (prm 0)),
    (pv 5, .inr (pv 4)), (pv 26, .inr (pv 25)), (pv 31, .inl 23), (pv 35, .inl 23), (pv 37, .inr (pv 36))] := by
  decide +kernel

/-- A run of thirteen values from `a`. -/
def run13 (a : ℕ) : List V := .n a :: (List.range 12).map fun k => .n (a + 1 + k)

/-- The seed's and the nonce's permutation's runs. -/
theorem run13_get (a k : ℕ) (hk : k < (run13 a).length) : (run13 a)[k] = .n (a + k) := by
  rcases k with _ | k
  · rfl
  · simp only [run13, List.getElem_cons_succ, List.getElem_map, List.getElem_range]
    congr 1
    omega

theorem aggP_addrs : aggP.filterMap Stmt.addrS = [(pv 42, .n 17), (pv 11, .n 88)] := by decide +kernel

theorem agg_run17 : Atom.frameAddr (pv 42) (run13 17) ∈ LeanVM.Guest.Lift.blockAtoms (fn% «aggregate_claims»).body := by
  decide +kernel

theorem agg_run88 : Atom.frameAddr (pv 11) (run13 88) ∈ LeanVM.Guest.Lift.blockAtoms (fn% «aggregate_claims»).body := by
  decide +kernel

theorem aggP_run17 : aggP[28]? = some (.atom (.frameAddr (pv 42) (run13 17))) := by kernel_rfl

theorem aggP_run88 : aggP[136]? = some (.atom (.frameAddr (pv 11) (run13 88))) := by kernel_rfl

theorem aggQ0_eq (cert : FnId → V → ℕ) (fp : ℕ) : aggQ0 cert fp = fp + cert fn_idx% «aggregate_claims» (.n 17) := rfl

theorem aggQN_eq (cert : FnId → V → ℕ) (fp : ℕ) : aggQN cert fp = fp + cert fn_idx% «aggregate_claims» (.n 88) := rfl

theorem aggP_calls : aggP.filterMap Stmt.callS =
    [(some (pv 6), fn_idx% «aggregate_claims_loop0», [pv 7, prm 0, pv 5, prm 2, pv 2, prm 3, pv 3, prm 1], []),
      (some (pv 27), fn_idx% «aggregate_claims_loop1», [pv 28, prm 0, pv 26, pv 2, pv 3, pv 24, pv 9], []),
      (none, fn_idx% «batch_sumcheck__L23», [pv 11, pv 32, pv 30, pv 31, prm 5], [pv 33, pv 34]),
      (some (pv 38), fn_idx% «aggregate_claims_loop2», [pv 39, prm 0, pv 2, pv 3, pv 35, pv 26, pv 37, pv 9], [])] := by
  decide +kernel

/-- The loads `aggregate_claims` may make: the first and last absorbing rows, the last row's run's
capacity, the nonce, the grind's table reads, the first and last records, the point and the point plus
one, the first and last weights, the claim at `defer_stmt`. -/
noncomputable def aggLoadPtrs : List (V × ℕ × ℕ) :=
  [(pv 5, 0, 9), (pv 8, 0, 9), (pv 43, 8, 13), (pv 0, 0, 1), (pv 18, 0, 1), (pv 19, 0, 1), (pv 20, 0, 1),
    (pv 21, 0, 1), (pv 22, 0, 1), (pv 23, 0, 1), (pv 26, 0, 2), (pv 29, 1, 2), (pv 31, 0, 23), (pv 35, 0, 23),
    (pv 37, 0, 1), (pv 40, 0, 1), (prm 4, 0, 24)]

/-- A load's pointer and offset are among `aggLoadPtrs`' (pointer, first offset, bound). -/
noncomputable def aggLoadOk (q : V × ℕ) : Bool :=
  aggLoadPtrs.any fun e => q.1 == e.1 && decide (e.2.1 ≤ q.2) && decide (q.2 < e.2.2)

theorem aggP_loads : (aggP.filterMap Stmt.loadS).all aggLoadOk = true := by decide +kernel

theorem agg_loop : coreProgram.loop fn_idx% «aggregate_claims» = false := by
  rw [Program.loop_of_find? find_aggregate_claims]; decide +kernel

theorem dispOk_straight (σ : Val) {s : Stmt} (h : Stmt.straight s = true) : DispOk σ s := by
  cases s <;> trivial

theorem callSF_straight (σ : Val) : ∀ {pre : List Stmt}, pre.all Stmt.straight = true →
    pre.filterMap (Stmt.callSF σ) = pre.filterMap Main.Stmt.callS
  | [], _ => rfl
  | s :: pre, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    rw [List.filterMap_cons, List.filterMap_cons, callSF_straight σ h.2]
    have h1 := h.1
    cases s <;> first | rfl | simp [Stmt.straight] at h1

/-! ## The node -/

/-- `aggregate_claims`' callees' bounds, in call order. -/
def aggBs (fs SB SK : FnId → ℕ) (m : ℕ) : List ℕ :=
  [m * fs fn_idx% «aggregate_claims_loop0» + fs (tailKey fn_idx% «aggregate_claims_loop0»),
    m * iterK fs SK fn_idx% «aggregate_claims_loop1» + fs fn_idx% «aggregate_claims_loop1»,
    SB fn_idx% «batch_sumcheck__L23»,
    m * iterK fs SK fn_idx% «aggregate_claims_loop2» + fs fn_idx% «aggregate_claims_loop2»]

/-- `aggregate_claims`' callees' words. -/
def aggKB (fs SB SK : FnId → ℕ) (m : ℕ) : ℕ :=
  (m * fs fn_idx% «aggregate_claims_loop0» + fs (tailKey fn_idx% «aggregate_claims_loop0»)) +
    ((m * iterK fs SK fn_idx% «aggregate_claims_loop1» + fs fn_idx% «aggregate_claims_loop1») +
    (SB fn_idx% «batch_sumcheck__L23» +
    ((m * iterK fs SK fn_idx% «aggregate_claims_loop2» + fs fn_idx% «aggregate_claims_loop2») + 0)))

/-- **`aggregate_claims`' words bound** on `m` children: its frame, its `HeapBuf`s, its callees'. -/
def aggB (fs : FnId → ℕ) (SB SK : FnId → ℕ) (m : ℕ) : ℕ :=
  fs fn_idx% «aggregate_claims» + (aggSizes m).sum + aggKB fs SB SK m

/-- The grind's windows at the proof of work's word `pv 10`: the five `11`-bit windows from bit `2`,
the top window's `7` bits. -/
def AggWins (σ : Val) : Prop :=
  (∀ i < 5, σ (pv (12 + i)) = gen ^ (gcV 2 (σ (pv 10)) (5 - i) % 2 ^ 11)) ∧ σ (pv 17) = gen ^ gcV 2 (σ (pv 10)) 0

/-- What the honest node's valuation holds: the children's count, the hinted value, the grind's
windows. -/
def AggQ (m : ℕ) (h : BatchingHints) (σ : Val) : Prop :=
  σ (prm 0) = gen ^ m ∧ σ (pv 1) = h.finalBytecodeValue ∧ AggWins σ

/-- `AggQ`, and a pointer at the batching's hints on the memory `rd`. -/
def AggQR (m : ℕ) (h : BatchingHints) (rd : Reader) (σ : Val) : Prop :=
  AggQ m h σ ∧ ReadsAt rd (σ (pv 0)) (msgsWords h)

/-- No predicate on `aggregate_claims`' callees' trees. -/
def aggTs : List (Tree → Prop) := [fun _ => True, fun _ => True, fun _ => True, fun _ => True]

/-- **`aggregate_claims`' honest shape** on `m` children. -/
def aggHonest (m : ℕ) (h : BatchingHints) : Tree → Prop :=
  NodeHonest coreProgram fn_idx% «aggregate_claims» (AggQ m h) (flatCalls aggP) (fun _ ↦ aggSizes m) aggTs

/-! ## Exactness -/

/-- The grind's two `windows` hints, of the proof of work's word. -/
noncomputable def aggSites : List Atom :=
  [.hint (.windowsExp (pv 10) 2 11 5 (.stack [pv 12, pv 13, pv 14, pv 15, pv 16])),
    .hint (.windowsExp (pv 10) 57 7 1 (.stack [pv 17]))]

/-- `aggregate_claims`' computed hints are pinned by the next atom, but `aggSites`. -/
theorem agg_pinned : Stmt.blockNextOk (fun a => isComputed a && !decide (a ∈ aggSites)) pinsInverse
    (fn% «aggregate_claims»).body = true := by
  decide +kernel

/-- **The grind's windows are exact** at a valuation holding them (`AggWins`). -/
theorem aggSites_exact {rd : Reader} {σ : Val} (hw : AggWins σ) : ∀ a ∈ aggSites, a.Exact rd σ := by
  have hsum : 2 + 11 * gcW 2 + gcTop 2 = 64 := by rw [gcW_two, gcTop_two]
  intro a ha
  simp only [aggSites, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl
  · have e : ∀ i < 5, σ (pv (12 + i)) = ofK (Common.Parameters.addressOfIndex
        ((LeanVM.Prover.Exec.wordNat (σ (pv 10)) >>> (2 + i * 11)) % 2 ^ 11)) := fun i hi => by
      rw [hw.1 i hi, wordNat_window _ (by omega), gen_pow_eq_ofK, gcV, gcW_two,
        show 5 - (5 - i) = i by omega, Nat.mul_comm 11 i]
    show [σ (pv 12), σ (pv 13), σ (pv 14), σ (pv 15), σ (pv 16)] = _
    rw [e 0 (by omega), e 1 (by omega), e 2 (by omega), e 3 (by omega), e 4 (by omega)]
    rfl
  · show [σ (pv 17)] = [ofK (Common.Parameters.addressOfIndex
      ((LeanVM.Prover.Exec.wordNat (σ (pv 10)) >>> (57 + 0 * 7)) % 2 ^ 7))]
    have hlt := gcV_zero_lt hsum (σ (pv 10))
    rw [gcTop_two] at hlt
    rw [hw.2, gen_pow_eq_ofK, wordNat_window _ (by omega), ← Nat.mod_eq_of_lt hlt]
    rfl

/-- `aggregate_claims`' callees pass `exactFree`. -/
theorem agg_callees_free : ∀ g ∈ Stmt.blockCallees (fn% «aggregate_claims»).body, ExactFreeG g := by
  have hall : (Stmt.blockCallees (fn% «aggregate_claims»).body).all
      (fun g => exactCallee idx% «aggregate_claims» g) = true := by
    decide +kernel
  exact fun g hg => exactFreeG_of_callee (List.all_eq_true.mp hall g hg)

/-- **A valid tree of `aggregate_claims`' honest shape is exact**, every node. -/
theorem aggHonest_exact {m : ℕ} {h : BatchingHints} {rd : Reader} {t : Tree}
    {args rets : List E} (ht : aggHonest m h t) (hv : t.Valid coreProgram rd args rets) :
    t.Every (ExactAt coreProgram rd) := by
  obtain ⟨σ, ks, rfl, hQ, -⟩ := ht
  obtain ⟨fn, hf, -, es, vs, hw, -, hes, hk⟩ := hv
  rw [find_aggregate_claims, Option.some.injEq] at hf
  subst hf
  rw [Tree.every_node]
  refine ⟨exactAt_of_walk find_aggregate_claims hw (exact_of_sites agg_pinned hw hes fun a ha _ =>
    aggSites_exact hQ.2.2 a ha), ?_⟩
  refine Tree.EveryKids.mono (fun f σ h => h rd)
    (everyKids_of_everyIn (coreProgram_exactIn rd) ks σ (calls es) hk fun c hc => ?_)
  exact agg_callees_free c.f (walk_callees (σ := σ) _ (by rw [hw]; exact hc))

/-! ## Complete, placed -/

/-- `aggregate_claims`' frame runs, framed at `fp`: the seed's and the nonce's permutation's. -/
def aggLfr (cert : FnId → V → ℕ) (fp : ℕ) (cs : List ChildClaims) (h : BatchingHints) : Layout :=
  [(aggQ0 cert fp, cellsList (aggRow cs 0).state), (aggQN cert fp, cellsList (aggN cs h.lambdaGrindNonce))]

/-- `aggregate_claims`' callees, framed at `fp`, the caller's words `Lc`. -/
def aggKids (fs : FnId → ℕ) (cert : FnId → V → ℕ) (m fp : ℕ) (cpi cf cc tabs : E) (cs : List ChildClaims)
    (h : BatchingHints) (Lc : Layout) : List KidDem :=
  [⟨fn_idx% «aggregate_claims_loop0», true,
      fun _ => [1, gen ^ m, gen ^ axAbs m (fp + fs fn_idx% «aggregate_claims»), cf,
        gen ^ axLf (fp + fs fn_idx% «aggregate_claims»), cc, gen ^ axLc m (fp + fs fn_idx% «aggregate_claims»), cpi],
      fun ps => l0Lin fs cert m (axAbs m (fp + fs fn_idx% «aggregate_claims»)) (axLf (fp + fs fn_idx% «aggregate_claims»))
        (axLc m (fp + fs fn_idx% «aggregate_claims»)) (aggQ0 cert fp) cf cc cs Lc (ps.getLast?.getD 0),
      fun ps rets Lout Ldem => rets = [] ∧ Ldem = [] ∧
        Lout = [(rowRun fs cert (aggQ0 cert fp) (ps.getLast?.getD 0) m, cellsList (aggRow cs m).state)]⟩,
    ⟨fn_idx% «aggregate_claims_loop1», true,
      fun _ => [1, gen ^ m, gen ^ axCh m (fp + fs fn_idx% «aggregate_claims»), gen ^ axLf (fp + fs fn_idx% «aggregate_claims»),
        gen ^ axLc m (fp + fs fn_idx% «aggregate_claims»), lamA cs h * lamA cs h, lamA cs h],
      fun _ => l1Lin m (fp + fs fn_idx% «aggregate_claims») cf cc cs h Lc,
      fun _ rets Lout Ldem => Returns [] rets Lout ∧ Ldem = []⟩,
    ⟨fn_idx% «batch_sumcheck__L23», true,
      fun _ => [gen ^ aggQN cert fp, gen ^ (fp + fs fn_idx% «aggregate_claims») * gen, bcClaimAt cs h m,
        gen ^ axPt m (fp + fs fn_idx% «aggregate_claims»), tabs],
      fun _ => bsLin (aggQN cert fp) (fp + fs fn_idx% «aggregate_claims») (axPt m (fp + fs fn_idx% «aggregate_claims»)) cs h,
      fun _ rets Lout Ldem => RunOut (aggRun cs h).2.state [] [(aggRun cs h).1.2] rets Lout ∧ Ldem = []⟩,
    ⟨fn_idx% «aggregate_claims_loop2», true,
      fun _ => [1, gen ^ m, gen ^ axLf (fp + fs fn_idx% «aggregate_claims»), gen ^ axLc m (fp + fs fn_idx% «aggregate_claims»),
        gen ^ axPt1 m (fp + fs fn_idx% «aggregate_claims»), gen ^ axCh m (fp + fs fn_idx% «aggregate_claims»),
        gen ^ axW m (fp + fs fn_idx% «aggregate_claims»), lamA cs h],
      fun _ => l2Lin m (fp + fs fn_idx% «aggregate_claims») cf cc cs h Lc,
      fun _ rets Lout Ldem => Returns [] rets Lout ∧ Ldem = []⟩]

theorem pin_val {σ : Val} {p : AggPins} (h : aggPinVs.map σ = p.vals) (i : ℕ) (hi : i < 44) :
    σ (pv i) = p.vals.getD i 0 := by
  have hl : i < aggPinVs.length := by simpa [aggPinVs] using hi
  rw [← h, List.getD_eq_getElem _ _ (by simpa using hl), List.getElem_map, pv, List.getD_eq_getElem _ _ hl]

theorem prm_val {σ : Val} {args : List E} (h : (fn% «aggregate_claims»).params.map σ = args) (i : ℕ)
    (hi : i < (fn% «aggregate_claims»).params.length) : σ (prm i) = args.getD i 0 := by
  rw [← h, List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, prm, List.getD_eq_getElem _ _ hi]

theorem agg_params_length : (fn% «aggregate_claims»).params.length = 6 := by decide +kernel

/-- The frame runs fit `aggregate_claims`' frame, one value a cell. -/
theorem aggLfr_fit (hrf : LeanVM.Guest.Lift.RunsFit fs cert) (hri : RunsInj cert) (fp : ℕ) (cs : List ChildClaims)
    (h : BatchingHints) :
    Within (aggLfr cert fp cs h) fp (fs fn_idx% «aggregate_claims») ∧ DisjL (aggLfr cert fp cs h) := by
  have f17 := hrf _ _ find_aggregate_claims (pv 42) (.n 17) ((List.range 12).map fun k => V.n (17 + 1 + k)) agg_run17
  have f88 := hrf _ _ find_aggregate_claims (pv 11) (.n 88) ((List.range 12).map fun k => V.n (88 + 1 + k)) agg_run88
  simp only [List.length_map, List.length_range] at f17 f88
  have hl : ∀ S : KeccakState, (cellsList S).length = 13 := fun _ => rfl
  refine ⟨fun q hq => ?_, ?_⟩
  · simp only [aggLfr, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · refine ⟨by rw [aggQ0_eq]; omega, ?_⟩
      rw [hl, aggQ0_eq]; omega
    · refine ⟨by rw [aggQN_eq]; omega, ?_⟩
      rw [hl, aggQN_eq]; omega
  · simp only [aggLfr, DisjL, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq,
      List.Pairwise.nil, and_true, hl, aggQ0_eq, aggQN_eq, IsEmpty.forall_iff, implies_true]
    have hj := hri _ _ find_aggregate_claims (pv 42) (.n 17) ((List.range 12).map fun k => V.n (17 + 1 + k)) (pv 11) (.n 88) ((List.range 12).map fun k => V.n (88 + 1 + k)) agg_run17 agg_run88
    by_contra hc
    rcases Nat.le_total (cert fn_idx% «aggregate_claims» (.n 17)) (cert fn_idx% «aggregate_claims» (.n 88)) with h1 | h1
    · obtain ⟨k, hk, he⟩ : ∃ k < 13, cert fn_idx% «aggregate_claims» (.n 17) + k = cert fn_idx% «aggregate_claims» (.n 88) + 0 :=
        ⟨cert fn_idx% «aggregate_claims» (.n 88) - cert fn_idx% «aggregate_claims» (.n 17), by omega, by omega⟩
      have := hj k (by simpa using hk) 0 (by simp) he
      have e := (run13_get 17 k (by simp [run13]; omega)).symm.trans (this.trans (run13_get 88 0 (by simp [run13])))
      simp at e
      omega
    · obtain ⟨k, hk, he⟩ : ∃ k < 13, cert fn_idx% «aggregate_claims» (.n 17) + 0 = cert fn_idx% «aggregate_claims» (.n 88) + k :=
        ⟨cert fn_idx% «aggregate_claims» (.n 17) - cert fn_idx% «aggregate_claims» (.n 88), by omega, by omega⟩
      have := hj 0 (by simp) k (by simpa using hk) he
      have e := (run13_get 17 0 (by simp [run13])).symm.trans (this.trans (run13_get 88 k (by simp [run13]; omega)))
      simp at e
      omega

/-- **`aggregate_claims` is complete, placed, by a tree of honest shape popping the batching's hints,
every node exact, within `aggB`**: on `1 ≤ m ≤ 16` children whose words the caller's words `Lin`
hold, the window tables at `tabs`, the hints of an accepting batching, writing the batching's claim,
which `Lin` holds at `g^ds`. -/
theorem aggregate_claims_completeAtTBR (fs : FnId → ℕ) (cert : FnId → V → ℕ) (SB SK : FnId → ℕ)
    (hrf : LeanVM.Guest.Lift.RunsFit fs cert) (hri : RunsInj cert)
    (h26 : TotalLeOn coreProgram fs fn_idx% «aggregate_claims_loop1» LoopPre
      (fun a => logG (a.getD 1 0) * iterK fs SK fn_idx% «aggregate_claims_loop1» + fs
          fn_idx% «aggregate_claims_loop1»))
    (h27 : TotalLeOn coreProgram fs fn_idx% «aggregate_claims_loop2» LoopPre
      (fun a => logG (a.getD 1 0) * iterK fs SK fn_idx% «aggregate_claims_loop2» + fs
          fn_idx% «aggregate_claims_loop2»))
    (hbs : fs fn_idx% «batch_sumcheck__L23» ≤ SB fn_idx% «batch_sumcheck__L23»)
    {m : ℕ} (hm1 : 1 ≤ m) (hm16 : m ≤ 16) {cs : List ChildClaims} (hcl : cs.length = m) {h : BatchingHints}
    {out : BytecodeClaim} (hrl : h.sumcheckMessages.length = 23) (hb : Batch.batchCore cs h = some out)
    {cpi cfresh ccarried tabs : E} {ds : ℕ} {Lin : Layout}
    (hcw : ∀ rd, MemL rd Lin → ∀ c (hc : c < cs.length), ChildWordsAt rd cpi cfresh ccarried c cs[c])
    (htabs : ∀ rd, LowDef 16 rd → MemL rd Lin → WinTabs rd tabs)
    (htR : ∀ e < 2 ^ 11, ∃ i, (tabs * gen ^ e).limb 0 * addressOfIndex 0 = addressOfIndex i ∧ RegionL Lin i)
    (hdst : (ds, out.toWords) ∈ Lin) :
    CompleteAtDTBR fs cert 16 fn_idx% «aggregate_claims» Lin [gen ^ m, cpi, cfresh, ccarried, gen ^ ds, tabs]
      (Returns []) (fun rd t => (aggHonest m h t ∧ t.pops coreProgram rd = Hints.batchPushes h) ∧
        t.Every (ExactAt coreProgram rd)) (aggB fs SB SK m) := by
  obtain ⟨hout, -, -⟩ := batch_out hb
  subst hout
  have hm' : m < 2 ^ 64 - 1 := by omega
  have hne : (1 : E) + gen ^ m ≠ 0 := by
    rw [Ne, e_add_eq_zero_iff, eq_comm, gen_pow_eq_one_iff hm']; omega
  have hrs : (aggRun cs h).1.1.length = 23 := by rw [aggRun, bsRun_len, hrl]
  have hdl : (aggOut cs h).toWords.length = 24 := by
    simp only [aggOut, BytecodeClaim.toWords, List.length_append, hrs, List.length_singleton]
  have hO := completeAt_flatDem (cert := cert) (f := fn_idx% «aggregate_claims») find_aggregate_claims agg_loop 16 (fun _ => Lin)
    [gen ^ m, cpi, cfresh, ccarried, gen ^ ds, tabs] agg_shape aggP_flat aggP_noLoadIte (aggSizes m)
    (fun _ _ => []) (fun fp _ => aggLfr cert fp cs h) (fun fp _ => by simpa using (aggLfr_fit hrf hri fp cs h).1)
    (fun fp _ => by simpa using (aggLfr_fit hrf hri fp cs h).2)
    (fun fp => aggKids fs cert m fp cpi cfresh ccarried tabs cs h Lin) (aggBs fs SB SK m) (aggKB fs SB SK m)
    (fun _ _ => True) (fun fp => ?_) (fun fp => by simp [aggKids, aggBs, aggKB, kidsDBound])
    (fun fp fps _ _ => aggConts fs cert m fp (fps.headD 0) cfresh ccarried cs h) (fun _ _ _ _ => aggConts_fit hrl)
    (fun _ _ _ _ => []) (fun _ _ _ _ => []) (fun _ rets Lout Ldem => Returns [] rets Lout ∧ Ldem = [])
    (fun _ _ rd σ => AggQR m h rd σ) ?_
  · refine CompleteAtDTBR.monoV (CompleteAtDem.toFBT (Out := fun _ => Returns []) hO) le_rfl fun rd t rets hv ht => ?_
    obtain ⟨fp, fps, σ, ks, rfl, hQ, hk⟩ := ht
    have hdo : ∀ s ∈ aggP, DispOk σ s := fun s hs => dispOk_straight σ (List.all_eq_true.mp aggP_straight s hs)
    have hfc : (flatCalls aggP σ).length = 4 := by
      rw [flatCalls, callSF_straight σ aggP_straight, List.length_map, aggP_calls]; rfl
    have ht : aggHonest m h (.node fn_idx% «aggregate_claims» σ (aggSizes m) ks) :=
      ⟨σ, ks, rfl, hQ.1, Functions.calls_of_walk_flat find_aggregate_claims agg_shape aggP_flat hdo,
        by rw [hfc]; rfl, hk⟩
    exact ⟨⟨ht, aggregate_claims_pops hrl hQ.1.2.1 hQ.2 _ _ _ _ hv⟩, aggHonest_exact ht hv⟩
  · -- the callees
    refine ⟨fun _ ps => ?_, fun _ ps => ?_, fun _ ps => ?_, fun _ ps => ?_, trivial⟩
    · simpa only [aggKids, aggBs, List.headD_cons, List.getLast?_concat, Option.getD_some] using
        l25_completeAt hrf 16 (by omega) hm' hcl hcw _ _ _ _
    · exact l26_completeAtDem 16 h26 hm1 hm' hcl h hcw _
    · exact bs_completeAtDem hrf 16 hbs hcl hrl _ _ _ tabs
    · exact l27_completeAtDem 16 h27 hm1 hm' hcl hrl hcw _
  · -- the node
    intro fp fps (outs : List (List E × Layout)) dems hfl hdl _ ho
    obtain ⟨p0, p1, p2, p3, rfl⟩ : ∃ p0 p1 p2 p3, fps = [p0, p1, p2, p3] := by
      match fps, hfl with
      | [p0, p1, p2, p3], _ => exact ⟨_, _, _, _, rfl⟩
    obtain ⟨d0, d1, d2, d3, rfl⟩ : ∃ d0 d1 d2 d3, dems = [d0, d1, d2, d3] := by
      match dems, hdl with
      | [d0, d1, d2, d3], _ => exact ⟨_, _, _, _, rfl⟩
    simp only [aggKids, atAllD, KidDem.at, Bool.cond_true, List.nil_append, List.getLast?_singleton,
      Option.getD_some, List.headD_cons] at ho ⊢
    rcases outs with _ | ⟨⟨r0, L0⟩, _ | ⟨⟨r1, L1⟩, _ | ⟨⟨r2, L2⟩, _ | ⟨⟨r3, L3⟩, _ | ⟨_, _⟩⟩⟩⟩⟩ <;>
      simp only [OutsOk, and_false, and_true, true_implies] at ho
    obtain ⟨⟨rfl, rfl, rfl⟩, ⟨⟨rfl, rfl⟩, rfl⟩, ⟨⟨q, rfl, rfl⟩, rfl⟩, ⟨⟨rfl, rfl⟩, rfl⟩⟩ := ho
    refine ⟨by simp [Returns], fun rd hlow hFr hB hLin _ hTO => ?_⟩
    have m0 := @List.mem_cons_self
    have mc := @List.mem_cons_of_mem
    have hBL := aggBufL (fs := fs) (cert := cert) m fp p0 cfresh ccarried cs h
    have hS0 : ReadsAt rd (gen ^ aggQ0 cert fp) (cellsList (aggRow cs 0).state) := reads_of_memL hFr (m0 ..)
    have hSN : ReadsAt rd (gen ^ aggQN cert fp) (cellsList (aggN cs h.lambdaGrindNonce)) :=
      reads_of_memL hFr (mc _ (m0 ..))
    have hSl : ReadsAt rd (gen ^ rowRun fs cert (aggQ0 cert fp) p0 m) (cellsList (aggRow cs m).state) :=
      reads_of_memL hTO (by simp [takenOuts])
    have hmem := aggMem_of_memL hB hS0 hSN hSl (reads_of_memL hLin hdst)
    have hcw' := hcw rd hLin
    have hp4 : (aggAbs cs).pend.length = 4 := by
      have hrowm : aggRow cs m = aggAbs cs := by rw [aggRow, List.take_of_length_le (by omega)]; rfl
      rw [← hrowm]; exact aggRow_pend hcw' m (by omega)
    have hW := aggW_complete (cpi := cpi) (cf := cfresh) (cc := ccarried) (tf := ofK (addressOfIndex q)) (by omega)
      hcl hrl hb hp4 hmem (gcRc_of_lowDef (by norm_num) hlow) (htabs rd hlow hLin)
    obtain ⟨σ, hp, hpins, hh⟩ := aggW_val ((aggW_iff _ rd _ _ _ _ _ _ _ _).mpr hW)
    have v := pin_val hpins
    have a : ∀ i (hi : i < 6), σ (prm i) = [gen ^ m, cpi, cfresh, ccarried, gen ^ ds, tabs].getD i 0 :=
      fun i hi => prm_val hp i (by rw [agg_params_length]; exact hi)
    set b0 := fp + fs fn_idx% «aggregate_claims» with hb0
    -- the regions of the buffers' entries
    have own : ∀ {e : ℕ × List E}, e ∈ bufL b0 (aggSizes m) (aggConts fs cert m fp p0 cfresh ccarried cs h) →
        ∀ i, e.1 ≤ i → i < e.1 + e.2.length →
          RegionL (bufL b0 (aggSizes m) (aggConts fs cert m fp p0 cfresh ccarried cs h)) i :=
      fun he i h1 h2 => ⟨_, he, h1, h2⟩
    have hrs' := hrs
    refine ⟨?_, ?_, σ, hp, fun s hs => dispOk_straight σ (List.all_eq_true.mp aggP_straight s hs), hh, ?_, ?_, ?_, ?_, ?_,
      ?_, ⟨⟨a 0 (by omega), v 1 (by omega), fun i hi => ?_, by rw [v 17 (by omega), v 10 (by omega)]; rfl⟩,
        by rw [v 0 (by omega)]; exact hmem.msgs⟩⟩
    · -- the callees' words
      have B : ∀ {e}, e ∈ [(b0, msgsWords h), (axLf b0, ptrTab m cfresh), (axLc m b0, ptrTab m ccarried),
          (axAbs m b0, absWords fs cert m (aggQ0 cert fp) p0 cs), (axCh m b0, chainWords m cs h),
          (axPt m b0, (aggRun cs h).1.1), (axPt1 m b0, (aggRun cs h).1.1.map (1 + ·)),
          (axW m b0, (List.range (m + 1)).map (bcWeightAt cs h))] → ReadsAt rd (ofK (addressOfIndex e.1)) e.2 :=
        fun he' => hB _ (by rw [hBL]; exact he')
      have F0 : ReadsAt rd (ofK (addressOfIndex (aggQ0 cert fp))) (cellsList (aggRow cs 0).state) := hFr _ (m0 ..)
      have FN : ReadsAt rd (ofK (addressOfIndex (aggQN cert fp))) (cellsList (aggN cs h.lambdaGrindNonce)) :=
        hFr _ (mc _ (m0 ..))
      have T1 : ReadsAt rd (ofK (addressOfIndex (b0 + 1))) (h.sumcheckMessages.flatMap fun g => [g.1, g.2]) := by
        have := readsAt_tail (B (e := (b0, msgsWords h)) (m0 ..))
        rwa [← gen_pow_eq_ofK, ← pow_succ, gen_pow_eq_ofK] at this
      intro e he
      simp only [Kid.lins, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append, l0Lin, l1Lin,
        bsLin, l2Lin, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with (rfl | rfl | rfl | rfl | he) | (rfl | rfl | rfl | he) | (rfl | rfl | rfl) |
          (rfl | rfl | rfl | rfl | rfl | he)
      · exact B (mc _ (mc _ (mc _ (m0 ..))))
      · exact F0
      · exact B (mc _ (m0 ..))
      · exact B (mc _ (mc _ (m0 ..)))
      · exact hLin _ he
      · exact B (mc _ (mc _ (mc _ (mc _ (m0 ..)))))
      · exact B (mc _ (m0 ..))
      · exact B (mc _ (mc _ (m0 ..)))
      · exact hLin _ he
      · exact FN
      · exact T1
      · exact B (mc _ (mc _ (mc _ (mc _ (mc _ (m0 ..))))))
      · exact B (mc _ (mc _ (mc _ (mc _ (mc _ (mc _ (m0 ..)))))))
      · exact B (mc _ (mc _ (mc _ (mc _ (m0 ..)))))
      · exact B (mc _ (mc _ (mc _ (mc _ (mc _ (mc _ (mc _ (m0 ..))))))))
      · exact B (mc _ (m0 ..))
      · exact B (mc _ (mc _ (m0 ..)))
      · exact hLin _ he
    · -- the callees read the caller's words, the runs and the buffers
      have R : ∀ {L : Layout}, (∀ e ∈ L, e ∈ Lin ∨ e ∈ aggLfr cert fp cs h ∨
          e ∈ bufL b0 (aggSizes m) (aggConts fs cert m fp p0 cfresh ccarried cs h)) → ∀ i, RegionL L i →
          RegionL Lin i ∨ RegionL [] i ∨ RegionL (aggLfr cert fp cs h) i ∨
            RegionL (bufL b0 (aggSizes m) (aggConts fs cert m fp p0 cfresh ccarried cs h)) i := by
        intro L hL i ⟨e, he, h1, h2⟩
        rcases hL e he with he | he | he
        · exact Or.inl ⟨e, he, h1, h2⟩
        · exact Or.inr (Or.inr (Or.inl ⟨e, he, h1, h2⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨e, he, h1, h2⟩))
      have IB : ∀ {e}, e ∈ [(b0, msgsWords h), (axLf b0, ptrTab m cfresh), (axLc m b0, ptrTab m ccarried),
          (axAbs m b0, absWords fs cert m (aggQ0 cert fp) p0 cs), (axCh m b0, chainWords m cs h),
          (axPt m b0, (aggRun cs h).1.1), (axPt1 m b0, (aggRun cs h).1.1.map (1 + ·)),
          (axW m b0, (List.range (m + 1)).map (bcWeightAt cs h))] →
          e ∈ Lin ∨ e ∈ aggLfr cert fp cs h ∨
            e ∈ bufL b0 (aggSizes m) (aggConts fs cert m fp p0 cfresh ccarried cs h) :=
        fun he' => Or.inr (Or.inr (by rw [hBL]; exact he'))
      have K0 := R (L := l0Lin fs cert m (axAbs m b0) (axLf b0) (axLc m b0) (aggQ0 cert fp) cfresh ccarried cs Lin p0 ++ [])
        (fun e he => by
          simp only [l0Lin, List.append_nil, List.mem_cons] at he
          rcases he with rfl | rfl | rfl | rfl | he
          · exact IB (mc _ (mc _ (mc _ (m0 ..))))
          · exact Or.inr (Or.inl (m0 ..))
          · exact IB (mc _ (m0 ..))
          · exact IB (mc _ (mc _ (m0 ..)))
          · exact Or.inl he)
      have K1 := R (L := l1Lin m b0 cfresh ccarried cs h Lin ++ [])
        (fun e he => by
          simp only [l1Lin, List.append_nil, List.mem_cons] at he
          rcases he with rfl | rfl | rfl | he
          · exact IB (mc _ (mc _ (mc _ (mc _ (m0 ..)))))
          · exact IB (mc _ (m0 ..))
          · exact IB (mc _ (mc _ (m0 ..)))
          · exact Or.inl he)
      have K3 := R (L := l2Lin m b0 cfresh ccarried cs h Lin ++ [])
        (fun e he => by
          simp only [l2Lin, List.append_nil, List.mem_cons] at he
          rcases he with rfl | rfl | rfl | rfl | rfl | he
          · exact IB (mc _ (mc _ (mc _ (mc _ (mc _ (mc _ (m0 ..)))))))
          · exact IB (mc _ (mc _ (mc _ (mc _ (m0 ..)))))
          · exact IB (mc _ (mc _ (mc _ (mc _ (mc _ (mc _ (mc _ (m0 ..))))))))
          · exact IB (mc _ (m0 ..))
          · exact IB (mc _ (mc _ (m0 ..)))
          · exact Or.inl he)
      have K2 : ∀ i, RegionL (bsLin (aggQN cert fp) b0 (axPt m b0) cs h ++ []) i →
          RegionL Lin i ∨ RegionL [] i ∨ RegionL (aggLfr cert fp cs h) i ∨
            RegionL (bufL b0 (aggSizes m) (aggConts fs cert m fp p0 cfresh ccarried cs h)) i := by
        intro i ⟨e, he, h1, h2⟩
        simp only [bsLin, List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl
        · exact Or.inr (Or.inr (Or.inl ⟨_, mc _ (m0 ..), h1, h2⟩))
        · refine Or.inr (Or.inr (Or.inr ⟨(b0, msgsWords h), by rw [hBL]; exact m0 .., by dsimp only at h1 ⊢; omega, ?_⟩))
          simp only [msgsWords, List.length_cons] at h2 ⊢; omega
        · exact Or.inr (Or.inr (Or.inr ⟨_, by rw [hBL]; exact mc _ (mc _ (mc _ (mc _ (mc _ (m0 ..))))), h1, h2⟩))
      simp only [RegionsOk]
      refine ⟨fun _ i hi => ?_, fun _ i hi => ?_, fun _ i hi => ?_, fun _ i hi => ?_, trivial⟩
      · exact Or.inl (K0 i hi)
      · exact Or.inl (K1 i hi)
      · exact Or.inl (K2 i hi)
      · exact Or.inl (K3 i hi)
    · -- the buffers' sizes
      rw [aggP_allocs]
      simp only [List.map_cons, List.map_nil, Sum.elim_inl, Sum.elim_inr, id]
      rw [a 0 (by omega), v 4 (by omega), v 25 (by omega), v 36 (by omega)]
      show [47, logG (gen ^ m), logG (gen ^ m), logG (gen ^ (9 * (m + 1))), logG (gen ^ (2 * (m + 1))), 23, 23,
        logG (gen ^ (m + 1))] = aggSizes m
      rw [logG_gen_pow hm', logG_gen_pow (by omega), logG_gen_pow (by omega), logG_gen_pow (by omega)]
      rfl
    · -- the buffers' pointers
      rw [aggP_allocs]
      simp only [List.map_cons, List.map_nil]
      rw [v 0 (by omega), v 2 (by omega), v 3 (by omega), v 5 (by omega), v 26 (by omega), v 31 (by omega),
        v 35 (by omega), v 37 (by omega)]
      simp only [aggSizes, bases, List.map_cons, List.map_nil, ← gen_pow_eq_ofK]
      rfl
    · -- the runs' addresses
      intro e he
      rw [aggP_addrs] at he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · rw [v 42 (by omega)]
        show gen ^ rowRun fs cert (aggQ0 cert fp) p0 0 = _
        rw [gen_pow_eq_ofK]; rfl
      · rw [v 11 (by omega)]
        show gen ^ aggQN cert fp = _
        rw [gen_pow_eq_ofK]; rfl
    · -- the frame runs are the body's
      intro i ⟨e, he, h1, h2⟩
      simp only [aggLfr, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact ⟨(.n 17, 13), List.mem_filterMap.mpr ⟨_, List.mem_flatMap.mpr ⟨_, List.mem_of_getElem? aggP_run17,
          List.mem_singleton_self _⟩, rfl⟩, by simp only [aggQ0_eq] at h1; exact h1, by
            simp only [aggQ0_eq, cellsList, List.length_cons, List.length_nil] at h2; exact h2⟩
      · exact ⟨(.n 88, 13), List.mem_filterMap.mpr ⟨_, List.mem_flatMap.mpr ⟨_, List.mem_of_getElem? aggP_run88,
          List.mem_singleton_self _⟩, rfl⟩, by simp only [aggQN_eq] at h1; exact h1, by
            simp only [aggQN_eq, cellsList, List.length_cons, List.length_nil] at h2; exact h2⟩
    · -- the calls
      rw [flatCalls, callSF_straight σ aggP_straight, aggP_calls]
      simp only [List.map_cons, List.map_nil, mkCall, CallsMatch]
      rw [v 6 (by omega), v 27 (by omega), v 38 (by omega)]
      have hne' : ¬ (1 + gen ^ m = 0) := hne
      refine ⟨by trivial, by simpa [AggPins.vals, aggPinsAt] using hne', fun _ => ⟨?_, by trivial⟩, by trivial,
        by simpa [AggPins.vals, aggPinsAt] using hne', fun _ => ⟨?_, by trivial⟩, by trivial, by trivial,
        fun _ => ⟨?_, ?_⟩, by trivial, by simpa [AggPins.vals, aggPinsAt] using hne',
        fun _ => ⟨?_, by trivial⟩, trivial⟩
      · rw [v 7 (by omega), a 0 (by omega), v 5 (by omega), a 2 (by omega), v 2 (by omega), a 3 (by omega),
          v 3 (by omega), a 1 (by omega)]
        rfl
      · rw [v 28 (by omega), a 0 (by omega), v 26 (by omega), v 2 (by omega), v 3 (by omega), v 24 (by omega),
          v 9 (by omega)]
        rfl
      · rw [v 11 (by omega), v 32 (by omega), v 30 (by omega), v 31 (by omega), a 5 (by omega)]
        rfl
      · rw [v 33 (by omega), v 34 (by omega)]
        rfl
      · rw [v 39 (by omega), a 0 (by omega), v 2 (by omega), v 3 (by omega), v 35 (by omega), v 26 (by omega),
          v 37 (by omega), v 9 (by omega)]
        rfl
    · -- the loads
      intro e he
      have hok := List.all_eq_true.mp aggP_loads _ he
      obtain ⟨pq, off⟩ := e
      simp only [aggLoadOk, aggLoadPtrs, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
        Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hok
      have hloc := limb0_genPow
      have O : ∀ {b : ℕ} {xs : List E}, (b, xs) ∈ [(b0, msgsWords h), (axLf b0, ptrTab m cfresh),
          (axLc m b0, ptrTab m ccarried), (axAbs m b0, absWords fs cert m (aggQ0 cert fp) p0 cs),
          (axCh m b0, chainWords m cs h), (axPt m b0, (aggRun cs h).1.1), (axPt1 m b0, (aggRun cs h).1.1.map (1 + ·)),
          (axW m b0, (List.range (m + 1)).map (bcWeightAt cs h))] → ∀ j, b ≤ j → j < b + xs.length →
          RegionL (bufL b0 (aggSizes m) (aggConts fs cert m fp p0 cfresh ccarried cs h)) j :=
        fun hq j h1 h2 => by rw [hBL]; exact ⟨_, hq, h1, h2⟩
      have hAW := absWords_length (fs := fs) (cert := cert) m (aggQ0 cert fp) p0 cs
      rcases hok with ⟨⟨rfl, -⟩, ho⟩ | ⟨⟨rfl, -⟩, ho⟩ | ⟨⟨rfl, ho1⟩, ho⟩ | ⟨⟨rfl, -⟩, ho⟩ | ⟨⟨rfl, -⟩, ho⟩ |
        ⟨⟨rfl, -⟩, ho⟩ | ⟨⟨rfl, -⟩, ho⟩ | ⟨⟨rfl, -⟩, ho⟩ | ⟨⟨rfl, -⟩, ho⟩ | ⟨⟨rfl, -⟩, ho⟩ | ⟨⟨rfl, -⟩, ho⟩ |
        ⟨⟨rfl, ho1⟩, ho⟩ | ⟨⟨rfl, -⟩, ho⟩ | ⟨⟨rfl, -⟩, ho⟩ | ⟨⟨rfl, -⟩, ho⟩ | ⟨⟨rfl, -⟩, ho⟩ | ⟨⟨rfl, -⟩, ho⟩
      · rw [v 5 (by omega)]
        exact ⟨_, hloc _ _, Or.inr (Or.inr (Or.inr (Or.inl (O (b := axAbs m b0) (xs := absWords fs cert m (aggQ0 cert fp) p0 cs) (by simp) _ (by omega) (by omega)))))⟩
      · rw [v 8 (by omega)]
        refine ⟨axAbs m b0 + 9 * m + off, ?_, Or.inr (Or.inr (Or.inr (Or.inl (O (b := axAbs m b0) (xs := absWords fs cert m (aggQ0 cert fp) p0 cs) (by simp) _ (by omega)
          (by omega)))))⟩
        show (gen ^ axAbs m b0 * gen ^ (9 * m)).limb 0 * addressOfIndex off = _
        rw [← pow_add, hloc]
      · rw [v 43 (by omega)]
        refine ⟨_, hloc _ _, Or.inr (Or.inr (Or.inr (Or.inr ?_)))⟩
        exact Or.inl ⟨rfl, _, List.mem_singleton_self _, by simp, by simp [cellsList]; omega⟩
      · rw [v 0 (by omega)]
        exact ⟨_, hloc _ _, Or.inr (Or.inr (Or.inr (Or.inl (O (b := b0) (xs := msgsWords h) (by simp) _ (by omega) (by simp [msgsWords]; omega)))))⟩
      · obtain rfl : off = 0 := by omega
        obtain ⟨i, hi, hR⟩ := htR (gcV 2 (powA cs h) 0) (lt_of_lt_of_le (by have := gcV_zero_lt (b := 2) (by rw [gcW_two, gcTop_two]) (powA cs h); rwa [gcTop_two] at this) (by norm_num))
        rw [v 18 (by omega)]
        exact ⟨i, hi, Or.inl hR⟩
      · obtain rfl : off = 0 := by omega
        obtain ⟨i, hi, hR⟩ := htR (gcV 2 (powA cs h) 1 % 2 ^ 11) (Nat.mod_lt _ (by positivity))
        rw [v 19 (by omega)]
        exact ⟨i, hi, Or.inl hR⟩
      · obtain rfl : off = 0 := by omega
        obtain ⟨i, hi, hR⟩ := htR (gcV 2 (powA cs h) 2 % 2 ^ 11) (Nat.mod_lt _ (by positivity))
        rw [v 20 (by omega)]
        exact ⟨i, hi, Or.inl hR⟩
      · obtain rfl : off = 0 := by omega
        obtain ⟨i, hi, hR⟩ := htR (gcV 2 (powA cs h) 3 % 2 ^ 11) (Nat.mod_lt _ (by positivity))
        rw [v 21 (by omega)]
        exact ⟨i, hi, Or.inl hR⟩
      · obtain rfl : off = 0 := by omega
        obtain ⟨i, hi, hR⟩ := htR (gcV 2 (powA cs h) 4 % 2 ^ 11) (Nat.mod_lt _ (by positivity))
        rw [v 22 (by omega)]
        exact ⟨i, hi, Or.inl hR⟩
      · obtain rfl : off = 0 := by omega
        obtain ⟨i, hi, hR⟩ := htR (gcV 2 (powA cs h) 5 % 2 ^ 11) (Nat.mod_lt _ (by positivity))
        rw [v 23 (by omega)]
        exact ⟨i, hi, Or.inl hR⟩
      · rw [v 26 (by omega)]
        exact ⟨_, hloc _ _, Or.inr (Or.inr (Or.inr (Or.inl (O (b := axCh m b0) (xs := chainWords m cs h) (by simp) _ (by omega)
          (by simp [chainWords, List.length_flatMap]; omega)))))⟩
      · obtain rfl : off = 1 := by omega
        rw [v 29 (by omega)]
        refine ⟨axCh m b0 + 2 * m + 1, ?_, Or.inr (Or.inr (Or.inr (Or.inl (O (b := axCh m b0) (xs := chainWords m cs h) (by simp) _ (by omega)
          (by simp [chainWords, List.length_flatMap]; omega)))))⟩
        show (gen ^ axCh m b0 * gen ^ (2 * m)).limb 0 * addressOfIndex 1 = _
        rw [← pow_add, hloc]
      · rw [v 31 (by omega)]
        exact ⟨_, hloc _ _, Or.inr (Or.inr (Or.inr (Or.inl (O (b := axPt m b0) (xs := (aggRun cs h).1.1) (by simp) _ (by omega) (by rw [hrs]; omega)))))⟩
      · rw [v 35 (by omega)]
        exact ⟨_, hloc _ _, Or.inr (Or.inr (Or.inr (Or.inl (O (b := axPt1 m b0) (xs := (aggRun cs h).1.1.map (1 + ·)) (by simp) _ (by omega)
          (by rw [List.length_map, hrs]; omega)))))⟩
      · rw [v 37 (by omega)]
        exact ⟨_, hloc _ _, Or.inr (Or.inr (Or.inr (Or.inl (O (b := axW m b0) (xs := (List.range (m + 1)).map (bcWeightAt cs h)) (by simp) _ (by omega) (by simp; omega)))))⟩
      · rw [v 40 (by omega)]
        refine ⟨axW m b0 + m + off, ?_, Or.inr (Or.inr (Or.inr (Or.inl (O (b := axW m b0) (xs := (List.range (m + 1)).map (bcWeightAt cs h)) (by simp) _ (by omega)
          (by simp; omega)))))⟩
        show (gen ^ axW m b0 * gen ^ m).limb 0 * addressOfIndex off = _
        rw [← pow_add, hloc]
      · rw [a 4 (by omega)]
        exact ⟨_, hloc _ _, Or.inl ⟨_, hdst, by simp, by simp; omega⟩⟩
    · rw [v (12 + i) (by omega), v 10 (by omega)]
      obtain rfl | rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
      all_goals rfl

end
end LeanVM.Guest.Functions.Main
