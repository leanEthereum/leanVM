/-
  LeanVM.Guest.B1.VerifySub.SoundFront

  `verify_sub` up to `verify_keccak`'s call, assembled: the seed, the announced sizes, the root,
  the placement, the out-of-domain sample, the bus's challenges, its GKR, `verify_tables` and the
  calls of the Keccak phase.
-/

module

public import LeanVM.Guest.B1.VerifySub.Bus
public import LeanVM.Guest.B1.VerifySub.Tail
import LeanVM.Guest.Value.FieldBits
public import LeanVM.Guest.B1.VerifySub.Known
public import LeanVM.Guest.B1.VerifySub.Mid
public import LeanVM.Guest.B1.VerifySub.Front
public import LeanVM.Guest.B1.VerifySub.Split
public import LeanVM.Guest.B1.VerifySub.Sizes
public import LeanVM.Guest.B1.Tables.InterfaceP
public import LeanVM.Guest.B1.Gkr.InterfaceP
public import LeanVM.Guest.B1.Placement.Interface
import LeanVM.Guest.B1.Placement.Kappas
import LeanVM.Guest.B1.Common.Run
import Mathlib.Tactic.IntervalCases
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«verify_sub»

/-!
# The assembly's library

* `vsT_split`: the body's sections.
* `expTablesAt_of`: `verify_sub`'s precondition as `verify_tables` reads it.
* `kbase_getD`, `map_gpow_inj`: the base's entries as exponents.
* `tau_ge`: the `KECCAK` table's height is at least `keccakMinStepsLog`.
* `vsPlaceT_size`: the size selector `g^(m - 20)`, `20 ≤ m`.
* `vs_one_add_gpow_ne`: `1 + g^n ≠ 0` for `0 < n`, the loop's guard.
* `absorb_roots`: past the last four announced words' permutation, the stack's two root words wait.
* `bytecodeAt_claimed`: the deferring check accepts the claim it is handed.
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

variable {C : CallRel} {rd : Reader} {σ : Val} {next : Prop} {kret : List E → Prop}

/-! ## The body's sections -/

/-- The rest of the body after `verify_keccak`'s call. -/
abbrev vsBackT : List Stmt := vsMapsT ++ (vsCtabT ++ (vsLamT ++ vsTailT))

theorem vsT_split : vsT = vsHeadT ++ (vsReadsT ++ (vsSizesT ++ (vsPushT ++ (vsRootsT ++
    (vsPlaceT ++ (vsOodT ++ (vsDepthT ++ (vsFpwT ++ (vsCallsT ++ vsBackT))))))))) := by
  simp only [vsT, vsBackT, List.append_assoc]

theorem vsPlaceT_noRet : Stmt.noRetList vsPlaceT = true := by decide +kernel

/-! ## The exponent tables -/

/-- Every bus block group lies on one side, the one `sideTabList` names. -/
theorem sideTab_ok : ∀ gi < nBlockGroups, ∃ s < nGkrSides, sideGroupStart.getD s 0 ≤ gi ∧
    gi < sideGroupStart.getD (s + 1) 0 ∧
    ((List.range 3).filter fun s ↦ sideGroupStart.getD s 0 ≤ gi).length.pred = s := by
  decide +kernel

/-- What `verify_tables` reads of the exponent table: the squares, the rank keys, the sides, the
window table. -/
theorem expTablesAt_of {sq : E} (h : ExpTables rd sq) (hw : ExpWinTab rd sq) :
    Tables.ExpTablesAt rd sq := by
  refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_, fun gi hgi ↦ ?_, winTabs_of_expWinTab hw⟩
  · simp only [Tables.gSquaresList, List.length_map, List.length_range] at hk
    simpa [Tables.gSquaresList] using h.1 k hk
  · simp only [Tables.rankKeysList, List.length_map, List.length_range] at hk
    rw [loadHolds_mul_gen_pow]
    simpa [Tables.rankKeysList] using h.2.2.1 k hk
  · simp only [Tables.sideTabList, List.length_map, List.length_range] at hgi
    rw [loadHolds_mul_gen_pow]
    obtain ⟨s, hs, h1, h2, h3⟩ := sideTab_ok gi hgi
    simp only [Tables.sideTabList, List.getElem_map, List.getElem_range, h3]
    exact h.2.2.2 s hs gi h1 h2

/-! ## The heights and the base -/

theorem tableHeights_length {rowsN : List ℕ} (h : rowsN.length = Tables.nTables) :
    (Tables.tableHeightsOf rowsN).length = Tables.nTables := by
  simp only [Tables.tableHeightsOf, List.length_zipWith, h]
  rfl

theorem tau_ge {rowsN : List ℕ} (h : rowsN.length = Tables.nTables) :
    keccakMinStepsLog ≤ (Tables.tableHeightsOf rowsN).getD opKeccak 0 := by
  match rowsN, (h : rowsN.length = 6) with
  | [_, _, _, _, _, _], _ => simp [Tables.tableHeightsOf, tableLogFloors, opKeccak]

/-- The base `[1, g^m, g^τ_0, …, g^τ_5]` entry by entry. -/
theorem kbase_getD {logMem : ℕ} {hs : List ℕ} (hl : hs.length = Tables.nTables) {s : ℕ}
    (hs8 : s < Tables.nTables + 2) :
    (1 :: gen ^ logMem :: hs.map (gen ^ ·)).getD s 0 = gen ^ (([0, logMem] ++ hs).getD s 0) := by
  change s < 8 at hs8
  match hs, (hl : hs.length = 6) with
  | [_, _, _, _, _, _], _ => interval_cases s <;> simp

/-- Two lists of `g`-powers below `2^40` agree exponent by exponent. -/
theorem map_gpow_inj : ∀ {as bs : List ℕ}, (∀ x ∈ as, x < 2 ^ 40) → (∀ x ∈ bs, x < 2 ^ 40) →
    as.map (gen ^ ·) = bs.map (gen ^ ·) → as = bs
  | [], [], _, _, _ => rfl
  | a :: as, b :: bs, ha, hb, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    rw [gen_pow_inj (by have := ha a (by simp); omega) (by have := hb b (by simp); omega) h.1,
      map_gpow_inj (fun x hx ↦ ha x (by simp [hx])) (fun x hx ↦ hb x (by simp [hx])) h.2]
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h

/-- `g^n ≠ 1` below the order. -/
theorem vs_gen_pow_ne_one {n : ℕ} (h0 : 0 < n) (h : n < 2 ^ 64 - 1) : gen ^ n ≠ 1 := by
  intro e
  have := gen_pow_inj h (by norm_num) (e.trans (pow_zero gen).symm)
  omega

/-- The size selector: `g^m·g^-20` below `g^10` gives `20 ≤ m`, `size_sel = g^(m - 20)`. -/
theorem vsPlaceT_size {κ : ℕ} (hκ : κ ≤ 32) (L : MemoryImage κ) (hrd : rd = L.read)
    {m : ℕ} (hm : m ≤ 30) (h339 : σ (.n (val% «verify_sub» "gmv")) = gen ^ m)
    (h : Stmt.HoldsList C rd σ vsPlaceT next kret) :
    20 ≤ m ∧ σ (.n (val% «verify_sub» "size_sel")) = gen ^ (m - 20) := by
  simp only [vsPlaceT, Stmt.HoldsList, Stmt.Holds, vsCall, vsConst, vsMul, vsRange,
    List.map_cons, List.map_nil, Atom.Holds] at h
  obtain ⟨-, -, e340, m341, e342, r341, -⟩ := h
  obtain ⟨e, he, h341⟩ := rc_pow hκ L hrd (a := 10) (by norm_num)
    (by rw [e342, show (1024 : ℕ) = 2 ^ 10 from rfl, word_two_pow (by norm_num)]) r341
  have hme : m = e + 20 := by
    have := congrArg (· * gen ^ 20) (m341.symm.trans h341)
    simp only [h339, e340, mul_assoc, vsGinv20_mul, mul_one, ← pow_add] at this
    exact gen_pow_inj (by omega) (by omega) this
  exact ⟨by omega, by rw [h341, hme, Nat.add_sub_cancel]⟩

/-- `1 + g^n ≠ 0` below the order, `0 < n`: the point-copy loop runs. -/
theorem vs_one_add_gpow_ne {n : ℕ} (h0 : 0 < n) (h : n < 2 ^ 64 - 1) : 1 + gen ^ n ≠ 0 := fun e ↦
  vs_gen_pow_ne_one h0 h (e_add_eq_zero_iff.mp e).symm

/-! ## The sponge -/

/-- Past a full queue's permutation, the stack's two root words wait. -/
theorem absorb_roots {s : Fs} (h : s.pend.length = rateScalars) (a b : E) :
    (s.absorb a dsObserve).absorb b dsObserve = ⟨s.perm, [(a, dsObserve), (b, dsObserve)]⟩ := by
  simp [Fs.absorb, h, rateScalars]

/-! ## The claimed bytecode -/

theorem bytecodeAt_claimed (bytecode : List K) (pt : List E) (v : E) :
    Tables.BytecodeAt (claimedBytecodeValue ⟨pt, v⟩) bytecode pt v := by
  intro s
  simp [claimedBytecodeValue, Tables.tbRun, VerifierProgram.require, runTyped]
  rfl

end
end LeanVM.Guest.B1.VerifySub

/-!
# The front of `verify_sub`, assembled

`vs_front`: on a table's reader of a memory image of at most `2^32` words, a run of
`verify_sub`'s body whose exponent table holds, under `certify_placement`'s, `verify_bus_gkr`'s and
`verify_tables`' soundness, holds `VsFront` and the statements from the ring map on (`vsBackT`).
Every section is read off by its own lemma (`Front`, `Mid`, `Known`, `Bus`, `Tail`); the sections
are tied here: the announced words are the memory's log, the rows `verify_tables` certifies and
the rate; the placement's heights are those rows'; the bus depth is the push side's, `μ ≥ 20`
from the depth's range check; and the sponge runs from the seed's state through the reads, the
root, the out-of-domain sample, the bus's challenges, its GKR and the tables' segment, each section
starting at the state the previous one's run or pointer holds.
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

/-- **What `verify_sub`'s front establishes**, on the value numbers of its body. -/
structure VsFront (bytecode : List K) (C : CallRel) (rd : Reader) (σ : Val) : Type where
  iv : Digest256
  pi : Digest256
  hiv : (σ (.n (val% «verify_sub» "iv_0")), σ (.n (val% «verify_sub» "iv_1"))) = digestHalves iv
  hpi : (σ (.n (val% «verify_sub» "pi_0")), σ (.n (val% «verify_sub» "pi_1"))) = digestHalves pi
  hpad : PadRunOk σ 7
  -- the announced sizes
  logMem : ℕ
  lir : ℕ
  rowsN : List ℕ
  hrowsL : rowsN.length = Tables.nTables
  hh31 : ∀ h ∈ Tables.tableHeightsOf rowsN, h < 31
  hτ24 : (Tables.tableHeightsOf rowsN).getD opKeccak 0 ≤ 24
  hm1 : 1 ≤ logMem
  hm30 : logMem ≤ 30
  hl1 : 1 ≤ lir
  hl4 : lir ≤ 4
  h114 : σ (.n (val% «verify_sub» "rate_sel")) = gen ^ (lir - 1)
  h120 : σ (.n (val% «verify_sub» "g_log_mem")) = gen ^ logMem
  hw : ∀ k < 8, WordAt rd σ k (vsRB k)
  hwords : vsWords σ = eOfNat logMem :: rowsN.map eOfNat ++ [eOfNat lir]
  h331 : HalfAt rd σ 8 331
  h334 : HalfAt rd σ 9 334
  hz331 : (σ (.n (val% «verify_sub» "x@9"))).limb 2 = 0
  hz334 : (σ (.n (val% «verify_sub» "x@10"))).limb 2 = 0
  hkb : ReadsAt rd (σ (.n (val% «verify_sub» "kappa_base"))) (1 :: gen ^ logMem :: (Tables.tableHeightsOf rowsN).map (gen ^ ·))
  hdims : ReadsAt rd (σ (.n (val% «verify_sub» "dims_g"))) (gen ^ logMem :: (Tables.tableHeightsOf rowsN).map (gen ^ ·))
  -- the placement and the stack's log
  hP : Tables.PCtx rd (columnKappas logMem 19 (Tables.tableHeightsOf rowsN)) (σ (.n (val% «verify_sub» "col_offsets")))
  hKB : Tables.KappasBelow (columnKappas logMem 19 (Tables.tableHeightsOf rowsN))
  hst20 : 20 ≤ (Tables.layoutOf bytecode logMem rowsN).stackLog
  hst30 : (Tables.layoutOf bytecode logMem rowsN).stackLog ≤ 30
  h337 : σ (.n (val% «verify_sub» "g_total")) = gen ^ Tables.stackTotal (columnKappas logMem 19 (Tables.tableHeightsOf rowsN))
  h339 : σ (.n (val% «verify_sub» "gmv")) = gen ^ (Tables.layoutOf bytecode logMem rowsN).stackLog
  h341 : σ (.n (val% «verify_sub» "size_sel")) = gen ^ ((Tables.layoutOf bytecode logMem rowsN).stackLog - 20)
  -- the out-of-domain sample
  z : List E
  v : E
  sO : Fs
  hO : RunsTo (readOod (Tables.layoutOf bytecode logMem rowsN).stackLog)
    ((((⟨keccakF1600 (seedInput iv pi), []⟩ : Fs).absorbAll (vsWords σ) dsObserve).absorb
      (σ (.n (val% «verify_sub» "x@9"))) dsObserve).absorb (σ (.n (val% «verify_sub» "x@10"))) dsObserve)
    [v] (fun x ↦ eqEval z x, v) sO
  hzL : z.length = (Tables.layoutOf bytecode logMem rowsN).stackLog
  hz : ReadsAt rd (σ (.n (val% «verify_sub» "ood_z"))) z
  hv : σ (.n (val% «verify_sub» "x@11")) = v
  hvL : LoadHolds rd (σ (.n (val% «verify_sub» "stream"))) 10 v
  -- the bus's challenges
  weights : List E
  S2 : KeccakState
  hwL : weights.length = 16
  hwR : ReadsAt rd (σ (.n (val% «verify_sub» "fp_w"))) weights
  hB : RunsTo busChallenges sO [] (weights, σ (.n (val% «verify_sub» "challenge@18"))) ⟨S2, []⟩
  hdep20 : 20 ≤ busDepth (Tables.layoutOf bytecode logMem rowsN)
  hdep34 : busDepth (Tables.layoutOf bytecode logMem rowsN) < 34
  h316 : σ (.n (val% «verify_sub» "g_bus_mu")) = gen ^ busDepth (Tables.layoutOf bytecode logMem rowsN)
  -- the bus's GKR
  xsG : List E
  r : E × List E × List E
  S3 : KeccakState
  h660 : σ (.n (val% «verify_sub» "fs0@2~6")) = σ (.n (val% «verify_sub» "stream")) * gen ^ 11
  hxsG : ReadsAt rd (σ (.n (val% «verify_sub» "fs0@2~6"))) xsG
  hG : RunsTo (Tables.gkrPhase (busDepth (Tables.layoutOf bytecode logMem rowsN))) ⟨S2, []⟩ xsG r
    ⟨S3, []⟩
  hrL : r.2.1.length = busDepth (Tables.layoutOf bytecode logMem rowsN)
  hzeta : ReadsAt rd (σ (.n (val% «verify_sub» "zeta"))) r.2.1
  h662 : σ (.n (val% «verify_sub» "cursor@1")) = σ (.n (val% «verify_sub» "fs0@2~6")) * gen ^ xsG.length
  hTP : Tables.TablesPre pi logMem weights r.2.1 r.2.2 rd
    ([661, 662, 0, 1, 317, 316, 119, 26, 4, 401, 657, 6, 664, 665, 663, 700, 25].map fun i ↦ σ (.n i))
  -- the tables
  xsT : List E
  bus : BusResult
  claims : List ColumnClaim
  S4 : KeccakState
  slots : List E
  hslL : slots.length = busBits
  hsl : ReadsAt rd (σ (.n (val% «verify_sub» "bc_point"))) slots
  hbp : bus.bytecodePoint = r.2.1.take 19 ++ slots
  hxsT : ReadsAt rd (σ (.n (val% «verify_sub» "cursor@1"))) xsT
  hT : RunsTo (Tables.tablesSeg (claimedBytecodeValue ⟨bus.bytecodePoint, σ (.n (val% «verify_sub» "bc_value"))⟩)
      (Tables.layoutOf bytecode logMem rowsN) pi weights (σ (.n (val% «verify_sub» "challenge@18"))) r.2.1 r.2.2)
    ⟨S3, []⟩ xsT (bus, claims) ⟨S4, []⟩
  hcl : claims.length = Tables.nClaims
  hpool : ReadsAt rd (σ (.n (val% «verify_sub» "claim_pool"))) ((claims.take Tables.nBusClaims).map (·.value))
  hcew : ReadsAt rd (σ (.n (val% «verify_sub» "col_eval_words"))) (((claims.drop Tables.nBusClaims).take Tables.nColEvals).map (·.value))
  hpiv : ReadsAt rd (σ (.n (val% «verify_sub» "claim_pool")) * gen ^ Tables.nPooled) ((claims.drop Tables.nPooled).map (·.value))
  hctx : Tables.TCtx rd (Tables.layoutOf bytecode logMem rowsN) bus claims
    [σ (.n (val% «verify_sub» "zeta")), σ (.n (val% «verify_sub» "chi")), σ (.n (val% «verify_sub» "rm")), σ (.n (val% «verify_sub» "g_bus_mu")), σ (.n (val% «verify_sub» "g_zc_n"))]
  ht701 : StateAt rd (σ (.n (val% «verify_sub» "fs0@3"))) S4
  h702 : σ (.n (val% «verify_sub» "cursor@2")) = σ (.n (val% «verify_sub» "cursor@1")) * gen ^ xsT.length
  -- the calls of the Keccak phase
  h707 : σ (.n (val% «verify_sub» "tau_keccak_g")) = gen ^ (Tables.tableHeightsOf rowsN).getD opKeccak 0
  h712 : σ (.n (val% «verify_sub» "s61#1")) = 1 + σ (.n (val% «verify_sub» "tau_keccak_g"))
  h713 : σ (.n (val% «verify_sub» "s61#2")) = 1
  hloop : σ (.n (val% «verify_sub» "s61#1")) ≠ 0 → C fn_idx% «verify_sub_loop0» ([713, 707, 710, 664].map fun i ↦ σ (.n i)) []
  h716 : σ (.n (val% «verify_sub» "fs0@4~4")) = σ (.n (val% «verify_sub» "col_eval_words")) * gen ^ 110
  hkcc : C fn_idx% «keccak_claims» ([701, 716, 714].map fun i ↦ σ (.n i))
    ([717, 718, 719].map fun i ↦ σ (.n i))
  hvkc : C fn_idx% «verify_keccak» ([717, 702, 707, 710, 714, 718, 719, 708, 709, 25].map
    fun i ↦ σ (.n i)) ([720, 721, 722].map fun i ↦ σ (.n i))

/-- **`verify_sub`'s front.** -/
theorem vs_front {C : CallRel} {rd : Reader} {σ : Val} {κ : ℕ} (hκ : κ ≤ 32) (L : MemoryImage κ)
    (hrd : rd = L.read) (hC : CallRel.Le C (coreProgram.Rel rd)) {bytecode : List K}
    (hbl : bytecode.length = 2 ^ 23) (hcp : Tables.certify_placement_Spec rd)
    (hbg : Tables.verify_bus_gkr_SpecP coreProgram rd)
    (hvt : Tables.verify_tables_SpecP coreProgram bytecode rd) {rets : List E}
    (hexp : ExpTables rd (σ (.n (val% «verify_sub» "g_squares")))) (hwin : ExpWinTab rd (σ (.n (val% «verify_sub» "g_squares"))))
    (hb : Stmt.HoldsList C rd σ vsT False (fun rs ↦ rs = rets)) :
    Nonempty (VsFront bytecode C rd σ) ∧
      Stmt.HoldsList C rd σ vsBackT False (fun rs ↦ rs = rets) := by
  have hκw : winTabBits ≤ κ := winTab_kappa hκ L (by rw [← hrd]; exact hwin)
  have hκ6 : 6 ≤ κ := by simp only [winTabBits] at hκw; omega
  rw [vsT_split] at hb
  -- the seed, the words, the sizes
  rw [holdsList_append] at hb
  obtain ⟨hpad, hk, hkl, hb⟩ := vsHeadT_holds hb
  obtain ⟨iv, pi, hiv, hpi, hS12⟩ := vs_seed hpad hk hkl
  rw [holdsList_append] at hb
  obtain ⟨hw, hrw, p0, z0, hb⟩ := vsReadsT_holds hb
  obtain ⟨hr63, hpend⟩ := vs_reads hw p0 z0 hS12
  rw [holdsList_append] at hb
  obtain ⟨lir, logMem, hl1, hl4, h103, h114, hm1, hm30, h27, h120, ds, hdsL, hd119, hk131, hkbv,
    hb⟩ := vsSizesT_holds hκ L hrd hC hb
  -- the push side, held for the heights
  rw [holdsList_append] at hb
  obtain ⟨hpush, hb⟩ := (holdsList_noRet _ vsPushT_noRet _ _).1 hb
  -- the last four words' permutation, the root's halves
  rw [holdsList_append] at hb
  obtain ⟨p1, z1, h331, h334, hb⟩ := vsRootsT_holds hb
  -- the sponge after the words, opaque: its value would run the permutation under `whnf`
  generalize hs1 : (⟨keccakF1600 (seedInput iv pi), []⟩ : Fs).absorbAll (vsWords σ) dsObserve = s1
    at hr63 hpend
  obtain ⟨S1, P1⟩ := s1
  dsimp only at hr63 hpend
  subst hpend
  have hlen4 : (vsChunk σ 1).length = rateScalars := by simp [vsChunk, vsWords, rateScalars]
  have hr318 : RunOf σ (vRun 318 13) (⟨S1, vsChunk σ 1⟩ : Fs).perm :=
    Tables.perm_next_of (b := 63) (vsRateOf_eq hw (i := 1) (by decide) z1) hr63 p1
  -- the placement and the stack's log
  rw [holdsList_append] at hb
  obtain ⟨hplace, hb⟩ := (holdsList_noRet _ vsPlaceT_noRet _ _).1 hb
  obtain ⟨⟨hs, hsL, hds, -, hhs31, hhs5, off, h337, h338, hPC, h339, hM30⟩, -⟩ :=
    vsPlaceT_known hκ hκ6 L hrd hC hcp hexp (by omega) hdsL hk131 hplace
  obtain ⟨hM20, h341⟩ := vsPlaceT_size hκ L hrd hM30 h339 hplace
  -- the push side's depth
  have hkbv' : ∀ s < 8, σ (.n ((val% «verify_sub» "kb[0]") + s)) = gen ^ (([0, logMem] ++ hs).getD s 0) := fun s hs8 ↦ by
    rw [hkbv s hs8, hds, kbase_getD hsL hs8]
  obtain ⟨h316, hμ34, -⟩ := vsPushT_holds hκ hκ6 L hrd hC hexp
    (fun x hx ↦ by have := hhs31 x hx; omega) (by omega) hkbv' hpush
  -- the out-of-domain sample
  rw [holdsList_append] at hb
  obtain ⟨z, v, T, hO, hzL, hz, hvL, h365, hr379, h394, hz331, hz334, hb⟩ :=
    vsOodT_holds hC hpad hM20 hM30 h341 h331 h334 hr318 hb
  rw [vsOodFs, ← absorb_roots (s := ⟨S1, vsChunk σ 1⟩) hlen4 (σ (.n (val% «verify_sub» "x@9"))) (σ (.n (val% «verify_sub» "x@10")))] at hO
  -- the bus's depth and challenges
  rw [holdsList_append] at hb
  obtain ⟨hμ20, hb⟩ := vsDepthT_holds hκ L hrd hμ34 h316 hb
  rw [holdsList_append] at hb
  obtain ⟨weights, S2, hwL, hwR, hBus, h658, hb⟩ := vsFpwT_holds hpad hr379 h394 hb
  -- the calls
  rw [holdsList_append] at hb
  obtain ⟨h660, hgkr, hidx, htab, l707, h712, h713, hloop, h716, hkcc, hvkc, hb⟩ :=
    vsCallsT_holds hb
  -- the bus's GKR
  simp only [List.map_cons, List.map_nil] at hgkr htab
  obtain ⟨depth, xsG, r, S3, t3, leaves, hgm, hd33, hxsG, hrunG, ht3, hrL, hvL', hzeta, hleaves,
      hretG⟩ :=
    hbg _ _ (by
      simp only [List.getD_cons_succ, List.getD_cons_zero, h316]
      exact vs_gen_pow_ne_one (by omega) (by omega)) (hC _ _ _ hgkr) S2 h658.ptrOf
  have hμd : log2Ceil (pushTotal logMem hs) = depth :=
    gen_pow_inj (by omega) (by omega) (h316.symm.trans hgm)
  simp only [List.cons.injEq, and_true] at hretG
  obtain ⟨e661, e662, e663⟩ := hretG
  -- the tables
  have hTP : Tables.TablesPre pi logMem weights r.2.1 r.2.2 rd
      [σ (.n (val% «verify_sub» "fs0@2")), σ (.n (val% «verify_sub» "cursor@1")), σ (.n (val% «verify_sub» "pi_0")), σ (.n (val% «verify_sub» "pi_1")), σ (.n (val% «verify_sub» "zeta")), σ (.n (val% «verify_sub» "g_bus_mu")), σ (.n (val% «verify_sub» "dims_g")), σ (.n (val% «verify_sub» "table_rows")),
        σ (.n (val% «verify_sub» "g_squares")), σ (.n (val% «verify_sub» "fp_w")), σ (.n (val% «verify_sub» "challenge@18")), σ (.n (val% «verify_sub» "claim_pool")), σ (.n (val% «verify_sub» "chi")), σ (.n (val% «verify_sub» "idx_tab")), σ (.n (val% «verify_sub» "gkr_leaves")),
        σ (.n (val% «verify_sub» "bc_point")), σ (.n (val% «verify_sub» "stream"))] :=
    ⟨hpi, hzeta, by rw [h316, hrL, hμd], by rw [hrL]; exact hd33, hm1, by omega, ⟨ds, hdsL, hd119⟩,
      expTablesAt_of hexp hwin, hwL, hwR, hidx, hvL', by rw [e663]; exact hleaves⟩
  obtain ⟨xsT, S4, rowsN, bus, claims, hrowsL, hrows26, hdims, hh31, hxsT, ⟨slots, hslL, hsl, hbp⟩,
      hT, hcl, hpool, hcew, hpiv, hctx, ht701, h702⟩ :=
    hvt pi logMem weights r.2.1 r.2.2 _ _ hTP (hC _ _ _ htab) S3 (by rw [e661]; exact ht3)
  rw [logBytecode_eq hbl] at hbp
  have hHL := tableHeights_length hrowsL
  -- the heights are the placement's
  have eds : ds = (Tables.tableHeightsOf rowsN).map (gen ^ ·) := by
    have := readsAt_ext (by simp [hdsL, hHL]) hd119 hdims
    simpa using this
  have ehs : hs = Tables.tableHeightsOf rowsN :=
    map_gpow_inj (fun x hx ↦ by have := hhs31 x hx; omega) (fun x hx ↦ by have := hh31 x hx; omega)
      (hds.symm.trans eds)
  subst ehs eds
  -- the bus depth is the push side's
  have hdep : busDepth (Tables.layoutOf bytecode logMem rowsN) =
      log2Ceil (pushTotal logMem (Tables.tableHeightsOf rowsN)) :=
    (pushDepth_eq hbl logMem rowsN hrowsL).trans rfl
  -- the stack's log
  have hstk := stackLog_eq hbl logMem rowsN
  have h30 : log2Ceil (Tables.stackTotal (columnKappas logMem 19 (Tables.tableHeightsOf rowsN))) ≤
      30 := le_trans (le_max_right _ _) hM30
  -- the announced words
  have hwords : vsWords σ = eOfNat logMem :: rowsN.map eOfNat ++ [eOfNat lir] := by
    have hr : ∀ k < 6, σ (.n (vsRB (k + 1))) = eOfNat (rowsN.getD k 0) := fun k hk ↦
      loadHolds_unique (hrw k hk) (by
        have := hrows26 k (by simp [hrowsL]; omega)
        rwa [List.getElem_map, ← List.getD_eq_getElem _ 0] at this)
    obtain ⟨r0, r1, r2, r3, r4, r5, rfl⟩ :
        ∃ r0 r1 r2 r3 r4 r5, rowsN = [r0, r1, r2, r3, r4, r5] := by
      match rowsN, (hrowsL : rowsN.length = 6) with
      | [r0, r1, r2, r3, r4, r5], _ => exact ⟨_, _, _, _, _, _, rfl⟩
    rw [show vsWords σ = [σ (.n (val% «verify_sub» "x@1")), σ (.n (vsRB (0 + 1))), σ (.n (vsRB (1 + 1))),
      σ (.n (vsRB (2 + 1))), σ (.n (vsRB (3 + 1))), σ (.n (vsRB (4 + 1))), σ (.n (vsRB (5 + 1))),
      σ (.n (val% «verify_sub» "x@8"))] from rfl, h27, h103, hr 0 (by decide), hr 1 (by decide),
      hr 2 (by decide), hr 3 (by decide), hr 4 (by decide), hr 5 (by decide)]
    rfl
  -- the `KECCAK` table's height
  have h707 : σ (.n (val% «verify_sub» "tau_keccak_g")) = gen ^ (Tables.tableHeightsOf rowsN).getD opKeccak 0 := by
    refine loadHolds_unique l707 ?_
    have h6 := hdims 6 (by simp [hHL])
    rw [List.getD_eq_getElem _ _ (show opKeccak < (Tables.tableHeightsOf rowsN).length by
      simp [hHL, opKeccak])]
    simpa [opKeccak] using h6
  refine ⟨⟨{
      iv := iv, pi := pi, hiv := hiv, hpi := hpi, hpad := hpad,
      logMem := logMem, lir := lir, rowsN := rowsN, hrowsL := hrowsL, hh31 := hh31,
      hτ24 := hhs5, hm1 := hm1, hm30 := hm30, hl1 := hl1, hl4 := hl4, h114 := h114,
      h120 := h120, hw := hw, hwords := hwords, h331 := h331, h334 := h334, hz331 := hz331, hz334 := hz334, hkb := hk131,
      hdims := hdims,
      hP := by rw [h338]; exact hPC,
      hKB := Tables.hypKappa_holds _ (Tables.columnKappas_length _ _ _) h30,
      hst20 := by rw [hstk]; exact hM20,
      hst30 := by rw [hstk]; exact hM30,
      h337 := h337,
      h339 := by rw [hstk]; exact h339,
      h341 := by rw [hstk]; exact h341,
      z := z, v := v, sO := _,
      hO := by rw [hstk, hs1]; exact hO,
      hzL := by rw [hstk]; exact hzL,
      hz := hz, hv := h365, hvL := hvL,
      weights := weights, S2 := S2, hwL := hwL, hwR := hwR,
      hB := hBus,
      hdep20 := by rw [hdep]; exact hμ20,
      hdep34 := by rw [hdep]; exact hμ34,
      h316 := by rw [hdep]; exact h316,
      xsG := xsG, r := r, S3 := S3, h660 := h660, hxsG := hxsG,
      hG := by rw [hdep, hμd]; exact hrunG,
      hrL := by rw [hdep, hμd]; exact hrL,
      hzeta := hzeta, h662 := e662, hTP := hTP,
      xsT := xsT, bus := bus, claims := claims, S4 := S4, slots := slots, hslL := hslL,
      hsl := hsl, hbp := hbp, hxsT := by rw [e662] at hxsT ⊢; exact hxsT,
      hT := hT _ (bytecodeAt_claimed _ _ _),
      hcl := hcl, hpool := hpool, hcew := hcew, hpiv := hpiv, hctx := hctx, ht701 := ht701,
      h702 := h702, h707 := h707, h712 := h712, h713 := h713, hloop := hloop, h716 := h716,
      hkcc := hkcc, hvkc := hvkc }⟩, hb⟩

end
end LeanVM.Guest.B1.VerifySub
