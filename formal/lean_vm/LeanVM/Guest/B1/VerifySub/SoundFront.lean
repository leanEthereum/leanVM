/-
  LeanVM.Guest.B1.VerifySub.SoundFront

  `verify_sub` up to `verify_shift`'s call, assembled: the seed, the announced sizes, the root,
  the placement, the out-of-domain sample, the bus's challenges, its GKR and `verify_tables`.
-/

module

public import LeanVM.Guest.B1.VerifySub.Bus
public import LeanVM.Guest.B1.VerifySub.Tail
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

/-!
# The assembly's library

* `vsT_split`: the body's sections, the bus grind and the slot weights as one.
* `expTablesAt_of`: `verify_sub`'s precondition as `verify_tables` reads it.
* `kbase_getD`, `map_gpow_inj`: the base's entries as exponents.
* `tau_ge`: the `KECCAK` table's height is at least `keccakMinStepsLog`.
* `vsPlaceT_size`: the size selector `g^(m - 20)`, `20 ≤ m`.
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
    (vsPlaceT ++ (vsOodT ++ ((vsBusGrindT ++ vsFpwT) ++ (vsCallsT ++ vsBackT)))))))) := by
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

/-- The size selector: `g^m·g^-20` below `g^11` gives `20 ≤ m`, `size_sel = g^(m - 20)`. -/
theorem vsPlaceT_size {κ : ℕ} (hκ : κ ≤ 32) (L : MemoryImage κ) (hrd : rd.read = L.read)
    {m : ℕ} (hm : m ≤ 30) (h205 : σ (.n 205) = gen ^ m)
    (h : Stmt.HoldsList C rd σ vsPlaceT next kret) :
    20 ≤ m ∧ σ (.n 207) = gen ^ (m - 20) := by
  simp only [vsPlaceT, Stmt.HoldsList, Stmt.Holds, vsCall, vsConst, vsMul, vsRange,
    List.map_cons, List.map_nil, Atom.Holds] at h
  obtain ⟨-, -, e206, m207, e208, r207, -⟩ := h
  obtain ⟨e, he, h207⟩ := rc_pow hκ L hrd (a := 10) (by norm_num)
    (by rw [e208, show (1024 : ℕ) = 2 ^ 10 from rfl, word_two_pow (by norm_num)]) r207
  have hme : m = e + 20 := by
    have := congrArg (· * gen ^ 20) (m207.symm.trans h207)
    simp only [h205, e206, mul_assoc, vsGinv20_mul, mul_one, ← pow_add] at this
    exact gen_pow_inj (by omega) (by omega) this
  exact ⟨by omega, by rw [h207, hme, Nat.add_sub_cancel]⟩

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
from the bus grind's range check; and the sponge runs from the seed's state through the reads,
the root, the out-of-domain sample, the bus's challenges, its GKR and the tables' segment, each
section starting at the state its token names.
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

/-- **What `verify_sub`'s front establishes**, on the value numbers of its body. -/
structure VsFront (bytecode : List K) (C : CallRel) (rd : Reader) (σ : Val) : Type where
  iv : Digest256
  pi : Digest256
  hiv : (σ (.n 2), σ (.n 3)) = digestHalves iv
  hpi : (σ (.n 0), σ (.n 1)) = digestHalves pi
  h8 : σ (.n 8) = 0
  h9 : σ (.n 9) = 0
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
  h44 : σ (.n 44) = gen ^ (lir - 1)
  h50 : σ (.n 50) = gen ^ logMem
  hw : ∀ k < 8, WordAt rd σ k (vsRB k)
  hwords : vsWords σ = eOfNat logMem :: rowsN.map eOfNat ++ [eOfNat lir]
  w197 : WordAt rd σ 8 197
  w200 : WordAt rd σ 9 200
  hkb : ReadsAt rd (σ (.n 61)) (1 :: gen ^ logMem :: (Tables.tableHeightsOf rowsN).map (gen ^ ·))
  hdims : ReadsAt rd (σ (.n 49)) (gen ^ logMem :: (Tables.tableHeightsOf rowsN).map (gen ^ ·))
  -- the placement and the stack's log
  hP : Tables.PCtx rd (columnKappas logMem 19 (Tables.tableHeightsOf rowsN)) (σ (.n 204))
  hKB : Tables.KappasBelow (columnKappas logMem 19 (Tables.tableHeightsOf rowsN))
  hst20 : 20 ≤ (Tables.layoutOf bytecode logMem rowsN).stackLog
  hst30 : (Tables.layoutOf bytecode logMem rowsN).stackLog ≤ 30
  h203 : σ (.n 203) = gen ^ Tables.stackTotal (columnKappas logMem 19 (Tables.tableHeightsOf rowsN))
  h205 : σ (.n 205) = gen ^ (Tables.layoutOf bytecode logMem rowsN).stackLog
  h207 : σ (.n 207) = gen ^ ((Tables.layoutOf bytecode logMem rowsN).stackLog - 20)
  -- the out-of-domain sample
  z : List E
  v : E
  nn : E
  sO : Fs
  hO : RunsTo (readOod (Tables.layoutOf bytecode logMem rowsN).stackLog)
    ((((⟨keccakF1600 (seedInput iv pi), []⟩ : Fs).absorbAll (vsWords σ) dsObserve).absorb
      (σ (.n 197)) dsObserve).absorb (σ (.n 200)) dsObserve)
    [σ (.n 212), v] (fun x ↦ eqEval z x, v) sO
  hzL : z.length = (Tables.layoutOf bytecode logMem rowsN).stackLog
  hz : ReadsAt rd (σ (.n 272)) z
  hv : ReadsAt rd (σ (.n 274)) [v]
  hn212 : LoadHolds rd (σ (.n 13)) 10 (σ (.n 212))
  h276 : σ (.n 276) = σ (.n 13) * gen ^ 11
  hv276 : LoadHolds rd (σ (.n 276)) 0 v
  hnn : LoadHolds rd (σ (.n 276)) 1 nn
  h280 : σ (.n 280) = σ (.n 276) * gen ^ 2
  -- the bus's challenges
  weights : List E
  S2 : KeccakState
  hwL : weights.length = 16
  hwR : ReadsAt rd (σ (.n 290)) weights
  hB : RunsTo (busChallenges (busDepth (Tables.layoutOf bytecode logMem rowsN))) sO [nn]
    (weights, σ (.n 336)) ⟨S2, []⟩
  hdep20 : 20 ≤ busDepth (Tables.layoutOf bytecode logMem rowsN)
  hdep34 : busDepth (Tables.layoutOf bytecode logMem rowsN) < 34
  h192 : σ (.n 192) = gen ^ busDepth (Tables.layoutOf bytecode logMem rowsN)
  -- the bus's GKR
  xsG : List E
  r : E × List E × List E
  S3 : KeccakState
  hxsG : ReadsAt rd (σ (.n 280)) xsG
  hG : RunsTo (Tables.gkrPhase (busDepth (Tables.layoutOf bytecode logMem rowsN))) ⟨S2, []⟩ xsG r
    ⟨S3, []⟩
  hrL : r.2.1.length = busDepth (Tables.layoutOf bytecode logMem rowsN)
  hzeta : ReadsAt rd (σ (.n 193)) r.2.1
  h342 : σ (.n 342) = σ (.n 280) * gen ^ xsG.length
  -- the tables
  xsT : List E
  bus : BusResult
  claims : List ColumnClaim
  S4 : KeccakState
  slots : List E
  hslL : slots.length = busBits
  hsl : ReadsAt rd (σ (.n 380)) slots
  hbp : bus.bytecodePoint = r.2.1.take 19 ++ slots
  hxsT : ReadsAt rd (σ (.n 342)) xsT
  hT : RunsTo (Tables.tablesSeg (claimedBytecodeValue ⟨bus.bytecodePoint, σ (.n 386)⟩)
      (Tables.layoutOf bytecode logMem rowsN) pi weights (σ (.n 336)) r.2.1 r.2.2)
    ⟨S3, []⟩ xsT (bus, claims) ⟨S4, []⟩
  hcl : (Tables.sentClaims claims).length = Tables.nClaims
  hTP : ∃ pi' lm w p v, Tables.TablesPre pi' lm w p v rd ([341, 342, 0, 1, 193, 192, 49, 14, 4, 290, 336, 6, 344,
    345, 343, 382, 380, 13].map fun i ↦ σ (.n i))
  hpool : ReadsAt rd (σ (.n 6))
    (((Tables.sentClaims claims).take Tables.nBusClaims).map (·.value))
  hcew : ReadsAt rd (σ (.n 388))
    ((((Tables.sentClaims claims).drop Tables.nBusClaims).take Tables.nColEvals).map (·.value))
  hpiv : ReadsAt rd (σ (.n 6) * gen ^ Tables.nPooled)
    (((Tables.sentClaims claims).drop Tables.nPooled).map (·.value))
  hctx : Tables.TCtx rd (Tables.layoutOf bytecode logMem rowsN) bus (Tables.sentClaims claims)
    [σ (.n 193), σ (.n 344), σ (.n 387), σ (.n 192), σ (.n 385)]
  ht383 : rd.TokenOf (σ (.n 383)) S4
  h384 : σ (.n 384) = σ (.n 342) * gen ^ xsT.length
  -- the calls after `verify_tables`
  h389 : σ (.n 389) = gen ^ (Tables.tableHeightsOf rowsN).getD opKeccak 0
  h395 : σ (.n 395) = σ (.n 388) * gen ^ 102
  h403 : σ (.n 403) = σ (.n 4) * gen ^ winTabAt
  hshc : C fn_idx% «verify_shift» ([383, 384, 389, 344, 395, 392, 393, 397].map fun i ↦ σ (.n i))
    ([398, 399, 400, 401].map fun i ↦ σ (.n i))
  h397 : σ (.n 397) = σ (.n 4) * gen ^ winTabAt
  hvkc : C fn_idx% «verify_keccak» ([398, 399, 389, 392, 393, 400, 401, 390, 391, 403, 13].map
    fun i ↦ σ (.n i)) ([404, 405].map fun i ↦ σ (.n i))

/-- **`verify_sub`'s front.** -/
theorem vs_front {C : CallRel} {rd : Reader} {σ : Val} (hf : rd.free = false)
    (hrows : rd.rows ≤ 2 ^ 30) {κ : ℕ} (hκ : κ ≤ 32) (L : MemoryImage κ)
    (hrd : rd.read = L.read) (hC : CallRel.Le C (coreProgram.Rel rd)) {bytecode : List K}
    (hbl : bytecode.length = 2 ^ 23) (hcp : Tables.certify_placement_Spec rd)
    (hbg : Tables.verify_bus_gkr_SpecP coreProgram rd)
    (hvt : Tables.verify_tables_SpecP coreProgram bytecode rd) {rets : List E}
    (hexp : ExpTables rd (σ (.n 4))) (hwin : ExpWinTab rd (σ (.n 4)))
    (hb : Stmt.HoldsList C rd σ vsT False (fun rs ↦ rs = rets)) :
    Nonempty (VsFront bytecode C rd σ) ∧
      Stmt.HoldsList C rd σ vsBackT False (fun rs ↦ rs = rets) := by
  have hκw : winTabBits ≤ κ := winTab_kappa hκ L (by rw [← hrd]; exact hwin)
  have hκ6 : 6 ≤ κ := by simp only [winTabBits] at hκw; omega
  rw [vsT_split] at hb
  -- the head, the words, the sizes
  rw [holdsList_append] at hb
  obtain ⟨hpad, hk, hb⟩ := vsHeadT_holds hb
  obtain ⟨iv, pi, hiv, hpi, ht12⟩ := vs_seed hf hpad hk
  have h8 : σ (.n 8) = 0 := hpad.2.1
  have h9 : σ (.n 9) = 0 := hpad.2.2
  rw [holdsList_append] at hb
  obtain ⟨hw, hrw, p0, hb⟩ := vsReadsT_holds hb
  obtain ⟨ht29, hpend29⟩ := vs_reads hf hrows hw h8 p0 ht12
  rw [holdsList_append] at hb
  obtain ⟨lir, logMem, hl1, hl4, h39, h44, hm1, hm30, h15, h50, ds, hdsL, hd49, hk61, hkbv, hb⟩ :=
    vsSizesT_holds hκ L hrd hC hb
  -- the push side, held for the heights
  rw [holdsList_append] at hb
  obtain ⟨hpush, hb⟩ := (holdsList_noRet _ vsPushT_noRet _ _).1 hb
  -- the last four words' permutation, the root
  rw [holdsList_append] at hb
  obtain ⟨p1, w197, w200, hb⟩ := vsRootsT_holds hb
  set s1 := (⟨keccakF1600 (seedInput iv pi), []⟩ : Fs).absorbAll (vsWords σ) dsObserve with hs1
  have hlen4 : s1.pend.length = rateScalars := by rw [hpend29]; simp [vsWords, rateScalars]
  have hm1' : vsMsgs σ 1 = permMsgs s1.pend := by
    rw [vsMsgs_eq hw h8 (by decide), hpend29, tagMsgs_eq _ (by simp [vsWords])]
    rw [List.take_of_length_le (by simp [vsWords])]
  rw [hm1'] at p1
  obtain ⟨-, -, ht196⟩ := p1.sound hf hrows (by rw [hlen4]; decide) ht29
  -- the placement and the stack's log
  rw [holdsList_append] at hb
  obtain ⟨hplace, hb⟩ := (holdsList_noRet _ vsPlaceT_noRet _ _).1 hb
  obtain ⟨⟨hs, hsL, hds, -, hhs31, hhs5, off, h203, h204, hPC, h205, hM30⟩, -⟩ :=
    vsPlaceT_known hκ hκ6 L hrd hC hcp hexp (by omega) hdsL hk61 hplace
  obtain ⟨hM20, h207⟩ := vsPlaceT_size hκ L hrd hM30 h205 hplace
  -- the push side's depth
  have hkbv' : ∀ s < 8, σ (.n (62 + s)) = gen ^ (([0, logMem] ++ hs).getD s 0) := fun s hs8 ↦ by
    rw [hkbv s hs8, hds, kbase_getD hsL hs8]
  obtain ⟨h192, hμ34, -⟩ := vsPushT_holds hκ hκ6 L hrd hC hexp
    (fun x hx ↦ by have := hhs31 x hx; omega) (by omega) hkbv' hpush
  -- the out-of-domain sample
  rw [holdsList_append] at hb
  obtain ⟨z, v, nn, sO, hO, -, hzL, hz, hv, hn212, h276, hv276, hnn, h277, h278, h279, h280, hb⟩ :=
    vsOodT_holds hf hrows hκ hκw L hrd hC hwin hM20 hM30 h207 w197 w200 h8 h9 ht196 hb
  rw [vsOodFs, ← absorb_roots hlen4 (σ (.n 197)) (σ (.n 200))] at hO
  -- the bus's challenges
  rw [holdsList_append] at hb
  obtain ⟨hμ20, weights, S2, hwL, hwR, hBus, ht338, hb⟩ :=
    vsBusFpw_holds hf hrows hκ hκw L hrd hC hwin h8 h9 hμ34 h192 h277 h278 h279 hb
  -- the calls
  obtain ⟨-, hgkr, h345, h382, htab, h389l, h395, h397, hshc, h403, hvkc, hb⟩ := vsCallsT_holds hb
  -- the bus's GKR
  simp only [List.map_cons, List.map_nil] at hgkr htab
  obtain ⟨depth, xsG, r, S3, t3, leaves, hgm, hd33, hxsG, hrunG, ht3, hrL, hvL, hzeta, hleaves,
      hretG⟩ :=
    hbg _ _ (by
      simp only [List.getD_cons_succ, List.getD_cons_zero, h192]
      exact vs_gen_pow_ne_one (by omega) (by omega)) (hC _ _ _ hgkr) hf hrows S2 ht338
  have hμd : log2Ceil (pushTotal logMem hs) = depth :=
    gen_pow_inj (by omega) (by omega) (h192.symm.trans hgm)
  simp only [List.cons.injEq, and_true] at hretG
  obtain ⟨e341, e342, e343⟩ := hretG
  -- the tables
  have hTP : Tables.TablesPre pi logMem weights r.2.1 r.2.2 rd
      [σ (.n 341), σ (.n 342), σ (.n 0), σ (.n 1), σ (.n 193), σ (.n 192), σ (.n 49), σ (.n 14),
        σ (.n 4), σ (.n 290), σ (.n 336), σ (.n 6), σ (.n 344), σ (.n 345), σ (.n 343),
        σ (.n 382), σ (.n 380), σ (.n 13)] :=
    ⟨hpi, hzeta, by rw [h192, hrL, hμd], by rw [hrL]; exact hd33, hm1, by omega, ⟨ds, hdsL, hd49⟩,
      expTablesAt_of hexp hwin, h382, hwL, hwR, h345, hvL, by rw [e343]; exact hleaves⟩
  obtain ⟨xsT, S4, rowsN, bus, claims, hrowsL, hrows14, hdims, hh31, hxsT, ⟨slots, hslL, hsl, hbp⟩,
      hT, hcl, hpool, hcew, hpiv, hctx, ht383, h384⟩ :=
    hvt pi logMem weights r.2.1 r.2.2 _ _ hTP (hC _ _ _ htab) hf hrows S3 (by rw [e341]; exact ht3)
  rw [logBytecode_eq hbl] at hbp
  have hHL := tableHeights_length hrowsL
  -- the heights are the placement's
  have eds : ds = (Tables.tableHeightsOf rowsN).map (gen ^ ·) := by
    have := readsAt_ext (by simp [hdsL, hHL]) hd49 hdims
    simpa using this
  have ehs : hs = Tables.tableHeightsOf rowsN :=
    map_gpow_inj (fun x hx ↦ by have := hhs31 x hx; omega) (fun x hx ↦ by have := hh31 x hx; omega)
      (hds.symm.trans eds)
  subst ehs eds
  -- the bus depth is the push side's
  have hdep : busDepth (Tables.layoutOf bytecode logMem rowsN) =
      log2Ceil (pushTotal logMem (Tables.tableHeightsOf rowsN)) := by
    exact (pushDepth_eq hbl logMem rowsN hrowsL).trans rfl
  -- the stack's log
  have hstk := stackLog_eq hbl logMem rowsN
  have h30 : log2Ceil (Tables.stackTotal (columnKappas logMem 19 (Tables.tableHeightsOf rowsN))) ≤
      30 := le_trans (le_max_right _ _) hM30
  -- the announced words
  have hwords : vsWords σ = eOfNat logMem :: rowsN.map eOfNat ++ [eOfNat lir] := by
    have hr : ∀ k < 6, σ (.n (vsRB (k + 1))) = eOfNat (rowsN.getD k 0) := fun k hk ↦
      loadHolds_unique (hrw k hk) (by
        have := hrows14 k (by simp [hrowsL]; omega)
        rwa [List.getElem_map, ← List.getD_eq_getElem _ 0] at this)
    obtain ⟨r0, r1, r2, r3, r4, r5, rfl⟩ :
        ∃ r0 r1 r2 r3 r4 r5, rowsN = [r0, r1, r2, r3, r4, r5] := by
      match rowsN, (hrowsL : rowsN.length = 6) with
      | [r0, r1, r2, r3, r4, r5], _ => exact ⟨_, _, _, _, _, _, rfl⟩
    rw [show vsWords σ = [σ (.n 15), σ (.n (vsRB (0 + 1))), σ (.n (vsRB (1 + 1))),
      σ (.n (vsRB (2 + 1))), σ (.n (vsRB (3 + 1))), σ (.n (vsRB (4 + 1))), σ (.n (vsRB (5 + 1))),
      σ (.n 39)] from rfl, h15, h39, hr 0 (by decide), hr 1 (by decide),
      hr 2 (by decide), hr 3 (by decide), hr 4 (by decide), hr 5 (by decide)]
    rfl
  -- `verify_shift`'s table height
  have h389 : σ (.n 389) = gen ^ (Tables.tableHeightsOf rowsN).getD opKeccak 0 := by
    refine loadHolds_unique h389l ?_
    have h6 := hdims 6 (by simp [hHL])
    rw [List.getD_eq_getElem _ _ (show opKeccak < (Tables.tableHeightsOf rowsN).length by
      simp [hHL, opKeccak])]
    simpa [opKeccak] using h6
  refine ⟨⟨{
      iv := iv, pi := pi, hiv := hiv, hpi := hpi, h8 := h8, h9 := h9,
      logMem := logMem, lir := lir, rowsN := rowsN, hrowsL := hrowsL, hh31 := hh31,
      hτ24 := hhs5, hm1 := hm1, hm30 := hm30, hl1 := hl1, hl4 := hl4, h44 := h44, h50 := h50,
      hw := hw, hwords := hwords, w197 := w197, w200 := w200, hkb := hk61, hdims := hdims,
      hP := by rw [h204]; exact hPC,
      hKB := Tables.hypKappa_holds _ (Tables.columnKappas_length _ _ _) h30,
      hst20 := by rw [hstk]; exact hM20,
      hst30 := by rw [hstk]; exact hM30,
      h203 := h203,
      h205 := by rw [hstk]; exact h205,
      h207 := by rw [hstk]; exact h207,
      z := z, v := v, nn := nn, sO := sO,
      hO := by rw [hstk]; exact hO,
      hzL := by rw [hstk]; exact hzL,
      hz := hz, hv := hv, hn212 := hn212, h276 := h276, hv276 := hv276, hnn := hnn,
      h280 := h280,
      weights := weights, S2 := S2, hwL := hwL, hwR := hwR,
      hB := by rw [hdep]; exact hBus,
      hdep20 := by rw [hdep]; exact hμ20,
      hdep34 := by rw [hdep]; exact hμ34,
      h192 := by rw [hdep]; exact h192,
      xsG := xsG, r := r, S3 := S3, hxsG := hxsG,
      hG := by rw [hdep, hμd]; exact hrunG,
      hrL := by rw [hdep, hμd]; exact hrL,
      hzeta := hzeta, h342 := e342,
      xsT := xsT, bus := bus, claims := claims, S4 := S4, slots := slots, hslL := hslL,
      hsl := hsl, hbp := hbp, hxsT := by rw [e342] at hxsT ⊢; exact hxsT,
      hT := hT _ (bytecodeAt_claimed _ _ _),
      hcl := hcl, hTP := ⟨pi, logMem, weights, r.2.1, r.2.2, hTP⟩, hpool := hpool, hcew := hcew, hpiv := hpiv, hctx := hctx, ht383 := ht383,
      h384 := h384, h389 := h389, h395 := h395, h403 := h403, hshc := hshc, h397 := h397,
      hvkc := hvkc }⟩, hb⟩

end
end LeanVM.Guest.B1.VerifySub
