/-
  LeanVM.Protocol.EndToEnd.Front.KeccakBridge

  The table seam read as the public-input phase's doom, and the Keccak phase of the verifier
  program (`keccakPhase`) specified from the public-input phase's doom to the doom ring switching
  starts from, by the Keccak reduction's specification (`KeccakGkr.gkrSpec`).
-/

module

public import LeanVM.Protocol.Verifier.Claims
public import LeanVM.Protocol.EndToEnd.Front.TablePhase
import LeanVM.Protocol.EndToEnd.Front.TableFidLeanIsaBus
public import LeanVM.Protocol.EndToEnd.Front.LayoutBridgeB
public import LeanVM.Protocol.EndToEnd.Front.KeccakLayout
public import LeanVM.Protocol.EndToEnd.Sound.Returns
public import LeanVM.Protocol.EndToEnd.Sound.Frame
public import LeanVM.Protocol.Keccak.Gkr
import LeanVM.Protocol.LeanIsa.Read
import LeanVM.Protocol.Whir.Complete.Tables
import LeanVM.Protocol.EndToEnd.Front.LayoutArith

/-!
# The Keccak phase on doom

Step 6 of `verify_execution` (`keccakPhase`, `crates/verifier/src/lib.rs`): the table's 34 claims
on the `KECCAK` output words, all at one point `inst`, leave the batch and are the Keccak
reduction's claim on the permutation's output; the reduction (`verifyKeccak`) leaves a point and 64
bit-slice claims of `q_keccak` for ring switching.

**The doom carried in.** After the table sumcheck and the public input, no candidate satisfies the
program's claims read on it (`WireHolds`: an output word's claim on the derived column, the word
of Keccak-f[1600] of the committed input; every other claim on the stack) and the Keccak predicate
at the table sumcheck's point `pt` (`M3Instance.auxAt`, which asks nothing), the output words'
claims being at `pt`'s low `τ_KECCAK` coordinates (`OutWordsAt`). `tablePost_pubPre` reads the
table seam so.

**The bridge.** Once the program's check on the words passes, `inst` is `pt`'s low coordinates
(`inst_eq`), and the words' claims are the reduction's `outClaimsTrue` (`wordHolds_iff`): the
reduction's precondition is the doom carried in. Its postcondition, the slices, with the claims
left on the stack, is the doom ring switching starts from (`KeccakOut`).
-/

namespace LeanVM.Protocol.EndToEnd.Front

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.LeanIsa CompPoly CMlPolynomialEval
open LeanVM.Protocol.EndToEnd.Sound (RetOK RetOK.ret RetOK.bind RetOK.bind_true)
open LeanVM.Protocol.TableSumcheck (Data tableOut)
open Finset
open scoped NNReal ENNReal

@[expose] public section

/-! ## The returns of the Keccak reduction -/

/-- A sumcheck returns one challenge per round. -/
theorem retOK_sumcheck (count : ℕ) : ∀ (eqs : List (Option E)) (claim : E),
    RetOK (fun r : List E × E ↦ r.1.length = eqs.length) (Verifier.sumcheck claim count eqs)
  | [], _ => RetOK.ret rfl
  | _ :: eqs, _ => RetOK.bind_true fun _ ↦ RetOK.bind_true fun _ ↦
      (retOK_sumcheck count eqs _).bind fun r hr ↦ RetOK.ret (by simp [hr])

/-- The Keccak phase returns at most the claims it receives. -/
theorem retOK_keccakPhase (claims : List Verifier.ColumnClaim) :
    RetOK (fun r : List Verifier.ColumnClaim × List E × List E ↦ r.1.length ≤ claims.length)
      (keccakPhaseClaims claims) :=
  RetOK.bind_true fun _ ↦ RetOK.bind_true fun _ ↦ RetOK.ret (List.length_filter_le _ _)

/-- `sampleN n` returns `n` challenges. -/
theorem retOK_sampleN : ∀ n : ℕ, RetOK (fun xs : List E ↦ xs.length = n)
    (VerifierProgram.sampleChallenges n)
  | 0 => RetOK.ret rfl
  | n + 1 => RetOK.bind_true fun _ ↦ (retOK_sampleN n).bind fun xs hxs ↦
      RetOK.ret (by simp [hxs])

/-- The pack rounds return one challenge per coordinate of the point. -/
theorem retOK_keccakPackRounds : ∀ (rs : List E) (value : E),
    RetOK (fun r : E × List E ↦ r.2.length = rs.length) (keccakPackRounds rs value)
  | [], _ => RetOK.ret rfl
  | _ :: rs, _ => RetOK.bind_true fun _ ↦ RetOK.bind_true fun _ ↦
      (retOK_keccakPackRounds rs _).bind fun r hr ↦ RetOK.ret (by simp [hr])

/-- A layer keeps the length of the claim's point. -/
theorem retOK_verifyKeccakLayer (step : ℕ) (claim : KeccakClaim) :
    RetOK (fun c : KeccakClaim ↦ c.point.length = claim.point.length)
      (verifyKeccakLayer step claim) := by
  rw [verifyKeccakLayer_packed]
  unfold verifyKeccakLayerPacked
  refine RetOK.bind_true fun _ ↦ RetOK.bind_true fun _ ↦ RetOK.bind_true fun _ ↦
    RetOK.bind_true fun _ ↦ ?_
  refine (retOK_keccakPackRounds _ _).bind fun r hr ↦ ?_
  obtain ⟨value, point⟩ := r
  refine RetOK.bind_true fun r ↦ ?_
  obtain ⟨localPoint, value'⟩ := r
  exact RetOK.bind_true fun _ ↦ RetOK.bind_true fun _ ↦ RetOK.bind_true fun _ ↦
    RetOK.bind_true fun _ ↦ RetOK.ret hr

/-- The layers keep the length of the claim's point. -/
theorem retOK_keccakLayers : ∀ (steps : List ℕ) (claim : KeccakClaim),
    RetOK (fun c : KeccakClaim ↦ c.point.length = claim.point.length)
      (keccakLayers steps claim)
  | [], _ => RetOK.ret rfl
  | _ :: steps, _ => (retOK_verifyKeccakLayer _ _).bind fun c hc ↦
      (retOK_keccakLayers steps c).mono fun _ h ↦ h.trans hc

/-- **The Keccak reduction's point and slices**: the point it leaves for ring switching has
`|inst| + 5` coordinates, and it leaves 64 slices, when `inst` has at least four. -/
theorem retOK_verifyKeccak_point (inst output : List E) (hi : 4 ≤ inst.length) :
    RetOK (fun r : List E × List E ↦ r.1.length = inst.length + 5 ∧ r.2.length = 64)
      (verifyKeccak inst output) := by
  unfold verifyKeccak
  refine RetOK.bind_true fun _ ↦ (retOK_sampleN _).bind fun _ _ ↦ ?_
  refine (retOK_keccakLayers _ _).bind fun claim hclaim ↦ ?_
  refine (retOK_sumcheck 3 _ _).bind fun r hr ↦ ?_
  obtain ⟨low, v⟩ := r
  refine (retOK_sumcheck 3 _ _).bind fun r hr' ↦ ?_
  obtain ⟨slot, v'⟩ := r
  refine (RetOK.readN _).bind fun slices hs ↦ RetOK.bind_true fun _ ↦ RetOK.ret ⟨?_, hs⟩
  simp only [List.length_append, List.length_replicate] at hr hr' ⊢
  rw [hclaim]
  simp only [keccakFirstClaim, List.length_drop]
  rw [hr, hr', show keccakLaneBits = 5 from rfl]
  omega

/-! ## Equality weights -/

/-- The cube point of `x` on `n + 1` coordinates: bit `0`, then the cube point of `x / 2`. -/
theorem boolPoint_succ (n x : ℕ) :
    boolPoint (n + 1) x = (if x.testBit 0 then 1 else 0) :: boolPoint n (x / 2) := by
  simp only [boolPoint, List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1
  refine List.map_congr_left fun i _ ↦ ?_
  simp [Nat.testBit_succ]

/-- `eq_eval` at the cube point of `x` is the Keccak reduction's equality weight of `x`. -/
theorem eqAt_eq_eqEval : ∀ (pt : List E) (x : ℕ),
    KeccakGkr.eqAt pt x = eqEval pt (boolPoint pt.length x)
  | [], x => by simp [eqEval]
  | r :: rs, x => by
    rw [KeccakGkr.eqAt_cons, eqAt_eq_eqEval rs (x / 2), List.length_cons, boolPoint_succ,
      eqEval_eq_list_prod, eqEval_eq_list_prod, List.zipWith_cons_cons, List.prod_cons,
      Nat.testBit_zero]
    congr 1
    by_cases h : x % 2 = 1
    · simp only [h, ↓reduceIte, decide_true]
      rw [add_comm 1 r, add_assoc, CharTwo.add_self_eq_zero, add_zero]
    · simp [h]

/-- The table sumcheck's zero test weighs as the Keccak reduction (characteristic two). -/
theorem keccakZero_eqAt : ∀ (pt : List E) (x : ℕ), KeccakZero.eqAt pt x = KeccakGkr.eqAt pt x
  | [], _ => rfl
  | r :: rs, x => by
    rw [KeccakZero.eqAt, KeccakGkr.eqAt_cons, keccakZero_eqAt rs, CharTwo.sub_eq_add]

/-- **A column's extension** is the sum of its cells weighted by the equality weights of the
point. -/
theorem eval₂Mle_eq_sum_eqAt {n : ℕ} (v : Vector K (2 ^ n)) (z : Vector E n) :
    eval₂Mle v (algebraMap K E) z =
      ∑ x ∈ range (2 ^ n), KeccakGkr.eqAt z.toList x * ofK (v.getD x 0) := by
  rw [← sum_eqEval_mul z ⟨v⟩, Finset.sum_range]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [eqAt_eq_eqEval, Vector.length_toList]

/-! ## `q_keccak` on a candidate -/

section Reading

variable (prog : LeanIsaProgram) (s : Sizes)

/-- `q_keccak`'s words on a candidate are its reading's cells past `QKECCAK`'s offset. -/
theorem qkOf_eq (q : Column (verifierLayout prog s).stackLog) (n : ℕ) :
    qkOf (verifierLayout prog s) q n =
      (toI prog s q).values.toArray.getD ((blocks prog s).offset (keccakBlock prog s) + n) 0 := by
  unfold qkOf
  rw [placement_qkeccak]
  rfl

/-- Word `x` of slot `slot` of the Keccak region of a candidate's reading is `q_keccak`'s word
`x + 2^τ · slot`. -/
theorem word_eq_qkOf (q : Column (verifierLayout prog s).stackLog) (slot : ℕ) (hslot : slot < 32)
    (x : Fin (2 ^ s.τ 5)) :
    (keccakRegion prog s).word ((leanIsaInstance prog s).keccakColumn (keccakRegion prog s)
        (toI prog s q)) slot x =
      qkOf (verifierLayout prog s) q (x.val + 2 ^ s.τ 5 * slot) := by
  have hlt := (blocks prog s).offset_add_pow_le_total (keccakBlock prog s)
  have hfit := blocks_fits prog s
  have h1 := slot_lt x slot hslot
  have h2 : 2 ^ (s.τ 5 + 5) = 2 ^ (blocks prog s).size (keccakBlock prog s) := by
    rw [size_keccakBlock]
  rw [word_keccakColumn prog s _ slot hslot, qkOf_eq, Array.getD_eq_getD_getElem?,
    Array.getElem?_eq_getElem (by rw [Vector.size_toArray]; omega), Option.getD_some]
  simp only [Vector.getElem_toArray]
  congr 1
  omega

/-- The input state of the Keccak region of a candidate's reading is the Keccak reduction's
`inState` of `q_keccak`. -/
theorem state_eq_inState (q : Column (verifierLayout prog s).stackLog) (x : Fin (2 ^ s.τ 5)) :
    (keccakRegion prog s).state ((leanIsaInstance prog s).keccakColumn (keccakRegion prog s)
        (toI prog s q)) 0 x =
      KeccakGkr.inState (s.τ 5) (qkOf (verifierLayout prog s) q) x.val := by
  unfold KeccakRegion.state laneState KeccakGkr.inState
  exact congrArg Vector.ofFn (funext fun l ↦ by
    simp only [Nat.zero_add]
    exact congrArg K.lane (word_eq_qkOf prog s q l (by omega) x))

/-- Cell `x` of a derived output word of a candidate's reading is that word of Keccak-f[1600] of
the input state `q_keccak` holds at step `x`. -/
theorem outCol_getD (q : Column (verifierLayout prog s).stackLog) (v : Fin 34) {x : ℕ}
    (hx : x < 2 ^ s.τ 5) :
    ((leanIsaInstance prog s).column (toI prog s q) (outCol v)).values.getD x 0 =
      KeccakGkr.outWord (keccakF1600
        (KeccakGkr.inState (s.τ 5) (qkOf (verifierLayout prog s) q) x)) v := by
  have h := column_outCol prog s (toI prog s q) v ⟨x, hx⟩
  rw [state_eq_inState prog s q] at h
  rw [Vector.getD, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem
    (by rw [Vector.size_toArray]; exact hx), Option.getD_some]
  exact h

/-- The global column of output word `v` is `115 + v`. -/
theorem refCol_outCol (v : Fin 34) : refCol (outCol v) = 115 + v.val := by
  rw [outCol, refCol_opIdx 5, show globalColumnBases.getD ((5 : Fin 6) : ℕ) 0 = 66 by decide]
  dsimp only
  omega

/-- **A word's claim is the Keccak reduction's output claim**: the program's claim on output word
`v` at `inst` (on `τ_KECCAK` coordinates) holds of a candidate, read on the derived column, exactly
when the extension over the steps of word `v` of Keccak-f[1600] of the committed input is the
claimed value. -/
theorem wordHolds_iff (q : Column (verifierLayout prog s).stackLog) (v : Fin 34) (inst : List E)
    (hi : inst.length = s.τ 5) (val : E) :
    WireHolds prog s ⟨115 + v.val, inst, val⟩ q ↔
      KeccakGkr.stepMle (s.τ 5) inst (fun x ↦ KeccakGkr.outWord (keccakF1600
        (KeccakGkr.inState (s.τ 5) (qkOf (verifierLayout prog s) q) x)) v) = val := by
  let z : Vector E (s.τ 5) := ⟨inst.toArray, by simpa using hi⟩
  have hz : z.toList = inst := by simp [z]
  have h := wireHolds_iff prog s (outCol v) z val q
  rw [refCol_outCol] at h
  refine (show WireHolds prog s ⟨115 + v.val, inst, val⟩ q ↔ _ from h).trans ?_
  have hs : ∀ x ∈ range (2 ^ s.τ 5), KeccakGkr.eqAt inst x *
      ofK (((leanIsaInstance prog s).column (toI prog s q) (outCol v)).values.getD x 0) =
      KeccakGkr.eqAt inst x * ofK (KeccakGkr.outWord (keccakF1600
        (KeccakGkr.inState (s.τ 5) (qkOf (verifierLayout prog s) q) x)) v) :=
    fun x hx ↦ by rw [outCol_getD prog s q v (Finset.mem_range.1 hx)]
  have hsum := (eval₂Mle_eq_sum_eqAt
    (((leanIsaInstance prog s).column (toI prog s q) (outCol v)).values) z).trans
    ((congrArg (fun p ↦ ∑ x ∈ range (2 ^ s.τ 5), KeccakGkr.eqAt p x *
      ofK (((leanIsaInstance prog s).column (toI prog s q) (outCol v)).values.getD x 0)) hz).trans
      (Finset.sum_congr rfl hs))
  constructor
  · intro h'
    exact hsum.symm.trans h'
  · intro h'
    exact hsum.trans h'

/-- Cell `n` of `QKECCAK` of a candidate's reading is `q_keccak`'s word `n`. -/
theorem keccakCol_getD (q : Column (verifierLayout prog s).stackLog) {n : ℕ}
    (hn : n < 2 ^ (s.τ 5 + 5)) :
    ((leanIsaInstance prog s).column (toI prog s q) keccakCol).values.getD n 0 =
      qkOf (verifierLayout prog s) q n := by
  have hlt := (blocks prog s).offset_add_pow_le_total (keccakBlock prog s)
  have hfit := blocks_fits prog s
  have h2 : 2 ^ (s.τ 5 + 5) = 2 ^ (blocks prog s).size (keccakBlock prog s) := by
    rw [size_keccakBlock]
  have h := column_committed prog s (toI prog s q) keccakCol not_isVirtual_keccakCol ⟨n, hn⟩
  rw [Vector.getD, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem
    (by rw [Vector.size_toArray]; exact hn), Option.getD_some, qkOf_eq,
    Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem
      (by rw [Vector.size_toArray]; unfold leanIsaμ at hfit ⊢; omega), Option.getD_some]
  refine h.trans ?_
  simp only [Vector.getElem_toArray]
  congr 1
  rw [Nat.add_comm]
  rfl

end Reading

/-! ## The table seam as the public input's doom -/

section TablePub

variable (prog : LeanIsaProgram) (s : Sizes)

/-- The program's claims hold claims on all 34 output words at the low `τ_KECCAK` coordinates of
the point `pt`. -/
def OutWordsAt (claims : List Verifier.ColumnClaim) (pt : List E) : Prop :=
  ∀ v : Fin 34, ∃ val, (⟨115 + v.val, pt.take (s.τ 5), val⟩ : Verifier.ColumnClaim) ∈ claims

/-- The `KECCAK` table is a sumcheck table. -/
theorem keccak_sumcheckTable : (leanIsaInstance prog s).SumcheckTable (opIdx 5) :=
  sumcheckTable_opIdx (fl := some (keccakRegion prog s)) prog s 5

/-- The table sumcheck's output holds a claim on every output word at the point's low `τ_KECCAK`
coordinates. -/
theorem outWord_mem_tableOut (st : SumcheckRound.Stmt (Data (leanIsaInstance prog s)) E
      (leanIsaInstance prog s).τmax)
    (v : Vector E (leanIsaInstance prog s).tableColumns) (l : Fin 34) :
    ∃ c ∈ (tableOut (leanIsaInstance prog s) st v).2.columns.toList,
      refCol c.col = 115 + l.val ∧ c.point.toList = st.2.1.reverse.toList.take (s.τ 5) := by
  let j : (leanIsaInstance prog s).SumcheckTables := ⟨opIdx 5, keccak_sumcheckTable prog s⟩
  let i : Fin ((leanIsaInstance prog s).width j.1) := (outCol l).2
  let k := TableSumcheck.columnPos (leanIsaInstance prog s) ⟨j, i⟩
  have hk : (TableSumcheck.finalClaims (leanIsaInstance prog s) st.2.1.reverse v)[k] =
      TableSumcheck.finalClaim (leanIsaInstance prog s) st.2.1.reverse v k := by
    simp [TableSumcheck.finalClaims]
  refine ⟨(TableSumcheck.finalClaims (leanIsaInstance prog s) st.2.1.reverse v)[k], ?_, ?_, ?_⟩
  · simp only [tableOut, Vector.toList_append, List.mem_append]
    exact Or.inr (Vector.mem_toList_iff.mpr (Vector.getElem_mem _))
  · rw [hk, ← refCol_outCol l]
    simp only [TableSumcheck.finalClaim, k]
    rw [Equiv.symm_apply_apply]
    rfl
  · rw [hk]
    simp only [TableSumcheck.finalClaim, k, Equiv.symm_apply_apply, M3Instance.lowPoint,
      Vector.toList_cast, Vector.toList_take]
    rfl

/-- **The table seam on the wire is the public-input phase's doom**: at the verifier's layout,
if the table seam holds of no candidate at the protocol's output, then, at the table sumcheck's
point `pt`, no candidate of `C` satisfies the program's claims read on it (`WireHolds`), the public
lines and the Keccak predicate at `pt`, `C` being read off the same commitment; and the program's
claims hold claims on every output word at `pt`'s low `τ_KECCAK` coordinates. -/
theorem tablePost_pubPre (cands' : Word → Set (∀ i, TheOracle (leanIsaInstance prog s) i))
    (input' : PublicInput) (C : List Ev → Set (Column (verifierLayout prog s).stackLog))
    (hC : ∀ h q, q ∈ C h → ∀ W, firstWord h = some W → (fun _ ↦ toI prog s q) ∈ cands' W)
    (claims : List Verifier.ColumnClaim) (h : List Ev)
    (hpost : TablePost (leanIsaInstance prog s) cands' input' refCol claims h) :
    ∃ pt : Vector E (leanIsaInstance prog s).τmax, OutWordsAt s claims pt.toList ∧
      PubPre prog s (verifierLayout prog s) C (toI prog s) (WireHolds prog s) claims input' pt h := by
  obtain ⟨W, tout, hW, hR, hin, hcl, st, v, rfl⟩ := hpost
  refine ⟨st.2.1.reverse, fun l ↦ ?_, ?_⟩
  · obtain ⟨c, hc, hcol, hpt⟩ := outWord_mem_tableOut prog s st v l
    refine ⟨c.value, ?_⟩
    have := hcl c hc
    rw [hcol, hpt] at this
    exact this
  · rintro q hq ⟨hcols, hpl, haux⟩
    refine hR _ (hC h q hq W hW) ⟨fun c hc ↦ ?_, by rw [hin]; exact hpl, haux⟩
    exact (wireHolds_iff prog s c.col c.point c.value q).mp (hcols _ (hcl c hc))

end TablePub

/-! ## The Keccak phase -/

section Phase

variable (prog : LeanIsaProgram) (s : Sizes) (C : List Ev → Set (Column (verifierLayout prog
    s).stackLog))

/-- **The Keccak phase's precondition**: at some point `pt` of the table sumcheck at whose low
`τ_KECCAK` coordinates the claims hold claims on every output word, no candidate satisfies the
claims read on it (`WireHolds`) and the Keccak predicate at `pt`. -/
def KeccakPre (claims : List Verifier.ColumnClaim) (h : List Ev) : Prop :=
  ∃ pt : Vector E (leanIsaInstance prog s).τmax, OutWordsAt s claims pt.toList ∧
    Doomed C (fun q ↦ ClaimsHoldBy (WireHolds prog s) claims q ∧
      (leanIsaInstance prog s).auxAt pt.toList (toI prog s q)) h

/-- **The Keccak phase's postcondition**, ring switching's precondition: the point has
`τ_KECCAK + 5` coordinates and there are 64 slices, and no candidate satisfies the claims left on
the stack and the slices of its `q_keccak`. -/
def KeccakOut (r : List Verifier.ColumnClaim × List E × List E) (h : List Ev) : Prop :=
  (r.2.1.length = s.τ 5 + 5 ∧ r.2.2.length = 64) ∧
    Doomed C (fun q ↦ ColumnClaimsHold (verifierLayout prog s) r.1 q ∧
      KeccakGkr.slicesTrue (s.τ 5) (qkOf (verifierLayout prog s) q) r.2.1 r.2.2) h

/-- The output words' claims of a claim list. -/
abbrev lanesOf (claims : List Verifier.ColumnClaim) : List Verifier.ColumnClaim :=
  claims.filter fun c ↦ c.column ∈ keccakOutputColumns

/-- The program's check on the words. -/
abbrev LanesOk (claims : List Verifier.ColumnClaim) : Prop :=
  (lanesOf claims).map (·.column) = keccakOutputColumns ∧
    ∀ c ∈ lanesOf claims, c.point = ((lanesOf claims).headD default).point

/-- The Keccak phase is the check on the words, then the reduction on them. -/
theorem keccakPhase_eq (claims : List Verifier.ColumnClaim) :
    keccakPhaseClaims claims = (VerifierProgram.require (LanesOk claims)).bind fun _ ↦
      (verifyKeccak ((lanesOf claims).headD default).point
        ((lanesOf claims).map (·.value))).bind fun r ↦
        VerifierProgram.ret (claims.filter (fun c ↦ c.column ∉ keccakOutputColumns), r.1, r.2) :=
  rfl

/-- Once the check passes, the words' common point is the low `τ_KECCAK` coordinates of `pt`. -/
theorem inst_eq {claims : List Verifier.ColumnClaim} {pt : List E} (hok : LanesOk claims)
    (hout : OutWordsAt s claims pt) :
    ((lanesOf claims).headD default).point = pt.take (s.τ 5) := by
  obtain ⟨v, hv⟩ := hout 0
  have hmem : (⟨115 + (0 : Fin 34).val, pt.take (s.τ 5), v⟩ : Verifier.ColumnClaim) ∈
      lanesOf claims := by
    rw [List.mem_filter]
    refine ⟨hv, ?_⟩
    simp [keccakOutputColumns_eq]
  exact (hok.2 _ hmem).symm

/-- The words are 34. -/
theorem length_lanesOf {claims : List Verifier.ColumnClaim} (hok : LanesOk claims) :
    (lanesOf claims).length = 34 := by
  have := congrArg List.length hok.1
  rw [List.length_map, keccakOutputColumns_eq] at this
  simpa using this

/-- The column of word `i` is `115 + i`. -/
theorem column_lanesOf {claims : List Verifier.ColumnClaim} (hok : LanesOk claims) (i : ℕ)
    (hi : i < (lanesOf claims).length) : ((lanesOf claims)[i]).column = 115 + i := by
  have h := congrArg (·[i]?) hok.1
  simp only [List.getElem?_map, List.getElem?_eq_getElem hi, keccakOutputColumns_eq,
    Option.map_some] at h
  rw [List.getElem?_range (by rw [length_lanesOf hok] at hi; exact hi)] at h
  simpa using h

/-- **The doom carried in is the reduction's precondition**: once the check on the words passes,
a candidate satisfying the reduction's output claims and the claims off the words satisfies the
claims and the Keccak predicate at `pt`. -/
theorem gkrPre_of_keccakPre {claims : List Verifier.ColumnClaim} {h : List Ev}
    (hpre : KeccakPre prog s C claims h) (hok : LanesOk claims) :
    Doomed C (fun q ↦ KeccakGkr.outClaimsTrue (s.τ 5) (qkOf (verifierLayout prog s) q)
        ((lanesOf claims).headD default).point ((lanesOf claims).map (·.value)) ∧
      ColumnClaimsHold (verifierLayout prog s)
        (claims.filter fun c ↦ c.column ∉ keccakOutputColumns) q) h := by
  obtain ⟨pt, hout, hdoom⟩ := hpre
  have hinst := inst_eq s hok hout
  have hτ : s.τ 5 ≤ (leanIsaInstance prog s).τmax :=
    (leanIsaInstance prog s).τ_le_τmax ⟨opIdx 5, keccak_sumcheckTable prog s⟩
  have hil : ((lanesOf claims).headD default).point.length = s.τ 5 := by
    rw [hinst]; simpa using hτ
  intro q hq ⟨hout', hR⟩
  refine hdoom q hq ⟨fun c hc ↦ ?_, M3Instance.auxAt_of_aux _ (fun _ _ ↦ trivial) _⟩
  by_cases hm : c.column ∈ keccakOutputColumns
  · have hcl : c ∈ lanesOf claims := List.mem_filter.mpr ⟨hc, by simpa using hm⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hcl
    have hi34 : i < 34 := by rw [length_lanesOf hok] at hi; exact hi
    have hcol := column_lanesOf hok i hi
    have hpt := hok.2 _ hcl
    have hval : ((lanesOf claims).map (·.value)).getD i 0 = ((lanesOf claims)[i]).value := by
      simp [hi]
    have e : (lanesOf claims)[i] = ⟨115 + (⟨i, hi34⟩ : Fin 34).val,
        ((lanesOf claims).headD default).point, ((lanesOf claims)[i]).value⟩ := by
      rw [← hcol, ← hpt]
    rw [e, wordHolds_iff prog s q ⟨i, hi34⟩ _ hil]
    exact (hout' i (by rw [KeccakGkr.keccakOutputWords_eq]; exact hi34)).trans hval
  · rw [wireHolds_of_not_mem prog s hm]
    exact hR c (List.mem_filter.mpr ⟨hc, by simpa using hm⟩)

open Classical in
/-- **The Keccak phase's specification**: from the doom the table sumcheck and the public input
leave (`KeccakPre`) to the doom ring switching starts from (`KeccakOut`), by the Keccak
reduction's specification (`KeccakGkr.gkrSpec`): lead `L₀ · 6/|E|` (the output word's challenges,
after a grind of zero bits), the evaluation points `L₀ · 46/|E|` after their grinds (`h46`), every
other group at most `L₀ · 3/|E|` (`h3`). -/
noncomputable def keccakPhaseSpec (hst : Stable C) {L₀ : ℕ} (hcard : ∀ h, (C h).ncard ≤ L₀)
    {εmax T : ℝ≥0∞} (hT : T ≤ εmax)
    (h46 : (2 : ℝ≥0∞)⁻¹ ^ grindingBits (productBits - 1) * ((L₀ : ℝ≥0∞) * KeccakGkr.errE 46) ≤
      εmax)
    (h3 : (L₀ : ℝ≥0∞) * KeccakGkr.errE 3 ≤ εmax) (claims : List Verifier.ColumnClaim) :
    Spec (keccakPhaseClaims claims) (KeccakPre prog s C claims)
      (KeccakOut prog s C) εmax ((L₀ : ℝ≥0∞) * KeccakGkr.errE 6) T :=
  haveI := finite_column (verifierLayout prog s).stackLog
  have hP : s.τ 5 - 4 + 4 = s.τ 5 := by
    have := s.minSteps_le
    simp only [keccakMinStepsLog] at this
    omega
  let inst := ((lanesOf claims).headD default).point
  let output := (lanesOf claims).map (·.value)
  let claims' := claims.filter fun c ↦ c.column ∉ keccakOutputColumns
  let qk := qkOf (verifierLayout prog s)
  let R := fun q ↦ ColumnClaimsHold (verifierLayout prog s) claims' q
  Spec.congr (keccakPhase_eq claims).symm <|
  (Spec.require (Post := fun _ h ↦ LanesOk claims ∧ KeccakPre prog s C claims h)
      (fun _ hp hc ↦ ⟨hc, hp⟩)).bind' fun _ ↦
  if hi : inst.length = s.τ 5 - 4 + 4 then
    if ho : output.length = keccakOutputWords then
      ((Sound.Spec.retInv ((KeccakGkr.gkrSpec hst hcard R qk (s.τ 5 - 4) hi ho hT h46 h3).mono
          (Pre' := fun h ↦ LanesOk claims ∧ KeccakPre prog s C claims h)
          (fun h hp ↦ by rw [hP]; exact gkrPre_of_keccakPre prog s C hp.2 hp.1)
          (fun _ _ hq ↦ hq) le_rfl le_rfl le_rfl)
        (fun r ↦ r.1.length = inst.length + 5 ∧ r.2.length = 64)
        (fun l r hl ↦ retOK_verifyKeccak_point _ _ (by omega) l r hl)).bind' fun r ↦
        (Spec.ret (Post := KeccakOut prog s C) (claims', r.1, r.2)).mono
          (fun h ⟨hpost, hpl, hsl⟩ ↦ by
            rw [hi, hP] at hpl
            refine ⟨⟨hpl, hsl⟩, fun q hq ⟨hcl, hsq⟩ ↦ hpost q hq ⟨?_, hcl⟩⟩
            rw [hP]; exact hsq)
          (fun _ _ h ↦ h) le_rfl le_rfl le_rfl)
    else specOfFalse fun _ hp ↦ ho (by
      simp [output, length_lanesOf hp.1, KeccakGkr.keccakOutputWords_eq])
  else specOfFalse fun _ hp ↦ by
    obtain ⟨pt, hout, -⟩ := hp.2
    have hτ' : s.τ 5 ≤ (leanIsaInstance prog s).τmax :=
      (leanIsaInstance prog s).τ_le_τmax ⟨opIdx 5, keccak_sumcheckTable prog s⟩
    refine hi ?_
    rw [hP]
    show ((lanesOf claims).headD default).point.length = s.τ 5
    rw [inst_eq s hp.1 hout]
    simpa using hτ'

end Phase

end
end LeanVM.Protocol.EndToEnd.Front
