/-
  LeanVM.Guest.B1.Sig.XmssPops

  `verify_lean_xmss`, inline in `main_loop2`, completes popping its signature's hints: the honest
  pieces' pops, together, are the hint generator's pushes stream by stream.
-/

module

public import LeanVM.Guest.B1.Sig.XmssPopsSpec
public import LeanVM.Guest.B1.Sig.XmssComplete
public import LeanVM.Guest.B1.Sig.XmssHonest
public import LeanVM.Guest.Hints
import LeanVM.Guest.B1.Sig.XmssHonestPath
import LeanVM.Guest.B1.Sig.XmssPops0
import LeanVM.Guest.B1.Sig.XmssPopsW
import LeanVM.Protocol.Verifier.Load
import LeanVM.Guest.Value.Bits

/-!
# `verify_lean_xmss` pops its hints

Each piece of the check's segment pops what `xPopSpec` names (`x_pops`, the kernel's checks of
`XmssPops0` and `XmssPopsW`; `Map.piecePopsOk_none`, `Map.piecePopsOk_some`). Under the honest
names (`LxInput.val`), the arms the dispatches take are the digest's base-64 digits, the leaf
index's low bit and its windows, so the pieces together pop `xSegPops`: the index's shifts, the
randomizer's cells, the digit groups' words, each chain's start, each level's sibling.

* `LxInput.piece_fallPops`, `LxInput.seg_fallPops`: the segment pops `xSegPops` under `lxMap.sig`
  of the honest names;
* `valueCells_eq`, `xmssHints_shifts`, `xmssHints_digits`: the hint generator's entries, as the
  guest's cells;
* `xSegPops_sameStreams`: `xSegPops` are `Hints.xmssHints`, stream by stream;
* `verify_lean_xmss_complete_pops`: the check completes, and on every valuation agreeing with the
  completing one below its end it pops `xSegPops`.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref
open LeanVM.Guest.Memory LeanVM.Guest.Value LeanVM.Guest.Value.Keccak LeanVM.Protocol.Verifier
open HashSig LeanXmss

@[expose] public section

/-! ## The checks -/

theorem x_pops {i : ℕ} (hi : i < 32) : xPopsOk i = true := by
  interval_cases i
  exacts [x_pops_0, x_pops_1, x_pops_2, x_pops_3, x_pops_4, x_pops_5, x_pops_6, x_pops_7,
    x_pops_8, x_pops_9, x_pops_10, x_pops_11, x_pops_12, x_pops_13, x_pops_14, x_pops_15,
    x_pops_16, x_pops_17, x_pops_18, x_pops_19, x_pops_20, x_pops_21, x_pops_22, x_pops_23,
    x_pops_24, x_pops_25, x_pops_26, x_pops_27, x_pops_28, x_pops_29, x_pops_30, x_pops_31]

/-! ## Lists -/

private theorem flatMap_congr' {α β : Type} {l : List α} {f g : α → List β} (h : ∀ x ∈ l, f x = g x) :
    l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons, List.flatMap_cons, h a List.mem_cons_self,
      ih fun x hx => h x (List.mem_cons_of_mem _ hx)]

/-- Blocks of `b` consecutive indices, `a` of them, are the first `b a` indices. -/
private theorem flatMap_range_mul {β : Type} (b : ℕ) (g : ℕ → β) :
    ∀ a, (List.range a).flatMap (fun p => (List.range b).map fun r => g (b * p + r)) = (List.range (b * a)).map g
  | 0 => by simp
  | a + 1 => by
    rw [List.range_succ, List.flatMap_append, flatMap_range_mul b g a, List.flatMap_singleton,
      Nat.mul_succ, List.range_add, List.map_append, List.map_map]
    rfl

private theorem map_finRange_val {α : Type} (n : ℕ) (f : ℕ → α) :
    (List.finRange n).map (fun i => f i.val) = (List.range n).map f :=
  List.ext_getElem (by simp) (fun _ _ _ => by simp)

private theorem getD_map_range {α : Type} {n k : ℕ} (f : ℕ → List α) (hk : k < n) :
    ((List.range n).map f).getD k [] = f k := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk, Option.map_some,
    Option.getD_some]

/-! ## The segment's pops -/

/-- A value's two cells, the words of its entry. -/
def cellsOfValue (v : Digest) : List E := [(valueCellsOf v).1, (valueCellsOf v).2]

/-- **What the check pops** for the signature `sig` of `m` under `pk`: the leaf index's shifts, the
randomizer, the digit groups' words, the chains' starts by group and the siblings by window. -/
noncomputable def xSegPops (pk : PublicKeyFields) (m : Message) (sig : SignatureFields) : List Pop :=
  let X : LxInput := ⟨pk, m, sig⟩
  [("lx_index", (List.range 5).map X.his), ("randomizer", cellsOfValue sig.randomizer),
      ("lx_digits", (List.range 24).map fun p => ofK (addressOfIndex (X.arm p)))] ++
    (List.range 24).flatMap (fun p => (List.range 3).map fun r =>
      ("chain_starts", cellsOfValue (X.start (3 * p + r)))) ++
    (List.range 5).flatMap fun w => (List.range (lxLevels w)).map fun r => ("lx_path", cellsOfValue (X.sib w r))

namespace LxInput

variable (X : LxInput) {rd : Reader} {pre : ℕ → E}

/-- The arm piece `i`'s dispatch takes, honestly: digit group `i - 1`'s, the leaf's side (piece
`25`), window `i - 26`'s. -/
noncomputable def pieceArm (i : ℕ) : ℕ := if i ≤ 24 then X.arm (i - 1) else if i = 25 then X.K 5 else X.K (i - 26)

/-- What piece `i` pops under the honest names. -/
noncomputable def piecePops (rd : Reader) (pre : ℕ → E) (i : ℕ) : List Pop :=
  match (xPopSpec i).sel with
  | none => popsOf (X.val rd pre) (xPopSpec i).pre
  | some (_, as) => popsOf (X.val rd pre) (xPopSpec i).pre ++ popsOf (X.val rd pre) (as.getD (X.pieceArm i) [])

/-- **Piece `i` pops its honest entries.** -/
theorem piece_fallPops {rd' : Reader} {i : ℕ} (hi : i < 32) :
    FallPops rd' (lxMap.sig (X.val rd pre)) (xP i) (X.piecePops rd pre i) := by
  have hc := x_pops hi
  unfold piecePops
  rcases (show i = 0 ∨ (1 ≤ i ∧ i ≤ 24) ∨ i = 25 ∨ (26 ≤ i ∧ i ≤ 30) ∨ i = 31 by omega)
    with h | h | h | h | h
  · subst h
    exact Map.piecePopsOk_none hc rfl
  · have hs : (xPopSpec i).sel = some (.v (.grp (i - 1)), (List.range 64).map (xGroupPops (i - 1))) := by
      simp [xPopSpec, show i ≠ 0 by omega, h.2]
    rw [hs]
    refine Map.piecePopsOk_some hc hs (by simp [pieceArm, h.2]; exact X.arm_lt _) ?_ ?_
    · have := X.arm_lt (i - 1); simp only [pieceArm, h.2, ite_true]; omega
    · simp [Tm.eval, val, pieceArm, h.2]
  · subst h
    have hs : (xPopSpec 25).sel = some (.v (.win 5), [[], []]) := rfl
    have hK : X.K 5 < 2 := by simp [K]; omega
    rw [hs]
    exact Map.piecePopsOk_some hc hs (by simpa [pieceArm] using hK) (by simp [pieceArm]; omega)
      (by simp [Tm.eval, val, pieceArm])
  · have hw : i - 26 < 5 := by omega
    have hs : (xPopSpec i).sel =
        some (.v (.win (i - 26)), (List.range (lxWinArms (i - 26))).map (xWindowPops (i - 26))) := by
      simp [xPopSpec, show i ≠ 0 by omega, show ¬ i ≤ 24 by omega, show i ≠ 25 by omega, h.2]
    have hK := X.K_lt hw
    have hA : lxWinArms (i - 26) = 2 ^ (lxLevels (i - 26) + if i - 26 = 4 then 0 else 1) := by
      simp [lxWinArms, show i - 26 ≠ 5 by omega]
    have hle : 2 ^ (lxLevels (i - 26) + if i - 26 = 4 then 0 else 1) ≤ 256 := by
      unfold lxLevels; split_ifs <;> norm_num
    rw [hs]
    refine Map.piecePopsOk_some hc hs ?_ ?_ ?_
    · simp only [List.length_map, List.length_range, pieceArm, show ¬ i ≤ 24 by omega,
        show i ≠ 25 by omega, ite_false, hA]
      exact hK
    · simp only [pieceArm, show ¬ i ≤ 24 by omega, show i ≠ 25 by omega, ite_false]; omega
    · simp [Tm.eval, val, pieceArm, show ¬ i ≤ 24 by omega, show i ≠ 25 by omega]
  · subst h
    exact Map.piecePopsOk_none hc rfl

private theorem fallPops_flatten {rd' : Reader} {σ : Val} : ∀ (P : List (List Stmt)) (f : ℕ → List Pop),
    (∀ i < P.length, FallPops rd' σ (P.getD i []) (f i)) →
      FallPops rd' σ P.flatten ((List.range P.length).flatMap f)
  | [], _, _ => FallPops.nil
  | a :: P, f, h => by
    rw [List.flatten_cons, List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
    exact (h 0 (by simp)).append (fallPops_flatten P (fun i => f (i + 1)) fun i hi => by
      simpa using h (i + 1) (by simp; omega))

/-- **The segment pops its pieces' honest entries.** -/
theorem seg_fallPops {rd' : Reader} :
    FallPops rd' (lxMap.sig (X.val rd pre)) xSeg ((List.range 32).flatMap (X.piecePops rd pre)) := by
  have h := fallPops_flatten (rd' := rd') (cutAt xCuts xSeg) (X.piecePops rd pre) fun i hi =>
    X.piece_fallPops (rd := rd) (pre := pre) (i := i) (by rw [length_cutAt] at hi; exact hi)
  rwa [flatten_cutAt, length_cutAt] at h

/-- **The honest pieces pop `xSegPops`.** -/
theorem piecePops_eq : (List.range 32).flatMap (X.piecePops rd pre) = xSegPops X.pk X.m X.sig := by
  have hr : List.range 32 = [0] ++ (List.range 24).map (· + 1) ++ [25] ++ (List.range 5).map (· + 26) ++ [31] := by
    decide
  rw [hr]
  simp only [List.flatMap_append, List.flatMap_singleton, List.flatMap_map]
  have h0 : X.piecePops rd pre 0 = [("lx_index", (List.range 5).map X.his),
      ("randomizer", cellsOfValue X.sig.randomizer),
      ("lx_digits", (List.range 24).map fun p => ofK (addressOfIndex (X.arm p)))] := by
    simp [piecePops, xPopSpec, xProloguePops, popsOf, val, cellsOfValue, Function.comp_def]
  have hg : ∀ p ∈ List.range 24, X.piecePops rd pre (p + 1) =
      (List.range 3).map fun r => ("chain_starts", cellsOfValue (X.start (3 * p + r))) := by
    intro p hp
    have hp := List.mem_range.mp hp
    simp only [piecePops, xPopSpec, show p + 1 ≠ 0 by omega, show p + 1 ≤ 24 by omega, ite_false, ite_true,
      Nat.add_sub_cancel]
    rw [show X.pieceArm (p + 1) = X.arm p by simp [pieceArm, show p + 1 ≤ 24 by omega],
      getD_map_range _ (X.arm_lt p)]
    simp [popsOf, xGroupPops, val, cellsOfValue]
  have h25 : X.piecePops rd pre 25 = [] := by
    have hK : X.K 5 < 2 := by simp [K]; omega
    simp only [piecePops, show xPopSpec 25 = ⟨[], some (.v (.win 5), [[], []])⟩ from rfl]
    rw [show X.pieceArm 25 = X.K 5 by simp [pieceArm]]
    rcases (show X.K 5 = 0 ∨ X.K 5 = 1 by omega) with e | e <;> rw [e] <;> rfl
  have hwin : ∀ w ∈ List.range 5, X.piecePops rd pre (w + 26) =
      (List.range (lxLevels w)).map fun r => ("lx_path", cellsOfValue (X.sib w r)) := by
    intro w hw
    have hw := List.mem_range.mp hw
    have hK := X.K_lt hw
    have hA : lxWinArms w = 2 ^ (lxLevels w + if w = 4 then 0 else 1) := by
      simp [lxWinArms, show w ≠ 5 by omega]
    simp only [piecePops, xPopSpec, show w + 26 ≠ 0 by omega, show ¬ w + 26 ≤ 24 by omega,
      show w + 26 ≠ 25 by omega, show w + 26 ≤ 30 by omega, ite_false, ite_true, Nat.add_sub_cancel]
    rw [show X.pieceArm (w + 26) = X.K w by
      simp [pieceArm, show ¬ w + 26 ≤ 24 by omega, show w + 26 ≠ 25 by omega],
      getD_map_range _ (by rw [hA]; exact hK)]
    simp [popsOf, xWindowPops, val, cellsOfValue]
  have h31 : X.piecePops rd pre 31 = [] := rfl
  rw [h0, flatMap_congr' hg, h25, flatMap_congr' hwin, h31, xSegPops]
  simp only [List.append_nil, List.append_assoc]

end LxInput

/-! ## The hint generator's entries -/

private theorem leBytes_zero' (k : ℕ) : leBytes 0 k = List.replicate k 0 := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp [getElem_leBytes]

private theorem cellOfBytes_cellBytes' (x : E) (rest : List UInt8) :
    Hints.cellOfBytes (cellBytes x ++ rest) = x := by
  have hl : (K.toBytes (x.limb 0)).length = 8 := by
    simp [K.toBytes, LeanVM.Protocol.KeccakHash.wordBytes]
  conv_rhs => rw [eq_ofLimbs x]
  rw [Hints.cellOfBytes, cellBytes, List.append_assoc, kOfBytes_kBytes_append, List.drop_left' hl,
    kOfBytes_kBytes_append]

/-- **A value's hinted cells** are its cells. -/
theorem valueCells_eq (v : BitVec 144) : Hints.valueCells v = [(valueCellsOf v).1, (valueCellsOf v).2] := by
  have hq : v.toNat / 2 ^ 128 < 2 ^ 16 := by
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]; exact v.isLt
  have hb : Node.valueCellBytes v = cellBytes (valueCellsOf v).1 ++ cellBytes (valueCellsOf v).2 := by
    rw [Node.valueCellBytes, bytesLE_eq, cellBytes_eq_leBytes, cellBytes_eq_leBytes,
      cellNat_valueCellsOf_fst, cellNat_valueCellsOf_snd,
      show (16 : ℕ) = 2 + 14 from rfl, ← leBytes_append (v.toNat / 2 ^ 128) 2 14,
      Nat.div_eq_of_lt (show v.toNat / 2 ^ 128 < 256 ^ 2 by norm_num; omega), leBytes_zero',
      show (2 + 14 : ℕ) = 16 from rfl, show (2 : ℕ) ^ 128 = 256 ^ 16 by norm_num, leBytes_mod,
      ← List.append_assoc, leBytes_append, show (16 + 2 : ℕ) = 18 from rfl]
  have hl : (cellBytes (valueCellsOf v).1 ++ cellBytes (valueCellsOf v).2).length = 32 := by
    simp [cellBytes, K.toBytes, LeanVM.Protocol.KeccakHash.wordBytes]
  rw [Hints.valueCells, hb, Hints.cellsOfBytes, hl]
  show [Hints.cellOfBytes _, Hints.cellOfBytes _] = _
  have hl0 : (cellBytes (valueCellsOf v).1).length = 16 := by
    simp [cellBytes, K.toBytes, LeanVM.Protocol.KeccakHash.wordBytes]
  rw [Nat.mul_zero, List.drop_zero, cellOfBytes_cellBytes', Nat.mul_one, List.drop_left' hl0,
    ← List.append_nil (cellBytes (valueCellsOf v).2), cellOfBytes_cellBytes']

private theorem flatten_map_singleton {α β : Type} (l : List α) (f : α → β) :
    (l.map fun i => [f i]).flatten = l.map f := by
  induction l <;> simp_all

/-- `valueCells_eq` on a digest. -/
theorem valueCells_eq_digest (v : Digest) : Hints.valueCells v = cellsOfValue v := valueCells_eq v

private theorem take_drop_map_range (d : ℕ → ℕ) (a j n : ℕ) :
    (((List.range n).map d).drop a).take j = (List.range' a (min j (n - a))).map d := by
  have ht : ∀ m, List.take j (List.range' a m) = List.range' a (min j m) := fun m =>
    List.ext_getElem (by simp) (fun _ _ _ => by simp [List.getElem_range'])
  rw [← List.map_drop, List.range_eq_range', List.drop_range', Nat.zero_add, Nat.mul_one, ← List.map_take, ht]

private theorem foldr_digits (N : ℕ) : ∀ j a, ((List.range' a j).map fun i => N / 4 ^ i % 4).foldr (· + 4 * ·) 0 =
    N / 4 ^ a % 4 ^ j
  | 0, a => by simp [Nat.mod_one]
  | j + 1, a => by
    rw [List.range'_succ, List.map_cons, List.foldr_cons, foldr_digits N j (a + 1),
      show N / 4 ^ (a + 1) = N / 4 ^ a / 4 by rw [pow_succ, Nat.div_div_eq_div_mul],
      show (4 : ℕ) ^ (j + 1) = 4 * 4 ^ j from pow_succ' 4 j, Nat.mod_mul]

/-- **The hinted digit words**: the digest's base-4 digits three at a time, in the exponent, are
the arms of its digit groups. -/
theorem xmssHints_digits (D : ℕ) (d : Digest) (hd : d.toNat = D) :
    (Hints.digitHints Hints.digitGroup ((List.finRange chainCount).map fun i => (digestDigits d i).val)).flatten =
      (List.range 24).map fun p => ofK (addressOfIndex (D / 64 ^ p % 64)) := by
  have hdig : ((List.finRange chainCount).map fun i => (digestDigits d i).val) =
      (List.range 72).map fun i => D / 4 ^ i % 4 := by
    rw [← map_finRange_val]
    exact List.map_congr_left fun i _ => by rw [digestDigits_val, hd]
  rw [hdig, Hints.digitHints]
  simp only [List.length_map, List.length_range, show Hints.digitGroup = 3 from rfl]
  rw [show (72 + 3 - 1) / 3 = 24 from rfl, flatten_map_singleton]
  refine List.map_congr_left fun p hp => ?_
  have hp' : p < 24 := List.mem_range.mp hp
  rw [take_drop_map_range, foldr_digits, show min 3 (72 - 3 * p) = 3 by omega, Hints.count, gpow,
    gen_pow_eq_ofK, pow_mul, show (4 : ℕ) ^ 3 = 64 from rfl]

/-- **The hinted shifts** of the leaf index are its shifts by `7 w` bits, `w < 5`. -/
theorem xmssHints_shifts (L : ℕ) :
    (Hints.lxWindowStarts.map fun z => L / 2 ^ z).map (fun x => word x 0) =
      (List.range 5).map fun w => eOfNat (L / 2 ^ (7 * w)) := by
  rw [Hints.lxWindowStarts, show Hints.lxWindow = 7 from rfl,
    show (logLifetime - 2) / 7 + 1 = 5 from rfl, List.map_map, List.map_map]
  exact List.map_congr_left fun w _ => by simp [word_eOfNat]

/-- **The check's pops are `xmssHints`'**, stream by stream. -/
theorem xSegPops_sameStreams (pk : PublicKeyFields) (m : Message) (sig : SignatureFields) :
    SameStreams (xSegPops pk m sig) (Hints.xmssHints pk m sig) := by
  let X : LxInput := ⟨pk, m, sig⟩
  have hidx : (Hints.lxWindowStarts.map fun z => sig.leafIndex.val / 2 ^ z).map (fun x => word x 0) =
      (List.range 5).map X.his := xmssHints_shifts _
  have hsib : (List.finRange logLifetime).map (fun l => (("lx_path" : String),
      Hints.valueCells (sig.authenticationPath l))) =
      (List.range 5).flatMap fun w => (List.range (lxLevels w)).map fun r => ("lx_path", cellsOfValue (X.sib w r)) := by
    have e1 : (List.finRange logLifetime).map (fun l => (("lx_path" : String),
        Hints.valueCells (sig.authenticationPath l))) =
        (List.range 32).map fun l => ("lx_path", cellsOfValue (X.sib 0 l)) := by
      rw [← map_finRange_val 32 (fun l => (("lx_path" : String), cellsOfValue (X.sib 0 l)))]
      refine List.map_congr_left fun l _ => ?_
      rw [valueCells_eq_digest]
      simp only [LxInput.sib, Nat.mul_zero, Nat.zero_add]
      rw [dite_eq_left (show l.val < 32 from l.isLt)]
    have hs : ∀ w r, X.sib w r = X.sib 0 (7 * w + r) := fun w r => by simp [LxInput.sib]
    have e2 : (List.range 5).flatMap (fun w => (List.range (lxLevels w)).map fun r =>
        (("lx_path" : String), cellsOfValue (X.sib w r))) =
        (List.range 32).map fun l => ("lx_path", cellsOfValue (X.sib 0 l)) := by
      rw [show List.range 5 = List.range 4 ++ [4] from rfl, List.flatMap_append, List.flatMap_singleton,
        flatMap_congr' (g := fun w => (List.range 7).map fun r => (("lx_path" : String),
          cellsOfValue (X.sib 0 (7 * w + r)))) (fun w hw => by
            have := List.mem_range.mp hw
            rw [show lxLevels w = 7 from ite_eq_right (by omega)]
            exact List.map_congr_left fun r _ => by rw [hs]),
        flatMap_range_mul 7 (fun l => (("lx_path" : String), cellsOfValue (X.sib 0 l))) 4,
        show lxLevels 4 = 4 from rfl, show (32 : ℕ) = 7 * 4 + 4 from rfl, List.range_add, List.map_append,
        List.map_map]
      exact congrArg _ (List.map_congr_left fun r _ => by simp only [Function.comp_apply]; rw [hs])
    rw [e1, e2]
  have hst : (List.finRange chainCount).map (fun i => (("chain_starts" : String),
      Hints.valueCells (sig.chainValues i))) =
      (List.range 24).flatMap fun p => (List.range 3).map fun r =>
        ("chain_starts", cellsOfValue (X.start (3 * p + r))) := by
    rw [flatMap_range_mul 3 (fun i => (("chain_starts" : String), cellsOfValue (X.start i))) 24,
      show 3 * 24 = chainCount from rfl, ← map_finRange_val]
    refine List.map_congr_left fun i _ => ?_
    rw [valueCells_eq_digest]
    simp only [LxInput.start]
    rw [dite_eq_left (show i.val < 72 from i.isLt)]
  have hdig := xmssHints_digits X.D (Id.run (Verification.messageDigest (m := Id) keccakF1600 pk.parameter
    sig.leafIndex m sig.randomizer)) X.D_eq.symm
  have e : Hints.xmssHints pk m sig = [("lx_index", (List.range 5).map X.his)] ++
      (((List.range 5).flatMap fun w => (List.range (lxLevels w)).map fun r => ("lx_path", cellsOfValue (X.sib w r))) ++
      ([("randomizer", cellsOfValue sig.randomizer),
        ("lx_digits", (List.range 24).map fun p => ofK (addressOfIndex (X.arm p)))] ++
        (List.range 24).flatMap fun p => (List.range 3).map fun r =>
          ("chain_starts", cellsOfValue (X.start (3 * p + r))))) := by
    simp only [Hints.xmssHints]
    rw [hidx, hsib, hst, valueCells_eq_digest, hdig]
    simp only [List.cons_append, List.nil_append, List.append_assoc]
    rfl
  rw [e]
  have e' : xSegPops pk m sig = [("lx_index", (List.range 5).map X.his)] ++
      (([("randomizer", cellsOfValue sig.randomizer),
        ("lx_digits", (List.range 24).map fun p => ofK (addressOfIndex (X.arm p)))] ++
        (List.range 24).flatMap fun p => (List.range 3).map fun r =>
          ("chain_starts", cellsOfValue (X.start (3 * p + r)))) ++
      ((List.range 5).flatMap fun w => (List.range (lxLevels w)).map fun r =>
        ("lx_path", cellsOfValue (X.sib w r)))) := by
    simp only [xSegPops, List.cons_append, List.nil_append]
    rfl
  rw [e']
  refine (SameStreams.refl _).append (sameStreams_append_comm fun p hp q hq => ?_)
  obtain ⟨w, -, hq⟩ := List.mem_flatMap.mp hq
  obtain ⟨r, -, rfl⟩ := List.mem_map.mp hq
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap, List.mem_map] at hp
  rcases hp with (rfl | rfl) | ⟨p', -, r', -, rfl⟩
  · exact (by decide : ("randomizer" : String) ≠ "lx_path")
  · exact (by decide : ("lx_digits" : String) ≠ "lx_path")
  · exact (by decide : ("chain_starts" : String) ≠ "lx_path")

/-! ## The check completes popping its hints -/

/-- **`verify_lean_xmss` completes popping its hints**: for a claim held at `σ xSigner` in its
canonical cells and a signature that verifies it, on a memory of at least `256` words, the check
holds of a valuation changing `σ` only on its own values, and every valuation agreeing with it below
the check's end pops `xSegPops`, which are `xmssHints pk m sig`, stream by stream. -/
theorem verify_lean_xmss_complete_pops (C : CallRel) (rd : Reader) (σ : Val) (pk : PublicKeyFields)
    (m : Message) (sig : SignatureFields) (hmem : MemOK rd 256)
    (hclaim : ClaimAt rd (σ xSigner) (valueCellsOf pk.parameter).1 (valueCellsOf pk.parameter).2
      (valueCellsOf pk.root).1 (valueCellsOf pk.root).2 (msgLo m) (msgHi m))
    (hv : verifyWithKeccak pk.toPublicKey m sig.toSignature = true) :
    Completes C rd lxPreN xEndV xSeg σ (fun σ' => ∀ σ'', AgreeBelow xEndV σ' σ'' →
      FallPops rd σ'' xSeg (xSegPops pk m sig) ∧ SameStreams (xSegPops pk m sig) (Hints.xmssHints pk m sig)) := by
  let X : LxInput := ⟨pk, m, sig⟩
  obtain ⟨hsat, hpre⟩ := lxRef_complete (fun k => σ (.n k)) pk m sig hmem hclaim hv
  have hlo := lx_sig_pre _ σ hpre
  have h := Map.chain_completes (C := C) x_chain (lo := lxPreN) (hi := xEndV)
    (by rw [flatten_cutAt]; exact x_nb) (σ := σ) hlo (by rw [flatten_cutAt]; exact hsat)
  rw [flatten_cutAt] at h
  obtain ⟨σ', he, hq, hh⟩ := h
  refine ⟨σ', he, fun σ'' hag => ⟨?_, xSegPops_sameStreams pk m sig⟩, hh⟩
  have hall : ∀ k < xEndV, σ'' (.n k) = lxMap.sig (lxHonest rd (fun k => σ (.n k)) pk m sig) (.n k) := by
    intro k hk
    rw [← hag k hk]
    by_cases hk0 : lxPreN ≤ k
    · exact hq k hk0 hk
    · rw [he (.n k) (fun j hj _ e => by cases e; omega)]
      exact (hlo k (by omega)).symm
  have hf := X.seg_fallPops (rd := rd) (pre := fun k => σ (.n k)) (rd' := rd)
  rw [X.piecePops_eq] at hf
  refine FallPops.congr (fun v hv => ?_) hf
  obtain ⟨k, hk, rfl⟩ := x_nb v hv
  exact (hall k hk).symm

end
end LeanVM.Guest.B1.Sig
