module

public import LeanCircuitFormal.Sphincs.Tables.Common

/-!
# `sphincs sig` (`4` rows) flushes its vocabulary's tuples
-/

@[expose] public section

namespace LeanCircuitFormal.Sphincs

open LeanCircuit LeanCircuit.Ir LeanCircuit.Compile LeanCircuit.Circuits.Common
open LeanCircuit.Circuits.Sphincs LeanCircuitFormal.Xmss
open LeanCircuitFormal.Xmss.Chains LeanCircuitFormal.Xmss.SigPath LeanCircuitFormal.Sphincs.Tables

private theorem log2Ceil_4 : log2Ceil 4 = 2 := log2Ceil_eq_of_toNat (by decide)

/-- The `FORS_HEIGHT` leaf-bit expressions pushed for FORS tree `tree`. -/
private def sigForsBitsArr (bits highBits : Array (Expression K)) (forsBitsCh : UInt64)
    (fid : Expression K) (tree : Nat) : Array (Expression K) :=
  #[constWord forsBitsCh, fid] ++
    (Array.range FORS_HEIGHT).map fun z ↦ digestBit bits highBits (FORS_HEIGHT * tree + FORS_HEIGHT - 1 - z)

private theorem forIn_sigForsBits (bits highBits : Array (Expression K)) (tree : Nat) (k : Nat) :
    ∀ (acc : Array (Expression K)),
      (Id.run do
        let mut lbits := acc
        for z in [:k] do
          lbits := lbits.push (digestBit bits highBits (FORS_HEIGHT * tree + FORS_HEIGHT - 1 - z))
        return lbits) =
      acc ++ (Array.range k).map fun z ↦ digestBit bits highBits (FORS_HEIGHT * tree + FORS_HEIGHT - 1 - z) := by
  induction k with
  | zero =>
    intro acc
    have hr0 : Array.range 0 = #[] := Array.toList_inj.mp (by simp)
    simp only [Id.run, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.sub_zero,
      Nat.add_one_sub_one, Nat.div_one, List.range'_zero, List.forIn_nil, hr0, Array.map_empty,
      Array.append_empty]
    rfl
  | succ k ih =>
    intro acc
    have hprev := ih acc
    unfold Id.run at hprev ⊢
    simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.sub_zero,
      Nat.add_one_sub_one, Nat.div_one, List.forIn_pure_yield_eq_foldl, pure_bind] at hprev ⊢
    change List.foldl (fun a z ↦ a.push (digestBit bits highBits (FORS_HEIGHT * tree + FORS_HEIGHT - 1 - z)))
        acc (List.range' 0 (k + 1)) = _
    change List.foldl (fun a z ↦ a.push (digestBit bits highBits (FORS_HEIGHT * tree + FORS_HEIGHT - 1 - z)))
        acc (List.range' 0 k) = _ at hprev
    rw [← List.range_eq_range'] at hprev ⊢
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, hprev,
      Array.range_succ, Array.map_append, Array.map_singleton, ← Array.append_assoc]
    rfl

/-- The `Clean` body emitted by `k` iterations of the `FORS_TREES` push loop in `sphincs sig`. -/
private def sigForsPushBody (forsKeyCh forsBitsCh : UInt64)
    (seed0 seed1 forsA1 forsKp : Expression K) (bits highBits : Array (Expression K))
    (colBase : Nat) (body : Circuit K Unit) : Nat → Circuit K Unit
  | 0 => body
  | k + 1 =>
    let fid := colVar (colBase + k)
    (sigForsPushBody forsKeyCh forsBitsCh seed0 seed1 forsA1 forsKp bits highBits colBase body k >>=
      fun _ ↦ flushDynamic .push #[constWord forsKeyCh, fid, seed0, seed1, forsA1,
        forsKp + constWord (typeLane FORS_TREE), constWord k.toUInt64] none) >>=
      fun _ ↦ flushDynamic .push (sigForsBitsArr bits highBits forsBitsCh fid k) none

private def sigForsPushCols (bitsN k : Nat) : Array Column :=
  (Array.range k).map fun tree ↦
    { name := s!"fors id {tree}",
      kind := .structure (rowIds tree.toUInt64 FORS_TREES.toUInt64 bitsN) }

private theorem forIn_sigForsPush (forsKeyCh forsBitsCh : UInt64)
    (seed0 seed1 forsA1 forsKp : Expression K) (bits highBits : Array (Expression K))
    (bitsN k : Nat) :
    ∀ (colBase : Nat) (nm : String) (rows : UInt64) (lh : Nat)
      (cols : Array Column) (body : Circuit K Unit),
      cols.size = colBase →
      StateT.run (forIn (m := TB) [0:k] PUnit.unit fun tree _ ↦ do
        let fid ← TB.structureCol s!"fors id {tree}" (rowIds tree.toUInt64 FORS_TREES.toUInt64 bitsN)
        TB.push #[constWord forsKeyCh, fid, seed0, seed1, forsA1,
          forsKp + constWord (typeLane FORS_TREE), constWord tree.toUInt64]
        let lbits ← forIn (m := TB) [:FORS_HEIGHT] #[constWord forsBitsCh, fid] fun z a ↦
          pure (ForInStep.yield (a.push (digestBit bits highBits (FORS_HEIGHT * tree + FORS_HEIGHT - 1 - z))))
        TB.push lbits
        pure (ForInStep.yield PUnit.unit)) ⟨nm, rows, lh, cols, body⟩ =
      (PUnit.unit,
        ⟨nm, rows, lh,
          cols ++ sigForsPushCols bitsN k,
          sigForsPushBody forsKeyCh forsBitsCh seed0 seed1 forsA1 forsKp bits highBits colBase body k⟩) := by
  induction k with
  | zero =>
    intro colBase nm rows lh cols body _
    have hr0 : Array.range 0 = #[] := Array.toList_inj.mp (by simp)
    simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.sub_zero,
      Nat.add_one_sub_one, Nat.div_one, List.range'_zero, List.forIn_nil, run_pure,
      sigForsPushCols, hr0, Array.map_empty, Array.append_empty, sigForsPushBody]
  | succ k ih =>
    intro colBase nm rows lh cols body hbase
    have hprev := ih colBase nm rows lh cols body hbase
    rw [Std.Legacy.Range.forIn_eq_forIn_range'] at hprev ⊢
    have hsz' : ([0:k] : Std.Legacy.Range).size = k := by simp [Std.Legacy.Range.size]
    have hsz : ([0:k + 1] : Std.Legacy.Range).size = k + 1 := by simp [Std.Legacy.Range.size]
    rw [hsz', ← List.range_eq_range'] at hprev
    rw [hsz, ← List.range_eq_range', List.range_succ, forIn_list_append hprev
      (fun tree _ s ↦ by
        rw [run_bind, TB.structureCol_run, run_bind, TB.push_run, run_bind]
        simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.sub_zero,
          Nat.add_one_sub_one, Nat.div_one, List.forIn_pure_yield_eq_foldl]
        exact ⟨_, _, rfl⟩)]
    simp only [List.forIn_cons, List.forIn_nil, run_bind, run_pure, TB.structureCol_run,
      TB.push_run, Array.size_append, sigForsPushCols, Array.size_map, Array.size_range, hbase]
    have hlbits : ∀ (tree : Nat) (fid : Expression K),
        (forIn (m := TB) [:FORS_HEIGHT] #[constWord forsBitsCh, fid] fun z a ↦
          pure (ForInStep.yield (a.push (digestBit bits highBits (FORS_HEIGHT * tree + FORS_HEIGHT - 1 - z))))) =
        pure (sigForsBitsArr bits highBits forsBitsCh fid tree) := by
      intro tree fid
      rw [Std.Legacy.Range.forIn_eq_forIn_range']
      simp only [Std.Legacy.Range.size, Nat.sub_zero, Nat.add_one_sub_one, Nat.div_one,
        List.forIn_pure_yield_eq_foldl]
      have hId := forIn_sigForsBits bits highBits tree FORS_HEIGHT #[constWord forsBitsCh, fid]
      unfold Id.run at hId
      simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.sub_zero,
        Nat.add_one_sub_one, Nat.div_one, List.forIn_pure_yield_eq_foldl, pure_bind] at hId
      exact congrArg pure hId
    rw [hlbits]
    simp only [run_pure]
    congr 2
    rw [Array.range_succ, Array.map_append, Array.map_singleton, ← Array.append_assoc]; rfl

private theorem constraintsHoldFlat_sigForsPush (forsKeyCh forsBitsCh : UInt64)
    (seed0 seed1 forsA1 forsKp : Expression K) (bits highBits : Array (Expression K))
    (colBase : Nat) (body : Circuit K Unit) (r : Row) (data : ProverData K) (k : Nat) :
    ∀ off, FlatOperation.ConstraintsHoldFlat ⟨r, data⟩
        (Operations.toFlat (sigForsPushBody forsKeyCh forsBitsCh seed0 seed1 forsA1 forsKp bits
          highBits colBase body k off).2) ↔
      FlatOperation.ConstraintsHoldFlat ⟨r, data⟩ (Operations.toFlat (body off).2) := by
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro off
    simp only [sigForsPushBody, toFlat_seq, constraintsHoldFlat_append,
      constraintsHoldFlat_flushDynamic, and_true, ih]

private theorem eval_digestBit (r : Row) (data : ProverData K) {p : Nat} (hp : p < 320) :
    Expression.eval ⟨r, data⟩
      (digestBit ((Array.range 256).map fun b ↦ colVar (10 + b))
        ((Array.range 64).map fun b ↦ colVar (266 + b)) p) =
      sigDigestBit r p := by
  unfold digestBit sigDigestBit
  by_cases hlt : p < 256
  · simp only [hlt, ↓reduceIte]
    rw [getElem!_pos _ (8 * (p / 8) + 7 - p % 8) (by simp; omega)]
    simp
  · simp only [hlt, ↓reduceIte]
    rw [getElem!_pos _ (8 * (p / 8 - 32) + 7 - p % 8) (by simp; omega)]
    simp

private theorem eval_indexBit (r : Row) (data : ProverData K) {t : Nat} (ht : t < H) :
    Expression.eval ⟨r, data⟩
      (indexBit ((Array.range 256).map fun b ↦ colVar (10 + b))
        ((Array.range 64).map fun b ↦ colVar (266 + b)) t) =
      sigIndexBit r t := by
  unfold indexBit sigIndexBit
  simp only [H] at ht
  by_cases h8 : t < 8
  · simp only [h8, ↓reduceIte]
    rw [getElem!_pos _ (8 + t) (by simp; omega)]; simp
  · by_cases h16 : t < 16
    · simp only [h8, h16, ↓reduceIte]
      rw [getElem!_pos _ (t - 8) (by simp; omega)]; simp
    · by_cases h24 : t < 24
      · simp only [h8, h16, h24, ↓reduceIte]
        rw [getElem!_pos _ (3 * 64 + 56 + t - 16) (by simp; omega)]; simp
      · simp only [h8, h16, h24, ↓reduceIte]
        rw [getElem!_pos _ (3 * 64 + 48 + t - 24) (by simp; omega)]; simp

private theorem layerRanges_eq (layer : Nat) (hl : layer < 3) :
    layerRanges layer = ((layerMid layer, H), (layerLow layer, layerMid layer)) := by
  interval_cases layer <;>
    (unfold layerRanges Id.run
     simp [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, List.range'_succ,
       List.range'_zero, LAYER_HEIGHTS, H, layerMid, layerLow]; rfl)

private theorem eval_sigDigestLane (r : Row) (data : ProverData K) {l : Nat} (hl : l < 4) :
    Expression.eval ⟨r, data⟩
      (spreadExpr (((Array.range 256).map fun b ↦ colVar (10 + b)).extract (64 * l) (64 * (l + 1)))
        (fun b ↦ b)) =
      sigDigestLane r l := by
  rw [eval_spreadExpr]
  have hsz : (((Array.range 256).map fun b ↦ colVar (10 + b)).extract (64 * l) (64 * (l + 1))).size = 64 := by
    simp [Array.size_extract]; omega
  rw [hsz]
  unfold sigDigestLane spreadK
  refine congrArg List.sum (List.map_congr_left fun t ht ↦ ?_)
  have ht64 : t < 64 := List.mem_range.mp ht
  refine congrArg (· * word ((1 : UInt64) <<< t.toUInt64)) ?_
  dsimp only
  rw [getElem!_pos _ t (by rw [hsz]; exact ht64), Array.getElem_extract, Array.getElem_map,
    Array.getElem_range]
  simp [eval_colVar, Nat.add_assoc]

private theorem eval_sigHighLane (r : Row) (data : ProverData K) :
    Expression.eval ⟨r, data⟩
      (spreadExpr ((Array.range 64).map fun b ↦ colVar (266 + b)) (fun b ↦ b)) =
      sigHighLane r := by
  rw [eval_spreadExpr]
  simp only [Array.size_map, Array.size_range, sigHighLane, spreadK]
  refine congrArg List.sum (List.map_congr_left fun t ht ↦ ?_)
  have ht64 : t < 64 := List.mem_range.mp ht
  refine congrArg (· * word ((1 : UInt64) <<< t.toUInt64)) ?_
  rw [getElem!_pos _ t (by simp; exact ht64)]; simp

private theorem eval_sigTreeLane (r : Row) (data : ProverData K) {layer : Nat} (hl : layer < 3) :
    let bits := (Array.range 256).map fun b ↦ colVar (10 + b)
    let highBits := (Array.range 64).map fun b ↦ colVar (266 + b)
    let index := (Array.range H).map fun b ↦ indexBit bits highBits b
    Expression.eval ⟨r, data⟩
      (spreadExpr (index.extract (layerMid layer) H) be64Bit) =
      sigTreeLane r layer := by
  intro bits highBits index
  rw [eval_spreadExpr]
  have hm : layerMid layer ≤ H := by interval_cases layer <;> decide
  have hsz : (index.extract (layerMid layer) H).size = H - layerMid layer := by
    simp [index, Array.size_extract]
  rw [hsz]
  unfold sigTreeLane spreadK
  refine congrArg List.sum (List.map_congr_left fun t ht ↦ ?_)
  have ht' : t < H - layerMid layer := List.mem_range.mp ht
  refine congrArg (· * word ((1 : UInt64) <<< (be64Bit t).toUInt64)) ?_
  dsimp only
  rw [getElem!_pos _ t (by rw [hsz]; exact ht'), Array.getElem_extract, Array.getElem_map,
    Array.getElem_range]
  exact eval_indexBit r data (by omega)

private theorem eval_sigKeyPairLane (r : Row) (data : ProverData K) {layer : Nat} (hl : layer < 3) :
    let bits := (Array.range 256).map fun b ↦ colVar (10 + b)
    let highBits := (Array.range 64).map fun b ↦ colVar (266 + b)
    let index := (Array.range H).map fun b ↦ indexBit bits highBits b
    Expression.eval ⟨r, data⟩
      (spreadExpr (index.extract (layerLow layer) (layerMid layer)) (fun b ↦ be32Bit b 1)) =
      sigKeyPairLane r layer := by
  intro bits highBits index
  rw [eval_spreadExpr]
  have hm : layerMid layer ≤ H := by interval_cases layer <;> decide
  have hlm : layerLow layer ≤ layerMid layer := by interval_cases layer <;> decide
  have hsz : (index.extract (layerLow layer) (layerMid layer)).size = layerMid layer - layerLow layer := by
    simp [index, Array.size_extract]; omega
  rw [hsz]
  unfold sigKeyPairLane spreadK
  refine congrArg List.sum (List.map_congr_left fun t ht ↦ ?_)
  have ht' : t < layerMid layer - layerLow layer := List.mem_range.mp ht
  refine congrArg (· * word ((1 : UInt64) <<< (be32Bit t 1).toUInt64)) ?_
  dsimp only
  rw [getElem!_pos _ t (by rw [hsz]; exact ht'), Array.getElem_extract, Array.getElem_map,
    Array.getElem_range]
  exact eval_indexBit r data (by omega)

private theorem filterMap_sigForsPush (r : Row) (data : ProverData K) (z : Nat)
    (hfid : ∀ tree < 24, r (346 + tree) = gp (tree + 24 * z))
    (body : Circuit K Unit) (k : Nat) (hk : k ≤ 24) :
    let bits := (Array.range 256).map fun b ↦ colVar (10 + b)
    let highBits := (Array.range 64).map fun b ↦ colVar (266 + b)
    let index := (Array.range H).map fun b ↦ indexBit bits highBits b
    let forsA1 := spreadExpr (index.extract (layerMid 0) H) be64Bit
    let forsKp := spreadExpr (index.extract (layerLow 0) (layerMid 0)) (fun b ↦ be32Bit b 1)
    ∀ off,
      ((Operations.toFlat (sigForsPushBody forsKeyCh4 forsBitsCh4 (colVar 0) (colVar 1) forsA1 forsKp
        bits highBits 346 body k off).2).filterMap (flatTuple shared16.cmap .push ⟨r, data⟩) =
        (Operations.toFlat (body off).2).filterMap (flatTuple shared16.cmap .push ⟨r, data⟩) ++
        (List.range k).flatMap fun tree ↦
          [tupleOf [word forsKeyCh4, gp (tree + 24 * z), r 0, r 1, sigTreeLane r 0,
              sigKeyPairLane r 0 + word (typeLane FORS_TREE), word tree.toUInt64],
           tupleOf ([word forsBitsCh4, gp (tree + 24 * z)] ++
              (List.range FORS_HEIGHT).map fun j ↦ sigDigestBit r (10 * tree + 9 - j))]) ∧
      ((Operations.toFlat (sigForsPushBody forsKeyCh4 forsBitsCh4 (colVar 0) (colVar 1) forsA1 forsKp
        bits highBits 346 body k off).2).filterMap (flatTuple shared16.cmap .pull ⟨r, data⟩) =
        (Operations.toFlat (body off).2).filterMap (flatTuple shared16.cmap .pull ⟨r, data⟩)) := by
  intro bits highBits index forsA1 forsKp
  have hA1 : Expression.eval ⟨r, data⟩ forsA1 = sigTreeLane r 0 := eval_sigTreeLane r data (by decide)
  have hKp : Expression.eval ⟨r, data⟩ forsKp = sigKeyPairLane r 0 := eval_sigKeyPairLane r data (by decide)
  induction k with
  | zero =>
    intro off; simp [sigForsPushBody]
  | succ k ih =>
    intro off
    obtain ⟨ihPush, ihPull⟩ := ih (by omega) off
    have hbits_map : (List.range FORS_HEIGHT).map
        (fun j ↦ Expression.eval ⟨r, data⟩
          (digestBit bits highBits (FORS_HEIGHT * k + FORS_HEIGHT - 1 - j))) =
        (List.range FORS_HEIGHT).map fun j ↦ sigDigestBit r (10 * k + 9 - j) := by
      refine List.map_congr_left fun j hj ↦ ?_
      have hj10 : j < 10 := List.mem_range.mp hj
      have hev := eval_digestBit r data (p := 10 * k + 9 - j) (by omega)
      simpa only [FORS_HEIGHT, show 10 * k + 10 - 1 - j = 10 * k + 9 - j by omega] using hev
    constructor
    · simp only [sigForsPushBody, toFlat_seq, List.filterMap_append, ihPush, flatTuples_flushDynamic,
        Option.map_none, Option.getD_none, and_self, ↓reduceIte, List.range_succ (n := k),
        List.flatMap_append, List.flatMap_singleton, List.append_assoc, sigForsBitsArr,
        Array.toList_append, Array.toList_map, Array.toList_range,
        List.map_map, Function.comp_def, List.map_cons, List.map_nil,
        eval_colVar, eval_constWord, eval_add', hA1, hKp, hfid k (by omega), hbits_map,
        List.cons_append, List.nil_append]
    · simp only [sigForsPushBody, toFlat_seq, List.filterMap_append, ihPull, flatTuples_flushDynamic,
        reduceCtorEq, false_and, ↓reduceIte, List.append_nil]

private theorem hmsg_input_eval (r : Row) (data : ProverData K) (i : Nat) (l : Nat) (hl25 : l < 25) :
    let claim := (Array.range CLAIM_LANES).map fun k ↦ colVar k
    let randomizer := (Array.range 2).map fun k ↦ colVar (8 + k)
    let seed := #[claim[0]!, claim[1]!]
    let root := #[claim[2]!, claim[3]!]
    let msg := randomizer ++ seed ++ root ++ claim.extract 4 8
    let inp := (Id.run do
      let mut input : Array (Expression K) := Array.replicate STATE_LANES (constWord 0)
      for j in [:10] do
        input := input.set! j msg[j]!
      input := input.set! 10 (constWord ((i.toUInt64 <<< 24) ||| ((1 : UInt64) <<< 32)))
      input := input.set! 16 (constWord PAD_LAST)
      return input)
    Expression.eval ⟨r, data⟩ inp[l]! = sigHmsgLanes r i l := by
  intro claim randomizer seed root msg inp
  have hmsg : ∀ j < 10, msg[j]! = if j < 2 then colVar (8 + j) else colVar (j - 2) := by
    intro j hj
    have hclaim : claim.size = 8 := by simp [claim, CLAIM_LANES]
    have hrand : randomizer.size = 2 := by simp [randomizer]
    have hex : (claim.extract 4 8).size = 4 := by simp [claim, CLAIM_LANES, Array.size_extract]
    have hm_sz : msg.size = 10 := by simp [msg, seed, root, hrand, hex]
    rw [getElem!_pos _ j (by rw [hm_sz]; exact hj)]
    interval_cases j <;> simp [msg, seed, root, randomizer, claim, CLAIM_LANES]
  have hloop : (Id.run do
      let mut input : Array (Expression K) := Array.replicate STATE_LANES (constWord 0)
      for j in [:10] do
        input := input.set! j msg[j]!
      return input) =
      ((((((((((Array.replicate STATE_LANES (constWord 0)).set! 0 (colVar 8)).set! 1 (colVar 9)).set!
        2 (colVar 0)).set! 3 (colVar 1)).set! 4 (colVar 2)).set! 5 (colVar 3)).set!
        6 (colVar 4)).set! 7 (colVar 5)).set! 8 (colVar 6)).set! 9 (colVar 7) := by
    unfold Id.run
    simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.sub_zero,
      Nat.add_one_sub_one, Nat.div_one, List.forIn_pure_yield_eq_foldl, pure_bind,
      List.range'_succ, List.range'_zero, List.foldl_cons, List.foldl_nil]
    simp only [hmsg 0 (by decide), hmsg 1 (by decide), hmsg 2 (by decide), hmsg 3 (by decide),
      hmsg 4 (by decide), hmsg 5 (by decide), hmsg 6 (by decide), hmsg 7 (by decide),
      hmsg 8 (by decide), hmsg 9 (by decide), ↓reduceIte, Nat.reduceLT, Nat.reduceSub, Nat.reduceAdd]
    rfl
  have hinp : inp =
      ((((((((((((Array.replicate STATE_LANES (constWord 0)).set! 0 (colVar 8)).set! 1 (colVar 9)).set!
        2 (colVar 0)).set! 3 (colVar 1)).set! 4 (colVar 2)).set! 5 (colVar 3)).set!
        6 (colVar 4)).set! 7 (colVar 5)).set! 8 (colVar 6)).set! 9 (colVar 7)).set!
        10 (constWord ((i.toUInt64 <<< 24) ||| ((1 : UInt64) <<< 32)))).set! 16 (constWord PAD_LAST) := by
    change ((Id.run do
        let mut input : Array (Expression K) := Array.replicate STATE_LANES (constWord 0)
        for j in [:10] do
          input := input.set! j msg[j]!
        return input).set! 10 (constWord ((i.toUInt64 <<< 24) ||| ((1 : UInt64) <<< 32)))).set!
        16 (constWord PAD_LAST) = _
    rw [hloop]
  rw [hinp]
  have hset : ∀ (a : Array (Expression K)) (idx j : Nat) (v : Expression K),
      idx < a.size → j < a.size → (a.set! idx v)[j]! = if j = idx then v else a[j]! := by
    intro a idx j v hi hj
    rw [Array.set!_eq_setIfInBounds, getElem!_pos _ j (by rw [Array.size_setIfInBounds]; exact hj),
      Array.getElem_setIfInBounds]
    · by_cases hji : j = idx
      · subst hji; simp
      · simp [hji, Ne.symm hji, getElem!_pos a j hj]
    · exact hj
  have hrep : ∀ j < 25, (Array.replicate STATE_LANES (constWord 0))[j]! = constWord 0 := by
    intro j hj; rw [getElem!_pos _ j (by simp [STATE_LANES]; exact hj)]; simp
  interval_cases l <;>
    simp (disch := simp [STATE_LANES]) only [hset, hrep, ↓reduceIte, Nat.reduceEqDiff,
      Nat.reduceLT, Nat.reduceSub, Nat.reduceAdd, eval_colVar, eval_constWord, word_zero, sigHmsgLanes]

theorem sphincsSigTable {tbl : Table}
    (h : TB.run "sphincs sig" 4 shared16.cmap
      (sphincsSigBody 4 claimCh4 forsKeyCh4 forsBitsCh4 finalCh4
        #[keyCh4 0, keyCh4 1, keyCh4 2] 1 forsKey4.headerChannel) = .ok ((), tbl)) :
    tbl.rows = 4 ∧ tbl.logHeight = 2 ∧
      ∀ z < 4, ∀ r, RowOk tbl z r →
        SphincsSigRow r ∧
        rowFlushes .push tbl r = sphincsSigPushes z r ∧
        rowFlushes .pull tbl r = sphincsSigPulls z r := by
  obtain ⟨st, hst, hc⟩ := tbRun_ok h
  unfold sphincsSigBody at hst
  rw [log2Ceil_4] at hst
  have hcommArr_mk : ∀ (p : String) (n : Nat) (nm : String) (rows : UInt64) (lh : Nat)
      (cols : Array Column) (body : Circuit K Unit),
      StateT.run (TB.committedArray p n) ⟨nm, rows, lh, cols, body⟩ =
        ((Array.range n).map fun i ↦ colVar (cols.size + i),
          ⟨nm, rows, lh, cols ++ (Array.range n).map fun i ↦ { name := s!"{p}_{i}", kind := .committed 0 }, body⟩) :=
    fun p n nm rows lh cols body ↦ TB.committedArray_run p n ⟨nm, rows, lh, cols, body⟩
  simp only [run_bind, hcommArr_mk, CLAIM_LANES, Array.mkEmpty_eq,
    Array.size_append, Array.size_map, Array.size_range, Array.size_empty, Nat.zero_add] at hst
  rw [forIn_booleans (fun b ↦ s!"digest bit {b}") 256 10 #[] _ _ _ _ _ (by simp)] at hst
  simp only [Array.empty_append] at hst
  rw [forIn_booleans (fun b ↦ s!"tail bit {b}") 64 266 #[] _ _ _ _ _ (by simp)] at hst
  simp only [Array.empty_append] at hst
  rw [forIn_committed (fun l ↦ s!"digest lane {4 + l}") 12 330 #[] _ _ _ _ _ (by simp)] at hst
  have hcomm_mk : ∀ (n : String) (nm : String) (rows : UInt64) (lh : Nat)
      (cols : Array Column) (body : Circuit K Unit),
      StateT.run (TB.committed n) ⟨nm, rows, lh, cols, body⟩ =
        (colVar cols.size, ⟨nm, rows, lh, cols.push { name := n, kind := .committed 0 }, body⟩) :=
    fun _ _ _ _ _ _ ↦ rfl
  have hstruct_mk : ∀ (n : String) (st : Ir.Structure) (nm : String) (rows : UInt64) (lh : Nat)
      (cols : Array Column) (body : Circuit K Unit),
      StateT.run (TB.structureCol n st) ⟨nm, rows, lh, cols, body⟩ =
        (colVar cols.size, ⟨nm, rows, lh, cols.push { name := n, kind := .structure st }, body⟩) :=
    fun _ _ _ _ _ _ _ ↦ rfl
  have hpush_mk : ∀ (t : Array (Expression K)) (nm : String) (rows : UInt64) (lh : Nat)
      (cols : Array Column) (body : Circuit K Unit),
      StateT.run (TB.push t) ⟨nm, rows, lh, cols, body⟩ =
        ((), ⟨nm, rows, lh, cols, body >>= fun _ ↦ flushDynamic .push t none⟩) := fun _ _ _ _ _ _ ↦ rfl
  have hpull_mk : ∀ (t : Array (Expression K)) (nm : String) (rows : UInt64) (lh : Nat)
      (cols : Array Column) (body : Circuit K Unit),
      StateT.run (TB.pull t) ⟨nm, rows, lh, cols, body⟩ =
        ((), ⟨nm, rows, lh, cols, body >>= fun _ ↦ flushDynamic .pull t none⟩) := fun _ _ _ _ _ _ ↦ rfl
  have hemit_mk : ∀ (op : Circuit K Unit) (nm : String) (rows : UInt64) (lh : Nat)
      (cols : Array Column) (body : Circuit K Unit),
      StateT.run (TB.emit op) ⟨nm, rows, lh, cols, body⟩ =
        ((), ⟨nm, rows, lh, cols, body >>= fun _ ↦ op⟩) := fun _ _ _ _ _ _ ↦ rfl
  simp only [Array.empty_append, hcomm_mk, hstruct_mk,
    hpull_mk, Array.size_append, Array.size_map, Array.size_range, Array.size_push,
    Nat.reduceAdd, getElem!_map_range, Nat.reduceLT] at hst
  -- Evaluate the 2-iteration `H_msg` loop (including its inner 10-iteration `set!` loop).
  have h2 : ([0:2] : Std.Legacy.Range).size = 2 := by simp [Std.Legacy.Range.size]
  have h10 : ([0:10] : Std.Legacy.Range).size = 10 := by simp [Std.Legacy.Range.size]
  simp only [Std.Legacy.Range.forIn_eq_forIn_range' (r := [0:2]),
    Std.Legacy.Range.forIn_eq_forIn_range' (r := [0:10]), h2, h10, List.range'_succ,
    List.range'_zero, List.forIn_cons, List.forIn_nil, run_bind, run_pure, hstruct_mk,
    hemit_mk, Array.size_append, Array.size_map, Array.size_range, Array.size_push,
    Nat.reduceAdd, Nat.reduceBEq, ↓reduceIte, Bool.false_eq_true,
    layerRanges_eq 0 (by decide)] at hst
  -- Evaluate the 24-iteration FORS push loop symbolically!
  have hsz346 : (((((Array.range 8).map (fun i ↦ ({ name := s!"{"claim"}_{i}", kind := .committed 0 } : Column)) ++
      (Array.range 2).map (fun i ↦ ({ name := s!"{"r"}_{i}", kind := .committed 0 } : Column))) ++
      (Array.range 256).map (fun b ↦ ({ name := s!"digest bit {b}", kind := .committed 0 } : Column))) ++
      (Array.range 64).map (fun b ↦ ({ name := s!"tail bit {b}", kind := .committed 0 } : Column))) ++
      (Array.range 12).map (fun l ↦ ({ name := s!"digest lane {4 + l}", kind := .committed 0 } : Column)) |>.push
        { name := "tail", kind := .committed 0 } |>.push
        { name := "id", kind := .structure (rowIds 0 1 2) } |>.push
        { name := s!"h_msg req {0}", kind := .structure (rowIds (1 + (0 : Nat).toUInt64) 2 2) } |>.push
        { name := s!"h_msg req {1}", kind := .structure (rowIds (1 + (1 : Nat).toUInt64) 2 2) }).size = 346 := by
    simp
  rw [forIn_sigForsPush forsKeyCh4 forsBitsCh4 _ _ _ _ _ _ 2 FORS_TREES 346 _ _ _ _ _ hsz346] at hst
  -- Evaluate `forsKeyHeaderCh` push, 3-iteration `LAYERS` push loop, and `finalCh` pull.
  have h3 : ([0:LAYERS] : Std.Legacy.Range).size = 3 := by simp [Std.Legacy.Range.size, LAYERS]
  simp only [run_bind, run_pure, hpush_mk,
    Std.Legacy.Range.forIn_eq_forIn_range' (r := [0:LAYERS]), h3, List.range'_succ,
    List.range'_zero, List.forIn_cons, List.forIn_nil,
    layerRanges_eq 0 (by decide), layerRanges_eq 1 (by decide), layerRanges_eq 2 (by decide),
    List.getElem!_toArray, List.getElem!_cons_zero, List.getElem!_cons_succ] at hst
  rcases st with ⟨nm, rows, lh, cols, body⟩
  dsimp only [Option.getD] at hst hc
  obtain ⟨rfl, rfl, rfl, rfl, hbody⟩ := CleanTB.mk.inj (Prod.mk.inj hst).2
  obtain ⟨hrows, hlh, hpre⟩ := compileCleanTable_shape hc
  refine ⟨hrows, hlh, fun z hz r hrow ↦ ?_⟩
  have data : ProverData K := fun _ _ ↦ #[]
  have hz2 : z < 2 ^ 2 := hz
  have hsz343 : (((((Array.range 8).map (fun i ↦ ({ name := s!"{"claim"}_{i}", kind := .committed 0 } : Column)) ++
      (Array.range 2).map (fun i ↦ ({ name := s!"{"r"}_{i}", kind := .committed 0 } : Column))) ++
      (Array.range 256).map (fun b ↦ ({ name := s!"digest bit {b}", kind := .committed 0 } : Column))) ++
      (Array.range 64).map (fun b ↦ ({ name := s!"tail bit {b}", kind := .committed 0 } : Column))) ++
      (Array.range 12).map (fun l ↦ ({ name := s!"digest lane {4 + l}", kind := .committed 0 } : Column)) |>.push
        { name := "tail", kind := .committed 0 }).size = 343 := by simp
  have hpush_at : ∀ (xs : Array Column) (a : Column) (i : Nat) (hi : i = xs.size),
      (xs.push a)[i]'(by rw [Array.size_push, hi]; exact Nat.lt_succ_self _) = a := by
    intro xs a i hi; subst hi; exact Array.getElem_push_eq
  have hcol343 : r 343 = gp z := by
    have hk := structCol_at hpre hrow 343 (by rw [Array.size_append]; simp only [Array.size_push, hsz343, sigForsPushCols, Array.size_map, Array.size_range, FORS_TREES]; omega) (by
      rw [Array.getElem_append_left (by simp only [Array.size_push, hsz343]; omega),
        Array.getElem_push_lt (by simp only [Array.size_push, hsz343]; omega),
        Array.getElem_push_lt (by simp only [Array.size_push, hsz343]; omega),
        hpush_at _ _ 343 hsz343.symm])
    rw [hk, rowIds_eval_bits (by decide) hz2 (by simp; omega)]; simp
  have hcol344 : r 344 = gp (1 + 2 * z) := by
    have hk := structCol_at hpre hrow 344 (by rw [Array.size_append]; simp only [Array.size_push, hsz343, sigForsPushCols, Array.size_map, Array.size_range, FORS_TREES]; omega) (by
      rw [Array.getElem_append_left (by simp only [Array.size_push, hsz343]; omega),
        Array.getElem_push_lt (by simp only [Array.size_push, hsz343]; omega),
        hpush_at _ _ 344 (by simp only [Array.size_push, hsz343])])
    rw [hk, rowIds_eval_bits (by decide) hz2 (by simp; omega)]; simp
  have hcol345 : r 345 = gp (2 + 2 * z) := by
    have hk := structCol_at hpre hrow 345 (by rw [Array.size_append]; simp only [Array.size_push, hsz343, sigForsPushCols, Array.size_map, Array.size_range, FORS_TREES]; omega) (by
      rw [Array.getElem_append_left (by simp only [Array.size_push, hsz343]; omega),
        hpush_at _ _ 345 (by simp only [Array.size_push, hsz343])])
    rw [hk, rowIds_eval_bits (by decide) hz2 (by
      rw [show (1 + (1 : Nat).toUInt64).toNat = 2 by decide]; simp; omega)]
    rw [show (1 + (1 : Nat).toUInt64).toNat = 2 by decide]; rfl
  have hfid : ∀ tree < 24, r (346 + tree) = gp (tree + 24 * z) := by
    intro tree htree
    have hk := structCol_at hpre hrow (346 + tree) (by rw [Array.size_append]; simp only [Array.size_push, hsz343, sigForsPushCols, Array.size_map, Array.size_range, FORS_TREES]; omega) (by
      rw [Array.getElem_append_right (by simp only [Array.size_push, hsz343]; omega)]
      have hidx : 346 + tree - (343 + 1 + 1 + 1) = tree := by omega
      simp only [Array.size_push, hsz343, sigForsPushCols, hidx, Array.getElem_map,
        Array.getElem_range]
      rfl)
    have ht64 : tree.toUInt64.toNat = tree := by simp [Nat.toUInt64_eq]
    rw [hk, rowIds_eval_bits (by decide) hz2 (by simp [FORS_TREES, ht64]; omega), ht64]
    rfl
  have hcon := compileCleanTable_constraints hc r data hrow.constraints
  rw [← hbody] at hcon
  simp only [toFlat_seq, constraintsHoldFlat_append, constraintsHoldFlat_flushDynamic,
    constraintsHoldFlat_sigForsPush, toFlat_keccakCall, constraintsHoldFlat_keccakInputs,
    constraintsHoldFlat_keccakOutputs, constraintsHoldFlat_boolLoop, toFlat_pure,
    FlatOperation.ConstraintsHoldFlat, true_and, and_true] at hcon
  have hi0 : lookupChannel shared16.cmap "keccak_in_0" = .ok kch.in0 :=
    (lookupChannel_standardChannelMap _ _).2.1
  have hi1 : lookupChannel shared16.cmap "keccak_in_1" = .ok kch.in1 :=
    (lookupChannel_standardChannelMap _ _).2.2.1
  have ho0 : lookupChannel shared16.cmap "keccak_out_0" = .ok kch.out0 :=
    (lookupChannel_standardChannelMap _ _).2.2.2.1
  have ho1 : lookupChannel shared16.cmap "keccak_out_1" = .ok kch.out1 :=
    (lookupChannel_standardChannelMap _ _).2.2.2.2.1
  have hfl := fun dir ↦ compileCleanTable_flushes hc dir r data
  have hfp := fun body off ↦ filterMap_sigForsPush r data z hfid body FORS_TREES le_rfl off
  refine ⟨⟨hcon.1, hcon.2⟩, ?_, ?_⟩
  · rw [hfl .push, ← hbody]
    have hT0 := eval_sigTreeLane r data (layer := 0) (by decide)
    have hT1 := eval_sigTreeLane r data (layer := 1) (by decide)
    have hT2 := eval_sigTreeLane r data (layer := 2) (by decide)
    have hK0 := eval_sigKeyPairLane r data (layer := 0) (by decide)
    have hK1 := eval_sigKeyPairLane r data (layer := 1) (by decide)
    have hK2 := eval_sigKeyPairLane r data (layer := 2) (by decide)
    have hI : ∀ layer < 3,
        (((Array.range H).map fun b ↦
          indexBit ((Array.range 256).map fun b ↦ colVar (10 + b))
            ((Array.range 64).map fun b ↦ colVar (266 + b)) b).extract
              (layerLow layer) (layerMid layer)).toList.map (Expression.eval ⟨r, data⟩) =
        (List.range (layerH layer)).map fun j ↦ sigIndexBit r (layerLow layer + j) := by
      intro layer hlt
      apply List.ext_getElem
      · simp only [List.length_map, Array.length_toList, Array.size_extract, Array.size_map,
          Array.size_range, List.length_range]
        interval_cases layer <;> decide
      · intro j hj1 hj2
        simp only [List.getElem_map, Array.getElem_toList, Array.getElem_extract,
          Array.getElem_map, Array.getElem_range, List.getElem_range]
        exact eval_indexBit r data (by
          simp only [List.length_map, List.length_range] at hj2
          interval_cases layer <;> simp [layerLow, layerH, H] at hj2 ⊢ <;> omega)
    simp only [toFlat_seq, List.filterMap_append, (hfp _ _).1, flatTuples_flushDynamic,
      toFlat_keccakCall, flatTuples_keccakInputs hi0 hi1, flatTuples_keccakOutputs_wide ho0 ho1,
      flatTuples_keccakOutputs_digest16 ho0, filterMap_boolLoop, toFlat_pure, List.filterMap_nil,
      reduceCtorEq, false_and, and_self, ↓reduceIte, Option.map_none, Option.getD_none,
      List.nil_append, List.append_nil, List.append_assoc,
      Array.toList_append, List.map_cons, List.map_nil,
      eval_colVar, eval_constWord, eval_add', hcol343, hT0, hT1, hT2, hK0, hK1, hK2,
      hI 0 (by decide), hI 1 (by decide), hI 2 (by decide),
      sphincsSigPushes, forsKey4, LAYERS, List.range_succ (n := 2), List.range_succ (n := 1),
      List.range_succ (n := 0), List.range_zero, List.cons_append]
  · rw [hfl .pull, ← hbody]
    have hhi_eval : ∀ (i l : Nat) (hl25 : l < 25),
        let msg := ((Array.range 2).map fun k ↦ colVar (8 + k)) ++
          #[colVar 0, colVar 1] ++ #[colVar 2, colVar 3] ++
          ((Array.range 8).map fun k ↦ colVar k).extract 4 8
        Expression.eval ⟨r, data⟩
          ((Array.replicate STATE_LANES (constWord 0)
            |>.set! 0 msg[0]! |>.set! 1 msg[1]! |>.set! 2 msg[2]! |>.set! 3 msg[3]!
            |>.set! 4 msg[4]! |>.set! 5 msg[5]! |>.set! 6 msg[6]! |>.set! 7 msg[7]!
            |>.set! 8 msg[8]! |>.set! 9 msg[9]!
            |>.set! 10 (constWord ((i.toUInt64 <<< 24) ||| ((1 : UInt64) <<< 32)))
            |>.set! 16 (constWord PAD_LAST)))[l]! =
          sigHmsgLanes r i l := fun i l hl25 ↦ by
      have := hmsg_input_eval r data i l hl25
      have hbind : ∀ {α β : Type} (x : Id α) (f : α → Id β), (x >>= f) = f x := fun _ _ ↦ rfl
      have hpure : ∀ {α : Type} (x : α), (pure x : Id α) = x := fun _ ↦ rfl
      simpa only [Id.run, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
        Nat.sub_zero, Nat.add_one_sub_one, Nat.div_one, List.range'_succ, List.range'_zero,
        List.forIn_cons, List.forIn_nil, hbind, hpure, CLAIM_LANES,
        getElem!_map_range, Nat.reduceLT, Nat.reduceAdd] using this
    let hmsgVec (i : Nat) : Array (Expression K) :=
      let msg := ((Array.range 2).map fun k ↦ colVar (8 + k)) ++
        #[colVar 0, colVar 1] ++ #[colVar 2, colVar 3] ++
        ((Array.range 8).map fun k ↦ colVar k).extract 4 8
      Array.replicate STATE_LANES (constWord 0)
        |>.set! 0 msg[0]! |>.set! 1 msg[1]! |>.set! 2 msg[2]! |>.set! 3 msg[3]!
        |>.set! 4 msg[4]! |>.set! 5 msg[5]! |>.set! 6 msg[6]! |>.set! 7 msg[7]!
        |>.set! 8 msg[8]! |>.set! 9 msg[9]!
        |>.set! 10 (constWord ((i.toUInt64 <<< 24) ||| ((1 : UInt64) <<< 32)))
        |>.set! 16 (constWord PAD_LAST)
    have hhi0_14 : (List.range 14).map (fun j ↦ Expression.eval ⟨r, data⟩ (hmsgVec 0)[j]!) =
        (List.range 14).map (sigHmsgLanes r 0) :=
      List.map_congr_left fun j hj ↦ hhi_eval 0 j (by have := List.mem_range.mp hj; omega)
    have hhi0_11 : (List.range 11).map (fun j ↦ Expression.eval ⟨r, data⟩ (hmsgVec 0)[14 + j]!) =
        (List.range 11).map fun j ↦ sigHmsgLanes r 0 (14 + j) :=
      List.map_congr_left fun j hj ↦ hhi_eval 0 (14 + j) (by have := List.mem_range.mp hj; omega)
    have hhi1_14 : (List.range 14).map (fun j ↦ Expression.eval ⟨r, data⟩ (hmsgVec 1)[j]!) =
        (List.range 14).map (sigHmsgLanes r 1) :=
      List.map_congr_left fun j hj ↦ hhi_eval 1 j (by have := List.mem_range.mp hj; omega)
    have hhi1_11 : (List.range 11).map (fun j ↦ Expression.eval ⟨r, data⟩ (hmsgVec 1)[14 + j]!) =
        (List.range 11).map fun j ↦ sigHmsgLanes r 1 (14 + j) :=
      List.map_congr_left fun j hj ↦ hhi_eval 1 (14 + j) (by have := List.mem_range.mp hj; omega)
    dsimp only [hmsgVec] at hhi0_14 hhi0_11 hhi1_14 hhi1_11
    have hout0 : ∀ l < 16,
        Expression.eval ⟨r, data⟩
          (((Array.range 16).map fun l ↦
            if l < 4 then
              ((Array.range 4).map fun l ↦
                spreadExpr (((Array.range 256).map fun b ↦ colVar (10 + b)).extract (64 * l) (64 * (l + 1)))
                  (fun b ↦ b))[l]!
            else ((Array.range 12).map fun j ↦ colVar (330 + j))[l - 4]!)[l]!) =
          if l < 4 then sigDigestLane r l else r (330 + (l - 4)) := by
      intro l hl16
      rw [getElem!_pos _ l (by simp; exact hl16), Array.getElem_map, Array.getElem_range]
      by_cases h4 : l < 4
      · simp only [h4, ↓reduceIte]
        rw [getElem!_pos _ l (by simp; exact h4), Array.getElem_map, Array.getElem_range]
        exact eval_sigDigestLane r data h4
      · simp only [h4, ↓reduceIte]
        rw [getElem!_pos _ (l - 4) (by simp; omega), Array.getElem_map, Array.getElem_range]
        rfl
    have hout0_14 : (List.range 14).map (fun l ↦ Expression.eval ⟨r, data⟩ _) =
        (List.range 14).map fun l ↦ if 2 + l < 4 then sigDigestLane r (2 + l) else r (330 + (2 + l - 4)) :=
      List.map_congr_left fun l hl ↦ hout0 (2 + l) (by have := List.mem_range.mp hl; omega)
    have hhiLane := eval_sigHighLane r data
    simp only [toFlat_seq, List.filterMap_append, (hfp _ _).2, flatTuples_flushDynamic,
      toFlat_keccakCall, flatTuples_keccakInputs hi0 hi1, flatTuples_keccakOutputs_wide ho0 ho1,
      flatTuples_keccakOutputs_digest16 ho0, filterMap_boolLoop, toFlat_pure, List.filterMap_nil,
      reduceCtorEq, false_and, and_self, ↓reduceIte, Option.map_none, Option.getD_none,
      List.nil_append, List.append_assoc,
      Array.toList_append, Array.toList_map, Array.toList_range,
      List.map_cons, List.map_nil,
      eval_colVar, eval_constWord, hcol343, hcol344, hcol345,
      hhi0_14, hhi0_11, hhi1_14, hhi1_11, hout0 0 (by decide), hout0 1 (by decide), hout0_14,
      List.getElem!_toArray, List.getElem!_cons_zero, List.getElem!_cons_succ, hhiLane, kout0_two,
      sphincsSigPulls, kin, koutWide, kout0, kout1, show List.range 2 = [0, 1] from rfl,
      show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl, List.cons_append]

end LeanCircuitFormal.Sphincs

end
