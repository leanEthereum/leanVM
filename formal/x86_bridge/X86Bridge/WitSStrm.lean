module

public import X86Bridge.WitSTree

/-!
# `lean_sphincs_hints` end to end: the x86 model's streams are `formal/`'s `sphincsHints`

`NewCall0SModel.lsHs` pushes `Hints::push` by `Hints::push` into streams of 128-bit registers. Read as `E` (`strmE`),
they are the streams of `formal/`'s pushes `sphincsHints` pushed in order from none (`pushStrm`): `sp_rand`,
`sp_unused` (`unused_eq`), 24 `sp_fors_secrets`, each FORS tree's 10 `sp_fors_nodes` (`hsNode_eq`), then per layer,
bottom first, `sp_counter`, 22 `digits`, 64 `chain_starts` and the tree's `siblings` (`hsLay_eq`), each layer signing
the root below (`root_eq`). The model fails (`InvalidSignature`) exactly when `formal/`'s `sphincsHintsBuild` fails.

`lsHs_rel`: under `SRel` and `count`'s model being `count`; `lsHs_formal`: over a memory with the image loaded holding
a raw signer's element (`sElem`), for the signer `decode` reads (`sSigner`).
-/

@[expose] public section

namespace X86Bridge.Wit

open X86 LeanVM.FvEntry LeanVM.Parameters LeanVM.Guest.Prover HashSig.OverPermutation
open X86.Pilot.NewCall0XModel (cnt nm)
open X86.Pilot.NewCall0SModel (hmsgB expB hsSec hsNode hsF digS hsDig hsCs hsSib hsLay layS stL lsHs encD wleaf tcur
  fcur fkids tkids fkey hL sL lfL dgt dsum v16 be32 ctrN wA secA randA leafS idxS)
open X86.Pilot.ADCallees (Strm hPush)
open X86Bridge.BatchAD (vE)

theorem finRange_flatMap {β : Type} {n : ℕ} (f : Fin n → List β) (g : ℕ → List β) (hfg : ∀ i : Fin n, f i = g i.val) :
    (List.finRange n).flatMap f = (List.range n).flatMap g := by
  rw [List.flatMap_def, List.flatMap_def, finRange_map f g hfg]

/-- The FORS key of a signer. -/
abbrev fKey (pk : Sphincs.PublicKey) (msg : HashSig.Message) (σ : Sphincs.Signature) : HashSig.Digest :=
  Id.run (Sphincs.Verification.forsRecover (m := Id) LeanVM.Semantics.keccakF1600 pk.publicSeed
    (Sphincs.digestIndex (sDig pk msg σ)) (Sphincs.digestForsLeaves (sDig pk msg σ)) σ.forsOpening)

/-- Whether layer `l`'s counter encodes `S`. -/
abbrev encOk (pk : Sphincs.PublicKey) (σ : Sphincs.Signature) (index : Sphincs.Index) {l : ℕ} (hl : l < 3)
    (S : HashSig.Digest) : Bool :=
  (Id.run (Sphincs.Verification.encode (m := Id) LeanVM.Semantics.keccakF1600 pk.publicSeed ⟨l, hl⟩
    (Sphincs.treeOfIndex ⟨l, hl⟩ index) (Sphincs.leafOfIndex ⟨l, hl⟩ index) S (σ.layers ⟨l, hl⟩).counter)).isSome

/-- Layer `l`'s hints and root over `S`. -/
abbrev layF (pk : Sphincs.PublicKey) (σ : Sphincs.Signature) (index : Sphincs.Index) {l : ℕ} (hl : l < 3)
    (S : HashSig.Digest) : List (String × Entry) × HashSig.Digest :=
  sphincsLayer pk.publicSeed index σ ⟨l, hl⟩ S

theorem strmE_nil : strmE [] = [] := rfl

theorem forsNodes_eq (P : HashSig.PublicParameter) (index : Sphincs.Index) (t : Sphincs.ForsTreeIndex)
    (leaf : Sphincs.ForsLeafIndex) (o : Sphincs.ForsTreeOpening) :
    sphincsForsNodes P index t leaf o = (List.range Sphincs.forsTreeHeight).map fun z => ("sp_fors_nodes",
      ordered (leaf.val.testBit z) (Id.run (foldPath (m := Id)
        (fun level node => Sphincs.Verification.tweakableHash LeanVM.Semantics.keccakF1600 P
          (.forsNode index t (level + 1) node)) leaf.val (fpath o) z
        (Id.run (Sphincs.Verification.forsLeafHash (m := Id) LeanVM.Semantics.keccakF1600 P index t leaf o.secret))))
        (fpath o z)) := rfl

theorem v16_pair (a b : HashSig.Digest) :
    [vE (v16 (HashSig.littleEndianBytes 16 a)), vE (v16 (HashSig.littleEndianBytes 16 b))] = [cell128 a, cell128 b] :=
  congrArg₂ (fun x y => [x, y]) (vE_v16_le a) (vE_v16_le b)

theorem dgt_lt (e : List UInt8) (i : ℕ) : dgt e i < 4 := Nat.mod_lt _ (by decide)

theorem pushFrom_flatMap_succ (hs : List StrmE) (F : ℕ → List (String × Entry)) (n : ℕ) :
    pushFrom hs ((List.range (n + 1)).flatMap F) = pushFrom (pushFrom hs ((List.range n).flatMap F)) (F n) := by
  rw [List.range_succ, List.flatMap_append, pushFrom_append]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]

section
variable {hHost : XHost} {d : DataMem} {T : BitVec 64} {pk : Sphincs.PublicKey} {msg : HashSig.Message}
  {σ : Sphincs.Signature} (h : SRel d T pk msg σ) (hc : ∀ n, n < 2 ^ 32 → vE (cnt d n) = count n)
  {index : Sphincs.Index} (hidx : idxS d T = index.val)

/-! ## FORS -/

include h hidx in
/-- **A FORS tree's climb**: `hsNode` pushes `sphincsForsNodes`'. -/
theorem hsNode_eq {c : ℕ} (hc : c < 24) (leaf : Sphincs.ForsLeafIndex) (hleaf : leafS d T c = leaf.val)
    (hs : List Strm) :
    strmE (hsNode d T c 10 hs) = pushFrom (strmE hs)
      (sphincsForsNodes pk.publicSeed index ⟨c, hc⟩ leaf (σ.forsOpening ⟨c, hc⟩)) := by
  rw [forsNodes_eq]
  simp only [hsNode]
  rw [strmE_foldl, pushFrom_map]
  refine foldl_congr' _ fun z hz H => ?_
  have hz' : z < 10 := List.mem_range.mp hz
  refine congrArg (hPushE H (nm "sp_fors_nodes")) ?_
  rw [fcur_eq h hidx hc leaf hleaf z (by omega)]
  unfold fkids ordered
  rw [hleaf, h.fp c z hc hz', testBit_ite]
  by_cases hb : leaf.val / 2 ^ z % 2 = 0
  · simp only [hb, ↓reduceIte, List.map_cons, List.map_nil]
    exact v16_pair _ _
  · simp only [hb, ↓reduceIte, List.map_cons, List.map_nil]
    exact v16_pair _ _

/-- The trees' climbs, as one function of the tree's number. -/
abbrev climbF (pk : Sphincs.PublicKey) (σ : Sphincs.Signature) (index : Sphincs.Index)
    (leaves : Sphincs.ForsTreeIndex → Sphincs.ForsLeafIndex) (c : ℕ) : List (String × Entry) :=
  if hc : c < 24 then sphincsForsNodes pk.publicSeed index ⟨c, hc⟩ (leaves ⟨c, hc⟩) (σ.forsOpening ⟨c, hc⟩) else []

include h hidx in
theorem hsF_eq (leaves : Sphincs.ForsTreeIndex → Sphincs.ForsLeafIndex)
    (hleaves : ∀ c (hc : c < 24), leafS d T c = (leaves ⟨c, hc⟩).val) :
    ∀ n, n ≤ 24 → strmE (hsF d T n) =
      pushFrom (strmE (hsSec d T 24)) ((List.range n).flatMap (climbF pk σ index leaves))
  | 0, _ => by simp only [hsF, List.range_zero, List.foldl_nil, List.flatMap_nil, pushFrom]
  | n + 1, hn => by
    have e : hsF d T (n + 1) = hsNode d T n 10 (hsF d T n) := by
      simp only [hsF, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [e, hsNode_eq h hidx (by omega) (leaves ⟨n, show n < 24 by omega⟩) (hleaves n (by omega)),
      hsF_eq leaves hleaves n (by omega),
      pushFrom_flatMap_succ]
    simp only [climbF, show n < 24 by omega, ↓reduceDIte]

include h hc in
/-- **The pushes before the climbs**: `sp_rand`, `sp_unused`, the 24 secrets. -/
theorem hsSec_eq : strmE (hsSec d T 24) = pushFrom []
    ([("sp_rand", [cell128 σ.randomizer]), ("sp_unused", sphincsUnusedEntry (sOuts pk msg σ))] ++
      (List.finRange Sphincs.forsTreeCount).map fun c => ("sp_fors_secrets", [cell128 (σ.forsOpening c).secret])) := by
  have hS : (List.finRange Sphincs.forsTreeCount).map (fun c => ("sp_fors_secrets", [cell128 (σ.forsOpening c).secret]))
      = (List.range 24).map fun c => ("sp_fors_secrets", [vE (word128 d (secA T c))]) :=
    finRange_map _ _ fun c => by rw [h.secW c.val c.isLt]
  rw [hS, pushFrom_append, pushFrom_map]
  simp only [hsSec]
  rw [strmE_foldl, strmE_hPush, strmE_hPush, unused_eq h hc]
  simp only [List.map_cons, List.map_nil, h.randW, pushFrom, List.foldl_cons, List.foldl_nil, strmE_nil]

/-! ## A layer -/

section
variable {l : ℕ} (hl : l < 3) (S : HashSig.Digest)

omit hHost in
theorem encode_eq : Id.run (Sphincs.Verification.encode (m := Id) LeanVM.Semantics.keccakF1600 pk.publicSeed ⟨l, hl⟩
    (Sphincs.treeOfIndex ⟨l, hl⟩ index) (Sphincs.leafOfIndex ⟨l, hl⟩ index) S (σ.layers ⟨l, hl⟩).counter) =
      Sphincs.TargetSum.decodeDigest (encDig pk σ index hl S) := by
  simp only [Sphincs.Verification.encode, Id.run_bind, Id.run_pure, encDig]

/-- The one-time leaf of a codeword layer. -/
abbrev leafV (pk : Sphincs.PublicKey) (σ : Sphincs.Signature) (index : Sphincs.Index) {l : ℕ} (hl : l < 3)
    (D : HashSig.Digest) : HashSig.Digest :=
  Id.run (Sphincs.Verification.leafHash (m := Id) LeanVM.Semantics.keccakF1600 pk.publicSeed ⟨l, hl⟩
    (Sphincs.treeOfIndex ⟨l, hl⟩ index) (Sphincs.leafOfIndex ⟨l, hl⟩ index)
    (fun i => Id.run (Sphincs.Verification.recoverChain (m := Id) LeanVM.Semantics.keccakF1600 pk.publicSeed ⟨l, hl⟩
      (Sphincs.treeOfIndex ⟨l, hl⟩ index) (Sphincs.leafOfIndex ⟨l, hl⟩ index) i (Sphincs.TargetSum.base2bDigits D i)
      ((σ.layers ⟨l, hl⟩).chainValues i))))

omit hHost in
theorem otsLeaf_ok (hv : Sphincs.TargetSum.Valid (Sphincs.TargetSum.base2bDigits (encDig pk σ index hl S))) :
    Id.run (Sphincs.Verification.otsLeaf (m := Id) LeanVM.Semantics.keccakF1600 pk.publicSeed ⟨l, hl⟩
      (Sphincs.treeOfIndex ⟨l, hl⟩ index) (Sphincs.leafOfIndex ⟨l, hl⟩ index) S (σ.layers ⟨l, hl⟩).counter
      (σ.layers ⟨l, hl⟩).chainValues) = some (leafV pk σ index hl (encDig pk σ index hl S)) := by
  have he : Id.run (Sphincs.Verification.encode (m := Id) LeanVM.Semantics.keccakF1600 pk.publicSeed ⟨l, hl⟩
      (Sphincs.treeOfIndex ⟨l, hl⟩ index) (Sphincs.leafOfIndex ⟨l, hl⟩ index) S (σ.layers ⟨l, hl⟩).counter) =
      some (Sphincs.TargetSum.base2bDigits (encDig pk σ index hl S)) := by
    rw [encode_eq hl S]
    unfold Sphincs.TargetSum.decodeDigest
    exact ite_eq_left hv
  unfold Sphincs.Verification.otsLeaf
  simp only [Id.run_bind, he, Id.run_pure, sequenceFin_id]

omit hHost in
theorem encode_isSome :
    (Id.run (Sphincs.Verification.encode (m := Id) LeanVM.Semantics.keccakF1600 pk.publicSeed ⟨l, hl⟩
      (Sphincs.treeOfIndex ⟨l, hl⟩ index) (Sphincs.leafOfIndex ⟨l, hl⟩ index) S (σ.layers ⟨l, hl⟩).counter)).isSome =
      decide (Sphincs.TargetSum.Valid (Sphincs.TargetSum.base2bDigits (encDig pk σ index hl S))) := by
  rw [encode_eq hl S]
  unfold Sphincs.TargetSum.decodeDigest
  by_cases hv : Sphincs.TargetSum.Valid (Sphincs.TargetSum.base2bDigits (encDig pk σ index hl S))
  · rw [ite_eq_left hv, decide_eq_true hv]
    rfl
  · rw [ite_eq_right hv, decide_eq_false hv]
    rfl

include h hidx in
theorem layS_ok (hv : Sphincs.TargetSum.Valid (Sphincs.TargetSum.base2bDigits (encDig pk σ index hl S)))
    (hs : List Strm) :
    layS d T l (some (HashSig.littleEndianBytes 16 S, hs)) =
      some (tcur d T l (wleaf d T l (HashSig.littleEndianBytes 16 (encDig pk σ index hl S))) (hL l),
        hsLay d T l (HashSig.littleEndianBytes 16 (encDig pk σ index hl S))
          (wleaf d T l (HashSig.littleEndianBytes 16 (encDig pk σ index hl S))) hs) := by
  have hd := (dsum_iff (encDig pk σ index hl S)).mpr hv
  simp only [layS, encD_eq h hidx hl S, hd, ↓reduceIte]

include h hidx in
theorem layS_bad (hv : ¬Sphincs.TargetSum.Valid (Sphincs.TargetSum.base2bDigits (encDig pk σ index hl S)))
    (hs : List Strm) : layS d T l (some (HashSig.littleEndianBytes 16 S, hs)) = none := by
  have hd : ¬dsum (HashSig.littleEndianBytes 16 (encDig pk σ index hl S)) = 128 := fun e => hv ((dsum_iff _).mp e)
  simp only [layS, encD_eq h hidx hl S, hd, ↓reduceIte]

include h hidx in
/-- **The root a codeword layer reaches** is `sphincsLayer`'s. -/
theorem root_eq (hv : Sphincs.TargetSum.Valid (Sphincs.TargetSum.base2bDigits (encDig pk σ index hl S))) :
    tcur d T l (wleaf d T l (HashSig.littleEndianBytes 16 (encDig pk σ index hl S))) (hL l) =
      HashSig.littleEndianBytes 16 (sphincsLayer pk.publicSeed index σ ⟨l, hl⟩ S).2 := by
  have ho := otsLeaf_ok hl S hv
  rw [wleaf_eq h hidx hl, show hL l = Sphincs.layerHeight ⟨l, hl⟩ from rfl,
    tcur_eq h hidx hl _ (Sphincs.layerHeight ⟨l, hl⟩) (Nat.le_refl _)]
  simp only [sphincsLayer, ho, Option.getD_some, leafV]

include h hc in
theorem counter_push (hs : List Strm) :
    strmE (hPush hs (nm "sp_counter") (expB d (be32 (ctrN d T l)))) =
      pushFrom (strmE hs) [("sp_counter", sphincsCounterEntry (σ.layers ⟨l, hl⟩).counter)] := by
  rw [strmE_hPush, h.ctr l hl]
  simp only [pushFrom, List.foldl_cons, List.foldl_nil]
  refine congrArg (hPushE (strmE hs) (nm "sp_counter")) ?_
  have hbe : Sphincs.bigEndianBytes 4 (σ.layers ⟨l, hl⟩).counter = be32 (σ.layers ⟨l, hl⟩).counter.toNat := ctr_be _
  unfold expB sphincsCounterEntry exponentBytes
  rw [hbe, List.map_map]
  refine List.map_congr_left fun b _ => ?_
  exact hc _ (by have := UInt8.toNat_lt b; omega)

include hc in
theorem digS_eq (e : List UInt8) {g : ℕ} (hg : g < 22) :
    vE ((digS d e).getD g 0) = count ((((List.range 64).map (dgt e)).drop (3 * g)).take 3 |>.foldr (· + 4 * ·) 0) := by
  unfold digS
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hg, Option.map_some, Option.getD_some,
    drop_take_range, List.foldr_map]
  have e1 : (List.range (min 3 (64 - 3 * g))).foldr (fun j acc => dgt e (3 * g + j) + 4 * acc) 0 =
      (List.range (min 3 (64 - 3 * g))).foldr (fun j a => a * 4 + dgt e (3 * g + j)) 0 := by
    congr 1
    funext j a
    omega
  rw [e1]
  refine hc _ (Nat.lt_of_lt_of_le (foldr4_lt (fun j => dgt e (3 * g + j)) (fun j => dgt_lt e _) _) ?_)
  rw [List.length_range]
  exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (Nat.min_le_left _ _)) (by decide)

include h hc in
theorem digits_push (D : HashSig.Digest) (hs : List Strm) :
    strmE (hsDig d T l (HashSig.littleEndianBytes 16 D) 22 hs) =
      pushFrom (strmE hs) ([("sp_counter", sphincsCounterEntry (σ.layers ⟨l, hl⟩).counter)] ++
        digitGroups ((List.finRange Sphincs.chainCount).map fun i => (Sphincs.TargetSum.base2bDigits D i).val)) := by
  have hdg : (List.finRange Sphincs.chainCount).map (fun i => (Sphincs.TargetSum.base2bDigits D i).val) =
      (List.range 64).map (dgt (HashSig.littleEndianBytes 16 D)) := finRange_map _ _ fun i => base2b_dgt D i
  rw [hdg, pushFrom_append, ← counter_push h hc hl hs]
  unfold digitGroups digitHints
  rw [List.length_map, List.length_range, show digitGroup = 3 from rfl, show (64 + 3 - 1) / 3 = 22 from rfl,
    List.map_map, pushFrom_map]
  simp only [hsDig]
  rw [strmE_foldl]
  refine foldl_congr' _ fun g hg H => ?_
  have hg' := List.mem_range.mp hg
  simp only [List.map_cons, List.map_nil, Function.comp_apply, digS_eq hc _ hg']

include h in
theorem starts_push (hs : List Strm) :
    strmE (hsCs d T l 64 hs) = pushFrom (strmE hs) ((List.finRange Sphincs.chainCount).map fun i =>
      ("chain_starts", [cell128 ((σ.layers ⟨l, hl⟩).chainValues i)])) := by
  have hS : (List.finRange Sphincs.chainCount).map (fun i =>
      ("chain_starts", [cell128 ((σ.layers ⟨l, hl⟩).chainValues i)])) =
      (List.range 64).map fun i => ("chain_starts", [vE (word128 d (wA T l i))]) :=
    finRange_map _ _ fun i => by rw [h.wW l i.val hl i.isLt]
  rw [hS, pushFrom_map]
  simp only [hsCs]
  rw [strmE_foldl]
  simp only [List.map_cons, List.map_nil]

include h hidx in
theorem siblings_push (v : HashSig.Digest) (hs : List Strm) :
    strmE (hsSib d T l (HashSig.littleEndianBytes 16 v) (hL l) hs) = pushFrom (strmE hs)
      ((List.range (Sphincs.layerHeight ⟨l, hl⟩)).map fun z => ("siblings",
        ordered ((Sphincs.leafOfIndex ⟨l, hl⟩ index).val.testBit z)
          (Id.run (Sphincs.Verification.treeFold (m := Id) LeanVM.Semantics.keccakF1600 pk.publicSeed ⟨l, hl⟩
            (Sphincs.treeOfIndex ⟨l, hl⟩ index) (Sphincs.leafOfIndex ⟨l, hl⟩ index)
            (Sphincs.Verification.layerPath σ ⟨l, hl⟩) z v))
          (Sphincs.Verification.layerPath σ ⟨l, hl⟩ z))) := by
  rw [pushFrom_map]
  simp only [X86.Pilot.NewCall0SModel.hsSib]
  rw [strmE_foldl]
  refine foldl_congr' _ fun z hz H => ?_
  have hz' : z < hL l := List.mem_range.mp hz
  refine congrArg (hPushE H (nm "siblings")) ?_
  rw [tcur_eq h hidx hl v z (Nat.le_of_lt hz')]
  unfold tkids ordered
  rw [lfL_eq hidx hl, h.pn l z hl hz', testBit_ite]
  by_cases hb : (Sphincs.leafOfIndex ⟨l, hl⟩ index).val / 2 ^ z % 2 = 0
  · simp only [hb, ↓reduceIte, List.map_cons, List.map_nil]
    exact v16_pair _ _
  · simp only [hb, ↓reduceIte, List.map_cons, List.map_nil]
    exact v16_pair _ _

include h hc hidx in
/-- **A codeword layer's pushes** are `sphincsLayer`'s. -/
theorem hsLay_eq (hv : Sphincs.TargetSum.Valid (Sphincs.TargetSum.base2bDigits (encDig pk σ index hl S)))
    (hs : List Strm) :
    strmE (hsLay d T l (HashSig.littleEndianBytes 16 (encDig pk σ index hl S))
        (wleaf d T l (HashSig.littleEndianBytes 16 (encDig pk σ index hl S))) hs) =
      pushFrom (strmE hs) (sphincsLayer pk.publicSeed index σ ⟨l, hl⟩ S).1 := by
  have ho := otsLeaf_ok hl S hv
  have he : Id.run (Sphincs.Verification.encode (m := Id) LeanVM.Semantics.keccakF1600 pk.publicSeed ⟨l, hl⟩
      (Sphincs.treeOfIndex ⟨l, hl⟩ index) (Sphincs.leafOfIndex ⟨l, hl⟩ index) S (σ.layers ⟨l, hl⟩).counter) =
      some (Sphincs.TargetSum.base2bDigits (encDig pk σ index hl S)) := by
    rw [encode_eq hl S]
    unfold Sphincs.TargetSum.decodeDigest
    exact ite_eq_left hv
  unfold hsLay
  rw [wleaf_eq h hidx hl, siblings_push h hidx hl, starts_push h hl, digits_push h hc hl]
  simp only [sphincsLayer, he, ho, Option.map_some, Option.getD_some, pushFrom_append, leafV]
  rfl

end

/-! ## `lean_sphincs_hints` -/

theorem sphincsHints_eq (pk : Sphincs.PublicKey) (msg : HashSig.Message) (σ : Sphincs.Signature) :
    sphincsHints pk msg σ =
      [("sp_rand", [cell128 σ.randomizer]), ("sp_unused", sphincsUnusedEntry (sOuts pk msg σ))] ++
        (List.finRange Sphincs.forsTreeCount).map (fun c => ("sp_fors_secrets", [cell128 (σ.forsOpening c).secret])) ++
        (List.finRange Sphincs.forsTreeCount).flatMap (fun c => sphincsForsNodes pk.publicSeed
          (Sphincs.digestIndex (sDig pk msg σ)) c (Sphincs.digestForsLeaves (sDig pk msg σ) c) (σ.forsOpening c)) ++
        (layF pk σ (Sphincs.digestIndex (sDig pk msg σ)) (l := 0) (by decide) (fKey pk msg σ)).1 ++
        (layF pk σ (Sphincs.digestIndex (sDig pk msg σ)) (l := 1) (by decide)
          (layF pk σ (Sphincs.digestIndex (sDig pk msg σ)) (l := 0) (by decide) (fKey pk msg σ)).2).1 ++
        (layF pk σ (Sphincs.digestIndex (sDig pk msg σ)) (l := 2) (by decide)
          (layF pk σ (Sphincs.digestIndex (sDig pk msg σ)) (l := 1) (by decide)
            (layF pk σ (Sphincs.digestIndex (sDig pk msg σ)) (l := 0) (by decide) (fKey pk msg σ)).2).2).1 := rfl

theorem sphincsHintsBuild_eq (pk : Sphincs.PublicKey) (msg : HashSig.Message) (σ : Sphincs.Signature) :
    sphincsHintsBuild (pk, msg, σ) =
      (encOk pk σ (Sphincs.digestIndex (sDig pk msg σ)) (l := 0) (by decide) (fKey pk msg σ) &&
        encOk pk σ (Sphincs.digestIndex (sDig pk msg σ)) (l := 1) (by decide)
          (layF pk σ (Sphincs.digestIndex (sDig pk msg σ)) (l := 0) (by decide) (fKey pk msg σ)).2 &&
        encOk pk σ (Sphincs.digestIndex (sDig pk msg σ)) (l := 2) (by decide)
          (layF pk σ (Sphincs.digestIndex (sDig pk msg σ)) (l := 1) (by decide)
            (layF pk σ (Sphincs.digestIndex (sDig pk msg σ)) (l := 0) (by decide) (fKey pk msg σ)).2).2) := rfl

include h hc in
/-- **`lean_sphincs_hints` is `formal/`'s `sphincsHints`**: the x86 model's streams read as `E` are those of
`sphincsHints`' pushes, and it fails exactly when `sphincsHintsBuild` does. -/
theorem lsHs_rel :
    (lsHs d T).map strmE =
      if sphincsHintsBuild (pk, msg, σ) then some (pushStrm (sphincsHints pk msg σ)) else none := by
  have hidx := idxS_eq h
  have hleaves : ∀ c (hc : c < 24), leafS d T c = (Sphincs.digestForsLeaves (sDig pk msg σ) ⟨c, hc⟩).val :=
    fun c hc => leafS_eq h hc
  have hk : fkey d T = HashSig.littleEndianBytes 16 (fKey pk msg σ) := fkey_eq h hidx _ hleaves
  have hF : strmE (hsF d T 24) = pushFrom (pushFrom []
      ([("sp_rand", [cell128 σ.randomizer]), ("sp_unused", sphincsUnusedEntry (sOuts pk msg σ))] ++
        (List.finRange Sphincs.forsTreeCount).map (fun c => ("sp_fors_secrets", [cell128 (σ.forsOpening c).secret]))))
      ((List.finRange Sphincs.forsTreeCount).flatMap (fun c => sphincsForsNodes pk.publicSeed
        (Sphincs.digestIndex (sDig pk msg σ)) c (Sphincs.digestForsLeaves (sDig pk msg σ) c) (σ.forsOpening c))) := by
    rw [hsF_eq h hidx _ hleaves 24 (Nat.le_refl _), hsSec_eq h hc,
      finRange_flatMap _ (climbF pk σ (Sphincs.digestIndex (sDig pk msg σ)) (Sphincs.digestForsLeaves (sDig pk msg σ)))
        fun c => by simp only [climbF, show c.val < 24 from c.isLt, ↓reduceDIte]]
    rfl
  have h0 : (0 : ℕ) < 3 := by decide
  have h1 : (1 : ℕ) < 3 := by decide
  have h2 : (2 : ℕ) < 3 := by decide
  rw [sphincsHintsBuild_eq, sphincsHints_eq]
  simp only [lsHs, stL, show List.range 3 = [0, 1, 2] from rfl, List.foldl_cons, List.foldl_nil]
  rw [hk]
  simp only [encOk, encode_isSome]
  by_cases v0 : Sphincs.TargetSum.Valid (Sphincs.TargetSum.base2bDigits
      (encDig pk σ (Sphincs.digestIndex (sDig pk msg σ)) h0 (fKey pk msg σ)))
  · rw [layS_ok h hidx h0 _ v0, root_eq h hidx h0 _ v0]
    by_cases v1 : Sphincs.TargetSum.Valid (Sphincs.TargetSum.base2bDigits
        (encDig pk σ (Sphincs.digestIndex (sDig pk msg σ)) h1
          (layF pk σ (Sphincs.digestIndex (sDig pk msg σ)) h0 (fKey pk msg σ)).2))
    · rw [layS_ok h hidx h1 _ v1, root_eq h hidx h1 _ v1]
      by_cases v2 : Sphincs.TargetSum.Valid (Sphincs.TargetSum.base2bDigits
          (encDig pk σ (Sphincs.digestIndex (sDig pk msg σ)) h2
            (layF pk σ (Sphincs.digestIndex (sDig pk msg σ)) h1
              (layF pk σ (Sphincs.digestIndex (sDig pk msg σ)) h0 (fKey pk msg σ)).2).2))
      · rw [layS_ok h hidx h2 _ v2]
        simp only [decide_eq_true v0, decide_eq_true v1, decide_eq_true v2, Bool.and_self, ↓reduceIte,
          Option.map_some]
        refine congrArg some ?_
        rw [hsLay_eq h hc hidx h2 _ v2, hsLay_eq h hc hidx h1 _ v1, hsLay_eq h hc hidx h0 _ v0, hF]
        unfold pushStrm
        simp only [pushFrom_append]
      · rw [layS_bad h hidx h2 _ v2]
        simp only [decide_eq_false v2, Bool.and_false, Bool.false_eq_true, ↓reduceIte, Option.map_none]
    · rw [layS_bad h hidx h1 _ v1]
      simp only [layS, decide_eq_false v1, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
        Option.map_none]
  · rw [layS_bad h hidx h0 _ v0]
    simp only [layS, decide_eq_false v0, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Option.map_none]

end

/-- **`lean_sphincs_hints` of a raw signer**: over a memory with the image loaded holding the signer's element, the
x86 model's streams read as `E` are those of `formal/`'s `sphincsHints` on the signer `decode` reads, and it fails
exactly when `sphincsHintsBuild` does. -/
theorem lsHs_formal {hHost : XHost} {m : MachineData} {T : BitVec 64} {s : List UInt8 × List UInt8 × List UInt8}
    (hi : X86.Code.ImageLoaded m) (hM : Mapped m.dmem T 7804)
    (hb : X86.Pilot.ADCallees.bytesAt m.dmem T 7804 = X86.Pilot.FvPModel.sElem s)
    (h1 : s.1.length = 32) (h2 : s.2.1.length = 32) (h3 : s.2.2.length = 7740) :
    (lsHs m.dmem T).map strmE =
      if sphincsHintsBuild (sSigner s) then some (pushStrm (sphincsHints (sSigner s).1 (sSigner s).2.1 (sSigner s).2.2))
      else none :=
  lsHs_rel (srel_of hM hb h1 h2 h3) fun _ hn => vE_cnt hi hn

end X86Bridge.Wit

end
