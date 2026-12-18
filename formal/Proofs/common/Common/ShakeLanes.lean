module

public import Common.Shake

/-!
# SHAKE256-320 on lanes and on bytes

The statement holds the state of SHAKE256-320 as `25` lanes (`LeanVM.Semantics.KeccakState`) and
`LeanPcs.shake256_320With` as a function of a permutation of the lanes; the proofs of `common` hold
it as bytes (`Common.SState`: 40 digest bytes, 96 more bytes of the rate, 64 bytes of capacity) and
as the sponge over a permutation of the bytes (`Common.spongeWith Common.shakePadding`). Byte
`8i + k` is byte `k` of lane `i`, little-endian (`SState.toRpm`, `Digest320.ofRpm`).

* `shakeStateEquiv`, `digest320Equiv`: the two bijections.
* `shake256_320With_rpm`: SHAKE256-320 over a permutation `π` of the lane states is `common`'s
  sponge over `π` read on bytes, in every monad.
* `shakeNF_of_keep`: a state keeping lanes `16..24` of another keeps its capacity and its byte
  `135`, so the block that leads from one to the other is non-final (`Common.shakeNF`).
-/

@[expose] public section

open OracleComp OracleSpec

namespace LeanVM.RpmVcv

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash

/-! ## The state -/

@[simp] theorem length_shakeToBytes (x : Common.SState) : x.toBytes.length = 200 := by
  simp [Common.SState.toBytes]

/-- Lengths of byte lists, for `omega`. -/
macro "slen_omega" : tactic =>
  `(tactic| (simp only [List.length_append, List.length_ofFn, Vector.length_toList,
    Common.SState.toBytes] at *; omega))

theorem shake_ofBytes_toBytes (x : Common.SState) : Common.SState.ofBytes x.toBytes = x := by
  obtain ⟨⟨a, b⟩, c⟩ := x
  simp only [Common.SState.ofBytes, Common.SState.toBytes, Prod.mk.injEq]
  refine ⟨⟨Vector.ext fun i hi ↦ ?_, Vector.ext fun i hi ↦ ?_⟩, Vector.ext fun i hi ↦ ?_⟩ <;>
    simp only [Vector.getElem_ofFn] <;>
    rw [List.getD_eq_getElem _ _ (by slen_omega)]
  · rw [List.getElem_append_left (by slen_omega), List.getElem_append_left (by slen_omega),
      Vector.getElem_toList]
  · rw [List.getElem_append_left (by slen_omega), List.getElem_append_right (by slen_omega),
      Vector.getElem_toList]
    simp only [Vector.length_toList, Nat.add_sub_cancel_left]
  · rw [List.getElem_append_right (by slen_omega), Vector.getElem_toList]
    simp only [List.length_append, Vector.length_toList, Nat.add_sub_cancel_left]

theorem shake_toBytes_ofBytes (bs : List UInt8) (h : bs.length = 200) :
    (Common.SState.ofBytes bs).toBytes = bs := by
  refine List.ext_getElem (by slen_omega) fun j h1 h2 ↦ ?_
  simp only [Common.SState.ofBytes, Common.SState.toBytes, Vector.toList_ofFn]
  by_cases j1 : j < 40
  · rw [List.getElem_append_left (by slen_omega), List.getElem_append_left (by slen_omega),
      List.getElem_ofFn, List.getD_eq_getElem _ _ (by omega)]
  · by_cases j2 : j < 136
    · rw [List.getElem_append_left (by slen_omega), List.getElem_append_right (by slen_omega),
        List.getElem_ofFn, List.getD_eq_getElem _ _ (by slen_omega)]
      simp only [List.length_ofFn]
      congr 1; omega
    · rw [List.getElem_append_right (by slen_omega), List.getElem_ofFn,
        List.getD_eq_getElem _ _ (by slen_omega)]
      simp only [List.length_append, List.length_ofFn]
      have e : 136 + (j - (40 + 96)) = j := by omega
      simp only [e]

theorem shake_toBytes_toRpm (s : KeccakState) :
    (SState.toRpm s).toBytes = lanesBytes s.toList :=
  shake_toBytes_ofBytes (lanesBytes s.toList) (by simp)

theorem shake_ofRpm_toRpm (s : KeccakState) : SState.ofRpm (SState.toRpm s) = s := by
  refine Vector.ext fun i hi ↦ ?_
  rw [SState.ofRpm, Vector.getElem_ofFn, shake_toBytes_toRpm, leLane_lanesBytes _ _ (by simpa)]
  simp

theorem shake_toRpm_ofRpm (x : Common.SState) : SState.toRpm (SState.ofRpm x) = x := by
  show Common.SState.ofBytes (lanesBytes (SState.ofRpm x).toList) = x
  rw [SState.ofRpm, Vector.toList_ofFn, lanesBytes_ofFn_leLane _ 25 (by simp), shake_ofBytes_toBytes]

/-- **The SHAKE256-320 state as lanes and as bytes.** -/
def shakeStateEquiv : KeccakState ≃ Common.SState where
  toFun := SState.toRpm
  invFun := SState.ofRpm
  left_inv := shake_ofRpm_toRpm
  right_inv := shake_toRpm_ofRpm

@[simp] theorem shakeStateEquiv_apply (s : KeccakState) : shakeStateEquiv s = SState.toRpm s :=
  rfl

@[simp] theorem shakeStateEquiv_symm_apply (x : Common.SState) :
    shakeStateEquiv.symm x = SState.ofRpm x := rfl

/-- The zero state. -/
theorem shake_toRpm_zero : SState.toRpm (Vector.replicate 25 0) = Common.SState.zero := by
  rw [← shake_ofBytes_toBytes Common.SState.zero]
  show Common.SState.ofBytes (lanesBytes (Vector.replicate 25 0).toList) = _
  rw [Vector.toList_replicate, lanesBytes_replicate_zero]
  simp only [Common.SState.zero, Common.SState.toBytes, Vector.toList_replicate,
    List.replicate_append_replicate]

theorem shake_ofRpm_zero : SState.ofRpm Common.SState.zero = Vector.replicate 25 0 := by
  rw [← shake_toRpm_zero, shake_ofRpm_toRpm]

/-! ## The digest -/

theorem toList_digest320ToRpm (d : LeanPcs.Digest320) :
    (Digest320.toRpm d).toList = lanesBytes d.toList := by
  refine List.ext_getElem (by simp [Digest320.toRpm]) fun j h1 h2 ↦ ?_
  simp only [Digest320.toRpm, Vector.toList_ofFn, List.getElem_ofFn, LeanPcs.digestBytes]
  rw [List.getD_eq_getElem _ _ (by simpa [lanesBytes] using h2)]
  rfl

theorem digest320OfRpm_toRpm (d : LeanPcs.Digest320) : Digest320.ofRpm (Digest320.toRpm d) = d := by
  have e : ∀ k (hk : k < 5), littleEndianLane (Digest320.toRpm d).toList k = d[k] := fun k hk ↦ by
    rw [toList_digest320ToRpm, leLane_lanesBytes _ _ (by simpa)]
    simp
  refine Vector.ext fun i hi ↦ ?_
  rw [Digest320.ofRpm, LeanPcs.digestOfBytes, Vector.getElem_ofFn]
  exact e i hi

theorem digest320ToRpm_ofRpm (d : Common.SDigest) : Digest320.toRpm (Digest320.ofRpm d) = d := by
  apply Vector.toList_inj.mp
  rw [toList_digest320ToRpm]
  have e : (Digest320.ofRpm d).toList = List.ofFn fun i : Fin 5 ↦ littleEndianLane d.toList i := by
    simp [Digest320.ofRpm, LeanPcs.digestOfBytes, Vector.toList_ofFn, List.ofFn_succ]
  rw [e, lanesBytes_ofFn_leLane _ 5 (by simp)]

/-- **The SHAKE256-320 digest as lanes and as bytes.** -/
def digest320Equiv : LeanPcs.Digest320 ≃ Common.SDigest where
  toFun := Digest320.toRpm
  invFun := Digest320.ofRpm
  left_inv := digest320OfRpm_toRpm
  right_inv := digest320ToRpm_ofRpm

@[simp] theorem digest320Equiv_apply (d : LeanPcs.Digest320) :
    digest320Equiv d = Digest320.toRpm d := rfl

@[simp] theorem digest320Equiv_symm_apply (d : Common.SDigest) :
    digest320Equiv.symm d = Digest320.ofRpm d := rfl

/-! ## Absorbing a block -/

theorem shake_toRpm_fst_fst (s : KeccakState) (j : ℕ) (hj : j < 40) :
    (SState.toRpm s).1.1[j] = (wordBytes (s[j / 8]'(by omega))).getD (j % 8) 0 := by
  rw [← lanesBytes_getD s j (by omega)]
  simp [SState.toRpm, Common.SState.ofBytes, lanesBytes]

theorem shake_toRpm_fst_snd (s : KeccakState) (j : ℕ) (hj : j < 96) :
    (SState.toRpm s).1.2[j] =
      (wordBytes (s[(40 + j) / 8]'(by omega))).getD ((40 + j) % 8) 0 := by
  rw [← lanesBytes_getD s (40 + j) (by omega)]
  simp [SState.toRpm, Common.SState.ofBytes, lanesBytes]

theorem shake_toRpm_snd (s : KeccakState) (j : ℕ) (hj : j < 64) :
    (SState.toRpm s).2[j] =
      (wordBytes (s[(136 + j) / 8]'(by omega))).getD ((136 + j) % 8) 0 := by
  rw [← lanesBytes_getD s (136 + j) (by omega)]
  simp [SState.toRpm, Common.SState.ofBytes, lanesBytes]

/-- **XORing a block's lanes into the rate is XORing its bytes.** -/
theorem shake_toRpm_absorbInput (s : KeccakState) (block : List UInt8) :
    SState.toRpm (Vector.ofFn fun i : Fin 25 ↦
        if i.val < 17 then Keccak.lane s i ^^^ littleEndianLane block i else Keccak.lane s i) =
      Common.absorb (SState.toRpm s) (Common.SBlock.ofBytes block) := by
  set v : KeccakState := Vector.ofFn fun i : Fin 25 ↦
    if i.val < 17 then Keccak.lane s i ^^^ littleEndianLane block i else Keccak.lane s i with hv
  have hin : ∀ i (hi : i < 17), v[i]'(by omega) = s[i]'(by omega) ^^^ littleEndianLane block i := by
    intro i hi
    rw [hv, Vector.getElem_ofFn]
    simp only [hi, ↓reduceIte, lane_eq_getElem s i (by omega)]
  have hout : ∀ i (hi : 17 ≤ i) (hi' : i < 25), v[i] = s[i] := by
    intro i hi hi'
    rw [hv, Vector.getElem_ofFn]
    simp only [show ¬ i < 17 by omega, ↓reduceIte, lane_eq_getElem s i hi']
  have hblk : ∀ j (hj : j < 136), (wordBytes (v[j / 8]'(by omega))).getD (j % 8) 0 =
      (wordBytes (s[j / 8]'(by omega))).getD (j % 8) 0 ^^^ block.getD j 0 := by
    intro j hj
    rw [hin (j / 8) (by omega), wordBytes_xor_getD _ _ _ (by omega),
      wordBytes_leLane_getD _ _ _ (by omega)]
    congr 2
    omega
  refine Prod.ext (Prod.ext (Vector.ext fun j hj ↦ ?_) (Vector.ext fun j hj ↦ ?_))
    (Vector.ext fun j hj ↦ ?_)
  · change _ = (Vector.zipWith (· ^^^ ·) (SState.toRpm s).1.1 _)[j]
    rw [Vector.getElem_zipWith, shake_toRpm_fst_fst _ _ hj, shake_toRpm_fst_fst _ _ hj,
      hblk j (by omega), Common.SBlock.ofBytes, Vector.getElem_ofFn]
  · change _ = (Vector.zipWith (· ^^^ ·) (SState.toRpm s).1.2 _)[j]
    rw [Vector.getElem_zipWith, shake_toRpm_fst_snd _ _ hj, shake_toRpm_fst_snd _ _ hj,
      hblk (40 + j) (by omega), Common.SBlock.ofBytes, Vector.getElem_ofFn]
  · change (SState.toRpm v).2[j] = (SState.toRpm s).2[j]
    rw [shake_toRpm_snd _ _ hj, shake_toRpm_snd _ _ hj, hout _ (by omega) (by omega)]

/-! ## The padding -/

theorem length_shakePadBlock (data : List UInt8) (h : data.length < 136) :
    (LeanPcs.shakePadBlock data).length = 136 := by
  simp only [LeanPcs.shakePadBlock, List.length_modify, List.length_append, List.length_replicate,
    rate]
  omega

/-- The last block: the padding of fewer than `136` bytes is `shakePadBlock`. -/
theorem shakePadBytes_eq_shakePadBlock (data : List UInt8) (h : data.length < 136) :
    Common.shakePadBytes data = LeanPcs.shakePadBlock data := by
  have hm : data.length % 136 = data.length := Nat.mod_eq_of_lt h
  unfold Common.shakePadBytes
  simp only [hm]
  apply List.ext_getElem?
  intro j
  simp only [LeanPcs.shakePadBlock, rate, padLast, List.getElem?_modify]
  rcases Nat.lt_or_ge j data.length with hj | hj
  · have h1 : ¬ data.length = j := by omega
    have h2 : ¬ 136 - 1 = j := by omega
    rw [apply_ite (fun l : List UInt8 ↦ l[j]?)]
    simp [List.getElem?_append_left hj, h1, h2]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [apply_ite (fun l : List UInt8 ↦ l[data.length + k]?)]
  simp only [List.append_assoc, List.getElem?_append_right hj, Nat.add_sub_cancel_left,
    List.getElem?_replicate]
  by_cases h135 : data.length = 135
  · rcases k with _ | k <;> simp [h135]
  · rcases k with _ | k
    · simp [h, h135]
      omega
    · have e1 : (136 - 1 = data.length + (k + 1)) = (k = 134 - data.length) := propext (by omega)
      have e2 : (data.length = data.length + (k + 1)) = False := eq_false (by omega)
      simp only [h135, e1, e2, ↓reduceIte, List.singleton_append, List.getElem?_cons_succ,
        List.getElem?_append, List.length_replicate, List.getElem?_replicate]
      rcases Nat.lt_trichotomy k (134 - data.length) with hk | rfl | hk
      · simp [hk, show k + 1 < 136 - data.length by omega]
        omega
      · simp [show 134 - data.length + 1 < 136 - data.length by omega]
      · simp only [show ¬ k < 134 - data.length by omega,
          show ¬ k + 1 < 136 - data.length by omega, ↓reduceIte]
        exact List.getElem?_eq_none (by simp only [List.length_singleton]; omega)

/-- Long data: the padding of at least `136` bytes is the first block, then the padding of the
rest. -/
theorem shakePadBytes_of_le (data : List UInt8) (h : 136 ≤ data.length) :
    Common.shakePadBytes data = data.take 136 ++ Common.shakePadBytes (data.drop 136) := by
  have hm : (data.drop 136).length % 136 = data.length % 136 := by
    rw [List.length_drop]; omega
  unfold Common.shakePadBytes
  rw [hm]
  split_ifs <;> simp only [List.append_assoc, ← List.append_assoc (data.take 136),
    List.take_append_drop]

theorem toSBlocks_of_le (l : List UInt8) (h : 136 ≤ l.length) :
    Common.toSBlocks l = Common.SBlock.ofBytes (l.take 136) :: Common.toSBlocks (l.drop 136) := by
  match l, h with
  | b :: bs, _ => rw [Common.toSBlocks]

/-! ## SHAKE256-320 over a permutation -/

section Sponge

variable {m : Type → Type} [Monad m] [LawfulMonad m] (π : Common.SState → m Common.SState)

/-- A permutation of the byte states, read on lane states. -/
def shakeLanePerm : KeccakState → m KeccakState := fun s ↦ SState.ofRpm <$> π (SState.toRpm s)

omit [LawfulMonad m] in
theorem absorbBlockWith_shakeLanePerm (s : KeccakState) (block : List UInt8) :
    absorbBlockWith (shakeLanePerm π) s block =
      SState.ofRpm <$> π (Common.absorb (SState.toRpm s) (Common.SBlock.ofBytes block)) := by
  rw [absorbBlockWith, shakeLanePerm, shake_toRpm_absorbInput]

theorem shakeAbsorbWith_shakeLanePerm : ∀ (n : ℕ) (s : KeccakState) (data : List UInt8),
    data.length / 136 = n →
    LeanPcs.shakeAbsorbWith (shakeLanePerm π) n s data =
      SState.ofRpm <$> Common.absorbAll π (SState.toRpm s)
        (Common.toSBlocks (Common.shakePadBytes data))
  | 0, s, data, h => by
    have hl : data.length < 136 := by omega
    rw [shakePadBytes_eq_shakePadBlock data hl,
      toSBlocks_of_le _ (by rw [length_shakePadBlock _ hl]),
      List.take_of_length_le (by rw [length_shakePadBlock _ hl]),
      List.drop_of_length_le (by rw [length_shakePadBlock _ hl])]
    simp only [LeanPcs.shakeAbsorbWith, absorbBlockWith_shakeLanePerm, Common.absorbAll_cons,
      Common.toSBlocks, Common.absorbAll_nil, bind_pure]
  | n + 1, s, data, h => by
    have hl : 136 ≤ data.length := by omega
    have hd : (data.drop 136).length / 136 = n := by rw [List.length_drop]; omega
    have h136 : (data.take 136).length = 136 := by rw [List.length_take]; omega
    rw [shakePadBytes_of_le data hl,
      toSBlocks_of_le _ (by rw [List.length_append, h136]; omega),
      List.take_append_of_le_length (by rw [h136]), List.take_take, Nat.min_self,
      List.drop_append_of_le_length (by rw [h136]),
      List.drop_of_length_le (by rw [h136]), List.nil_append]
    simp only [LeanPcs.shakeAbsorbWith, absorbBlockWith_shakeLanePerm, Common.absorbAll_cons,
      bind_map_left, map_bind, rate]
    refine bind_congr fun y ↦ ?_
    rw [shakeAbsorbWith_shakeLanePerm n _ _ hd, shake_toRpm_ofRpm]

/-- **SHAKE256-320 over a permutation is `common`'s sponge over it**, in every monad: the sponge
of rate 136 bytes and capacity 512 bits, with the SHAKE256 padding, from the zero state, its first
40 bytes read as five little-endian lanes. -/
theorem shake256_320With_rpm (data : List UInt8) :
    LeanPcs.shake256_320With (shakeLanePerm π) data =
      Digest320.ofRpm <$> Common.spongeWith Common.shakePadding Common.SState.zero π data := by
  rw [LeanPcs.shake256_320With,
    shakeAbsorbWith_shakeLanePerm π (data.length / rate) _ data rfl, shake_toRpm_zero,
    Common.spongeWith, bind_map_left, Functor.map_map, map_eq_bind_pure_comp]
  refine bind_congr fun y ↦ ?_
  have e : ∀ i (hi : i < 5), Keccak.lane (SState.ofRpm y) i = littleEndianLane y.1.1.toList i := by
    intro i hi
    rw [lane_eq_getElem _ _ (by omega), SState.ofRpm, Vector.getElem_ofFn]
    show littleEndianLane (y.1.1.toList ++ y.1.2.toList ++ y.2.toList) i = _
    rw [List.append_assoc, leLane_append_left _ _ _ (by simp only [Vector.length_toList]; omega)]
  have hv : (#v[Keccak.lane (SState.ofRpm y) 0, Keccak.lane (SState.ofRpm y) 1,
      Keccak.lane (SState.ofRpm y) 2, Keccak.lane (SState.ofRpm y) 3,
      Keccak.lane (SState.ofRpm y) 4] : LeanPcs.Digest320) = Digest320.ofRpm y.1.1 := by
    simp only [Digest320.ofRpm, LeanPcs.digestOfBytes, e 0 (by norm_num), e 1 (by norm_num),
      e 2 (by norm_num), e 3 (by norm_num), e 4 (by norm_num)]
    rfl
  rw [hv]
  rfl

end Sponge


/-! ## Relating the permutation on lanes and on bytes -/

theorem absorbAll_rel_shake {σ₁ σ₂ : Type} {proj : σ₁ → σ₂}
    (π₁ : Common.SState → StateT σ₁ ProbComp Common.SState)
    (π₂ : Common.SState → StateT σ₂ ProbComp Common.SState) (h : ∀ x, StRel proj (π₁ x) (π₂ x)) :
    ∀ (st : Common.SState) (bs : List Common.SBlock),
      StRel proj (Common.absorbAll π₁ st bs) (Common.absorbAll π₂ st bs)
  | st, [] => StRel.pure proj st
  | st, B :: bs => by
    rw [Common.absorbAll_cons, Common.absorbAll_cons]
    exact StRel.bind (h _) fun y ↦ absorbAll_rel_shake π₁ π₂ h y bs

/-- The edges of a byte log, read on lanes. -/
abbrev shakeProjLog : Common.PermutationEdges Common.SState → Common.PermutationEdges KeccakState :=
  logMap shakeStateEquiv.symm

/-- A forward query on bytes is the forward query on lanes, read on bytes. -/
theorem shake_fwd_rel (x : Common.SState) :
    StRel shakeProjLog (Common.lazyRandomPermutation (.forward x))
      (SState.toRpm <$> Common.lazyRandomPermutation (S := KeccakState)
        (.forward (SState.ofRpm x))) := by
  intro s
  have h := (lazyPerm_relabel shakeStateEquiv (.forward (SState.ofRpm x)) s).map
    (Prod.map SState.toRpm id)
  simp only [mapQ, shakeStateEquiv_apply, Functor.map_map] at h
  rw [shake_toRpm_ofRpm] at h
  have e : (fun a ↦ Prod.map SState.toRpm id (Prod.map (⇑shakeStateEquiv.symm)
      (logMap ⇑shakeStateEquiv.symm) a)) = Prod.map id shakeProjLog := by
    funext p
    obtain ⟨a, b⟩ := p
    simp only [Prod.map_apply, shakeStateEquiv_symm_apply, shake_toRpm_ofRpm, id_eq]
  rw [e] at h
  rw [StateT.run_map]
  exact h

/-- The permutation on lanes is the lane reading of the permutation on bytes. -/
theorem perm_eq_shakeLanePerm :
    (fun x ↦ Common.lazyRandomPermutation (S := KeccakState) (.forward x)) =
      shakeLanePerm (fun x ↦ SState.toRpm <$>
        Common.lazyRandomPermutation (S := KeccakState) (.forward (SState.ofRpm x))) := by
  funext s
  simp only [shakeLanePerm, Functor.map_map, shake_ofRpm_toRpm, id_map']
  rw [shake_ofRpm_toRpm]


/-- A state keeping lanes `16..24` of another keeps its capacity (lanes `17..24`, bytes
`136..199`) and its byte `135` (the top byte of lane `16`). -/
theorem shake_toRpm_keep (x y : KeccakState) (h : ∀ i : Fin 25, 16 ≤ i.val → x[i] = y[i]) :
    (SState.toRpm x).2 = (SState.toRpm y).2 ∧
      (SState.toRpm x).1.2[95] = (SState.toRpm y).1.2[95] := by
  have h' : ∀ i (hi : 16 ≤ i) (hi' : i < 25), x[i] = y[i] := fun i hi hi' ↦ by
    simpa only [Fin.getElem_fin] using h ⟨i, hi'⟩ hi
  refine ⟨Vector.ext fun j hj ↦ ?_, ?_⟩
  · rw [shake_toRpm_snd _ _ hj, shake_toRpm_snd _ _ hj, h' _ (by omega) (by omega)]
  · rw [shake_toRpm_fst_snd _ _ (by norm_num), shake_toRpm_fst_snd _ _ (by norm_num),
      h' _ (by norm_num) (by norm_num)]

/-- **A duplexing that keeps lanes `16..24` absorbs a non-final block**: from `y` to `x`, the
capacity is kept and the block's last byte is zero (`Common.shakeNF_blockTo`). -/
theorem shakeNF_of_keep (x y : KeccakState) (h : ∀ i : Fin 25, 16 ≤ i.val → x[i] = y[i]) :
    (SState.toRpm x).2 = (SState.toRpm y).2 ∧
      Common.shakeNF (Common.blockTo (SState.toRpm y) (SState.toRpm x)) :=
  ⟨(shake_toRpm_keep x y h).1, Common.shakeNF_blockTo _ _ (shake_toRpm_keep x y h).2⟩

end LeanVM.RpmVcv

end
