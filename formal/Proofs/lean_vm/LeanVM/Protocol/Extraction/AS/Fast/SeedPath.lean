module

public import LeanVM.Protocol.Extraction.AS.Fast.Preimage
public import LeanVM.Protocol.Extraction.AS.Fast.Sponge
import LeanVM.Protocol.Rpm.Paths

/-!
# The bytecode's evaluation among the replay's paths

`lookupEvaluation (keccakEvaluationsOfTranscript T) m` on the replayed dictionary, `m` the bytes
the seed hashes: a path absorbed `keccakPadded m` exactly when the walk from the root finds it,
block by block, through the paths' inputs.

* `inpIndexD`: path `j`'s packed input holds `j + 1` in table `tagInp` (`get_inpIndexD`,
  `inpIndexD_some`): distinct paths end at distinct inputs (`WF`).
* `pathStepD`: from path `cur`, the input that absorbs a block (`blockInput`) names the path that
  extends `cur` by it, if any; `walkD` takes `m`'s whole blocks, then its padded rest
  (`walkD_sound`, `walkD_complete`: a path holding `cur`'s bytes and more holds an ancestor for
  each whole block, `ancestor_of_prefix`).
* **`evalD_eq`**: on a dictionary simulating the transcript's replay, `evalD m` is `m`'s evaluation
  among the transcript's (`lookup_of_path`, `lookup_of_no_path`).
-/

namespace LeanVM.Extraction.AS.Direct

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Ram LeanVM.Extraction LeanVM.Extraction.Fast LeanVM Common

@[expose] public section

/-! ## The inputs' index -/

/-- Paths `1` to `j - 1` indexed by their packed inputs in table `tagInp`, the highest first. -/
def inpIndexD : ℕ → Dict → Dict
  | 0, d => d
  | j + 1, d => inpIndexD j (if j = 0 then d else d.set (tagKey tagInp (d.get (nodeKey j 1))) (j + 1))

theorem keeps_inpIndexD : ∀ (j : ℕ) (d : Dict), Keeps [tagInp] d (inpIndexD j d)
  | 0, d => Keeps.refl _ d
  | j + 1, d => by
    rw [inpIndexD]
    split_ifs
    · exact keeps_inpIndexD j d
    · exact (Keeps.set (by native_decide) List.mem_cons_self _ _ _).trans (keeps_inpIndexD j _)

theorem sameNodes_inpIndexD (j : ℕ) (d : Dict) (k : ℕ) :
    (inpIndexD j d).get (tagKey tagNode k) = d.get (tagKey tagNode k) :=
  keeps_inpIndexD j d tagNode (by native_decide) (by native_decide) k

theorem nodeD_inpIndexD (j : ℕ) (d : Dict) : nodeD (inpIndexD j d) = nodeD d := by
  funext i
  simp only [nodeD, nodeKey, sameNodes_inpIndexD]

/-- An entry of the index is the table's before or a path's below `j`, keyed by its input. -/
theorem inpIndexD_some : ∀ (j : ℕ) (d : Dict) (k : ℕ),
    (inpIndexD j d).get (tagKey tagInp k) = d.get (tagKey tagInp k) ∨
      ∃ i, 0 < i ∧ i < j ∧ d.get (nodeKey i 1) = k ∧ (inpIndexD j d).get (tagKey tagInp k) = i + 1
  | 0, d, k => .inl rfl
  | j + 1, d, k => by
    rw [inpIndexD]
    split_ifs with hj
    · rcases inpIndexD_some j d k with h | ⟨i, h0, hi, hk, h⟩
      · exact .inl h
      · exact .inr ⟨i, h0, by omega, hk, h⟩
    · set d' := d.set (tagKey tagInp (d.get (nodeKey j 1))) (j + 1)
      have hn : ∀ i, d'.get (nodeKey i 1) = d.get (nodeKey i 1) := fun i ↦
        get_set_ne_tag d (by native_decide) (by native_decide) (by native_decide) _ _ _
      rcases inpIndexD_some j d' k with h | ⟨i, h0, hi, hk, h⟩
      · rw [h, get_set_tagKey d (by native_decide) (by native_decide)]
        by_cases hk : k = d.get (nodeKey j 1)
        · exact .inr ⟨j, by omega, by omega, hk.symm, by simp [hk]⟩
        · exact .inl (by simp [hk])
      · exact .inr ⟨i, h0, by omega, (hn i).symm.trans hk, h⟩

/-- **Every path below `j` is indexed by its input**, the inputs held packed and distinct. -/
theorem get_inpIndexD {d : Dict} {n : ℕ} (hw : WF d n) :
    ∀ (j : ℕ) (d' : Dict), j ≤ n → nodeD d' = nodeD d →
      (∀ i, 0 < i → i < n → d'.get (nodeKey i 1) = d.get (nodeKey i 1)) →
      ∀ i, 0 < i → i < j → (inpIndexD j d').get (tagKey tagInp (d.get (nodeKey i 1))) = i + 1
  | 0, _, _, _, _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | j + 1, d', hj, hd, hk, i, h0, hi => by
    have hraw : ∀ a, 0 < a → a < n → ∀ b, 0 < b → b < n →
        d.get (nodeKey a 1) = d.get (nodeKey b 1) → a = b := fun a ha han b hb hbn he ↦ by
      rw [hw.packed a ha han, hw.packed b hb hbn, packState_inj] at he
      exact hw.inp a ha han b hb hbn he
    rw [inpIndexD]
    split_ifs with hj0
    · omega
    · set d'' := d'.set (tagKey tagInp (d'.get (nodeKey j 1))) (j + 1)
      have hn'' : ∀ a, d''.get (nodeKey a 1) = d'.get (nodeKey a 1) := fun a ↦
        get_set_ne_tag d' (by native_decide) (by native_decide) (by native_decide) _ _ _
      have hd'' : nodeD d'' = nodeD d' := nodeD_set (by native_decide) (by native_decide) _ _ _
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · exact get_inpIndexD hw j d'' (by omega) (hd''.trans hd)
          (fun a ha han ↦ (hn'' a).trans (hk a ha han)) i h0 hi
      · rcases inpIndexD_some i d'' (d.get (nodeKey i 1)) with h | ⟨a, ha, hai, hka, h⟩
        · rw [h, get_set_tagKey d' (by native_decide) (by native_decide), hk i h0 (by omega)]
          simp
        · rw [hn'', hk a ha (by omega)] at hka
          exact absurd (hraw a ha (by omega) i h0 (by omega) hka) (by omega)

/-! ## The walk -/

/-- From path `cur`, the path extending it by the block whose lanes `block` holds, through the
inputs' index. -/
def pathStepD (d : Dict) (cur : ℕ) (block : List UInt8) : Option ℕ :=
  let lanes := (blockLanes 17 block).toArray
  let x := blockInput (unpackState (d.get (nodeKey cur 0))) fun i ↦ lanes.getD i 0
  let v := d.get (tagKey tagInp (packState x))
  if v = 0 then none else if d.get (nodeKey (v - 1) 2) = cur then some (v - 1) else none

/-- From path `cur`, the path extending it by the `k` whole blocks of `data`, then its padded
rest. -/
def walkD (d : Dict) : ℕ → ℕ → List UInt8 → Option ℕ
  | 0, cur, data => pathStepD d cur (padBlock data)
  | k + 1, cur, data =>
    match pathStepD d cur data with
    | some j => walkD d k j (data.drop rate)
    | none => none

theorem blockInput_lanes (s : KeccakState) (block : List UInt8) :
    blockInput s (fun i ↦ (blockLanes 17 block).toArray.getD i 0) =
      blockInput s (littleEndianLane block) :=
  blockInput_congr s fun i hi ↦ by
    rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray, ← List.getD_eq_getElem?_getD,
      getD_blockLanes 17 block i hi]

theorem lane_blockInput (s : KeccakState) (f : ℕ → UInt64) {i : ℕ} (hi : i < 25) :
    Keccak.lane (blockInput s f) i = if i < 17 then Keccak.lane s i ^^^ f i else Keccak.lane s i := by
  rw [RpmVcv.lane_eq_getElem (blockInput s f) i hi, RpmVcv.lane_eq_getElem s i hi]
  simp [blockInput, RpmVcv.lane_eq_getElem s i hi]

theorem capKey_blockInput (s : KeccakState) (f : ℕ → UInt64) :
    capKey (blockInput s f) = capKey s := by
  rw [capKey_inj]
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.getElem_drop, Vector.getElem_toList]
  have h := lane_blockInput s f (i := 17 + i) (by simp at h1; omega)
  have hlt : 17 + i < 25 := by simp at h1; omega
  simp only [show ¬17 + i < 17 by omega, ↓reduceIte, RpmVcv.lane_eq_getElem _ _ hlt] at h
  exact h

/-- The block from `s` to the input absorbing `block` is its first `136` bytes. -/
theorem blockBytes_blockInput (s : KeccakState) {block : List UInt8} (h : rate ≤ block.length) :
    blockBytes s (blockInput s (littleEndianLane block)) = block.take rate := by
  have hl : (List.range 17).map (fun i ↦ Keccak.lane s i ^^^
      Keccak.lane (blockInput s (littleEndianLane block)) i) =
      List.ofFn fun i : Fin 17 ↦ littleEndianLane (block.take rate) i := by
    apply List.ext_getElem (by simp)
    intro i h1 h2
    simp only [List.length_map, List.length_range] at h1
    rw [List.getElem_map, List.getElem_range, List.getElem_ofFn, lane_blockInput _ _ (by omega),
      ite_eq_left_of_eq_true _ _ (eq_true h1), ← UInt64.xor_assoc, UInt64.xor_self,
      UInt64.zero_xor, littleEndianLane_take _ h1]
  have hR : rate = 136 := rfl
  have hb := RpmVcv.lanesBytes_ofFn_leLane (block.take rate) 17 (by
    rw [List.length_take, Nat.min_eq_left h, hR])
  rw [← hl, RpmVcv.lanesBytes, List.flatMap_map] at hb
  exact hb

/-- A step from `cur` lands on a path extending it by the block, whose input absorbs it. -/
theorem pathStepD_sound {d : Dict} {n : ℕ} (hw : WF d n) (hf : Fresh d tagInp) {d' : Dict}
    (hd : d' = inpIndexD n d) {cur j : ℕ} {block : List UInt8} (h : pathStepD d' cur block = some j) :
    0 < j ∧ j < n ∧ (nodeD d j).parent = cur ∧
      (nodeD d j).inp = blockInput (nodeD d cur).out (littleEndianLane block) := by
  subst hd
  unfold pathStepD at h
  simp only [blockInput_lanes] at h
  have hu : unpackState ((inpIndexD n d).get (nodeKey cur 0)) = (nodeD d cur).out := by
    rw [← nodeD_inpIndexD n d]
    rfl
  rw [hu] at h
  set x := blockInput (nodeD d cur).out (littleEndianLane block)
  split_ifs at h with hv hp
  cases h
  rcases inpIndexD_some n d (packState x) with h | ⟨i, h0, hi, hk, h⟩
  · rw [h, hf] at hv
    exact absurd rfl hv
  · rw [h, Nat.add_sub_cancel] at hp ⊢
    rw [hw.packed i h0 hi, packState_inj] at hk
    have hp' : (nodeD d i).parent = cur := by
      rw [← nodeD_inpIndexD n d]
      exact hp
    exact ⟨h0, hi, hp', hk⟩

/-- A step's path holds `cur`'s bytes, then the block. -/
theorem pathBytesD_pathStepD {d : Dict} {n : ℕ} (hw : WF d n) (hf : Fresh d tagInp) {d' : Dict}
    (hd : d' = inpIndexD n d) {cur j : ℕ} {block : List UInt8} (hb : rate ≤ block.length)
    (h : pathStepD d' cur block = some j) :
    j < n ∧ pathBytesD d j [] = pathBytesD d cur [] ++ block.take rate := by
  obtain ⟨h0, hj, hp, hi⟩ := pathStepD_sound hw hf hd h
  refine ⟨hj, ?_⟩
  rw [pathBytesD_of_lt (hp ▸ (hw.node j h0 hj).1), hp, hi, blockBytes_blockInput _ hb]

/-- **The walk lands on a path holding `cur`'s bytes, then the padded data.** -/
theorem walkD_sound {d : Dict} {n : ℕ} (hw : WF d n) (hf : Fresh d tagInp) {d' : Dict}
    (hd : d' = inpIndexD n d) :
    ∀ (k cur : ℕ) (data : List UInt8) (j : ℕ), data.length / rate = k →
      walkD d' k cur data = some j →
      j < n ∧ pathBytesD d j [] = pathBytesD d cur [] ++ keccakPadded data
  | 0, cur, data, j, hk, h => by
    have hR : rate = 136 := rfl
    have hl : data.length < rate := by
      rw [Nat.div_eq_zero_iff] at hk
      exact hk.resolve_left (by native_decide)
    have hp := RpmVcv.length_padBlock data hl
    obtain ⟨hj, hb⟩ := pathBytesD_pathStepD hw hf hd (by rw [hp]; rfl) h
    refine ⟨hj, ?_⟩
    rw [hb, List.take_of_length_le (by rw [hp]; rfl), keccakPadded, hk]
    simp
  | k + 1, cur, data, j, hk, h => by
    have hl : rate ≤ data.length := by
      by_contra hc
      rw [Nat.div_eq_of_lt (by omega)] at hk
      omega
    unfold walkD at h
    split at h
    · rename_i i hi
      obtain ⟨-, hb⟩ := pathBytesD_pathStepD hw hf hd hl hi
      have hR : rate = 136 := rfl
      obtain ⟨hj, hb'⟩ := walkD_sound hw hf hd k i (data.drop rate) j
        (by rw [List.length_drop]; rw [hR] at hk ⊢; omega) h
      refine ⟨hj, ?_⟩
      have hpad := keccakPadded_append (pre := data.take rate)
        (by rw [List.length_take, Nat.min_eq_left hl, Nat.mod_self]) (data.drop rate)
      rw [List.take_append_drop] at hpad
      rw [hb', hb, hpad, List.append_assoc]
    · cases h

/-- A path holding some whole blocks and more holds an ancestor with those whole blocks. -/
theorem ancestor_of_prefix {d : Dict} {n : ℕ} (hw : WF d n) :
    ∀ j < n, ∀ pre suf : Bytes, pathBytesD d j [] = pre ++ suf → pre.length % rate = 0 →
      ∃ a < n, pathBytesD d a [] = pre := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hj pre suf he hm
    rcases Nat.eq_zero_or_pos j with rfl | h0
    · rw [pathBytesD_zero] at he
      exact ⟨0, hj, by rw [pathBytesD_zero]; exact (List.append_eq_nil_iff.mp he.symm).1.symm⟩
    obtain ⟨h1, -, -⟩ := hw.node j h0 hj
    have hb := pathBytesD_of_lt h1
    have hlp := length_pathBytesD_mod d (nodeD d j).parent
    by_cases hs : suf = []
    · subst hs
      exact ⟨j, hj, by rw [he, List.append_nil]⟩
    have hR : rate = 136 := rfl
    have hlen := congrArg List.length he
    rw [hb, List.length_append, List.length_append, length_blockBytes] at hlen
    have hsl : 0 < suf.length := List.length_pos_iff.mpr hs
    rw [hR] at hlen hlp hm
    have hle : pre.length ≤ (pathBytesD d (nodeD d j).parent []).length := by omega
    rw [hb] at he
    have hpre : (pathBytesD d (nodeD d j).parent []).take pre.length = pre := by
      have h := congrArg (List.take pre.length) he
      rwa [List.take_append_of_le_length hle, List.take_left' rfl] at h
    refine ih _ h1 (by omega) pre ((pathBytesD d (nodeD d j).parent []).drop pre.length) ?_ hm
    conv_lhs => rw [← List.take_append_drop pre.length (pathBytesD d (nodeD d j).parent [])]
    rw [hpre]

/-- A step from `cur` reaches a path holding `cur`'s bytes, then a block. -/
theorem pathStepD_complete {d : Dict} {n : ℕ} (hw : WF d n) {d' : Dict} (hd : d' = inpIndexD n d)
    {cur a : ℕ} (hc : cur < n) (ha : a < n) {block : List UInt8} (hb : rate ≤ block.length)
    (he : pathBytesD d a [] = pathBytesD d cur [] ++ block.take rate) :
    pathStepD d' cur block = some a := by
  subst hd
  have hR : rate = 136 := rfl
  have h0 : 0 < a := by
    rcases Nat.eq_zero_or_pos a with rfl | h
    · have := congrArg List.length he
      rw [pathBytesD_zero, List.length_append, List.length_take] at this
      simp only [List.length_nil] at this
      omega
    · exact h
  obtain ⟨h1, h2, -⟩ := hw.node a h0 ha
  rw [pathBytesD_of_lt h1] at he
  obtain ⟨he₁, he₂⟩ := List.append_inj he (by
    have := congrArg List.length he
    simp only [List.length_append, length_blockBytes, List.length_take] at this ⊢
    omega)
  have hpc := hw.inj _ (by omega) _ hc he₁
  rw [hpc] at he₂ h2
  have hx : (nodeD d a).inp = blockInput (nodeD d cur).out (littleEndianLane block) :=
    eq_of_blockBytes (he₂.trans (blockBytes_blockInput _ hb).symm)
      (h2.trans (capKey_blockInput _ _).symm)
  have hidx := get_inpIndexD hw n d le_rfl rfl (fun _ _ _ ↦ rfl) a h0 ha
  rw [hw.packed a h0 ha, hx] at hidx
  unfold pathStepD
  simp only [blockInput_lanes]
  have hu : unpackState ((inpIndexD n d).get (nodeKey cur 0)) = (nodeD d cur).out := by
    rw [← nodeD_inpIndexD n d]
    rfl
  have hp : (inpIndexD n d).get (nodeKey a 2) = cur := by
    rw [← hpc]
    change (nodeD (inpIndexD n d) a).parent = _
    rw [nodeD_inpIndexD]
  rw [hu, hidx, Nat.add_sub_cancel, hp]
  simp

/-- **The walk finds every path holding `cur`'s bytes, then the padded data.** -/
theorem walkD_complete {d : Dict} {n : ℕ} (hw : WF d n) {d' : Dict} (hd : d' = inpIndexD n d) :
    ∀ (k cur : ℕ) (data : List UInt8) (j : ℕ), data.length / rate = k → cur < n → j < n →
      pathBytesD d j [] = pathBytesD d cur [] ++ keccakPadded data → walkD d' k cur data = some j
  | 0, cur, data, j, hk, hc, hj, he => by
    have hR : rate = 136 := rfl
    have hl : data.length < rate := by
      rw [Nat.div_eq_zero_iff] at hk
      exact hk.resolve_left (by native_decide)
    have hp := RpmVcv.length_padBlock data hl
    rw [keccakPadded, hk] at he
    simp only [Nat.mul_zero, List.take_zero, List.drop_zero, List.nil_append] at he
    exact pathStepD_complete hw hd hc hj (by rw [hp]; rfl)
      (by rw [List.take_of_length_le (by rw [hp]; rfl)]; exact he)
  | k + 1, cur, data, j, hk, hc, hj, he => by
    have hl : rate ≤ data.length := by
      by_contra hc
      rw [Nat.div_eq_of_lt (by omega)] at hk
      omega
    have hR : rate = 136 := rfl
    have hpad := keccakPadded_append (pre := data.take rate)
      (by rw [List.length_take, Nat.min_eq_left hl, Nat.mod_self]) (data.drop rate)
    rw [List.take_append_drop] at hpad
    rw [hpad, ← List.append_assoc] at he
    obtain ⟨a, ha, hae⟩ := ancestor_of_prefix hw j hj _ _ he (by
      rw [List.length_append, List.length_take, Nat.min_eq_left hl]
      have := length_pathBytesD_mod d cur
      rw [hR] at this ⊢
      omega)
    have hs := pathStepD_complete hw hd hc ha hl hae
    unfold walkD
    rw [hs]
    exact walkD_complete hw hd k a (data.drop rate) j
      (by rw [List.length_drop]; rw [hR] at hk ⊢; omega) ha hj (by rw [hae]; exact he)

/-! ## The evaluation -/

/-- The digest of path `j`: its state's first four lanes. -/
def digestAtD (d : Dict) (j : ℕ) : Digest256 :=
  let o := d.get (nodeKey j 0)
  #v[laneOf o 0, laneOf o 1, laneOf o 2, laneOf o 3]

/-- **The evaluation of `m`**, its padding walked from the root. -/
def evalD (d : Dict) (m : Bytes) : Option Digest256 :=
  match walkD d (m.length / rate) 0 m with
  | some j => some (digestAtD d j)
  | none => none

theorem digestAtD_eq (d : Dict) (j : ℕ) :
    digestAtD d j = #v[(nodeD d j).out[0], (nodeD d j).out[1], (nodeD d j).out[2],
      (nodeD d j).out[3]] := by
  simp [digestAtD, nodeD, unpackState]

/-- The transcript's paths, as the dictionary's at any cut. -/
theorem spongePaths_views {T : List (PermutationQuery KeccakState × KeccakState)} {d : Dict} {n : ℕ}
    (hS : ∀ B, Sim B (T.foldl (ReplayFast.step B) ReplayFast.init) d n) (B : ℕ) :
    (T.foldl TranscriptReplay.step ⟨[], [(Vector.replicate 25 0, [])]⟩).spongePaths.map
      (fun p ↦ (p.1, cut B p.2)) = views d n B := by
  rw [← (hS B).paths, ← ((ReplayFast.Sim.init B).foldl T).paths]

/-- A transcript's path holding `m`'s padding is a path of the dictionary. -/
theorem path_of_spongePath {T : List (PermutationQuery KeccakState × KeccakState)} {d : Dict}
    {n : ℕ} (hS : ∀ B, Sim B (T.foldl (ReplayFast.step B) ReplayFast.init) d n) {m : Bytes}
    {p : KeccakState × Bytes}
    (hp : p ∈ (T.foldl TranscriptReplay.step ⟨[], [(Vector.replicate 25 0, [])]⟩).spongePaths)
    (hm : p.2 = keccakPadded m) : ∃ i < n, pathBytesD d i [] = keccakPadded m ∧ (nodeD d i).out = p.1 := by
  have h := List.mem_map_of_mem (f := fun p : KeccakState × Bytes ↦ (p.1, cut (keccakPadded m).length p.2)) hp
  rw [spongePaths_views hS, views] at h
  obtain ⟨i, hi, he⟩ := List.mem_map.mp h
  simp only [List.mem_reverse, List.mem_range] at hi
  simp only [view, Prod.mk.injEq, hm, cut, le_refl, ↓reduceIte] at he
  refine ⟨i, hi, ?_, he.1⟩
  have h2 := he.2
  split at h2
  · exact Option.some_injective _ h2
  · cases h2

/-- **A path holding `m`'s padding gives `m`'s evaluation.** -/
theorem lookup_of_path {T : List (PermutationQuery KeccakState × KeccakState)} {d : Dict} {n : ℕ}
    (hS : ∀ B, Sim B (T.foldl (ReplayFast.step B) ReplayFast.init) d n) (hw : WF d n)
    {m : Bytes} {j : ℕ} (hj : j < n) (he : pathBytesD d j [] = keccakPadded m) :
    lookupEvaluation (keccakEvaluationsOfTranscript T) m = some (digestAtD d j) := by
  have hv : view d (keccakPadded m).length j = ((nodeD d j).out, some (keccakPadded m)) := by
    simp [view, he, cut]
  have hmem : ((nodeD d j).out, some (keccakPadded m)) ∈
      views d n (keccakPadded m).length := by
    rw [← hv, views]
    exact List.mem_map_of_mem (List.mem_reverse.mpr (List.mem_range.mpr hj))
  rw [← spongePaths_views hS] at hmem
  obtain ⟨p, hp, hpe⟩ := List.mem_map.mp hmem
  simp only [Prod.mk.injEq, cut] at hpe
  have hp2 : p.2 = keccakPadded m := by
    obtain ⟨h1, h2⟩ := hpe
    split at h2
    · exact Option.some_injective _ h2
    · cases h2
  have hunp : keccakUnpadded p.2 = some m := by
    rw [hp2]
    exact (RpmVcv.unpad_eq_some_iff _ _).mpr rfl
  have hmemE : (m, (#v[p.1[0], p.1[1], p.1[2], p.1[3]] : Digest256)) ∈
      keccakEvaluationsOfTranscript T :=
    List.mem_filterMap.mpr ⟨p, hp, Option.map_eq_some_iff.mpr ⟨m, hunp, rfl⟩⟩
  unfold lookupEvaluation
  obtain ⟨e, he'⟩ : ∃ e, (keccakEvaluationsOfTranscript T).find? (fun x ↦ decide (x.1 = m)) = some e :=
    Option.isSome_iff_exists.mp (List.find?_isSome.mpr ⟨_, hmemE, by simp⟩)
  have hm : e.1 = m := by simpa using List.find?_some he'
  have hmem' := List.mem_of_find?_eq_some he'
  unfold keccakEvaluationsOfTranscript at hmem'
  obtain ⟨p', hp', hpe'⟩ := List.mem_filterMap.mp hmem'
  obtain ⟨m', hm', rfl⟩ := Option.map_eq_some_iff.mp hpe'
  simp only at hm
  subst hm
  rw [RpmVcv.unpad_eq_some_iff] at hm'
  obtain ⟨i, hi, hbi, hoi⟩ := path_of_spongePath hS hp' hm'.symm
  have := hw.inj i hi j hj (hbi.trans he.symm)
  subst this
  rw [he', Option.map_some, digestAtD_eq, hoi]

/-- **No path holding `m`'s padding, no evaluation of `m`.** -/
theorem lookup_of_no_path {T : List (PermutationQuery KeccakState × KeccakState)} {d : Dict}
    {n : ℕ} (hS : ∀ B, Sim B (T.foldl (ReplayFast.step B) ReplayFast.init) d n) {m : Bytes}
    (h : ∀ j < n, pathBytesD d j [] ≠ keccakPadded m) :
    lookupEvaluation (keccakEvaluationsOfTranscript T) m = none := by
  unfold lookupEvaluation keccakEvaluationsOfTranscript
  rw [Option.map_eq_none_iff, List.find?_eq_none]
  intro e he hem
  obtain ⟨p, hp, hpe⟩ := List.mem_filterMap.mp he
  obtain ⟨m', hm', rfl⟩ := Option.map_eq_some_iff.mp hpe
  simp only [decide_eq_true_eq] at hem
  subst hem
  rw [RpmVcv.unpad_eq_some_iff] at hm'
  obtain ⟨i, hi, hbi, -⟩ := path_of_spongePath hS hp hm'.symm
  exact h i hi hbi

/-- **`evalD` on the index of a replayed dictionary is the transcript's evaluation.** -/
theorem evalD_eq {T : List (PermutationQuery KeccakState × KeccakState)} {d : Dict} {n : ℕ}
    (hS : ∀ B, Sim B (T.foldl (ReplayFast.step B) ReplayFast.init) d n) (hw : WF d n) (hn : 0 < n)
    (hf : Fresh d tagInp) (m : Bytes) :
    evalD (inpIndexD n d) m = lookupEvaluation (keccakEvaluationsOfTranscript T) m := by
  have hdg : ∀ j, digestAtD (inpIndexD n d) j = digestAtD d j := fun j ↦ by
    simp only [digestAtD, nodeKey, sameNodes_inpIndexD]
  unfold evalD
  cases hwk : walkD (inpIndexD n d) (m.length / rate) 0 m with
  | some j =>
    obtain ⟨hj, he⟩ := walkD_sound hw hf rfl _ 0 m j rfl hwk
    rw [pathBytesD_zero, List.nil_append] at he
    simp only [hdg]
    exact (lookup_of_path hS hw hj he).symm
  | none =>
    simp only
    refine (lookup_of_no_path hS fun j hj he ↦ ?_).symm
    have := walkD_complete hw rfl _ 0 m j rfl hn hj (by rw [pathBytesD_zero, he]; rfl)
    rw [hwk] at this
    cases this

end

end LeanVM.Extraction.AS.Direct
