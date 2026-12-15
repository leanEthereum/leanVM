/-
  LeanVM.Guest.B1.Sig.XmssHonestKey

  The one-time key's stream rows at the honest words: `stream_hash`'s commands hold when the
  blocks' states are those of the absorbed key input and the output is its truncated hash.
-/

module

public import LeanVM.Guest.B1.Sig.XmssHonestStream
public import LeanVM.Guest.B1.Sig.XmssHonestP
public import LeanVM.Guest.B1.Sig.XmssHonestG
public import LeanVM.Guest.B1.Sig.KeyStream
import LeanVM.Guest.GuestConst
import LeanVM.Guest.Data.Consts
import LeanVM.Guest.Value.Tower
import Mathlib.Data.List.GetD
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-!
# The one-time key's rows, honestly

`streamHash_holds` is the converse of `streamHash_sound`: when the state cells of block `k` are the
state after `k + 1` blocks of the stream's cells in the next block's layout, and the output cells
hold the value of all `B` blocks, every block's `KECCAK` holds. `xKey_holds` is its use at the
words of a run (`xHonestAt`): the states are `keyStatesOf`, and the leaf is the output.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Prover
  LeanVM.Guest.Ref LeanVM.Guest.Value LeanVM.Guest.Value.Keccak LeanVM.Protocol.KeccakHash
  LeanVM.Protocol.Verifier
open HashSig LeanXmss

@[expose] public section

/-! ## A key's rows hold -/

section Chain

variable {P : List E} {B : ℕ} {f : ℕ → KeccakFlags} {ins outs : ℕ → List E}

/-- **A key's rows hold** (the converse of `streamChain_sound`): when block `k < B - 1` writes the
state of the first `k + 1` blocks of `P` in the next block's layout, and the last block writes the
value of all `B` at byte `0`, with zero top limbs, each block `k ≥ 1` holds. -/
theorem streamChain_holds (hf : KeyFlags B f) (hP : ∀ i, (P.getD i 0).limb 2 = 0)
    (hin : ∀ k, 1 ≤ k → k < B → KeyIns P (prevCells outs k) k (ins k))
    (hst : ∀ k, k + 1 < B → ∀ c : Fin 13,
      (outs k).getD c 0 = cellsOfState (absorbChunks (k + 1) zeroState (cellsBytes P)) (inLayout (k + 1)) c)
    (hl : ∀ x ∈ outs (B - 1), x.limb 2 = 0)
    (hlast : placedBytes 0 (outs (B - 1)) = outputValue (absorbChunks B zeroState (cellsBytes P))) :
    ∀ k, 1 ≤ k → k < B → KeccakHolds (f k) (ins k) (outs k) := by
  intro k hk1 hk
  have habs : absorbBlock (absorbChunks k zeroState (cellsBytes P))
      (blockBytes (inLayout k) (P.drop (17 * k / 2))) = absorbChunks (k + 1) zeroState (cellsBytes P) := by
    rw [blockBytes_drop, ← absorbBlock_take, ← absorbChunks_succ]
  have hprev : ∀ c < 13, (prevCells outs k c).limb 2 = 0 := fun c hc ↦ by
    unfold prevCells
    rw [ite_eq_right (by omega)]
    exact (congrArg (E.limb · 2) (hst (k - 1) (by omega) ⟨c, hc⟩)).trans rfl
  refine KeccakHolds.of_block (hf.val k hk1 hk) ((hin k hk1 hk).tops hP hprev) (hin k hk1 hk).slots
    (S := absorbChunks k zeroState (cellsBytes P)) (blk := P.drop (17 * k / 2)) ?_ ?_
  · rw [hf.odd k hk1 hk]
    refine keyIns_cells (hin k hk1 hk) fun c ↦ ?_
    rw [prevCells, ite_eq_right (by omega), hst (k - 1) (by omega) c, show k - 1 + 1 = k by omega]
  · rw [hf.odd k hk1 hk, habs]
    unfold KeccakWrites
    by_cases hkl : k + 1 < B
    · rw [hf.place k hkl, hf.outOdd k hkl]
      exact fun c _ ↦ hst k hkl c
    · obtain rfl : k = B - 1 := by omega
      rw [hf.last, show B - 1 + 1 = B by omega]
      exact ⟨hl, hlast⟩

end Chain

/-! ## `stream_hash`'s commands hold -/

section Stream

variable {X : Type} {rd : Reader} {ρ : X → E} {c0 t kp : Tm X} {vals grid states : ℕ → Tm X}
  {out : List (Tm X)} {last B : ℕ}

/-- The stream's cells have zero top limbs when the cells they are made of do. -/
theorem streamCells_tops (hl8 : 8 ≤ last) (hc0 : (c0.eval ρ).limb 2 = 0) (ht : (t.eval ρ).limb 2 = 0)
    (hg : ∀ k < last + 1 - gridStart, ((grid k).eval ρ).limb 2 = 0) (i : ℕ) :
    ((streamCells ρ c0 t kp vals grid last B).getD i 0).limb 2 = 0 := by
  have hg' : ∀ k < 5, ((grid k).eval ρ).limb 2 = 0 := fun k hk ↦ hg k (by simp only [gridStart]; omega)
  by_cases h9 : i < 9
  · unfold streamCells
    rw [List.getD_append _ _ _ _ (by simp [valBlock]; omega)]
    interval_cases i
    · exact hc0
    · exact ht
    · rfl
    · rfl
    · rfl
    · rfl
    · exact hg' 2 (by norm_num)
    · exact hg' 3 (by norm_num)
    · exact hg' 4 (by norm_num)
  · by_cases hk : i ≤ 17 * (B - 1) / 2 + 8
    · rw [streamCells_getD ρ c0 t kp vals grid last B (by omega) hk, limb_add]
      have h1 : ((if i ≤ last then (grid (i - gridStart)).eval ρ else 0) : E).limb 2 = 0 := by
        split
        · exact hg _ (by simp only [gridStart]; omega)
        · exact limb_zero 2
      have h2 : ((if i = 17 * (B - 1) / 2 + 8 then word (2 ^ 63) 0 else 0 : E)).limb 2 = 0 := by
        split
        · rfl
        · exact limb_zero 2
      rw [h1, h2, add_zero]
    · rw [List.getD_eq_default _ _ (by
        simp only [streamCells, streamTail, List.length_append, List.length_map, List.length_range, valBlock,
          List.length_cons, List.length_nil]
        omega)]
      exact limb_zero 2

/-- Block `0`'s absorbed state: the permutation of `thBlock`, the stream's first block. -/
theorem streamFirst_absorb (ha : (((kp.eval ρ).limb 1).lane >>> 16 = 0))
    (h5 : (((grid 1).eval ρ).limb 0).lane &&& 0xFFFF = 0) (hs : SlotTail ((vals 1).eval ρ))
    (hu : SlotTail ((vals 3).eval ρ)) :
    absorbBlock zeroState (blockBytes false (streamCells ρ c0 t kp vals grid last B)) =
      keccakF1600 (xorRate zeroState
        (thBlock (c0.eval ρ) (t.eval ρ) (kp.eval ρ) ((grid 1).eval ρ) ((vals 0).eval ρ)
          ((vals 1).eval ρ) ((vals 2).eval ρ) ((vals 3).eval ρ)
          [(grid 2).eval ρ, (grid 3).eval ρ, (grid 4).eval ρ])) := by
  have e : blockBytes false (streamCells ρ c0 t kp vals grid last B) =
      thBlock (c0.eval ρ) (t.eval ρ) (kp.eval ρ) ((grid 1).eval ρ) ((vals 0).eval ρ)
        ((vals 1).eval ρ) ((vals 2).eval ρ) ((vals 3).eval ρ)
        [(grid 2).eval ρ, (grid 3).eval ρ, (grid 4).eval ρ] ++
      cellsBytes (streamTail ρ grid last B) := by
    rw [← blockBytes_valBlock ha h5 hs hu]
    simp only [blockBytes, Bool.false_eq_true, ↓reduceIte, streamCells, cellsBytes_append]
  have hlen := length_thBlock (c0.eval ρ) (t.eval ρ) (kp.eval ρ) ((grid 1).eval ρ) ((vals 0).eval ρ)
    ((vals 1).eval ρ) ((vals 2).eval ρ) ((vals 3).eval ρ)
    [(grid 2).eval ρ, (grid 3).eval ρ, (grid 4).eval ρ]
  rw [e, absorbBlock_eq, xorRate_append_of_le (by simp at hlen; omega)]

/-- **`stream_hash`'s commands hold**: the converse of `streamHash_sound`. Block `0`'s row holds
under `valRow_iff`'s conditions, with its cells' top limbs zero (the key's cells `c0`, `t`, `kp`,
the values `vals`, the grid `grid`); block `k < B - 1` writes the state of the first `k + 1` blocks
of the stream's cells in the next block's layout (`hst`); the last writes the value of all `B`. -/
theorem streamHash_holds (hB : 1 < B) (hBo : (B - 1) % 2 = 0) (hl8 : 8 ≤ last)
    (hlt : last < 17 * (B - 1) / 2 + 8)
    (hc0 : (c0.eval ρ).limb 2 = 0) (ht : (t.eval ρ).limb 2 = 0) (hkp : (kp.eval ρ).limb 2 = 0)
    (hv : ∀ j < 4, ((vals j).eval ρ).limb 2 = 0)
    (hg : ∀ k < last + 1 - gridStart, ((grid k).eval ρ).limb 2 = 0)
    (hg0 : (grid 0).eval ρ = word 0 0)
    (ha : ((kp.eval ρ).limb 1).lane >>> 16 = 0) (h5 : (((grid 1).eval ρ).limb 0).lane &&& 0xFFFF = 0)
    (hs : SlotTail ((vals 1).eval ρ)) (hu : SlotTail ((vals 3).eval ρ))
    (hst : ∀ k, k + 1 < B → ∀ c : Fin 13,
      (states (13 * k + c)).eval ρ = cellsOfState (absorbChunks (k + 1) zeroState
        (cellsBytes (streamCells ρ c0 t kp vals grid last B))) (inLayout (k + 1)) c)
    (hout : out.length = 2) (hl : ∀ x ∈ out, (x.eval ρ).limb 2 = 0)
    (hlast : placedBytes 0 (out.map (Tm.eval ρ)) =
      outputValue (absorbChunks B zeroState (cellsBytes (streamCells ρ c0 t kp vals grid last B)))) :
    Cmd.SatList rd ρ (streamHash c0 t kp vals grid states out last B) := by
  set P := streamCells ρ c0 t kp vals grid last B with hPdef
  have hg' : ∀ k < 5, ((grid k).eval ρ).limb 2 = 0 := fun k hk ↦ hg k (by simp only [gridStart]; omega)
  have hP : ∀ i, (P.getD i 0).limb 2 = 0 := streamCells_tops hl8 hc0 ht hg
  have hstO : ∀ k, k + 1 < B → ∀ c : Fin 13,
      (streamOuts ρ states out B k).getD c 0 =
        cellsOfState (absorbChunks (k + 1) zeroState (cellsBytes P)) (inLayout (k + 1)) c := by
    intro k hk c
    rw [← hst k hk c]
    simp only [streamOuts, show k + 1 ≠ B by omega, ↓reduceIte, List.getD_eq_getElem?_getD,
      List.getElem?_map, List.getElem?_range c.isLt]
    rfl
  rw [streamHash, Cmd.satList_cons, satList_mapCmd]
  refine ⟨?_, fun k hk ↦ ?_⟩
  · -- block 0
    have hw : KeccakHolds ⟨{ val := true, state := true, outOdd := true }, by decide⟩
        (valWords (c0.eval ρ) (t.eval ρ) (kp.eval ρ) ((grid 1).eval ρ) ((grid 2).eval ρ)
          ((grid 3).eval ρ) ((grid 4).eval ρ) ((vals 0).eval ρ) ((vals 1).eval ρ) ((vals 2).eval ρ)
          ((vals 3).eval ρ))
        (((List.range 13).map states).map (Tm.eval ρ)) := by
      refine (valRow_iff rfl).mpr ⟨?_, ⟨ha, h5, hs, hu⟩, ?_⟩
      · intro c
        fin_cases c <;>
          first
          | exact hc0
          | exact ht
          | exact hkp
          | exact hg' 1 (by norm_num)
          | exact hg' 2 (by norm_num)
          | exact hg' 3 (by norm_num)
          | exact hg' 4 (by norm_num)
          | exact hv 0 (by norm_num)
          | exact hv 1 (by norm_num)
          | exact hv 2 (by norm_num)
          | exact hv 3 (by norm_num)
          | exact limb_zero 2
      · rw [← streamFirst_absorb (last := last) (B := B) ha h5 hs hu]
        intro c _
        have h0 := hstO 0 (by omega) c
        rw [streamOuts_zero hB] at h0
        rw [h0]
        have hb : blockBytes false P = cellsBytes P := by
          simpa [inLayout] using blockBytes_drop P 0
        rw [hb, show absorbChunks (0 + 1) zeroState (cellsBytes P) =
          absorbBlock zeroState (cellsBytes P) from by
            rw [← absorbBlock_take]; rfl]
        rfl
    refine ⟨by simp [zeroRun], by simp [keccakOutCount, KeccakFlagBits.written], ?_⟩
    rw [streamFirst_ins hg0]
    exact hw
  · -- blocks `k ≥ 1`
    have hk' := List.mem_range'_1.mp hk
    have key := streamChain_holds (P := P) (B := B) (f := streamFlagsAll B)
      (ins := fun k ↦ (streamIns grid states last B k).map (Tm.eval ρ))
      (outs := streamOuts ρ states out B) (streamFlagsAll_keyFlags B hB) hP
      (fun k hk1 hkB ↦ streamIns_keyIns hB hl8 hlt hk1 hkB) hstO
      (by
        simp only [streamOuts, show B - 1 + 1 = B by omega, ↓reduceIte]
        intro x hx
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        exact hl y hy)
      (by simpa only [streamOuts, show B - 1 + 1 = B by omega, ↓reduceIte] using hlast)
    have hkh := key k hk'.1 (by omega)
    simp only [streamFlagsAll, show k ≠ 0 by omega, ↓reduceIte] at hkh
    refine ⟨by simp [streamIns, zeroRun], ?_, hkh⟩
    by_cases hkB : k + 1 = B
    · simp [streamFlags, hkB, keccakOutCount, KeccakFlagBits.written, hout]
      rfl
    · simp [streamFlags, hkB, keccakOutCount, KeccakFlagBits.written]

end Stream

/-! ## At the words of a run -/

/-- A term with no state name. -/
def noState : Tm XName → Bool
  | .v (.state _) => false
  | .v _ => true
  | .const _ => true
  | .add a b => noState a && noState b
  | .mul a b => noState a && noState b

theorem eval_eq_of_noState {ρ ρ' : XName → E} (h : ∀ x, (∀ j, x ≠ .state j) → ρ x = ρ' x) :
    ∀ t : Tm XName, noState t = true → t.eval ρ = t.eval ρ'
  | .v x, ht => by
    refine h x fun j hj ↦ ?_
    subst hj
    simp [noState] at ht
  | .const _, _ => rfl
  | .add a b, ht => by
    simp only [noState, Bool.and_eq_true] at ht
    simp only [Tm.eval, eval_eq_of_noState h a ht.1, eval_eq_of_noState h b ht.2]
  | .mul a b, ht => by
    simp only [noState, Bool.and_eq_true] at ht
    simp only [Tm.eval, eval_eq_of_noState h a ht.1, eval_eq_of_noState h b ht.2]

theorem noState_xGrid (k : ℕ) : noState (xGrid k) = true := by
  unfold xGrid
  split_ifs <;> rfl

section Honest

variable {rd : Reader} {p : E} {pk : PublicKey} {e : LeafIndex} {m : Message} {sig : Signature}

local notation "ρ₀" => xHonestAt rd p pk e m sig

/-- Every name but the states has the same word in `xHonestAt` and `xdBase`. -/
theorem xh_eq_base : ∀ x, (∀ j, x ≠ .state j) → xHonestAt rd p pk e m sig x = xdBase rd p pk e m sig x := by
  intro x hx
  cases x with
  | state j => exact absurd rfl (hx j)
  | _ => rfl

/-- The stream's cells are the same under the run's words and under the words that are not the
states. -/
theorem xh_streamCells :
    streamCells (xHonestAt rd p pk e m sig) xC0 xTpk xKp xVals xGrid (guest_const% LX_LAST)
        (guest_const% WOTS_BLOCKS) =
      streamCells (xdBase rd p pk e m sig) xC0 xTpk xKp xVals xGrid (guest_const% LX_LAST)
        (guest_const% WOTS_BLOCKS) := by
  have hE := eval_eq_of_noState (ρ := xHonestAt rd p pk e m sig) (ρ' := xdBase rd p pk e m sig)
    (xh_eq_base (rd := rd) (p := p) (pk := pk) (e := e) (m := m) (sig := sig))
  have hg : ∀ k, (xGrid k : Tm XName).eval (xHonestAt rd p pk e m sig) =
      (xGrid k : Tm XName).eval (xdBase rd p pk e m sig) := fun k ↦ hE _ (noState_xGrid k)
  have hc0 := hE xC0 rfl
  have ht := hE xTpk rfl
  have hkp := hE xKp rfl
  have hv : ∀ j, (xVals j : Tm XName).eval (xHonestAt rd p pk e m sig) =
      (xVals j : Tm XName).eval (xdBase rd p pk e m sig) := fun j ↦ hE _ rfl
  simp only [streamCells, streamTail, hg, hc0, ht, hkp, hv]

/-- The state cell `13 k + c` is cell `c` of the state after `k + 1` blocks of the stream's cells. -/
theorem xh_state (k : ℕ) (c : Fin 13) :
    xHonestAt rd p pk e m sig (.state (13 * k + c)) =
      cellsOfState (absorbChunks (k + 1) zeroState (cellsBytes
        (streamCells (xHonestAt rd p pk e m sig) xC0 xTpk xKp xVals xGrid (guest_const% LX_LAST)
          (guest_const% WOTS_BLOCKS)))) (inLayout (k + 1)) c := by
  show keyStatesOf (streamCells (xdBase rd p pk e m sig) xC0 xTpk xKp xVals xGrid (guest_const% LX_LAST)
    (guest_const% WOTS_BLOCKS)) (13 * k + c) = _
  rw [← xh_streamCells, keyStatesOf, show (13 * k + c.val) / 13 = k by omega]
  exact congrArg (cellsOfState _ _) (Fin.ext (by simp only []; omega))

/-- A word of bytes whose first two are zero has its low sixteen bits zero. -/
theorem leLane_and_zero {c : List UInt8} (h0 : c.getD 0 0 = 0) (h1 : c.getD 1 0 = 0) :
    littleEndianLane c 0 &&& 0xFFFF = 0 := by
  apply eq_of_bytes
  intro k hk
  rw [List.getD_eq_getElem?_getD] at h0 h1
  rw [byteOf_and, byteOf_lane c 0 hk, byteOf_zero]
  interval_cases k <;> simp [h0, h1, byteOf]

/-- Two value slots hold the value whose cells they are. -/
theorem slotValue_bytesCells {v : List UInt8} (hv : v.length = 20) :
    slotValue ((bytesCells v).getD 0 0) ((bytesCells v).getD 1 0) = v :=
  placedBytes_bytesCells hv

/-- **The grid's last cell** has a zero top limb. -/
theorem xh_xGrid_top : ((xGrid 98 : Tm XName).eval (xHonestAt rd p pk e m sig)).limb 2 = 0 := by
  have hE : (xdE pk e m sig).length = 1600 := length_xdEnds pk e m sig
  have hI : (xdIn (xdE pk e m sig)).length = 1642 := length_xdIn hE
  set I := xdIn (xdE pk e m sig) with hIdef
  have hc0 : (((I.drop 1632).take 8)).length = 8 := by simp [hI]
  have hc1 : (((I.drop 1640).take 8)).length = 2 := by simp [hI]
  obtain ⟨hw0, -, -⟩ := lowBytesWord_eq (c := (I.drop 1632).take 8) (by omega)
  obtain ⟨hw1, hn1, -⟩ := lowBytesWord_eq (c := (I.drop 1640).take 8) (by omega)
  rw [hc1] at hn1
  have hn1' : lowNum ((I.drop 1640).take 8) < 2 ^ 16 := by norm_num at hn1; exact hn1
  rw [xh_xGrid_last (ρ := xHonestAt rd p pk e m sig) hn1' (xh_edge0.trans hw0) (xh_edge1.trans hw1)]
  rfl

/-- **The one-time key's rows hold** at the honest words: `stream_hash`'s `13` blocks, whose last
output is the leaf in `cur[0..2]`. -/
theorem xKey_holds : Cmd.SatList rd ρ₀ xKey := by
  have hw := xdHint_words (rd := rd) (p := p) (pk := pk) (e := e) (m := m) (sig := sig)
  have ho := xdHint_ok (pk := pk) (m := m)
  have hhis := xh_hhis e rd p pk m sig
  have he : e.val < 2 ^ 32 := e.isLt
  have hkpw := xh_xKp_word (ρ := ρ₀) (e := e.val) he hhis
  have hc0 : ((xC0 : Tm XName).eval ρ₀).limb 2 = 0 := by rw [xh_xC0_cell hw ho]; rfl
  have ht : ((xTpk : Tm XName).eval ρ₀).limb 2 = 0 := by
    rw [xh_xTpk_word hw ho he hhis]; exact limb2_wordN _
  have hkp : ((xKp : Tm XName).eval ρ₀).limb 2 = 0 := by rw [hkpw]; exact limb2_wordN _
  have hv : ∀ j < 4, ((xVals j : Tm XName).eval ρ₀).limb 2 = 0 := fun j _ ↦ bytesCells_limb2' _ _
  have hg : ∀ k < 102 + 1 - gridStart, ((xGrid k : Tm XName).eval ρ₀).limb 2 = 0 := by
    intro k hk
    by_cases h98 : k = 98
    · subst h98
      exact xh_xGrid_top
    · by_cases h0 : k = 0
      · subst h0
        exact limb_zero 2
      · rw [xh_xGrid_lt (by omega) (by simp only [gridStart] at hk; omega),
          xh_st (by omega) (by simp only [gridStart] at hk; omega)]
        exact cellOfBytes_limb2 _
  have ha := kpAddr_shr16 hkpw
  have h5 : (((xGrid 1 : Tm XName).eval ρ₀).limb 0).lane &&& 0xFFFF = 0 := by
    rw [xh_xGrid_lt (by norm_num) (by norm_num), xh_st (by norm_num) (by norm_num)]
    show (K.ofLane (littleEndianLane _ 0)).lane &&& 0xFFFF = 0
    rw [lane_ofLane]
    exact leLane_and_zero (by simp [xdIn, List.getD_eq_getElem?_getD]) (by simp [xdIn, List.getD_eq_getElem?_getD])
  have hs : SlotTail ((xVals 1 : Tm XName).eval ρ₀) :=
    slotTail_bytesCells (xdEnd pk e m sig (1 / 2))
  have hu : SlotTail ((xVals 3 : Tm XName).eval ρ₀) :=
    slotTail_bytesCells (xdEnd pk e m sig (3 / 2))
  have hG := xh_grid_bytes (rd := rd) (p := p) (pk := pk) (e := e) (m := m) (sig := sig)
  have hlen : (((xdE pk e m sig).drop 40).length) + 40 = 20 * 80 := by simp [length_xdEnds]
  have hpad := keyInput_pad (ρ := ρ₀) (c0 := xC0) (t := xTpk) (kp := xKp) (vals := xVals) (grid := xGrid)
    (last := 102) (B := 13) (by norm_num) (by norm_num) (by norm_num) ha h5 hs hu hG hlen
    (by norm_num) (by norm_num)
  have hkey := keyHash (input := thPre ((xC0 : Tm XName).eval ρ₀) ((xTpk : Tm XName).eval ρ₀)
      ((xKp : Tm XName).eval ρ₀) ++ slotValue ((xVals 0 : Tm XName).eval ρ₀) ((xVals 1 : Tm XName).eval ρ₀) ++
      slotValue ((xVals 2 : Tm XName).eval ρ₀) ((xVals 3 : Tm XName).eval ρ₀) ++ (xdE pk e m sig).drop 40)
    hpad (by
      simp only [List.length_append, length_thPre, length_slotValue, List.length_drop, length_xdEnds, rate])
  -- the input is the leaf's
  have hends : ∀ i < 80, (xdEnd pk e m sig i).length = 20 := fun i hi ↦ length_xdEnd pk e m sig hi
  have hc : ∀ i < 80, (((xdE pk e m sig).drop (20 * i)).take 20) = xdEnd pk e m sig i := fun i hi ↦
    xh_flatMap_chunk (f := xdEnd pk e m sig) (n := 80) hends hi
  have htake : (xdE pk e m sig).take 40 = xdEnd pk e m sig 0 ++ xdEnd pk e m sig 1 := by
    have := take_eq_flatMap_chunks (xdE pk e m sig) 20 2
    rw [show List.range 2 = [0, 1] from rfl] at this
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at this
    rw [show (40 : ℕ) = 20 * 2 from rfl, this, hc 0 (by norm_num), hc 1 (by norm_num)]
  have hin : thPre ((xC0 : Tm XName).eval ρ₀) ((xTpk : Tm XName).eval ρ₀) ((xKp : Tm XName).eval ρ₀) ++
      slotValue ((xVals 0 : Tm XName).eval ρ₀) ((xVals 1 : Tm XName).eval ρ₀) ++
      slotValue ((xVals 2 : Tm XName).eval ρ₀) ((xVals 3 : Tm XName).eval ρ₀) ++ (xdE pk e m sig).drop 40 =
      xLeafPre (xdP pk) e.val ++ xdEnds pk e m sig := by
    rw [xh_key_pre hw ho he hhis, xdHint_pBytes, xLeafPre]
    have s0 : slotValue ((xVals 0 : Tm XName).eval ρ₀) ((xVals 1 : Tm XName).eval ρ₀) = xdEnd pk e m sig 0 :=
      slotValue_bytesCells (v := xdEnd pk e m sig 0) (hends 0 (by norm_num))
    have s1 : slotValue ((xVals 2 : Tm XName).eval ρ₀) ((xVals 3 : Tm XName).eval ρ₀) = xdEnd pk e m sig 1 :=
      slotValue_bytesCells (v := xdEnd pk e m sig 1) (hends 1 (by norm_num))
    have h3 : xdEnd pk e m sig 0 ++ xdEnd pk e m sig 1 ++ (xdE pk e m sig).drop 40 = xdEnds pk e m sig := by
      rw [← htake, List.take_append_drop]
    rw [s0, s1]
    simp only [List.append_assoc] at h3 ⊢
    rw [h3]
  show Cmd.SatList rd ρ₀ (streamHash xC0 xTpk xKp xVals xGrid (fun j ↦ .v (.state j))
    [.v (.cur 0), .v (.cur 1)] 102 13)
  refine streamHash_holds (by norm_num) (by norm_num) (by norm_num) (by norm_num) hc0 ht hkp hv hg rfl ha h5 hs hu
    (fun k _ c ↦ xh_state k c) rfl ?_ ?_
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> exact bytesCells_limb2' _ _
  · have hcur : (([.v (.cur 0), .v (.cur 1)] : List (Tm XName)).map (Tm.eval ρ₀)) =
        bytesCells (xdLeaf pk e m sig) := rfl
    rw [hcur, placedBytes_bytesCells (v := xdLeaf pk e m sig) (length_kHash _), hkey, hin]
    rfl

end Honest

end
end LeanVM.Guest.B1.Sig
