/-
  LeanVM.Guest.B1.Sig.KeyStreamComplete

  The converse of `streamChain_sound` and `streamHash_sound`: a key's rows hold at the honest
  states.
-/

module

public import LeanVM.Guest.B1.Sig.KeyStream

/-!
# A key's stream and its rows, complete

`streamChain_complete`: blocks `1` to `B - 1` of a key's chain hold when their reads are `KeyIns`
and their output cells the honest permutation's (`KeccakWrites`). `streamHash_complete`: the
commands of `stream_hash` hold at a valuation under which block `0`'s row is a `val` row's and the
cells are the honest ones.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Guest.Value.Keccak LeanVM.Guest.Core LeanVM.Guest.Ref

@[expose] public section

variable {P : List E} {B : ℕ} {f : ℕ → KeccakFlags} {ins outs : ℕ → List E}

/-- **A key's rows, complete**: every block `k ≥ 1` holds when `P`'s cells have zero tops, its reads
are `KeyIns` over the cells block `k - 1` wrote, block `0` wrote the state of its first block of
`P`, and each block's output cells are the honest permutation's of the state its reads form
(`hw`). -/
theorem streamChain_complete (hf : KeyFlags B f) (hP : ∀ i, (P.getD i 0).limb 2 = 0)
    (h0 : KeccakWrites (f 0) (absorbBlock zeroState (blockBytes false P)) (outs 0))
    (h0p : (f 0).place = none) (h0s : (f 0).state = true) (h0o : (f 0).outOdd = true)
    (hin : ∀ k, 1 ≤ k → k < B → KeyIns P (prevCells outs k) k (ins k))
    (hw : ∀ k, 1 ≤ k → k < B →
      KeccakWrites (f k) (keccakF1600 (stateOfCells (cells13 (ins k)) (f k).odd)) (outs k)) :
    ∀ k, 1 ≤ k → k < B → KeccakHolds (f k) (ins k) (outs k) := by
  intro k hk1 hkB
  have hprev : ∀ c < 13, (prevCells outs k c).limb 2 = 0 := fun c hc ↦ by
    rw [prevCells, ite_eq_right (by omega)]
    by_cases hk0 : k - 1 = 0
    · have e := h0
      unfold KeccakWrites at e
      rw [h0p, h0o] at e
      have h0t : (f 0).two = false := by
        have hv := (f 0).valid
        simp only [KeccakFlagBits.valid, h0p, h0s] at hv
        cases ht : (f 0).two <;> simp_all
      rw [hk0, e ⟨c, hc⟩ (by simp [KeccakFlagBits.written, h0p, h0t, hc])]
      rfl
    · rw [(hw (k - 1) (by omega) (by omega)).cell_all (hf.place _ (by omega)) (hf.state _ (by omega))
        ⟨c, hc⟩]
      rfl
  have hk := hin k hk1 hkB
  refine (keccakHolds_noVal (hf.val k hk1 hkB)).mpr
    ⟨hk.tops hP hprev, fun j ↦ hk.slots j, hw k hk1 hkB⟩

/-! ## The commands -/

section Cmds

variable {X : Type} {rd : Reader} {ρ : X → E} {c0 t kp : Tm X} {vals grid states : ℕ → Tm X}
  {out : List (Tm X)} {last : ℕ}

/-- **`stream_hash`, complete**: its commands hold when block `0`'s row is a `val` row's (its
cells' tops are zero, the address cell's high limb is below `2^16`, the grid's first cell's low
`16` bits are zero, both slots are canonical), the stream's cells have zero tops, the output run
has the placed value's `3` cells, and the output cells are the honest ones: block `0`'s the state
of the first block of the stream, block `k`'s the permutation of the state its reads form. -/
theorem streamHash_complete (hB : 1 < B) (hl8 : 8 ≤ last) (hlt : last < 17 * (B - 1) / 2 + 8)
    (hout : out.length = placedCells 0)
    (hP : ∀ i, ((streamCells ρ c0 t kp vals grid last B).getD i 0).limb 2 = 0)
    (htop : TopsZero (cellsOf (valWords (c0.eval ρ) (t.eval ρ) (kp.eval ρ) ((grid 0).eval ρ)
      ((grid 1).eval ρ) ((grid 2).eval ρ) ((grid 3).eval ρ) ((vals 0).eval ρ) ((vals 1).eval ρ)
      ((vals 2).eval ρ) ((vals 3).eval ρ))))
    (ha : ((kp.eval ρ).limb 1).lane >>> 16 = 0) (h5 : (((grid 0).eval ρ).limb 0).lane &&& 0xFFFF = 0)
    (hs : SlotTail ((vals 1).eval ρ)) (hu : SlotTail ((vals 3).eval ρ))
    (h0 : KeccakWrites (streamFlagsAll B 0)
      (absorbBlock zeroState (blockBytes false (streamCells ρ c0 t kp vals grid last B)))
      (streamOuts ρ states out B 0))
    (hw : ∀ k, 1 ≤ k → k < B → KeccakWrites (streamFlagsAll B k)
      (keccakF1600 (stateOfCells (cells13 ((streamIns grid states last B k).map (Tm.eval ρ)))
        (streamFlagsAll B k).odd)) (streamOuts ρ states out B k)) :
    Cmd.SatList rd ρ (streamHash c0 t kp vals grid states out last B) := by
  have hF := streamFlagsAll_keyFlags B hB
  rw [streamHash, Cmd.satList_cons, satList_mapCmd]
  refine ⟨?_, fun k hk ↦ ?_⟩
  · have hk0 : KeccakHolds ⟨{ val := true, state := true, outOdd := true }, by decide⟩
        (valWords (c0.eval ρ) (t.eval ρ) (kp.eval ρ) ((grid 0).eval ρ) ((grid 1).eval ρ)
          ((grid 2).eval ρ) ((grid 3).eval ρ) ((vals 0).eval ρ) ((vals 1).eval ρ) ((vals 2).eval ρ)
          ((vals 3).eval ρ))
        (((List.range 13).map states).map (Tm.eval ρ)) := by
      refine (valRow_iff rfl).mpr ⟨htop, ⟨ha, h5, hs, hu⟩, ?_⟩
      have e : blockBytes false (streamCells ρ c0 t kp vals grid last B) =
          thBlock (c0.eval ρ) (t.eval ρ) (kp.eval ρ) ((grid 0).eval ρ) ((vals 0).eval ρ)
            ((vals 1).eval ρ) ((vals 2).eval ρ) ((vals 3).eval ρ)
            [(grid 1).eval ρ, (grid 2).eval ρ, (grid 3).eval ρ] ++
          cellsBytes (streamTail ρ grid last B) := by
        rw [← blockBytes_valBlock ha h5 hs hu]
        simp only [blockBytes, Bool.false_eq_true, ↓reduceIte, streamCells, cellsBytes_append]
      have hlen := length_thBlock (c0.eval ρ) (t.eval ρ) (kp.eval ρ) ((grid 0).eval ρ) ((vals 0).eval ρ)
        ((vals 1).eval ρ) ((vals 2).eval ρ) ((vals 3).eval ρ)
        [(grid 1).eval ρ, (grid 2).eval ρ, (grid 3).eval ρ]
      rw [e, absorbBlock_eq, xorRate_append_of_le (by simp at hlen; omega)] at h0
      rw [streamOuts_zero hB] at h0
      exact h0
    exact ⟨by simp [zeroRun], by
      simp [keccakOutCount, KeccakFlagBits.written], hk0⟩
  · obtain ⟨hk1, hkB⟩ := List.mem_range'_1.mp hk
    have hkB : k < B := by omega
    have := streamChain_complete (P := streamCells ρ c0 t kp vals grid last B) hF hP h0 rfl rfl rfl
      (fun k hk1 hkB ↦ streamIns_keyIns hB hl8 hlt hk1 hkB) hw k hk1 hkB
    simp only [streamBlock, Cmd.Sat, KeccakWords]
    refine ⟨by simp [streamIns, zeroRun], ?_, ?_⟩
    · by_cases hl : k + 1 = B
      · simp [hl, hout, streamFlags, keccakOutCount, KeccakFlagBits.written, placedCells,
          placedCellsAt, keccakValueBytes]
      · simp [hl, streamFlags, keccakOutCount, KeccakFlagBits.written]
    · simp only [streamFlagsAll, show k ≠ 0 by omega, ↓reduceIte] at this
      exact this

end Cmds

end

end LeanVM.Guest.B1.Sig
