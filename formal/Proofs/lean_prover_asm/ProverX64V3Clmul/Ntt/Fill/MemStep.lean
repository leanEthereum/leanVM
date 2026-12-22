module

public import ProverX64V3Clmul.Ntt.Fill.Head

/-!
# `Stage::fill`: memory after a row

A row's run in the environment of row `i` writes only the row (`writesIn`), each word `8 s + k` lane
`k`'s word `s` or zero (`rowOk`): memory is as after `i + 1` rows (`memInv_step`), and the frame's
words are kept (`frame_kept`). The message's words stay as at the entry (`msg_word`): the run writes
only the stage and its frame.
-/

namespace ProverX64V3Clmul.Ntt.Fill

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Calib

namespace Run

variable {R : Run}

public section

variable (h : R.Pre)
include h

/-- An address outside the stage and the frame, by its bytes. -/
theorem notIn_of {a : BitVec 64}
    (ha : a.toNat < R.s.toNat ∨ R.s.toNat + 8 * R.len ≤ a.toNat)
    (hF : a.toNat < R.F.toNat ∨ R.F.toNat + fillStack ≤ a.toNat) :
    ¬(InRange R.s (8 * R.len) a ∨ InRange R.F fillStack a) := by
  have hs := s_noWrap h
  have hF' := frame_noWrap' h
  rw [inRange_iff hs, inRange_iff (by omega)]
  omega

/-- **The message's words** are as at the entry, after `i` rows. -/
theorem msg_word {i : Nat} {d : DataMem} (hmem : R.MemInv i d) {w : Nat}
    (hw : w < R.st.nLanes * R.st.msgRows) :
    KeccakF.WordAt d (R.st.msg + BitVec.ofNat 64 (8 * w)) (R.msg w) := by
  obtain ⟨hFs, hFm, hms⟩ := pairwise_pre h
  have hm := msg_noWrap h
  intro t ht
  simp only [List.length_map, List.length_range] at ht
  rw [hmem.same _ ?_]
  · exact h.2.2.1 w hw t (by simp; omega)
  have hto : (R.st.msg + BitVec.ofNat 64 (8 * w) + BitVec.ofNat 64 t).toNat = R.st.msg.toNat + (8 * w + t) := by
    rw [addr_add, toNat_add_ofNat _ _ (by omega)]
  unfold Apart at hFs hFm hms
  exact notIn_of h (by omega) (by simp only [fillStack] at *; omega)

variable [Kraken.Labels] {i : Nat} (hi : i < R.rows) {d d' : MachineData} {S : SState}
include hi

omit h hi in
/-- A run of row `i` that writes only the row changes memory only there. -/
theorem same_row (hm : Match (R.env i d) S d') (hwf : (R.env i d).WF) (hw : writesIn S = true) :
    SameOutside d.dmem d'.dmem (InRange (R.rowAddr i) 512) := by
  refine KeccakF.same_region hm hwf (r := 1) (by rw [Env.ofMachine_regions, region_getElem? (by decide)]; rfl)
    (fun w hw' ↦ ?_) (le_refl _)
  simp only [writesIn, List.all_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hw
  exact hw w hw'

omit [Kraken.Labels] in
/-- An address outside row `i`, by its bytes. -/
theorem notIn_row {a : BitVec 64}
    (ha : a.toNat < R.s.toNat + 512 * i ∨ R.s.toNat + 512 * i + 512 ≤ a.toNat) :
    ¬InRange (R.rowAddr i) 512 a := by
  have := toNat_rowAddr h hi
  have hs := s_noWrap h
  rw [inRange_iff (by omega), this.1]
  omega

omit [Kraken.Labels] in
/-- **A frame word is kept** by a run of row `i`. -/
theorem frame_kept (hsame : SameOutside d.dmem d'.dmem (InRange (R.rowAddr i) 512)) {o : Nat}
    (ho : o + 8 ≤ fillStack + 8) {v : BitVec 64} (hv : KeccakF.WordAt d.dmem (R.F + BitVec.ofNat 64 o) v) :
    KeccakF.WordAt d'.dmem (R.F + BitVec.ofNat 64 o) v := by
  obtain ⟨hFs, -, -⟩ := pairwise_pre h
  have hF := frame_noWrap' h
  have := toNat_rowAddr h hi
  intro t ht
  simp only [List.length_map, List.length_range] at ht
  rw [hsame _ ?_]
  · exact hv t (by simp; omega)
  apply notIn_row h hi
  rw [addr_add, toNat_add_ofNat _ _ (by omega)]
  unfold Apart at hFs
  omega

/-- **Memory after row `i`**: the row written, the rest kept. -/
theorem memInv_step (hm : Match (R.env i d) S d') (hwf : (R.env i d).WF) (hrow : rowOk R.p S = true)
    (hw : writesIn S = true) (hmem : R.MemInv i d.dmem) : R.MemInv (i + 1) d'.dmem := by
  have hsame := same_row hm hwf hw
  have hrA := toNat_rowAddr h hi
  have hs := s_noWrap h
  have hl := len_eq h
  obtain ⟨hFs, -, -⟩ := pairwise_pre h
  have hF := frame_noWrap' h
  refine ⟨fun i' hi' j hj ↦ ?_, fun a ha ↦ ?_, fun a ha ↦ Match.kept hm hwf a (hmem.kept a ha),
    fun q hq ↦ frame_kept h hi hsame ?_ (hmem.pushed q hq)⟩
  · have hto : ∀ t < 8, (R.s + BitVec.ofNat 64 (8 * (64 * i' + j)) + BitVec.ofNat 64 t).toNat =
        R.s.toNat + (8 * (64 * i' + j) + t) := fun t ht ↦ by
      rw [addr_add, toNat_add_ofNat _ _ (by omega)]
    rcases Nat.lt_or_ge i' i with hlt | hge
    · intro t ht
      simp only [List.length_map, List.length_range] at ht
      rw [hsame _ (notIn_row h hi (by rw [hto t ht]; omega))]
      exact hmem.rows i' hlt j hj t (by simp; omega)
    · have hi'i : i' = i := by omega
      subst hi'i
      have hrow' := hrow
      simp only [rowOk, List.all_eq_true, List.mem_range, beq_iff_eq] at hrow'
      have hb := Match.bytesAt_write hm (r := 1) (o := 8 * j) (n := 8) (b := R.rowAddr i') (sz := 512)
        (by rw [Env.ofMachine_regions, region_getElem? (by decide)]; rfl) (by omega)
        (fun t ht ↦ hrow' j hj t ht)
      rw [show R.rowAddr i' + BitVec.ofNat 64 (8 * j) = R.s + BitVec.ofNat 64 (8 * (64 * i' + j)) by
        unfold rowAddr
        rw [addr_add]
        congr 2
        omega] at hb
      refine KeccakF.wordAt_of_eq hb ?_
      unfold rowWord
      split
      · rename_i hp
        rw [word_pad i' hp]
        rfl
      · rename_i hp
        have hk8 : j % 8 < 8 := Nat.mod_lt _ (by decide)
        rw [word_data i' (by omega)]
        show (R.env i' d).load (2 + j % 8) (8 * (j / 8)) 8 = _
        apply KeccakF.load_of_wordAt
        rw [base_lane hk8 (by omega), show R.laneAddr i' (j % 8) + BitVec.ofNat 64 (8 * (j / 8)) =
            R.st.msg + BitVec.ofNat 64 (8 * (R.w0 (j % 8) + (j / 8 + i' * R.step))) by
          unfold laneAddr base
          rw [addr_add, addr_add]
          congr 2
          omega]
        exact msg_word h hmem (idx_lt h hk8 (by omega) hi (by omega))
  · rw [hsame a fun hr ↦ ha (.inl ?_), hmem.same a ha]
    rw [inRange_iff (by omega)] at hr ⊢
    rw [hrA.1] at hr
    omega
  · simp only [pushedSlots, List.mem_cons, List.not_mem_nil, or_false] at hq
    simp only [fillStack]
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

end

end Run

end ProverX64V3Clmul.Ntt.Fill
