module

public import ProverAsm.Witness.X64.Tramp.Run.Free

/-!
# `run`'s trampoline: the `lanes` closure's calls

`block` calls the `lanes` closure on the state after round `depth·mm`, for segment `mm`, from RSP
the frame less `8`, with RDI `&column`, RSI the frame's task word, RCX the state.

- `Ok.lanesPre`: `LanesPre` at such a call;
- `Ok.dst_block`: the destination runs are block `t` of the column;
- `SegDone`, `Ok.segDone_post`: the segments `mm < M` of block `t` hold the model's words; the call
  adds segment `mm` (`block_word`).
-/

namespace ProverAsm.Witness.X64.Tramp.Run

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Witness.X64.Lanes
open ProverAsm.Model.KeccakGkr.Witness (states)

@[expose] public section

/-- **The segments `mm < M` of block `t` done**: each destination word holds the model's column
word. -/
def SegDone (x : Ctx) (t M : Nat) (d : DataMem) : Prop :=
  ∀ mm < M, ∀ l < 25, ∀ w < 8, ∀ z < 64,
    WordAt d (lanesDst x.col x.n t mm l w z) 8 (colVal x ((25 * mm + l) * x.n + (512 * t + 64 * w + z))).toNat

section
variable [Host] {x : Ctx}

/-- **The destination runs are block `t` of the column.** -/
theorem Ok.dst_block (hx : Ok x) {t mm : Nat} (ht : t < x.nBlocks) (hmm : 25 * (mm + 1) ≤ x.slots)
    {p : BitVec 64} (h : LanesDsts x.col x.n t mm p) : ColBlock x.col x.n x.slots t p := by
  obtain ⟨l, hl, w, hw, hp⟩ := h
  refine ⟨25 * mm + l, by omega, ?_⟩
  have hn := hx.hn
  have hnw := hx.colNoWrap
  unfold NoWrap at hnw
  have hle : 8 * ((25 * mm + l) * x.n + 512 * t) + 4096 ≤ 8 * (x.slots * x.n) := by
    have h1 : (25 * mm + l + 1) * x.n ≤ x.slots * x.n := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.succ_mul] at h1
    generalize (25 * mm + l) * x.n = A at *
    generalize x.slots * x.n = B at *
    omega
  have e1 : (lanesDst x.col x.n t mm l w 0).toNat =
      x.col.toNat + 8 * ((25 * mm + l) * x.n + 512 * t + 64 * w + 0) :=
    toNat_add_ofNat _ _ (by generalize (25 * mm + l) * x.n = A at *; omega)
  have e2 : (x.col + BitVec.ofNat 64 (8 * ((25 * mm + l) * x.n + 512 * t))).toNat =
      x.col.toNat + 8 * ((25 * mm + l) * x.n + 512 * t) :=
    toNat_add_ofNat _ _ (by generalize (25 * mm + l) * x.n = A at *; omega)
  simp only [InRange] at hp ⊢
  rw [BitVec.toNat_sub] at hp ⊢
  rw [e1] at hp
  rw [e2]
  have := p.isLt
  generalize (25 * mm + l) * x.n = A at *
  omega

/-- A destination run's byte is the column's. -/
theorem Ok.dst_col (hx : Ok x) {t mm : Nat} (ht : t < x.nBlocks) (hmm : 25 * (mm + 1) ≤ x.slots)
    {p : BitVec 64} (h : LanesDsts x.col x.n t mm p) : InRange x.col (8 * (x.slots * x.n)) p :=
  hx.colBlock_in ht (hx.dst_block ht hmm h)

/-- **`LanesPre` at a call of the `lanes` closure** of the task `t`, segment `mm`, on the state at
`stb`, a live block of the trampoline's. -/
theorem Ok.lanesPre (hx : Ok x) {m1 : MachineData} (hr : rspOf m1 = x.fr - 8#64)
    (hk1 : KeptOff x.σ0.own x.m0.dmem m1.dmem) {σ : RtState} (hrt : RtAt x.rt σ m1.dmem)
    (hown : ∀ p, σ.own p → x.σ0.own p ∨ Unm x.m0 p) {stb : BitVec 64} {t mm : Nat}
    (hrdi : reg m1 .rdi = x.cp) (hrsi : reg m1 .rsi = x.fr + 136#64) (hrdx : (reg m1 .rdx).toNat = mm)
    (hrcx : reg m1 .rcx = stb)
    (hws : ∀ q ∈ x.ws, WordAt m1.dmem q.1 8 q.2) (hgp : WordAt m1.dmem (x.fr + 136#64) 8 t)
    (hst : ∀ i < 102400, x.σ0.own (stb + BitVec.ofNat 64 i) ∨ Unm x.m0 (stb + BitVec.ofNat 64 i))
    (hstM : Mapped m1.dmem stb 102400) (hstW : NoWrap stb 102400) (ht : t < x.nBlocks)
    (hmm : 25 * (mm + 1) ≤ x.slots) (htab : TablesIn m1.dmem lanesTables) (hdf : m1.df = false) :
    LanesPre x.S' x.cp (x.fr + 136#64) x.col stb x.n t mm m1 := by
  have hfr := hx.fr_toNat
  have hlo := hx.lo_toNat
  have hstk := hx.stack
  unfold StackOk at hstk
  have hn := hx.hn
  have hnwc := hx.colNoWrap
  unfold NoWrap at hnwc
  have hsz : 8 * (25 * (mm + 1) * x.n) ≤ 8 * (x.slots * x.n) := by
    have := Nat.mul_le_mul_right x.n hmm; omega
  -- the kinds of bytes
  have gpS : ∀ i < 8, scratchRet x.m0 x.S (x.fr + 136#64 + BitVec.ofNat 64 i) := fun i hi ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    apply hx.stackOf <;> rw [toNat_add_ofNat _ _ (by simp only [Ctx.rsp0] at *; omega)] <;>
      simp only [Ctx.rsp0] at * <;> omega
  have gpT : ∀ i < 8, (x.fr + 136#64 + BitVec.ofNat 64 i).toNat = x.fr.toNat + 136 + i := by
    intro i hi
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by simp only [Ctx.rsp0] at *; omega)]
    omega
  have cpW : ∀ i < 24, ∃ q ∈ x.ws, ∃ j < 8, x.cp + BitVec.ofNat 64 i = q.1 + BitVec.ofNat 64 j :=
    fun i hi ↦ by
      have key : ∀ o v, o ≤ i → i < o + 8 → (x.cp + BitVec.ofNat 64 o, v) ∈ x.ws →
          ∃ q ∈ x.ws, ∃ j < 8, x.cp + BitVec.ofNat 64 i = q.1 + BitVec.ofNat 64 j :=
        fun o v h1 h2 hq ↦ ⟨_, hq, i - o, by omega, by
          rw [BitVec.add_assoc, ← BitVec.ofNat_add, show o + (i - o) = i by omega]⟩
      by_cases h0 : i < 8
      · exact key 0 x.col.toNat (by omega) (by omega) (by simp [Ctx.ws, runWords])
      by_cases h1 : i < 16
      · exact key 8 x.n (by omega) (by omega) (by simp [Ctx.ws, runWords])
      · exact key 16 x.slots (by omega) (by omega) (by simp [Ctx.ws, runWords])
  have cpB : ∀ i < 24, ¬ scratchRet x.m0 x.S (x.cp + BitVec.ofNat 64 i) ∧
      OffRt x.σ0 x.T x.tbs x.off x.lines (x.cp + BitVec.ofNat 64 i) ∧
      ¬ InRange x.col (8 * (x.slots * x.n)) (x.cp + BitVec.ofNat 64 i) ∧
      (x.m0.dmem.get? (x.cp + BitVec.ofNat 64 i)).isSome := fun i hi ↦ by
    obtain ⟨q, hq, j, hj, e⟩ := cpW i hi
    rw [e]
    exact ⟨hx.wordsOff q hq j hj, hx.offWords q hq j hj, hx.wordsCol q hq j hj,
      (hx.words q hq).1 j hj⟩
  have stNot : ∀ i < 102400, ∀ p, p = stb + BitVec.ofNat 64 i → ¬ x.σ0.own p →
      (x.m0.dmem.get? p).isSome → False := fun i hi p e h1 h2 ↦ by
    subst e
    rcases hst i hi with h | h
    · exact h1 h
    · unfold Unm at h; rw [Option.isNone_iff_eq_none.mp h] at h2; cases h2
  have colB : ∀ p, InRange x.col (8 * (x.slots * x.n)) p → ¬ scratchRet x.m0 x.S p ∧
      OffRt x.σ0 x.T x.tbs x.off x.lines p ∧ (x.m0.dmem.get? p).isSome := fun p hp ↦ by
    refine ⟨(hx.colOff p hp).1, (hx.colOff p hp).2, ?_⟩
    obtain ⟨e, hj⟩ := eq_add_of_inRange hp
    rw [e]; exact hx.colMapped _ hj
  have tabB : ∀ p, InTables lanesTables p → ¬ scratchRet x.m0 x.S p ∧
      OffRt x.σ0 x.T x.tbs x.off x.lines p ∧ ¬ InRange x.col (8 * (x.slots * x.n)) p ∧
      (x.m0.dmem.get? p).isSome := fun p ⟨tb, htb, hin⟩ ↦ by
    have hmem : tb ∈ rdTables := List.mem_append_left _ (List.mem_append_right _ htb)
    have ho := hx.tabOff p ⟨tb, hmem, hin⟩
    refine ⟨ho.1, ho.2.1, ho.2.2, ?_⟩
    obtain ⟨e, hj⟩ := eq_add_of_inRange hin
    rw [e, (hx.tables tb hmem).1 _ hj]; rfl
  have stkB : ∀ p, scratchRet m1 x.S' p → scratchRet x.m0 x.S p ∧ p.toNat < x.fr.toNat := by
    intro p hp
    refine ⟨hx.calleeRet hr hp, ?_⟩
    simp only [scratchRet, InRange, hr] at hp
    rw [BitVec.toNat_sub, BitVec.toNat_sub, BitVec.toNat_sub, BitVec.toNat_ofNat,
      BitVec.toNat_ofNat] at hp
    have := p.isLt
    simp only [Ctx.rsp0] at *
    omega
  have inSt : ∀ p, InRange stb 102400 p → ¬ x.σ0.own p → (x.m0.dmem.get? p).isSome → False :=
    fun p hp h1 h2 ↦ by
      obtain ⟨e, hj⟩ := eq_add_of_inRange hp
      exact stNot _ hj p e h1 h2
  have inCp : ∀ p, InRange x.cp 16 p → ¬ scratchRet x.m0 x.S p ∧
      OffRt x.σ0 x.T x.tbs x.off x.lines p ∧ ¬ InRange x.col (8 * (x.slots * x.n)) p := fun p hp ↦ by
    obtain ⟨e, hj⟩ := eq_add_of_inRange hp
    rw [e]; exact ⟨(cpB _ (by omega)).1, (cpB _ (by omega)).2.1, (cpB _ (by omega)).2.2.1⟩
  have inGp : ∀ p, InRange (x.fr + 136#64) 8 p → scratchRet x.m0 x.S p ∧
      x.fr.toNat + 136 ≤ p.toNat := fun p hp ↦ by
    obtain ⟨e, hj⟩ := eq_add_of_inRange hp
    rw [e]; exact ⟨gpS _ hj, by rw [gpT _ hj]; omega⟩
  have hgot := (hrt.2.2.1 "memcpy" (by decide))
  have gotB : ∀ i < 8, ¬ scratchRet x.m0 x.S (gotAddr "memcpy" + BitVec.ofNat 64 i) ∧
      ¬ x.σ0.own (gotAddr "memcpy" + BitVec.ofNat 64 i) ∧
      (x.m0.dmem.get? (gotAddr "memcpy" + BitVec.ofNat 64 i)).isSome := fun i hi ↦
    ⟨fun h ↦ hx.gotOffStack (by decide) hi h rfl, (hx.rtAt.2.2.1 "memcpy" (by decide)).2.2 i hi,
      (hx.rtAt.2.2.1 "memcpy" (by decide)).1.1 i hi⟩
  have offGot : ∀ p, OffRt x.σ0 x.T x.tbs x.off x.lines p → ∀ i < 8,
      gotAddr "memcpy" + BitVec.ofNat 64 i ≠ p := fun p hp i hi e ↦
    hp.2.1 "memcpy" (by decide) i hi (inRange_one.mpr e)
  have belowB : ∀ j < x.S' + 8,
      scratchRet x.m0 x.S (x.fr - 8#64 - BitVec.ofNat 64 x.S' + BitVec.ofNat 64 j) := fun j hj ↦ by
    have e : (x.fr - 8#64 - BitVec.ofNat 64 x.S').toNat = x.fr.toNat - 8 - x.S' := by
      rw [BitVec.toNat_sub, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      simp only [Ctx.rsp0] at *; omega
    apply hx.stackOf <;> rw [toNat_add_ofNat _ _ (by simp only [Ctx.rsp0] at *; omega), e] <;>
      simp only [Ctx.rsp0] at * <;> omega
  have hcolpos : 0 < 8 * (25 * (mm + 1) * x.n) := by
    have : 0 < x.n := by have := hx.slotsPos; omega
    have := Nat.mul_pos (show 0 < 25 * (mm + 1) by omega) this
    omega
  refine ⟨hrdi, hrsi, hrdx, hrcx, hws (x.cp, x.col.toNat) (by simp [Ctx.ws, runWords]),
    hws (x.cp + 8#64, x.n) (by simp [Ctx.ws, runWords]), hgp, ?_, ?_, hstM, hstW,
    fun i hi ↦ hk1 _ (hx.colOff _ (inRange_at (i := i) (by omega))).2.1 (hx.colMapped i (by omega)), by unfold NoWrap; omega,
    by have := hx.hn; have := Nat.mul_le_mul_left 512 (show t + 1 ≤ x.nBlocks by omega); omega,
    ⟨fun l hl ↦ ?_, by simp⟩, htab, fun p hp ↦ ?_, fun p hp ↦ ?_,
    (hx.rtPre hr hk1 hrt hown).1, by rw [hr, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega,
    hdf⟩
  · have := hx.cpNoWrap; unfold NoWrap at this ⊢; omega
  · unfold NoWrap; simp only [Ctx.rsp0] at *
    rw [toNat_add_ofNat _ _ (by omega)]; omega
  · simp only [List.mem_singleton] at hl
    subst hl
    refine ⟨bytesAt_of_word hgot.1, hgot.2.1, ?_, fun a ha ↦ ?_⟩
    · rw [hr]
      exact apart_of_ne (by decide) (by omega) fun i hi j hj e ↦
        (gotB i hi).1 (e ▸ belowB j hj)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl
      · exact apart_of_ne (by decide) (by simp) fun i hi j hj e ↦
          stNot j hj _ e (gotB i hi).2.1 (gotB i hi).2.2
      · exact apart_of_ne (by decide) (by simp) fun i hi j hj e ↦
          offGot _ (cpB j (by omega)).2.1 i hi e
      · exact apart_of_ne (by decide) (by simp) fun i hi j hj e ↦
          (gotB i hi).1 (e ▸ gpS j hj)
      · exact apart_of_ne (by decide) hcolpos fun i hi j hj e ↦
          offGot _ (colB _ (inRange_add (by omega))).2.1 i hi e
  · have hc := hx.dst_col ht hmm hp
    have hcb := colB p hc
    refine ⟨fun h ↦ inSt p h hcb.2.1.1 hcb.2.2, fun h ↦ (inCp p h).2.2 hc,
      fun h ↦ hcb.1 (inGp p h).1, fun h ↦ (tabB p h).2.2.1 hc, fun h ↦ hcb.1 (stkB p h).1⟩
  · obtain ⟨hs, hlt⟩ := stkB p hp
    have hoff := hx.stackOff hs
    refine ⟨fun h ↦ inSt p h hoff.1 ?_, fun h ↦ (inCp p h).1 hs, fun h ↦ ?_, fun h ↦ (tabB p h).1 hs⟩
    · have := hoff.2.1
      unfold Unm at this
      cases h0 : x.m0.dmem.get? p
      · rw [h0] at this; exact absurd rfl this
      · rfl
    · have := (inGp p h).2; omega

end

end

end ProverAsm.Witness.X64.Tramp.Run
