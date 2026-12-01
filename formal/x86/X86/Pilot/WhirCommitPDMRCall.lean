module

public import X86.Pilot.WhirCommitPDMRKit

/-!
# `New_call_24`: a chunk through `hash_many`

From the loop's head with chunk `i` next (`Hd`): the bounds checks (refuted), `hash_many_from_state_uninit` of the
chunk's child pairs into its parents (its precondition by `HashManyCall.pre_of`), the state back at directive 57
(`AtB`).
-/

namespace X86.Pilot.NC24.R

open X86.Sym X86.Pilot.HashManyCall X86.Cfg X86.Code.F.New_call_de135192 X86.Pilot.NC24Walks
open X86.Pilot.KeccakF (tbl)

@[expose] public section

def hmL : Label := "_RNvNtCsdMKr2rK1sPb_9keccak2565lanes27hash_many_from_state_uninit"

section
variable [XHostV]

/-- Back from chunk `i`'s `hash_many` at directive 57. -/
structure AtB (k : Nat) (m : MachineData) (i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 57)
  lo : sOf m ≤ i
  lt : i < eOf m
  rsp : rspOf st.data = B m + BitVec.ofNat 64 8
  rbx : st.data.regs.get64 .rbx = BitVec.ofNat 64 (eOf m - i) - BitVec.ofNat 64 1
  rbp : st.data.regs.get64 .rbp = BitVec.ofNat 64 2048 - BitVec.ofNat 64 (2048 * (i + 1))
  r12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 (wd m)
  r13 : st.data.regs.get64 .r13 = BitVec.ofNat 64 (plen m - wd m * i) - BitVec.ofNat 64 (wd m)
  r14 : st.data.regs.get64 .r14 = BitVec.ofNat 64 (2048 * (i + 1))
  r15 : st.data.regs.get64 .r15 = hdr m
  w8 : word st.data.dmem (B m + BitVec.ofNat 64 8) = BitVec.ofNat 64 (32 * wd m)
  w16 : word st.data.dmem (B m + BitVec.ofNat 64 16) = outA m (i + 1) 0
  w24 : word st.data.dmem (B m + BitVec.ofNat 64 24) = BitVec.ofNat 64 (65536 * (i + 1))
  cf : CallFrame m (B m) (ws m) st.data
  done : Done m st.data.dmem (i + 1)
  fr : SameOutside m.dmem st.data.dmem (Wr m (i + 1))

theorem eval_cnt {E : Env} {m : MachineData} {i : Nat} (h12 : E.regs .r12 = BitVec.ofNat 64 (wd m))
    (h13 : E.regs .r13 = BitVec.ofNat 64 (plen m - wd m * i)) (hw : wd m < 2 ^ 64) (hp : plen m < 2 ^ 64) :
    cntS.eval E = BitVec.ofNat 64 (cnt m i) := by
  show (if CmpOp.apply .ult .W64 (E.regs .r12) (E.regs .r13) = true then E.regs .r12 else E.regs .r13) = _
  rw [h12, h13, ultN, lt64 hw, lt64 (by omega)]
  unfold cnt
  simp only [decide_eq_true_eq]
  split <;> (congr 1; omega)

/-- What chunks `[s, i)` wrote lies in the parents or the stack. -/
theorem wr_sub {m : MachineData} (hpre : PreR m) {i : Nat} (hs : sOf m < eOf m) {q : BitVec 64} (h : Wr m i q) :
    InRange (pptr m) (32 * plen m) q ∨ InRange (K m) 3112 q := by
  obtain ⟨a, -⟩ := hpre.ch (sOf m) (Nat.le_refl _) hs
  have pn := hpre.pNw
  unfold NoWrap at pn
  rcases h with h | h
  · refine .inl ?_
    rcases Nat.eq_zero_or_pos (outN m i) with h0 | h0
    · unfold InRange at h; omega
    · exact h.widen (by unfold outN; omega) pn h0
  · exact .inr (h.mono (by omega))

/-- A range apart from the parents and the stack misses what the chunks wrote. -/
theorem notWr {m : MachineData} (hpre : PreR m) {i : Nat} (hs : sOf m < eOf m) {a : BitVec 64} {n : Nat}
    (hP : Apart a n (pptr m) (32 * plen m)) (hK : Apart a n (K m) 3112) (hnw : NoWrap a n) :
    ∀ x < n, ¬Wr m i (a + BitVec.ofNat 64 x) := fun _ hx h =>
  (wr_sub hpre hs h).elim (not_inRange_of_apart hP hnw hpre.pNw hx) (not_inRange_of_apart hK hnw hpre.kNw hx)

/-- Chunk `i`'s parents, and the earlier chunks', lie in what chunks `[s, i + 1)` wrote. -/
theorem wr_succ {m : MachineData} (hpre : PreR m) {i : Nat} (h1 : sOf m ≤ i) (h2 : i < eOf m) {q : BitVec 64}
    (h : Wr m i q ∨ InRange (outA m i 0) (32 * cnt m i) q) : Wr m (i + 1) q := by
  obtain ⟨c0, c1, c2, c3, c4, c5⟩ := chunk hpre h1 h2
  have pn := hpre.pNw
  unfold NoWrap at pn
  have hsi : wd m * sOf m ≤ wd m * i := Nat.mul_le_mul_left _ h1
  have hsucc : wd m * (i + 1) = wd m * i + wd m := Nat.mul_succ _ _
  have hmin : min (wd m * (i + 1)) (plen m) = wd m * i + cnt m i := by unfold cnt at *; omega
  have hmin' : min (wd m * i) (plen m) = wd m * i := by omega
  have eS : (pptr m + BitVec.ofNat 64 (32 * (wd m * sOf m))).toNat = (pptr m).toNat + 32 * (wd m * sOf m) :=
    toNat_add_ofNat _ _ (by omega)
  rcases h with (h | h) | h
  · refine .inl ?_
    unfold outN at h ⊢
    rw [inRange_iff (by rw [eS]; omega), eS] at h ⊢
    omega
  · exact .inr h
  · refine .inl ?_
    have eO : (outA m i 0).toNat = (pptr m).toNat + 32 * (wd m * i) := by
      unfold outA; rw [toNat_add_ofNat _ _ (by omega)]; omega
    unfold outN
    rw [inRange_iff (by rw [eO]; omega), eO] at h
    rw [inRange_iff (by rw [eS]; omega), eS]
    omega

end

end

end X86.Pilot.NC24.R
