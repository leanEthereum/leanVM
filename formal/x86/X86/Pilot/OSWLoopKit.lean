module

public import X86.Pilot.OSWFree

/-!
# `slot_weights`: the loop's helpers

`keep_at`: a word of an argument's range (the claim, the weights) kept since the entry. `tbl_keep`, `tbl_congr`: a
table across a write elsewhere, under equal entries. `exit_cs`: the callee-saved registers popped at the exit.
`negN`, `negAdd`: the negated segment offsets.
-/

namespace X86.Pilot.OSW

open X86 X86.Sym X86.Model X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit
open X86.Pilot.EqTableSerial (El TblAt)
open X86.Pilot.OSWWalksL

@[expose] public section

theorem negN (f : Nat) (h : 1600 * f < 2 ^ 64) :
    BitVec.ofNat 64 (f * 18446744073709550016) = BitVec.ofNat 64 (2 ^ 64 - 1600 * f) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat]
  omega

theorem negAdd {c : Nat} (h : c + 1600 < 2 ^ 64) :
    BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709550016) (BitVec.ofNat 64 (2 ^ 64 - c)) =
      BitVec.ofNat 64 (2 ^ 64 - (c + 1600)) := by
  rw [addN64]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat]
  omega

theorem tbl_congr {d : DataMem} {q : BitVec 64} {v v' : Nat → El} {N : Nat} (h : ∀ j, v j = v' j)
    (hT : TblAt d q v N) : TblAt d q v' N := fun j hj => by
  rw [← h j]
  exact hT j hj

/-- A table across a write that misses it. -/
theorem tbl_keep {d d' : DataMem} {q : BitVec 64} {v : Nat → El} {N : Nat} (hT : TblAt d q v N)
    (hnw : NoWrap q (16 * N)) {X : BitVec 64 → Prop} (hf : SameOutside d d' X)
    (hX : ∀ a, X a → ¬InRange q (16 * N) a) : TblAt d' q v N := fun j hj => by
  have hn := hnw
  unfold NoWrap at hn
  have ha : (q + BitVec.ofNat 64 (16 * j)).toNat = q.toNat + 16 * j := toNat_add_ofNat _ _ (by omega)
  have hb : (q + BitVec.ofNat 64 (16 * j) + BitVec.ofNat 64 8).toNat = q.toNat + 16 * j + 8 := by
    rw [toNat_add_ofNat _ _ (by omega), ha]
  rw [hf.word fun t ht hx => hX _ hx (by rw [inRange_iff hnw, toNat_add_ofNat _ _ (by omega), ha]; omega),
    hf.word fun t ht hx => hX _ hx (by rw [inRange_iff hnw, toNat_add_ofNat _ _ (by omega), hb]; omega)]
  exact hT j hj

section
variable [XHostV] [AllocModel]

/-- **A word of an argument's range kept**: mapped at the entry, apart from the window, the registry and the
output's `Vec`. -/
theorem keep_at {D : Nat} {m d : MachineData} {blk p : BitVec 64} {b : Nat} (hpre : Pre D m)
    (hM : Mem D m blk p b d) {a : BitVec 64} {n : Nat} (hm : Mapped m.dmem a n) (hN : NoWrap a n)
    (hW : Apart a n (W (fr D) m) (stack + fr D + 8)) (hG : Apart a n base size) (hO : Apart a n (outOf m) 24)
    {o : Nat} (ho : o + 8 ≤ n) : word d.dmem (a + BitVec.ofNat 64 o) = word m.dmem (a + BitVec.ofNat 64 o) := by
  have hs := hpre.stk
  have hn := hN
  unfold NoWrap at hn
  have ha : (a + BitVec.ofNat 64 o).toNat = a.toNat + o := toNat_add_ofNat _ _ (by omega)
  refine word_congr fun t ht => ?_
  have hin : InRange a n (a + BitVec.ofNat 64 o + BitVec.ofNat 64 t) := by
    rw [inRange_iff hN, toNat_add_ofNat _ _ (by omega), ha]
    omega
  exact fz_keep hM.fr (fun h => apart_no hO hN hpre.oN hin h)
    (fun h => apart_no hW hN hs.wNw hin (Nat.lt_of_lt_of_le h (by omega)))
    (fun h => apart_no hG hN (base_nw (self := ‹AllocModel›)) hin h) (mapped_in hm hin)

omit [XHostV] [AllocModel] in
theorem wl_eq (m : MachineData) : BitVec.ofNat 64 (wL m) = word m.dmem (clOf m + BitVec.ofNat 64 40) := by
  simp [wL]

/-- **The callee-saved registers at the exit**, popped from the frame's words. -/
theorem exit_cs {D : Nat} {m d : MachineData} {blk p : BitVec 64} {b : Nat} (hM : Mem D m blk p b d)
    {R : List (BitVec 64 × Nat)} {vars : Nat → BitVec 64} {ret : BitVec 64} {S : SState} {st : MachineState}
    (hm : Match (Env.ofMachine d R vars ret) S st.data) (hr : R[0]? = some (B m, 152))
    (hmap : Mapped d.dmem (B m) 152) (hok : popsOk S 0 popsL = true) :
    ∀ q, calleeSaved q = true → st.data.regs.get64 q = m.regs.get64 q := by
  refine exit_saved hm hr hmap hok (fun w hw => ?_) fun q hq hn => ?_
  · have hw' : w ∈ [((.rbx : Reg64), 96), (.r12, 104), (.r13, 112), (.r14, 120), (.r15, 128), (.rbp, 136)] := hw
    have hc := hM.cf.words
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'
    rcases hw' with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide, hc (96, reg m .rbx) (by simp [ws])⟩
    · exact ⟨by decide, hc (104, reg m .r12) (by simp [ws])⟩
    · exact ⟨by decide, hc (112, reg m .r13) (by simp [ws])⟩
    · exact ⟨by decide, hc (120, reg m .r14) (by simp [ws])⟩
    · exact ⟨by decide, hc (128, reg m .r15) (by simp [ws])⟩
    · exact ⟨by decide, hc (136, reg m .rbp) (by simp [ws])⟩
  · have h := calleeSaved_mem hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> exact absurd (by simp [popsL]) hn

end

end

end X86.Pilot.OSW
