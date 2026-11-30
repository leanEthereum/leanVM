module

public import X86.Pilot.FvPGOpGrow2

/-!
# `leanvm_fv_prove`'s guest: `grow_one` on the instructions' vector

`gFacts`: `grow_one`'s precondition's facts at `w92`'s call. `gx`: what `grow_one` writes (`growPost`'s frame);
`gx_frame`: no frame byte but the vector's header; `gx_wr`: each written byte writable or not data memory at the
entry, off the caller's words.
-/

namespace X86.Pilot.FvPG

open X86 X86.Sym X86.Code X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.ADCallees
open X86.Pilot.FvPModel X86.Pilot.FvPDefs X86.Pilot.FvPCuts X86.Pilot.FvPOwn X86.Pilot.FvPOut X86.Pilot.FvPGOpWalks
open X86.Pilot.GrowKit
open X86.Code.F.Leanvm_fv_prove (code jumps)

@[expose] public section

theorem inRange_at {a : BitVec 64} {n j : Nat} (hj : j < n) (hn : n < 2 ^ 64) :
    InRange a n (a + BitVec.ofNat 64 j) := by
  show ((a + BitVec.ofNat 64 j) - a).toNat < n
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact hj

section
variable [XHost] [AllocModel] {k K Kn Kc : Nat} {M : Ms} {m : MachineData}

/-- A byte from the window's start to the caller's words: writable, off the caller's words. -/
theorem win_q2 (hpre : Pre K Kn M m) {q : BitVec 64} (h1 : (W K m).toNat ≤ q.toNat)
    (h2 : q.toNat < (rspOf m).toNat - 48) :
    (InAny (wrL K m) q ∨ m.dmem.get? q = none) ∧ ∀ j < 56, q ≠ SA m + BitVec.ofNat 64 j := by
  obtain ⟨n1, n2, n3, n4, n5, -⟩ := nums hpre
  refine ⟨.inl ⟨(W K m, stack + K), by simp [wrL], ?_⟩, fun j hj e => ?_⟩
  · show InRange (W K m) (stack + K) q
    rw [n4] at h1
    rw [inRange_iff (by rw [n4]; omega), n4]
    omega
  · have hsa : (SA m).toNat = (rspOf m).toNat - 48 := toNat_below (c := 48) (by omega)
    have : (SA m + BitVec.ofNat 64 j).toNat = (rspOf m).toNat - 48 + j :=
      (toNat_add_ofNat _ _ (by rw [hsa]; omega)).trans (by rw [hsa])
    rw [e, this] at h2
    omega

omit [XHost] in
/-- **`Body` through writes** keeping the entry's data memory. -/
theorem bodyX' {st : MachineState} (hB : Body K m st) {d' : MachineData} (pc : Int64) (hsp : rspOf d' = G m)
    (hdf : d'.df = st.data.df) {X : BitVec 64 → Prop} (hs : SameOutside st.data.dmem d'.dmem X)
    (hX : ∀ q, X q → (InAny (wrL K m) q ∨ m.dmem.get? q = none) ∧ ∀ j < 56, q ≠ SA m + BitVec.ofNat 64 j)
    (hk : Kept m.dmem d'.dmem) : Body K m ⟨d', pc⟩ := by
  refine ⟨hsp, hB.saves.keep hs fun w hw j hj hq => (hX _ hq).2 (w.1 + j) ?_ (by rw [add_ofNat_add]),
    hdf.trans hB.df, fun q hq => (hs q fun h => hq (hX q h).1).trans (hB.fr q hq), hk⟩
  have hx : w.1 ≤ 48 := by
    simp only [svWs, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact Nat.le_of_ble_eq_true rfl
  omega

/-- `grow_one`'s window at the call slot `G m - 8`, as a number. -/
theorem w1_nat (hpre : Pre K Kn M m) {d1 : MachineData} (hsp1 : rspOf d1 = G m - 8#64) :
    (GrowOne.W d1).toNat = (rspOf m).toNat - 19664 - (stack + 216) := by
  obtain ⟨n1, n2, n3, -⟩ := nums hpre
  have g8 := FvPNode.g8_nat hpre
  unfold GrowOne.W
  rw [hsp1, toNat_below (by rw [g8]; omega), g8]

/-- **`grow_one`'s precondition's facts** at `w92`'s call. -/
theorem gFacts (hpre : Pre K Kn M m) {i : Nat} {hd : List Nat} {ops : List (List Nat)} {rest : List UInt8}
    {d1 : MachineData} (hls : LS m i hd ops rest d1) (hk1 : Kept m.dmem d1.dmem) (hsp1 : rspOf d1 = G m - 8#64)
    (hfull : lenAt d1.dmem (fa m 480) = capAt d1.dmem (fa m 480)) :
    ncap 40 (capAt d1.dmem (fa m 480)) * 40 ≤ 2 ^ 63 - 8 ∧ stack + 216 ≤ (rspOf d1).toNat ∧
      (rspOf d1).toNat % 16 = 8 ∧ Mapped d1.dmem (GrowOne.W d1) (stack + 224) ∧
      NoWrap (GrowOne.W d1) (stack + 224) ∧ Apart (GrowOne.W d1) (stack + 224) base size ∧
      Mapped d1.dmem (fa m 480) 24 ∧ NoWrap (fa m 480) 24 ∧ Apart (fa m 480) 24 base size ∧
      Apart (fa m 480) 24 (GrowOne.W d1) (stack + 224) ∧
      (capAt d1.dmem (fa m 480) ≠ 0 →
        Apart (ptrAt d1.dmem (fa m 480)) (capAt d1.dmem (fa m 480) * 40) (GrowOne.W d1) (stack + 224)) := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, -⟩ := nums hpre
  have hkl := hpre.kLo
  have hkn := hpre.kN
  unfold frame at hkl
  have g8 := FvPNode.g8_nat hpre
  have hw1 := w1_nat hpre hsp1
  have hal := hpre.al
  have f480 := FvPNode.fa_nat hpre (o := 480) (by omega)
  obtain ⟨hli, hi⟩ := len_i hls
  have hle := hls.ops.vec.le
  have hc : capAt d1.dmem (fa m 480) < 2 ^ 32 := by rw [← hfull, hli]; exact hi
  have s := FvPPg.sub_win hpre hk1 (w := GrowOne.W d1) (k := stack + 224) (by rw [hw1, n4]; omega)
    (by rw [hw1]; omega)
  have s0 := FvPPg.sub_win hpre (Kept.refl _) (w := GrowOne.W d1) (k := stack + 224) (by rw [hw1, n4]; omega)
    (by rw [hw1]; omega)
  have hsp' : (rspOf d1).toNat = (rspOf m).toNat - 19664 := by rw [hsp1, g8]
  refine ⟨?_, by rw [hsp']; omega, by rw [hsp']; omega, s.1, s.2.1, s.2.2, ?_, by unfold NoWrap; rw [f480]; omega,
    by unfold Apart; rw [f480]; rw [n4] at n9; omega, by unfold Apart; rw [f480, hw1]; omega, fun h0 => ?_⟩
  · unfold ncap GrowAmortized.minNZ
    simp only [show (40 : Nat) ≠ 1 from by decide, show (40 : Nat) < 1025 from by decide, ite_false, ite_true]
    omega
  · have := (reg0 hpre hk1).1.shift (o := 480 + 16) (n' := 24) (by decide)
    rwa [fa_ptr] at this
  · obtain ⟨-, -, -, o4, -, -⟩ := hls.ops.vec.own h0
    exact ByteVecKit.fresh_apart (hls.fr h0) o4 s0.1 (Nat.mul_pos (Nat.pos_of_ne_zero h0) (by decide)) (by omega)

end

end

end X86.Pilot.FvPG
