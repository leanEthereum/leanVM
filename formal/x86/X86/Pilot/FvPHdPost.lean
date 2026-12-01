module

public import X86.Pilot.FvPHdPre
public import X86.Pilot.SOCStepKit

/-!
# `leanvm_fv_prove`'s guest: tools for `Program::from`'s return

`Fz`: what the steps from 512 to 556 change (the stack below the frame, the compiled program at 1920, the result at
11792, the program at 6152, the registry, bytes not data memory at the entry); `body_fz`: `Body` through such a
change. `ivb`: four words that are a state's first lanes are its `ivBytes`. `opAt_keep`: an instruction reads its 40
bytes. `pn_of`: `Program::from`'s pointer and count at `AtFrom`'s machine are the instructions' vector's.
-/

namespace X86.Pilot.FvPHd

open X86 X86.Sym X86.Code X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.ADCallees
open X86.Pilot.DropKit X86.Pilot.DropCall X86.Pilot.FvPModel X86.Pilot.FvPDefs X86.Pilot.FvPCuts X86.Pilot.FvPOwn

@[expose] public section

section
variable [XHostV] [AllocModel] {K Kn : Nat} {M : Ms} {m : MachineData}

/-- What the steps from 512 to 556 change. -/
def Fz (K : Nat) (m : MachineData) (q : BitVec 64) : Prop :=
  InRange (W K m) (stack + K - frame) q ∨ InRange (fa m 1920) 120 q ∨ InRange (fa m 11792) 232 q ∨
    InRange (fa m 6152) 232 q ∨ InRange base size q ∨ m.dmem.get? q = none

/-- `Fz` as numbers off the registry and fresh bytes. -/
theorem fz_nat (hpre : Pre K Kn M m) {q : BitVec 64} (h : Fz K m q) :
    ((rspOf m).toNat - (stack + K) ≤ q.toNat ∧ q.toNat < (rspOf m).toNat - 19656) ∨
      ((rspOf m).toNat - 19656 + 1920 ≤ q.toNat ∧ q.toNat < (rspOf m).toNat - 19656 + 2040) ∨
      ((rspOf m).toNat - 19656 + 6152 ≤ q.toNat ∧ q.toNat < (rspOf m).toNat - 19656 + 12024) ∨
      InRange base size q ∨ m.dmem.get? q = none := by
  obtain ⟨n1, n2, n3, n4, n5, -⟩ := nums hpre
  have hkl := hpre.kLo
  unfold frame at hkl
  have f1 := FvPNode.fa_nat hpre (o := 1920) (by omega)
  have f2 := FvPNode.fa_nat hpre (o := 11792) (by omega)
  have f3 := FvPNode.fa_nat hpre (o := 6152) (by omega)
  rcases h with h | h | h | h | h | h
  · rw [inRange_iff (by unfold frame; rw [n4]; omega), n4] at h; unfold frame at h; exact .inl (by omega)
  · rw [inRange_iff (by rw [f1]; omega), f1] at h; exact .inr (.inl (by omega))
  · rw [inRange_iff (by rw [f2]; omega), f2] at h; exact .inr (.inr (.inl (by omega)))
  · rw [inRange_iff (by rw [f3]; omega), f3] at h; exact .inr (.inr (.inl (by omega)))
  · exact .inr (.inr (.inr (.inl h)))
  · exact .inr (.inr (.inr (.inr h)))

theorem fz_wr (hpre : Pre K Kn M m) {q : BitVec 64} (h : Fz K m q) : InAny (wrL K m) q ∨ m.dmem.get? q = none := by
  obtain ⟨n1, n2, n3, n4, n5, -⟩ := nums hpre
  have hkl := hpre.kLo
  unfold frame at hkl
  have hw : (rspOf m).toNat - (stack + K) ≤ q.toNat → q.toNat < (rspOf m).toNat - 19656 + 12024 →
      InAny (wrL K m) q := fun h1 h2 =>
    ⟨(W K m, stack + K), by simp [wrL], by dsimp only; rw [inRange_iff (by rw [n4]; omega), n4]; omega⟩
  rcases fz_nat hpre h with h | h | h | h | h
  · exact .inl (hw h.1 (by omega))
  · exact .inl (hw (by omega) (by omega))
  · exact .inl (hw (by omega) (by omega))
  · exact .inl ⟨(base, size), by simp [wrL], h⟩
  · exact .inr h

/-- A frame byte off the steps' writes is not `Fz`. -/
theorem fz_frame (hpre : Pre K Kn M m) {o : Nat} (ho : o < 1920 ∨ 2040 ≤ o ∧ o < 6152 ∨ 12024 ≤ o)
    (ho' : o < frame + 8) : ¬Fz K m (fa m o) := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, -⟩ := nums hpre
  unfold frame at ho'
  have hq := FvPNode.fa_nat hpre (o := o) (by omega)
  have hd : (m.dmem.get? (fa m o)).isSome := win_data hpre (by rw [hq, n4]; omega)
  intro h
  rcases fz_nat hpre h with h | h | h | h | h
  · rw [hq] at h; omega
  · rw [hq] at h; omega
  · rw [hq] at h; omega
  · rw [inRange_iff n8, hq] at h; omega
  · rw [h] at hd; cases hd

/-- **`Body` through a change within `Fz`.** -/
theorem body_fz (hpre : Pre K Kn M m) {st : MachineState} (hB : Body K m st) {d' : MachineData} (pc : Int64)
    (hsp : rspOf d' = G m) (hdf : d'.df = m.df) (hs : SameOutside st.data.dmem d'.dmem (Fz K m))
    (hk : Kept m.dmem d'.dmem) : Body K m ⟨d', pc⟩ := by
  refine ⟨hsp, hB.saves.keep hs fun w hw j hj => ?_, hdf, fun q hq => (hs q fun hc => hq (fz_wr hpre hc)).trans
    (hB.fr q hq), hk⟩
  have hw' : w.1 ≤ 48 := by
    simp only [svWs, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact Nat.le_of_ble_eq_true rfl
  rw [← sa_add, ← add_ofNat_add]
  exact fz_frame hpre (by omega) (by unfold frame; omega)

omit [XHostV] [AllocModel] in
/-- `Program::from`'s pointer and count are the instructions' vector's. -/
theorem pn_of {d : DataMem} {mc : MachineData} (ha : AtFrom m d mc) :
    IsaFrom.progP mc = ptrAt d (fa m 480) ∧ IsaFrom.nOf mc = lenAt d (fa m 480) := by
  refine ⟨?_, ?_⟩
  · unfold IsaFrom.progP IsaFrom.compOf ptrAt
    rw [ha.rsi, FvPNode.fa_add, FvPNode.fa_add]
    exact ha.w8
  · unfold IsaFrom.nOf IsaFrom.compOf lenAt
    rw [ha.rsi, FvPNode.fa_add, ha.w16, FvPNode.fa_add]

end

/-- **An instruction reads its 40 bytes.** -/
theorem opAt_keep {d d' : DataMem} {a : BitVec 64}
    (hs : ∀ i < 40, d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) :
    IsaFrom.opAt d' a = IsaFrom.opAt d a := by
  have hb : ∀ o < 4, IsaFrom.byteAt d' a o = IsaFrom.byteAt d a o := fun o ho => by
    unfold IsaFrom.byteAt
    congr 1
    exact wordN_congr fun i hi => by
      obtain rfl : i = 0 := by omega
      simpa using hs o (by omega)
  have hu : ∀ o, o + 4 ≤ 40 → IsaFrom.u32At d' a o = IsaFrom.u32At d a o := fun o ho => by
    unfold IsaFrom.u32At
    congr 1
    exact wordN_congr fun i hi => by rw [← add_ofNat_add]; exact hs _ (by omega)
  have hw : ∀ o, o + 8 ≤ 40 → word d' (a + BitVec.ofNat 64 o) = word d (a + BitVec.ofNat 64 o) := fun o ho =>
    word_congr fun i hi => by rw [← add_ofNat_add]; exact hs _ (by omega)
  unfold IsaFrom.opAt
  simp only [hb 0 (by omega), hb 1 (by omega), hb 2 (by omega), hb 3 (by omega), hu 4 (by omega),
    hu 8 (by omega), hu 12 (by omega), hu 16 (by omega), hu 20 (by omega), hu 24 (by omega), hu 28 (by omega),
    hu 32 (by omega), hw 8 (by omega), hw 16 (by omega)]

/-- **Four words that are a state's first lanes** are its `ivBytes`. -/
theorem ivb {d : DataMem} {a : BitVec 64} (hm : Mapped d a 32) {s : X86.Model.Keccak.KeccakState}
    (hw : ∀ j < 4, word d (a + BitVec.ofNat 64 (8 * j)) = (X86.Model.Keccak.lane s j).toBitVec) :
    bytesAt d a 32 = ivBytes s := by
  have hb : ∀ j < 4,
      bytesOf d (a + BitVec.ofNat 64 (8 * j)) 8 = ByteVecKit.le8 (X86.Model.Keccak.lane s j).toBitVec :=
    fun j hj => by
      rw [ByteVecKit.bytes8 fun i hi => by rw [← add_ofNat_add]; exact hm _ (by omega), hw j hj]
  show bytesOf d a 32 = _
  rw [show (32 : Nat) = 8 + (8 + (8 + 8)) from rfl, ByteVecKit.bytesOf_append, ByteVecKit.bytesOf_append,
    ByteVecKit.bytesOf_append, ← add_ofNat_add, ← add_ofNat_add]
  have h0 := hb 0 (by omega)
  rw [BitVec.add_zero] at h0
  rw [h0, hb 1 (by omega), hb 2 (by omega), hb 3 (by omega)]
  rfl

end

end X86.Pilot.FvPHd
