module

public import ProverAsm.Contract.Layout.X64
public import ProverAsm.Runtime.Fragment

/-!
# The frame of a fragment that does not dispatch

What the proof of the `layout_of` fragment takes from `OwnFrame`, by byte: the frame with the return slot below it, as
`Runtime.Fragment` has it of `FragmentFrame`, which also places the pool.
-/

namespace ProverAsm.Contract.Layout

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Runtime.Fragment

public section

variable [Kraken.Labels] {σ : RtState} {size : Nat} {m : MachineData}

theorem OwnFrame.noWrap (h : OwnFrame σ size m) : NoWrap (fragBase m) (size + 8) := by
  have h8 := h.low
  have hnw : (rspOf m).toNat + size ≤ 2 ^ 64 := h.top
  unfold NoWrap
  rw [fragBase_toNat h8]
  omega

/-- A frame byte by its address: from 8 below RSP to `size` above it. -/
theorem OwnFrame.inFrag_iff (h : OwnFrame σ size m) {a : BitVec 64} :
    InFrag m size a ↔ (rspOf m).toNat - 8 ≤ a.toNat ∧ a.toNat < (rspOf m).toNat + size := by
  unfold InFrag
  rw [inRange_iff h.noWrap, fragBase_toNat h.low]
  have := h.low
  omega

/-- A frame byte is byte `i < size + 8` from the frame's base. -/
theorem OwnFrame.inFrag_off (h : OwnFrame σ size m) {a : BitVec 64}
    (ha : InFrag m size a) : ∃ i < size + 8, a = off (fragBase m) i := by
  have hnw := h.noWrap
  unfold NoWrap at hnw
  rw [h.inFrag_iff, ← fragBase_toNat h.low] at ha
  exact addr_of_range ha.1 (by have := h.low; rw [fragBase_toNat h.low] at ha ⊢; omega)

/-- **The frame's bytes are none of the runtime's.** -/
theorem OwnFrame.byte (h : OwnFrame σ size m) {a : BitVec 64}
    (ha : InFrag m size a) : ¬ σ.own a := by
  obtain ⟨i, hi, rfl⟩ := h.inFrag_off ha
  exact h.own i hi

/-- **The frame's bytes are data memory**, the return slot's from the stack. -/
theorem OwnFrame.mapped (h : OwnFrame σ size m) {S : Nat} (hstk : StackOk m S)
    (hS : 8 ≤ S) : Mapped m.dmem (fragBase m) (size + 8) := fun j hj => by
  have h8 := h.low
  by_cases hj8 : j < 8
  · have hs := hstk.2.2 (S - 8 + j) (by omega)
    have he : rspOf m - BitVec.ofNat 64 S + BitVec.ofNat 64 (S - 8 + j) = fragBase m + BitVec.ofNat 64 j := by
      apply BitVec.eq_of_toNat_eq
      have hS0 := hstk.1
      have hl := (rspOf m).isLt
      rw [toNat_add_ofNat _ _ (by rw [sub_toNat hS0]; omega), sub_toNat hS0,
        toNat_add_ofNat _ _ (by rw [fragBase_toNat h8]; omega), fragBase_toNat h8]
      omega
    rwa [he] at hs
  · have hm := h.map (j - 8) (by omega)
    rwa [← fragBase_add m (by omega)] at hm

theorem OwnFrame.isSome (h : OwnFrame σ size m) {S : Nat} (hstk : StackOk m S)
    (hS : 8 ≤ S) {a : BitVec 64} (ha : InFrag m size a) : (m.dmem.get? a).isSome := by
  obtain ⟨i, hi, rfl⟩ := h.inFrag_off ha
  exact h.mapped hstk hS i hi

/-- No frame byte is on the stack below the frame: below 8 bytes under RSP. -/
theorem OwnFrame.not_below (h : OwnFrame σ size m) {S : Nat} (hstk : StackOk m S)
    {a : BitVec 64} (ha : InFrag m size a) : ¬ InRange (rspOf m - BitVec.ofNat 64 S) (S - 8) a := by
  have hS0 := hstk.1
  have hsub := sub_toNat hS0
  rw [h.inFrag_iff] at ha
  rw [inRange_iff (by rw [hsub]; have := (rspOf m).isLt; omega), hsub]
  omega

/-- **A frame slot is off a callee's stack**: the `n` bytes `o` above RSP, in the frame, for a callee entered at
the frame's base with `Sr + 8 ≤ S` bytes. -/
theorem OwnFrame.offStack (h : OwnFrame σ size m) {S Sr : Nat} (hstk : StackOk m S) (hSr : Sr + 8 ≤ S)
    {d : MachineData} (hd : rspOf d = fragBase m) {o n : Nat} (hn : 0 < n) (hon : o + n ≤ size) :
    OffStack d Sr (off (rspOf m) o) n := by
  have hS0 := hstk.1
  have hnw : (rspOf m).toNat + size ≤ 2 ^ 64 := h.top
  have hb := fragBase_toNat (m := m) (by omega)
  have hsub' : (rspOf d - BitVec.ofNat 64 Sr).toNat = (rspOf m).toNat - 8 - Sr := by
    rw [hd, sub_toNat (x := fragBase m) (n := Sr) (by rw [hb]; omega), hb]
  have ho : (off (rspOf m) o).toNat = (rspOf m).toNat + o := toNat_add_ofNat _ _ (by omega)
  refine ⟨by unfold NoWrap; rw [ho]; omega, .inr ?_⟩
  rw [ho, hsub']
  omega

/-- A frame slot's bytes are frame bytes. -/
theorem OwnFrame.inFrag_slot (h : OwnFrame σ size m) {o n : Nat} (hon : o + n ≤ size) {a : BitVec 64}
    (ha : InRange (off (rspOf m) o) n a) : InFrag m size a := by
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) ha
  have h8 := h.low
  have hnw : (rspOf m).toNat + size ≤ 2 ^ 64 := h.top
  have ho : (off (rspOf m) o).toNat = (rspOf m).toNat + o := toNat_add_ofNat _ _ (by omega)
  rw [inRange_iff (by rw [ho]; omega), ho] at ha
  rw [h.inFrag_iff]
  omega

end

end ProverAsm.Contract.Layout
