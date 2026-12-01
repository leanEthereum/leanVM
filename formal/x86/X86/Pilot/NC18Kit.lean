module

public import X86.Pilot.NC18Model
public import X86.Pilot.NC18Walks
public import X86.Spec.CallStep

/-!
# `build_leaves`' pool task: what every point keeps

The frame (`B`, region 0 of every walk) and the caller's words (`ws`: the columns, `hi`, the output's base, the
pushes, the return address); `Fix`: what every point of row `k` keeps (the frame, the registers the rows share, the
rows `lo..k` written, every byte outside the stack and those rows as it was). Geometry and the walks' regions.
-/

namespace X86.Pilot.NC18Kit

open X86.Sym X86.Pilot.NC18Model X86.Pilot.NC18Walks

@[expose] public section

/-- The frame: `leaves`' return slot, 352 below the entry's RSP. -/
def B (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 352

/-- The caller's words: the columns, `hi`, the output's base, the pushes, the return address. -/
def ws (m : MachineData) : List (Nat × BitVec 64) :=
  [(16, colsW m), (24, reg m .rdx), (32, outB m), (304, reg m .rbx), (312, reg m .r12), (320, reg m .r13),
    (328, reg m .r14), (336, reg m .r15), (344, reg m .rbp), (352, word m.dmem (rspOf m))]

/-- Row `k`'s leaf `e`'s coefficient `c`. -/
def rowA (m : MachineData) (k e c : Nat) : BitVec 64 := outB m + BitVec.ofNat 64 (128 * k + 16 * e + 8 * c)
/-- Row `k`. -/
def rowP (m : MachineData) (k : Nat) : BitVec 64 := outB m + BitVec.ofNat 64 (128 * k)

/-- What row `k`'s points may have changed: the stack, rows `lo..k`. -/
def Xk (m : MachineData) (k : Nat) (q : BitVec 64) : Prop :=
  InRange (K m) 1456 q ∨ InRange (outR m) (128 * (k - loN m)) q

section
variable [XHostV]

/-- **What every point of row `k` keeps.** -/
structure Fix (m : MachineData) (k : Nat) (d : MachineData) : Prop where
  cf : CallFrame m (B m) (ws m) d
  rbx : reg d .rbx = atP m
  r12 : reg d .r12 = ncolsW m
  r13 : reg d .r13 = lenP m
  r14 : reg d .r14 = BitVec.ofNat 64 k
  rsp : rspOf d = B m + BitVec.ofNat 64 8
  ge : loN m ≤ k
  lt : k < hiN m
  done : ∀ k', loN m ≤ k' → k' < k → ∀ e < 8, ∀ c < 2, word d.dmem (rowA m k' e c) = rowW m k' e c
  fr : SameOutside m.dmem d.dmem (Xk m k)

end

/-! ## Geometry -/

theorem bN {m : MachineData} (h : 1456 ≤ (rspOf m).toNat) : (B m).toNat = (rspOf m).toNat - 352 :=
  toNat_below (by omega)
theorem kN {m : MachineData} (h : 1456 ≤ (rspOf m).toNat) : (K m).toNat = (rspOf m).toNat - 1456 := toNat_below h

section
variable [XHostV]

/-- The numbers of a precondition. -/
theorem geo {m : MachineData} (hpre : Pre m) :
    (B m).toNat = (K m).toNat + 1104 ∧ (K m).toNat + 1464 ≤ 2 ^ 64 ∧ (B m).toNat % 16 = 8 ∧
      8 * hiN m + 8 < 2 ^ 60 := by
  have h0 := hpre.kLo
  have h1 := hpre.kNw
  have h2 := hpre.al
  unfold NoWrap at h1
  rw [bN h0, kN h0] at *
  exact ⟨by omega, h1, by omega, hpre.hiLt⟩

/-- The frame: data memory, not wrapping, in the stack. -/
theorem mapB {m : MachineData} (hpre : Pre m) {d : DataMem} (hk : Kept m.dmem d) :
    Mapped d (B m) 360 ∧ NoWrap (B m) 360 := by
  obtain ⟨g1, g2, -, -⟩ := geo hpre
  exact part_ok hpre.kMap hpre.kNw hk (by omega) (by omega)

/-- Formula `f`: data memory, not wrapping, apart from the stack and the rows. -/
theorem mapF {m : MachineData} (hpre : Pre m) {d : DataMem} (hk : Kept m.dmem d) {f : Nat} (hf : f < nF m) :
    Mapped d (fA m f) 64 ∧ NoWrap (fA m f) 64 ∧ Apart (fA m f) 64 (K m) 1464 ∧ Apart (fA m f) 64 (outR m) (outN m) := by
  have h1 := hpre.fNw
  have a1 : Apart (fsP m) (64 * nF m) (K m) 1464 := (hpre.rd (fsP m, 64 * nF m) (by simp)).1
  have a2 : Apart (fsP m) (64 * nF m) (outR m) (outN m) := (hpre.rd (fsP m, 64 * nF m) (by simp)).2
  unfold NoWrap at h1
  unfold Apart at a1 a2
  have e : (fA m f).toNat = (fsP m).toNat + 64 * f := toNat_add_ofNat _ _ (by omega)
  obtain ⟨hm, hn⟩ := part_ok hpre.fMap hpre.fNw hk (b := fA m f) (n := 64) (by omega) (by omega)
  exact ⟨hm, hn, by unfold Apart; omega, by unfold Apart; omega⟩

omit [XHostV] in
theorem rowP_eq (m : MachineData) {k : Nat} (h1 : loN m ≤ k) :
    rowP m k = outR m + BitVec.ofNat 64 (128 * (k - loN m)) := by
  unfold rowP outR
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 128 * loN m + 128 * (k - loN m) = 128 * k by omega]

omit [XHostV] in
theorem rowA_eq (m : MachineData) (k e c : Nat) : rowA m k e c = rowP m k + BitVec.ofNat 64 (16 * e + 8 * c) := by
  unfold rowA rowP
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc]

/-- Row `k`: data memory, not wrapping, apart from the stack. -/
theorem mapRow {m : MachineData} (hpre : Pre m) {d : DataMem} (hk : Kept m.dmem d) {k : Nat} (h1 : loN m ≤ k)
    (h2 : k < hiN m) :
    Mapped d (rowP m k) 128 ∧ NoWrap (rowP m k) 128 ∧ Apart (rowP m k) 128 (K m) 1464 ∧
      (rowP m k).toNat = (outR m).toNat + 128 * (k - loN m) := by
  have o1 := hpre.oNw
  have oK := hpre.oK
  unfold NoWrap at o1
  unfold Apart at oK
  unfold outN at o1 oK
  have e : (rowP m k).toNat = (outR m).toNat + 128 * (k - loN m) := by
    rw [rowP_eq m h1, toNat_add_ofNat _ _ (by omega)]
  obtain ⟨hm, hn⟩ := part_ok hpre.oMap hpre.oNw hk (b := rowP m k) (n := 128) (by omega) (by unfold outN; omega)
  exact ⟨hm, hn, by unfold Apart; omega, e⟩

end

end

end X86.Pilot.NC18Kit
