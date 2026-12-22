module

public import ProverAsm.Runtime.MerkleInst.Step

/-!
# The flags' allocation and claim, on memory

What `initFlags` and `setFlag` write: the `Once` word complete, `G0` flags at `fa d`, their address
and count in the header (`initFlags_once`, `initFlags_len`, `initFlags_ptr`), and the claim keeping
every byte off `Arena`, the flags' pointer and `F` (`claimMem_get`).
-/

namespace ProverAsm.Runtime

open NativeRustcX64 ProverAsm.Model.Merkle ProverAsm.Model.Merkle.Builder LeanVM.Parameters
  LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash ProverAsm.Statement.Commit.X64

@[expose] public section

namespace MerkleInst

open Classical

/-! ## The flags' allocation and claim -/

section Claim

variable {cx : Ctx} {p : BitVec 64} {fa : DataMem → BitVec 64}

theorem eq_of_sub_lt_one {a q : BitVec 64} (h : (q - a).toNat < 1) : q = a := by
  have e := eq_add_of_inRange (n := 1) h
  have h0 : (q - a).toNat = 0 := by omega
  rw [h0] at e
  simpa using e

theorem setFlag_get (d : DataMem) (t : Nat) (q : BitVec 64) :
    (setFlag p d t).get? q =
      if (q - (flagsPtr p d + BitVec.ofNat 64 t)).toNat < 1 then some 1 else d.get? q := by
  unfold setFlag; rw [get?_writeBytes _ _ _ _ 1 (by decide)]

theorem initFlags_get (d : DataMem) (q : BitVec 64) :
    (initFlags cx p fa d).get? q =
      if (q - (p + BitVec.ofNat 64 mbOnce)).toNat < 4 then some 0
      else if (q - (p + BitVec.ofNat 64 mbFlagsLen)).toNat < 8 then
        some (UInt8.ofNat (cx.G0 / 256 ^ (q - (p + BitVec.ofNat 64 mbFlagsLen)).toNat))
      else if (q - (p + BitVec.ofNat 64 mbFlagsPtr)).toNat < 8 then
        some (UInt8.ofNat ((fa d).toNat / 256 ^ (q - (p + BitVec.ofNat 64 mbFlagsPtr)).toNat))
      else if (q - fa d).toNat < cx.G0 then some 0 else d.get? q := by
  unfold initFlags
  rw [get?_writeBytes _ _ _ _ 4 (by decide), get?_writeBytes _ _ _ _ 8 (by decide),
    get?_writeBytes _ _ _ _ 8 (by decide), get?_writeBytes _ _ _ _ _ (Nat.le_trans (G0_le cx) (by decide))]

/-- Header offset arithmetic: byte `o + k` of the header, `k` bytes from offset `o`, and off the bytes from
`o'` when `o + k` is outside them. -/
theorem hdr_off (p : BitVec 64) {o k o' n : Nat} (ho : o + k < 2 ^ 32) (ho' : o' < 2 ^ 32)
    (hn : n ≤ 2 ^ 32) :
    (p + BitVec.ofNat 64 (o + k) - (p + BitVec.ofNat 64 o')).toNat < n ↔ o' ≤ o + k ∧ o + k - o' < n := by
  have := p.isLt
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  constructor <;> intro h <;> omega

theorem initFlags_once (d : DataMem) : OnceDone p (initFlags cx p fa d) := by
  have hw : WordAt (initFlags cx p fa d) (p + BitVec.ofNat 64 mbOnce) 4 0 :=
    wordAt_of_digits (by decide) fun k hk ↦ by
      rw [add_ofNat_add, initFlags_get, ite_eq_left ((hdr_off p (by unfold mbOnce; omega) (by decide) (by decide)).mpr
        ⟨by omega, by omega⟩)]
      simp
  exact hw.2

theorem initFlags_len (d : DataMem) : flagsLen p (initFlags cx p fa d) = cx.G0 := by
  refine (wordAt_of_digits (G0_lt cx) fun k hk ↦ ?_).2
  rw [add_ofNat_add, initFlags_get,
    ite_eq_right (fun h ↦ by have := (hdr_off p (by unfold mbFlagsLen; omega) (by decide) (by decide)).mp h; unfold mbOnce mbFlagsLen at this; omega),
    ite_eq_left ((hdr_off p (by unfold mbFlagsLen; omega) (by decide) (by decide)).mpr ⟨by omega, by omega⟩)]
  have e : (p + BitVec.ofNat 64 (mbFlagsLen + k) - (p + BitVec.ofNat 64 mbFlagsLen)).toNat = k := by
    rw [← add_ofNat_add, off_sub _ (by omega)]
  rw [e]

theorem initFlags_ptr (d : DataMem) : flagsPtr p (initFlags cx p fa d) = fa d := by
  have hw : WordAt (initFlags cx p fa d) (p + BitVec.ofNat 64 mbFlagsPtr) 8 (fa d).toNat :=
    wordAt_of_digits (fa d).isLt fun k hk ↦ by
      rw [add_ofNat_add, initFlags_get,
        ite_eq_right (fun h ↦ by have := (hdr_off p (by unfold mbFlagsPtr; omega) (by decide) (by decide)).mp h; unfold mbOnce mbFlagsPtr at this; omega),
        ite_eq_right (fun h ↦ by have := (hdr_off p (by unfold mbFlagsPtr; omega) (by decide) (by decide)).mp h; unfold mbFlagsLen mbFlagsPtr at this; omega),
        ite_eq_left ((hdr_off p (by unfold mbFlagsPtr; omega) (by decide) (by decide)).mpr ⟨by omega, by omega⟩)]
      have e : (p + BitVec.ofNat 64 (mbFlagsPtr + k) - (p + BitVec.ofNat 64 mbFlagsPtr)).toNat = k := by
        rw [← add_ofNat_add, off_sub _ (by omega)]
      rw [e]
  unfold flagsPtr; rw [hw.2, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- The pointer's bytes after the allocation are mapped. -/
theorem initFlags_ptr_mapped (d : DataMem) {i : Nat} (hi : i < 8) :
    ((initFlags cx p fa d).get? (p + BitVec.ofNat 64 (mbFlagsPtr + i))).isSome := by
  rw [initFlags_get,
    ite_eq_right (fun h ↦ by have := (hdr_off p (by unfold mbFlagsPtr; omega) (by decide) (by decide)).mp h; unfold mbOnce mbFlagsPtr at this; omega),
    ite_eq_right (fun h ↦ by have := (hdr_off p (by unfold mbFlagsPtr; omega) (by decide) (by decide)).mp h; unfold mbFlagsLen mbFlagsPtr at this; omega),
    ite_eq_left ((hdr_off p (by unfold mbFlagsPtr; omega) (by decide) (by decide)).mpr ⟨by omega, by omega⟩)]
  rfl

/-- The memory before the flag's `xchg`. -/
noncomputable def preClaim (cx : Ctx) (p : BitVec 64) (fa : DataMem → BitVec 64) (d : DataMem) : DataMem :=
  if OnceDone p d then d else initFlags cx p fa d

theorem claimMem_eq (d : DataMem) (t : Nat) : claimMem cx p fa d t = setFlag p (preClaim cx p fa d) t := rfl

end Claim

section ClaimMem

variable {cx : Ctx} {p base : BitVec 64} {uptr : Nat → BitVec 64} {N cut : Nat} {Arena Free : BitVec 64 → Prop}
  {fa : DataMem → BitVec 64}

/-- A byte of `Arena` is off the header's bytes from offset `o`. -/
theorem arena_not_hdr (hL : Layout p base uptr N cut Arena Free) {q : BitVec 64} (hq : Arena q) {o n : Nat}
    (hon : o + n ≤ mbBytes) : ¬ (q - (p + BitVec.ofNat 64 o)).toNat < n := fun h ↦ by
  have e := eq_hdr h
  rw [e] at hq
  exact (hL.hdr _ (by omega)).2.1 hq

/-- The flag's `xchg` keeps the header, the flag in `Arena`. -/
theorem setFlag_hdr (hL : Layout p base uptr N cut Arena Free) {d : DataMem} {t : Nat}
    (ha : Arena (flagsPtr p d + BitVec.ofNat 64 t)) {i : Nat} (hi : i < mbBytes) :
    (setFlag p d t).get? (p + BitVec.ofNat 64 i) = d.get? (p + BitVec.ofNat 64 i) := by
  have hne : ¬ (p + BitVec.ofNat 64 i - (flagsPtr p d + BitVec.ofNat 64 t)).toNat < 1 := fun h ↦
    (hL.hdr i hi).2.1 (by rw [eq_of_sub_lt_one h]; exact ha)
  rw [setFlag_get, ite_eq_right hne]

/-- **The claim keeps memory off `Arena`, the pointer and `F`.** -/
theorem claimMem_get {d : DataMem} {t : Nat}
    (hfa : ∀ i < cx.G0, Arena (fa d + BitVec.ofNat 64 i))
    (ha : Arena (flagsPtr p (preClaim cx p fa d) + BitVec.ofNat 64 t)) {q : BitVec 64} (hq : ¬ Arena q)
    (hp : ¬ PtrWord p q) (hf : ¬ F p q) : (claimMem cx p fa d t).get? q = d.get? q := by
  have hne : ¬ (q - (flagsPtr p (preClaim cx p fa d) + BitVec.ofNat 64 t)).toNat < 1 := fun h ↦
    hq (by rw [eq_of_sub_lt_one h]; exact ha)
  rw [claimMem_eq, setFlag_get, ite_eq_right hne]
  unfold preClaim
  split
  · rfl
  · have h4 : ¬ (q - (p + BitVec.ofNat 64 mbOnce)).toNat < 4 := fun h ↦ hf (inRange_once_F h)
    have h8 : ¬ (q - (p + BitVec.ofNat 64 mbFlagsLen)).toNat < 8 := fun h ↦
      hf (inRange_mono h (by decide))
    have hP : ¬ (q - (p + BitVec.ofNat 64 mbFlagsPtr)).toNat < 8 := hp
    have hG : ¬ (q - fa d).toNat < cx.G0 := fun h ↦ hq (by rw [eq_add_of_inRange h]; exact hfa _ h)
    rw [initFlags_get, ite_eq_right h4, ite_eq_right h8, ite_eq_right hP, ite_eq_right hG]

end ClaimMem

end MerkleInst

end

end ProverAsm.Runtime
