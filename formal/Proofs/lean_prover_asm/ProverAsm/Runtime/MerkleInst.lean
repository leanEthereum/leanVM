module

public import ProverAsm.Runtime.MerkleSiteRepL

/-!
# The Merkle site's instance

`merkle_obligations` and the sink's lemmas (`MerkleSiteRepL.lean`) take the bytes of memory the
tasks' places fix (`Out`, `OutFlags`) as parameters. This module defines them for the deep pass's
absorbs and proves what the sink's lemmas ask of them:

- `Out`: the `Once` word (`+304`, 4 bytes) `0` once a block of the tree is begun, else `INCOMPLETE`
  (`3`); the flags' count (`+296`) `G0` once a block is begun, else `d0`'s; every other byte `d0`'s.
  It reads the places only at those 12 bytes (`outOk`).
- `OutFlags`: flag `g` is `0` while block `g` stands at its first step, else `1`.
- `flagsOk`: `MerkleFlagsOk` with `G0` flags, the builder's header off the builder, `Arena` and `Free`;
  `flagsOk_witness` (`MerkleInst/Witness.lean`): a memory that `RepL` relates to a dispatch's start
  with no block begun, the flags not allocated and `G0 > 0` blocks at their first step, so
  `MerkleFlagsOk`'s second branch is not vacuous.

`MerkleInst/Step.lean` defines the claims' steps, `MerkleInst/Simulates.lean` proves they simulate the
model.
-/

namespace ProverAsm.Runtime

open NativeRustcX64 ProverAsm.Model.Merkle ProverAsm.Model.Merkle.Builder LeanVM.Parameters
  LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash ProverAsm.Statement.Commit.X64

@[expose] public section

namespace MerkleInst

open Classical

/-- A task's place is a first step. -/
def AtStart (pc : AbsorbPc) : Prop := ∃ first rows, pc = .start first rows

/-- Some block of the tree is begun. -/
def Begun (cx : Ctx) (pcs : Nat → AbsorbPc) : Prop := ∃ t < cx.G0, ¬ AtStart (pcs t)

/-- The `Once` word's state before the flags are allocated (`INCOMPLETE`). -/
def onceIncomplete : Nat := 3

/-- **The bytes the places fix outside the builder**: the `Once` word and the flags' count once a
block is begun, else `INCOMPLETE` and `d0`'s count; every other byte `d0`'s. -/
noncomputable def Out (cx : Ctx) (p : BitVec 64) (d0 : DataMem) (pcs : Nat → AbsorbPc) (q : BitVec 64) :
    Option UInt8 :=
  if InRange (p + BitVec.ofNat 64 mbOnce) 4 q then
    some (if Begun cx pcs then 0
      else UInt8.ofNat (onceIncomplete / 256 ^ (q - (p + BitVec.ofNat 64 mbOnce)).toNat))
  else if InRange (p + BitVec.ofNat 64 mbFlagsLen) 8 q ∧ Begun cx pcs then
    some (UInt8.ofNat (cx.G0 / 256 ^ (q - (p + BitVec.ofNat 64 mbFlagsLen)).toNat))
  else d0.get? q

/-- **The flags the places fix**: flag `g` is `0` while block `g` stands at its first step. -/
noncomputable def OutFlags (pcs : Nat → AbsorbPc) (g : Nat) : Option UInt8 :=
  some (if AtStart (pcs g) then 0 else 1)

/-- The bytes `Out` reads the places at: the flags' count and the `Once` word. -/
def F (p q : BitVec 64) : Prop := InRange (p + BitVec.ofNat 64 mbFlagsLen) 12 q

/-! ## `Out` reads the places only at `F` -/

theorem inRange_mono {a q : BitVec 64} {n n' : Nat} (h : InRange a n q) (hn : n ≤ n') : InRange a n' q :=
  Nat.lt_of_lt_of_le h hn

theorem inRange_once_F {p q : BitVec 64} (h : InRange (p + BitVec.ofNat 64 mbOnce) 4 q) : F p q := by
  simp only [F, InRange, mbOnce, mbFlagsLen] at h ⊢
  have := p.isLt; have := q.isLt
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat] at h ⊢
  omega

/-- Off `F`, `Out` is `d0`. -/
theorem out_off_F {cx : Ctx} {p : BitVec 64} {d0 : DataMem} {q : BitVec 64} (hq : ¬ F p q)
    (a : Nat → AbsorbPc) : Out cx p d0 a q = d0.get? q := by
  have h1 : ¬ InRange (p + BitVec.ofNat 64 mbOnce) 4 q := fun h ↦ hq (inRange_once_F h)
  have h2 : ¬ InRange (p + BitVec.ofNat 64 mbFlagsLen) 8 q := fun h ↦ hq (inRange_mono h (by decide))
  simp only [Out, h1, h2, false_and, ↓reduceIte]

theorem outOk (cx : Ctx) (p : BitVec 64) (d0 : DataMem) : MerkleOutOk (F p) (Out cx p d0) :=
  fun a b _ hq ↦ by rw [out_off_F hq a, out_off_F hq b]

/-! ## The flags are the blocks begun -/

/-- A byte of the header at offset `o + k` lies `k` bytes into the `n` bytes from offset `o`. -/
theorem inRange_hdr (p : BitVec 64) {o k n : Nat} (hk : k < n) (hn : n ≤ 2 ^ 32) :
    InRange (p + BitVec.ofNat 64 o) n (p + BitVec.ofNat 64 (o + k)) ∧
      (p + BitVec.ofNat 64 (o + k) - (p + BitVec.ofNat 64 o)).toNat = k := by
  have e : p + BitVec.ofNat 64 (o + k) - (p + BitVec.ofNat 64 o) = BitVec.ofNat 64 k := by
    apply BitVec.eq_of_toNat_eq
    have := p.isLt
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have hk' : k % 2 ^ 64 = k := Nat.mod_eq_of_lt (by omega)
  simp only [InRange, e, BitVec.toNat_ofNat, hk']
  exact ⟨hk, trivial⟩

/-- The flags' count (`+296`) is off the `Once` word (`+304`). -/
theorem len_not_once (p : BitVec 64) {k : Nat} (hk : k < 8) :
    ¬ InRange (p + BitVec.ofNat 64 mbOnce) 4 (p + BitVec.ofNat 64 (mbFlagsLen + k)) := by
  simp only [InRange, mbOnce, mbFlagsLen]
  have := p.isLt
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

variable {L : Type} {cx : Ctx} {p base : BitVec 64} {uptr : Nat → BitVec 64} {N cut : Nat}
  {d0 : DataMem} {Arena Free : BitVec 64 → Prop} {Loc : (Claim → L) → (Nat → AbsorbPc) → Prop}

/-- The header's bytes outside the flags' pointer are `Out`'s. -/
theorem hdr_out
    (hH : ∀ i < mbBytes, ¬ InBuilder base uptr N cut (p + BitVec.ofNat 64 i) ∧
      ¬ Arena (p + BitVec.ofNat 64 i) ∧ ¬ Free (p + BitVec.ofNat 64 i))
    {m : DataMem × (Claim → L)} {x : MerkleConf}
    (hR : RepL cx p base uptr N cut d0 Arena Free (Out cx p d0) OutFlags Loc m x) {i : Nat}
    (hi : i < mbBytes) (hp : ¬ (mbFlagsPtr ≤ i ∧ i < mbFlagsPtr + 8)) :
    m.1.get? (p + BitVec.ofNat 64 i) = Out cx p d0 x.2 (p + BitVec.ofNat 64 i) :=
  hR.2.1 _ (hH i hi).1 (hH i hi).2.1 (hH i hi).2.2 fun h ↦ hp ((ptrWord_hdr p hi).mp h)

/-- The `Once` word reads `0` once a block is begun, else `INCOMPLETE`. -/
theorem once_word
    (hH : ∀ i < mbBytes, ¬ InBuilder base uptr N cut (p + BitVec.ofNat 64 i) ∧
      ¬ Arena (p + BitVec.ofNat 64 i) ∧ ¬ Free (p + BitVec.ofNat 64 i))
    {m : DataMem × (Claim → L)} {x : MerkleConf}
    (hR : RepL cx p base uptr N cut d0 Arena Free (Out cx p d0) OutFlags Loc m x) :
    WordAt m.1 (p + BitVec.ofNat 64 mbOnce) 4 (if Begun cx x.2 then 0 else onceIncomplete) := by
  refine wordAt_of_digits (by split <;> decide) fun k hk ↦ ?_
  obtain ⟨hin, hoff⟩ := inRange_hdr p (o := mbOnce) hk (by decide)
  rw [add_ofNat_add, hdr_out hH hR (by unfold mbOnce mbBytes; omega)
    (by unfold mbOnce mbFlagsPtr; omega)]
  simp only [Out, hin, ↓reduceIte, hoff]
  split <;> simp

/-- The flags' count reads `G0` once a block is begun. -/
theorem len_word
    (hH : ∀ i < mbBytes, ¬ InBuilder base uptr N cut (p + BitVec.ofNat 64 i) ∧
      ¬ Arena (p + BitVec.ofNat 64 i) ∧ ¬ Free (p + BitVec.ofNat 64 i))
    {m : DataMem × (Claim → L)} {x : MerkleConf}
    (hR : RepL cx p base uptr N cut d0 Arena Free (Out cx p d0) OutFlags Loc m x) (hb : Begun cx x.2) :
    WordAt m.1 (p + BitVec.ofNat 64 mbFlagsLen) 8 cx.G0 := by
  have hG : cx.G0 < 256 ^ 8 := by
    show 2 ^ (cx.sh.h - cx.sh.b) < 256 ^ 8
    have := cx.sh.h_le
    calc 2 ^ (cx.sh.h - cx.sh.b) ≤ 2 ^ 62 := Nat.pow_le_pow_right (by decide) (by omega)
      _ < 256 ^ 8 := by decide
  refine wordAt_of_digits hG fun k hk ↦ ?_
  obtain ⟨hin, hoff⟩ := inRange_hdr p (o := mbFlagsLen) hk (by decide)
  rw [add_ofNat_add, hdr_out hH hR (by unfold mbFlagsLen mbBytes; omega)
    (by unfold mbFlagsLen mbFlagsPtr; omega)]
  simp only [Out, len_not_once p hk, hin, hb, and_self, ↓reduceIte, hoff]

/-- **The flags are allocated exactly once a block is begun.** -/
theorem onceDone_iff
    (hH : ∀ i < mbBytes, ¬ InBuilder base uptr N cut (p + BitVec.ofNat 64 i) ∧
      ¬ Arena (p + BitVec.ofNat 64 i) ∧ ¬ Free (p + BitVec.ofNat 64 i))
    {m : DataMem × (Claim → L)} {x : MerkleConf}
    (hR : RepL cx p base uptr N cut d0 Arena Free (Out cx p d0) OutFlags Loc m x) :
    OnceDone p m.1 ↔ Begun cx x.2 := by
  have h := (once_word hH hR).2
  unfold OnceDone
  rw [h]
  by_cases hb : Begun cx x.2
  · simp [hb]
  · simp [hb, onceIncomplete]

theorem atStart_pcsOf (done : Nat → Bool) {g : Nat} (hg : g < cx.G0) :
    AtStart (cx.pcsOf done g) ↔ done g = false := by
  unfold Ctx.pcsOf AtStart
  cases done g <;> simp [Nat.not_le.mpr hg]

/-- **`MerkleFlagsOk` for the instance**, `G0` flags. -/
theorem flagsOk
    (hH : ∀ i < mbBytes, ¬ InBuilder base uptr N cut (p + BitVec.ofNat 64 i) ∧
      ¬ Arena (p + BitVec.ofNat 64 i) ∧ ¬ Free (p + BitVec.ofNat 64 i)) :
    MerkleFlagsOk cx p base uptr N cut d0 Arena Free (Out cx p d0) OutFlags Loc cx.G0 := by
  intro d ls st done hR
  have hiff := onceDone_iff hH hR
  have hw := once_word hH hR
  refine ⟨fun ho ↦ ?_, fun ho ↦ ?_⟩
  · have hb := hiff.mp ho
    simp only [hb, ↓reduceIte] at hw
    have hl := len_word hH hR hb
    refine ⟨hw, hl, fun g hg ↦ ?_⟩
    have hlen : flagsLen p d = cx.G0 := hl.2
    rw [(hR.2.2.2.1 ho).2.2 g (by rw [hlen]; exact hg)]
    simp only [OutFlags]
    have := atStart_pcsOf done hg
    cases hd : done g <;> simp_all
  · have hb : ¬ Begun cx (cx.pcsOf done) := fun h ↦ ho (hiff.mpr h)
    simp only [hb, ↓reduceIte] at hw
    refine ⟨hw, fun g hg ↦ (atStart_pcsOf done hg).mp ?_⟩
    exact Classical.byContradiction fun h ↦ hb ⟨g, hg, h⟩

end MerkleInst

end

#guard_axioms MerkleInst.outOk
#guard_axioms MerkleInst.flagsOk

end ProverAsm.Runtime
