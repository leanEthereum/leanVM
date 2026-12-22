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
  `flagsOk_witness`: a memory that `RepL` relates to a dispatch's start with no block begun, the flags
  not allocated and `G0 > 0` blocks at their first step, so `MerkleFlagsOk`'s second branch is not
  vacuous.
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

theorem outOk (cx : Ctx) (p : BitVec 64) (d0 : DataMem) : MerkleOutOk (F p) (Out cx p d0) := by
  intro a b q hq
  have h1 : ¬ InRange (p + BitVec.ofNat 64 mbOnce) 4 q := fun h ↦ hq (inRange_once_F h)
  have h2 : ¬ InRange (p + BitVec.ofNat 64 mbFlagsLen) 8 q := fun h ↦ hq (inRange_mono h (by decide))
  simp only [Out, h1, h2, false_and, ↓reduceIte]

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
    {m : DataMem × (Claim → L)} {x : Conf}
    (hR : RepL cx p base uptr N cut d0 Arena Free (Out cx p d0) OutFlags Loc m x) {i : Nat}
    (hi : i < mbBytes) (hp : ¬ (mbFlagsPtr ≤ i ∧ i < mbFlagsPtr + 8)) :
    m.1.get? (p + BitVec.ofNat 64 i) = Out cx p d0 x.2 (p + BitVec.ofNat 64 i) :=
  hR.2.1 _ (hH i hi).1 (hH i hi).2.1 (hH i hi).2.2 fun h ↦ hp ((ptrWord_hdr p hi).mp h)

/-- The `Once` word reads `0` once a block is begun, else `INCOMPLETE`. -/
theorem once_word
    (hH : ∀ i < mbBytes, ¬ InBuilder base uptr N cut (p + BitVec.ofNat 64 i) ∧
      ¬ Arena (p + BitVec.ofNat 64 i) ∧ ¬ Free (p + BitVec.ofNat 64 i))
    {m : DataMem × (Claim → L)} {x : Conf}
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
    {m : DataMem × (Claim → L)} {x : Conf}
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
    {m : DataMem × (Claim → L)} {x : Conf}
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

/-! ## A witness: the flags not allocated, blocks at their first step

The builder's header at `0`, its counters at `2^60` (every level's counters at one address: they are
all `0`), its nodes from `2^62`, for a tree of at most `2^50` leaves; nothing in `Arena` or `Free`. -/

/-- The witness's counters' address and nodes' buffer. -/
def wUnits : BitVec 64 := BitVec.ofNat 64 (2 ^ 60)
def wBase : BitVec 64 := BitVec.ofNat 64 (2 ^ 62)

/-- The witness's memory: the counters `0`, the flags' pointer mapped (zero) and the `Once` word
`INCOMPLETE`. -/
def witnessMem (N : Nat) : DataMem :=
  writeBytes (writeBytes (writeBytes ∅ wUnits (fun _ ↦ 0) (8 * unitsOf N 0))
      (BitVec.ofNat 64 mbFlagsPtr) (fun _ ↦ 0) 8) (BitVec.ofNat 64 mbOnce)
    (fun k ↦ UInt8.ofNat (onceIncomplete / 256 ^ k)) 4

theorem witness_get {N : Nat} (hN : N ≤ 2 ^ 50) (q : BitVec 64) :
    (witnessMem N).get? q =
      if (q - BitVec.ofNat 64 mbOnce).toNat < 4 then
        some (UInt8.ofNat (onceIncomplete / 256 ^ (q - BitVec.ofNat 64 mbOnce).toNat))
      else if (q - BitVec.ofNat 64 mbFlagsPtr).toNat < 8 then some 0
      else if (q - wUnits).toNat < 8 * unitsOf N 0 then some 0 else none := by
  have hU : 8 * unitsOf N 0 ≤ 2 ^ 64 := by unfold unitsOf unitSize; simp only [Nat.shiftRight_zero]; omega
  unfold witnessMem
  rw [get?_writeBytes _ _ _ _ 4 (by decide), get?_writeBytes _ _ _ _ 8 (by decide),
    get?_writeBytes _ _ _ _ _ hU]
  simp

theorem zero_add_ofNat (i : Nat) : (0 : BitVec 64) + BitVec.ofNat 64 i = BitVec.ofNat 64 i :=
  BitVec.zero_add _

/-- Every task of the start with no block begun stands at its first step or is done. -/
theorem pcsOf_false (cx : Ctx) : cx.pcsOf (fun _ ↦ false) = cx.initPcs := by
  funext t
  by_cases h : t < cx.G0 <;> simp [Ctx.pcsOf, Ctx.initPcs, h, Nat.not_le.mpr, Nat.le_of_not_lt]

/-- A node of a tree of at most `2^50` leaves lies inside the witness's nodes' buffer. -/
theorem wNode_toNat {N cut j i : Nat} (hN : N ≤ 2 ^ 50) (hin : InTree N cut j i) :
    (nodeAddr wBase N cut j i).toNat = 2 ^ 62 + 32 * ((2 * N) >>> cut - (2 * N) >>> j + i) ∧
      32 * ((2 * N) >>> cut - (2 * N) >>> j + i) ≤ 2 ^ 57 := by
  have h1 : (2 * N) >>> cut ≤ 2 * N := Nat.shiftRight_le _ _
  have h2 : i < N := Nat.lt_of_lt_of_le hin.2.2 (Nat.shiftRight_le _ _)
  have h3 : (2 * N) >>> cut - (2 * N) >>> j ≤ 2 * N := Nat.le_trans (Nat.sub_le _ _) h1
  have hb : 32 * ((2 * N) >>> cut - (2 * N) >>> j + i) ≤ 2 ^ 57 := by omega
  refine ⟨?_, hb⟩
  simp only [nodeAddr, wBase, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- A counter of a tree of at most `2^50` leaves lies inside the witness's counters. -/
theorem wUnit_toNat {N j u : Nat} (hN : N ≤ 2 ^ 50) (hin : InUnits N j u) :
    (unitAddr (fun _ ↦ wUnits) j u).toNat = 2 ^ 60 + 8 * u ∧ u < unitsOf N 0 := by
  have hu : u < unitsOf N 0 := by
    have := hin.2
    have : N >>> j ≤ N := Nat.shiftRight_le _ _
    have h2 : u < (N >>> j + unitSize - 1) / unitSize := hin.2
    unfold unitsOf
    simp only [Nat.shiftRight_zero]
    exact Nat.lt_of_lt_of_le h2 (Nat.div_le_div_right (by omega))
  have : unitsOf N 0 ≤ 2 ^ 41 := by unfold unitsOf unitSize; simp only [Nat.shiftRight_zero]; omega
  refine ⟨?_, hu⟩
  simp only [unitAddr, wUnits, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- The witness's builder bytes lie at `2^60` and above. -/
theorem wBuilder_ge {N cut : Nat} (hN : N ≤ 2 ^ 50) {q : BitVec 64}
    (hq : InBuilder wBase (fun _ ↦ wUnits) N cut q) : 2 ^ 60 ≤ q.toNat := by
  rcases hq with ⟨j, i, hin, hr⟩ | ⟨j, u, hin, hr⟩
  · obtain ⟨e, hb⟩ := wNode_toNat (cut := cut) hN hin
    simp only [InRange, BitVec.toNat_sub, e] at hr
    have := q.isLt
    omega
  · obtain ⟨e, hb⟩ := wUnit_toNat hN hin
    have : unitsOf N 0 ≤ 2 ^ 41 := by unfold unitsOf unitSize; simp only [Nat.shiftRight_zero]; omega
    simp only [InRange, BitVec.toNat_sub, e] at hr
    have := q.isLt
    omega

/-- **A memory that represents a dispatch's start with no block begun and the flags not allocated**
(`Ctx.MPreL`'s start), for any shape of at most `2^50` leaves: the builder at `0`, its counters `0`,
nothing written, nothing in `Arena` or `Free`; `G0 > 0` blocks at their first step. `MerkleFlagsOk`'s
second branch holds of it (`flagsOk`), so it is not vacuous, and `RepL` (with its `Run`) is
satisfiable. -/
theorem flagsOk_witness (cx : Ctx) (hh : cx.sh.h ≤ 50) :
    let N := 2 ^ cx.sh.h
    let d0 := witnessMem N
    RepL (L := Unit) cx 0 wBase (fun _ ↦ wUnits) N cx.sh.c d0 (fun _ ↦ False) (fun _ ↦ False)
        (Out cx 0 d0) OutFlags (fun _ _ ↦ True) (d0, fun _ ↦ ()) (cx.emptyBuilder, cx.pcsOf fun _ ↦ false) ∧
      cx.Pre (cx.emptyBuilder, cx.pcsOf fun _ ↦ false) ∧
      (∀ i < mbBytes, ¬ InBuilder wBase (fun _ ↦ wUnits) N cx.sh.c ((0 : BitVec 64) + BitVec.ofNat 64 i) ∧
        ¬ False ∧ ¬ False) ∧
      ¬ OnceDone 0 d0 ∧ 0 < cx.G0 ∧ ∀ t < cx.G0, AtStart (cx.pcsOf (fun _ ↦ false) t) := by
  intro N d0
  have hN : N ≤ 2 ^ 50 := Nat.pow_le_pow_right (by decide) hh
  have hstart : ∀ t < cx.G0, AtStart (cx.pcsOf (fun _ ↦ false) t) :=
    fun t ht ↦ (atStart_pcsOf _ ht).mpr rfl
  have hnbg : ¬ Begun cx (cx.pcsOf fun _ ↦ false) := fun ⟨t, ht, h⟩ ↦ h (hstart t ht)
  have hH : ∀ i < mbBytes, ¬ InBuilder wBase (fun _ ↦ wUnits) N cx.sh.c ((0 : BitVec 64) + BitVec.ofNat 64 i) ∧
      ¬ False ∧ ¬ False := fun i hi ↦ ⟨fun h ↦ by
        have := wBuilder_ge hN h
        rw [zero_add_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold mbBytes at hi; omega)] at this
        unfold mbBytes at hi; omega, id, id⟩
  have hnd : ¬ OnceDone 0 d0 := by
    have hw : WordAt d0 ((0 : BitVec 64) + BitVec.ofNat 64 mbOnce) 4 onceIncomplete :=
      wordAt_of_digits (by decide) fun k hk ↦ by
        have h1 := (inRange_hdr (0 : BitVec 64) (o := mbOnce) hk (by decide)).2
        simp only [zero_add_ofNat] at h1
        show (witnessMem N).get? _ = _
        rw [zero_add_ofNat, ← BitVec.ofNat_add, witness_get hN, h1]
        simp [hk]
    unfold OnceDone; rw [hw.2]; simp [onceIncomplete]
  have hpre : cx.Pre (cx.emptyBuilder, cx.pcsOf fun _ ↦ false) := by
    rw [pcsOf_false]; exact ⟨_, _, Ctx.run_empty⟩
  have hrep : RepL (L := Unit) cx 0 wBase (fun _ ↦ wUnits) N cx.sh.c d0 (fun _ ↦ False) (fun _ ↦ False)
      (Out cx 0 d0) OutFlags (fun _ _ ↦ True) (d0, fun _ ↦ ()) (cx.emptyBuilder, cx.pcsOf fun _ ↦ false) := by
    have hrm : RepMem wBase (fun _ ↦ wUnits) N cx.sh.c d0 d0 cx.emptyBuilder := by
      refine ⟨rfl, rfl, fun j i _ k _ ↦ rfl, fun j u hin k hk ↦ ?_⟩
      obtain ⟨e, hu⟩ := wUnit_toNat hN hin
      have hU : unitsOf N 0 ≤ 2 ^ 41 := by unfold unitsOf unitSize; simp only [Nat.shiftRight_zero]; omega
      show (witnessMem N).get? _ = _
      have ha : (unitAddr (fun _ ↦ wUnits) j u + BitVec.ofNat 64 k).toNat = 2 ^ 60 + 8 * u + k := by
        rw [BitVec.toNat_add, e, BitVec.toNat_ofNat]; omega
      have h1 : ¬ ((unitAddr (fun _ ↦ wUnits) j u + BitVec.ofNat 64 k - BitVec.ofNat 64 mbOnce).toNat < 4) := by
        rw [BitVec.toNat_sub, ha, BitVec.toNat_ofNat]; unfold mbOnce; omega
      have h2 : ¬ ((unitAddr (fun _ ↦ wUnits) j u + BitVec.ofNat 64 k - BitVec.ofNat 64 mbFlagsPtr).toNat < 8) := by
        rw [BitVec.toNat_sub, ha, BitVec.toNat_ofNat]; unfold mbFlagsPtr; omega
      have h3 : (unitAddr (fun _ ↦ wUnits) j u + BitVec.ofNat 64 k - wUnits).toNat < 8 * unitsOf N 0 := by
        rw [BitVec.toNat_sub, ha]; simp only [wUnits, BitVec.toNat_ofNat]; omega
      rw [witness_get hN]
      simp only [h1, h2, h3, ↓reduceIte, Ctx.emptyBuilder, Nat.zero_div]
      rfl
    refine ⟨hrm, fun q _ _ _ _ ↦ ?_, fun i hi ↦ ?_, fun ho ↦ absurd ho hnd, trivial, _, _, _, _,
      (pcsOf_false cx) ▸ Ctx.run_empty⟩
    · by_cases ho : InRange ((0 : BitVec 64) + BitVec.ofNat 64 mbOnce) 4 q
      · simp only [Out, ho, hnbg, ↓reduceIte]
        rw [zero_add_ofNat] at ho ⊢
        show (witnessMem N).get? q = _
        simp only [InRange] at ho
        rw [witness_get hN]
        simp only [ho, ↓reduceIte]
      · simp only [Out, ho, hnbg, and_false, ↓reduceIte]
    · show ((witnessMem N).get? _).isSome
      have h1 := (inRange_hdr (0 : BitVec 64) (o := mbFlagsPtr) hi (by decide)).2
      simp only [zero_add_ofNat] at h1 ⊢
      have h2 : ¬ ((BitVec.ofNat 64 (mbFlagsPtr + i) - BitVec.ofNat 64 mbOnce).toNat < 4) := by
        simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, mbFlagsPtr, mbOnce]; omega
      rw [witness_get hN]
      simp only [h2, h1, hi, ↓reduceIte, Option.isSome_some]
  exact ⟨hrep, hpre, hH, hnd, Nat.two_pow_pos _, hstart⟩

end MerkleInst

end

#guard_axioms MerkleInst.outOk
#guard_axioms MerkleInst.flagsOk
#guard_axioms MerkleInst.flagsOk_witness

end ProverAsm.Runtime
