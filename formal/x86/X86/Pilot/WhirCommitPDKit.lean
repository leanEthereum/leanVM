module

public import X86.Pilot.WhirCommitPDDefs
public import X86.Pilot.WhirCommitPDWalks
public import X86.Pilot.WhirCommitPBKit

/-!
# `stable_pcs::whir::commit_words`: what the steps after the division keep, the walk's arithmetic

`mframeKeep`: `MFix` and the registry through region-0 writes below the hasher and off `MFix`'s frame words
(`limOkM`, decided); `MFix.lo`: through a callee writing `LoW` bytes. `cwS_eval`, `itS_eval`: the codeword's
length and items as the binary computes them; `eq8_self`, `wordN1`: `lane_major`'s byte as the tests read it;
`msgKeep`: the message's words as at the entry.
-/

namespace X86.Pilot.WhirCommit

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.WhirCommitPDWalks

@[expose] public section

/-- Region-0 ranges below the hasher's state, off `MFix`'s frame words. -/
def limOkM (lim : List (Nat × Nat × Nat)) : Bool :=
  lim.all fun p => decide (p.2.2 ≤ 880) && ([176, 184, 64, 272, 288, 112, 120, 128, 136] : List Nat).all
    fun o => decide (p.2.2 ≤ o + 16) || decide (o + 24 ≤ p.2.1)

section
variable [XHostV] [AllocModel]

/-- **A change in the frame** keeps `MFix` and the registry. -/
theorem mframeKeep {SX : Nat} {m : MachineData} (hpre : Pre SX m) (h16 : 16 ≤ SX) {d d' : DataMem}
    (hn : MFix m d) {lim : List (Nat × Nat × Nat)}
    (hf : SameOutside d d'
      (fun q => ∃ p ∈ lim, (B0 m).toNat + p.2.1 ≤ q.toNat ∧ q.toNat < (B0 m).toNat + p.2.2))
    (hk : Kept d d') (hl : limOkM lim = true) : MFix m d' ∧ ∀ q, live d' q = live d q := by
  have g := geo hpre h16
  obtain ⟨-, hBn⟩ := frame_ok hpre h16 (Kept.refl m.dmem)
  have inL : ∀ q : BitVec 64, (∃ p ∈ lim, (B0 m).toNat + p.2.1 ≤ q.toNat ∧ q.toNat < (B0 m).toNat + p.2.2) →
      (W SX m).toNat ≤ q.toNat ∧ q.toNat < (B0 m).toNat + 880 := fun q ⟨p, hp, h1, h2⟩ => by
    have := List.all_eq_true.mp hl p hp
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    omega_only [h1, h2, this.1, g.hB, g.hW, g.sp, h16]
  have hlv : ∀ q, live d' q = live d q := MallocKit.live_eq hf fun i hi hx => by
    have e : (base + BitVec.ofNat 64 i).toNat = base.toNat + i := toNat_add_ofNat _ _ (by omega_only [g.b0, hi])
    have := inL _ hx
    rw [e] at this
    omega_only [this, hi, g.w0, g.wG, g.hB, g.hW, g.sp, h16]
  have blkX : ∀ (p : BitVec 64) (n : Nat), Blk m.dmem d p n → 0 < n → ∀ i < n,
      ¬(∃ q ∈ lim, (B0 m).toNat + q.2.1 ≤ (p + BitVec.ofNat 64 i).toNat ∧
        (p + BitVec.ofNat 64 i).toNat < (B0 m).toNat + q.2.2) := fun p n hb hn0 i hi hx => by
    have ho := blk_out hpre hb hn0
    have hnw := hb.nw
    unfold NoWrap at hnw
    have := inL _ hx
    rw [toNat_add_ofNat _ _ (by omega)] at this
    omega_only [this, ho, hi, g.hB, g.hW, g.sp, h16]
  have hw : ∀ o, mfO o → ∀ j < 8, ¬(∃ p ∈ lim, (B0 m).toNat + p.2.1 ≤ (G m + BitVec.ofNat 64 o +
      BitVec.ofNat 64 j).toNat ∧ (G m + BitVec.ofNat 64 o + BitVec.ofNat 64 j).toNat < (B0 m).toNat + p.2.2) :=
    fun o ho j hj ⟨p, hp, h1, h2⟩ => by
      have hol : o + 8 ≤ 1152 := by unfold mfO at ho; omega
      rw [frame_word_nat hBn hol hj] at h1 h2
      have := List.all_eq_true.mp hl p hp
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_cons, List.all_nil, Bool.or_eq_true,
        Bool.and_true] at this
      unfold mfO at ho
      omega
  refine ⟨hn.keep hf hk (fun q _ => hlv q) hw
    (fun i hi => blkX _ _ hn.lb (by have := Nat.two_pow_pos (argsOf m).ld; omega) i hi)
    fun h0 i hi => blkX _ _ (hn.rbk h0) (by omega) i hi, hlv⟩

/-- **`MFix` through a callee writing `LoW` bytes**, the registry kept. -/
theorem MFix.lo {SX : Nat} {m : MachineData} (hpre : Pre SX m) (h16 : 16 ≤ SX) {d d' : DataMem} (hn : MFix m d)
    (hk0 : Kept m.dmem d) {X : BitVec 64 → Prop} (hf : SameOutside d d' X) (hk : Kept d d')
    (hlv : ∀ q, live d' q = live d q) (hX : ∀ q, X q → LoW SX m d q) : MFix m d' :=
  hn.keep hf hk (fun q _ => hlv q) (fun o ho j hj hx => lo_fw hpre h16 hk0 (by unfold mfO at ho; omega) j hj (hX _ hx))
    (fun i hi hx => lo_blk hpre h16 hn.lb (by have := Nat.two_pow_pos (argsOf m).ld; omega) i hi (hX _ hx))
    fun h0 i hi hx => lo_blk hpre h16 (hn.rbk h0) (by omega) i hi (hX _ hx)

/-- The message's words as at the entry. -/
theorem msgKeep {SX : Nat} {m d : MachineData} (hpre : Pre SX m) (hfx : Fx SX m d) {i : Nat}
    (hi : i < mlOf m) :
    word d.dmem (msgP m + BitVec.ofNat 64 (8 * i)) = word m.dmem (msgP m + BitVec.ofNat 64 (8 * i)) := by
  have mnw := hpre.mNw
  have mw := hpre.mW
  have mg := hpre.mG
  have w0 := hpre.wNw
  have b0 := base_nw (self := ‹AllocModel›)
  unfold NoWrap at mnw w0 b0
  unfold Apart at mw mg
  refine hfx.fr.word fun j hj hx => ?_
  have e : (msgP m + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 j).toNat = (msgP m).toNat + (8 * i + j) := by
    rw [← add_ofNat_add, toNat_add_ofNat _ _ (by omega_only [mnw, hi, hj])]
  rcases hx with hx | hx | hx
  · rw [inRange_iff (by omega_only [w0]), e] at hx; omega_only [hx, mw, hi, hj]
  · rw [inRange_iff b0, e] at hx; omega_only [hx, mg, hi, hj]
  · have := hpre.mMap (8 * i + j) (by omega_only [hi, hj])
    rw [add_ofNat_add, hx] at this
    exact absurd this (by decide)

end

/-! ## The walk's arithmetic -/

theorem tnl {a : Nat} (h : a < 2 ^ 64) : (BitVec.ofNat 64 a).toNat = a := by
  rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt h

/-- The codeword's length. -/
theorem cwS_eval [Labels] (E : Env) {ml lir : Nat} (h8 : E.regs .r8 = BitVec.ofNat 64 ml)
    (hl : E.load 0 1152 8 = BitVec.ofNat 64 lir) (hlir : lir < 64) (hb : ml * 2 ^ lir < 2 ^ 64) :
    cwS.eval E = BitVec.ofNat 64 (ml * 2 ^ lir) := by
  show BinOp.apply .shl .W64 (E.regs .r8) (E.load 0 1152 8) = _
  rw [h8, hl, shl_eval ml _ (by rw [tnl (by omega)]; exact hlir) (by rw [tnl (by omega)]; exact hb), tnl (by omega)]

/-- The items: `len.div_ceil(4096)`. -/
theorem itS_eval [Labels] (E : Env) {c : Nat} (h : cwS.eval E = BitVec.ofNat 64 c) (hc : c < 2 ^ 60) :
    itS.eval E = BitVec.ofNat 64 ((c + 4095) / 4096) := by
  have hs : shiftCount .W64 (BitVec.ofNat 64 12) = 12 := rfl
  have hA : (BinOp.apply .shr .W64 (BitVec.ofNat 64 c) (BitVec.ofNat 64 12)).toNat = c / 4096 := by
    simp only [BinOp.apply, low_W64, ext_W64, hs]
    rw [show (BitVec.ofNat 64 c).ushiftRight 12 = BitVec.ofNat 64 c >>> 12 from rfl, BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow, tnl (by omega)]
  have hT : (BinOp.apply .and .W32 (UnOp.apply .trunc .W32 (BitVec.ofNat 64 c)) (BitVec.ofNat 64 4095)).toNat =
      c % 4096 := by
    simp only [BinOp.apply, UnOp.apply, low, ext, BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat,
      Width.bits]
    rw [show (4095 : Nat) % 2 ^ 64 % 2 ^ 32 = 2 ^ 12 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    omega
  have hcnd : CmpOp.apply .ult .W64 (BinOp.apply .and .W32 (UnOp.apply .trunc .W32 (BitVec.ofNat 64 c))
      (BitVec.ofNat 64 4095)) (BitVec.ofNat 64 1) = decide (c % 4096 = 0) := by
    simp only [CmpOp.apply, low_W64, BitVec.ult, hT, BitVec.toNat_ofNat]
    by_cases h0 : c % 4096 = 0 <;> simp [h0] <;> omega
  show BinOp.apply .sub .W64 (BinOp.apply .sub .W64 (BinOp.apply .shr .W64 (cwS.eval E) (BitVec.ofNat 64 12))
    (BitVec.ofNat 64 18446744073709551615)) (if CmpOp.apply .ult .W64 (BinOp.apply .and .W32
      (UnOp.apply .trunc .W32 (cwS.eval E)) (BitVec.ofNat 64 4095)) (BitVec.ofNat 64 1) = true
      then BitVec.ofNat 64 1 else BitVec.ofNat 64 0) = _
  rw [h, hcnd]
  have sub64 : ∀ x y : BitVec 64, BinOp.apply .sub .W64 x y = x - y := fun x y => by
    simp only [BinOp.apply, low_W64, ext_W64]
  apply BitVec.eq_of_toNat_eq
  rw [sub64, sub64, BitVec.toNat_sub, BitVec.toNat_sub, hA, tnl (a := (c + 4095) / 4096) (by omega),
    tnl (a := 18446744073709551615) (by omega)]
  by_cases h0 : c % 4096 = 0
  · simp only [h0, decide_true, ↓reduceIte, BitVec.toNat_ofNat]
    omega
  · simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofNat]
    omega

/-- `popcnt(2 ^ j) = 1`. -/
theorem pop2W : ∀ j < 64, CmpOp.apply .eq .W32 (UnOp.apply .popcnt .W64 (BitVec.ofNat 64 (2 ^ j)))
    (BitVec.ofNat 64 1) = true := by decide +kernel

/-- `testb %dil, %dil` against zero: the low byte zero. -/
theorem eq8_self (x : BitVec 64) :
    CmpOp.apply .eq .W8 (BinOp.apply .and .W8 x x) (BitVec.ofNat 64 0) = decide (byteOf x 0 = 0) := by
  have e2 : (byteOf x 0 = 0) ↔ x.toNat % 256 = 0 := by
    rw [← byte_low8]
    constructor
    · intro h
      have := congrArg UInt8.toNat h
      simpa [UInt8.toNat_ofNat'] using this
    · intro h
      rw [h]; rfl
  simp only [CmpOp.apply, BinOp.apply, BitVec.and_self]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, e2]
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    simpa [low, ext, BitVec.toNat_setWidth, Width.bits] using this
  · intro h
    apply BitVec.eq_of_toNat_eq
    simp [low, ext, BitVec.toNat_setWidth, Width.bits, h]

/-- A byte's one-byte word. -/
theorem wordN1 {d : DataMem} {a : BitVec 64} {b : UInt8} (h : d.get? a = some b) :
    wordN d a 1 = BitVec.ofNat 64 b.toNat := by
  unfold wordN
  rw [loadInt_of_get? d a 1 (fun _ => b) fun i hi => by
    rw [show i = 0 by omega, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact h]
  show BitVec.ofInt 64 (Int.ofBytes [b]) = _
  rw [ofBytes_natCast, BitVec.ofInt_natCast]
  show BitVec.ofNat 64 (Nat.ofBytes [] * 256 + b.toNat) = _
  rw [show Nat.ofBytes [] = 0 from rfl, Nat.zero_mul, Nat.zero_add]

theorem wordN1_zero {d : DataMem} {a : BitVec 64} {b : UInt8} (h : d.get? a = some b) :
    wordN d a 1 = 0 ↔ b = 0 := by
  rw [wordN1 h]
  have hb := b.toNat_lt
  constructor
  · intro e
    have := congrArg BitVec.toNat e
    rw [tnl (by omega)] at this
    exact UInt8.toNat_inj.mp (by rw [this]; rfl)
  · intro e
    rw [e]; rfl

end

end X86.Pilot.WhirCommit
