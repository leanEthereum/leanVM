module

public import ProverX64V3Clmul.Shim.DecodeOp.Arms
public import ProverX64V3Clmul.Shim.DecodeOp.Flags
import ProverAsm.Heavy
public meta import ProverX64V3Clmul.Shim.DecodeOp.Cuts
public meta import ProverX64V3Clmul.Shim.DecodeOp.Leaf

/-!
# `decode_op`'s `KECCAK` arm

Three walks. From the arm (`.LBB20_2`) to `kFlags` (`.LBB20_26`): the placed byte `p` of the flag
word, `0` or a power of two (R8's low byte whether it is nonzero, R9 the index of its bit shifted
by `25`, `Regs136`), else an error. From `kFlags` to `kWords`: the flag test (`flagsOkBV`, by
`bv_decide` on the walk's condition), the flag bits in R11, R15, RBX, RBP (`KP218`). From `kWords`:
the ten offsets below `2 ^ 32`, then the op's stores.
-/

namespace ProverX64V3Clmul.Shim.DecodeOp

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Model.End
open ProverX64V3Clmul.Prove.LeanvmProverPinDecodeOp (code)
open ProverAsm.Model.Shim (decodeOp badInput decodeFlags)

set_option Elab.async false

public section

/-- At `.LBB20_26`: R8's low byte whether the placed byte is nonzero, R9's low half the index of
its bit shifted by `25`. -/
def R136 (p a : BitVec 8) (b : BitVec 32) : Bool :=
  (p == 0 && a == 0 && b == 0) ||
  (List.range 8).any fun t ↦ p == 1#8 <<< t && a == 1 && b == BitVec.ofNat 32 t <<< 25

/-- `R136` of the flag word, R8, R9. -/
def Regs136 (x a b : BitVec 64) : Bool := R136 (pByte x) (a.setWidth 8) (b.setWidth 32)

/-- Bit `i` of `x` as a byte. -/
def bitByte (x : BitVec 64) (i : Nat) : BitVec 8 := if x.getLsbD i then 1 else 0

/-- At `kFlags`: RAX the flag word. -/
def KP136 (m0 : MachineData) (g : Nat → BitVec 64) (_ : MachineData) : Prop :=
  g 21 = BitVec.ofNat 64 (w m0 11) ∧ Regs136 (g 21) (g 22) (g 23) = true

/-- At `kWords`: the flag test passed, R11, R15, RBX, RBP's low bytes the flag bits `1` to `4`. -/
def KP218 (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  KP136 m0 g d ∧ flagsOkBV (g 21) = true ∧ (g 24).setWidth 8 = bitByte (g 21) 1 ∧
    (g 25).setWidth 8 = bitByte (g 21) 2 ∧ (g 26).setWidth 8 = bitByte (g 21) 3 ∧
    (g 27).setWidth 8 = bitByte (g 21) 4

/-- Flag bit `i` into a byte register: `movl %eax, %r; shrb $i, %rb; andb $1, %rb`. -/
def bitReg (i : Nat) : Sym :=
  .bin .merge .W8 (.bin .merge .W8 (.un .trunc .W32 (.var 21))
      (.bin .shr .W8 (.un .trunc .W32 (.var 21)) (.lit i)))
    (.bin .and .W8 (.bin .merge .W8 (.un .trunc .W32 (.var 21))
      (.bin .shr .W8 (.un .trunc .W32 (.var 21)) (.lit i))) (.lit 1))

/-- The edge from `kFlags` to `kWords`. -/
def sigWords : List (Nat × Sym) := [(24, bitReg 1), (25, bitReg 2), (26, bitReg 3), (27, bitReg 4)]

/-- The edge from the arm to `kFlags`, the placed byte `0`. -/
def sigP0 : List (Nat × Sym) := [(21, .load 2 88 8), (22, .lit 0), (23, .lit 0)]

/-- The edge from the arm to `kFlags`, the placed byte a power of two. -/
def sigP1 : List (Nat × Sym) :=
  [(21, .load 2 88 8), (22, .bin .merge .W8 (.reg .r8) (.lit 1)),
    (23, .bin .shl .W32 (.un .ctz .W64 (.un (.zext .W8) .W32
      (.bin .shr .W32 (.un .trunc .W32 (.load 2 88 8)) (.lit 5)))) (.lit 25))]

theorem shiftCount_eq (w : Width) (y : BitVec 64) :
    shiftCount w y = (y.setWidth 8 &&& BitVec.ofNat 8 (shiftMask w)).toNat := by
  unfold shiftCount low
  rw [BitVec.toNat_and, BitVec.toNat_ofNat]
  congr 1
  cases w <;> decide

/-- The placed byte's power: its bit's index shifted by `25`, as R9 holds it. -/
theorem pow2_regs : ∀ n < 256, (BitVec.ofNat 8 n) ≠ 0 →
    (BitVec.ofNat 8 n) &&& (BitVec.ofNat 8 n - 1) = 0 →
    (List.range 8).any (fun t ↦ BitVec.ofNat 8 n == 1#8 <<< t &&
      (BinOp.apply .shl .W32 (UnOp.apply .ctz .W64 ((BitVec.ofNat 8 n).setWidth 64))
        (BitVec.ofNat 64 25)).setWidth 32 == BitVec.ofNat 32 t <<< 25) = true := by
  heavy_decide

set_option hygiene false in
/-- A walk condition or register as a bit-vector term. -/
local macro "bv_unfold" " at " h:ident : tactic => `(tactic|
  set_option linter.unusedSimpArgs false in simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, UnOp.apply, low, ext, shiftCount_eq,
    shiftMask, BitVec.replaceLow, BitVec.drop, Width.bits, ← BitVec.shiftLeft_eq',
    ← BitVec.ushiftRight_eq'] at $h:ident)

/-- The placed write's cell from the placed byte: the index of its bit. -/
def placeB (p : BitVec 8) : Option (Fin 8) := (List.finRange 8).find? fun t ↦ p == 1#8 <<< t.val

theorem placeB_eq : ∀ n < 256,
    (List.finRange 8).find? (fun t ↦ n == 2 ^ t.val) = placeB (BitVec.ofNat 8 n) := by
  heavy_decide

theorem pByte_ofNat {n : Nat} (hn : n < 2 ^ 64) :
    pByte (BitVec.ofNat 64 n) = BitVec.ofNat 8 (n / 32 % 256) := by
  apply BitVec.eq_of_toNat_eq
  simp only [pByte, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
    Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_eq_of_lt hn]
  omega

theorem placeOf_eq {n : Nat} (hn : n < 2 ^ 64) : placeOf n = placeB (pByte (BitVec.ofNat 64 n)) := by
  rw [pByte_ofNat hn, ← placeB_eq _ (by omega)]
  rfl

theorem byteOf_toNat (v : BitVec 64) (t : Nat) :
    (byteOf v t).toNat = ((v >>> (8 * t)).setWidth 8).toNat := by
  simp only [byteOf, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    UInt8.toNat_ofNat']

theorem bitByte_toNat (x : BitVec 64) (i : Nat) : (bitByte x i).toNat = (x.getLsbD i).toNat := by
  unfold bitByte
  cases x.getLsbD i <;> rfl

theorem getLsbD_w {n : Nat} {i : Nat} (hi : i < 64) :
    (BitVec.ofNat 64 n).getLsbD i = n.testBit i := by
  rw [BitVec.getLsbD_ofNat]
  simp [hi]

/-- `KECCAK`'s byte `1`: `andb $1, %al`. -/
def vOdd : Sym := .un .trunc .W8 (.bin .merge .W8 (.var 21) (.bin .and .W8 (.var 21) (.lit 1)))

/-- `KECCAK`'s bytes `2`, `3`: `movw %r15w, 2(%rdi)`. -/
def vOutVal : Sym :=
  .un .trunc .W16 (.bin .or .W32 (.un (.zext .W8) .W32 (.var 24))
    (.bin .shl .W32 (.un (.zext .W8) .W32 (.var 25)) (.lit 8)))

/-- `KECCAK`'s bytes `4` to `7`: `movl %r8d, 4(%rdi)`. -/
def vModes : Sym :=
  .bin .or .W32 (.bin .or .W32 (.bin .or .W32
    (.bin .shl .W32 (.un (.zext .W8) .W32 (.var 22)) (.lit 16)) (.un (.zext .W8) .W32 (.var 26)))
    (.bin .shl .W32 (.un (.zext .W8) .W32 (.var 27)) (.lit 8))) (.var 23)

set_option hygiene false in
/-- A store's value as a bit-vector term. -/
local macro "bv_unfold_goal" : tactic => `(tactic|
  set_option linter.unusedSimpArgs false in simp only [Sym.eval, BinOp.apply, UnOp.apply, low,
    ext, shiftCount_eq, shiftMask, BitVec.replaceLow, BitVec.drop, Width.bits, bitByte])

theorem odd_byte [Kraken.Labels] (env : Env) :
    ((vOdd.eval env) >>> (8 * 0)).setWidth 8 = bitByte (env.vars 21) 0 := by
  unfold vOdd
  bv_unfold_goal
  generalize env.vars 21 = x
  bv_decide

theorem outVal_bytes [Kraken.Labels] (env : Env)
    (h24 : (env.vars 24).setWidth 8 = bitByte (env.vars 21) 1)
    (h25 : (env.vars 25).setWidth 8 = bitByte (env.vars 21) 2) :
    ((vOutVal.eval env) >>> (8 * 0)).setWidth 8 = bitByte (env.vars 21) 1 ∧
      ((vOutVal.eval env) >>> (8 * 1)).setWidth 8 = bitByte (env.vars 21) 2 := by
  unfold vOutVal
  revert h24 h25
  bv_unfold_goal
  generalize env.vars 21 = x
  generalize env.vars 24 = a
  generalize env.vars 25 = b
  intro h24 h25
  exact ⟨by bv_decide, by bv_decide⟩

/-- The placed bytes `6`, `7` from R8's low byte and R9's low half. -/
theorem place_bytes : ∀ (p a : BitVec 8) (b : BitVec 32), R136 p a b = true →
    (a ||| (b >>> 16).setWidth 8).toNat = (placeB p).isSome.toNat ∧
      ∀ c, placeB p = some c → ((b >>> 24).setWidth 8).toNat = 2 * c.val := by
  intro p a b hr
  unfold R136 at hr
  simp only [List.range, List.range.loop, List.any_cons, List.any_nil, Bool.or_false,
    Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hr
  rcases hr with ⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl⟩ |
    ⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl⟩
  all_goals decide

theorem modes_bytes [Kraken.Labels] (env : Env)
    (hr : Regs136 (env.vars 21) (env.vars 22) (env.vars 23) = true)
    (h26 : (env.vars 26).setWidth 8 = bitByte (env.vars 21) 3)
    (h27 : (env.vars 27).setWidth 8 = bitByte (env.vars 21) 4) :
    ((vModes.eval env) >>> (8 * 0)).setWidth 8 = bitByte (env.vars 21) 3 ∧
      ((vModes.eval env) >>> (8 * 1)).setWidth 8 = bitByte (env.vars 21) 4 ∧
      (((vModes.eval env) >>> (8 * 2)).setWidth 8).toNat =
        (placeB (pByte (env.vars 21))).isSome.toNat ∧
      ∀ c, placeB (pByte (env.vars 21)) = some c →
        (((vModes.eval env) >>> (8 * 3)).setWidth 8).toNat = 2 * c.val := by
  obtain ⟨h6, h7⟩ := place_bytes _ _ _ hr
  have hb0 : (env.vars 23).setWidth 8 = 0 ∧ ((env.vars 23) >>> 8).setWidth 8 = 0 := by
    unfold Regs136 R136 at hr
    simp only [List.range, List.range.loop, List.any_cons, List.any_nil, Bool.or_false] at hr
    generalize env.vars 21 = x at hr
    generalize env.vars 22 = a at hr
    generalize env.vars 23 = b at hr ⊢
    exact ⟨by bv_decide, by bv_decide⟩
  unfold vModes
  revert h26 h27 h6 h7 hb0
  bv_unfold_goal
  generalize env.vars 21 = x
  generalize env.vars 22 = a
  generalize env.vars 23 = b
  generalize env.vars 26 = e
  generalize env.vars 27 = f
  intro h26 h27 h6 h7 hb0
  obtain ⟨hb0, hb1⟩ := hb0
  refine ⟨by bv_decide, by bv_decide, ?_, fun c hc ↦ ?_⟩
  · rw [← h6]
    exact congrArg _ (by bv_decide)
  · rw [← h7 c hc]
    exact congrArg _ (by bv_decide)

variable [Host] {k : Nat} {m0 : MachineData} {P : (Nat → BitVec 64) → MachineData → Prop}
  {g : Nat → BitVec 64} {s : MachineState}

/-- **The arm to `kFlags`**: the placed byte `0` or a power of two, else an error. -/
theorem keccak_final (hp : Placed code k) (h : Pre k m0) (h0 : w m0 0 = 5)
    (KF : ∀ g s, At2 k m0 frameSize NoOut NoH kFlags (KP136 m0) g s →
      Eventually (step1 Host.exe) (Final m0) s)
    (hA : At2 k m0 frameSize NoOut NoH (arm 102) P g s) :
    Eventually (step1 Host.exe) (Final m0) s := by
  have hl : ((arm 102).envAt k g s.data).load 2 88 8 = BitVec.ofNat 64 (w m0 11) :=
    rec_load' h rfl rfl hA (o := 88) (by decide) (by decide)
  have hw11 := w_lt m0 11
  refine At2.walk hp hA wKeccak ⟨trivial, trivial, trivial, trivial⟩
    ⟨fun s1 ⟨hm, hc, hpc⟩ ↦ ?_, fun s1 ⟨hm, hc, hpc⟩ ↦ ?_, fun s1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- The placed byte `0`.
    have h1 := hc.1
    beta_reduce at h1
    bv_unfold at h1
    rw [hl] at h1
    have hpc' : s1.pc = Host.addrOf (k + kFlags.i) := hpc
    have hcv : ((arm 102).dirty ++ [(0, 0, frameSize)]).all
        (covered sigP0 [] (arm 102) kFlags) = true := by heavy_decide
    refine KF _ _ (At2.next (B := kFlags) hA hm hpc' (σ := sigP0) (p := 4)
      (lim := [(0, 0, frameSize)]) (by heavy_decide) (fresh2_none (Nat.le_refl _))
      (fun _ hq ↦ (List.not_mem_nil hq).elim) (fun _ hq ↦ (List.not_mem_nil hq).elim)
      (covered_cov (fun _ _ ↦ rfl) hcv fun _ h ↦ h) ⟨hl, ?_⟩)
    show Regs136 (((arm 102).envAt k g s.data).load 2 88 8) (BitVec.ofNat 64 0)
      (BitVec.ofNat 64 0) = true
    rw [hl]
    generalize BitVec.ofNat 64 (w m0 11) = x at h1 ⊢
    unfold Regs136 R136 pByte
    simp only [List.range, List.range.loop, List.any_cons, List.any_nil]
    clear hm hpc hc hA hp hpc' hcv KF
    bv_decide
  · -- The placed byte not a power of two: an error.
    have h1 := hc.1
    have h2 := hc.2.1
    beta_reduce at h1 h2
    bv_unfold at h1
    bv_unfold at h2
    rw [hl] at h1 h2
    have hbad : flagsOkBV (BitVec.ofNat 64 (w m0 11)) = false := by
      generalize BitVec.ofNat 64 (w m0 11) = x at h1 h2 ⊢
      unfold flagsOkBV pByte
      clear hm hpc hc hA hp KF
      bv_decide
    exact .done _ (exit_final h rfl rfl hA hm hpc (by heavy_decide)
      (err_post hm (base1 rfl hA.fixed _ _) (by heavy_decide) (by heavy_decide)
        (decodeOp_keccak_bad _ h0 hw11 (.inl (decodeFlags_bad hw11 hbad)))))
  · -- The placed byte a power of two.
    have h1 := hc.1
    have h2 := hc.2.1
    beta_reduce at h1 h2
    bv_unfold at h1
    bv_unfold at h2
    rw [hl] at h1 h2
    have hpc' : s1.pc = Host.addrOf (k + kFlags.i) := hpc
    have hcv : ((arm 102).dirty ++ [(0, 0, frameSize)]).all
        (covered sigP1 [] (arm 102) kFlags) = true := by heavy_decide
    refine KF _ _ (At2.next (B := kFlags) hA hm hpc' (σ := sigP1) (p := 4)
      (lim := [(0, 0, frameSize)]) (by heavy_decide) (fresh2_none (Nat.le_refl _))
      (fun _ hq ↦ (List.not_mem_nil hq).elim) (fun _ hq ↦ (List.not_mem_nil hq).elim)
      (covered_cov (fun _ _ ↦ rfl) hcv fun _ h ↦ h) ⟨hl, ?_⟩)
    show Regs136 (((arm 102).envAt k g s.data).load 2 88 8)
      (BinOp.apply .merge .W8 (((arm 102).envAt k g s.data).regs .r8) (BitVec.ofNat 64 1))
      (BinOp.apply .shl .W32 (UnOp.apply .ctz .W64 (UnOp.apply (.zext .W8) .W32
        (BinOp.apply .shr .W32 (UnOp.apply .trunc .W32
          (((arm 102).envAt k g s.data).load 2 88 8)) (BitVec.ofNat 64 5))))
        (BitVec.ofNat 64 25)) = true
    rw [hl]
    generalize BitVec.ofNat 64 (w m0 11) = x at h1 h2 ⊢
    generalize ((arm 102).envAt k g s.data).regs .r8 = r8
    have hz : UnOp.apply (.zext .W8) .W32 (BinOp.apply .shr .W32 (UnOp.apply .trunc .W32 x)
        (BitVec.ofNat 64 5)) = (pByte x).setWidth 64 := by
      simp only [UnOp.apply, BinOp.apply, low, ext, shiftCount_eq, shiftMask, Width.bits, pByte]
      bv_decide
    have hp0 : pByte x ≠ 0 := by
      unfold pByte
      clear hm hpc hc hA hp hpc' hcv KF hz
      bv_decide
    have hpw : pByte x &&& (pByte x - 1) = 0 := by
      unfold pByte
      clear hm hpc hc hA hp hpc' hcv KF hz
      bv_decide
    have hr8 : (BinOp.apply .merge .W8 r8 (BitVec.ofNat 64 1)).setWidth 8 = 1 := by
      simp only [BinOp.apply, low, BitVec.replaceLow, BitVec.drop, Width.bits]
      bv_decide
    have hpow := pow2_regs (pByte x).toNat (pByte x).isLt (by simpa using hp0) (by simpa using hpw)
    have e : BitVec.ofNat 8 (pByte x).toNat = pByte x := by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rw [e] at hpow
    unfold Regs136 R136
    rw [hz, hr8]
    simp only [beq_self_eq_true, Bool.and_true, hpow, Bool.or_true]

/-- **`kFlags` to `kWords`**: the flag test, else an error. -/
theorem flags_final (hp : Placed code k) (h : Pre k m0) (h0 : w m0 0 = 5)
    (KW : ∀ g s, At2 k m0 frameSize NoOut NoH kWords (KP218 m0) g s →
      Eventually (step1 Host.exe) (Final m0) s)
    (hA : At2 k m0 frameSize NoOut NoH kFlags (KP136 m0) g s) :
    Eventually (step1 Host.exe) (Final m0) s := by
  obtain ⟨h21, hr⟩ := hA.p
  have hw11 := w_lt m0 11
  have hv : ∀ j, (kFlags.envAt k g s.data).vars j = g j := fun _ ↦ rfl
  refine At2.walk hp hA wFlags ⟨trivial, trivial, trivial⟩
    ⟨fun s1 ⟨hm, hc, hpc⟩ ↦ ?_, fun s1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- The test failing: an error.
    have h1 := hc.1
    beta_reduce at h1
    bv_unfold at h1
    simp only [hv] at h1
    have hbad : flagsOkBV (g 21) = false := by
      unfold Regs136 R136 pByte at hr
      unfold flagsOkBV pByte
      simp only [List.range, List.range.loop, List.any_cons, List.any_nil] at hr
      clear hm hpc hc hA hp KW h21 hv
      generalize g 21 = x at h1 hr ⊢
      generalize g 22 = a at h1 hr ⊢
      generalize g 23 = b at h1 hr ⊢
      bv_decide
    rw [h21] at hbad
    exact .done _ (exit_final h rfl rfl hA hm hpc (by heavy_decide)
      (err_post hm (base1 rfl hA.fixed _ _) (by heavy_decide) (by heavy_decide)
        (decodeOp_keccak_bad _ h0 hw11 (.inl (decodeFlags_bad hw11 hbad)))))
  · -- The test passing: to `kWords`.
    have h1 := hc.1
    beta_reduce at h1
    bv_unfold at h1
    simp only [hv] at h1
    have hok : flagsOkBV (g 21) = true := by
      unfold Regs136 R136 pByte at hr
      unfold flagsOkBV pByte
      simp only [List.range, List.range.loop, List.any_cons, List.any_nil] at hr
      clear hm hpc hc hA hp KW h21 hv
      generalize g 21 = x at h1 hr ⊢
      generalize g 22 = a at h1 hr ⊢
      generalize g 23 = b at h1 hr ⊢
      bv_decide
    have hpc' : s1.pc = Host.addrOf (k + kWords.i) := hpc
    have hcv : (kFlags.dirty ++ [(0, 0, frameSize)]).all
        (covered sigWords [] kFlags kWords) = true := by heavy_decide
    have hbit : ∀ i, i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 →
        ((bitReg i).eval (kFlags.envAt k g s.data)).setWidth 8 = bitByte (g 21) i := by
      clear hm hpc hc hA hp KW h21 hpc' hcv h1 hr hok
      rintro i (rfl | rfl | rfl | rfl) <;>
      · unfold bitReg bitByte
        simp only [Sym.eval, hv, BinOp.apply, UnOp.apply, low, ext, shiftCount_eq, shiftMask,
          BitVec.replaceLow, BitVec.drop, Width.bits]
        generalize g 21 = x
        bv_decide
    exact KW _ _ (At2.next (B := kWords) hA hm hpc' (σ := sigWords) (p := 4)
      (lim := [(0, 0, frameSize)]) (by heavy_decide) (fresh2_none (Nat.le_refl _))
      (fun _ hq ↦ (List.not_mem_nil hq).elim) (fun _ hq ↦ (List.not_mem_nil hq).elim)
      (covered_cov (fun _ _ ↦ rfl) hcv fun _ h ↦ h)
      ⟨⟨h21, hr⟩, hok, hbit 1 (by decide), hbit 2 (by decide), hbit 3 (by decide),
        hbit 4 (by decide)⟩)

/-- **`kWords` to the end**: the ten offsets below `2 ^ 32`, then the op. -/
theorem words_final (hp : Placed code k) (h : Pre k m0) (h0 : w m0 0 = 5)
    (hA : At2 k m0 frameSize NoOut NoH kWords (KP218 m0) g s) :
    Eventually (step1 Host.exe) (Final m0) s := by
  obtain ⟨⟨h21, hr⟩, hok, h24, h25, h26, h27⟩ := hA.p
  have hw11 := w_lt m0 11
  rw [h21] at hok
  obtain ⟨f, hf, hfb⟩ := decodeFlags_good hw11 hok
  refine At2.walk hp hA wWords ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial,
    trivial, trivial, trivial, trivial, trivial⟩
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
  all_goals
    rintro s1 ⟨hm, hc, hpc⟩
    refine .done _ (exit_final h rfl rfl hA hm hpc (by heavy_decide) ?_)
    simp (disch := decide) only [CondsOk, AllOf, eval_not, eval_eq0, toNat_shr32,
      toNat_rec h rfl rfl hA, Nat.reduceDiv, Bool.not_eq_eq_eq_not,
      Bool.not_true, Bool.not_false, decide_eq_true_eq, decide_eq_false_iff_not, and_true] at hc
    try
      exact err_post hm (base1 rfl hA.fixed _ _) (by heavy_decide) (by heavy_decide)
        (decodeOp_keccak_bad _ h0 hw11 (.inr (by omega)))
  -- The op.
  rw [decodeOp_keccak_good _ h0 hf (by omega)]
  have hb : (kWords.envAt k g s.data).regions[1]? = some (out m0, 48) := base1 rfl hA.fixed _ _
  have hv : ∀ j, (kWords.envAt k g s.data).vars j = g j := fun _ ↦ rfl
  have hx : ∀ i < 64, (bitByte (g 21) i).toNat = ((w m0 11).testBit i).toNat := fun i hi ↦ by
    rw [bitByte_toNat, h21, getLsbD_w hi]
  have hod := odd_byte (kWords.envAt k g s.data)
  obtain ⟨ho1, ho2⟩ := outVal_bytes (kWords.envAt k g s.data) h24 h25
  obtain ⟨hm1, hm2, hm3, hm4⟩ := modes_bytes (kWords.envAt k g s.data) hr h26 h27
  rw [hv] at hod ho1 ho2 hm1 hm2 hm3 hm4
  have hplace : f.place = placeB (pByte (g 21)) := by
    rw [h21, ← placeOf_eq hw11]
    exact congrArg (·.place) hfb
  have hl := fun o (h1 : o % 8 = 0) (h2 : o < 96) ↦ toNat_rec h rfl rfl hA (o := o) h1 h2
  refine ⟨tag_find hm hb (by decide) (by heavy_decide), ?_, ?_, ?_, ?_, ?_, ?_, fun c hc ↦ ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [byteAt_find hm hb (o := 1) (v := vOdd) (t := 0) (by decide) (by heavy_decide),
      byteOf_toNat, hod, hx 0 (by decide)]
    exact congrArg (fun b : Bool ↦ b.toNat) (congrArg (·.odd) hfb).symm
  · rw [byteAt_find hm hb (o := 2) (v := vOutVal) (t := 0) (by decide) (by heavy_decide),
      byteOf_toNat, ho1, hx 1 (by decide)]
    exact congrArg (fun b : Bool ↦ b.toNat) (congrArg (·.outOdd) hfb).symm
  · rw [byteAt_find hm hb (o := 3) (v := vOutVal) (t := 1) (by decide) (by heavy_decide),
      byteOf_toNat, ho2, hx 2 (by decide)]
    exact congrArg (fun b : Bool ↦ b.toNat) (congrArg (·.val) hfb).symm
  · rw [byteAt_find hm hb (o := 4) (v := vModes) (t := 0) (by decide) (by heavy_decide),
      byteOf_toNat, hm1, hx 3 (by decide)]
    exact congrArg (fun b : Bool ↦ b.toNat) (congrArg (·.state) hfb).symm
  · rw [byteAt_find hm hb (o := 5) (v := vModes) (t := 1) (by decide) (by heavy_decide),
      byteOf_toNat, hm2, hx 4 (by decide)]
    exact congrArg (fun b : Bool ↦ b.toNat) (congrArg (·.two) hfb).symm
  · rw [byteAt_find hm hb (o := 6) (v := vModes) (t := 2) (by decide) (by heavy_decide),
      byteOf_toNat, hm3, ← hplace]
  · rw [byteAt_find hm hb (o := 7) (v := vModes) (t := 3) (by decide) (by heavy_decide),
      byteOf_toNat]
    exact hm4 c (hplace ▸ hc)
  · rw [u32_find hm hb (o := 8) (v := .bin .or .W64 (.un .trunc .W32 (.load 2 8 8))
      (.bin .shl .W64 (.load 2 16 8) (.lit 32))) (s := 0) (by decide) (by heavy_decide)]
    simp only [Nat.mul_zero, Nat.pow_zero, Nat.div_one, eval_lohi_lo, hl 8 rfl (by decide),
      Nat.reduceDiv]
    show _ = w m0 1
    omega
  · rw [u32_find hm hb (o := 12) (v := .bin .or .W64 (.un .trunc .W32 (.load 2 8 8))
      (.bin .shl .W64 (.load 2 16 8) (.lit 32))) (s := 4) (by decide) (by heavy_decide)]
    simp only [Nat.reduceMul, eval_lohi_hi, hl 16 rfl (by decide), Nat.reduceDiv]
    show _ = w m0 2
    omega
  · rw [u32_find hm hb (o := 16) (v := .bin .add .W64 (.load 2 24 8)
      (.bin .shl .W64 (.load 2 32 8) (.lit 32))) (s := 0) (by decide) (by heavy_decide)]
    simp only [Nat.mul_zero, Nat.pow_zero, Nat.div_one, eval_add_lo, hl 24 rfl (by decide),
      Nat.reduceDiv]
    show _ = w m0 3
    omega
  · have h3 : ((Sym.load 2 24 8).eval (kWords.envAt k g s.data)).toNat < 2 ^ 32 := by
      rw [hl 24 rfl (by decide)]
      simp only [Nat.reduceDiv]
      omega
    rw [u32_find hm hb (o := 20) (v := .bin .add .W64 (.load 2 24 8)
      (.bin .shl .W64 (.load 2 32 8) (.lit 32))) (s := 4) (by decide) (by heavy_decide)]
    simp only [Nat.reduceMul, eval_add_hi _ _ _ h3, hl 32 rfl (by decide), Nat.reduceDiv]
    show _ = w m0 4
    omega
  · rw [u32_find hm hb (o := 24) (v := .bin .or .W64 (.bin .shl .W64 (.load 2 48 8) (.lit 32))
      (.load 2 40 8)) (s := 0) (by decide) (by heavy_decide)]
    simp only [Nat.mul_zero, Nat.pow_zero, Nat.div_one, eval_orhl_lo, hl 40 rfl (by decide),
      Nat.reduceDiv]
    omega
  · have h5 : ((Sym.load 2 40 8).eval (kWords.envAt k g s.data)).toNat < 2 ^ 32 := by
      rw [hl 40 rfl (by decide)]
      simp only [Nat.reduceDiv]
      omega
    rw [u32_find hm hb (o := 28) (v := .bin .or .W64 (.bin .shl .W64 (.load 2 48 8) (.lit 32))
      (.load 2 40 8)) (s := 4) (by decide) (by heavy_decide)]
    simp only [Nat.reduceMul, eval_orhl_hi _ _ _ h5, hl 48 rfl (by decide), Nat.reduceDiv]
    omega
  · rw [u32_find hm hb (o := 32) (v := .un .trunc .W32 (.load 2 56 8)) (s := 0) (by decide)
      (by heavy_decide)]
    simp only [Nat.mul_zero, Nat.pow_zero, Nat.div_one, toNat_trunc32, hl 56 rfl (by decide),
      Nat.reduceDiv]
    omega
  · rw [u32_find hm hb (o := 36) (v := .un .trunc .W32 (.load 2 64 8)) (s := 0) (by decide)
      (by heavy_decide)]
    simp only [Nat.mul_zero, Nat.pow_zero, Nat.div_one, toNat_trunc32, hl 64 rfl (by decide),
      Nat.reduceDiv]
    omega
  · rw [u32_find hm hb (o := 40) (v := .bin .add .W64 (.load 2 72 8)
      (.bin .shl .W64 (.load 2 80 8) (.lit 32))) (s := 0) (by decide) (by heavy_decide)]
    simp only [Nat.mul_zero, Nat.pow_zero, Nat.div_one, eval_add_lo, hl 72 rfl (by decide),
      Nat.reduceDiv]
    show _ = w m0 9
    omega
  · have h9 : ((Sym.load 2 72 8).eval (kWords.envAt k g s.data)).toNat < 2 ^ 32 := by
      rw [hl 72 rfl (by decide)]
      simp only [Nat.reduceDiv]
      omega
    rw [u32_find hm hb (o := 44) (v := .bin .add .W64 (.load 2 72 8)
      (.bin .shl .W64 (.load 2 80 8) (.lit 32))) (s := 4) (by decide) (by heavy_decide)]
    simp only [Nat.reduceMul, eval_add_hi _ _ _ h9, hl 80 rfl (by decide), Nat.reduceDiv]
    show _ = w m0 10
    omega

/-- **The `KECCAK` arm.** -/
theorem keccak_all (hp : Placed code k) (h : Pre k m0) (h0 : w m0 0 = 5)
    (hA : At2 k m0 frameSize NoOut NoH (arm 102) P g s) :
    Eventually (step1 Host.exe) (Final m0) s :=
  keccak_final hp h h0 (fun _ _ hB ↦ flags_final hp h h0 (fun _ _ hC ↦ words_final hp h h0 hC) hB) hA

end

end ProverX64V3Clmul.Shim.DecodeOp
