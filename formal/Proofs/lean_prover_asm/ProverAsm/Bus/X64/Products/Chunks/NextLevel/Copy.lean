module

public import ProverAsm.Bus.X64.Products.Chunks.NextLevel.Call
public import ProverAsm.Bus.X64.Products.Chunks.NextLevel.Loop

/-!
# `next_level`'s trampoline: the stage's copy to the chunk (x86-64)

After `products_into` (`PiRet`), the trampoline copies the stage's `L = 24 n` bytes to the chunk
`D` as `Stream::copy` does: `memcpy` of the `h` bytes up to `D`'s next 64-byte boundary (`copy1`,
`wP`), the loop of streaming stores of the `B` bytes that follow (`copy_mid`, `wM`, `loop_spec`),
`memcpy` of the `t` bytes left (`copy_tail`, `wX`), then `sfence` and the next task or the claim's
end (`next_step`, `wN`). Each part's bytes are a copy (`Stage`), joined by `Copied.joinW`; memory
changes only in the chunk and `Wc` (the claim's stack below the frame, the return slot, the
frame's words at `16` and `24`).
-/

namespace ProverAsm.Bus.X64.Products.NextLevelTramp

open NativeRustcX64 NativeRustcX64.Sym LeanVM.Parameters ProverX64V3Clmul.Pool
open ProverX64V3Clmul.Bus.NextLevelClosure0Closure0
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64 ProverAsm.Model.Gkr
open ProverAsm.Bus.X64.Products.ChunksArith (add1_apply ult_ofNat)
open ProverAsm.Witness.X64.Lanes (Tpl Tpl.match_of Tpl.wf_of)
open ProverAsm.Witness.X64.Tramp (Copied Copied.joinW Copied.of_memcpy Copied.pre
  toNat_add_ofNat_of)
open ProverAsm.Bus.X64.Products.FoldScalarTramp (JF apart_of_bytes word_J scratchRet_iff scratch_iff
  load_word cmp_eq_ofNat)

@[expose] public section

/-- The bytes from `D` to its next 64-byte boundary. -/
def toB (D : BitVec 64) : Nat := (64 - D.toNat % 64) % 64

/-- The chunk's bytes `L`, the first `memcpy`'s `h`, the loop's `B`, the last `memcpy`'s. -/
def Lof (y : ChunksView) (t : Nat) : Nat := 24 * nOf y t
def hof (y : ChunksView) (t : Nat) : Nat := min (Lof y t) (toB (dOf y t))
def bof (y : ChunksView) (t : Nat) : Nat := (Lof y t - hof y t) - (Lof y t - hof y t) % 64
def tof (y : ChunksView) (t : Nat) : Nat := (Lof y t - hof y t) % 64

/-- The stage's address. -/
def sg (m : MachineData) : BitVec 64 := fb m + BitVec.ofNat 64 32

/-- What the copy writes besides the chunk: the claim's stack below the frame, the return slot,
the frame's words at `16` and `24`. -/
def Wc (m : MachineData) (S : Nat) (q : BitVec 64) : Prop :=
  (rspOf m).toNat - S ≤ q.toNat ∧ q.toNat < (fb m).toNat + 8 ∨
    (fb m).toNat + 16 ≤ q.toNat ∧ q.toNat < (fb m).toNat + 32

/-- The copy after its first `c` bytes, from the memory `d5` after `products_into`. -/
structure Stage (m : MachineData) (S : Nat) (y : ChunksView) (t c : Nat) (d5 : DataMem)
    (st : MachineData) : Prop where
  sp : rspOf st = fb m + BitVec.ofNat 64 8
  r12 : reg st .r12 = BitVec.ofNat 64 (Lof y t - hof y t)
  r13 : reg st .r13 = dOf y t
  r15 : reg st .r15 = BitVec.ofNat 64 (hof y t)
  rbp : reg st .rbp = sg m
  r14 : reg st .r14 = BitVec.ofNat 64 t
  rbx : reg st .rbx = y.w0
  cp : Copied d5 st.dmem (dOf y t) (sg m) c
  so : SameOutside d5 st.dmem (fun q ↦ InRange (dOf y t) c q ∨ Wc m S q)
  kept : Kept d5 st.dmem
  df : st.df = false

/-- At the copy's end (directive `31`): the next task in R14. -/
structure CopyEnd (m : MachineData) (S : Nat) (y : ChunksView) (t : Nat) (d5 : DataMem)
    (st : MachineData) : Prop where
  sp : rspOf st = fb m + BitVec.ofNat 64 8
  r14 : reg st .r14 = BitVec.ofNat 64 (t + 1)
  rbx : reg st .rbx = y.w0
  cp : Copied d5 st.dmem (dOf y t) (sg m) (Lof y t)
  so : SameOutside d5 st.dmem (fun q ↦ InRange (dOf y t) (Lof y t) q ∨ Wc m S q)
  kept : Kept d5 st.dmem
  df : st.df = false

end

public section

/-! ## Arithmetic -/

/-- Clearing the low 6 bits of a number below `2 ^ (6 + k)`. -/
theorem nat_and_mask {n k : Nat} (hn : n < 2 ^ (6 + k)) :
    n &&& 2 ^ 6 * (2 ^ k - 1) = n - n % 64 := by
  rw [show n - n % 64 = 2 ^ 6 * (n / 2 ^ 6) by
    have := Nat.div_add_mod n 64; rw [show (2 : Nat) ^ 6 = 64 from rfl]; omega]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_two_pow_mul, Nat.testBit_two_pow_mul, Nat.testBit_two_pow_sub_one,
    Nat.testBit_div_two_pow]
  by_cases h6 : 6 ≤ i
  · rw [Nat.sub_add_cancel h6]
    by_cases hk : i - 6 < k
    · simp [h6, hk]
    · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hn (Nat.pow_le_pow_right (by decide) (by omega)))]
      simp
  · simp [h6]

theorem and_m64 (x : BitVec 64) :
    (x &&& BitVec.ofNat 64 18446744073709551552).toNat = x.toNat - x.toNat % 64 := by
  rw [BitVec.toNat_and, show (BitVec.ofNat 64 18446744073709551552).toNat = 2 ^ 6 * (2 ^ 58 - 1) from rfl]
  exact nat_and_mask x.isLt

theorem or_add {B h : Nat} (hB : B % 64 = 0) (hBl : B < 2 ^ 64) (hh : h < 64) :
    BitVec.ofNat 64 B ||| BitVec.ofNat 64 h = BitVec.ofNat 64 (h + B) := by
  apply BitVec.eq_of_toNat_eq
  have hB' : B = 2 ^ 6 * (B / 2 ^ 6) := by
    have := Nat.div_add_mod B 64; rw [show (2 : Nat) ^ 6 = 64 from rfl]; omega
  rw [BitVec.toNat_or, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hBl, Nat.mod_eq_of_lt (show h < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show h + B < 2 ^ 64 by omega), hB',
    ← Nat.two_pow_add_eq_or_of_lt (show h < 2 ^ 6 by simpa using hh)]
  omega

theorem and56 {x : Nat} (hx : x < 2 ^ 32) (h8 : x % 8 = 0) :
    BinOp.apply .and .W32 (BitVec.ofNat 64 x) (BitVec.ofNat 64 56) = BitVec.ofNat 64 (x % 64) := by
  have hk : x &&& 56 = x % 64 := by
    have e : x &&& 56 = (x % 64) &&& 56 := by
      conv_lhs => rw [show (56 : Nat) = 63 &&& 56 from rfl]
      rw [← Nat.and_assoc, show (63 : Nat) = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    have hr : x % 64 < 64 := Nat.mod_lt _ (by decide)
    have hr8 : x % 64 % 8 = 0 := by omega
    rw [e]
    generalize x % 64 = r at hr hr8
    revert r
    decide
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, low, ext, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_and,
    BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show x < 2 ^ 64 by omega), Nat.mod_eq_of_lt hx,
    show 56 % 2 ^ 64 % 2 ^ 32 = 56 from rfl, hk]

theorem l24_apply (n : Nat) :
    BinOp.apply .add .W64 (BinOp.apply .shl .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 3))
      (BinOp.apply .mul .W64 (BinOp.apply .shl .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 3))
        (BitVec.ofNat 64 2)) = BitVec.ofNat 64 (24 * n) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [show shiftCount .W64 (BitVec.ofNat 64 3) = 3 from rfl]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat,
    Nat.shiftLeft_eq, Width.bits]
  omega

theorem toB_apply {D : BitVec 64} (h8 : D.toNat % 8 = 0) :
    BinOp.apply .sub .W64 (BinOp.apply .and .W64 (BinOp.apply .add .W64 D (BitVec.ofNat 64 56))
      (BitVec.ofNat 64 18446744073709551552)) D = BitVec.ofNat 64 (toB D) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, and_m64]
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Width.bits]
  have := D.isLt
  unfold toB
  omega

theorem min_apply {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (if CmpOp.apply .ult .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = true then BitVec.ofNat 64 a
      else BitVec.ofNat 64 b) = BitVec.ofNat 64 (min a b) := by
  rw [ult_ofNat ha hb]
  by_cases h : a < b
  · rw [Nat.min_eq_left (by omega)]; simp [h]
  · rw [Nat.min_eq_right (by omega)]; simp [h]

theorem sub_apply {a b : Nat} (ha : a < 2 ^ 64) (hb : b ≤ a) :
    BinOp.apply .sub .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = BitVec.ofNat 64 (a - b) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, Width.bits]
  omega

theorem copy_parts (y : ChunksView) (t : Nat) :
    hof y t + bof y t + tof y t = Lof y t ∧ hof y t ≤ Lof y t := by
  have hle : hof y t ≤ Lof y t := Nat.min_le_left _ _
  refine ⟨?_, hle⟩
  unfold bof tof
  have := Nat.mod_le (Lof y t - hof y t) 64
  omega

/-- A walk's writes in the frame region, by offsets. -/
theorem within_fb [Kraken.Labels] {env : Env} {fbv : BitVec 64} {n : Nat}
    (hr : env.regions[0]? = some (fbv, n)) {lim : List (Nat × Nat × Nat)} (hl : ∀ q ∈ lim, q.1 = 0)
    {a : BitVec 64}
    (h : ∃ q ∈ lim, ∃ b sz, env.regions[q.1]? = some (b, sz) ∧ b.toNat + q.2.1 ≤ a.toNat ∧
      a.toNat < b.toNat + q.2.2) :
    ∃ q ∈ lim, fbv.toNat + q.2.1 ≤ a.toNat ∧ a.toNat < fbv.toNat + q.2.2 := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  rw [hl q hq, hr, Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, -⟩ := hb
  exact ⟨q, hq, h1, h2⟩

theorem byteOf_word {d : DataMem} {a : BitVec 64} {x : BitVec 64} (h : WordAt d a 8 x.toNat) {i : Nat}
    (hi : i < 8) : d.get? (a + BitVec.ofNat 64 i) = some (Sym.byteOf x i) := by
  rw [h.get? hi, Sym.byteOf, Nat.pow_mul]

/-! ## The claim's facts at task `t` -/

section
variable [Kraken.Labels] {rt : Runtime} {σ : RtState} {T : Nat} {tbs : Nat → BitVec 64} {dtp : Nat}
  {lines : Nat → BitVec 64 × Nat} {S Spi Sm : Nat} {y : ChunksView} {a h cp : BitVec 64}
  {cur : List E} {inputs : BitVec 64 → Prop} {cl : Claim} {m : MachineData}

/-- The chunk's bytes are the destination's. -/
theorem Hyp.chunk_dst (hx : Hyp rt σ T tbs dtp lines S Spi Sm y a h cp cur inputs cl m) {t : Nat}
    {q : BitVec 64} (hq : InRange (dOf y t) (Lof y t) q) : y.Dst q :=
  ChunksView.chunkAt_dst ((ChunksView.inRange_chunk_iff hx.inv.2.2.1).mp hq)

/-- `Wc`'s bytes are the claim's stack and the return address. -/
theorem Hyp.wc_ret (hx : Hyp rt σ T tbs dtp lines S Spi Sm y a h cp cur inputs cl m) {q : BitVec 64}
    (hq : Wc m S q) : scratchRet m S q := by
  have := hx.fb_toNat; have := hx.st.1; have := hx.S12376
  rw [scratchRet_iff hx.st]; unfold Wc at hq; omega

theorem Hyp.wc_scratch (hx : Hyp rt σ T tbs dtp lines S Spi Sm y a h cp cur inputs cl m)
    {q : BitVec 64} (hq : Wc m S q) : scratch m S q := by
  have := hx.fb_toNat; have := hx.st.1; have := hx.S12376
  rw [scratch_iff hx.st]; unfold Wc at hq; omega

theorem Hyp.low_scratch (hx : Hyp rt σ T tbs dtp lines S Spi Sm y a h cp cur inputs cl m)
    {q : BitVec 64} (hq : Low m S q) : scratch m S q := by
  have := hx.fb_toNat; have := hx.st.1; have := hx.S12376
  rw [scratch_iff hx.st]; unfold Low at hq; omega

/-- The chunk's numbers. -/
structure Nums (S Sm : Nat) (m : MachineData) (y : ChunksView) (t : Nat) : Prop where
  dN : (dOf y t).toNat + Lof y t < 2 ^ 64
  d8 : (dOf y t).toNat % 8 = 0
  L0 : 0 < Lof y t
  L1 : Lof y t ≤ 12288
  fN : (fb m).toNat = (rspOf m).toNat - 12368
  rS : S ≤ (rspOf m).toNat
  rN : (rspOf m).toNat + 8 ≤ 2 ^ 64
  hS : Sm + 12376 ≤ S
  cf : (dOf y t).toNat + Lof y t ≤ (rspOf m).toNat - S ∨ (rspOf m).toNat + 8 ≤ (dOf y t).toNat

theorem Hyp.copyNums (hx : Hyp rt σ T tbs dtp lines S Spi Sm y a h cp cur inputs cl m) {t : Nat}
    (ht : t < cl.stop) : Nums S Sm m y t := by
  obtain ⟨hn0, hn512, hnl, hc1, -, -⟩ := hx.nums ht
  have hnw := hx.inv.2.2.1
  have hd8 := hx.dst8
  have hD : (dOf y t).toNat = y.dst.toNat + 24 * (512 * t) := by
    unfold dOf; rw [hc1, toNat_add_ofNat _ _ (by omega)]
  have hL : 0 < Lof y t := by unfold Lof; omega
  have hb0 := hx.chunk_dst (t := t) (q := dOf y t) (by
    unfold InRange; rw [BitVec.sub_self]; simpa using hL)
  have hcf := (scratchRet_iff hx.st).not.mp fun h ↦ hx.J _ h (.inl (.inl hb0))
  -- the return address is no chunk byte, so the chunk lies below the claim's stack or above it
  have hDL : (dOf y t).toNat + Lof y t ≤ 2 ^ 64 := by unfold Lof; rw [hD]; omega
  have hmid : ¬ ((dOf y t).toNat ≤ (rspOf m).toNat ∧ (rspOf m).toNat < (dOf y t).toNat + Lof y t) :=
    fun hh ↦ hx.J _ ((scratchRet_iff hx.st).mpr (by have := hx.st.1; omega))
      (.inl (.inl (hx.chunk_dst ((inRange_iff hDL).mpr hh))))
  -- the last byte too
  have hlast : InRange (dOf y t) (Lof y t) (dOf y t + BitVec.ofNat 64 (Lof y t - 1)) :=
    FoldScalarTramp.inRange_add_nw (x := dOf y t) (n := Lof y t) (by unfold NoWrap Lof; rw [hD]; omega)
      (by omega)
  have hcf' := (scratchRet_iff hx.st).not.mp fun h ↦ hx.J _ h (.inl (.inl (hx.chunk_dst hlast)))
  rw [toNat_add_ofNat (dOf y t) (Lof y t - 1) (by rw [hD]; unfold Lof at hL ⊢; omega)] at hcf'
  have := hx.st.1; have := hx.st.2.1; have := hx.hSm
  refine ⟨by unfold Lof; omega, by rw [hD]; omega, hL, by unfold Lof; omega, hx.fb_toNat,
    hx.st.1, hx.st.2.1, hx.hSm, by omega⟩

/-- **`memcpy`'s GOT slot is apart from the frame.** -/
theorem Hyp.got_apart (hx : Hyp rt σ T tbs dtp lines S Spi Sm y a h cp cur inputs cl m) :
    Apart (fb m) 12376 (gotAddr "memcpy") 8 := by
  have hmem : "memcpy" ∈ runtimeSyms := by simp [runtimeSyms]
  have hnw := (hx.rtat.2.2.1 _ hmem).2.1
  refine Or.symm (apart_of_bytes hnw hx.fb_nw (by decide) (by decide) fun i hi hin ↦ ?_)
  have hfn := hx.fb_nw
  unfold NoWrap at hfn
  rw [ProverX64V3Clmul.Runtime.inRange_iff hfn] at hin
  exact (hx.offrt _ (.inr (hx.fr_scratchRet hin.1 hin.2))).2.1 _ hmem i hi
    (by simp [InRange])

/-- **`memcpy`'s GOT slot holds `memcpy`** in a memory that is the entry's off the claim's stack
and the destination. -/
theorem Hyp.got_word (hx : Hyp rt σ T tbs dtp lines S Spi Sm y a h cp cur inputs cl m)
    {d : DataMem} (hd : ∀ q, ¬ scratch m S q → ¬ y.Dst q → d.get? q = m.dmem.get? q) :
    WordAt d (gotAddr "memcpy") 8 (Kraken.label! "memcpy").toBitVec.toNat := by
  have hmem : "memcpy" ∈ runtimeSyms := by simp [runtimeSyms]
  refine (hx.rtat.2.2.1 _ hmem).1.of_agree fun i hi ↦ hd _ (fun hs ↦ ?_) (fun hD ↦ ?_)
  · exact (hx.offrt (gotAddr "memcpy" + BitVec.ofNat 64 i)
      (.inr (by unfold scratchRet; unfold scratch at hs; unfold InRange at hs ⊢; omega))).2.1
      _ hmem i hi (inRange_self1 _)
  · exact (hx.offrt (gotAddr "memcpy" + BitVec.ofNat 64 i) (.inl (.inl (.inl hD)))).2.1 _ hmem i hi
      (inRange_self1 _)

theorem Hyp.got_nw (hx : Hyp rt σ T tbs dtp lines S Spi Sm y a h cp cur inputs cl m) :
    NoWrap (gotAddr "memcpy") 8 :=
  (hx.rtat.2.2.1 _ (by simp [runtimeSyms])).2.1

/-- A chunk byte is no byte of `Wc`. -/
theorem Hyp.chunk_wc (hx : Hyp rt σ T tbs dtp lines S Spi Sm y a h cp cur inputs cl m) {t : Nat}
    {q : BitVec 64} (hq : InRange (dOf y t) (Lof y t) q) : ¬ Wc m S q := fun hw ↦
  hx.J q (hx.wc_ret hw) (.inl (.inl (hx.chunk_dst hq)))

end

/-! ## The environments -/

section
variable [Kraken.Labels]

/-- A pointer into the frame, region `0`. -/
theorem ptr0_eval {t : Tpl} {d : MachineData} {rs : List (BitVec 64 × Nat)} {vars : Nat → BitVec 64}
    {ret : BitVec 64} {fbv : BitVec 64} {n : Nat} (o : Nat) :
    (Sym.ptr 0 (o : Int)).eval (t.env d ((fbv, n) :: rs) vars ret) = fbv + BitVec.ofNat 64 o := by
  show fbv + BitVec.ofInt 64 (o : Int) = _
  rw [ofInt_lit]

theorem got_alias {t : Tpl} {d : MachineData} {rs : List (BitVec 64 × Nat)} {vars : Nat → BitVec 64}
    {ret : BitVec 64} {fbv : BitVec 64} :
    (Sym.label nlGot).eval (t.env d ((fbv, 12376) :: (gotAddr "memcpy", 8) :: rs) vars ret) =
      (t.env d ((fbv, 12376) :: (gotAddr "memcpy", 8) :: rs) vars ret).base 1 + BitVec.ofInt 64 0 := by
  show (Kraken.Labels.label! (gotLabel "memcpy")).toBitVec = gotAddr "memcpy" + 0#64
  rw [BitVec.add_zero]; rfl

theorem got_known {t : Tpl} {d : MachineData} {rs : List (BitVec 64 × Nat)} {vars : Nat → BitVec 64}
    {ret : BitVec 64} {fbv : BitVec 64}
    (hw : WordAt d.dmem (gotAddr "memcpy") 8 (Kraken.label! "memcpy").toBitVec.toNat) {i : Nat}
    (hi : i < 8) :
    d.dmem.get? ((t.env d ((fbv, 12376) :: (gotAddr "memcpy", 8) :: rs) vars ret).base 1 +
      BitVec.ofNat 64 (0 + i)) =
      some (Sym.byteOf ((Sym.label "memcpy").eval (t.env d ((fbv, 12376) :: (gotAddr "memcpy", 8) :: rs) vars ret)) i) := by
  rw [Nat.zero_add]
  exact byteOf_word hw hi

end

/-! ## The copy's parts -/

theorem and_mask_apply {x : Nat} (hx : x < 2 ^ 64) :
    BinOp.apply .and .W64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 18446744073709551552) =
      BitVec.ofNat 64 (x - x % 64) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  apply BitVec.eq_of_toNat_eq
  rw [and_m64]
  simp only [BitVec.toNat_ofNat, Width.bits]
  omega

section
variable {S Sm : Nat} {m : MachineData} {y : ChunksView} {t : Nat}

/-- **The first `memcpy`'s bytes**: at most the chunk's, below `64`, whole words; all the bytes to
the chunk's boundary when the loop runs. -/
theorem Nums.hofs (N : Nums S Sm m y t) :
    hof y t ≤ Lof y t ∧ hof y t < 64 ∧ hof y t % 8 = 0 ∧ (0 < bof y t → hof y t = toB (dOf y t)) := by
  have hd := N.d8
  have hL : Lof y t % 8 = 0 := by unfold Lof; omega
  unfold bof hof toB
  rcases Nat.le_total (Lof y t) ((64 - (dOf y t).toNat % 64) % 64) with h1 | h1
  · rw [Nat.min_eq_left h1]
    exact ⟨le_rfl, by omega, hL, fun h ↦ by omega⟩
  · rw [Nat.min_eq_right h1]
    exact ⟨h1, by omega, by omega, fun _ ↦ rfl⟩

theorem Nums.di (N : Nums S Sm m y t) {i : Nat} (hi : i ≤ Lof y t) :
    (dOf y t + BitVec.ofNat 64 i).toNat = (dOf y t).toNat + i :=
  toNat_add_ofNat _ _ (by have := N.dN; omega)

theorem Nums.si (N : Nums S Sm m y t) {i : Nat} (hi : i ≤ 12288) :
    (sg m + BitVec.ofNat 64 i).toNat = (fb m).toNat + 32 + i := by
  have := N.fN; have := N.rN; have := N.rS; have := N.hS
  unfold sg
  rw [add_ofNat_add, toNat_add_ofNat _ _ (by omega)]
  omega

/-- No chunk byte is one of `Wc`. -/
theorem Nums.wc_d (N : Nums S Sm m y t) {i : Nat} (hi : i < Lof y t) :
    ¬ Wc m S (dOf y t + BitVec.ofNat 64 i) := by
  have := N.fN; have := N.rN; have := N.rS; have := N.hS; have := N.cf
  unfold Wc
  rw [N.di hi.le]
  omega

/-- No stage byte is one of `Wc`. -/
theorem Nums.wc_s (N : Nums S Sm m y t) {i : Nat} (hi : i < Lof y t) :
    ¬ Wc m S (sg m + BitVec.ofNat 64 i) := by
  have := N.L1
  unfold Wc
  rw [N.si (by omega)]
  omega

/-- **The copy's next part**: `c` bytes copied from the stage in `d5`, then `b` more from memory
the first part did not write, are `c + b` bytes copied. -/
theorem Nums.join (N : Nums S Sm m y t) {d5 d1 d2 : DataMem} {c b : Nat} (hcb : c + b ≤ Lof y t)
    (h1 : Copied d5 d1 (dOf y t) (sg m) c)
    (s1 : SameOutside d5 d1 (fun q ↦ InRange (dOf y t) c q ∨ Wc m S q))
    (h2 : Copied d1 d2 (dOf y t + BitVec.ofNat 64 c) (sg m + BitVec.ofNat 64 c) b)
    (s2 : SameOutside d1 d2 (fun q ↦ InRange (dOf y t + BitVec.ofNat 64 c) b q ∨ Wc m S q)) :
    Copied d5 d2 (dOf y t) (sg m) (c + b) ∧
      SameOutside d5 d2 (fun q ↦ InRange (dOf y t) (c + b) q ∨ Wc m S q) := by
  have := N.fN; have := N.rN; have := N.rS; have := N.hS; have := N.cf; have := N.L1; have := N.dN
  have hs0 := N.si (i := 0) (by omega)
  rw [BitVec.add_zero] at hs0
  refine Copied.joinW h1 s1 h2 s2 (by unfold NoWrap; omega) (by unfold NoWrap; omega)
    (by unfold Apart; omega) fun i hi ↦ ⟨N.wc_d (by omega), N.wc_s (by omega)⟩

end

section
variable [Kraken.Labels] {rt : Runtime} {σ : RtState} {T : Nat} {tbs : Nat → BitVec 64} {dtp : Nat}
  {lines : Nat → BitVec 64 × Nat} {S Spi Sm : Nat} {y : ChunksView} {a h cp : BitVec 64}
  {cur : List E} {inputs : BitVec 64 → Prop} {cl : Claim} {m : MachineData}

/-- The chunk's bytes from its offset `c`, mapped. -/
theorem Hyp.chunk_mapped (hx : Hyp rt σ T tbs dtp lines S Spi Sm y a h cp cur inputs cl m) {t : Nat}
    (ht : t < cl.stop) {d : DataMem} (hk : Kept m.dmem d) {c n : Nat} (hcn : c + n ≤ Lof y t) :
    Mapped d (dOf y t + BitVec.ofNat 64 c) n := by
  obtain ⟨-, -, hnl, hc1, -, -⟩ := hx.nums ht
  unfold nOf at hnl
  unfold Lof nOf at hcn
  show Mapped d (y.dst + BitVec.ofNat 64 (24 * (y.chunk t).1) + BitVec.ofNat 64 c) n
  rw [add_ofNat_add]
  exact (hx.inv.2.1.shift (by rw [hc1]; omega)).of_kept hk

/-- The stage's bytes from its offset `c`, mapped. -/
theorem Hyp.stage_mapped (hx : Hyp rt σ T tbs dtp lines S Spi Sm y a h cp cur inputs cl m)
    {d : DataMem} (hk : Kept m.dmem d) {c n : Nat} (hcn : c + n ≤ 12288) :
    Mapped d (sg m + BitVec.ofNat 64 c) n := by
  unfold sg
  rw [add_ofNat_add]
  exact (hx.fb_mapped.shift (by omega)).of_kept hk

/-- **A frame word that neither `products_into` nor the copy writes**: `stop` at `8`, the saved
registers from `12320`. -/
theorem Hyp.frame_keep (hx : Hyp rt σ T tbs dtp lines S Spi Sm y a h cp cur inputs cl m) {t : Nat}
    {d0 d : DataMem}
    (hs : SameOutside d0 d (fun q ↦ (Low m S q ∨ InRange (dOf y t) (24 * nOf y t) q) ∨
      (InRange (dOf y t) (Lof y t) q ∨ Wc m S q)))
    {o v : Nat} (ho : 8 ≤ o ∧ o + 8 ≤ 16 ∨ 12320 ≤ o ∧ o + 8 ≤ 12368)
    (hw : WordAt d0 (fb m + BitVec.ofNat 64 o) 8 v) : WordAt d (fb m + BitVec.ofNat 64 o) 8 v := by
  have hfn := hx.fb_toNat
  have := hx.st.1; have := hx.st.2.1; have := hx.S12376
  refine hw.of_agree fun i hi ↦ hs _ fun hq ↦ ?_
  have e : (fb m + BitVec.ofNat 64 o + BitVec.ofNat 64 i).toNat = (fb m).toNat + o + i := by
    rw [add_ofNat_add, toNat_add_ofNat _ _ (by omega)]; omega
  have hsr : scratchRet m S (fb m + BitVec.ofNat 64 o + BitVec.ofNat 64 i) :=
    hx.fr_scratchRet (by rw [e]; omega) (by rw [e]; omega)
  rcases hq with (hL | hc) | (hc | hW)
  · unfold Low at hL; rw [e] at hL; omega
  · exact hx.J _ hsr (.inl (.inl (hx.chunk_dst hc)))
  · exact hx.J _ hsr (.inl (.inl (hx.chunk_dst hc)))
  · unfold Wc at hW; rw [e] at hW; omega

end

end

end ProverAsm.Bus.X64.Products.NextLevelTramp
