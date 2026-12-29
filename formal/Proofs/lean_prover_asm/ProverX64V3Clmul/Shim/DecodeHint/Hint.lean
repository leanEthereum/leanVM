module

public import ProverAsm.Model.End.Repr

/-!
# An `RHint`'s words before they are stored

`decode_hint` builds the hint in registers and stores them at `.LBB18_65`: the tag and the `u32`
fields at `0` to `20` (`Flds.tag`, `u4` to `u20`), the words at `24` and `32` (`w24`, `w32`).
`HintAt f d h`: the words `f` and the buffers in `d` hold the hint `h`, as `RHintAt` reads it;
`Stored d o f`: the 40 bytes at `o` hold the words `f`; `rhintAt_of_stored`: then `RHintAt d o h`.
`blkOf f`: the hint's block, `rhintBlocks` of the stored words.
-/

namespace ProverX64V3Clmul.Shim.DecodeHint

open NativeRustcX64 LeanVM LeanVM.Parameters LeanVM.Semantics ProverAsm.Model.End
open ProverAsm.Model.End.Repr
open ProverAsm.Model.Execute (RHint)
open ProverX64V3Clmul.Shim.DecodeOp (u32At u64At)

@[expose] public section

/-- The hint's words: the tag, five `u32` fields, two words. -/
structure Flds where
  tag : Nat
  u4 : Nat
  u8 : Nat
  u12 : Nat
  u16 : Nat
  u20 : Nat
  w24 : Nat
  w32 : Nat

/-- The word at `8` (`u8`, `u12`) and at `16` (`u16`, `u20`). -/
abbrev Flds.w8 (f : Flds) : Nat := f.u8 + f.u12 * 2 ^ 32
abbrev Flds.w16 (f : Flds) : Nat := f.u16 + f.u20 * 2 ^ 32

/-- A `BitsDest` as its two `u32`. -/
def DestF (k x : Nat) : LeanVM.Prover.Exec.BitsDest → Prop
  | .stack y => k = 0 ∧ x = y
  | .heap y => k = 1 ∧ x = y

/-- An `Option<u32>` as its two `u32`. -/
def OptF (k x : Nat) : Option Nat → Prop
  | none => k = 0
  | some c => k = 1 ∧ x = c

/-- A `Vec` of capacity `cap`, buffer `ptr` and length `len` holding `xs`, as `VecIn` reads it. -/
def VecF {α : Type} (d : DataMem) (size align : Nat) (elem : BitVec 64 → α → Prop) (cap ptr len : Nat)
    (xs : List α) : Prop :=
  len = xs.length ∧ VecBody d size align elem cap ptr xs

/-- **The words `f` and the buffers in `d` hold `h`.** -/
def HintAt (f : Flds) (d : DataMem) : RHint → Prop
  | .frameAddress off => f.tag = 0 ∧ f.u4 = off
  | .allocFrames ptr size stop si tail => f.tag = 1 ∧ f.u4 = ptr ∧ f.u8 = size ∧ f.u12 = stop ∧
      f.u16 = tail ∧ f.w24 = si.lane.toNat
  | .alloc ptr size => f.tag = 2 ∧ f.u4 = ptr ∧ f.u8 = size
  | .allocDyn ptr size => f.tag = 3 ∧ f.u4 = ptr ∧ f.u8 = size
  | .allocArm ptr sel sizes => f.tag = 4 ∧ f.u4 = ptr ∧ f.u8 = sel ∧
      VecF d 4 4 (fun e s ↦ u32At d e 0 = s) f.w16 f.w24 f.w32 sizes
  | .cellAddress ptr cell => f.tag = 5 ∧ f.u4 = ptr ∧ f.u8 = cell
  | .witnessStack name base len => f.tag = 6 ∧ f.u4 = base ∧ f.u8 = len ∧
      VecF d 1 1 (fun e b ↦ d.get? e = some b) f.w16 f.w24 f.w32 name.toUTF8.toList
  | .witnessHeap name ptr lo len => f.tag = 7 ∧ f.u4 = ptr ∧ f.u8 = lo ∧ f.u12 = len ∧
      VecF d 1 1 (fun e b ↦ d.get? e = some b) f.w16 f.w24 f.w32 name.toUTF8.toList
  | .log2Ceil bits dst nbits floor => f.tag = 8 ∧ f.u4 = dst ∧ f.u8 = nbits ∧ f.u12 = floor ∧
      DestF f.u16 f.u20 bits
  | .bitDecompose value bits nbits => f.tag = 9 ∧ f.u4 = value ∧ f.u8 = nbits ∧
      DestF f.u12 f.u16 bits
  | .bitDecomposeExp value bits nbits => f.tag = 10 ∧ f.u4 = value ∧ f.u8 = nbits ∧
      DestF f.u12 f.u16 bits
  | .digitDecomposeExp value dst nbits ndigits digitBits start startCell => f.tag = 11 ∧
      f.u4 = value ∧ f.u8 = nbits ∧ f.u12 = ndigits ∧ f.u16 = digitBits ∧ f.u20 = start ∧
      DestF (f.w24 % 2 ^ 32) (f.w24 / 2 ^ 32 % 2 ^ 32) dst ∧
      OptF (f.w32 % 2 ^ 32) (f.w32 / 2 ^ 32 % 2 ^ 32) startCell
  | .windowsExp value dest pos start width count => f.tag = 12 ∧ f.u4 = value ∧ f.u8 = pos ∧
      f.u12 = start ∧ f.u16 = width ∧ f.u20 = count ∧
      DestF (f.w24 % 2 ^ 32) (f.w24 / 2 ^ 32 % 2 ^ 32) dest
  | .fieldLimbs value base len => f.tag = 13 ∧ f.u4 = value ∧ f.u8 = base ∧ f.u12 = len
  | .inverse value dst => f.tag = 14 ∧ f.u4 = value ∧ f.u8 = dst
  | .print cell => f.tag = 15 ∧ f.u4 = cell ∧ f.w24 ≤ f.w8 ∧ f.w8 < 2 ^ 63 ∧ f.w16 ≠ 0 ∧
      Mapped d (BitVec.ofNat 64 f.w16) f.w24

/-- **The 40 bytes at `o` hold the words `f`.** -/
def Stored (d : DataMem) (o : BitVec 64) (f : Flds) : Prop :=
  Mapped d o 40 ∧ u32At d o 0 = f.tag ∧ u32At d o 4 = f.u4 ∧ u32At d o 8 = f.u8 ∧
    u32At d o 12 = f.u12 ∧ u32At d o 16 = f.u16 ∧ u32At d o 20 = f.u20 ∧
    u32At d o 24 = f.w24 % 2 ^ 32 ∧ u32At d o 28 = f.w24 / 2 ^ 32 % 2 ^ 32 ∧
    u32At d o 32 = f.w32 % 2 ^ 32 ∧ u32At d o 36 = f.w32 / 2 ^ 32 % 2 ^ 32 ∧
    u64At d o 8 = f.w8 ∧ u64At d o 16 = f.w16 ∧ u64At d o 24 = f.w24 ∧ u64At d o 32 = f.w32

/-- A range inside the 40 bytes at `o` is data memory. -/
theorem mapped_sub {d : DataMem} {o : BitVec 64} (h : Mapped d o 40) {k n : Nat} (hk : k + n ≤ 40) :
    Mapped d (o + BitVec.ofNat 64 k) n := fun i hi ↦ by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact h (k + i) (by omega)

theorem destF {d : DataMem} {o : BitVec 64} {k : Nat} {a b : Nat} (ha : u32At d o k = a)
    (hb : u32At d o (k + 4) = b) {x : LeanVM.Prover.Exec.BitsDest} (h : DestF a b x) :
    DestAt d o k x := by
  cases x <;> obtain ⟨h1, h2⟩ := h <;> exact ⟨ha.trans h1, hb.trans h2⟩

theorem optF {d : DataMem} {o : BitVec 64} {k : Nat} {a b : Nat} (ha : u32At d o k = a)
    (hb : u32At d o (k + 4) = b) {x : Option Nat} (h : OptF a b x) : OptAt d o k x := by
  cases x
  · exact ha.trans h
  · obtain ⟨h1, h2⟩ := h
    exact ⟨ha.trans h1, hb.trans h2⟩

theorem vecF {α : Type} {d : DataMem} {o : BitVec 64} (hm : Mapped d o 40) {size align : Nat}
    {elem : BitVec 64 → α → Prop} {f : Flds} (h16 : u64At d o 16 = f.w16) (h24 : u64At d o 24 = f.w24)
    (h32 : u64At d o 32 = f.w32) {xs : List α} (h : VecF d size align elem f.w16 f.w24 f.w32 xs) :
    VecIn d o 16 size align elem xs := by
  obtain ⟨hl, hb⟩ := h
  refine ⟨mapped_sub hm (by decide), h32.trans hl, ?_⟩
  rw [h16, show u64At d o (16 + 8) = f.w24 from h24]
  exact hb

/-- **Stored words hold the hint.** -/
theorem rhintAt_of_stored {d : DataMem} {o : BitVec 64} {f : Flds} {h : RHint}
    (hs : Stored d o f) (hh : HintAt f d h) : RHintAt d o h := by
  obtain ⟨hm, h0, h4, h8, h12, h16, h20, h24, h28, h32, h36, hw8, hw16, hw24, hw32⟩ := hs
  cases h with
  | frameAddress => obtain ⟨a, b⟩ := hh; exact ⟨h0.trans a, h4.trans b⟩
  | allocFrames => obtain ⟨a, b, c, e, g, i⟩ := hh
                   exact ⟨h0.trans a, h4.trans b, h8.trans c, h12.trans e, h16.trans g, hw24.trans i⟩
  | alloc => obtain ⟨a, b, c⟩ := hh; exact ⟨h0.trans a, h4.trans b, h8.trans c⟩
  | allocDyn => obtain ⟨a, b, c⟩ := hh; exact ⟨h0.trans a, h4.trans b, h8.trans c⟩
  | allocArm => obtain ⟨a, b, c, e⟩ := hh
                exact ⟨h0.trans a, h4.trans b, h8.trans c, vecF hm hw16 hw24 hw32 e⟩
  | cellAddress => obtain ⟨a, b, c⟩ := hh; exact ⟨h0.trans a, h4.trans b, h8.trans c⟩
  | witnessStack => obtain ⟨a, b, c, e⟩ := hh
                    exact ⟨h0.trans a, h4.trans b, h8.trans c, vecF hm hw16 hw24 hw32 e⟩
  | witnessHeap => obtain ⟨a, b, c, e, g⟩ := hh
                   exact ⟨h0.trans a, h4.trans b, h8.trans c, h12.trans e, vecF hm hw16 hw24 hw32 g⟩
  | log2Ceil => obtain ⟨a, b, c, e, g⟩ := hh
                exact ⟨h0.trans a, h4.trans b, h8.trans c, h12.trans e, destF h16 h20 g⟩
  | bitDecompose => obtain ⟨a, b, c, e⟩ := hh
                    exact ⟨h0.trans a, h4.trans b, h8.trans c, destF h12 h16 e⟩
  | bitDecomposeExp => obtain ⟨a, b, c, e⟩ := hh
                       exact ⟨h0.trans a, h4.trans b, h8.trans c, destF h12 h16 e⟩
  | digitDecomposeExp => obtain ⟨a, b, c, e, g, i, j, l⟩ := hh
                         exact ⟨h0.trans a, h4.trans b, h8.trans c, h12.trans e, h16.trans g,
                           h20.trans i, destF h24 h28 j, optF h32 h36 l⟩
  | windowsExp => obtain ⟨a, b, c, e, g, i, j⟩ := hh
                  exact ⟨h0.trans a, h4.trans b, h8.trans c, h12.trans e, h16.trans g, h20.trans i,
                    destF h24 h28 j⟩
  | fieldLimbs => obtain ⟨a, b, c, e⟩ := hh
                  exact ⟨h0.trans a, h4.trans b, h8.trans c, h12.trans e⟩
  | inverse => obtain ⟨a, b, c⟩ := hh; exact ⟨h0.trans a, h4.trans b, h8.trans c⟩
  | print => obtain ⟨a, b, c, e, g, i⟩ := hh
             refine ⟨h0.trans a, h4.trans b, mapped_sub hm (by decide), ?_, ?_, ?_, ?_⟩
             · rw [hw24, hw8]; exact c
             · rw [hw8]; exact e
             · rw [hw16]; exact g
             · rw [hw16, hw24]; exact i

/-- **The hint's block**: `rhintBlocks` of the stored words. -/
def blkOf (f : Flds) : List HeapBlock :=
  match f.tag with
  | 4 => vecBlock 4 f.w16 f.w24
  | 6 | 7 => vecBlock 1 f.w16 f.w24
  | 15 => vecBlock 1 f.w8 f.w16
  | _ => []

theorem rhintBlocks_of_stored {d : DataMem} {o : BitVec 64} {f : Flds} (hs : Stored d o f) :
    ProverAsm.Model.End.rhintBlocks d o = blkOf f := by
  obtain ⟨-, h0, -, -, -, -, -, -, -, -, -, hw8, hw16, hw24, -⟩ := hs
  have e0 : ProverAsm.Runtime.wordOf d o 4 = f.tag := by
    rw [← h0]; unfold u32At; rw [BitVec.add_zero]
  have e1 : fieldOf d o 1 = f.w8 := hw8
  have e2 : fieldOf d o 2 = f.w16 := hw16
  have e3 : fieldOf d o 3 = f.w24 := hw24
  unfold ProverAsm.Model.End.rhintBlocks blkOf
  rw [e0, e1, e2, e3]
  generalize f.tag = t
  by_cases h4 : t = 4
  · subst h4; rfl
  by_cases h6 : t = 6
  · subst h6; rfl
  by_cases h7 : t = 7
  · subst h7; rfl
  by_cases h15 : t = 15
  · subst h15; rfl
  split <;> first | omega | (split <;> first | omega | rfl)

/-! ## Memory that agrees on the hint's bytes -/

/-- Memory `d'` agrees with `d` on the `n` bytes from `a`. -/
def Agree (d d' : DataMem) (a : BitVec 64) (n : Nat) : Prop :=
  ∀ i < n, d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)

theorem Agree.mapped {d d' : DataMem} {a : BitVec 64} {n : Nat} (h : Agree d d' a n)
    (hm : Mapped d a n) : Mapped d' a n := fun i hi ↦ by rw [h i hi]; exact hm i hi

theorem Agree.word {d d' : DataMem} {a : BitVec 64} {n : Nat} (h : Agree d d' a n) :
    ProverAsm.Runtime.wordOf d' a n = ProverAsm.Runtime.wordOf d a n :=
  ProverAsm.Runtime.wordOf_congr fun i hi ↦ h i hi

theorem Agree.sub {d d' : DataMem} {a : BitVec 64} {n : Nat} (h : Agree d d' a n) {k m : Nat}
    (hk : k + m ≤ n) : Agree d d' (a + BitVec.ofNat 64 k) m := fun i hi ↦ by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact h (k + i) (by omega)

theorem Agree.u32 {d d' : DataMem} {a : BitVec 64} {n : Nat} (h : Agree d d' a n) {k : Nat}
    (hk : k + 4 ≤ n) : u32At d' a k = u32At d a k := (h.sub hk).word

theorem Agree.u64 {d d' : DataMem} {a : BitVec 64} {n : Nat} (h : Agree d d' a n) {k : Nat}
    (hk : k + 8 ≤ n) : u64At d' a k = u64At d a k := (h.sub hk).word

/-- **Stored words in memory that agrees on the 40 bytes.** -/
theorem Stored.congr {d d' : DataMem} {o : BitVec 64} {f : Flds} (hs : Stored d o f)
    (h : Agree d d' o 40) : Stored d' o f := by
  obtain ⟨hm, h0, h4, h8, h12, h16, h20, h24, h28, h32, h36, hw8, hw16, hw24, hw32⟩ := hs
  exact ⟨h.mapped hm, (h.u32 (by decide)).trans h0, (h.u32 (by decide)).trans h4,
    (h.u32 (by decide)).trans h8, (h.u32 (by decide)).trans h12, (h.u32 (by decide)).trans h16,
    (h.u32 (by decide)).trans h20, (h.u32 (by decide)).trans h24, (h.u32 (by decide)).trans h28,
    (h.u32 (by decide)).trans h32, (h.u32 (by decide)).trans h36, (h.u64 (by decide)).trans hw8,
    (h.u64 (by decide)).trans hw16, (h.u64 (by decide)).trans hw24, (h.u64 (by decide)).trans hw32⟩

/-- A `Vec`'s body in memory that agrees on its block. -/
theorem vecBody_congr {α : Type} {d d' : DataMem} {size align : Nat}
    {elem elem' : BitVec 64 → α → Prop} {cap ptr : Nat} {xs : List α}
    (h : VecBody d size align elem cap ptr xs)
    (hel : ∀ e x, Agree d d' e size → elem e x → elem' e x)
    (he : ∀ b ∈ vecBlock size cap ptr, Agree d d' b.1 b.2) :
    VecBody d' size align elem' cap ptr xs := by
  obtain ⟨hl, hc, hp, ha, hj⟩ := h
  refine ⟨hl, hc, hp, ha, fun j hj' ↦ ?_⟩
  have hcap : cap ≠ 0 := by omega
  have hb : Agree d d' (BitVec.ofNat 64 ptr) (size * cap) :=
    he (BitVec.ofNat 64 ptr, size * cap) (by simp only [vecBlock, hcap, ↓reduceIte, List.mem_singleton])
  have hag : Agree d d' (elemAddr ptr size j) size := by
    have := hb.sub (k := size * j) (m := size) (by
      have : j + 1 ≤ cap := by omega
      calc size * j + size = size * (j + 1) := by rw [Nat.mul_succ]
        _ ≤ size * cap := Nat.mul_le_mul_left _ this)
    exact this
  obtain ⟨hm, he'⟩ := hj j hj'
  exact ⟨hag.mapped hm, hel _ _ hag he'⟩

/-- **The hint in memory that agrees on its block.** -/
theorem HintAt.congr {f : Flds} {d d' : DataMem} {h : RHint} (hh : HintAt f d h)
    (he : ∀ b ∈ blkOf f, Agree d d' b.1 b.2) : HintAt f d' h := by
  have u32e : ∀ e x, Agree d d' e 4 → u32At d e 0 = x → u32At d' e 0 = x := fun e x ha hx ↦
    (ha.u32 (by decide)).trans hx
  have bytee : ∀ e (x : UInt8), Agree d d' e 1 → d.get? e = some x → d'.get? e = some x :=
    fun e x ha hx ↦ by
      have := ha 0 (by decide)
      rw [BitVec.add_zero] at this
      rw [this]; exact hx
  cases h with
  | allocArm => obtain ⟨a, b, c, hl, hv⟩ := hh
                refine ⟨a, b, c, hl, vecBody_congr hv u32e ?_⟩
                intro x hx; apply he; simp only [blkOf, a]; exact hx
  | witnessStack => obtain ⟨a, b, c, hl, hv⟩ := hh
                    refine ⟨a, b, c, hl, vecBody_congr hv bytee ?_⟩
                    intro x hx; apply he; simp only [blkOf, a]; exact hx
  | witnessHeap => obtain ⟨a, b, c, e, hl, hv⟩ := hh
                   refine ⟨a, b, c, e, hl, vecBody_congr hv bytee ?_⟩
                   intro x hx; apply he; simp only [blkOf, a]; exact hx
  | print => obtain ⟨a, b, c, e, g, hm⟩ := hh
             refine ⟨a, b, c, e, g, ?_⟩
             by_cases h0 : f.w8 = 0
             · intro i hi; omega
             · have hb : Agree d d' (BitVec.ofNat 64 f.w16) (1 * f.w8) :=
                 he (BitVec.ofNat 64 f.w16, 1 * f.w8) (by
                   simp only [blkOf, a, vecBlock, h0, ↓reduceIte, List.mem_singleton])
               have := (hb.sub (k := 0) (m := f.w24) (by omega)).mapped (by rw [BitVec.add_zero]; exact hm)
               rwa [BitVec.add_zero] at this
  | _ => exact hh

/-! ## Words from halves -/

private theorem wordOf_add'' (d : DataMem) (a : BitVec 64) (n m : Nat) :
    ProverAsm.Runtime.wordOf d a (n + m) = ProverAsm.Runtime.wordOf d a n +
      256 ^ n * ProverAsm.Runtime.wordOf d (a + BitVec.ofNat 64 n) m := by
  unfold ProverAsm.Runtime.wordOf
  rw [List.range_add, List.map_append, List.sum_append, List.map_map, ← List.sum_map_mul_left]
  congr 2
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply, BitVec.add_assoc, ← BitVec.ofNat_add, pow_add]
  ring

/-- **A word is its two halves.** -/
theorem u64_split (d : DataMem) (a : BitVec 64) (k : Nat) :
    u64At d a k = u32At d a k + u32At d a (k + 4) * 2 ^ 32 := by
  unfold u64At u32At
  rw [show (8 : Nat) = 4 + 4 from rfl, wordOf_add'', BitVec.add_assoc, ← BitVec.ofNat_add]
  ring

end

end ProverX64V3Clmul.Shim.DecodeHint
