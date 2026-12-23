module

public import ProverX64V3Clmul.BitFold.Contract
public import ProverX64V3Clmul.BitFold.Cuts

/-!
# `BitFold::new`, x86v3clmul: the call and its entry facts

A call of `BitFold::new` (`Call`): the runtime, the callees' stack `S`, the runtime's state, the
weights, the entry state. Its outer memory `Out` is the runtime's and the `S` bytes below the frame
that the callees use; `Heapish` the bytes an allocator may hand out. `Entry` is `NewPre` by name, and
the regions the function touches are clean (`Clean`): not wrapping, data memory, none of their bytes
outer memory.
-/

namespace ProverX64V3Clmul.BitFold

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Mle
open ProverAsm.Statement.Commit (off UsizeAt)
open LeanVM.Parameters

@[expose] public section

/-- A call of `BitFold::new`. -/
structure Call where
  rt : Runtime
  S : Nat
  σ : RtState
  ws : List E
  m0 : MachineData

namespace Call

/-- The call's stack. -/
abbrev n (c : Call) : Nat := newStack c.S

/-- The result's address. -/
abbrev out (c : Call) : BitVec 64 := reg c.m0 .rdi

/-- The weights' address. -/
abbrev w (c : Call) : BitVec 64 := reg c.m0 .rsi

/-- The frame's base, `frameSize` below the entry's RSP. -/
abbrev base (c : Call) : BitVec 64 := rspOf c.m0 - BitVec.ofNat 64 frameSize

/-- The weights' count. -/
abbrev len (c : Call) : Nat := c.ws.length

/-- Bytes per row. -/
abbrev nc (c : Call) : Nat := c.len / 8

/-- The model's result. -/
abbrev bf (c : Call) : BitFoldM := bitFoldNew c.ws.toArray

end Call

/-- The function's outer memory: the runtime's, and the `S` bytes below the frame its callees use. -/
def Out (c : Call) (a : BitVec 64) : Prop :=
  c.σ.own a ∨ InRange (rspOf c.m0 - BitVec.ofNat 64 c.n) c.S a

/-- The bytes an allocator may hand out: the runtime's, or not data memory at the entry. -/
def Heapish (c : Call) (a : BitVec 64) : Prop := c.σ.own a ∨ Unm c.m0 a

/-- A region the function may touch, as it was at the entry: not wrapping, data memory, none of its
bytes outer memory. -/
def Clean (c : Call) (b : BitVec 64) (n : Nat) : Prop :=
  NoWrap b n ∧ Mapped c.m0.dmem b n ∧ ∀ i < n, ¬Out c (b + BitVec.ofNat 64 i)

/-- **The entry's facts**, from `NewPre`, by name. -/
structure Entry [Kraken.Labels] (c : Call) : Prop where
  stack : StackOk c.m0 c.n
  inv : c.rt.Inv c.σ c.m0.dmem
  liveApart : LiveApart c.σ c.m0.dmem
  scr : ∀ p, scratchRet c.m0 c.n p → ¬c.σ.own p
  got : GotSlots c.σ c.m0.dmem
  gotOff : GotOffStack c.m0 c.n
  df : c.m0.df = false
  align : (rspOf c.m0).toNat % 16 = 8
  rdx : (reg c.m0 .rdx).toNat = c.len
  wbytes : BytesAt c.m0.dmem c.w (c.ws.flatMap E.toBytes)
  woff : OffStack c.σ c.m0 c.n c.w (24 * c.len)
  outMap : Mapped c.m0.dmem c.out outBytes
  outOff : OffStack c.σ c.m0 c.n c.out outBytes
  outGot : GotApart c.out outBytes
  outW : Apart c.out outBytes c.w (24 * c.len)

theorem Entry.of [Kraken.Labels] {c : Call} (h : NewPre c.rt c.S c.σ c.ws c.m0) : Entry c :=
  let ⟨⟨hs, hi, hl, hscr, hgot, hgo⟩, hdf, hal, hrdx, hwb, hwo, hom, hoo, hog, how⟩ := h
  ⟨hs, hi, hl, hscr, hgot, hgo, hdf, hal, hrdx, hwb, hwo, hom, hoo, hog, how⟩

/-! ## Ranges -/

theorem Apart.symm' {a b : BitVec 64} {n m : Nat} (h : Apart a n b m) : Apart b m a n := by
  unfold Apart at *
  omega

/-- The byte at offset `j < n` of `n` bytes is one of them. -/
theorem inRange_of_lt (b : BitVec 64) {j n : Nat} (h : j < n) : InRange b n (b + BitVec.ofNat 64 j) := by
  show (b + BitVec.ofNat 64 j - b).toNat < n
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) h

/-- **Apart by ownership**: bytes the allocator may hand out are none of a clean region's. -/
theorem apart_of_heapish {c : Call} {b b2 : BitVec 64} {n n2 : Nat} (hn : 0 < n) (hn2 : 0 < n2)
    (h : ∀ i < n, Heapish c (b + BitVec.ofNat 64 i)) (hc : Clean c b2 n2) : Apart b n b2 n2 := by
  refine Classical.byContradiction fun hap => ?_
  obtain ⟨a, ⟨h1, h2⟩, h3, h4⟩ := common_of_not_apart hn hn2 hap
  obtain ⟨i, hi, rfl⟩ := addr_of_range h1 h2
  obtain ⟨j, hj, hj'⟩ := addr_of_range h3 h4
  rcases h i hi with h | h
  · exact hc.2.2 j hj (by rw [← hj']; exact .inl h)
  · have h' : c.m0.dmem.get? (b + BitVec.ofNat 64 i) = none := Option.isNone_iff_eq_none.mp h
    have := hc.2.1 j hj
    rw [← hj', h'] at this
    exact absurd this (by decide)

/-- A sub-range of a clean region is clean. -/
theorem Clean.sub {c : Call} {b : BitVec 64} {n o n' : Nat} (h : Clean c b n) (ho : o + n' ≤ n)
    (hn' : 0 < n') :
    Clean c (b + BitVec.ofNat 64 o) n' := by
  obtain ⟨hnw, hmap, hout⟩ := h
  unfold NoWrap at hnw
  refine ⟨by unfold NoWrap; rw [toNat_add_ofNat _ _ (by omega)]; omega, fun i hi => ?_,
    fun i hi => ?_⟩
  · rw [addr_add]; exact hmap _ (by omega)
  · rw [addr_add]; exact hout _ (by omega)

theorem frameSize_eq : frameSize = 6560 := rfl

namespace Entry

variable [Kraken.Labels] {c : Call} (he : Entry c)
include he

theorem rsp_toNat : c.n ≤ (rspOf c.m0).toNat ∧ (rspOf c.m0).toNat + 8 ≤ 2 ^ 64 ∧
    (rspOf c.m0 - BitVec.ofNat 64 c.n).toNat = (rspOf c.m0).toNat - c.n ∧
    c.base.toNat = (rspOf c.m0).toNat - frameSize := by
  have h1 := he.stack.1
  have h2 := he.stack.2.1
  have hn : frameSize ≤ c.n := by simp only [Call.n, newStack, newFrame, frameSize_eq]; omega
  have := (rspOf c.m0).isLt
  refine ⟨h1, h2, ?_, ?_⟩ <;> simp only [Call.base, BitVec.toNat_sub, BitVec.toNat_ofNat] <;> omega

/-- The frame is clean: the stack below RSP and the return address, none of the runtime's, above
the callees' stack. -/
theorem frame_clean : Clean c c.base (frameSize + 8) := by
  obtain ⟨h1, h2, h3, h4⟩ := he.rsp_toNat
  have hF := frameSize_eq
  have hn : frameSize ≤ c.n := by simp only [Call.n, newStack, newFrame, frameSize_eq]; omega
  have hb : c.base = rspOf c.m0 - BitVec.ofNat 64 c.n + BitVec.ofNat 64 (c.n - frameSize) := by
    apply BitVec.eq_of_toNat_eq
    rw [h4, toNat_add_ofNat _ _ (by omega), h3]
    omega
  refine ⟨by unfold NoWrap; omega, fun i hi => ?_, fun i hi h => ?_⟩
  · rw [hb, addr_add]
    exact he.stack.2.2 _ (by omega)
  · have hiN : (c.base + BitVec.ofNat 64 i).toNat = c.base.toNat + i :=
      toNat_add_ofNat _ _ (by omega)
    rcases h with h | h
    · refine he.scr _ ?_ h
      unfold scratchRet
      rw [inRange_iff (by omega), hiN, h3]
      omega
    · have hS : c.n = frameSize + c.S := rfl
      rw [inRange_iff (by rw [h3]; omega), h3, hiN, h4] at h
      omega

/-- A region off the stack, none of the runtime's: clean, given it is data memory. -/
theorem clean_of_off {b : BitVec 64} {n : Nat} (ho : OffStack c.σ c.m0 c.n b n)
    (hmap : Mapped c.m0.dmem b n) : Clean c b n := by
  obtain ⟨h1, h2, h3, h4⟩ := he.rsp_toNat
  have hF := frameSize_eq
  obtain ⟨hnw, hap, hno⟩ := ho
  refine ⟨hnw, hmap, fun i hi h => ?_⟩
  rcases h with h | h
  · exact hno i hi h
  · have hS : c.n = frameSize + c.S := rfl
    unfold NoWrap at hnw
    unfold Apart at hap
    rw [h3] at hap
    rw [inRange_iff (by rw [h3]; omega), h3, toNat_add_ofNat _ _ (by omega)] at h
    omega

/-- A region off the stack is apart from the frame. -/
theorem apart_frame {b : BitVec 64} {n : Nat} (ho : OffStack c.σ c.m0 c.n b n) :
    Apart b n c.base (frameSize + 8) := by
  obtain ⟨h1, h2, h3, h4⟩ := he.rsp_toNat
  have hF := frameSize_eq
  have hS : c.n = frameSize + c.S := rfl
  have hap := ho.2.1
  unfold Apart at hap ⊢
  rw [h3] at hap
  rw [h4]
  omega

theorem out_clean : Clean c c.out outBytes := he.clean_of_off he.outOff he.outMap

theorem w_mapped : Mapped c.m0.dmem c.w (24 * c.len) := fun i hi => by
  have hl : (c.ws.flatMap E.toBytes).length = 24 * c.len := by
    simp [E.toBytes, K.toBytes, LeanVM.Protocol.KeccakHash.wordBytes, List.length_flatMap,
      Call.len, Nat.mul_comm]
  rw [he.wbytes i (by omega)]
  rfl

theorem w_clean : Clean c c.w (24 * c.len) := he.clean_of_off he.woff he.w_mapped

/-- A GOT slot of the runtime is clean. -/
theorem got_clean {l : Label} (hl : l ∈ runtimeSyms) : Clean c (gotAddr l) 8 := by
  obtain ⟨h1, h2, h3, h4⟩ := he.rsp_toNat
  have hF := frameSize_eq
  obtain ⟨⟨hmap, -⟩, hnw, hno⟩ := he.got.1 l hl
  refine ⟨hnw, hmap, fun i hi h => ?_⟩
  rcases h with h | h
  · exact hno i hi h
  · refine he.gotOff l hl i hi ?_
    have hS : c.n = frameSize + c.S := rfl
    unfold scratchRet
    unfold NoWrap at hnw
    rw [inRange_iff (by rw [h3]; omega), h3] at h ⊢
    omega

end Entry

end

end ProverX64V3Clmul.BitFold
