module

public import X86.Pilot.FromIter2Walks
public import X86.Pilot.FromElemUsize
public import X86.Pilot.ExecErrorNewSearch

/-!
# `Vec<(LeanXmssPublicKey, [u8; 32])>::from_iter`: the contract

`from_iter(slice.iter().map(..))` (`aggregation::node`, the map an identity copy of each 64-byte pair): a trap when the
slice's byte length exceeds `isize::MAX`; for an empty slice `Vec { cap: 0, ptr: 1, len: 0 }`; else
`__rust_alloc(len, 1)` (a trap on null) and a loop moving each 64-byte element through the frame,
`Vec { cap: len / 64, ptr, len: len / 64 }`. The precondition, the postcondition, the loop's head.
-/

namespace X86.Pilot.FromIter2

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.RustAllocKit

@[expose] public section

def outOf (m : MachineData) : BitVec 64 := reg m .rdi
def srcOf (m : MachineData) : BitVec 64 := reg m .rsi
/-- The slice's byte length. -/
def lenOf (m : MachineData) : Nat := (reg m .rdx - reg m .rsi).toNat
def cntOf (m : MachineData) : Nat := lenOf m / 64
/-- The vector's pointer, as `out` holds it at the return. -/
def blk (m m' : MachineData) : BitVec 64 := word m'.dmem (outOf m + BitVec.ofNat 64 8)

/-- The caller's words: the pushes and the return address. -/
def ws (m : MachineData) : List (Nat × BitVec 64) :=
  [(112, reg m .rbx), (120, reg m .r14), (128, reg m .r15), (136, word m.dmem (rspOf m))]

/-- Word `j` of element `t` of `d`'s buffer at `p` is word `j` of element `t` of the slice at `s` in `d0`. -/
def Moved (d0 d : DataMem) (s p : BitVec 64) (t : Nat) : Prop :=
  ∀ j < 8, word d (p + BitVec.ofNat 64 (64 * t + 8 * j)) = word d0 (s + BitVec.ofNat 64 (64 * t + 8 * j))

section
variable [AllocModel]

/-- The precondition: the stack `__rust_alloc` and the frame use (`RStk 128`), aligned as at a call; the slice from
RSI to RDX, at most `isize::MAX` bytes (the Rust panics otherwise), whole 64-byte elements, data memory, apart from the
stack, the registry and `out`; `out`'s 24 bytes data memory, not wrapping, apart from the stack and the registry. -/
structure Pre (m : MachineData) : Prop where
  stk : RStk 128 m
  al : (rspOf m).toNat % 16 = 8
  le : (srcOf m).toNat ≤ (reg m .rdx).toNat
  l63 : lenOf m < 2 ^ 63
  l64 : lenOf m % 64 = 0
  sMap : Mapped m.dmem (srcOf m) (lenOf m)
  sW : Apart (srcOf m) (lenOf m) (WR 128 m) (stack + 168)
  sG : Apart (srcOf m) (lenOf m) base size
  sO : Apart (srcOf m) (lenOf m) (outOf m) 24
  oMap : Mapped m.dmem (outOf m) 24
  oNw : NoWrap (outOf m) 24
  oW : Apart (outOf m) 24 (WR 128 m) (stack + 168)
  oG : Apart (outOf m) 24 base size

/-- The postcondition: `out` is `Vec { cap: len / 64, ptr, len: len / 64 }`, `ptr` dangling (1) for an empty slice,
else a fresh block of `len` bytes in the registry holding the slice's elements word by word; every byte outside
`out`, the block, the registry and the stack below the return address as it was; the callee-saved registers kept. -/
def Post (m m' : MachineData) : Prop :=
  word m'.dmem (outOf m) = BitVec.ofNat 64 (cntOf m) ∧
    word m'.dmem (outOf m + BitVec.ofNat 64 16) = BitVec.ofNat 64 (cntOf m) ∧
    (lenOf m = 0 → blk m m' = 1#64 ∧ Same m.dmem m'.dmem) ∧
    (lenOf m ≠ 0 → blk m m' ≠ 0 ∧ Fresh m.dmem m'.dmem (blk m m') (lenOf m) ∧
      Adds m.dmem m'.dmem (blk m m') (lenOf m) ∧ ∀ t < cntOf m, Moved m.dmem m'.dmem (srcOf m) (blk m m') t) ∧
    SameOutside m.dmem m'.dmem (fun q => InRange (outOf m) 24 q ∨ InRange (blk m m') (lenOf m) q ∨
      InRange base size q ∨ InRange (WR 128 m) (stack + 160) q) ∧ Saved m m'

theorem lenOf_eq {m : MachineData} (h : Pre m) : lenOf m = (reg m .rdx).toNat - (srcOf m).toNat := by
  unfold lenOf
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact h.le)]
  rfl

/-- The numbers of the stack and the slice. -/
theorem fz {m : MachineData} (h : Pre m) :
    (WR 128 m).toNat = (rspOf m).toNat - (stack + 160) ∧ (R 136 m).toNat = (rspOf m).toNat - 136 ∧
      (R 128 m).toNat = (rspOf m).toNat - 128 ∧ (rspOf m).toNat + 8 ≤ 2 ^ 64 ∧ stack + 160 ≤ (rspOf m).toNat ∧
      (srcOf m).toNat + lenOf m ≤ 2 ^ 64 := by
  have h0 := h.stk.sp
  have h1 := h.stk.wNw
  have hl := lenOf_eq h
  have hd := (reg m .rdx).isLt
  unfold NoWrap at h1
  have e1 : (WR 128 m).toNat = (rspOf m).toNat - (stack + 160) := toNat_below h0
  exact ⟨e1, toNat_below (by omega), toNat_below (by omega), by omega, h0, by omega⟩

omit [AllocModel] in
theorem r8 (m : MachineData) (h : 136 ≤ (rspOf m).toNat) : R 136 m + BitVec.ofNat 64 8 = R 128 m := by
  unfold R
  apply BitVec.eq_of_toNat_eq
  rw [toNat_add_ofNat _ _ (by rw [toNat_below (by omega)]; have := (rspOf m).isLt; omega), toNat_below (by omega),
    toNat_below (by omega)]
  omega

omit [AllocModel] in
theorem r144 (m : MachineData) : R 136 m + BitVec.ofNat 64 144 = rspOf m + 8#64 := by
  unfold R
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

/-- The frame: data memory, not wrapping, apart from the registry, `out` and the slice. -/
theorem Pre.frame {m : MachineData} (h : Pre m) : Mapped m.dmem (R 136 m) 144 ∧ NoWrap (R 136 m) 144 ∧
    Apart (R 136 m) 144 base size ∧ Apart (R 136 m) 144 (outOf m) 24 ∧ Apart (R 136 m) 144 (srcOf m) (lenOf m) := by
  obtain ⟨hW, hR, -, hE, h0, -⟩ := fz h
  have h1 : (WR 128 m).toNat ≤ (R 136 m).toNat := by omega
  have h2 : (R 136 m).toNat + 144 ≤ (WR 128 m).toNat + (stack + 168) := by omega
  have wN := h.stk.wNw
  have wG := h.stk.wG
  have oW := h.oW
  have sW := h.sW
  unfold NoWrap at wN
  unfold Apart at wG oW sW
  exact ⟨mapped_sub h.stk.wMap h.stk.wNw h1 h2, by unfold NoWrap; omega, by unfold Apart; omega,
    by unfold Apart; omega, by unfold Apart; omega⟩

theorem sNw {m : MachineData} (h : Pre m) : NoWrap (srcOf m) (lenOf m) := (fz h).2.2.2.2.2

omit [AllocModel] in
theorem lenS_eval [Labels] {E : Env} : (lenS.eval E) = E.regs .rdx - E.regs .rsi := by
  simp only [lenS, Sym.eval, BinOp.apply, low_W64, ext_W64]

omit [AllocModel] in
theorem shr6 (x : BitVec 64) : BinOp.apply .shr .W64 x (BitVec.ofNat 64 6) = BitVec.ofNat 64 (x.toNat / 64) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, low_W64, ext_W64, show shiftCount .W64 (BitVec.ofNat 64 6) = 6 from rfl]
  rw [show x.ushiftRight 6 = x >>> 6 from rfl, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    BitVec.toNat_ofNat]
  have := x.isLt
  omega

variable [XHostV]

def Ret (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post m st.data

/-- At the copy loop's head, elements `0..i` moved. -/
structure Head (k : Nat) (m : MachineData) (p : BitVec 64) (i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 27)
  lt : i < cntOf m
  rax : reg st.data .rax = p
  rcx : reg st.data .rcx = BitVec.ofNat 64 i
  rsi : reg st.data .rsi = BitVec.ofNat 64 (64 * i)
  r15 : reg st.data .r15 = BitVec.ofNat 64 32 + srcOf m
  r14 : reg st.data .r14 = BitVec.ofNat 64 (cntOf m)
  rdx : reg st.data .rdx = R 136 m + BitVec.ofNat 64 80
  rbx : reg st.data .rbx = outOf m
  ks : ∀ q ∈ kept3, reg st.data q = reg m q
  rsp : rspOf st.data = R 136 m + BitVec.ofNat 64 16
  cf : CallFrame m (R 136 m) (ws m) st.data
  l24 : word st.data.dmem (R 136 m + BitVec.ofNat 64 24) = BitVec.ofNat 64 (cntOf m)
  l32 : word st.data.dmem (R 136 m + BitVec.ofNat 64 32) = p
  p0 : p ≠ 0
  fresh : Fresh m.dmem st.data.dmem p (lenOf m)
  adds : Adds m.dmem st.data.dmem p (lenOf m)
  done : ∀ t < i, Moved m.dmem st.data.dmem (srcOf m) p t
  frame : SameOutside m.dmem st.data.dmem (fun q => InRange p (lenOf m) q ∨ InRange base size q ∨
    InRange (WR 128 m) (stack + 160) q)

end

end

end X86.Pilot.FromIter2
