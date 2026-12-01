module

public import X86.Pilot.PushLoopKit
public import X86.Pilot.GPow
public import X86.Pilot.DigHWalks
public import X86.Cfg.Tac2

/-!
# `hints::digit_hints`: the model, the contract

`digit_hints(codeword, size)` (`crates/aggregation/src/hints.rs`): for each group of `size` digits of the codeword
(the last possibly shorter), `index = index * CHAIN_LEN + digit` over the group from its end (`CHAIN_LEN = 4`, the
binary's `lea (%rdx,%rdi,4)`), then `count(index) = F128::from(g_pow(index))` pushed. `out` in RDI, the codeword's
pointer and length in RSI and RDX, `size` in RCX. The binary enters the loop without testing the length and the
digits' loop without testing the group's: the link-time optimizer narrowed it to a nonempty codeword and a nonzero
`size` (preconditions the Rust does not state).

The frame is `B m`, 104 bytes up to the return address's end (the call slot, the vector's header at 8, `out` at 32,
`size` at 40, the pushes); `Stk 312` the stack below it, `grow_one`'s window from `W m` and `g_pow`'s 112 bytes.
-/

namespace X86.Pilot.DigH

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.PushLoopKit

@[expose] public section

def outOf (m : MachineData) : BitVec 64 := reg m .rdi
def cwOf (m : MachineData) : BitVec 64 := reg m .rsi
def lenOf (m : MachineData) : Nat := (reg m .rdx).toNat
def szOf (m : MachineData) : Nat := (reg m .rcx).toNat

/-- The groups: `ceil(len / size)`. -/
def nG (m : MachineData) : Nat := (lenOf m + szOf m - 1) / szOf m
/-- Group `g`'s length. -/
def gl (m : MachineData) (g : Nat) : Nat := min (szOf m) (lenOf m - g * szOf m)
/-- Group `g`'s first digit. -/
def gs (m : MachineData) (g : Nat) : BitVec 64 := cwOf m + BitVec.ofNat 64 (g * szOf m)

/-- The index after `k` digits of the `n` at `p`, from the last: `index * 4 + digit`, in `usize`. -/
def digN (d : DataMem) (p : BitVec 64) (n : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => (((d.get? (p + BitVec.ofNat 64 (n - 1 - k))).getD 0).toNat + digN d p n k * 4) % 2 ^ 64

theorem digN_lt (d : DataMem) (p : BitVec 64) (n : Nat) : ∀ k, digN d p n k < 2 ^ 64
  | 0 => Nat.two_pow_pos 64
  | _ + 1 => Nat.mod_lt _ (by decide)

/-- Group `g`'s index. -/
def idx (m : MachineData) (g : Nat) : Nat := digN m.dmem (gs m g) (gl m g) (gl m g)

theorem ng_iff {m : MachineData} (hs : 1 ≤ szOf m) (g : Nat) : g < nG m ↔ g * szOf m < lenOf m := by
  unfold nG
  rw [← Nat.succ_le_iff, Nat.le_div_iff_mul_le hs]
  constructor
  · intro h
    rw [Nat.succ_mul] at h
    omega
  · intro h
    rw [Nat.succ_mul]
    omega

theorem ng_last {m : MachineData} (hs : 1 ≤ szOf m) {g : Nat} (hg : g < nG m) :
    g + 1 = nG m ↔ lenOf m - g * szOf m ≤ szOf m := by
  have h1 := (ng_iff hs g).mp hg
  have h2 := ng_iff hs (g + 1)
  rw [Nat.succ_mul] at h2
  constructor
  · intro h
    have : ¬g + 1 < nG m := by omega
    rw [h2] at this
    omega
  · intro h
    have : ¬g * szOf m + szOf m < lenOf m := by omega
    rw [← h2] at this
    omega

section
variable [XHostV]

/-- `g_pow(x)` as `GPow.gpowM` reads the tables, over memory `d`. -/
def gpE (d : DataMem) (x : BitVec 64) : BitVec 64 :=
  if x.toNat % 2 ^ 32 / 65536 = 0 then word d (GPow.loT + BitVec.ofNat 64 (8 * (x.toNat % 2 ^ 32)))
  else XmulXAt.mulF64 (word d (GPow.loT + BitVec.ofNat 64 (8 * (x.toNat % 2 ^ 32 % 65536))))
    (word d (GPow.hiT + BitVec.ofNat 64 (8 * (x.toNat % 2 ^ 32 / 65536))))

theorem gpowM_eq (m : MachineData) : GPow.gpowM m = gpE m.dmem (reg m .rdi) := rfl

/-- Group `g`'s element: `F128::from(g_pow(index))`, as limbs. -/
def el (m : MachineData) (g : Nat) : List (BitVec 64) := [gpE m.dmem (BitVec.ofNat 64 (idx m g)), 0]

/-- The elements of the first `g` groups. -/
def pre (m : MachineData) (g : Nat) : List (List (BitVec 64)) := (List.range g).map (el m)

end

section
variable [AllocModel]

/-- The frame: the call slot, the header, `out`, `size`, the pushes, the return address. -/
def B (m : MachineData) : BitVec 64 := R 96 m
/-- The vector's header. -/
def hv (m : MachineData) : BitVec 64 := B m + BitVec.ofNat 64 8
def W (m : MachineData) : BitVec 64 := MallocKit.W 312 m

/-- The caller's words: `out`, `size`, the pushes, the return address. -/
def ws (m : MachineData) : List (Nat × BitVec 64) :=
  [(32, outOf m), (40, reg m .rcx), (48, reg m .rbx), (56, reg m .r12), (64, reg m .r13), (72, reg m .r14),
    (80, reg m .r15), (88, reg m .rbp), (96, word m.dmem (rspOf m))]

section
variable [XHostV]

/-- The precondition: the stack below the frame (`Stk 312`), aligned as at a call; a nonempty codeword and a nonzero
`size`; the codeword data memory, not wrapping, apart from the stack and the registry; `out`'s 24 bytes data memory,
not wrapping, apart from the stack and the registry; `g_pow`'s tables data memory, not wrapping, apart from each
other, the stack and the registry; room for the groups' elements. -/
structure Pre (m : MachineData) : Prop where
  stk : Stk 312 m
  al : (rspOf m).toNat % 16 = 8
  s1 : 1 ≤ szOf m
  l1 : 1 ≤ lenOf m
  cM : Mapped m.dmem (cwOf m) (lenOf m)
  cN : NoWrap (cwOf m) (lenOf m)
  cW : Apart (cwOf m) (lenOf m) (W m) (stack + 320)
  cG : Apart (cwOf m) (lenOf m) base size
  oM : Mapped m.dmem (outOf m) 24
  oN : NoWrap (outOf m) 24
  oW : Apart (outOf m) 24 (W m) (stack + 320)
  oG : Apart (outOf m) 24 base size
  lMap : Mapped m.dmem GPow.loT 524288
  lNw : NoWrap GPow.loT 524288
  hMap : Mapped m.dmem GPow.hiT 524288
  hNw : NoWrap GPow.hiT 524288
  mAt : BytesAt m.dmem GPow.mT GPow.mBytes
  mNw : NoWrap GPow.mT 8
  lh : Apart GPow.loT 524288 GPow.hiT 524288
  lW : Apart GPow.loT 524288 (W m) (stack + 320)
  hW : Apart GPow.hiT 524288 (W m) (stack + 320)
  mW : Apart GPow.mT 8 (W m) (stack + 320)
  lG : Apart GPow.loT 524288 base size
  hG : Apart GPow.hiT 524288 base size
  mG : Apart GPow.mT 8 base size
  fit : 32 * nG m + 64 ≤ 2 ^ 63 - 8

/-- The postcondition: `out` a vector of 16-byte elements (`VecRel` against the entry, from no block: its block fresh,
the registry otherwise kept or rid of blocks the growths allocated), its elements the groups' `count(index)`; every
byte outside `out`, the block, the registry and the stack below the return address as it was; the callee-saved
registers kept. -/
def Post (m m' : MachineData) : Prop :=
  VecRel m.dmem m'.dmem (outOf m) 16 8 0 ∧
    elems m'.dmem (ptrAt m'.dmem (outOf m)) 2 (lenAt m'.dmem (outOf m)) = pre m (nG m) ∧
    SameOutside m.dmem m'.dmem (fun q => InRange (outOf m) 24 q ∨
      InRange (ptrAt m'.dmem (outOf m)) (capAt m'.dmem (outOf m) * 16) q ∨ InRange base size q ∨
      InRange (W m) (stack + 312) q) ∧ Saved m m'

def Ret (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post m st.data

end

end

end

end X86.Pilot.DigH
