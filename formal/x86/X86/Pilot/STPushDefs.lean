module

public import X86.Pilot.STStreamSpec
public import X86.Pilot.STPushWalks

/-!
# `Hints::push`: the model, the contract

`push(&mut self, name: &str, entry: Vec<F128>)` (`crates/aggregation/src/hints.rs`): the entry's header at RCX read
(`to_scalar` is the identity on the layout, so the collect reuses the entry's block), `Hints::stream(name)` called,
then the entry's three words pushed onto the stream's `Vec<Vec<E>>` (`VPush`), through `grow_one` when it is full.

The frame is `B m`, 56 bytes up to the return address's end (the call slot, the pushes); `Stk 328` is the stack
`Hints::stream` and `grow_one` need below it. `P`: back from `Hints::stream` (directive 10), the stream's vector at
`r`; `TPost`: what the rest of the function does from there.
-/

namespace X86.Pilot.STPush

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.STPushWalks

@[expose] public section

/-- The entry's header. -/
def eOf (m : MachineData) : BitVec 64 := reg m .rcx

/-- The entry's words: capacity, pointer, length. -/
def ewords (m : MachineData) : List (BitVec 64) :=
  [word m.dmem (eOf m), word m.dmem (eOf m + BitVec.ofNat 64 8), word m.dmem (eOf m + BitVec.ofNat 64 16)]

/-- The frame: the call slot, the pushes, the return address. -/
def B (m : MachineData) : BitVec 64 := R 48 m

/-- The caller's words: the pushes and the return address. -/
def ws (m : MachineData) : List (Nat × BitVec 64) :=
  [(8, reg m .rbx), (16, reg m .r12), (24, reg m .r13), (32, reg m .r14), (40, reg m .r15),
    (48, word m.dmem (rspOf m))]

section
variable [AllocModel]

/-- The stack window below the frame. -/
def W (m : MachineData) : BitVec 64 := MallocKit.W 328 m

/-- **A push onto the vector at `r`**, from `d` to `d'`: still a vector, the elements `d`'s with `ws` appended, its
block reallocated (`nb`, `ol`), the registry otherwise kept; every byte outside the header, the blocks, the registry
and `X` as it was. -/
def VPush (r : BitVec 64) (ws : List (BitVec 64)) (d d' : DataMem) (X : BitVec 64 → Prop) : Prop :=
  VecAt d' r 24 ∧ lenAt d' r = lenAt d r + 1 ∧
    elems d' (ptrAt d' r) 3 (lenAt d r + 1) = elems d (ptrAt d r) 3 (lenAt d r) ++ [ws] ∧
    (∀ i < capAt d' r * 24, ¬InRange (ptrAt d r) (blkAt d r 24) (ptrAt d' r + BitVec.ofNat 64 i) →
      d.get? (ptrAt d' r + BitVec.ofNat 64 i) = none) ∧
    (blkAt d r 24 ≠ 0 → ptrAt d r ≠ ptrAt d' r → live d' (ptrAt d r) = none) ∧
    (∀ a, (blkAt d r 24 ≠ 0 → a ≠ ptrAt d r) → a ≠ ptrAt d' r → live d' a = live d a) ∧
    SameOutside d d' (fun a => InRange r 24 a ∨ InRange (ptrAt d r) (blkAt d r 24) a ∨
      InRange (ptrAt d' r) (capAt d' r * 24) a ∨ InRange base size a ∨ X a)

/-- Back from `Hints::stream` (directive 10): the stream's vector at `r`, the entry's words in registers. -/
structure P (m : MachineData) (r : BitVec 64) (d : MachineData) : Prop where
  rax : reg d .rax = r
  r14 : reg d .r14 = word m.dmem (eOf m)
  r15 : reg d .r15 = word m.dmem (eOf m + BitVec.ofNat 64 8)
  r12 : reg d .r12 = word m.dmem (eOf m + BitVec.ofNat 64 16)
  rbp : reg d .rbp = reg m .rbp
  rsp : rspOf d = B m + BitVec.ofNat 64 8
  words : WordsAt d.dmem (B m) (ws m)
  df : d.df = false
  wM : Mapped d.dmem (W m) (stack + 336)
  wN : NoWrap (W m) (stack + 336)
  wG : Apart (W m) (stack + 336) base size
  sp : stack + 328 ≤ (rspOf m).toNat
  al : (rspOf m).toNat % 16 = 8
  vec : VecAt d.dmem r 24
  rM : Mapped d.dmem r 24
  rN : NoWrap r 24
  rG : Apart r 24 base size
  rW : Apart r 24 (W m) (stack + 336)
  bW : capAt d.dmem r ≠ 0 → Apart (ptrAt d.dmem r) (capAt d.dmem r * 24) (W m) (stack + 336)
  fit : lenAt d.dmem r = capAt d.dmem r → ncap 24 (capAt d.dmem r) * 24 ≤ 2 ^ 63 - 8

/-- From directive 10: the return, the push onto the vector at `r` done, the callee-saved registers the caller's, data
memory outside the old block kept. -/
def TPost [XHostV] (m : MachineData) (r : BitVec 64) (d : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧
    VPush r (ewords m) d.dmem st.data.dmem (InRange (W m) (stack + 328)) ∧
    (∀ q, calleeSaved q = true → reg st.data q = reg m q) ∧
    KeptOut d.dmem st.data.dmem (InRange (ptrAt d.dmem r) (blkAt d.dmem r 24)) ∧ st.data.df = false

/-- What the frame gives as numbers. -/
structure Geo (m : MachineData) : Prop where
  hB : (B m).toNat = (rspOf m).toNat - 48
  hW : (W m).toNat = (rspOf m).toNat - (stack + 328)
  h0 : stack + 328 ≤ (rspOf m).toNat
  w0 : (W m).toNat + (stack + 336) ≤ 2 ^ 64
  wG : (W m).toNat + (stack + 336) ≤ base.toNat ∨ base.toNat + size ≤ (W m).toNat
  b0 : base.toNat + size ≤ 2 ^ 64

theorem geoP {m : MachineData} {r : BitVec 64} {d : MachineData} (hP : P m r d) : Geo m := by
  have h0 := hP.sp
  have hW : (W m).toNat = (rspOf m).toNat - (stack + 328) := by
    show (rspOf m - BitVec.ofNat 64 (stack + 328)).toNat = _
    exact toNat_below (by omega)
  have hB : (B m).toNat = (rspOf m).toNat - 48 := toNat_below (by omega)
  have w0 := hP.wN
  have wG := hP.wG
  have b0 := base_nw (self := ‹AllocModel›)
  unfold NoWrap at w0 b0
  unfold Apart at wG
  exact ⟨hB, hW, h0, w0, wG, b0⟩

omit [AllocModel] in
theorem B_ret (m : MachineData) : B m + BitVec.ofNat 64 48 = rspOf m := r_add 48 m

omit [AllocModel] in
theorem B_ret8 (m : MachineData) : B m + BitVec.ofNat 64 56 = rspOf m + 8#64 := by
  rw [show BitVec.ofNat 64 56 = BitVec.ofNat 64 48 + BitVec.ofNat 64 8 from rfl, ← BitVec.add_assoc, B_ret]

/-- The frame: mapped, not wrapping, in the stack window. -/
theorem frameP {m : MachineData} {r : BitVec 64} {d : MachineData} (hP : P m r d) :
    Mapped d.dmem (B m) 56 ∧ NoWrap (B m) 56 := by
  obtain ⟨hB, hW, h0, w0, -, -⟩ := geoP hP
  exact part_ok hP.wM hP.wN (Kept.refl _) (by omega_only [hB, hW, h0]) (by omega_only [hB, hW, h0, w0])

end

end

end X86.Pilot.STPush
