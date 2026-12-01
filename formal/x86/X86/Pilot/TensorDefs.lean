module

public import X86.Pilot.PushKit
public import X86.Pilot.TensorWalks
public import X86.Pilot.TensorModel
public import X86.Cfg.Tac2

/-!
# `whir_induce::tensor`: the contract and the loop's points

`tensor(s)` (`crates/stable_prover/pcs/src/whir_induce.rs`), `out` at RDI, `s` at RSI, `s.len()` in RDX: a `Vec<F64>`
from `malloc(8)` holding `1`, then per `x` of `s` a copy (`grow_amortized` when the capacity is short, `memcpy`) and
the copy multiplied by `x`. The vector's block is born in the function (`Blk`: not data memory at the entry, every
other registry entry the entry's or a born block freed). Points: the outer head `Hd`, the calls `AtGrow` and `AtCpy`,
the multiply loop's head `In`, over `Core`.
-/

namespace X86.Pilot.Tensor

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.TensorModel X86.Pilot.GrowKit

@[expose] public section

def gaL : Label :=
  "_RNvMs8_NtCsaWpKMZoDXGk_5alloc7raw_vecNtB5_11RawVecInner14grow_amortizedCsfS5akGJsFWA_8verifier"

def outOf (m : MachineData) : BitVec 64 := reg m .rdi
def sOf (m : MachineData) : BitVec 64 := reg m .rsi
def nOf (m : MachineData) : Nat := (reg m .rdx).toNat
/-- `s`'s elements at the entry. -/
def xs (m : MachineData) : List (BitVec 64) := vals m.dmem (sOf m) (nOf m)
/-- `s[i]`. -/
def xAt (m : MachineData) (i : Nat) : BitVec 64 := word m.dmem (sOf m + BitVec.ofNat 64 (8 * i))

section
variable [AllocModel]

/-- The frame's base: the calls' return slot, the locals at 8 to 40, the pushes at 48 to 88, the return address. -/
def B (m : MachineData) : BitVec 64 := R 96 m

/-- The caller's words: the pushes and the return address. -/
def ws (m : MachineData) : List (Nat × BitVec 64) :=
  [(48, reg m .rbx), (56, reg m .r12), (64, reg m .r13), (72, reg m .r14), (80, reg m .r15), (88, reg m .rbp),
    (96, word m.dmem (rspOf m))]

/-- The precondition: `s.len() < 59` (the vector's `2^n` words below `isize::MAX` bytes, with `grow_amortized`'s
slack); the stack `grow_amortized` and the frame use (`Stk 296`), aligned as at a call; `s`'s `8 n` bytes and `out`'s
24 data memory, not wrapping, apart from the stack and the registry. -/
structure Pre (m : MachineData) : Prop where
  stk : Stk 296 m
  al : (rspOf m).toNat % 16 = 8
  n59 : nOf m < 59
  sMap : Mapped m.dmem (sOf m) (8 * nOf m)
  sNw : NoWrap (sOf m) (8 * nOf m)
  sW : Apart (sOf m) (8 * nOf m) (W 296 m) (stack + 304)
  sG : Apart (sOf m) (8 * nOf m) base size
  oMap : Mapped m.dmem (outOf m) 24
  oNw : NoWrap (outOf m) 24
  oW : Apart (outOf m) 24 (W 296 m) (stack + 304)
  oG : Apart (outOf m) 24 base size

/-- A block born in the function: `c` words, below `2 ^ 63` bytes, live, data memory, not wrapping, apart from the
registry, not data memory at the entry; every other registry entry the entry's, or a born block's freed. -/
structure Blk (m : MachineData) (d : DataMem) (p : BitVec 64) (c : Nat) : Prop where
  c63 : c * 8 < 2 ^ 63
  p0 : p ≠ 0
  lv : live d p = some (c * 8)
  map : Mapped d p (c * 8)
  nw : NoWrap p (c * 8)
  g : Apart p (c * 8) base size
  born : ∀ i < c * 8, m.dmem.get? (p + BitVec.ofNat 64 i) = none
  regs : ∀ q, q ≠ p → live d q = live m.dmem q ∨ (live d q = none ∧ m.dmem.get? q = none)

/-- What the function may change but `out`: bytes not data memory at the entry, the registry, the stack below the
return address. -/
def Fr (m : MachineData) (q : BitVec 64) : Prop :=
  m.dmem.get? q = none ∨ InRange base size q ∨ InRange (W 296 m) (stack + 296) q

/-- The vector `out` holds. -/
def ptrO (m m' : MachineData) : BitVec 64 := word m'.dmem (outOf m + BitVec.ofNat 64 8)
def capO (m m' : MachineData) : Nat := (word m'.dmem (outOf m)).toNat

/-- The postcondition: `out` is `Vec { cap, ptr, len: 2^n }` over a block born in the function (`Blk`) of `cap >= 2^n`
words, the first `2^n` the Rust's `tensor(s)`; every byte outside `out` and `Fr` as it was; `Saved`. -/
def Post (m m' : MachineData) : Prop :=
  word m'.dmem (outOf m + BitVec.ofNat 64 16) = BitVec.ofNat 64 (2 ^ nOf m) ∧ Blk m m'.dmem (ptrO m m') (capO m m') ∧
    2 ^ nOf m ≤ capO m m' ∧ vals m'.dmem (ptrO m m') (2 ^ nOf m) = tens (xs m) ∧
    SameOutside m.dmem m'.dmem (fun q => InRange (outOf m) 24 q ∨ Fr m q) ∧ Saved m m'

def Ret (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post m st.data

/-- What every point of the loop holds, `i` elements of `s` taken, the block `(p, c)`, the length `ln` stored. -/
structure Core (m : MachineData) (i : Nat) (p : BitVec 64) (c ln : Nat) (d : MachineData) : Prop where
  lt : i < nOf m
  r14 : reg d .r14 = sOf m + BitVec.ofNat 64 (8 * i)
  cf : CallFrame m (B m) (ws m) d
  w8 : word d.dmem (B m + BitVec.ofNat 64 8) = BitVec.ofNat 64 c
  w16 : word d.dmem (B m + BitVec.ofNat 64 16) = p
  w24 : word d.dmem (B m + BitVec.ofNat 64 24) = BitVec.ofNat 64 ln
  w32 : word d.dmem (B m + BitVec.ofNat 64 32) = outOf m
  w40 : word d.dmem (B m + BitVec.ofNat 64 40) = sOf m + BitVec.ofNat 64 (8 * nOf m)
  blk : Blk m d.dmem p c
  fr : SameOutside m.dmem d.dmem (Fr m)

/-- The vector after `i` elements. -/
def tAt (m : MachineData) (i : Nat) : List (BitVec 64) := tens ((xs m).take i)

section
variable [XHostV]

/-- The outer head, `i` elements taken: the vector `2^i` long. -/
structure Hd (k : Nat) (m : MachineData) (i : Nat) (p : BitVec 64) (c : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 27)
  core : Core m i p c (2 ^ i) st.data
  rbx : reg st.data .rbx = BitVec.ofNat 64 c
  r12 : reg st.data .r12 = p
  rbp : reg st.data .rbp = BitVec.ofNat 64 (2 ^ i)
  rsp : rspOf st.data = B m + BitVec.ofNat 64 8
  le : 2 ^ i ≤ c
  le4 : c ≤ 4 * 2 ^ i
  vals : vals st.data.dmem p (2 ^ i) = tAt m i

/-- At `grow_amortized`'s call, the capacity short. -/
structure AtGrow (k : Nat) (m : MachineData) (i : Nat) (p : BitVec 64) (c : Nat) (st : MachineState) : Prop where
  pc : st.pc = Labels.label gaL
  ret : retOf st.data = Host.addrOf (k + 83)
  core : Core m i p c (2 ^ i) st.data
  rdi : reg st.data .rdi = B m + BitVec.ofNat 64 8
  rsi : reg st.data .rsi = BitVec.ofNat 64 (2 ^ i)
  rdx : reg st.data .rdx = BitVec.ofNat 64 (2 ^ i)
  rcx : reg st.data .rcx = 8
  r8 : reg st.data .r8 = 8
  rbp : reg st.data .rbp = BitVec.ofNat 64 (2 ^ i)
  r15 : reg st.data .r15 = xAt m i
  rsp : rspOf st.data = B m
  lt : c < 2 * 2 ^ i
  le : 2 ^ i ≤ c
  vals : vals st.data.dmem p (2 ^ i) = tAt m i

/-- Before `memcpy`, the capacity at least `2^(i+1)`. -/
structure AtCpy (k : Nat) (m : MachineData) (i : Nat) (p : BitVec 64) (c : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 34)
  core : Core m i p c (2 ^ i) st.data
  rbx : reg st.data .rbx = BitVec.ofNat 64 c
  r12 : reg st.data .r12 = p
  r13 : reg st.data .r13 = BitVec.ofNat 64 (2 ^ i)
  rbp : reg st.data .rbp = BitVec.ofNat 64 (2 ^ i)
  r15 : reg st.data .r15 = xAt m i
  rsp : rspOf st.data = B m + BitVec.ofNat 64 8
  le : 2 * 2 ^ i ≤ c
  le4 : c ≤ 4 * 2 ^ i
  vals : vals st.data.dmem p (2 ^ i) = tAt m i

/-- The multiply loop's head, `j` elements of the copy multiplied by `x`. -/
structure In (k : Nat) (m : MachineData) (i : Nat) (p : BitVec 64) (c j : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 46)
  core : Core m i p c (2 * 2 ^ i) st.data
  rax : reg st.data .rax = BitVec.ofNat 64 (8 * (2 ^ i + j))
  rcx : reg st.data .rcx = BitVec.ofNat 64 (16 * 2 ^ i)
  rbx : reg st.data .rbx = BitVec.ofNat 64 c
  r12 : reg st.data .r12 = p
  r13 : reg st.data .r13 = BitVec.ofNat 64 (2 ^ i)
  rbp : reg st.data .rbp = BitVec.ofNat 64 (2 * 2 ^ i)
  r15 : reg st.data .r15 = xAt m i
  zmm : st.data.zmms.get512 .mm0 = ((0#64 ++ 0#64) ++ (0#64 ++ xAt m i)).zeroExtend 512
  rsp : rspOf st.data = B m + BitVec.ofNat 64 8
  lt : j < 2 ^ i
  le : 2 * 2 ^ i ≤ c
  le4 : c ≤ 4 * 2 ^ i
  vals : vals st.data.dmem p (2 * 2 ^ i) = half (tAt m i) (xAt m i) j

end

/-! ## Arithmetic -/

theorem Stk.mono {fr fr' : Nat} {m : MachineData} (h : Stk fr' m) (hle : fr ≤ fr') : Stk fr m := by
  have hs := h.sp
  have w0 := h.wNw
  unfold NoWrap at w0
  have hW : W fr m = W fr' m + BitVec.ofNat 64 (fr' - fr) := by
    unfold W
    apply BitVec.eq_of_toNat_eq
    rw [toNat_add_ofNat _ _ (by rw [toNat_below (by omega)]; omega), toNat_below (by omega), toNat_below (by omega)]
    omega
  have hWn : (W fr' m).toNat = (rspOf m).toNat - (stack + fr') := toNat_below (by omega)
  refine ⟨by omega, ?_, ?_, ?_, h.df⟩
  · rw [hW]; exact (h.wMap.shift (by omega))
  · rw [hW]; exact h.wNw.shift (by omega) (by omega)
  · have g := h.wG
    unfold Apart at g ⊢
    rw [hW, toNat_add_ofNat _ _ (by omega)]
    omega

/-- The frame's places as numbers. -/
theorem Pre.nat {m : MachineData} (hpre : Pre m) : (W 296 m).toNat = (rspOf m).toNat - (stack + 296) ∧
    (B m).toNat = (rspOf m).toNat - 96 ∧ stack + 296 ≤ (rspOf m).toNat ∧ (rspOf m).toNat + 8 ≤ 2 ^ 64 := by
  obtain ⟨h1, -⟩ := hpre.stk.nat
  have w0 := hpre.stk.wNw
  unfold NoWrap at w0
  have hs := hpre.stk.sp
  exact ⟨h1, toNat_below (by omega), hs, by omega⟩

omit [AllocModel] in
/-- A byte not data memory at the entry lies outside every range that was. -/
theorem born_not {d : DataMem} {p x : BitVec 64} {n : Nat} (hb : ∀ i < n, d.get? (p + BitVec.ofNat 64 i) = none)
    (hx : (d.get? x).isSome) : ¬InRange p n x := fun h => by
  have e : p + BitVec.ofNat 64 (x - p).toNat = x := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
  have := hb _ h
  rw [e] at this
  rw [this] at hx
  exact absurd hx (by decide)

omit [AllocModel] in
/-- A born block is apart from a range of data memory at the entry. -/
theorem born_apart {d : DataMem} {p a : BitVec 64} {n k : Nat} (hb : ∀ i < n, d.get? (p + BitVec.ofNat 64 i) = none)
    (hp : NoWrap p n) (hm : Mapped d a k) (hn : 0 < n) (hk : 0 < k) : Apart p n a k :=
  PushKit.apart_of_out hp hn hk fun i hi => born_not hb (hm i hi)

omit [AllocModel] in
theorem keeps_reg {S : SState} {qs : List Reg64} (h : TensorWalks.keeps S qs = true) {q : Reg64} (hq : q ∈ qs) :
    S.reg q = some (.reg q) :=
  beq_iff_eq.mp (List.all_eq_true.mp h q hq)

omit [AllocModel] in
theorem zero_test [Labels] {E : Env} (x : Reg64) (b : Bool)
    (h : (SBool.cmp .eq .W64 (.bin .and .W64 (.reg x) (.reg x)) (.lit 0)).eval E = b) :
    b = true ↔ E.regs x = 0 := by
  simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval, BinOp.apply, ext_W64, BitVec.and_self] at h
  rw [← h, beq_iff_eq]
  rfl

/-- **A born block through a change** that keeps its data memory and the registry. -/
theorem Blk.keep {m : MachineData} {d d' : DataMem} {p : BitVec 64} {c : Nat} (h : Blk m d p c)
    (hl : ∀ q, live d' q = live d q) (hk : Kept d d') : Blk m d' p c :=
  ⟨h.c63, h.p0, (hl p).trans h.lv, h.map.of_kept hk, h.nw, h.g, h.born, fun q hq => by
    rw [hl q]; exact h.regs q hq⟩

/-- The registry kept by a frame that misses it. -/
theorem live_keep {d d' : DataMem} {X : BitVec 64 → Prop} (hf : SameOutside d d' X)
    (hX : ∀ i < size, ¬X (base + BitVec.ofNat 64 i)) : ∀ q, live d' q = live d q :=
  MallocKit.live_eq hf hX

omit [AllocModel] in
/-- A byte of a born block was not data memory at the entry. -/
theorem born_get {d : DataMem} {p q : BitVec 64} {n : Nat} (hb : ∀ i < n, d.get? (p + BitVec.ofNat 64 i) = none)
    (hq : InRange p n q) : d.get? q = none := by
  have e : p + BitVec.ofNat 64 (q - p).toNat = q := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
  have := hb _ hq
  rwa [e] at this

/-- A range of the stack below the return address lies in `W 296`'s. -/
theorem inW_of {m : MachineData} (hpre : Pre m) {a q : BitVec 64} {n : Nat} (ha : (W 296 m).toNat ≤ a.toNat)
    (hn : a.toNat + n ≤ (rspOf m).toNat) (hq : InRange a n q) : InRange (W 296 m) (stack + 296) q := by
  obtain ⟨hW, -, hs0, hr8⟩ := hpre.nat
  have hx : a.toNat + n ≤ 2 ^ 64 := by omega_only [hn, hr8]
  rw [inRange_iff hx] at hq
  rw [inRange_iff (hpre.stk.wNw.mono (by omega))]
  omega_only [hW, hs0, ha, hn, hq]

omit [AllocModel] in
theorem b104 {m : MachineData} (h1 : 96 ≤ (rspOf m).toNat) (h2 : (rspOf m).toNat + 8 ≤ 2 ^ 64) :
    R 96 m + BitVec.ofNat 64 104 = rspOf m + 8#64 := by
  have e1 : (rspOf m - BitVec.ofNat 64 96).toNat = (rspOf m).toNat - 96 := toNat_below h1
  unfold R
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_add, e1]
  simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  omega

end

end

end X86.Pilot.Tensor
