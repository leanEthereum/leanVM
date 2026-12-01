module

public import X86.Pilot.PushKit
public import X86.Pilot.New3Walks
public import X86.Pilot.New3Model
public import X86.Cfg.Tac2

/-!
# `BitFold::new`: the contract and the loops' points

`BitFold::new(weights)` (`crates/stable_prover/primitives/src/bit_fold.rs`), `out` at RDI, `weights` at RSI, its
length `n` in RDX: `n / 8` tables of 256 `u128`, one per byte of a row, in a block from `malloc(512 n)` (or the dangling
pointer 16 when `n = 0`). Per chunk `t` the stack table is zeroed (`memset`), its entries 1 to 255 built (the inner
loop), and the table copied to `ptr + 4096 t` (`memcpy`). The block is born in the function (`Blk`). Points: the chunk
head `Hd`, back from `memset` `AtSet`, the inner head `In`, `memcpy`'s call `AtCpy` and its return `AfterCpy`, over
`Core`.
-/

namespace X86.Pilot.New3

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.New3Model

@[expose] public section

def outOf (m : MachineData) : BitVec 64 := reg m .rdi
def sOf (m : MachineData) : BitVec 64 := reg m .rsi
def nOf (m : MachineData) : Nat := (reg m .rdx).toNat
/-- The number of tables, `n / 8`. -/
def cOf (m : MachineData) : Nat := nOf m / 8

/-- Limb `l` of the weight of bit `b` of chunk `t`, at the entry. -/
def wt (m : MachineData) (t l b : Nat) : BitVec 64 := word m.dmem (sOf m + BitVec.ofNat 64 (128 * t + 16 * b + 8 * l))

/-- Limb `l` of entry `v` of table `t`. -/
def tbl (m : MachineData) (t l v : Nat) : BitVec 64 := sums (wt m t l) v

section
variable [AllocModel]

/-- The frame's base: the calls' return slot, the locals at 16 to 40, the table at 40, the pushes at 4144, the return
address at 4192. -/
def B (m : MachineData) : BitVec 64 := R 4192 m

/-- The caller's words: the pushes and the return address. -/
def ws (m : MachineData) : List (Nat × BitVec 64) :=
  [(4144, reg m .rbx), (4152, reg m .r12), (4160, reg m .r13), (4168, reg m .r14), (4176, reg m .r15),
    (4184, reg m .rbp), (4192, word m.dmem (rspOf m))]

/-- The precondition: `n` a multiple of 8 with `512 n < 2^63` (the size check's trap excluded); the stack the frame,
`memset`'s and `memcpy`'s red zones and `malloc` use (`Stk 4232`), aligned as at a call; the weights' `16 n` bytes and
`out`'s 24 data memory, not wrapping, apart from the stack and the registry. -/
structure Pre (m : MachineData) : Prop where
  stk : Stk 4232 m
  al : (rspOf m).toNat % 16 = 8
  n8 : nOf m % 8 = 0
  nLt : nOf m * 512 < 2 ^ 63
  sMap : Mapped m.dmem (sOf m) (16 * nOf m)
  sNw : NoWrap (sOf m) (16 * nOf m)
  sW : Apart (sOf m) (16 * nOf m) (W 4232 m) (stack + 4240)
  sG : Apart (sOf m) (16 * nOf m) base size
  oMap : Mapped m.dmem (outOf m) 24
  oNw : NoWrap (outOf m) 24
  oW : Apart (outOf m) 24 (W 4232 m) (stack + 4240)
  oG : Apart (outOf m) 24 base size

/-- A block born in the function: `n` bytes, live, data memory, not wrapping, apart from the registry, not data memory
at the entry; every other registry entry the entry's. -/
structure Blk (m : MachineData) (d : DataMem) (p : BitVec 64) (n : Nat) : Prop where
  n63 : n < 2 ^ 63
  p0 : p ≠ 0
  lv : live d p = some n
  map : Mapped d p n
  nw : NoWrap p n
  g : Apart p n base size
  born : ∀ i < n, m.dmem.get? (p + BitVec.ofNat 64 i) = none
  regs : ∀ q, q ≠ p → live d q = live m.dmem q

/-- What the function may change but `out`: bytes not data memory at the entry, the registry, the stack below the
return address. -/
def Fr (m : MachineData) (q : BitVec 64) : Prop :=
  m.dmem.get? q = none ∨ InRange base size q ∨ InRange (W 4232 m) (stack + 4232) q

/-- The tables' pointer `out` holds. -/
def ptrO (m m' : MachineData) : BitVec 64 := word m'.dmem (outOf m + BitVec.ofNat 64 8)

/-- The postcondition: `out` is `Vec { cap: n / 8, ptr, len: n / 8 }`, `ptr` the dangling 16 when `n = 0`, else a
block born in the function of `4096 (n / 8)` bytes whose `u128` entry `v` of table `t` (limbs low first) is the Rust's
table entry over chunk `t`'s weights (`tbl`); every byte outside `out` and `Fr` as it was; `Saved`. -/
def Post (m m' : MachineData) : Prop :=
  word m'.dmem (outOf m) = BitVec.ofNat 64 (cOf m) ∧
    word m'.dmem (outOf m + BitVec.ofNat 64 16) = BitVec.ofNat 64 (cOf m) ∧ (cOf m = 0 → ptrO m m' = 16) ∧
    (0 < cOf m → Blk m m'.dmem (ptrO m m') (4096 * cOf m)) ∧
    (∀ t < cOf m, ∀ v < 256, ∀ l < 2,
      word m'.dmem (ptrO m m' + BitVec.ofNat 64 (4096 * t + 16 * v + 8 * l)) = tbl m t l v) ∧
    SameOutside m.dmem m'.dmem (fun q => InRange (outOf m) 24 q ∨ Fr m q) ∧ Saved m m'

def Ret (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post m st.data

/-- What every point of the chunk loop holds, chunk `t` the current one, the block `p`. -/
structure Core (m : MachineData) (t : Nat) (p : BitVec 64) (d : MachineData) : Prop where
  lt : t < cOf m
  cf : CallFrame m (B m) (ws m) d
  w16 : word d.dmem (B m + BitVec.ofNat 64 16) = BitVec.ofNat 64 (cOf m)
  w24 : word d.dmem (B m + BitVec.ofNat 64 24) = outOf m
  w32 : word d.dmem (B m + BitVec.ofNat 64 32) = sOf m
  blk : Blk m d.dmem p (4096 * cOf m)
  done : ∀ t' < t, ∀ v < 256, ∀ l < 2,
    word d.dmem (p + BitVec.ofNat 64 (4096 * t' + 16 * v + 8 * l)) = tbl m t' l v
  fr : SameOutside m.dmem d.dmem (Fr m)

/-- The callee-saved registers through the chunk loop. -/
structure Rg (m : MachineData) (t : Nat) (p : BitVec 64) (d : MachineData) : Prop where
  r12 : reg d .r12 = B m + BitVec.ofNat 64 40
  r13 : reg d .r13 = BitVec.ofNat 64 9223372036854775792
  r14 : reg d .r14 = BitVec.ofNat 64 t
  r15 : reg d .r15 = p
  rbp : reg d .rbp = BitVec.ofNat 64 (cOf m)

section
variable [XHostV]

/-- The chunk head, chunk `t`. -/
structure Hd (k : Nat) (m : MachineData) (t : Nat) (p : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 46)
  core : Core m t p st.data
  rg : Rg m t p st.data
  rsp : rspOf st.data = B m + BitVec.ofNat 64 8

/-- Back from `memset`: the table's entry 0 zero. -/
structure AtSet (k : Nat) (m : MachineData) (t : Nat) (p : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 54)
  core : Core m t p st.data
  rg : Rg m t p st.data
  rbx : reg st.data .rbx = sOf m + BitVec.ofNat 64 (128 * t)
  rsp : rspOf st.data = B m + BitVec.ofNat 64 8
  z0 : word st.data.dmem (B m + BitVec.ofNat 64 40) = 0
  z8 : word st.data.dmem (B m + BitVec.ofNat 64 48) = 0

/-- The inner head, entries `0` to `v - 1` of chunk `t`'s table built. -/
structure In (k : Nat) (m : MachineData) (t : Nat) (p : BitVec 64) (v : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 57)
  core : Core m t p st.data
  rg : Rg m t p st.data
  rbx : reg st.data .rbx = sOf m + BitVec.ofNat 64 (128 * t)
  rsp : rspOf st.data = B m + BitVec.ofNat 64 8
  v1 : 1 ≤ v
  v255 : v ≤ 255
  rax : reg st.data .rax = BitVec.ofNat 64 (v - 1)
  rcx : reg st.data .rcx = B m + BitVec.ofNat 64 (40 + 16 * v)
  tb : ∀ u < v, ∀ l < 2, word st.data.dmem (B m + BitVec.ofNat 64 (40 + 16 * u + 8 * l)) = tbl m t l u

/-- At `memcpy`'s call: the table built. -/
structure AtCpy (k : Nat) (m : MachineData) (t : Nat) (p : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Labels.label "memcpy"
  ret : retOf st.data = Host.addrOf (k + 81)
  core : Core m t p st.data
  rg : Rg m t p st.data
  rsp : rspOf st.data = B m
  rdi : reg st.data .rdi = p + BitVec.ofNat 64 (4096 * t)
  rsi : reg st.data .rsi = B m + BitVec.ofNat 64 40
  rdx : reg st.data .rdx = 4096
  tb : ∀ u < 256, ∀ l < 2, word st.data.dmem (B m + BitVec.ofNat 64 (40 + 16 * u + 8 * l)) = tbl m t l u

/-- Back from `memcpy`: chunk `t`'s table in the block. -/
structure AfterCpy (k : Nat) (m : MachineData) (t : Nat) (p : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 81)
  core : Core m t p st.data
  rg : Rg m t p st.data
  rsp : rspOf st.data = B m + BitVec.ofNat 64 8
  cur : ∀ v < 256, ∀ l < 2, word st.data.dmem (p + BitVec.ofNat 64 (4096 * t + 16 * v + 8 * l)) = tbl m t l v

end

/-! ## Arithmetic -/

/-- The frame's places as numbers. -/
theorem Pre.nat {m : MachineData} (hpre : Pre m) : (W 4232 m).toNat = (rspOf m).toNat - (stack + 4232) ∧
    (B m).toNat = (rspOf m).toNat - 4192 ∧ stack + 4232 ≤ (rspOf m).toNat ∧ (rspOf m).toNat + 8 ≤ 2 ^ 64 := by
  obtain ⟨h1, -⟩ := hpre.stk.nat
  have w0 := hpre.stk.wNw
  unfold NoWrap at w0
  have hs := hpre.stk.sp
  exact ⟨h1, toNat_below (by omega_only [hs]), hs, by omega_only [w0, h1, hs]⟩

/-- The frame's 4200 bytes. -/
theorem Pre.frame {m : MachineData} (hpre : Pre m) : Mapped m.dmem (B m) 4200 ∧ NoWrap (B m) 4200 ∧
    Apart (B m) 4200 base size := by
  have w0 := hpre.stk.wNw
  have hs := hpre.stk.sp
  have g := hpre.stk.wG
  unfold NoWrap at w0
  unfold Apart at g
  have hWn : (W 4232 m).toNat = (rspOf m).toNat - (stack + 4232) := toNat_below (by omega_only [hs])
  have hBn : (B m).toNat = (rspOf m).toNat - 4192 := toNat_below (by omega_only [hs])
  have hW : B m = W 4232 m + BitVec.ofNat 64 (stack + 40) := by
    apply BitVec.eq_of_toNat_eq
    rw [toNat_add_ofNat _ _ (by omega_only [w0]), hBn, hWn]
    omega_only [hs]
  refine ⟨?_, ?_, ?_⟩
  · rw [hW]; exact hpre.stk.wMap.shift (by omega_only [])
  · rw [hW]; exact hpre.stk.wNw.shift (by omega_only []) (by omega_only [])
  · unfold Apart
    rw [hW, toNat_add_ofNat _ _ (by omega_only [w0])]
    omega_only [g, w0]

/-- The frame's bytes `[o, o + n)` as numbers. -/
theorem Pre.at {m : MachineData} (hpre : Pre m) {o : Nat} (ho : o < 4200) :
    (B m + BitVec.ofNat 64 o).toNat = (B m).toNat + o := by
  have h := hpre.frame.2.1
  unfold NoWrap at h
  exact toNat_add_ofNat _ _ (by omega_only [h, ho])

/-- A range of the stack below the return address lies in `W 4232`'s. -/
theorem inW_of {m : MachineData} (hpre : Pre m) {a q : BitVec 64} {n : Nat} (ha : (W 4232 m).toNat ≤ a.toNat)
    (hn : a.toNat + n ≤ (rspOf m).toNat) (hq : InRange a n q) : InRange (W 4232 m) (stack + 4232) q := by
  obtain ⟨hW, -, hs0, hr8⟩ := hpre.nat
  have hx : a.toNat + n ≤ 2 ^ 64 := by omega_only [hn, hr8]
  rw [inRange_iff hx] at hq
  rw [inRange_iff (hpre.stk.wNw.mono (by omega))]
  omega_only [hW, hs0, ha, hn, hq]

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
/-- A byte of a born block was not data memory at the entry. -/
theorem born_get {d : DataMem} {p q : BitVec 64} {n : Nat} (hb : ∀ i < n, d.get? (p + BitVec.ofNat 64 i) = none)
    (hq : InRange p n q) : d.get? q = none := by
  have e : p + BitVec.ofNat 64 (q - p).toNat = q := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
  have := hb _ hq
  rwa [e] at this

omit [AllocModel] in
theorem keeps_reg {S : SState} {qs : List Reg64} (h : New3Walks.keeps S qs = true) {q : Reg64} (hq : q ∈ qs) :
    S.reg q = some (.reg q) :=
  beq_iff_eq.mp (List.all_eq_true.mp h q hq)

omit [AllocModel] in
theorem zero_test [Labels] {E : Env} (x : Reg64) (b : Bool)
    (h : (SBool.cmp .eq .W64 (.bin .and .W64 (.reg x) (.reg x)) (.lit 0)).eval E = b) :
    b = true ↔ E.regs x = 0 := by
  simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval, BinOp.apply, ext_W64, BitVec.and_self] at h
  rw [← h, beq_iff_eq]
  rfl

/-- The registry kept by a frame that misses it. -/
theorem live_keep {d d' : DataMem} {X : BitVec 64 → Prop} (hf : SameOutside d d' X)
    (hX : ∀ i < size, ¬X (base + BitVec.ofNat 64 i)) : ∀ q, live d' q = live d q :=
  MallocKit.live_eq hf hX

/-- **A born block through a change** that keeps its data memory and the registry. -/
theorem Blk.keep {m : MachineData} {d d' : DataMem} {p : BitVec 64} {n : Nat} (h : Blk m d p n)
    (hl : ∀ q, live d' q = live d q) (hk : Kept d d') : Blk m d' p n :=
  ⟨h.n63, h.p0, (hl p).trans h.lv, h.map.of_kept hk, h.nw, h.g, h.born, fun q hq => by
    rw [hl q]; exact h.regs q hq⟩

/-- The table count's bounds. -/
theorem Pre.c {m : MachineData} (hpre : Pre m) : nOf m = 8 * cOf m ∧ 4096 * cOf m < 2 ^ 63 := by
  have h1 := hpre.n8
  have h2 := hpre.nLt
  unfold cOf
  omega

end

end

end X86.Pilot.New3
