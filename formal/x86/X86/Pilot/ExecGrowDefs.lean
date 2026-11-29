module

public import X86.Pilot.ExecPages
public import X86.Pilot.ExecGrowWalks
public import X86.Cfg.Tac

/-!
# `cpu::execute::Mem::grow`: the contract and the points between calls

`grow(&mut self, idx)` (`crates/stable_prover/lean_vm_core/src/cpu/execute.rs`): `used = idx + 1`, then pages of
`Cell::UNWRITTEN` (all zero) pushed until page `idx >> 16` exists. `self` in RDI (`M`), `idx` in RSI. The frame `F`
is the 96 bytes up to the return address's end; `malloc` and `grow_one` run below it, in `Stk 296`'s window.
-/

/-- `omega` after reassociating sums to the left (`a + (s + c)` with a symbolic `s` near `2 ^ 64` sends `omega` into
deep recursion). -/
macro "exec_omega" : tactic => `(tactic| (simp -failIfUnchanged only [← Nat.add_assoc] at *; omega))

/-- `range_omega` with sums reassociated to the left, in the side conditions too. -/
macro "exec_range" : tactic => `(tactic| (
  simp (disch := (simp -failIfUnchanged only [← Nat.add_assoc]; omega)) only [← X86.Sym.add_ofNat_add,
    X86.inRange_add_iff, X86.Sym.inRange_iff, X86.Sym.toNat_add_ofNat, X86.Apart, X86.NoWrap] <;> exec_omega))

namespace X86.Pilot.ExecGrow

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.ExecPages

@[expose] public section

def MOf (m : MachineData) : BitVec 64 := reg m .rdi
def idxOf (m : MachineData) : Nat := (reg m .rsi).toNat
/-- The frame: 88 bytes below the return address, then it. -/
def F (m : MachineData) : BitVec 64 := R 88 m
/-- The caller's words: the pushes and the return address. -/
def ws (m : MachineData) : List (Nat × BitVec 64) :=
  [(64, reg m .rbx), (72, reg m .r14), (80, reg m .r15), (88, word m.dmem (rspOf m))]
/-- The number of pages at the return. -/
def tgt (m : MachineData) : Nat := max (lenAt m.dmem (MOf m)) (idxOf m / 65536 + 1)

section
variable [AllocModel]

/-- The precondition: the stack `grow_one` needs below the frame, aligned as at a call; `idx` a `u32`; the struct's
144 bytes data memory, not wrapping, apart from the registry and the stack; the pages, their array apart from the
stack. -/
structure Pre (m : MachineData) : Prop where
  stk : Stk 296 m
  al : (rspOf m).toNat % 16 = 8
  idx : idxOf m < 2 ^ 32
  mM : Mapped m.dmem (MOf m) 144
  mN : NoWrap (MOf m) 144
  mG : Apart (MOf m) 144 base size
  mW : Apart (MOf m) 144 (W 296 m) (stack + 304)
  pg : PagesAt m.dmem (MOf m)
  aW : capAt m.dmem (MOf m) ≠ 0 → Apart (ptrAt m.dmem (MOf m)) (capAt m.dmem (MOf m) * 24) (W 296 m) (stack + 304)
  pW : ∀ j < lenAt m.dmem (MOf m), Apart (pptr m.dmem (MOf m) j) 1572864 (W 296 m) (stack + 304)

/-- The bytes `grow` may change: the header, `used`, the array, the registry, the stack below the return address. -/
def Fr (m : MachineData) (q : BitVec 64) : Prop :=
  InRange (MOf m) 24 q ∨ InRange (MOf m + BitVec.ofNat 64 128) 8 q ∨ InArr m.dmem (MOf m) q ∨ InRange base size q ∨
    InRange (W 296 m) (stack + 296) q

/-- The postcondition: the pages grown to `tgt`, `used = idx + 1`; data memory outside `Fr` kept; the callee-saved
registers kept, data memory outside the old array still data memory. -/
def Post (m m' : MachineData) : Prop :=
  Grown m.dmem m'.dmem (MOf m) ∧ usedAt m'.dmem (MOf m) = idxOf m + 1 ∧ lenAt m'.dmem (MOf m) = tgt m ∧
    Ext m.dmem m'.dmem (Fr m) ∧ SavedOut m m' (InArr m.dmem (MOf m))

def Ret (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post m st.data

/-- The registers and frame every point keeps. -/
structure Fx (m d : MachineData) : Prop where
  rbx : reg d .rbx = BitVec.ofNat 64 (idxOf m / 65536)
  r14 : reg d .r14 = MOf m
  rbp : reg d .rbp = reg m .rbp
  r12 : reg d .r12 = reg m .r12
  r13 : reg d .r13 = reg m .r13
  rsp : rspOf d = F m + BitVec.ofNat 64 16
  words : WordsAt d.dmem (F m) (ws m)
  df : d.df = m.df

/-- The memory at the loop's head. -/
structure HdM (m : MachineData) (d : DataMem) : Prop where
  pg : PagesAt d (MOf m)
  used : usedAt d (MOf m) = idxOf m + 1
  wM : Mapped d (W 296 m) (stack + 304)
  mM : Mapped d (MOf m) 144
  aW : capAt d (MOf m) ≠ 0 → Apart (ptrAt d (MOf m)) (capAt d (MOf m) * 24) (W 296 m) (stack + 304)
  pW : ∀ j < lenAt d (MOf m), Apart (pptr d (MOf m) j) 1572864 (W 296 m) (stack + 304)

/-- At the fill's head, cells `0..t` of the fresh page `p` zero; `h` the memory at the loop's head. -/
structure Fl (m : MachineData) (h : DataMem) (p : BitVec 64) (t : Nat) (d : MachineData) : Prop where
  fx : Fx m d
  r15 : reg d .r15 = BitVec.ofNat 64 (lenAt h (MOf m))
  lt : lenAt h (MOf m) ≤ idxOf m / 65536
  hh : HdM m h
  rax : reg d .rax = p
  rcx : reg d .rcx = BitVec.ofNat 64 (24 * t)
  le : t ≤ 65536
  mm0 : d.zmms.get512 .mm0 = 0
  loc : WordsAt d.dmem (F m) [(40, BitVec.ofNat 64 65536), (48, p), (56, 0)]
  p0 : p ≠ 0
  nw : NoWrap p 1572864
  fresh : ∀ i < 1572864, h.get? (p + BitVec.ofNat 64 i) = none
  mp : Mapped d.dmem p 1572864
  pG : Apart p 1572864 base size
  lp : live d.dmem p = some 1572864
  lq : ∀ q, q ≠ p → live d.dmem q = live h q
  zero : ∀ i < 24 * t, d.dmem.get? (p + BitVec.ofNat 64 i) = some 0
  ext : Ext h d.dmem fun q => InRange base size q ∨ InRange (W 296 m) (stack + 296) q
  kept : Kept h d.dmem

/-- What the stack facts give as numbers. -/
structure Geo (m : MachineData) : Prop where
  hF : (F m).toNat = (rspOf m).toNat - 88
  hW : (W 296 m).toNat = (rspOf m).toNat - (stack + 296)
  h0 : stack + 296 ≤ (rspOf m).toNat
  w0 : (W 296 m).toNat + stack + 304 ≤ 2 ^ 64
  mN : (MOf m).toNat + 144 ≤ 2 ^ 64
  mW : (MOf m).toNat + 144 ≤ (W 296 m).toNat ∨ (W 296 m).toNat + stack + 304 ≤ (MOf m).toNat
  wG : (W 296 m).toNat + stack + 304 ≤ base.toNat ∨ base.toNat + size ≤ (W 296 m).toNat
  mG : (MOf m).toNat + 144 ≤ base.toNat ∨ base.toNat + size ≤ (MOf m).toNat
  b0 : base.toNat + size ≤ 2 ^ 64
  al : (rspOf m).toNat % 16 = 8
  fw : (F m).toNat = (W 296 m).toNat + stack + 208

theorem geo {m : MachineData} (hpre : Pre m) : Geo m := by
  have hs := hpre.stk
  have := hs.sp
  have w := hs.wNw
  have mW := hpre.mW
  have wG := hs.wG
  unfold NoWrap at w
  unfold Apart at mW wG
  simp only [← Nat.add_assoc] at w mW wG
  have hF : (F m).toNat = (rspOf m).toNat - 88 := by unfold F R; exact toNat_below (by omega)
  have hW : (W 296 m).toNat = (rspOf m).toNat - (stack + 296) := by
    have e : W 296 m = rspOf m - BitVec.ofNat 64 (stack + 296) := rfl
    rw [e, BitVec.toNat_sub, BitVec.toNat_ofNat]
    have := (rspOf m).isLt
    omega
  exact ⟨hF, hW, this, w, hpre.mN, mW, wG, hpre.mG, base_nw, hpre.al, by omega⟩

theorem frame_ok {m : MachineData} (hpre : Pre m) : Mapped m.dmem (F m) 96 ∧ NoWrap (F m) 96 := by
  obtain ⟨hF, hW, h0, w0, -⟩ := geo hpre
  exact part_ok hpre.stk.wMap hpre.stk.wNw (Kept.refl _) (by omega) (by omega)

omit [AllocModel] in
/-- A block whose bytes were not data memory is apart from data memory. -/
theorem apart_fresh {d : DataMem} {p b : BitVec 64} {n n' : Nat} (hnw : NoWrap p n) (hn : 0 < n) (hn' : 0 < n')
    (hfr : ∀ i < n, d.get? (p + BitVec.ofNat 64 i) = none) (hb : Mapped d b n') : Apart p n b n' :=
  apart_of_out hnw hn hn' fun i hi h => by
    obtain ⟨hi', hq⟩ := ExecPages.inRange_eq h
    have e := hfr _ hi'
    rw [hq] at e
    have := hb i hi
    rw [e] at this
    exact absurd this (by decide)

omit [AllocModel] in
theorem f88 (m : MachineData) : F m + BitVec.ofNat 64 88 = rspOf m := r_add 88 m

omit [AllocModel] in
theorem f96 (m : MachineData) : F m + BitVec.ofNat 64 96 = rspOf m + 8#64 := by
  rw [show BitVec.ofNat 64 96 = BitVec.ofNat 64 88 + 8#64 from rfl, ← BitVec.add_assoc, f88]

end

end

end X86.Pilot.ExecGrow
