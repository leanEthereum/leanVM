module

public import X86.Pilot.ReadOwnWalks
public import X86.Pilot.ExecAtDefs

/-!
# `cpu::execute::Mem::read`: the contract, the cuts' facts

`read(&mut self, cell: u32) -> F128` (`crates/stable_prover/lean_vm_core/src/cpu/execute.rs`): `at(cell)` (the pages
grown, the array maybe moved), the cell's value returned; a cell not yet `Written` (2) becomes so and `cell` is pushed
on `self.reads` (a `Vec<u32>` at 104, `grow_one` when full). `self` at RDI, the cell in ESI.

The caller's blocks the function may move are the pages' array and the reads' block (`X`): the cuts run over the entry
with them erased (`m0'`), so `at` moving the array and `grow_one` moving the block are frees of bytes not data memory
at that entry, and the contract's frame and `SavedOut` name `X`.
-/

namespace X86.Pilot.ReadOwn

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.ExecPages

@[expose] public section

def MOf (m : MachineData) : BitVec 64 := reg m .rdi
def cOf (m : MachineData) : Nat := (reg m .rsi).toNat % 2 ^ 32
/-- The reads' header. -/
def RV (m : MachineData) : BitVec 64 := MOf m + BitVec.ofNat 64 104
/-- The reads' block. -/
def InRd (d : DataMem) (v : BitVec 64) : BitVec 64 → Prop := InRange (ptrAt d v) (blkAt d v 4)
/-- The caller's blocks the function may move or free: the pages' array, the reads' block. -/
def X (m : MachineData) (q : BitVec 64) : Prop := InArr m.dmem (MOf m) q ∨ InRd m.dmem (RV m) q
/-- The entry the cuts run over. -/
noncomputable def m0' (m : MachineData) : MachineData := eraseM m (X m)
/-- Cell `c`'s address in `d`. -/
def cellOf (m : MachineData) (d : DataMem) : BitVec 64 := cellAddr d (MOf m) (cOf m)
/-- Element `j` of a `u32` vector at `p`. -/
def u32At (d : DataMem) (p : BitVec 64) (j : Nat) : BitVec 64 := wordN d (p + BitVec.ofNat 64 (4 * j)) 4

section
variable [AllocModel]

/-- The precondition: the stack `at` needs below the frame (`Stk 376`), aligned as at a call; `self`'s 144 bytes, the
pages and the array as `at` asks them, apart from the stack; the reads a vector of `u32`, its block apart from `self`,
the stack, the array and the pages; `grow_one`'s layout bound. -/
structure Pre (m : MachineData) : Prop where
  stk : Stk 376 m
  al : (rspOf m).toNat % 16 = 8
  mM : Mapped m.dmem (MOf m) 144
  mN : NoWrap (MOf m) 144
  mG : Apart (MOf m) 144 base size
  mW : Apart (MOf m) 144 (W 376 m) (stack + 384)
  pg : PagesAt m.dmem (MOf m)
  used : UsedOk m.dmem (MOf m)
  aW : capAt m.dmem (MOf m) ≠ 0 → Apart (ptrAt m.dmem (MOf m)) (capAt m.dmem (MOf m) * 24) (W 376 m) (stack + 384)
  pW : ∀ j < lenAt m.dmem (MOf m), Apart (pptr m.dmem (MOf m) j) 1572864 (W 376 m) (stack + 384)
  rv : VecAt m.dmem (RV m) 4
  rM : capAt m.dmem (RV m) ≠ 0 → Apart (ptrAt m.dmem (RV m)) (capAt m.dmem (RV m) * 4) (MOf m) 144
  rW : capAt m.dmem (RV m) ≠ 0 → Apart (ptrAt m.dmem (RV m)) (capAt m.dmem (RV m) * 4) (W 376 m) (stack + 384)
  rA : capAt m.dmem (RV m) ≠ 0 → capAt m.dmem (MOf m) ≠ 0 →
    Apart (ptrAt m.dmem (RV m)) (capAt m.dmem (RV m) * 4) (ptrAt m.dmem (MOf m)) (capAt m.dmem (MOf m) * 24)
  rP : capAt m.dmem (RV m) ≠ 0 → ∀ j < lenAt m.dmem (MOf m),
    Apart (ptrAt m.dmem (RV m)) (capAt m.dmem (RV m) * 4) (pptr m.dmem (MOf m) j) 1572864
  fit : lenAt m.dmem (RV m) = capAt m.dmem (RV m) → ncap 4 (capAt m.dmem (RV m)) * 4 ≤ 2 ^ 63 - 4

/-- The reads after a push of the cell: still a vector, one longer, its old elements, then the cell. -/
def Pushed (m : MachineData) (d' : DataMem) : Prop :=
  VecAt d' (RV m) 4 ∧ lenAt d' (RV m) = lenAt m.dmem (RV m) + 1 ∧
    (∀ j < lenAt m.dmem (RV m), u32At d' (ptrAt d' (RV m)) j = u32At m.dmem (ptrAt m.dmem (RV m)) j) ∧
    u32At d' (ptrAt d' (RV m)) (lenAt m.dmem (RV m)) = BitVec.ofNat 64 (cOf m)

/-- The bytes the function may change: `at`'s in `self`, the reads' header, the cell, the caller's blocks, bytes not
data memory at the entry, the registry, the stack below the return address. -/
def Fr (m : MachineData) (d : DataMem) (q : BitVec 64) : Prop :=
  InRange (MOf m) 24 q ∨ InRange (RV m) 32 q ∨ InRange (cellOf m d) 21 q ∨ X m q ∨ m.dmem.get? q = none ∨
    InRange base size q ∨ InRange (W 376 m) (stack + 376) q

/-- The postcondition: some `d`, the pages as `at` leaves them; the cell's value returned; a written cell leaves the
reads as they were, any other is written and pushed; the frame, `SavedOut` outside the caller's blocks. -/
def Post (m m' : MachineData) : Prop :=
  ∃ d : DataMem, Grown m.dmem d (MOf m) ∧ usedAt d (MOf m) = max (usedAt m.dmem (MOf m)) (cOf m + 1) ∧
    UsedOk d (MOf m) ∧ cOf m / 65536 < lenAt d (MOf m) ∧
    reg m' .rax = word d (cellOf m d) ∧ reg m' .rdx = word d (cellOf m d + BitVec.ofNat 64 8) ∧
    (wordN d (cellOf m d + BitVec.ofNat 64 20) 1 = BitVec.ofNat 64 2 →
      ∀ i < 24, m'.dmem.get? (RV m + BitVec.ofNat 64 i) = m.dmem.get? (RV m + BitVec.ofNat 64 i)) ∧
    (wordN d (cellOf m d + BitVec.ofNat 64 20) 1 ≠ BitVec.ofNat 64 2 →
      wordN m'.dmem (cellOf m d + BitVec.ofNat 64 20) 1 = BitVec.ofNat 64 2 ∧ Pushed m m'.dmem) ∧
    SameOutside m.dmem m'.dmem (Fr m d) ∧ SavedOut m m' (X m)

/-! ## The cuts' facts -/

/-- What `at` gives: the pages grown, `used`, the cell's page there. -/
structure AtFacts (m : MachineData) (d : DataMem) : Prop where
  gr : Grown m.dmem d (MOf m)
  used : usedAt d (MOf m) = max (usedAt m.dmem (MOf m)) (cOf m + 1)
  uok : UsedOk d (MOf m)
  lt : cOf m / 65536 < lenAt d (MOf m)

/-- Back from `at`: the cell (ghost 18); the reads' header and block as at the entry, the block live and apart from
the cell. -/
structure FA (m : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  af : AtFacts m d.dmem
  cell : g 18 = cellOf m d.dmem
  hd : ∀ i < 24, d.dmem.get? (RV m + BitVec.ofNat 64 i) = m.dmem.get? (RV m + BitVec.ofNat 64 i)
  el : ∀ i < blkAt m.dmem (RV m) 4, d.dmem.get? (ptrAt m.dmem (RV m) + BitVec.ofNat 64 i) =
    m.dmem.get? (ptrAt m.dmem (RV m) + BitVec.ofNat 64 i)
  lv : capAt m.dmem (RV m) ≠ 0 → live d.dmem (ptrAt m.dmem (RV m)) = some (capAt m.dmem (RV m) * 4)
  bc : capAt m.dmem (RV m) ≠ 0 → Apart (ptrAt m.dmem (RV m)) (capAt m.dmem (RV m) * 4) (g 18) 21

/-- The regions of `cA` and `cG`: the frame, `self`, the cell. -/
def rgs (m : MachineData) (g : Nat → BitVec 64) : List (BitVec 64 × Nat) :=
  [(rspOf m - BitVec.ofNat 64 48, 56), (MOf m, 144), (g 18, 21)]

/-- The reads at the store: the length the entry's, room for one more, the old elements, the block live, data memory,
not data memory at the erased entry and in no region of `cG`. -/
structure Room (m : MachineData) (g : Nat → BitVec 64) (d : DataMem) : Prop where
  len : lenAt d (RV m) = lenAt m.dmem (RV m)
  g20 : g 20 = BitVec.ofNat 64 (lenAt m.dmem (RV m))
  lt : lenAt m.dmem (RV m) < capAt d (RV m)
  cok : capAt d (RV m) * 4 < 2 ^ 63
  p0 : ptrAt d (RV m) ≠ 0
  live : live d (ptrAt d (RV m)) = some (capAt d (RV m) * 4)
  map : Mapped d (ptrAt d (RV m)) (capAt d (RV m) * 4)
  nw : NoWrap (ptrAt d (RV m)) (capAt d (RV m) * 4)
  gA : Apart (ptrAt d (RV m)) (capAt d (RV m) * 4) base size
  el : ∀ j < lenAt m.dmem (RV m), u32At d (ptrAt d (RV m)) j = u32At m.dmem (ptrAt m.dmem (RV m)) j
  fr : ∀ q, InRange (ptrAt d (RV m)) (capAt d (RV m) * 4) q → (m0' m).dmem.get? q = none ∧ ¬InRegs (rgs m g) q

/-- At `cG`, given `at`'s memory `dA`: the cell's value, not written there; the cell written now, the reads with
room. -/
structure FGd (m : MachineData) (g : Nat → BitVec 64) (d : MachineData) (dA : DataMem) : Prop where
  af : AtFacts m dA
  cell : g 18 = cellOf m dA
  v0 : g 24 = word dA (g 18)
  v1 : g 25 = word dA (g 18 + BitVec.ofNat 64 8)
  nw : wordN dA (g 18 + BitVec.ofNat 64 20) 1 ≠ BitVec.ofNat 64 2
  sb : wordN d.dmem (g 18 + BitVec.ofNat 64 20) 1 = BitVec.ofNat 64 2
  room : Room m g d.dmem

def FG (m : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop := ∃ dA, FGd m g d dA

/-- At `cD`: `cG`'s facts and the slot. -/
def FD (m : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  FG m g d ∧ g 23 = ptrAt d.dmem (RV m) + BitVec.ofNat 64 (4 * lenAt m.dmem (RV m))

/-! ## The stack -/

theorem geo {m : MachineData} (hpre : Pre m) :
    (W 376 m).toNat = (rspOf m).toNat - (stack + 376) ∧ stack + 376 ≤ (rspOf m).toNat ∧
      (W 376 m).toNat + (stack + 384) ≤ 2 ^ 64 := by
  have h := hpre.stk.sp
  have w := hpre.stk.wNw
  unfold NoWrap at w
  exact ⟨hpre.stk.nat.1, h, w⟩

theorem win_eq (m : MachineData) : winBase m 48 328 = W 376 m := by
  unfold winBase W
  rw [show stack + 328 + 48 = stack + 376 by omega]

/-- The window and the frame. -/
theorem allocWin {m : MachineData} (hpre : Pre m) : AllocWin m 48 328 := by
  have g2 := hpre.stk.sp
  have e1 : stack + 328 + 48 = stack + 376 := Nat.add_assoc _ _ _
  have e2 : stack + 328 + 48 + 8 = stack + 376 + 8 := by rw [e1]
  refine ⟨by rw [e1]; exact g2, by rw [win_eq]; exact hpre.stk.wMap.mono (by omega), ?_, ?_,
    hpre.stk.df⟩
  · rw [win_eq, e2]
    exact hpre.stk.wNw
  · rw [win_eq, e2]
    exact hpre.stk.wG

end

end

end X86.Pilot.ReadOwn
