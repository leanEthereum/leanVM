module

public import X86.Pilot.ReadOwn

/-!
# `cpu::execute::Mem::read`: a postcondition relative to `at`'s memory

`Post` frames the call against the entry only, so the bytes `at` adds (new pages) are free in it. `PostD` adds, for
the memory `d` back from `at`: the facts `at` gives, the value, the reads as at the entry in `d`, and the change from
`d` (`Ext`): only the cell's state byte, the reads' header and blocks, the registry and the stack change (`FrD`); the
reads' block the entry's or, grown from full, `ncap` elements of the entry's block's bytes or bytes not data memory
in `d` (`BlkD`); every live block of `d` outside the entry's reads still live (`LiveD`).
-/

namespace X86.Pilot.ReadOwn

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.ExecPages

@[expose] public section

variable [AllocModel]

/-- The bytes that may change from `at`'s memory `d` to `d'`. -/
def FrD (m : MachineData) (d d' : DataMem) (q : BitVec 64) : Prop :=
  InRange (cellOf m d + BitVec.ofNat 64 20) 1 q ∨ InRange (RV m) 24 q ∨ InRd d' (RV m) q ∨ InRd m.dmem (RV m) q ∨
    InRange base size q ∨ InRange (W 376 m) (stack + 384) q

/-- The reads' block in `d'`: the entry's, or grown from full to `ncap` elements, each byte the entry block's or not
data memory in `d`. -/
def BlkD (m : MachineData) (d d' : DataMem) : Prop :=
  (ptrAt d' (RV m) = ptrAt m.dmem (RV m) ∧ capAt d' (RV m) = capAt m.dmem (RV m)) ∨
    (lenAt m.dmem (RV m) = capAt m.dmem (RV m) ∧ capAt d' (RV m) = ncap 4 (capAt m.dmem (RV m)) ∧
      ∀ i < capAt d' (RV m) * 4, InRd m.dmem (RV m) (ptrAt d' (RV m) + BitVec.ofNat 64 i) ∨
        d.get? (ptrAt d' (RV m) + BitVec.ofNat 64 i) = none)

/-- Every live block of `d` outside the entry's reads still live in `d'`. -/
def LiveD (m : MachineData) (d d' : DataMem) : Prop :=
  ∀ q n, 0 < n → live d q = some n → Mapped d q n → (∀ i < n, ¬InRd m.dmem (RV m) (q + BitVec.ofNat 64 i)) →
    live d' q = some n

/-- The change from `at`'s memory `d` to `d'`. -/
structure Ext (m : MachineData) (d d' : DataMem) : Prop where
  fr : SameOutside d d' (FrD m d d')
  blk : BlkD m d d'
  live : LiveD m d d'

/-- The reads' header and block in `d` as at the entry. -/
structure RdEq (m : MachineData) (d : DataMem) : Prop where
  hd : ∀ i < 24, d.get? (RV m + BitVec.ofNat 64 i) = m.dmem.get? (RV m + BitVec.ofNat 64 i)
  el : ∀ i < blkAt m.dmem (RV m) 4, d.get? (ptrAt m.dmem (RV m) + BitVec.ofNat 64 i) =
    m.dmem.get? (ptrAt m.dmem (RV m) + BitVec.ofNat 64 i)

/-- `cG`'s facts with the change from `at`'s memory. -/
def FG2 (m : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ dA, FGd m g d dA ∧ Ext m dA d.dmem ∧ RdEq m dA

/-- `cD`'s facts with the change from `at`'s memory. -/
def FD2 (m : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  FG2 m g d ∧ g 23 = ptrAt d.dmem (RV m) + BitVec.ofNat 64 (4 * lenAt m.dmem (RV m))

theorem FG2.fg {m : MachineData} {g : Nat → BitVec 64} {d : MachineData} (h : FG2 m g d) : FG m g d :=
  let ⟨dA, hF, _, _⟩ := h
  ⟨dA, hF⟩

theorem FD2.fd {m : MachineData} {g : Nat → BitVec 64} {d : MachineData} (h : FD2 m g d) : FD m g d :=
  ⟨h.1.fg, h.2⟩

/-- The postcondition's facts for `at`'s memory `d`. -/
structure PostX (m m' : MachineData) (d : DataMem) : Prop where
  af : AtFacts m d
  rd : RdEq m d
  rax : reg m' .rax = word d (cellOf m d)
  rdx : reg m' .rdx = word d (cellOf m d + BitVec.ofNat 64 8)
  st2 : wordN m'.dmem (cellOf m d + BitVec.ofNat 64 20) 1 = BitVec.ofNat 64 2
  wr : wordN d (cellOf m d + BitVec.ofNat 64 20) 1 = BitVec.ofNat 64 2 → m'.dmem = d
  nw : wordN d (cellOf m d + BitVec.ofNat 64 20) 1 ≠ BitVec.ofNat 64 2 → Pushed m m'.dmem
  ext : Ext m d m'.dmem

/-- **The stronger postcondition**: `Post`, and `PostX` for some memory back from `at`. -/
def PostD (m m' : MachineData) : Prop := Post m m' ∧ ∃ d, PostX m m' d

theorem PostD.post {m m' : MachineData} (h : PostD m m') : Post m m' := h.1

/-! ## Helpers -/

omit [AllocModel] in
/-- Bytes `[lo, hi)` of a range that does not wrap, as a range from `b + lo`. -/
theorem inRange_of_lim {b q : BitVec 64} {n lo hi k : Nat} (hb : NoWrap b n) (hhi : hi ≤ n) (hk : lo + k = hi)
    (h1 : b.toNat + lo ≤ q.toNat) (h2 : q.toNat < b.toNat + hi) : InRange (b + BitVec.ofNat 64 lo) k q := by
  unfold NoWrap at hb
  rw [inRange_add_iff (by omega)]
  omega

/-- `Ext` through equal memory. -/
theorem Ext.congr {m : MachineData} {d d1 d2 : DataMem} (h : Ext m d d1) (he : d2 = d1) : Ext m d d2 := by
  subst he
  exact h

end

end X86.Pilot.ReadOwn
