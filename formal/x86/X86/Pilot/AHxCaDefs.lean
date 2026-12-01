module

public import X86.Pilot.AHxCaWalks
public import X86.Pilot.AHxLcTail
public import X86.Pilot.GPowExtDefs

/-!
# `cpu::execute::apply_hint`, arm 5 (`CellAddress`): the contract

`RHint::CellAddress { ptr, cell }` (the `u32`s at `h + 4` for `ptr`, `h + 8` for `cell`): `c = cell_at(fp, cell)?`,
`g.grow_to(c)` (`GPow::extend(c)` when the powers stop below `c`), then `m.put(cell_at(fp, ptr)?, (g^c, 0))` as a tail
call. The power is the model's (`pv`: `GPowX.powM` from the entry's powers, the entry's own below their length).
`BP`: the hint, the `Mem` (`MemAt N`), the `GPow` (`GPowOk`, apart from the arm's window, its headers and the blocks
`extend` may free apart from the `Mem`, the coarse map's length as `extend` needs), `put` defined. `Q`: past
`MAX_CELLS` for `c` a box; without `extend`, `OkC` from the entry; with it, `extend`'s call and return and `OkC` from
its return (a `GPow` callee frees and allocates its own blocks, so no `MemEff` from the entry holds across it).
`OkC`: past `MAX_CELLS` for `fp + ptr` a box after the reference memory, else `Ok` and the model's `put`.
-/

namespace X86.Pilot.AHxCa

open X86 X86.Sym X86.Code.F.Execute_apply_hint_73260f48 X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.ApplyHint
  X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsMemSpec X86.Pilot.ExecScalarsDec
  X86.Pilot.ExecScalarsCuts X86.Pilot.PutModel X86.Pilot.AHxInv X86.Pilot.ExecPages X86.Pilot.ExtKit
open X86.Pilot.PBits (MemAt WinN)
open X86.Pilot.AHxLimb (N)
open X86.Pilot.AHxBd (BoxM withMem)

@[expose] public section

def ptW (m : MachineData) : BitVec 64 := wordN m.dmem (reg m .rdi + BitVec.ofNat 64 4) 4
def ceW (m : MachineData) : BitVec 64 := wordN m.dmem (reg m .rdi + BitVec.ofNat 64 8) 4
/-- The `GPow`. -/
def gOf (m : MachineData) : BitVec 64 := reg m .rcx
/-- The cell `c = fp + cell` and the destination `fp + ptr`. -/
def cc (m : MachineData) : Nat := fpOf m + (ceW m).toNat
def cd (m : MachineData) : Nat := fpOf m + (ptW m).toNat

/-- `g^c` from the entry's powers. -/
def pv (m : MachineData) : BitVec 64 := GPowX.powM (GPowX.pw m.dmem (gOf m)) (lenW m.dmem (gOf m)) (cc m)
def xv (m : MachineData) : W2 := (pv m, 0#64)

section
variable [AllocModel]

/-- `extend`'s call: at RSP `R 208 m`, `(g, c)`, memory the entry's outside the arm's window. -/
structure ECall (m d : MachineData) : Prop where
  rsp : rspOf d = R 208 m
  rdi : reg d .rdi = gOf m
  rsi : reg d .rsi = BitVec.ofNat 64 (cc m)
  so : SameOutside m.dmem d.dmem (WinN N m)
  kp : Kept m.dmem d.dmem
  df : d.df = false

/-- The arm's own precondition: see the module doc. -/
structure BP (m : MachineData) : Prop where
  hMap : Mapped m.dmem (reg m .rdi) 12
  hNw : NoWrap (reg m .rdi) 12
  fh : Apart (R 208 m) 216 (reg m .rdi) 12
  hg : Apart (reg m .rdi) 12 (gOf m) 88
  mem : MemAt N m (MOf m)
  gp : GPowX.GPowOk m.dmem (gOf m)
  aw : GPowX.Away m.dmem (gOf m) (W N m) (stack + N + 8)
  cl : GPowX.mL m.dmem (gOf m + BitVec.ofNat 64 56) < 2 ^ 36
  sep : ∀ q, InRange (gOf m) 88 q ∨ GPowX.Fr m.dmem (gOf m) q →
    ¬InRange (MOf m) 144 q ∧ ¬InMem m.dmem (MOf m) q
  fit : cc m < 2 ^ 28 → cd m < 2 ^ 28 → putE (memOf m.dmem (MOf m)) (cd m) (xv m) ≠ none

/-- From the reference memory `e`: see the module doc. -/
def OkC (m : MachineData) (e : DataMem) (m' : MachineData) : Prop :=
  (2 ^ 28 ≤ cd m → BoxM m (withMem m e) m' (reg m' .rax) 6) ∧
  (cd m < 2 ^ 28 → ∀ mw, (memOf m.dmem (MOf m)).put (cd m) (xv m) = .ok mw →
    reg m' .rax = 0 ∧ MemEff e m'.dmem (MOf m) (WinN N m) mw)

/-- The postcondition: see the module doc. -/
def Q (m m' : MachineData) : Prop :=
  (2 ^ 28 ≤ cc m → BoxM m m m' (reg m' .rax) 6) ∧
    (cc m < 2 ^ 28 → cc m < lenW m.dmem (gOf m) → OkC m m.dmem m') ∧
    (cc m < 2 ^ 28 → lenW m.dmem (gOf m) ≤ cc m → ∃ d e : MachineData, ECall m d ∧ GPowX.Post d e ∧
      memOf e.dmem (MOf m) = memOf m.dmem (MOf m) ∧ OkC m e.dmem m') ∧ Regs m m'

section
variable [XHostV]

/-- The arm's return with its postcondition. -/
def Ret (m : MachineData) (s : MachineState) : Prop := s.pc = retOf m ∧ rspOf s.data = rspOf m + 8#64 ∧ Q m s.data

/-- The reference memory `e` the tail runs from: the `Mem`'s facts and model, the `GPow`'s header, the power `g^c`
there, outside the arm's window, `put` defined. -/
structure LCa (m : MachineData) (e : DataMem) : Prop where
  mem : MemAt N (withMem m e) (MOf m)
  mo : memOf e (MOf m) = memOf m.dmem (MOf m)
  gM : Mapped e (gOf m) 24
  pM : Mapped e (ptrW e (gOf m) + BitVec.ofNat 64 (8 * cc m)) 8
  pN : NoWrap (ptrW e (gOf m) + BitVec.ofNat 64 (8 * cc m)) 8
  pW : ∀ i < 8, ¬WinN N m (ptrW e (gOf m) + BitVec.ofNat 64 (8 * cc m) + BitVec.ofNat 64 i)
  pv : word e (ptrW e (gOf m) + BitVec.ofNat 64 (8 * cc m)) = pv m
  fit : cd m < 2 ^ 28 → putE (memOf m.dmem (MOf m)) (cd m) (xv m) ≠ none

/-- The point 457: the registers, the frame's words, memory changed since `e` in the window only. -/
structure H457 (k : Nat) (m : MachineData) (e : DataMem) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 457)
  rsp : rspOf st.data = R 208 m + BitVec.ofNat 64 8
  rbx : reg st.data .rbx = BitVec.ofNat 64 (fpOf m)
  r12 : reg st.data .r12 = ptW m
  r15 : reg st.data .r15 = BitVec.ofNat 64 (cc m)
  clt : cc m < 2 ^ 28
  rcx : reg st.data .rcx = gOf m
  rbp : reg st.data .rbp = MOf m
  ws : WordsAt st.data.dmem (R 208 m) (ApplyHint.ws m)
  df : st.data.df = m.df
  so : SameOutside e st.data.dmem (WinN N m)
  kp : Kept e st.data.dmem

/-- The tail's return with `OkC`. -/
def CRet (m : MachineData) (e : DataMem) (s : MachineState) : Prop :=
  s.pc = retOf m ∧ rspOf s.data = rspOf m + 8#64 ∧ OkC m e s.data ∧ Regs m s.data

end

end

end

end X86.Pilot.AHxCa
