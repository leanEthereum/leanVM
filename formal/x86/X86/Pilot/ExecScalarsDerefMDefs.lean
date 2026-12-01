module

public import X86.Pilot.ExecScalarsDerefDefs
public import X86.Pilot.ExecScalarsXorWalks
public import X86.Code.F.Execute_execute_scalars_3f9f3033
public import X86.Spec.Kit

/-!
# `cpu::execute::execute_scalars`: the `DEREF` mode's contracts, laws and cuts

`GPow::note(&mut g = RDI, n = RSI)` in the model's terms (`NoteSpec`, a hypothesis like `LogSpec`). The laws on the
`GPow`'s representation the `Pc` and `Fp` modes need (hypotheses like `GrowSkip`, to be discharged once `GRep` is
instantiated): a noted index is below the powers' length (`NoteLaw`), the powers are a block of the `GPow` at its
pointer and hold `S.pow` (`PowLaw`). `MK`: what the mode's cuts keep (`a1`, `a2`, `a3` as `XK` and in frame word 416,
R12, frame word 8). The cuts: `MP` (507, `Pc`), `MPn` (511, after `note`), `MF` (770, `Fp`), `MFn` (774), `MC`
(784, `Cell`), `MQ` (849, after the mode's `put`). `DerefCellOk`: the `Cell` mode, from `MC` to `DQ`.
-/

namespace X86.Pilot.ExecScalarsDerefM

open X86 X86.Alloc X86.AllocModel X86.Pilot.ExecPages X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsCuts X86.Pilot.ExecScalarsMemSpec
open X86.Pilot.ExecScalarsGSpec X86.Pilot.ExecScalarsXorDefs X86.Pilot.ExecScalarsDerefDefs X86.Pilot.ExecScalarsCongr

@[expose] public section

/-- `GPow::note`. -/
def noteL : Label := "_RNvMs_NtNtCs6aX68PUoJQI_19stable_lean_vm_core3cpu5hintsNtB4_4GPow4note"

/-- The powers' length, the `GPow`'s word at 16. -/
def lenG (d : DataMem) (g : BitVec 64) : Nat := (word d (at' g 16)).toNat

/-- The powers' pointer, the `GPow`'s word at 8. -/
def ptrG (d : DataMem) (g : BitVec 64) : BitVec 64 := word d (at' g 8)

variable [AllocModel] {S : Sem}

/-- `note(&mut g = RDI, n = RSI)`, `n < 2^30` (`grow_to`'s assertion). -/
def NotePre (GR : GRep S) (m : MachineData) : Prop := GCallAt GR m (reg m .rdi) ∧ (reg m .rsi).toNat < 2 ^ 30

/-- The model's `note`. -/
def NotePost (GR : GRep S) (m m' : MachineData) : Prop :=
  GEff GR m.dmem m'.dmem (reg m .rdi) (Win m) (S.note (GR.dec m.dmem (reg m .rdi)) (reg m .rsi).toNat) ∧ Regs m m'

/-- **`GPow::note`'s contract**, a hypothesis of the `DEREF` arm. -/
def NoteSpec [XHostV] (GR : GRep S) : Prop := Spec (Labels.label noteL) (NotePre GR) (NotePost GR)

/-- A noted index is below the powers' length. -/
def NoteLaw (GR : GRep S) : Prop := ∀ d g x n, GR.ok d g → GR.dec d g = S.note x n → n < lenG d g

/-- The powers are a block of the `GPow` at its pointer, and hold `S.pow`. -/
def PowLaw (GR : GRep S) : Prop := ∀ d g, GR.ok d g → (∃ b ∈ GR.blk d g, b.1 = ptrG d g ∧ 8 * lenG d g ≤ b.2) ∧
  ∀ n < lenG d g, word d (ptrG d g + BitVec.ofNat 64 (8 * n)) = S.pow (GR.dec d g) n

variable [XHostV] (GR : GRep S)

/-- **What the mode's cuts keep**, the `Mem` at `mw`, the `GPow` at `g`. -/
structure MK (m : MachineData) (s : StW S.G) (a1 a2 a3 : Nat) (mw : MemW) (g : S.G) (st : MachineState) : Prop where
  bd : Body GR m st
  dec : DecAt GR m st.data.dmem (mw, g, s.adv) (trCounted s)
  jt : JtOk m
  kp : XK m s a1 a2 a3 st
  r12 : reg st.data .r12 = BitVec.ofNat 64 a2
  r15 : reg st.data .r15 = at' (Fr m) 64
  w416 : word st.data.dmem (at' (Fr m) 416) = BitVec.ofNat 64 a1
  w8 : word st.data.dmem (at' (Fr m) 8) = BitVec.ofNat 64 a3

/-- The frame words `MK` names, but the `u32` at 60. -/
def mkW : List Nat := [8, 48, 416, 424, 504]

variable {GR}

theorem MK.mv {m : MachineData} {s : StW S.G} {a1 a2 a3 : Nat} {mw mw' : MemW} {g g' : S.G} {st st' : MachineState}
    (h : MK GR m s a1 a2 a3 mw g st) (bd : Body GR m st')
    (dec : DecAt GR m st'.data.dmem (mw', g', s.adv) (trCounted s))
    (hag : ∀ o ∈ mkW, Agree st.data.dmem st'.data.dmem (at' (Fr m) o) 8)
    (h60 : Agree st.data.dmem st'.data.dmem (at' (Fr m) 60) 4)
    (hr : ∀ q ∈ [Reg64.r12, .r14, .r15], reg st'.data q = reg st.data q) : MK GR m s a1 a2 a3 mw' g' st' := by
  have kp := h.kp
  refine ⟨bd, dec, h.jt, ⟨(hr .r14 (by simp)).trans kp.r14, ((hag 48 (by decide)).wd (by decide)).trans kp.w48, ?_,
    ⟨((hag 424 (by decide)).wd (by decide)).trans kp.sv.1, ((hag 504 (by decide)).wd (by decide)).trans kp.sv.2⟩,
    kp.ok, kp.a28, kp.b28, kp.c28, kp.pc1⟩, (hr .r12 (by simp)).trans h.r12, (hr .r15 (by simp)).trans h.r15,
    ((hag 416 (by decide)).wd (by decide)).trans h.w416, ((hag 8 (by decide)).wd (by decide)).trans h.w8⟩
  unfold u32
  rw [h60.wdN (Nat.le_refl 4)]
  exact kp.w60

variable (GR)

/-- **`Pc`'s `note`** (507): `pc` in RBX. -/
structure MP (k : Nat) (m : MachineData) (s : StW S.G) (a1 a2 a3 : Nat) (mw : MemW) (g : S.G) (st : MachineState) :
    Prop where
  pc : st.pc = Host.addrOf (k + 507)
  kk : MK GR m s a1 a2 a3 mw g st
  rbx : reg st.data .rbx = BitVec.ofNat 64 s.pc
  lt : s.pc < (ctx m).nops

/-- **After `Pc`'s `note`** (511): `pc` in RBX, `pc + 2` in R13. -/
structure MPn (k : Nat) (m : MachineData) (s : StW S.G) (a1 a2 a3 : Nat) (mw : MemW) (g : S.G) (st : MachineState) :
    Prop where
  pc : st.pc = Host.addrOf (k + 511)
  kk : MK GR m s a1 a2 a3 mw g st
  rbx : reg st.data .rbx = BitVec.ofNat 64 s.pc
  r13 : reg st.data .r13 = BitVec.ofNat 64 (s.pc + 2)

/-- **`Fp`'s `note`** (770): `fp` in RBP. -/
structure MF (k : Nat) (m : MachineData) (s : StW S.G) (a1 a2 a3 : Nat) (mw : MemW) (g : S.G) (st : MachineState) :
    Prop where
  pc : st.pc = Host.addrOf (k + 770)
  kk : MK GR m s a1 a2 a3 mw g st
  rbp : reg st.data .rbp = BitVec.ofNat 64 s.fp

/-- **After `Fp`'s `note`** (774). -/
structure MFn (k : Nat) (m : MachineData) (s : StW S.G) (a1 a2 a3 : Nat) (mw : MemW) (g : S.G) (st : MachineState) :
    Prop where
  pc : st.pc = Host.addrOf (k + 774)
  kk : MK GR m s a1 a2 a3 mw g st
  rbp : reg st.data .rbp = BitVec.ofNat 64 s.fp

/-- **`Cell`** (784). -/
structure MC (k : Nat) (m : MachineData) (s : StW S.G) (a1 a2 a3 : Nat) (mw : MemW) (g : S.G) (st : MachineState) :
    Prop where
  pc : st.pc = Host.addrOf (k + 784)
  kk : MK GR m s a1 a2 a3 mw g st

/-- **After the mode's `put`** (849): `Ok(())`, the `Mem`'s address in RBP. -/
structure MQ (k : Nat) (m : MachineData) (s : StW S.G) (a1 a2 a3 : Nat) (mw : MemW) (g : S.G) (st : MachineState) :
    Prop where
  pc : st.pc = Host.addrOf (k + 849)
  kk : MK GR m s a1 a2 a3 mw g st
  rax : reg st.data .rax = 0
  rbp : reg st.data .rbp = at' (Fr m) 272

/-- **The `Cell` mode**: `put` one cell's word to the other, or link them. -/
def DerefCellOk (k : Nat) : Prop :=
  ∀ m s st a1 a2 a3 mw g mq gq, MC GR k m s a1 a2 a3 mw g st → derefMode S s.pc s.fp a2 a3 0 mw g = .ok (mq, gq) →
    Eventually stepX (DQ GR k m s a1 a2 a3 mq gq) st

end

end X86.Pilot.ExecScalarsDerefM
