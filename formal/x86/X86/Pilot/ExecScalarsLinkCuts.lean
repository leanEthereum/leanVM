module

public import X86.Pilot.ExecScalarsDerefMDefs
public import X86.Pilot.ExecScalarsJumpCuts
public import X86.Pilot.ExecScalarsXorWalks
public import X86.Code.F.Execute_execute_scalars_3f9f3033
public import X86.Spec.Kit
public import X86.Pilot.ExecScalarsXorStep1
public import X86.Sym
public import X86.Pilot.ExecScalarsXorStep4
public import X86.Pilot.ExecScalarsFetchEnv
public import X86.Pilot.ExecScalarsGKeep2
public import X86.Pilot.ExecScalarsPutLink
public import X86.Pilot.ExecScalarsCellCall
public import X86.Pilot.ExecScalarsBackCuts
public import X86.Pilot.ExecScalarsLinkModel
public import X86.Pilot.ExecScalarsLinkSpec

/-!
# `cpu::execute::execute_scalars`: the link's cuts

`LK`: what every cut of the link keeps (`Body`, the decoded structures with the `Mem` at `mw`, the `DEREF`'s frame
words, the pairs at 80 to 96, `a2` at 16). Turn `j` links `tx j` to `ty j` from the `Mem` `tm j` (`mw0`, then
`link1 mw0 a2 a3`). The cuts: `LT` (935, the turn's head), `LA` (941, after `Mem::at`), `LB` (944, the state byte),
`LC` (950, after `get_or_insert`), `LD` (958, a new chain with room), `LE` (963), `LF` (969, the edges with room),
`LG` (989, the chain without an edge), `LH` (986, its last edge below the new one).
-/

namespace X86.Pilot.ExecScalarsLink

open X86 X86.Alloc X86.AllocModel X86.Pilot.ExecPages X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsCuts X86.Pilot.ExecScalarsMemSpec
open X86.Pilot.ExecScalarsXorDefs X86.Pilot.ExecScalarsDerefDefs X86.Pilot.ExecScalarsCongr

@[expose] public section

/-- Turn `j`'s cell. -/
def tx (a2 a3 j : Nat) : Nat := if j = 0 then a2 else a3
/-- Turn `j`'s other cell. -/
def ty (a2 a3 j : Nat) : Nat := if j = 0 then a3 else a2
/-- Turn `j`'s `Mem` at its head. -/
def tm (mw0 : MemW) (a2 a3 j : Nat) : MemW := if j = 0 then mw0 else mw0.link1 a2 a3

/-- The turn and the link's guards. -/
def TG (mw0 : MemW) (a2 a3 j : Nat) : Prop := j ≤ 1 ∧ mw0.link1Ok a2 ∧ (mw0.link1 a2 a3).link1Ok a3

theorem TG.ok {mw0 : MemW} {a2 a3 j : Nat} (h : TG mw0 a2 a3 j) : (tm mw0 a2 a3 j).link1Ok (tx a2 a3 j) := by
  unfold tm tx
  by_cases e : j = 0 <;> simp only [e, ↓reduceIte]
  · exact h.2.1
  · exact h.2.2

variable [AllocModel] [XHostV] {S : Sem} (GR : GRep S)

/-- **What the link's cuts keep**, the `Mem` at `mw`. -/
structure LK (m : MachineData) (s : StW S.G) (a1 a2 a3 : Nat) (mw : MemW) (g : S.G) (st : MachineState) : Prop where
  bd : Body GR m st
  dec : DecAt GR m st.data.dmem (mw, g, s.adv) (trCounted s)
  jt : JtOk m
  kp : XK m s a1 a2 a3 st
  w416 : word st.data.dmem (at' (Fr m) 416) = BitVec.ofNat 64 a1
  w8 : word st.data.dmem (at' (Fr m) 8) = BitVec.ofNat 64 a3
  w16 : word st.data.dmem (at' (Fr m) 16) = BitVec.ofNat 64 a2
  u80 : u32 st.data.dmem (at' (Fr m) 80) = a2
  u84 : u32 st.data.dmem (at' (Fr m) 84) = a3
  u88 : u32 st.data.dmem (at' (Fr m) 88) = a3
  u92 : u32 st.data.dmem (at' (Fr m) 92) = a2

/-- The frame words `LK` names, but the `u32`s at 60 and 80 to 96. -/
def lkW : List Nat := [8, 16, 48, 416, 424, 504]

variable {GR}

theorem LK.mv {m : MachineData} {s : StW S.G} {a1 a2 a3 : Nat} {mw mw' : MemW} {g : S.G} {st st' : MachineState}
    (h : LK GR m s a1 a2 a3 mw g st) (bd : Body GR m st')
    (dec : DecAt GR m st'.data.dmem (mw', g, s.adv) (trCounted s))
    (hag : ∀ o ∈ lkW, Agree st.data.dmem st'.data.dmem (at' (Fr m) o) 8)
    (h60 : Agree st.data.dmem st'.data.dmem (at' (Fr m) 60) 4)
    (h80 : Agree st.data.dmem st'.data.dmem (at' (Fr m) 80) 16)
    (hr : reg st'.data .r14 = reg st.data .r14) : LK GR m s a1 a2 a3 mw' g st' := by
  have kp := h.kp
  have u : ∀ o, o + 4 ≤ 16 → u32 st'.data.dmem (at' (Fr m) (80 + o)) = u32 st.data.dmem (at' (Fr m) (80 + o)) :=
    fun o ho => by
      have := h80.u4 (o := o) ho
      rwa [at_add] at this
  refine ⟨bd, dec, h.jt, ⟨hr.trans kp.r14, ((hag 48 (by decide)).wd (by decide)).trans kp.w48, ?_,
    ⟨((hag 424 (by decide)).wd (by decide)).trans kp.sv.1, ((hag 504 (by decide)).wd (by decide)).trans kp.sv.2⟩,
    kp.ok, kp.a28, kp.b28, kp.c28, kp.pc1⟩, ((hag 416 (by decide)).wd (by decide)).trans h.w416,
    ((hag 8 (by decide)).wd (by decide)).trans h.w8, ((hag 16 (by decide)).wd (by decide)).trans h.w16,
    (u 0 (by decide)).trans h.u80, (u 4 (by decide)).trans h.u84, (u 8 (by decide)).trans h.u88,
    (u 12 (by decide)).trans h.u92⟩
  unfold u32
  rw [h60.wdN (Nat.le_refl 4)]
  exact kp.w60

variable (GR)

/-- **The turn's head** (935): RAX and RBX the turn. -/
structure LT (k : Nat) (m : MachineData) (s : StW S.G) (a1 a2 a3 : Nat) (mw0 : MemW) (g : S.G) (j : Nat)
    (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 935)
  lk : LK GR m s a1 a2 a3 (tm mw0 a2 a3 j) g st
  rbp : reg st.data .rbp = at' (Fr m) 272
  rax : reg st.data .rax = BitVec.ofNat 64 j
  rbx : reg st.data .rbx = BitVec.ofNat 64 j
  tg : TG mw0 a2 a3 j

/-- **After `Mem::at(x)`** (941): RAX the cell's address. -/
structure LA (k : Nat) (m : MachineData) (s : StW S.G) (a1 a2 a3 : Nat) (mw0 : MemW) (g : S.G) (j : Nat)
    (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 941)
  lk : LK GR m s a1 a2 a3 ((tm mw0 a2 a3 j).ensure (tx a2 a3 j)) g st
  rbp : reg st.data .rbp = at' (Fr m) 272
  rbx : reg st.data .rbx = BitVec.ofNat 64 j
  r12 : reg st.data .r12 = BitVec.ofNat 64 (tx a2 a3 j)
  r15 : reg st.data .r15 = BitVec.ofNat 64 (ty a2 a3 j)
  rax : reg st.data .rax = cellAddr st.data.dmem (at' (Fr m) 272) (tx a2 a3 j)
  lt : tx a2 a3 j / 65536 < lenAt st.data.dmem (at' (Fr m) 272)
  tg : TG mw0 a2 a3 j

/-- **The state byte written** (944). -/
structure LB (k : Nat) (m : MachineData) (s : StW S.G) (a1 a2 a3 : Nat) (mw0 : MemW) (g : S.G) (j : Nat)
    (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 944)
  lk : LK GR m s a1 a2 a3 (lkA (tm mw0 a2 a3 j) (tx a2 a3 j)) g st
  rbp : reg st.data .rbp = at' (Fr m) 272
  rbx : reg st.data .rbx = BitVec.ofNat 64 j
  r12 : reg st.data .r12 = BitVec.ofNat 64 (tx a2 a3 j)
  r15 : reg st.data .r15 = BitVec.ofNat 64 (ty a2 a3 j)
  tg : TG mw0 a2 a3 j

/-- Turn `j`'s `Mem` after `lkA`. -/
abbrev tA (mw0 : MemW) (a2 a3 j : Nat) : MemW := lkA (tm mw0 a2 a3 j) (tx a2 a3 j)
/-- Turn `j`'s chain. -/
abbrev tI (mw0 : MemW) (a2 a3 j : Nat) : Nat := lkI (tA mw0 a2 a3 j) (tx a2 a3 j)
/-- Turn `j`'s `Mem` after `get_or_insert`. -/
abbrev tB (mw0 : MemW) (a2 a3 j : Nat) : MemW := lkB (tA mw0 a2 a3 j) (tx a2 a3 j)
/-- Turn `j`'s `Mem` after the chains. -/
abbrev tC (mw0 : MemW) (a2 a3 j : Nat) : MemW := lkC (tB mw0 a2 a3 j) (tI mw0 a2 a3 j)
/-- Turn `j`'s `Mem` after the edge. -/
abbrev tD (mw0 : MemW) (a2 a3 j : Nat) : MemW := lkD (tC mw0 a2 a3 j) (ty a2 a3 j)

/-- **After `get_or_insert`** (950): EAX the chain, R13 the chains' length. -/
structure LC (k : Nat) (m : MachineData) (s : StW S.G) (a1 a2 a3 : Nat) (mw0 : MemW) (g : S.G) (j : Nat)
    (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 950)
  lk : LK GR m s a1 a2 a3 (tB mw0 a2 a3 j) g st
  rbx : reg st.data .rbx = BitVec.ofNat 64 j
  r12 : reg st.data .r12 = BitVec.ofNat 64 (tx a2 a3 j)
  r15 : reg st.data .r15 = BitVec.ofNat 64 (ty a2 a3 j)
  r13 : reg st.data .r13 = BitVec.ofNat 64 (tm mw0 a2 a3 j).nch
  rax : (reg st.data .rax).toNat = tI mw0 a2 a3 j
  tg : TG mw0 a2 a3 j

/-- **A new chain** (958): RBP the chain, R12 the chains' length, room for one more. -/
structure LD (k : Nat) (m : MachineData) (s : StW S.G) (a1 a2 a3 : Nat) (mw0 : MemW) (g : S.G) (j : Nat)
    (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 958)
  lk : LK GR m s a1 a2 a3 (tB mw0 a2 a3 j) g st
  rbx : reg st.data .rbx = BitVec.ofNat 64 j
  r15 : reg st.data .r15 = BitVec.ofNat 64 (ty a2 a3 j)
  rbp : reg st.data .rbp = BitVec.ofNat 64 (tI mw0 a2 a3 j)
  r12 : reg st.data .r12 = BitVec.ofNat 64 (tm mw0 a2 a3 j).nch
  new : tI mw0 a2 a3 j = (tm mw0 a2 a3 j).nch
  room : lenAt st.data.dmem (at' (Fr m) 328) < capAt st.data.dmem (at' (Fr m) 328)
  tg : TG mw0 a2 a3 j

/-- **The chains done** (963): RBP the chain. -/
structure LE (k : Nat) (m : MachineData) (s : StW S.G) (a1 a2 a3 : Nat) (mw0 : MemW) (g : S.G) (j : Nat)
    (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 963)
  lk : LK GR m s a1 a2 a3 (tC mw0 a2 a3 j) g st
  rbx : reg st.data .rbx = BitVec.ofNat 64 j
  r15 : reg st.data .r15 = BitVec.ofNat 64 (ty a2 a3 j)
  rbp : reg st.data .rbp = BitVec.ofNat 64 (tI mw0 a2 a3 j)
  tg : TG mw0 a2 a3 j

/-- **The edges with room** (969): R12 their length. -/
structure LF (k : Nat) (m : MachineData) (s : StW S.G) (a1 a2 a3 : Nat) (mw0 : MemW) (g : S.G) (j : Nat)
    (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 969)
  lk : LK GR m s a1 a2 a3 (tC mw0 a2 a3 j) g st
  rbx : reg st.data .rbx = BitVec.ofNat 64 j
  r15 : reg st.data .r15 = BitVec.ofNat 64 (ty a2 a3 j)
  rbp : reg st.data .rbp = BitVec.ofNat 64 (tI mw0 a2 a3 j)
  r12 : reg st.data .r12 = BitVec.ofNat 64 (tC mw0 a2 a3 j).ned
  room : lenAt st.data.dmem (at' (Fr m) 352) < capAt st.data.dmem (at' (Fr m) 352)
  tg : TG mw0 a2 a3 j

/-- **The chain without an edge** (989): RCX the chains' block, RAX the chain, R12 the new edge. -/
structure LG (k : Nat) (m : MachineData) (s : StW S.G) (a1 a2 a3 : Nat) (mw0 : MemW) (g : S.G) (j : Nat)
    (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 989)
  lk : LK GR m s a1 a2 a3 (tD mw0 a2 a3 j) g st
  rbx : reg st.data .rbx = BitVec.ofNat 64 j
  rbp : reg st.data .rbp = at' (Fr m) 272
  rax : reg st.data .rax = BitVec.ofNat 64 (tI mw0 a2 a3 j)
  rcx : reg st.data .rcx = ptrAt st.data.dmem (at' (Fr m) 328)
  r12 : reg st.data .r12 = BitVec.ofNat 64 (tC mw0 a2 a3 j).ned
  none : ((tD mw0 a2 a3 j).chains (tI mw0 a2 a3 j)).2 = noEdge
  tg : TG mw0 a2 a3 j

/-- **The chain's last edge** (986) in RDX, below the new one. -/
structure LH (k : Nat) (m : MachineData) (s : StW S.G) (a1 a2 a3 : Nat) (mw0 : MemW) (g : S.G) (j : Nat)
    (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 986)
  lk : LK GR m s a1 a2 a3 (tD mw0 a2 a3 j) g st
  rbx : reg st.data .rbx = BitVec.ofNat 64 j
  rbp : reg st.data .rbp = at' (Fr m) 272
  rax : reg st.data .rax = BitVec.ofNat 64 (tI mw0 a2 a3 j)
  rcx : reg st.data .rcx = ptrAt st.data.dmem (at' (Fr m) 328)
  r12 : reg st.data .r12 = BitVec.ofNat 64 (tC mw0 a2 a3 j).ned
  rdx : reg st.data .rdx = BitVec.ofNat 64 ((tD mw0 a2 a3 j).chains (tI mw0 a2 a3 j)).2
  some : ((tD mw0 a2 a3 j).chains (tI mw0 a2 a3 j)).2 ≠ noEdge
  lt : ((tD mw0 a2 a3 j).chains (tI mw0 a2 a3 j)).2 < (tC mw0 a2 a3 j).ned
  tg : TG mw0 a2 a3 j

end

end X86.Pilot.ExecScalarsLink
