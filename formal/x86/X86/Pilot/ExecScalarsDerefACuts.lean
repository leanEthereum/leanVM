module

public import X86.Pilot.ExecScalarsDerefStep1
public import X86.Pilot.ExecScalarsXorWalks
public import X86.Pilot.XmulXAt
public import X86.Code.F.Execute_execute_scalars_3f9f3033
public import X86.Spec.Kit
public import X86.Pilot.ImageFacts

/-!
# `cpu::execute::execute_scalars`: `derefAddr`'s cuts and laws

`derefAddr` runs `log_below(p)` (458), the fast cell `b + o2` or `g_pow(o2)` (466 to 468), the inline product of
`p` by the power and its `log_below` (492), to the mode's dispatch (495). `DK`: what every cut between keeps (the
arm's words and registers, `Body`, the structures with the `GPow` at `g`). The cuts `DB` (458), `DG` (466), `DH`
(468), `DI` (492). The laws on `Sem`'s instantiation: `GPowLaw` (`S.gpow` is `g_pow` over the image's tables,
`gpT`), `MulKLaw` (`S.mulK` is `K`'s product). `GPowSpec`: `field::g_pow`'s contract at its label. `gp_win`: its
stack below the return slot, in the callees' window.
-/

namespace X86.Pilot.ExecScalarsDerefA

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.ExecPages X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsCuts X86.Pilot.ExecScalarsKeep
open X86.Pilot.ExecScalarsCongr X86.Pilot.ExecScalarsMemAt X86.Pilot.ExecScalarsDerefDefs
open X86.Pilot.ExecScalarsDerefStep1

@[expose] public section

/-- Word `i` of a table's little-endian bytes. -/
def tbw (t : ByteArray) (i : Nat) : BitVec 64 := BitVec.ofNat 64 (Nat.ofBytes ((t.data.toList.drop (8 * i)).take 8))

/-- `g_pow(e)` over the image's tables: `G_LOW[e]`, or `G_LOW[e & 0xFFFF] * G_HIGH[e >> 16]` in `K`. -/
def gpT (e : Nat) : BitVec 64 :=
  if e / 65536 = 0 then tbw X86.Tables.gLow e
  else XmulXAt.mulF64 (tbw X86.Tables.gLow (e % 65536)) (tbw X86.Tables.gHigh (e / 65536))

/-- `S.gpow` is `g_pow` at a `u32` exponent. -/
def GPowLaw (S : Sem) : Prop := ∀ e < 2 ^ 32, S.gpow e = gpT e

/-- `S.mulK` is `K`'s product. -/
def MulKLaw (S : Sem) : Prop := ∀ a b, S.mulK a b = XmulXAt.mulF64 a b

theorem tbw_word {d : DataMem} {a : BitVec 64} {t : ByteArray} (h : BytesAt d a t.data.toList) {i : Nat}
    (hi : 8 * i + 8 ≤ t.size) : word d (a + BitVec.ofNat 64 (8 * i)) = tbw t i := by
  have hl : t.data.toList.length = t.size := by rw [Array.length_toList]; rfl
  exact X86.Pilot.ImageFacts.word_of_bytesAt (h.drop (8 * i)) (by rw [List.length_drop]; omega)

variable [XHostV]

/-- `field::g_pow`. -/
def gpL : Label := "_RNvNtCsfbRHrTo4UN0_17stable_primitives5field5g_pow"

/-- **`field::g_pow`'s contract** at its label. -/
def GPowSpec : Prop := Spec (Labels.label gpL) GPow.Pre GPow.Post

/-- `g_pow` over tables holding the image's bytes is `gpT`. -/
theorem gpowM_eq {d : MachineData} (hl : BytesAt d.dmem GPow.loT X86.Tables.gLow.data.toList)
    (hh : BytesAt d.dmem GPow.hiT X86.Tables.gHigh.data.toList) : GPow.gpowM d = gpT (GPow.eOf d) := by
  have he : GPow.eOf d < 2 ^ 32 := Nat.mod_lt _ (by decide)
  unfold GPow.gpowM gpT GPow.aOf GPow.bOf GPow.gLo GPow.gHi
  split
  · exact tbw_word hl (by rw [X86.Tables.gLow_size]; omega)
  · rw [tbw_word hl (by rw [X86.Tables.gLow_size]; omega), tbw_word hh (by rw [X86.Tables.gHigh_size]; omega)]

variable [AllocModel] {S : Sem} (GR : GRep S)

/-- **What `derefAddr`'s cuts keep**: `Body`, the structures with the `GPow` at `g`, the arm's words and registers. -/
structure DK (m : MachineData) (s : StW S.G) (a1 o3 md : Nat) (m1 : MemW) (g : S.G) (st : MachineState) :
    Prop where
  bd : Body GR m st
  dec : DecAt GR m st.data.dmem (m1, g, s.adv) (trCounted s)
  jt : JtOk m
  r14 : reg st.data .r14 = BitVec.ofNat 64 s.fp
  w48 : word st.data.dmem (at' (Fr m) 48) = BitVec.ofNat 64 (s.tr.bc s.pc)
  w60 : u32 st.data.dmem (at' (Fr m) 60) = s.pc + 1
  sv : Saved2 m s st.data.dmem
  ok : OkW s
  pc1 : s.pc + 1 < 2 ^ 32
  rbp : reg st.data .rbp = BitVec.ofNat 64 s.fp
  rbx : reg st.data .rbx = BitVec.ofNat 64 s.pc
  a28 : a1 < maxCells
  o32 : o3 < 2 ^ 32
  md8 : md < 256
  w8 : word st.data.dmem (at' (Fr m) 8) = BitVec.ofNat 64 o3
  w16 : word st.data.dmem (at' (Fr m) 16) = BitVec.ofNat 64 md
  lt : s.pc < (ctx m).nops

/-- The frame words `DK` names. -/
def dkW : List Nat := [8, 16, 48, 60, 424, 504]

variable {GR}

theorem DK.mv {m : MachineData} {s : StW S.G} {a1 o3 md : Nat} {m1 : MemW} {g g' : S.G} {st st' : MachineState}
    (h : DK GR m s a1 o3 md m1 g st) (bd : Body GR m st')
    (dec : DecAt GR m st'.data.dmem (m1, g', s.adv) (trCounted s))
    (hag : ∀ o ∈ dkW, Agree st.data.dmem st'.data.dmem (at' (Fr m) o) 8)
    (hr : ∀ q ∈ [Reg64.rbx, .rbp, .r14], reg st'.data q = reg st.data q) : DK GR m s a1 o3 md m1 g' st' := by
  refine ⟨bd, dec, h.jt, (hr .r14 (by simp)).trans h.r14, ((hag 48 (by decide)).wd (by decide)).trans h.w48, ?_,
    ⟨((hag 424 (by decide)).wd (by decide)).trans h.sv.1, ((hag 504 (by decide)).wd (by decide)).trans h.sv.2⟩,
    h.ok, h.pc1, (hr .rbp (by simp)).trans h.rbp, (hr .rbx (by simp)).trans h.rbx, h.a28, h.o32, h.md8,
    ((hag 8 (by decide)).wd (by decide)).trans h.w8, ((hag 16 (by decide)).wd (by decide)).trans h.w16, h.lt⟩
  unfold u32
  rw [(hag 60 (by decide)).wdN (by decide)]
  exact h.w60

theorem DA.dk {k : Nat} {m : MachineData} {s : StW S.G} {a1 o3 md : Nat} {m1 : MemW} {p : W2} {st : MachineState}
    (h : DA GR k m s a1 o3 md m1 p st) : DK GR m s a1 o3 md m1 s.g st :=
  ⟨h.bd, h.dec, h.jt, h.r14, h.w48, h.w60, h.sv, h.ok, h.pc1, h.rbp, h.rbx, h.a28, h.o32, h.md8, h.w8, h.w16, h.lt⟩

variable (GR)

/-- **After the first `log_below`** (458): its result `r`, the `GPow` at `g`; `p`'s low half in R13, `a1` in R15,
the record's word at 8 in R12. -/
structure DB (k : Nat) (m : MachineData) (s : StW S.G) (a1 o3 md : Nat) (m1 : MemW) (p : W2) (r : Option Nat)
    (g : S.G) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 458)
  kp : DK GR m s a1 o3 md m1 g st
  r13 : reg st.data .r13 = p.1
  r15 : reg st.data .r15 = BitVec.ofNat 64 a1
  r12 : reg st.data .r12 = word m.dmem (at' (opA m s.pc) 8)
  rax : reg st.data .rax = if r.isSome then 1 else 0
  rdx : ∀ K, r = some K → reg st.data .rdx = BitVec.ofNat 64 K

/-- **`g_pow`'s call** (466): `o2` in RDI, `a1` at frame word 416. -/
structure DG (k : Nat) (m : MachineData) (s : StW S.G) (a1 o3 md : Nat) (m1 : MemW) (p : W2) (o2 : Nat) (g : S.G)
    (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 466)
  kp : DK GR m s a1 o3 md m1 g st
  r13 : reg st.data .r13 = p.1
  rdi : reg st.data .rdi = BitVec.ofNat 64 o2
  w416 : word st.data.dmem (at' (Fr m) 416) = BitVec.ofNat 64 a1
  o32 : o2 < 2 ^ 32

/-- **After `g_pow`** (468): the power in RAX. -/
structure DH (k : Nat) (m : MachineData) (s : StW S.G) (a1 o3 md : Nat) (m1 : MemW) (p : W2) (o2 : Nat) (g : S.G)
    (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 468)
  kp : DK GR m s a1 o3 md m1 g st
  r13 : reg st.data .r13 = p.1
  rax : reg st.data .rax = gpT o2
  w416 : word st.data.dmem (at' (Fr m) 416) = BitVec.ofNat 64 a1
  o32 : o2 < 2 ^ 32

/-- **After the second `log_below`** (492): its result `r`, the `GPow` at `g`. -/
structure DI (k : Nat) (m : MachineData) (s : StW S.G) (a1 o3 md : Nat) (m1 : MemW) (r : Option Nat) (g : S.G)
    (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 492)
  kp : DK GR m s a1 o3 md m1 g st
  rax : reg st.data .rax = if r.isSome then 1 else 0
  rdx : ∀ K, r = some K → reg st.data .rdx = BitVec.ofNat 64 K
  w416 : word st.data.dmem (at' (Fr m) 416) = BitVec.ofNat 64 a1

variable {GR}

/-- `DM` from `DK` and the cell. -/
theorem DK.dm {k : Nat} {m : MachineData} {s : StW S.G} {a1 a2 o3 md : Nat} {m1 : MemW} {g : S.G}
    {st : MachineState} (h : DK GR m s a1 o3 md m1 g st) (hpc : st.pc = Host.addrOf (k + 495))
    (h12 : reg st.data .r12 = BitVec.ofNat 64 a2) (hb : a2 < maxCells)
    (h416 : word st.data.dmem (at' (Fr m) 416) = BitVec.ofNat 64 a1) : DM GR k m s a1 a2 o3 md m1 g st :=
  ⟨hpc, h.bd, h.dec, h.r14, h.w48, h.w60, h.sv, h.ok, h.pc1, h.rbp, h.rbx, h12, h.a28, hb, h.o32, h.md8, h416, h.w8,
    h.w16, h.jt, h.lt⟩

omit [XHostV] in
/-- **`g_pow`'s stack** from the return slot: in the callees' window, below the frame. -/
theorem gp_win {m : MachineData} (hs : Stk (1736 + cStk) m) {d1 : MachineData} (hr : rspOf d1 = F8 m) :
    (GPow.F d1).toNat = (rspOf m).toNat - 1848 ∧ (∀ q, InRange (GPow.F d1) 104 q → Scr m q) ∧
    (∀ o n, o + n ≤ 1744 → ∀ i < n, ¬InRange (GPow.F d1) 104 (at' (Fr m) o + BitVec.ofNat 64 i)) ∧
    (∀ {a : BitVec 64} {n : Nat}, Apart a n (Wn m) nWn → Apart a n (GPow.F d1) 112) ∧
    Mapped m.dmem (GPow.F d1) 112 ∧ NoWrap (GPow.F d1) 112 := by
  have e1 := f8_nat hs
  have e2 := wn_nat hs
  have eF := fr_nat hs
  have hF := fr_nw hs
  have hsp := hs.sp
  have hcs : cStk = 4096 := rfl
  have hW := (win_facts hs).1
  unfold NoWrap nWn at hW
  have eW : (GPow.F d1).toNat = (rspOf m).toNat - 1848 := by
    unfold GPow.F
    rw [toNat_below (by rw [hr, e1]; omega_only [hsp, hcs]), hr, e1]
    omega_only [hsp, hcs]
  refine ⟨eW, fun q hq => .inr ?_, fun o n h0 i hi hq => ?_, fun ha => ?_, ?_, ?_⟩
  · rw [X86.Sym.inRange_iff (by rw [eW]; omega_only [hsp, hcs, hW]), eW] at hq
    rw [X86.Sym.inRange_iff (by omega_only [hW]), e2]
    omega_only [hq, hsp, hcs]
  · rw [X86.Sym.inRange_iff (by rw [eW]; omega_only [hsp, hcs, hW]), eW] at hq
    unfold at' at hq
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, X86.Sym.toNat_add_ofNat _ _ (by omega_only [hF, h0, hi])] at hq
    omega_only [hq, eF, hsp, hcs, h0, hi]
  · unfold Apart nWn at *
    rw [eW]
    omega_only [ha, e2, hsp, hcs]
  · have hwm := hs.wMap
    have e : Wn m + BitVec.ofNat 64 (stack + 1736 + cStk - 1848) = GPow.F d1 := by
      apply BitVec.eq_of_toNat_eq
      rw [X86.Sym.toNat_add_ofNat _ _ (by omega_only [hW, hcs]), eW, e2]
      omega_only [hsp, hcs]
    rw [← e]
    exact hwm.shift (by omega_only [hcs])
  · unfold NoWrap
    rw [eW]
    omega_only [hsp, hcs, hW]

end

end X86.Pilot.ExecScalarsDerefA
