module

public import X86.Pilot.LayoutBuildFreeLoop
public import X86.Spec.Kit
public import X86.Spec.CallFrame
public import X86.Code.F.Layout_build_449cb0cf
public import X86.Sym

/-!
# `cpu::layout::build`: the padding row freed, the next table (`FreeOk`)

`padFree`: `LayoutBuildFWalks.wF2` from `AtG` (546; the zero-capacity leaves refuted: the capacity is at least the
width) to `free` of the padding row (`TS.freePd`), to `AtH` (550); `freeTail`: `wF3` to the tables' loop head at
`t + 1` (314) or past it (558). `freeOk`: `freeEnter`, the loop (`freeVec`, `afterVec`), `padFree`, `freeTail`.
-/

namespace X86.Pilot.LayoutBuild

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.RustAllocKit
open X86.Cfg
open X86.Code.F.Layout_build_449cb0cf (code jumps b61Offset)

@[expose] public section

section
variable [AllocModel] [XHostV]

/-- **The padding row freed** (directive 550): `Body`, the frame's words, the order bytes, the outputs, the
columns to `t`. -/
structure AtH (D : Nat) (V : Vals) (k : Nat) (m : MachineData) (B : Bufs) (t : Nat) (Pd : BitVec 64) (pcap : Nat)
    (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 550)
  t6 : t < 6
  rsp : rspOf st.data = F m
  r13 : reg st.data .r13 = layP m
  fw : WordsAt st.data.dmem (F m) (fws m B ++ LT m t Pd pcap ++ [(16, BitVec.ofNat 64 (nT m t))])
  ord : OrdAt t st.data.dmem (F m)
  out : OutAt V m st.data.dmem B.O
  cols : ColsP (DoneT t) V m st.data.dmem B
  bd : Body D V m B st.data

/-- **`AtH`'s content through a step writing the frame's top only.** -/
theorem AtH.frame {D : Nat} {TP : MachineData → Prop} {m : MachineData} (h : Pre D TP m) {V : Vals} {B : Bufs}
    {done : Nat → Prop} {d d' : MachineData} (bd : Body D V m B d) (out : OutAt V m d.dmem B.O)
    (cols : ColsP done V m d.dmem B) (cf : CallFrame m (F m) (ws m) d') (hkd : Kept d.dmem d'.dmem)
    (hf : SameOutside d.dmem d'.dmem (InRange (B0 m) 752)) :
    Body D V m B d' ∧ OutAt V m d'.dmem B.O ∧ ColsP done V m d'.dmem B := by
  have gO := bd.own' (p := B.G) (n := 8 * gpn m) (by simp [Bufs.list])
  obtain ⟨-, kp, hl⟩ := memStep h gO bd.gV bd.kp hf fun a ha => b0X h ha
  have hX : BodyX m d.dmem (InRange (B0 m) 752) := fun a ha => .inl (b0X h ha).1
  have oO := bd.own' (p := B.O) (n := 200 * nrows m) (by simp [Bufs.list])
  have qO := bd.own' (p := B.Q) (n := 8 * qn m) (by simp [Bufs.list])
  have pO := bd.own' (p := B.P) (n := 8 * B.Pc) (by simp [Bufs.list])
  have hpc := bd.pc
  exact ⟨bd.keep h cf hkd hf hX (fun b _ _ => hl _) kp, OutAt.keep out fun i hi => oO.word hf hX hi,
    ColsP.keep h cols (fun j hj => qO.word hf hX (by omega)) (fun x hx => pO.word hf hX (by omega))⟩

end

end

end X86.Pilot.LayoutBuild
