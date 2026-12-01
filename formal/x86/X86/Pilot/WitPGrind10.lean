module

public import X86.Pilot.WitPChalKit2
public import X86.Pilot.WitPChal0
public import X86.Pilot.WitPTrap
public import X86.Code.F.Grind_ce796b59
public meta import X86.Code.F.Prove_a5ef7a26
public meta import X86.Sym

/-!
# `Witness::prove`'s challenges: the probe and the assertions (walk `w10`, cut 10 to the grind's call)

Walk `w10`: the stack probe, `output.instance.len() == n_log` and `committed.len() == 1 << stack_log` (each failure a
`ud2`, refuted by the precondition's run: `run_ok`, per segment count, `shl_slot`), the frame words the rest reads,
the grind's bits; to the call of `grind` (`At73`). `GrindOk` from this step and the grind's (`G73Ok`).
-/

namespace X86.Pilot.WitPChal

open X86 X86.Sym X86.Cfg X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
  X86.Pilot.WitPModel X86.Pilot.WitPDefs X86.Pilot.WitPCuts X86.Pilot.WitPWalks X86.Pilot.WitPWalksKit
  X86.Code.F.Prove_a5ef7a26
open X86.Pilot.StackOpenDefs (at')

@[expose] public section

/-- `grind`'s label. -/
def grL : Label := X86.Code.F.Grind_ce796b59.sym

/-- The segment count as one of its eight values. -/
theorem seg8 {s : Shape} (h : s.Ok) : s.segments = 1 ∨ s.segments = 2 ∨ s.segments = 3 ∨ s.segments = 4 ∨
    s.segments = 6 ∨ s.segments = 8 ∨ s.segments = 12 ∨ s.segments = 24 := by
  have hm := seg_mem h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  exact hm

section
variable [XHostV] [AllocModel]

omit [AllocModel] in
/-- **The grind's call** (directive 73, back at 74): RSP 24 above region 0 (the return address pushed), the caller's
words, the frame and the pushes written, the frame words the rest reads, the grind's bits in ESI, `ps` in RDI. -/
structure At73 (k : Nat) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Labels.label grL
  ret : retOf st.data = Host.addrOf (k + 74)
  rsp : rspOf st.data = G m + BitVec.ofNat 64 24
  cf : CallFrame m (PB m) (svWs m) st.data
  fr : SameOutside m.dmem st.data.dmem (fun q => InRange (G m + BitVec.ofNat 64 24) 87888 q ∨ InRange (PB m) 48 q)
  wd : W74 m st.data.dmem
  bits : (reg st.data .rsi).toNat % 2 ^ 32 = Prove2Model.grindBits ((shapeOf m).segLog + laneBits)
  rdi : reg st.data .rdi = psP m
  r14 : reg st.data .r14 = psP m
  r15 : reg st.data .r15 = BitVec.ofNat 64 (shapeOf m).segLog
  rbx : reg st.data .rbx = outP m
  r13 : reg st.data .r13 = word m.dmem (at' (rspOf m) 8)
  rbp : reg st.data .rbp = at' (PB m) 40

variable (C : Callees) (R : Rep C)

/-- **The grind** (73 to 74), the FS base the entry's (every run keeps it, `Sym.eventually_fs`). -/
def G73Ok (K k : Nat) : Prop :=
  ∀ m, Pre C R K m → ∀ st, At73 k m st → st.data.regs.fsBase = m.regs.fsBase → Eventually stepX (At74 C R K k m) st

end

end

end X86.Pilot.WitPChal
