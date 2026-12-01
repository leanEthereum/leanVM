module

public import X86.Pilot.SOCS60d
public import X86.Code.F.Add_scalar_364b598d

/-!
# `stack_open::commit`: the sums' first element sent (`S70`), the walk

Walk `w70`: the sums' length checked (one, so the trap is refuted), `add_scalar(ps, sums[0])`, the sums' pointer in
R13; the machine at the call (`C70`).
-/

namespace X86.Pilot.SOCS70

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.SOCModel
  X86.Pilot.SOCCuts X86.Pilot.SOCKit X86.Pilot.SOCBody X86.Pilot.SOCStep X86.Pilot.SOCFresh X86.Pilot.SOCT
  X86.Pilot.SOCCall X86.Pilot.SOCKeep X86.Pilot.StackOpenPs X86.Cfg X86.Code.F.Stack_open_commit_c6308359
open X86.Pilot.StackOpenDefs (at' PsBytes psOf vecE esAt)

@[expose] public section

/-- `add_scalar`'s label. -/
def asL : Label := X86.Code.F.Add_scalar_364b598d.sym

section
variable [XHostV] [AllocModel]

/-- The sums' pointer. -/
def sP (m : MachineData) (d : DataMem) : BitVec 64 := ptrAt d (at' (B m) 64)

/-- The machine at `add_scalar`'s call. -/
structure C70 (m : MachineData) (st : MachineState) (d : MachineData) : Prop where
  rsp : rspOf d = B m + BitVec.ofNat 64 16
  rdi : reg d .rdi = psA m
  rsi : reg d .rsi = word st.data.dmem (sP m st.data.dmem)
  rdx : reg d .rdx = word st.data.dmem (sP m st.data.dmem + BitVec.ofNat 64 8)
  r13 : reg d .r13 = sP m st.data.dmem
  kr : ∀ r ∈ [Reg64.rax, .rbx, .rcx, .r8, .r9, .r10, .r11, .r12, .r14, .r15], reg d r = reg st.data r
  rbp : reg d .rbp = B m + BitVec.ofNat 64 40
  cf : CallFrame st.data (B m) (ws m) d
  fr : SameOutside st.data.dmem d.dmem (InRange (B m + BitVec.ofNat 64 16) 8)
  lv : ∀ q, live d.dmem q = live st.data.dmem q

/-- The sums' length, one. -/
theorem len70 {K k : Nat} {m : MachineData} {st : MachineState} (a70 : A70 K k m st) :
    lenAt st.data.dmem (at' (B m) 64) = 1 := by
  have := congrArg List.length a70.smV
  simp only [vecE, esAt, LeafBalanceModel.eqSumsV, List.length_map, List.length_range, List.length_cons,
    List.length_nil] at this
  exact this

end

end

end X86.Pilot.SOCS70
