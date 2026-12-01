module

public import X86.Pilot.StackOpenBasis353Val
public import X86.Pilot.StackOpenBasis353Kit
public import X86.Pilot.StackOpenBasis309Cbs
public import X86.Pilot.StackOpenBasis309Dat2
public import X86.Pilot.NC36Call
public import X86.Pilot.StackOpenHead47a

/-!
# `stack_open::open`'s basis: the walk to claim `c`'s `eq_part` (`walk353`)

Walks `StackOpenWalksK.w353c` (a point claim: its slot of the `Vec<&StackClaim>` and its `StackClaim`) and `w353o`
(the OOD claim: its slot pointing at the copy at frame 1056). Both only push the return address; `C353` is the machine
at the call: RDI frame 688, RSI:RDX the point, RCX the offset (the entry's `StackClaim` words), R8:R9 `0..6`.
-/

namespace X86.Pilot.StackOpenBasis

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Cfg
  X86.Pilot.StackOpenModel X86.Pilot.StackOpenDefs X86.Pilot.StackOpenCuts X86.Pilot.StackOpenPs
  X86.Pilot.StackOpenSpec X86.Pilot.StackOpenWalksK X86.Code.F.Stack_open_open_f2283302 X86.Pilot.StackOpenHead
  X86.Pilot.StackOpenBasis309

@[expose] public section

section
variable [XHostV] [AllocModel]

/-- **The machine at claim `c`'s `eq_part` call.** -/
structure C353 (m : MachineData) (c : Nat) (st : MachineState) (d : MachineData) : Prop where
  rsp : rspOf d = G m + BitVec.ofNat 64 24
  rdi : reg d .rdi = at' (B m) 688
  rsi : reg d .rsi = ptrAt m.dmem (clE m c)
  rdx : reg d .rdx = word m.dmem (at' (clE m c) 16)
  rcx : reg d .rcx = word m.dmem (at' (clE m c) 24)
  r8 : reg d .r8 = BitVec.ofNat 64 0
  r9 : reg d .r9 = BitVec.ofNat 64 6
  rbx : reg d .rbx = reg st.data .rbx
  rbp : reg d .rbp = reg st.data .rbp
  r12 : reg d .r12 = reg st.data .r12
  cf : CallFrame (mE m) (B m) (svWs m) d
  kp : Kept st.data.dmem d.dmem
  fb : ∀ q, ¬InRange (G m + BitVec.ofNat 64 24) 8 q → d.dmem.get? q = st.data.dmem.get? q
  df : d.df = st.data.df

/-- The return slot's bytes are the only ones a walk writing `[(0, 24, 32)]` changes. -/
theorem fb_of {C : Callees} {K : Nat} {m : MachineData} (hpre : Pre C K m) {d d' : DataMem}
    (hf : SameOutside d d' fun q => ∃ p ∈ [((0 : Nat), (24 : Nat), (32 : Nat))],
      (G m).toNat + p.2.1 ≤ q.toNat ∧ q.toNat < (G m).toNat + p.2.2) :
    ∀ q, ¬InRange (G m + BitVec.ofNat 64 24) 8 q → d'.get? q = d.get? q := fun q h1 =>
  hf q fun ⟨p, hp, hp1, hp2⟩ => by
    obtain ⟨-, hG, -, -, h0, h8⟩ := geo hpre
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    subst hp
    dsimp only at hp1 hp2
    have e : (G m + BitVec.ofNat 64 24).toNat = (G m).toNat + 24 := toNat_add_ofNat _ _ (by omega)
    exact h1 (by rw [inRange_iff (by rw [e]; omega), e]; omega)

end

end

end X86.Pilot.StackOpenBasis
