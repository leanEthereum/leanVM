module

public import X86.Pilot.ADGrind3
import all X86.Pilot.ADWalks
public meta import X86.Code.F.Deferred_aggregate_deferred_claims_4926358f
public meta import X86.Sym

/-!
# `aggregate_deferred_claims`'s grind: the batches

A batch (`turn187`): `first_nonce` over `64 b` to `64 b + 64` (saturated) on the clone's lanes, the nonce's lane
`lnB`, mask `3`; it finds the least passing nonce `n` (`F196`), or nothing and the loop goes on. `searchLoop`: from the
loop's head to the find, by `Sym.loop` over `n / 64 - b`.
-/

namespace X86.Pilot.ADGrind

open X86 X86.Model X86.Model.Keccak X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit
open X86.Pilot.MallocKit X86.Pilot.ADModel X86.Pilot.ADCallees X86.Pilot.ADDefs X86.Pilot.ADCuts X86.Pilot.ADKit
open X86.Pilot.ADKit2 X86.Pilot.ADCallPre X86.Pilot.ADEntry X86.Pilot.ADChild X86.Pilot.SampleVecModel
open X86.Pilot.ADWalks X86.Code.F.Deferred_aggregate_deferred_claims_4926358f

@[expose] public section

/-- **A transcript in the frame, through writes that miss it.** -/
theorem fsO_keep {m : MachineData} {d d' : DataMem} {o : Nat} {f : Fs} (h : FsAtO m d o f) {X : BitVec 64 → Prop}
    (hf : SameOutside d d' X) (hX : ∀ i < 232, ¬X (fa m o + BitVec.ofNat 64 i)) : FsAtO m d' o f :=
  ⟨(fsOf_congr fun i hi => hf _ (hX i hi)).trans h.1, (hf.word fun i hi => hX i (by omega)).trans h.2⟩

section
variable [XHostV] [AllocModel] {K Kc D : Nat} {m : MachineData}

theorem faI_nat (hpre : Pre K Kc m) {o i : Nat} (h : o + i < 1000) :
    (fa m o + BitVec.ofNat 64 i).toNat = (R0 m).toNat + 8 + o + i := by
  obtain ⟨f0, -, f2⟩ := fa_win hpre (o := o) (n := i) (by omega)
  obtain ⟨-, -, h3, -, -, -, hr, -⟩ := geo hpre
  rw [toNat_add_ofNat _ _ (by omega), f0]

/-- **The nonce found** (196): RAX 1, RDX the nonce `n`. -/
structure F196 (k K : Nat) (m : MachineData) (n : Nat) (st : MachineState) : Prop extends GB K m st where
  pc : st.pc = Host.addrOf (k + 196)
  fs : FsAt m st.data.dmem (f1 (inOf m))
  r13 : st.data.regs.get64 .r13 = fa m 744
  rax : st.data.regs.get64 .rax = 1
  rdx : st.data.regs.get64 .rdx = BitVec.ofNat 64 n

end

end

end X86.Pilot.ADGrind
