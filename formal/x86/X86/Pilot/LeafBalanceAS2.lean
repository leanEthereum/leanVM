module

public import X86.Pilot.LeafBalanceAS

/-!
# `prove_balance`: after a call to `add_scalar` from the body, the bytes

`AsX`: what a walk in the frame and `add_scalar` write (the walk's bytes, the window below the frame, the state's bytes
from 24 to 256, the stream's old block, bytes not data memory then, the registry). `AF`: what the caller sees of the
call: those writes, the registry and data memory kept outside the old block, the new block's bytes the old block's or
new, the stream a vector (`af_of`, with the registers and the transcript one send further).
-/

namespace X86.Pilot.LeafBalanceAS

open X86 X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.StackOpenModel
open X86.Pilot.LeafBalanceModel X86.Pilot.LeafBalanceDefs X86.Pilot.LeafBalanceCuts X86.Pilot.LeafBalanceCongr
open X86.Pilot.LeafBalanceLayer
open X86.Pilot.StackOpenDefs (at' psOf PsBytes PSOk)
open X86.Pilot.StackOpenHead (MkBytes StBytes)

@[expose] public section

section
variable [XHostV] [AllocModel] {C : LeafBalanceModel.Callees} {I : In} {K : Nat} {m : MachineData}

/-- **The bytes a walk in the frame and `add_scalar` write.** -/
def AsX (K : Nat) (m : MachineData) (lim : List (Nat × Nat × Nat)) (d : DataMem) (q : BitVec 64) : Prop :=
  FW m lim q ∨ BW K m q ∨ InRange (at' (psR m) 24) 232 q ∨ StBlk d (psR m) q ∨ d.get? q = none ∨
    InRange base size q

/-- **What the caller sees of `add_scalar`** from `d` to `d2`. -/
structure AF (K : Nat) (m : MachineData) (lim : List (Nat × Nat × Nat)) (d d2 : DataMem) : Prop where
  fr : SameOutside d d2 (AsX K m lim d)
  lv : ∀ q, (d.get? q).isSome → ¬StBlk d (psR m) q → live d2 q = live d q
  ko : ∀ q, ¬StBlk d (psR m) q → (d.get? q).isSome → (d2.get? q).isSome
  nb : ∀ q, StBlk d2 (psR m) q → StBlk d (psR m) q ∨ d.get? q = none
  vec : VecAt d2 (at' (psR m) 232) 16

omit [XHostV] [AllocModel] in
theorem inR_self {p : BitVec 64} {n : Nat} (hn : 0 < n) : InRange p n p := by
  unfold InRange; rw [BitVec.sub_self]; exact hn

end

end

end X86.Pilot.LeafBalanceAS
