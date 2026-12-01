module

public import X86.Pilot.ConstraintsProveAccumDefs
public import X86.Pilot.ConstraintsProveWalksU
import all X86.Pilot.ConstraintsProveWalksD
import all X86.Pilot.ConstraintsProveWalksU
public meta import X86.Code.F.Constraints_prove_cc680035
public meta import X86.Sym

/-!
# `constraints::prove`: a table's message accumulated, 406 to 413

Walk `w406u`: the quadratic coefficient stored at 640 and 152, the buffer freed when frame 56 is nonzero.
-/

namespace X86.Pilot.ConstraintsProveAccum1

open X86 X86.Model X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ADCallees X86.Pilot.StackOpenModel X86.Pilot.ConstraintsProveModel X86.Pilot.ConstraintsProveDefs
open X86.Pilot.ConstraintsProveCuts X86.Pilot.ConstraintsProveSteps X86.Pilot.ConstraintsProveKit
open X86.Pilot.ConstraintsProveAccumDefs X86.Pilot.ConstraintsProveWalksU X86.Code.F.Constraints_prove_cc680035
open X86.Pilot.ConstraintsProveWalksD (S406)
open X86.Pilot.ConstraintsProveRoundHead (pow_dvd8)
open X86.Pilot.StackOpenDefs (at')

@[expose] public section

/-- Frame words through writes keeping the words at their offsets. -/
theorem wordsAt_os {d d' : DataMem} {B : BitVec 64} {ws : List (Nat × BitVec 64)} (h : WordsAt d B ws)
    {os : List Nat} (hos : ws.map Prod.fst = os)
    (hk : ∀ o ∈ os, word d' (B + BitVec.ofNat 64 o) = word d (B + BitVec.ofNat 64 o)) : WordsAt d' B ws :=
  fun p hp => (hk p.1 (hos ▸ List.mem_map_of_mem hp)).trans (h p hp)

section
variable [XHostV] [AllocModel] {K Kc D : Nat} {m : MachineData}

/-- The offsets of `wsA`. -/
def osA : List Nat := [160, 624, 24, 64, 88, 120, 192, 272, 632, 664, 672, 680, 16, 736, 296, 304, 40, 32, 96, 128]
def osM : List Nat := [656, 288, 144, 136, 112, 104, 648]

end

end

end X86.Pilot.ConstraintsProveAccum1
