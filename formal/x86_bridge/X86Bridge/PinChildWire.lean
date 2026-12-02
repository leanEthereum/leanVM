module

public import X86Bridge.PinChildRoom
public import X86Bridge.PinChildTailTab
public import X86Bridge.PinChildTailORel
public import X86Bridge.PinChildBusLen
public import X86Bridge.PinChildHintsMh
public import X86Bridge.PinChildHintsOrdColPin
public import X86Bridge.PinChildHintsOrdBlkPin
public import X86Bridge.PinSeed
public import X86Bridge.EndGuestPins

/-!
# The child task's pins, assembled

`childRet_of`, `childAcc_of`: `Pin.ChildRet` and `Pin.ChildAcc` from the replay's pieces on a holding machine (C1 by
`s0_pin` through `rpl_ret`/`rpl_acc`, C4 `busAgr_holds`, C5 to C7 `tailAgr_holds` with `derive_config`'s table from the
image, `tabRel_of`, C8, C9, C10 in `hints_ret`/`hints_acc`, C11 to C13 `col_pin`, `block_pin`, `mhPin`, the point's
length `childRet_len`), given the bytecode length, `kbc` and the IV's words. `childRoom_guest`, `childRet_guest`,
`childAcc_guest`: the three at the deployed guest (`GuestTable.progOf_guest`, `gFacts_guest`).
-/

@[expose] public section

namespace X86Bridge.Pin

open LeanVM LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.FvEntry LeanVM.Node
open LeanVM.Protocol.Verifier LeanVM.Guest LeanVM.Guest.Prover
open X86.Pilot.FvPModel (proofV ProofW progOf)
open X86.Model.LeanVmCore.Prover (ivWords piWords leWord)
open X86Bridge.GuestProgram (cvOf)
open X86Bridge.Wit (gTable)

section
variable {hHost : X86.XHost} {bytecode : List K} {table : Array K} {seed : Digest} {nT : ℕ} {iv : List UInt8}
  {kb : ℕ}

/-- **`ChildRet`** from the pieces. -/
theorem childRet_of (hbt : bytecode = table.toList) (hnT : nT = bytecode.length)
    (hkb : log2Strict bytecode.length = some (kb + 4))
    (hiv : ∀ j < 4, seed[j]! = UInt64.ofBitVec ((ivWords iv).getD j 0)) :
    ChildRet hHost bytecode table seed nT iv kb := by
  intro cl q pi x m i h hsib hx hpi
  have hst := (childOf_replay hx).1
  have hpu : ∀ j < 4, (statementDigest seed (Wit.childStmt table (cl, (EndDecode.proofOf q).toProof)))[j]! =
      UInt64.ofBitVec ((piWords pi).getD j 0) := fun j hj => by
    rw [← hst]
    exact piWords_digest hpi j hj
  obtain ⟨pt, hs, e1, e2, e3⟩ := hints_ret h hsib hnT hkb hiv hpu (busAgr_holds h) (tailAgr_holds h (tabRel_of h.img))
    (col_pin _) (block_pin _) (mhPin hHost) hx
  subst hbt
  exact ⟨pt, hs, e1, e2, childRet_len hx e2, e3⟩

/-- **`ChildAcc`** from the pieces. -/
theorem childAcc_of (hnT : nT = bytecode.length) (hkb : log2Strict bytecode.length = some (kb + 4))
    (hiv : ∀ j < 4, seed[j]! = UInt64.ofBitVec ((ivWords iv).getD j 0)) :
    ChildAcc hHost bytecode table seed nT iv kb := by
  intro cl q pi m i h hlen hpi hs
  exact hints_acc h hnT hkb hiv (fun j hj => piWords_digest hpi j hj) (busAgr_holds h)
    (tailAgr_holds h (tabRel_of h.img)) hlen hs

end

/-! ## At the deployed guest -/

theorem guest_nT : (progOf (cvOf Decode.guestW)).nTable = gTable.toList.length := by
  rw [Array.length_toList]
  exact EndSpec.gFacts_guest.nT

theorem guest_nT_eq : (progOf (cvOf Decode.guestW)).nTable = 2 ^ 23 := by
  rw [GuestTable.progOf_guest]
  show 16 * 2 ^ 19 = 2 ^ 23
  norm_num

theorem guest_kb : X86.Pilot.NodeAggModel.tz (progOf (cvOf Decode.guestW)).nOps = 19 := by
  rw [GuestTable.progOf_guest]
  decide

theorem guest_log : log2Strict gTable.toList.length =
    some (X86.Pilot.NodeAggModel.tz (progOf (cvOf Decode.guestW)).nOps + 4) := by
  rw [← guest_nT, guest_nT_eq, guest_kb]
  exact log2Strict_two_pow 23

theorem guest_iv (j : ℕ) (hj : j < 4) : (deployedSeed guestProgram)[j]! =
    UInt64.ofBitVec ((ivWords (progOf (cvOf Decode.guestW)).iv).getD j 0) := by
  rw [EndSpec.gFacts_guest.iv]
  unfold ivWords
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj, Option.map_some, Option.getD_some,
    leWord_digestBytes _ j hj]

/-- **C0p at the deployed guest.** -/
theorem childRoom_guest : ChildRoom X86.NonVacuity.codeXHost gTable.toList gTable (deployedSeed guestProgram)
    (progOf (cvOf Decode.guestW)).nTable (progOf (cvOf Decode.guestW)).iv
    (X86.Pilot.NodeAggModel.tz (progOf (cvOf Decode.guestW)).nOps) :=
  childRoom (by rw [guest_nT_eq]; norm_num)
    (by rw [EndSpec.gFacts_guest.iv]; exact Hash.digestBytes_length _) (by rw [guest_kb]; norm_num)

/-- **`ChildRet` at the deployed guest.** -/
theorem childRet_guest (hHost : X86.XHost) : ChildRet hHost gTable.toList gTable (deployedSeed guestProgram)
    (progOf (cvOf Decode.guestW)).nTable (progOf (cvOf Decode.guestW)).iv
    (X86.Pilot.NodeAggModel.tz (progOf (cvOf Decode.guestW)).nOps) :=
  childRet_of rfl guest_nT guest_log guest_iv

/-- **`ChildAcc` at the deployed guest.** -/
theorem childAcc_guest (hHost : X86.XHost) : ChildAcc hHost gTable.toList gTable (deployedSeed guestProgram)
    (progOf (cvOf Decode.guestW)).nTable (progOf (cvOf Decode.guestW)).iv
    (X86.Pilot.NodeAggModel.tz (progOf (cvOf Decode.guestW)).nOps) :=
  childAcc_of guest_nT guest_log guest_iv

end X86Bridge.Pin

end
