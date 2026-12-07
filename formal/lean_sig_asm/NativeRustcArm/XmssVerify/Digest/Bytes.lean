module

public import NativeRustcArm.XmssVerify.Digest.Call

/-!
# The digest's inputs in the frame, and the registers it keeps

The message address (type 12) as `b4` stores it at `3800` (`msgAddress_eq`), the public parameter at
`32` (`pp_at`), the randomizer at `1596` (`rand_at`); the registers `AtDigest` gives and
`AtCodeword` needs, through blocks and calls (`Regs`).
-/

namespace NativeRustcArm.XmssVerifyProof.Digest

open NativeRustc NativeRustc.Xmss NativeRustcArm.Sym

@[expose] public section

/-- X19 the message, X20 the parsed signature, X21 the leaf index, X22 the path, X25
`base + 4528`, X26 the key. -/
def Regs (r : Run) (m : MachineData) : Prop :=
  Run.RegIs m .X19 r.msgPtr ∧ Run.RegIs m .X20 (r.off 60) ∧
    Run.RegIs m .X21 r.e.toUInt64.toBitVec ∧ Run.RegIs m .X22 (r.off 1084) ∧
    Run.RegIs m .X25 (r.off 4528) ∧ Run.RegIs m .X26 (r.off 16)

end

public section

/-- A word's low four bytes, of a `u32`. -/
theorem u32_bytes (e : UInt32) : (List.range 4).map (byteOf e.toUInt64.toBitVec) = u32Bytes e := by
  rw [u32Bytes, leBytes]
  refine List.map_congr_left fun i _ ↦ UInt8.toNat_inj.mp ?_
  simp [byteOf, Nat.pow_mul]

/-- **The message address** as `b4` stores it: `e`, `12 << 24`, a zero word. -/
theorem msgAddress_eq (e : UInt32) : address (tweak 12 0 e) =
    (List.range 4).map (byteOf e.toUInt64.toBitVec) ++
      ((List.range 4).map (byteOf (BitVec.ofNat 64 201326592)) ++
        (List.range 8).map (byteOf (BitVec.ofNat 64 0))) := by
  rw [u32_bytes, address]
  simp only [tweak, List.append_assoc]
  congr 1

theorem length_address (e : UInt32) : (address (tweak 12 0 e)).length = 16 := by
  simp [address, length_u32Bytes]

theorem length_pp (r : Run) : r.pp.length = 16 := by
  simp [Run.pp, Run.pk, PublicKey.fromBytes, r.hpk]

theorem length_rand (r : Run) : r.sig.randomizer.length = 16 :=
  SigMemBytes.length_randomizer r.sigB r.hsig

/-- **The public parameter** at `32`. -/
theorem pp_at {r : Run} {m : MachineData} (hK : Keep r m) : BytesAt m.dmem (r.off 32) r.pp := by
  have h := BytesAt.slice hK.2.1 16 16
  rwa [r.off_add, List.take_of_length_le (by simp [r.hpk])] at h

/-- **The randomizer** at `1596`. -/
theorem rand_at {r : Run} {m : MachineData} (hK : Keep r m) :
    BytesAt m.dmem (r.off 1596) r.sig.randomizer := by
  have h := BytesAt.slice hK.2.2 1536 16
  rwa [r.off_add, Run.sig, SigMemBytes.sigMem_randomizer r.sigB r.hsig] at h

section
variable {r : Run}

theorem Regs.of_saved {m m' : MachineData} (hS : Saved m m') (h : Regs r m) : Regs r m' :=
  ⟨RegIs.of_saved hS rfl h.1, RegIs.of_saved hS rfl h.2.1, RegIs.of_saved hS rfl h.2.2.1,
    RegIs.of_saved hS rfl h.2.2.2.1, RegIs.of_saved hS rfl h.2.2.2.2.1,
    RegIs.of_saved hS rfl h.2.2.2.2.2⟩

/-- A register a block keeps or sets to what it held. -/
theorem regIs_keepOr [Labels] {m m' : MachineData} {S : SState} (hm : Match (r.env m) S m')
    {y : XReg} {o : Nat} (h : S.reg y = some (.reg y) ∨ S.reg y = some (.ptr 0 o))
    (hv : Run.RegIs m y (r.off o)) : Run.RegIs m' y (r.off o) :=
  h.elim (fun h ↦ regIs_reg hm h hv) (fun h ↦ regIs_ptr hm h)

/-- **The registers through a block** that keeps X19, X21, X22, X25, and keeps or reloads X20
and X26. -/
theorem Regs.of_block [Labels] {m m' : MachineData} {S : SState} (hm : Match (r.env m) S m')
    (h19 : S.reg .X19 = some (.reg .X19))
    (h20 : S.reg .X20 = some (.reg .X20) ∨ S.reg .X20 = some (.ptr 0 60))
    (h21 : S.reg .X21 = some (.reg .X21)) (h22 : S.reg .X22 = some (.reg .X22))
    (h25 : S.reg .X25 = some (.reg .X25))
    (h26 : S.reg .X26 = some (.reg .X26) ∨ S.reg .X26 = some (.ptr 0 16)) (h : Regs r m) :
    Regs r m' :=
  ⟨regIs_reg hm h19 h.1, regIs_keepOr hm h20 h.2.1, regIs_reg hm h21 h.2.2.1,
    regIs_reg hm h22 h.2.2.2.1, regIs_reg hm h25 h.2.2.2.2.1, regIs_keepOr hm h26 h.2.2.2.2.2⟩

end

end

end NativeRustcArm.XmssVerifyProof.Digest
