module

public import NativeRustcX64.XmssVerify.Leaf.Exec

/-!
# What the leaf keeps (x86-64)

Through the leaf's blocks and calls: the frame, the key and the parsed signature (`Run.Inputs`),
and what the fold needs (`Run.Carry`). A block that writes none of them keeps them
(`keep_block`), as does a call that changes the frame between the key and the leaf index's
bytes, or between the digit sum and the signature (`keep_call`). The leaf's address as the block
`b46` writes it: `adrs_leaf`.
-/

namespace NativeRustcX64.XmssVerifyProof.Leaf

open NativeRustc NativeRustc.Keccak NativeRustc.Xmss NativeRustcX64.Sym

public section

/-- `adrs(1, e, 0, 0)` as `b46` writes it: a zero byte, eight zero bytes, the type `1`,
`be32(e)`, eight zero bytes. -/
theorem adrs_leaf (e : UInt32) :
    adrs 1 e 0 0 = [0] ++ (List.replicate 8 0 ++ ([1] ++ (be32 e ++ List.replicate 8 0))) := by
  simp only [adrs, List.append_assoc]
  rfl

variable {r : Run} [Labels]

/-- **A block of the leaf**, ending in a call, writing neither the inputs nor the carried
bytes. -/
theorem keep_block (hpre : r.Pre) {m m' : MachineData} {vars : Nat → BitVec 64}
    {ret : BitVec 64} {S : SState} (hF : r.Frame m) (hI : r.Inputs m) (hC : r.Carry m)
    (hm : Match (r.env m vars ret) S m') (hwf : (r.env m vars ret).WF)
    (hsp : S.reg .rsp = some (.ptr 0 (-8))) (hw : Run.frameWrites S = true)
    (hk : (Run.noWriteIn S 160 40 && Run.noWriteIn S 4336 2264 && Run.noWriteIn S 640 8 &&
      Run.noWriteIn S 276 4) = true) :
    r.AtCall m' ∧ r.Inputs m' ∧ r.Carry m' := by
  simp only [Bool.and_eq_true] at hk
  obtain ⟨⟨⟨k1, k2⟩, k3⟩, k4⟩ := hk
  refine ⟨Run.AtCall.of_match r hpre hF hm hwf hsp hw,
    ⟨r.bytesAt_kept hpre hm hwf (by rw [length_keyMem]; native_decide) hI.1 (by rw [length_keyMem]; exact k1),
      r.bytesAt_kept hpre hm hwf (by rw [length_sigMem]; native_decide) hI.2
        (by rw [length_sigMem]; exact k2)⟩,
    r.bytesAt_kept hpre hm hwf (by rw [length_wordBytes]; native_decide) hC.1
      (by rw [length_wordBytes]; exact k3),
    r.bytesAt_kept hpre hm hwf (by rw [length_u32Bytes]; native_decide) hC.2
      (by rw [length_u32Bytes]; exact k4)⟩

/-- **A call of the leaf** that changed the frame's bytes `a .. a + n`: between the key and the
leaf index's bytes, or between the digit sum and the signature. -/
theorem keep_call (hpre : r.Pre) {m m' : MachineData} (hc : r.AtCall m) (hI : r.Inputs m)
    (hC : r.Carry m) (hS : Saved m m') (hsp : rspOf m' = rspOf m + 8#64) {a n N : Nat}
    (ha : a + n ≤ 6600) (hN : N ≤ finalizeStack)
    (hd : 200 ≤ a ∧ a + n ≤ 276 ∨ 648 ≤ a ∧ a + n ≤ 4336)
    (hout : SameOutside m.dmem m'.dmem (r.CallOut m a n N)) :
    r.Frame m' ∧ r.Inputs m' ∧ r.Carry m' := by
  have k := fun {o : Nat} {bs : List UInt8} (ho : o + bs.length ≤ 6648)
    (hd : o + bs.length ≤ a ∨ a + n ≤ o) (hb : BytesAt m.dmem (r.off o) bs) ↦
    r.bytesAt_of_call hpre hc (by omega) hN hout ho hd hb
  refine ⟨r.frame_of_call hpre hc hS hsp ha hN hout,
    ⟨k (by rw [length_keyMem]; native_decide) (by rw [length_keyMem]; omega) hI.1,
      k (by rw [length_sigMem]; native_decide) (by rw [length_sigMem]; omega) hI.2⟩,
    k (by rw [length_wordBytes]; native_decide) (by rw [length_wordBytes]; omega) hC.1,
    k (by rw [length_u32Bytes]; native_decide) (by rw [length_u32Bytes]; omega) hC.2⟩

/-! ## The blocks' start states -/

theorem match_S0 (hpre : r.Pre) {m : MachineData} (hF : r.Frame m)
    (h15 : Run.RegIs m .r15 (r.off 180)) (vars : Nat → BitVec 64) (ret : BitVec 64) :
    Match (r.env m vars ret) leafS0 m :=
  r.match_frame hpre hF ⟨known_ptr (o := 180) h15, trivial⟩ trivial trivial trivial

theorem match_S1 (hpre : r.Pre) {m : MachineData} (hF : r.Frame m)
    (hbx : Run.RegIs m .rbx (r.off 1136)) (h15 : Run.RegIs m .r15 (r.off 180))
    (vars : Nat → BitVec 64) (ret : BitVec 64) : Match (r.env m vars ret) leafS1 m :=
  r.match_frame hpre hF ⟨known_ptr (o := 1136) hbx, known_ptr (o := 180) h15, trivial⟩ trivial
    trivial trivial

theorem match_S (hpre : r.Pre) {m : MachineData} (hF : r.Frame m)
    (hbx : Run.RegIs m .rbx (r.off 1136)) (h14 : Run.RegIs m .r14 (r.off 2736))
    (h15 : Run.RegIs m .r15 (r.off 180)) (vars : Nat → BitVec 64) (ret : BitVec 64) :
    Match (r.env m vars ret) leafS m :=
  r.match_frame hpre hF ⟨known_ptr (o := 2736) h14, known_ptr (o := 1136) hbx,
    known_ptr (o := 180) h15, trivial⟩ trivial trivial trivial

end

end NativeRustcX64.XmssVerifyProof.Leaf
