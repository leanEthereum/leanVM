module

public import NativeRustcX64.XmssVerify.Leaf.Exec

/-!
# What the leaf keeps (x86-64)

Through the leaf's blocks and calls: the frame, the key and the parsed signature (`Run.Inputs`),
and the registers `Regs` (RBP `P`'s address, R13 the leaf index, R12 the leaf's address, R15 the
ends' copy). A block that writes neither input keeps them (`keep_block`), as does a call that
changes the frame between them or above the signature (`keep_call`). The bytes the leaf hashes:
`P` (`bytesOf_pp`), the leaf's address (`address_leaf`, `bytes_e`), the leaf (`hashBytes`'s
words, `load_bytes`).
-/

namespace NativeRustcX64.XmssVerifyProof.Leaf

open NativeRustc NativeRustc.Keccak NativeRustc.Xmss NativeRustcX64.Sym
  LeanVM.Protocol.KeccakHash Native.Keccak

public section

/-- The registers the leaf keeps: RBP `P`'s address, R13 the leaf index, R12 the leaf's address,
R15 the ends' copy. -/
@[expose] def Regs (r : Run) (m : MachineData) : Prop :=
  Run.RegIs m .rbp (r.off 96) ∧ Run.RegIs m .r13 r.eReg ∧ Run.RegIs m .r12 (r.off 1776) ∧
    Run.RegIs m .r15 (r.off 280)

/-! ## The bytes hashed -/

/-- `address(tweak(2, 0, e))`: `e`, three zero bytes, the type `2`, eight zero bytes. -/
theorem address_leaf (e : UInt32) :
    address (tweak 2 0 e) = u32Bytes e ++ ([0, 0, 0, 2] ++ List.replicate 8 0) := by
  simp only [address, tweak, List.append_assoc]
  rfl

theorem length_address (tw : Tweak) : (address tw).length = 16 := by
  simp [address, length_u32Bytes]

/-- The low four bytes of a register holding the leaf index: its bytes. -/
theorem bytes_e (r : Run) :
    (List.range 4).map (byteOf (UnOp.apply .trunc .W32 r.eReg)) = u32Bytes r.e := by
  have h : (UnOp.apply .trunc .W32 r.eReg).toNat = r.e.toNat := by
    simp only [UnOp.apply, toNat_ext, toNat_low, Run.eReg, BitVec.toNat_ofNat, Width.bits]
    have := r.e.toNat_lt
    omega
  rw [u32Bytes, leBytes]
  refine List.map_congr_left fun i _ ↦ ?_
  rw [byteOf, h, pow_mul]
  rfl

theorem length_hashBytes (a : List UInt8) : (hashBytes a).length = 32 := by
  simp [hashBytes, digestBytes, length_wordBytes]

/-- The key's bytes `16 .. 32`, at `96`: `P`. -/
theorem bytesOf_pp {r : Run} {m : MachineData} (hI : r.Inputs m) :
    bytesOf m.dmem (r.off 96) 16 = r.pp := by
  have h := BytesAt.slice hI.1 16 16
  rw [Run.off_add, List.take_of_length_le (by simp [r.hpk])] at h
  have := bytesOf_of_bytesAt h
  rw [List.length_drop, r.hpk] at this
  exact this

variable {r : Run} [Labels]

/-- The bytes of a load of known bytes. -/
theorem load_bytes {m : MachineData} {vars : Nat → BitVec 64} {ret : BitVec 64} {o : Nat}
    {bs : List UInt8} (h : BytesAt m.dmem (r.off o) bs) (hl : bs.length = 8) :
    wordBytes (UInt64.ofBitVec ((r.env m vars ret).load 0 o 8)) = bs := by
  rw [Hasher.wordBytes_ofBitVec]
  apply List.ext_getElem (by simp [hl])
  intro t h1 h2
  rw [List.getElem_map, List.getElem_range, byteOf_load (by simpa using h1) (by decide)]
  show (m.dmem.get? (r.base + BitVec.ofNat 64 (o + t))).getD 0 = _
  rw [show r.base + BitVec.ofNat 64 (o + t) = r.off o + BitVec.ofNat 64 t by
    rw [Run.off_add]; rfl, h t h2]
  rfl

/-! ## Keeping -/

/-- **A block's bytes kept**, as `bytesOf`. -/
theorem bytesOf_kept (hpre : r.Pre) {m m' : MachineData} {vars : Nat → BitVec 64}
    {ret : BitVec 64} {S : SState} (hF : r.Frame m) (hm : Match (r.env m vars ret) S m')
    (hwf : (r.env m vars ret).WF) {o n : Nat} (ho : o + n ≤ 4776)
    (hn : Run.noWriteIn S o n = true) :
    bytesOf m'.dmem (r.off o) n = bytesOf m.dmem (r.off o) n := by
  have hmap := (r.frame_mapped hpre hF.2.2.2 (a := o) (n := n) ho).1
  have := r.bytesAt_kept hpre hm hwf (by rw [Hasher.length_bytesOf]; exact ho)
    (Hasher.bytesAt_bytesOf hmap) (by rw [Hasher.length_bytesOf]; exact hn)
  have := bytesOf_of_bytesAt this
  rwa [Hasher.length_bytesOf] at this

/-- **A block of the leaf**, ending in a call, writing neither input. -/
theorem keep_block (hpre : r.Pre) {m m' : MachineData} {vars : Nat → BitVec 64}
    {ret : BitVec 64} {S : SState} (hF : r.Frame m) (hI : r.Inputs m)
    (h13 : Run.RegIs m .r13 r.eReg) (hm : Match (r.env m vars ret) S m')
    (hwf : (r.env m vars ret).WF) (hsp : S.reg .rsp = some (.ptr 0 (-8)))
    (hw : Run.frameWrites S = true)
    (hk : (Run.noWriteIn S 80 32 && Run.noWriteIn S 2812 1556) = true)
    (hbp : S.reg .rbp = some (.ptr 0 ((96 : Nat) : Int)) := by rfl)
    (h12 : S.reg .r12 = some (.ptr 0 ((1776 : Nat) : Int)) := by rfl)
    (h15 : S.reg .r15 = some (.ptr 0 ((280 : Nat) : Int)) := by rfl)
    (h13' : S.reg .r13 = some (.reg .r13) := by rfl) :
    r.AtCall m' ∧ r.Inputs m' ∧ Regs r m' := by
  simp only [Bool.and_eq_true] at hk
  have hl : (sigMem r.sig).length = 1556 := SigMemBytes.length_sigMem r.sigB r.hsig
  refine ⟨Run.AtCall.of_match r hpre hF hm hwf hsp hw,
    ⟨r.bytesAt_kept hpre hm hwf (by rw [r.hpk]; decide) hI.1 (by rw [r.hpk]; exact hk.1),
      r.bytesAt_kept hpre hm hwf (by rw [hl]; decide) hI.2 (by rw [hl]; exact hk.2)⟩,
    regIs_ptr hm hbp, regIs_reg hm h13' h13, regIs_ptr hm h12, regIs_ptr hm h15⟩

/-- **A call of the leaf** that changed the frame's bytes `a .. a + n` between the key and the
signature, or above the signature. -/
theorem keep_call (hpre : r.Pre) {m m' : MachineData} (hc : r.AtCall m) (hI : r.Inputs m)
    (hR : Regs r m) (hS : Saved m m') (hsp : rspOf m' = rspOf m + 8#64) {a n N : Nat}
    (ha : a + n ≤ 4728) (hN : N ≤ finalizeStack) (hd : 112 ≤ a ∧ a + n ≤ 2812 ∨ 4368 ≤ a)
    (hout : SameOutside m.dmem m'.dmem (r.CallOut m a n N)) :
    r.Frame m' ∧ r.Inputs m' ∧ Regs r m' := by
  have hl : (sigMem r.sig).length = 1556 := SigMemBytes.length_sigMem r.sigB r.hsig
  obtain ⟨hbp, h13, h12, h15⟩ := hR
  refine ⟨r.frame_of_call hpre hc hS hsp ha hN hout,
    ⟨r.bytesAt_of_call hpre hc (by omega) hN hout (by rw [r.hpk]; decide)
        (by rw [r.hpk]; omega) hI.1,
      r.bytesAt_of_call hpre hc (by omega) hN hout (by rw [hl]; decide) (by rw [hl]; omega) hI.2⟩,
    RegIs.of_saved hS rfl hbp, RegIs.of_saved hS rfl h13, RegIs.of_saved hS rfl h12,
    RegIs.of_saved hS rfl h15⟩

/-! ## The blocks' start states -/

theorem match_S0 (hpre : r.Pre) {m : MachineData} (hF : r.Frame m)
    (hbp : Run.RegIs m .rbp (r.off 96)) (vars : Nat → BitVec 64) (ret : BitVec 64) :
    Match (r.env m vars ret) leafS0 m :=
  r.match_frame hpre hF ⟨known_ptr (o := 96) hbp, trivial⟩ trivial trivial trivial

theorem match_S1 (hpre : r.Pre) {m : MachineData} (hF : r.Frame m) (hR : Regs r m)
    (vars : Nat → BitVec 64) (ret : BitVec 64) : Match (r.env m vars ret) leafS1 m :=
  r.match_frame hpre hF ⟨known_ptr (o := 96) hR.1, known_ptr (o := 1776) hR.2.2.1,
    known_ptr (o := 280) hR.2.2.2, trivial⟩ trivial trivial trivial

theorem match_S (hpre : r.Pre) {m : MachineData} (hF : r.Frame m) (hR : Regs r m)
    (hbx : Run.RegIs m .rbx (r.off 4368)) (vars : Nat → BitVec 64) (ret : BitVec 64) :
    Match (r.env m vars ret) leafS m :=
  r.match_frame hpre hF ⟨known_ptr (o := 4368) hbx, known_ptr (o := 96) hR.1,
    known_ptr (o := 1776) hR.2.2.1, known_ptr (o := 280) hR.2.2.2, trivial⟩ trivial trivial trivial

end

end NativeRustcX64.XmssVerifyProof.Leaf
