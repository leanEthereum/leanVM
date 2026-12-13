module

public import NativeRustcArm.SphincsVerify.Parse.Util
public import NativeRustc.Sphincs.ParseMem
public import NativeRustcArm.SphincsVerify.Compose
public meta import Bridge.NativeRustcArm.Code.Sphincs.SphincsVerify.Part0
public meta import Bridge.NativeRustcArm.Code.Sphincs.SphincsVerify.Part1

/-!
# The openings' loop (`b1` to `b4`)

At `b1`, turn `c` (`AtOpen c`): the frame, the key at `248` (the message pointer's word at `192`),
the randomizer's copy at `5936`, the first `c` openings of the parsed signature at `6464`
(`openPre`), and the loop's registers. Turn `c` copies the raw opening `c` (the secret, then the
path: 198 bytes at `18 + 198 c` of the signature) into rustc's layout (the path, then the secret)
at `6464 + 198 c`, by direct copies into scratch and three `memcpy`s. Its blocks run with the raw
opening as region 1.
-/

namespace NativeRustcArm.SphincsVerifyProof

open NativeRustc NativeRustc.Sphincs NativeRustcArm.Sym LeanVM.Protocol.KeccakHash

@[expose] public section

namespace Run

variable (r : Run)

/-- The first `c` FORS openings in rustc's layout, from the raw signature. -/
def openPre (c : Nat) : List UInt8 := ((List.range c).map (ParseMem.obytesB r.sigBytes)).flatten

/-- What the parse keeps while it builds the openings: the key, the message pointer's word, the
randomizer's copy, the openings built. -/
def OpenMem (c : Nat) (d : DataMem) : Prop :=
  BytesAt d (r.off 248) r.pkBytes ∧ BytesAt d (r.off 192) (wordBytes (UInt64.ofBitVec r.msgPtr)) ∧
    BytesAt d (r.off 5936) r.sig.randomizer ∧ BytesAt d (r.off 6464) (r.openPre c)

/-- The loop's registers at turn `c`. -/
def OpenRegs (c : Nat) (m : MachineData) : Prop :=
  RegIs m .X19 (r.off 288) ∧ RegIs m .X20 r.sigPtr ∧
    RegIs m .X21 (r.sigPtr + BitVec.ofNat 64 (108 + 198 * c)) ∧
    RegIs m .X22 (BitVec.ofNat 64 (2 ^ 64 - 3168 + 198 * c)) ∧ RegIs m .X23 (r.off 13520) ∧
    RegIs m .X24 (r.off 9632) ∧ RegIs m .X25 (r.off 6464)

/-- **At `b1`, turn `c`.** -/
def AtOpen (c : Nat) (m : MachineData) : Prop :=
  r.Frame m ∧ r.OpenMem c m.dmem ∧ r.OpenRegs c m

end Run

end

namespace Parse

open NativeRustcArm.Sphincs.SphincsVerify

@[expose] public section

/-- `b1` to `b4`: the frame and the raw opening, X21 its byte `90`. -/
def openS : SState := init [(14592, true), (198, false)] (.ptr 0 0)
  [(.X29, .ptr 0 14496), (.X21, .ptr 1 90), (.X23, .ptr 0 13520), (.X24, .ptr 0 9632),
   (.X19, .ptr 0 288), (.X25, .ptr 0 6464)]

/-- `b3`, `b4`: the frame. -/
def open3S : SState := init [(14592, true)] (.ptr 0 0)
  [(.X29, .ptr 0 14496), (.X25, .ptr 0 6464)]

end

set_option Elab.async false

sym_block run_b1 := exec b1 openS
sym_block run_b2 := exec b2 openS
sym_block run_b3 := exec b3 open3S
sym_block run_b4 := exec b4 open3S

public section

theorem next_x22 (c : Nat) :
    BitVec.ofNat 64 (2 ^ 64 - 3168 + 198 * c) + 198#64 =
      BitVec.ofNat 64 (2 ^ 64 - 3168 + 198 * (c + 1)) := by
  rw [show 198#64 = BitVec.ofNat 64 198 from rfl, ← BitVec.ofNat_add,
    show 2 ^ 64 - 3168 + 198 * c + 198 = 2 ^ 64 - 3168 + 198 * (c + 1) by omega]

theorem x22_nz {c : Nat} (hc : c < 15) :
    (BitVec.ofNat 64 (2 ^ 64 - 3168 + 198 * (c + 1)) == 0#64) = false := by
  rw [beq_eq_false_iff_ne]
  intro h
  have hv : 2 ^ 64 - 3168 + 198 * (c + 1) < 2 ^ 64 := by omega
  have := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv] at this
  simp at this

theorem x22_z : BitVec.ofNat 64 (2 ^ 64 - 3168 + 198 * (15 + 1)) = 0#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, show 2 ^ 64 - 3168 + 198 * (15 + 1) = 2 ^ 64 by omega, Nat.mod_self]
  simp

theorem addr_wrap (b : BitVec 64) (c : Nat) :
    b + BitVec.ofInt 64 6464 + BitVec.ofNat 64 (2 ^ 64 - 3168 + 198 * c) + BitVec.ofNat 64 3168 =
      b + BitVec.ofNat 64 (6464 + 198 * c) := by
  rw [show BitVec.ofInt 64 6464 = BitVec.ofNat 64 6464 from rfl]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod, Nat.mod_mod]
  omega

variable (r : Run) [Labels]

/-- **The openings' blocks start from a state of the loop**: the frame and the raw opening. -/
theorem match_open (hpre : r.Pre) {c : Nat} {m : MachineData} (hF : r.Frame m)
    (hR : r.OpenRegs c m) :
    Match (r.envG m [(r.sigPtr + BitVec.ofNat 64 (18 + 198 * c), 198)]) openS m := by
  obtain ⟨h19, h20, h21, h22, h23, h24, h25⟩ := hR
  refine r.match_frameG hpre hF ⟨hF.2.1.trans (Run.eval_ptr0G r 14496).symm, ?_, ?_, ?_, ?_, ?_,
    trivial⟩ trivial trivial trivial
  · show _ = Sym.eval _ (.ptr 1 ((90 : Nat) : Int))
    rw [Run.eval_ptr1G, h21, BitVec.add_assoc, ← BitVec.ofNat_add,
      show 18 + 198 * c + 90 = 108 + 198 * c by omega]
  · show _ = Sym.eval _ (.ptr 0 ((13520 : Nat) : Int))
    rw [Run.eval_ptr0G, h23]
  · show _ = Sym.eval _ (.ptr 0 ((9632 : Nat) : Int))
    rw [Run.eval_ptr0G, h24]
  · show _ = Sym.eval _ (.ptr 0 ((288 : Nat) : Int))
    rw [Run.eval_ptr0G, h19]
  · show _ = Sym.eval _ (.ptr 0 ((6464 : Nat) : Int))
    rw [Run.eval_ptr0G, h25]

omit [Labels] in
theorem length_openPre {c : Nat} (hc : c ≤ 16) : (r.openPre c).length = 198 * c :=
  ParseMem.length_openingsB r.hsig hc

/-- **What the loop keeps through a block** that writes none of it. -/
theorem OpenMem.of_block (hpre : r.Pre) {c : Nat} (hc : c ≤ 16) {m m₁ : MachineData}
    {rs : List (BitVec 64 × Nat)} {S : SState} (hm : Match (r.envG m rs) S m₁)
    (hwf : (r.envG m rs).WF) (hfw : S.mem.all (·.r == 0) = true)
    (hn1 : Run.noWriteIn S 248 36 = true) (hn2 : Run.noWriteIn S 192 8 = true)
    (hn3 : Run.noWriteIn S 5936 18 = true) (hn4 : Run.noWriteIn S 6464 (198 * c) = true)
    (h : r.OpenMem c m.dmem) : r.OpenMem c m₁.dmem := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have l := length_openPre r hc
  refine ⟨r.bytesAt_keptG hpre hm hwf (by rw [r.hpk]; omega) h1 hfw (by rw [r.hpk]; exact hn1),
    r.bytesAt_keptG hpre hm hwf (by simp [length_wordBytes]) h2 hfw (by simp [length_wordBytes]; exact hn2),
    r.bytesAt_keptG hpre hm hwf (by rw [r.length_randomizer]; omega) h3 hfw
      (by rw [r.length_randomizer]; exact hn3),
    r.bytesAt_keptG hpre hm hwf (by omega) h4 hfw (by rw [l]; exact hn4)⟩

/-- **What the loop keeps through a call** that changes only `a .. a + n`. -/
theorem OpenMem.of_call (hpre : r.Pre) {c : Nat} (hc : c ≤ 16) {m m₁ : MachineData} {a n : Nat}
    (ha : a + n ≤ 14592) (hout : SameOutside m.dmem m₁.dmem (InRange (r.off a) n))
    (d1 : 284 ≤ a ∨ a + n ≤ 248) (d2 : 200 ≤ a ∨ a + n ≤ 192) (d3 : 5954 ≤ a ∨ a + n ≤ 5936)
    (d4 : 6464 + 198 * c ≤ a ∨ a + n ≤ 6464) (h : r.OpenMem c m.dmem) : r.OpenMem c m₁.dmem := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have l := length_openPre r hc
  refine ⟨keep r hpre h1 hout r.hpk (by omega) (by omega) ha,
    keep r hpre h2 hout (L := 8) (by simp [length_wordBytes]) (by omega) (by omega) ha,
    keep r hpre h3 hout (L := 18) r.length_randomizer (by omega) (by omega) ha,
    keep r hpre h4 hout (L := 198 * c) l (by omega) (by omega) ha⟩

end

@[expose] public section

variable (r : Run) [NativeRustcArm.Host]

/-- After the first `memcpy` of a turn: the path copied to `288`. -/
def MidA (c : Nat) (m : MachineData) : Prop :=
  r.Frame m ∧ r.OpenMem c m.dmem ∧ r.OpenRegs c m ∧
    BytesAt m.dmem (r.off 288) (slice r.sigBytes (36 + 198 * c) 180)

/-- After the second `memcpy` of a turn: the opening in rustc's layout at `13520`. -/
def MidB (c : Nat) (m : MachineData) : Prop :=
  r.Frame m ∧ r.OpenMem c m.dmem ∧ r.OpenRegs c m ∧
    BytesAt m.dmem (r.off 13520) (ParseMem.obytesB r.sigBytes c)

end

end Parse

end NativeRustcArm.SphincsVerifyProof
