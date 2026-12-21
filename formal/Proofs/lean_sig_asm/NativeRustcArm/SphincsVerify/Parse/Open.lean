module

public import NativeRustcArm.SphincsVerify.Parse.Util
public import NativeRustc.Sphincs.ParseMem
public import NativeRustcArm.SphincsVerify.Compose
public meta import Bridge.NativeRustcArm.Code.Sphincs.SphincsVerify.Part0
public meta import Bridge.NativeRustcArm.Code.Sphincs.SphincsVerify.Part1

/-!
# The openings' loop (`b1` to `b4`)

At `b1`, turn `c` (`AtOpen c`): the frame, the key at `72` (the message pointer's word at `64`),
the randomizer's copy at `6888`, the first `c` openings of the parsed signature at `7512`
(`openPre`), and the loop's registers. Turn `c` copies the raw opening `c` (the secret, then the
path: 220 bytes at `20 + 220 c` of the signature) into rustc's layout (the path, then the secret)
at `7512 + 220 c`, by direct copies into scratch and three `memcpy`s. Its blocks run with the raw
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
  BytesAt d (r.off 72) r.pkBytes ∧ BytesAt d (r.off 64) (wordBytes (UInt64.ofBitVec r.msgPtr)) ∧
    BytesAt d (r.off 6888) r.sig.randomizer ∧ BytesAt d (r.off 7512) (r.openPre c)

/-- The loop's registers at turn `c`. -/
def OpenRegs (c : Nat) (m : MachineData) : Prop :=
  RegIs m .X19 (r.off 16056) ∧ RegIs m .X20 r.sigPtr ∧ RegIs m .X21 (r.off 112) ∧
    RegIs m .X22 (r.sigPtr + BitVec.ofNat 64 (120 + 220 * c)) ∧
    RegIs m .X23 (BitVec.ofNat 64 (220 * (c + 1))) ∧ RegIs m .X24 (r.off 7512)

/-- **At `b1`, turn `c`.** -/
def AtOpen (c : Nat) (m : MachineData) : Prop :=
  r.Frame m ∧ r.OpenMem c m.dmem ∧ r.OpenRegs c m

end Run

end

namespace Parse

open NativeRustcArm.Sphincs.SphincsVerify

@[expose] public section

/-- `b1`, `b2`: the frame and the raw opening, X22 its byte `100`. -/
def openS : SState := init [(16960, true), (220, false)] (.ptr 0 0)
  [(.X29, .ptr 0 16864), (.X22, .ptr 1 100), (.X19, .ptr 0 16056), (.X21, .ptr 0 112),
   (.X24, .ptr 0 7512)]

/-- `b3`, `b4`: the frame. -/
def open3S : SState := init [(16960, true)] (.ptr 0 0)
  [(.X29, .ptr 0 16864), (.X24, .ptr 0 7512)]

end

set_option Elab.async false

sym_block run_b1 := exec b1 openS
sym_block run_b2 := exec b2 openS
sym_block run_b3 := exec b3 open3S
sym_block run_b4 := exec b4 open3S

public section

theorem next_x23 (c : Nat) :
    BitVec.ofNat 64 (220 * (c + 1)) + 220#64 = BitVec.ofNat 64 (220 * (c + 1 + 1)) := by
  rw [show 220#64 = BitVec.ofNat 64 220 from rfl, ← BitVec.ofNat_add,
    show 220 * (c + 1) + 220 = 220 * (c + 1 + 1) by omega]

theorem x23_ne {c : Nat} (hc : c < 16) :
    (BitVec.ofNat 64 (220 * (c + 1 + 1)) == 3960#64) = false := by
  rw [beq_eq_false_iff_ne]
  intro h
  have := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
  simp at this
  omega

theorem x23_eq : BitVec.ofNat 64 (220 * (16 + 1 + 1)) = 3960#64 := rfl

theorem addr_b3 (b : BitVec 64) (c : Nat) :
    b + BitVec.ofInt 64 7512 + BitVec.ofNat 64 (220 * (c + 1)) - 220#64 =
      b + BitVec.ofNat 64 (7512 + 220 * c) := by
  rw [show BitVec.ofInt 64 7512 = BitVec.ofNat 64 7512 from rfl,
    show 220#64 = BitVec.ofNat 64 220 from rfl, BitVec.add_assoc, ← BitVec.ofNat_add,
    show 7512 + 220 * (c + 1) = (7512 + 220 * c) + 220 by omega, BitVec.ofNat_add,
    ← BitVec.add_assoc, BitVec.add_sub_cancel]

variable (r : Run) [Kraken.Labels]

/-- **The openings' blocks start from a state of the loop**: the frame and the raw opening. -/
theorem match_open (hpre : r.Pre) {c : Nat} {m : MachineData} (hF : r.Frame m)
    (hR : r.OpenRegs c m) :
    Match (r.envG m [(r.sigPtr + BitVec.ofNat 64 (20 + 220 * c), 220)]) openS m := by
  obtain ⟨h19, h20, h21, h22, h23, h24⟩ := hR
  refine r.match_frameG hpre hF ⟨hF.2.1.trans (Run.eval_ptr0G r 16864).symm, ?_, ?_, ?_, ?_,
    trivial⟩ trivial trivial trivial
  · show _ = Sym.eval _ (.ptr 1 ((100 : Nat) : Int))
    rw [Run.eval_ptr1G, h22, BitVec.add_assoc, ← BitVec.ofNat_add,
      show 20 + 220 * c + 100 = 120 + 220 * c by omega]
  · show _ = Sym.eval _ (.ptr 0 ((16056 : Nat) : Int))
    rw [Run.eval_ptr0G, h19]
  · show _ = Sym.eval _ (.ptr 0 ((112 : Nat) : Int))
    rw [Run.eval_ptr0G, h21]
  · show _ = Sym.eval _ (.ptr 0 ((7512 : Nat) : Int))
    rw [Run.eval_ptr0G, h24]

omit [Kraken.Labels] in
theorem length_openPre {c : Nat} (hc : c ≤ 17) : (r.openPre c).length = 220 * c :=
  ParseMem.length_openingsB r.hsig hc

/-- **What the loop keeps through a block** that writes none of it. -/
theorem OpenMem.of_block (hpre : r.Pre) {c : Nat} (hc : c ≤ 17) {m m₁ : MachineData}
    {rs : List (BitVec 64 × Nat)} {S : SState} (hm : Match (r.envG m rs) S m₁)
    (hwf : (r.envG m rs).WF) (hfw : S.mem.all (·.r == 0) = true)
    (hn1 : Run.noWriteIn S 72 40 = true) (hn2 : Run.noWriteIn S 64 8 = true)
    (hn3 : Run.noWriteIn S 6888 20 = true) (hn4 : Run.noWriteIn S 7512 (220 * c) = true)
    (h : r.OpenMem c m.dmem) : r.OpenMem c m₁.dmem := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have l := length_openPre r hc
  refine ⟨r.bytesAt_keptG hpre hm hwf (by rw [r.hpk]; omega) h1 hfw (by rw [r.hpk]; exact hn1),
    r.bytesAt_keptG hpre hm hwf (by simp [length_wordBytes]) h2 hfw (by simp [length_wordBytes]; exact hn2),
    r.bytesAt_keptG hpre hm hwf (by rw [r.length_randomizer]; omega) h3 hfw
      (by rw [r.length_randomizer]; exact hn3),
    r.bytesAt_keptG hpre hm hwf (by omega) h4 hfw (by rw [l]; exact hn4)⟩

/-- **What the loop keeps through a call** that changes only `a .. a + n`. -/
theorem OpenMem.of_call (hpre : r.Pre) {c : Nat} (hc : c ≤ 17) {m m₁ : MachineData} {a n : Nat}
    (ha : a + n ≤ 16960) (hout : SameOutside m.dmem m₁.dmem (InRange (r.off a) n))
    (d1 : 112 ≤ a ∨ a + n ≤ 72) (d2 : 72 ≤ a ∨ a + n ≤ 64) (d3 : 6908 ≤ a ∨ a + n ≤ 6888)
    (d4 : 7512 + 220 * c ≤ a ∨ a + n ≤ 7512) (h : r.OpenMem c m.dmem) : r.OpenMem c m₁.dmem := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have l := length_openPre r hc
  refine ⟨keep r hpre h1 hout r.hpk (by omega) (by omega) ha,
    keep r hpre h2 hout (L := 8) (by simp [length_wordBytes]) (by omega) (by omega) ha,
    keep r hpre h3 hout (L := 20) r.length_randomizer (by omega) (by omega) ha,
    keep r hpre h4 hout (L := 220 * c) l (by omega) (by omega) ha⟩

end

@[expose] public section

variable (r : Run) [NativeRustcArm.Host]

/-- After the first `memcpy` of a turn: the path copied to `112`. -/
def MidA (c : Nat) (m : MachineData) : Prop :=
  r.Frame m ∧ r.OpenMem c m.dmem ∧ r.OpenRegs c m ∧
    BytesAt m.dmem (r.off 112) (slice r.sigBytes (40 + 220 * c) 200)

/-- After the second `memcpy` of a turn: the opening in rustc's layout at `16056`. -/
def MidB (c : Nat) (m : MachineData) : Prop :=
  r.Frame m ∧ r.OpenMem c m.dmem ∧ r.OpenRegs c m ∧
    BytesAt m.dmem (r.off 16056) (ParseMem.obytesB r.sigBytes c)

end

end Parse

end NativeRustcArm.SphincsVerifyProof
