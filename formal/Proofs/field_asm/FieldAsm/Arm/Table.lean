module

public import FieldAsm.Arm.Run
public import FieldAsm.Common.Powers
import Kraken.AArch64.Parser

/-!
# The table block of the `K` inverse

`k_inv_neon*.s` raises `v` to `2^7`, `2^15` or `2^31` by sixteen lookups, one per nibble of `v`, and their sum.

A lemma here runs each instruction of the block: all write general registers but the last, which writes `v0`.
-/

@[expose] public section

namespace FieldAsm.Arm

open LeanVM.Parameters FieldAsm.Statement FieldAsm.Statement.Arm NativeRustcArm

/-- Reading a general register after a write of one. -/
theorem getXReg_setXReg (regs : Reg64s) (r r' : XReg) (v : BitVec 64) :
    (regs.setXReg r v).getXReg r' = if r = r' then .ofBitVec v else regs.getXReg r' := by
  cases r <;> cases r' <;> rfl

/-- A write of a general register leaves the stack pointer. -/
theorem SP_setXReg (regs : Reg64s) (r : XReg) (v : BitVec 64) : (regs.setXReg r v).SP = regs.SP := by
  cases r <;> rfl

/-- A 64-bit register read at its full width. -/
theorem take_self (x : BitVec 64) : x.take 64 = x := BitVec.extractLsb'_eq_self

/-- The low quadword, as `take 64` reads it. -/
theorem take_low (v : BitVec 128) : v.take 64 = low v := extractLsb'_eq_low v

/-- The low four bits, widened back, are the low nibble. -/
theorem zeroExtend_take_4 (x : BitVec 64) : BitVec.zeroExtend 64 (x.take 4) = x &&& 15#64 := by
  ext i hi
  simp only [BitVec.take, BitVec.getElem_and, bit_15 i hi]
  by_cases h : i < 4 <;> simp [h, BitVec.getLsbD_eq_getElem hi]

/-- `ubfx dst, src, #4p, #4` writes nibble `p` of `src` to `dst`. -/
theorem all_ubfm [Labels] {dst src : XReg} {p : Nat} (hp : p < 16) {s : MachineData} {r : Std.Rco Int64}
    {next : MachineData → Effects} {jmp : Int64 → MachineData → Effects} {post : MachineState → Prop}
    (h : (next { s with regs := s.regs.setXReg dst (((s.regs.getXReg src).toBitVec >>> (4 * p)) &&& 15#64) }).All
      post) :
    (Directive.interp
      (.instr ⸨instr| ubfm ❰(dst : RegOrZr .W64)❱, ❰(src : RegOrZr .W64)❱, #❰4 * p❱, #❰4 * p + 3❱ ⸩)
      s r next jmp).All post := by
  simp only [Directive.interp, Instr.interp, Operation.interp, Effects.All, MachineData.setRegOrZr,
    Reg64s.getRegOrZr, Reg64s.setRegOrZr, RegOrZr.base, Reg64s.getRegOrZr64, Reg64s.setRegOrZr64, evalUBFM,
    RegWidth.bits, MemWidth.bits, take_self]
  rw [Nat.mod_eq_of_lt (show 4 * p + 3 < 64 by omega), Nat.mod_eq_of_lt (show 4 * p < 64 by omega)]
  simp only [ge_iff_le, show 4 * p ≤ 4 * p + 3 by omega, ↓reduceIte]
  rwa [show 4 * p + 3 - 4 * p + 1 = 4 by omega, zeroExtend_take_4]

/-- Writing a general register its own value changes nothing. -/
theorem setXReg_getXReg (regs : Reg64s) (r : XReg) : regs.setXReg r (regs.getXReg r).toBitVec = regs := by
  cases r <;> rfl

/-- Writing a general register twice keeps the second value. -/
theorem setXReg_setXReg (regs : Reg64s) (r : XReg) (v w : BitVec 64) :
    (regs.setXReg r v).setXReg r w = regs.setXReg r w := by
  cases r <;> rfl

/-- `add dst, src, #d` writes `src + d` to `dst`. -/
theorem all_add [Labels] {dst src : XReg} {d : Nat} (hd : d < 2 ^ 63) {s : MachineData} {r : Std.Rco Int64}
    {next : MachineData → Effects} {jmp : Int64 → MachineData → Effects} {post : MachineState → Prop}
    (h : (next { s with regs := s.regs.setXReg dst ((s.regs.getXReg src).toBitVec + BitVec.ofNat 64 d) }).All
      post) :
    (Directive.interp (.instr ⸨instr| add ❰(dst : RegOrSp .W64)❱, ❰(src : RegOrSp .W64)❱, #❰Int64.ofNat d❱ ⸩)
      s r next jmp).All post := by
  simp only [Directive.interp, Instr.interp, Operation.interp, Effects.All, MachineData.setRegOrSp,
    Reg64s.getRegOrSp, Reg64s.setRegOrSp, RegOrSp.base, Reg64s.getRegOrSp64, Reg64s.setRegOrSp64, RegWidth.bits,
    MemWidth.bits, take_self, ExtOrImmReg.interp, ConstExpr.interp, Int64.toInt_ofNat_of_lt hd, BitVec.ofInt_natCast]
  exact h

/-- `eor dst, src1, src2` writes `src1 ^^^ src2` to `dst`. -/
theorem all_eor [Labels] {dst src1 src2 : XReg} {s : MachineData} {r : Std.Rco Int64}
    {next : MachineData → Effects} {jmp : Int64 → MachineData → Effects} {post : MachineState → Prop}
    (h : (next { s with
      regs := s.regs.setXReg dst ((s.regs.getXReg src1).toBitVec ^^^ (s.regs.getXReg src2).toBitVec) }).All post) :
    (Directive.interp
      (.instr ⸨instr| eor ❰(dst : RegOrZr .W64)❱, ❰(src1 : RegOrZr .W64)❱, ❰(src2 : RegOrZr .W64)❱ ⸩)
      s r next jmp).All post := by
  simp only [Directive.interp, Instr.interp, Operation.interp, Effects.All, MachineData.setRegOrZr,
    Reg64s.getRegOrZr, Reg64s.setRegOrZr, RegOrZr.base, Reg64s.getRegOrZr64, Reg64s.setRegOrZr64, RegWidth.bits,
    MemWidth.bits, take_self, ShiftRegExpr.interp, show (Int64.toInt 0).toNat = 0 from rfl, BitVec.shiftLeft_zero]
  exact h

/-- The address `[a, b, lsl #3]`. -/
theorem addr_lsl3 (a b : BitVec 64) :
    BitVec.ofInt 64 (a.signed + b.unsigned <<< 3) = a + BitVec.ofNat 64 (8 * b.toNat) := by
  rw [BitVec.signed, BitVec.unsigned, Int.shiftLeft_eq, BitVec.ofInt_add, BitVec.ofInt_toInt,
    show (b.toNat : Int) * 2 ^ 3 = ((8 * b.toNat : Nat) : Int) by omega, BitVec.ofInt_natCast]

/-- `ldr dst, [x0, x10, lsl #3]` writes the word it loads to `dst`. -/
theorem all_ldr [Labels] {dst : XReg} {s : MachineData} {r : Std.Rco Int64}
    {next : MachineData → Effects} {jmp : Int64 → MachineData → Effects} {post : MachineState → Prop} (i : Int)
    (hl : Mem.loadInt s.dmem
      ((s.regs.getXReg .X0).toBitVec + BitVec.ofNat 64 (8 * (s.regs.getXReg .X10).toBitVec.toNat)) 8 = some i)
    (h : (next { s with regs := s.regs.setXReg dst (BitVec.ofInt 64 i) }).All post) :
    (Directive.interp (.instr ⸨instr| ldr ❰(dst : RegOrZr .W64)❱, [x0, x10, lsl #3] ⸩)
      s r next jmp).All post := by
  simp only [Directive.interp, Instr.interp, Operation.interp, Effects.All, MachineData.setRegOrZr,
    Reg64s.setRegOrZr, RegOrZr.base, Reg64s.getRegOrZr64, Reg64s.setRegOrZr64, RegWidth.bits,
    MemWidth.bits, take_self, AddrOrLit.interpLoad, AddrExpr.interpLoad, AddrExpr.checkSPAlignment, AddrExpr.eval,
    MachineData.load, Reg64s.getRegOrSp, RegOrSp.base, Reg64s.getRegOrSp64, MemExtRegExpr.interp,
    BitVec.apply_mem_extend, addr_lsl3, MemWidth.bytes, hl]
  exact h

/-- `fmov x9, d0` writes `v0`'s low quadword to `x9`. -/
theorem all_fmov_from [Labels] {s : MachineData} {r : Std.Rco Int64}
    {next : MachineData → Effects} {jmp : Int64 → MachineData → Effects} {post : MachineState → Prop}
    (h : (next { s with regs := s.regs.setXReg .X9 (low (s.vregs.get .V0)) }).All post) :
    (Directive.interp (.instr ⸨instr| fmov x9, d0 ⸩) s r next jmp).All post := by
  simp only [Directive.interp, Instr.interp, Operation.interp, Effects.All, MachineData.setRegOrZr,
    Reg64s.setRegOrZr, Reg64s.setRegOrZr64, RegWidth.bits, MemWidth.bits, VRegs.read, take_low]
  exact h

/-- `fmov d0, x12` writes `x12` to `v0`, its high quadword cleared. -/
theorem all_fmov_to [Labels] {s : MachineData} {r : Std.Rco Int64}
    {next : MachineData → Effects} {jmp : Int64 → MachineData → Effects} {post : MachineState → Prop}
    (h : (next { s with vregs := s.vregs.set .V0 ((s.regs.getXReg .X12).toBitVec.setWidth 128) }).All post) :
    (Directive.interp (.instr ⸨instr| fmov d0, x12 ⸩) s r next jmp).All post := by
  simp only [Directive.interp, Instr.interp, Operation.interp, Effects.All,
    Reg64s.getRegOrZr, RegOrZr.base, Reg64s.getRegOrZr64, RegWidth.bits, MemWidth.bits, take_self, VRegs.write]
  exact h

/-- `mov dst.16b, v0.16b` copies `v0` to `dst`. -/
theorem all_mov [Labels] {dst : VReg} {s : MachineData} {r : Std.Rco Int64}
    {next : MachineData → Effects} {jmp : Int64 → MachineData → Effects} {post : MachineState → Prop}
    (h : (next { s with vregs := s.vregs.set dst (s.vregs.get .V0) }).All post) :
    (Directive.interp (.instr ⸨instr| mov v❰dst❱, v0.16b ⸩) s r next jmp).All post := by
  simp only [Directive.interp, Instr.interp, Operation.interp, Effects.All, MachineData.setV, BitVec.or_self]
  exact h

/-- `add x10, x10, #d` when `d` is not zero. -/
def addOff (d : Nat) : Program := if d = 0 then [] else ⸨prog| add x10, x10, #❰Int64.ofNat d❱ ⸩

/-- The offset adds `d` to `x10`. -/
theorem runs_addOff [Host] {rest : Program} {Q : MachineData → Prop} {d : Nat} (hd : d < 2 ^ 63) {s : MachineData}
    (hk : Runs rest { s with regs := s.regs.setXReg .X10 ((s.regs.getXReg .X10).toBitVec + BitVec.ofNat 64 d) } Q) :
    Runs (addOff d ++ rest) s Q := by
  unfold addOff
  split
  · subst d
    simpa only [List.nil_append, BitVec.ofNat_eq_ofNat, BitVec.add_zero, setXReg_getXReg] using hk
  · exact runs_step _ (fun _ _ _ _ hn => all_add hd hn) hk

/-- Loads word `16 p + n` of table `j` into `dst`, `n` nibble `p` of `x9`. -/
def load (j : Fin 3) (p : Nat) (dst : XReg) : Program :=
  ⸨prog| ubfm x10, x9, #❰4 * p❱, #❰4 * p + 3❱ ⸩ ++ addOff (256 * j.val + 16 * p) ++
    ⸨prog| ldr ❰(dst : RegOrZr .W64)❱, [x0, x10, lsl #3] ⸩

/-- A load writes word `16 p + n` of table `j` to `dst`, `n` nibble `p` of `x9`, and only `x10` besides. -/
theorem runs_load [Host] {rest : Program} {Q : MachineData → Prop} (j : Fin 3) (p : Nat) (dst : XReg)
    (hp : p < 16) (s : MachineData) (hP : Powers s.dmem (s.regs.getXReg .X0).toBitVec)
    (hk : ∀ s', (s'.regs.getXReg dst).toBitVec = bits (word j (s.regs.getXReg .X9).toBitVec p) →
      (∀ r, r ≠ .X10 → r ≠ dst → s'.regs.getXReg r = s.regs.getXReg r) → s'.regs.SP = s.regs.SP →
        s'.vregs = s.vregs →
        s'.status = s.status → s'.dmem = s.dmem → Runs rest s' Q) :
    Runs (load j p dst ++ rest) s Q := by
  simp only [load, List.append_assoc, List.cons_append, List.nil_append]
  generalize hv : (s.regs.getXReg .X9).toBitVec = v at hk
  have hn : ((v >>> (4 * p)) &&& 15#64).toNat < 16 := toNat_and_15 _
  have hw := hP.word j (16 * p + ((v >>> (4 * p)) &&& 15#64).toNat) (by omega)
  refine runs_step _ (fun _ _ _ _ hn => all_ubfm hp hn) ?_
  refine runs_addOff (by omega) ?_
  dsimp only
  simp only [getXReg_setXReg, ↓reduceIte, UInt64.toBitVec_ofBitVec, setXReg_setXReg, hv]
  generalize hx : (v >>> (4 * p) &&& 15#64) + BitVec.ofNat 64 (256 * j.val + 16 * p) = x10
  have hx' : x10.toNat = 256 * j.val + (16 * p + ((v >>> (4 * p)) &&& 15#64).toNat) := by
    rw [← hx, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have hl : Mem.loadInt s.dmem (((s.regs.setXReg .X10 x10).getXReg .X0).toBitVec +
      BitVec.ofNat 64 (8 * ((s.regs.setXReg .X10 x10).getXReg .X10).toBitVec.toNat)) 8 =
        some ((word j v p).lane.toNat : Int) := by
    simp only [getXReg_setXReg, reduceCtorEq, ↓reduceIte, UInt64.toBitVec_ofBitVec, hx']
    exact hw
  refine runs_step { s with regs := (s.regs.setXReg .X10 x10).setXReg dst (bits (word j v p)) }
    (fun _ _ _ _ hn => all_ldr _ hl (by rw [ofInt_lane]; exact hn)) ?_
  refine hk _ ?_ (fun r h10 hd => ?_) ?_ rfl rfl rfl
  · simp only [getXReg_setXReg, ↓reduceIte, UInt64.toBitVec_ofBitVec]
  · simp only [getXReg_setXReg, Ne.symm h10, Ne.symm hd, ↓reduceIte]
  · simp only [SP_setXReg]

/-- After the table's nibbles below `p`: `x9` holds `v`, `x12 ^^^ x13` the sum of their words, nothing else moved. -/
structure TabState (j : Fin 3) (v : BitVec 64) (s₀ s : MachineData) (p : Nat) : Prop where
  x9 : (s.regs.getXReg .X9).toBitVec = v
  sum : (s.regs.getXReg .X12).toBitVec ^^^ (s.regs.getXReg .X13).toBitVec = bits (sumUpTo (word j v) p)
  keep : ∀ r ∉ kInvGprs, s.regs.getXReg r = s₀.regs.getXReg r
  sp : s.regs.SP = s₀.regs.SP
  vregs : s.vregs = s₀.vregs
  status : s.status = s₀.status
  dmem : s.dmem = s₀.dmem

/-- The accumulator of nibble `p`: `x12` when even, `x13` when odd. -/
def acc (p : Nat) : XReg := if p % 2 = 0 then .X12 else .X13

/-- Nibble `p` of `x9`, XORed into its accumulator from table `j`. -/
def nibbleXor (j : Fin 3) (p : Nat) : Program :=
  load j p .X11 ++ ⸨prog| eor ❰(acc p : RegOrZr .W64)❱, ❰(acc p : RegOrZr .W64)❱, x11 ⸩

/-- A nibble block adds its word to `x12 ^^^ x13`. -/
theorem runs_nibbleXor [Host] {rest : Program} {Q : MachineData → Prop}
    (j : Fin 3) (v : BitVec 64) (s₀ s : MachineData) (p : Nat) (hp : p < 16)
    (hP : Powers s₀.dmem (s₀.regs.getXReg .X0).toBitVec) (hs : TabState j v s₀ s p)
    (hk : ∀ s', TabState j v s₀ s' (p + 1) → Runs rest s' Q) :
    Runs (nibbleXor j p ++ rest) s Q := by
  have hacc : acc p = .X12 ∨ acc p = .X13 := by unfold acc; split <;> simp
  rw [nibbleXor, List.append_assoc]
  refine runs_load j p .X11 hp s (by rw [hs.dmem, hs.keep .X0 (by simp)]; exact hP) fun s1 h11 h1 hsp hv hst hd => ?_
  refine runs_step _ (fun _ _ _ _ hn => all_eor hn) ?_
  rw [hs.x9] at h11
  refine hk _ ⟨?_, ?_, fun r hr => ?_, by simp only [SP_setXReg, hsp, hs.sp], by rw [← hs.vregs, ← hv],
    by rw [← hs.status, ← hst], by rw [← hs.dmem, ← hd]⟩
  · rcases hacc with h | h <;> simp only [getXReg_setXReg, h, reduceCtorEq, ↓reduceIte] <;>
      rw [h1 _ (by decide) (by decide), hs.x9]
  · rcases hacc with h | h <;> simp only [getXReg_setXReg, h, reduceCtorEq, ↓reduceIte, UInt64.toBitVec_ofBitVec] <;>
      rw [h11, h1 .X12 (by decide) (by decide), h1 .X13 (by decide) (by decide), sumUpTo, bits_add, ← hs.sum] <;>
      ac_rfl
  · have h10 : r ≠ .X10 := by rintro rfl; simp at hr
    have h11 : r ≠ .X11 := by rintro rfl; simp at hr
    have hne : acc p ≠ r := by rintro rfl; rcases hacc with h | h <;> rw [h] at hr <;> simp at hr
    simp only [getXReg_setXReg, hne, ↓reduceIte]
    rw [h1 r h10 h11, hs.keep r hr]

/-- Nibbles `p` to `p + n - 1`, each XORed into its accumulator. -/
def nibbles (j : Fin 3) : Nat → Nat → Program
  | _, 0 => []
  | p, n + 1 => nibbleXor j p ++ nibbles j (p + 1) n

/-- Nibbles `p` to `p + n - 1` add their words to `x12 ^^^ x13`. -/
theorem runs_nibbles [Host] {rest : Program} {Q : MachineData → Prop}
    (j : Fin 3) (v : BitVec 64) (s₀ : MachineData) (hP : Powers s₀.dmem (s₀.regs.getXReg .X0).toBitVec) :
    ∀ (n p : Nat) (s : MachineData), p + n ≤ 16 → TabState j v s₀ s p →
      (∀ s', TabState j v s₀ s' (p + n) → Runs rest s' Q) → Runs (nibbles j p n ++ rest) s Q
  | 0, _, _, _, hs, hk => hk _ hs
  | n + 1, p, s, hn, hs, hk => by
    rw [nibbles, List.append_assoc]
    refine runs_nibbleXor j v s₀ s p (by omega) hP hs fun s' hs' => ?_
    refine runs_nibbles j v s₀ hP n (p + 1) s' (by omega) hs' fun s'' h => hk s'' ?_
    rwa [show p + 1 + n = p + (n + 1) by omega] at h

/-- Table `j`'s block: the power of `v0`'s low word by a sum of sixteen lookups. -/
def tableBlock (j : Fin 3) : Program :=
  ⸨prog| fmov x9, d0 ⸩ ++ load j 0 .X12 ++ load j 1 .X13 ++ nibbles j 2 14 ++ ⸨prog|
    eor x12, x12, x13
    fmov d0, x12
  ⸩

/-- Table `j`'s block raises `v0`'s low word to `2^(powerRuns j)`. -/
theorem runs_table [Host] {rest : Program} {Q : MachineData → Prop}
    (j : Fin 3) (u : K) (s : MachineData) (h0 : low (vreg s .V0) = bits u)
    (hP : Powers s.dmem (s.regs.getXReg .X0).toBitVec)
    (hk : ∀ s', low (vreg s' .V0) = bits (K.powTwoPow u (powerRuns j)) → KeepsGprs kInvGprs [.V0] s s' →
      Runs rest s' Q) :
    Runs (tableBlock j ++ rest) s Q := by
  simp only [tableBlock, List.append_assoc, List.cons_append, List.nil_append]
  refine runs_step _ (fun _ _ _ _ hn => all_fmov_from hn) ?_
  refine runs_load j 0 .X12 (by omega) _ hP fun s1 h12 k1 sp1 v1 st1 d1 => ?_
  refine runs_load j 1 .X13 (by omega) _ (by rw [d1, k1 .X0 (by decide) (by decide)]; exact hP)
    fun s2 h13 k2 sp2 v2 st2 d2 => ?_
  dsimp only at h12 k1 sp1 v1 st1 d1
  simp only [getXReg_setXReg, ↓reduceIte, UInt64.toBitVec_ofBitVec] at h12
  rw [k1 .X9 (by decide) (by decide)] at h13
  simp only [getXReg_setXReg, ↓reduceIte, UInt64.toBitVec_ofBitVec] at h13
  have h0' : low (s.vregs.get .V0) = bits u := h0
  rw [h0'] at h12 h13
  refine runs_nibbles j (bits u) s hP 14 2 s2 (by omega) ⟨?_, ?_, fun r hr => ?_, ?_, ?_, ?_, ?_⟩
    fun s3 hs => ?_
  · rw [k2 .X9 (by decide) (by decide), k1 .X9 (by decide) (by decide)]
    simp only [getXReg_setXReg, ↓reduceIte, UInt64.toBitVec_ofBitVec, h0']
  · rw [h13, k2 .X12 (by decide) (by decide), h12]
    simp only [sumUpTo, bits_add, show bits 0 = 0#64 from rfl, BitVec.zero_xor]
  · have h10 : r ≠ .X10 := by rintro rfl; simp at hr
    rw [k2 r h10 (by rintro rfl; simp at hr), k1 r h10 (by rintro rfl; simp at hr)]
    simp only [getXReg_setXReg, show XReg.X9 ≠ r by rintro rfl; simp at hr, ↓reduceIte]
  · rw [sp2, sp1, SP_setXReg]
  · rw [v2, v1]
  · rw [st2, st1]
  · rw [d2, d1]
  refine runs_step _ (fun _ _ _ _ hn => all_eor hn) ?_
  refine runs_step _ (fun _ _ _ _ hn => all_fmov_to hn) ?_
  refine hk _ ?_ (KeepsGprs.intro (fun r hr => ?_) (by simp only [SP_setXReg, hs.sp]) hs.status hs.dmem
    fun r hr => ?_)
  · simp only [vreg, VRegs.get_set_self, getXReg_setXReg, ↓reduceIte, UInt64.toBitVec_ofBitVec, low]
    rw [BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_eq, hs.sum, sumUpTo_word]
  · simp only [getXReg_setXReg, show XReg.X12 ≠ r by rintro rfl; simp at hr, ↓reduceIte]
    exact hs.keep r hr
  · rw [VRegs.get_set_of_ne _ (by rintro rfl; simp at hr), hs.vregs]

end FieldAsm.Arm
