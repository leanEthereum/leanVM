module

public import FieldAsm.X64.Run
public import FieldAsm.Common.Powers
import Kraken.X64.Parser

/-!
# The table block of the `K` inverse

`k_inv_avx.s` raises `v` to `2^7`, `2^15` or `2^31` by sixteen lookups, one per nibble of `v`, and their sum.

Squaring is additive, so the sum is the power of `v`.
-/

@[expose] public section

namespace FieldAsm.X64

open LeanVM.Parameters FieldAsm.Statement FieldAsm.Statement.X64

/-- One directive that writes only general registers and the flags: from `s` it falls through to registers `R`. -/
theorem wp_regs [Host] {d : Directive} {p : Program} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} (R : Reg64s)
    (h : ∀ r next jmp post, (∀ st, (next { s with regs := R, status := st }).All post) →
      (d.interp s r next jmp).All post)
    (hp : ∀ st, Program.wp p Q E { s with regs := R, status := st }) : Program.wp (d :: p) Q E s := by
  refine Program.wp_cons fun k hk => Host.eventually_of_interp (p := []) hk (h _ _ _ _ fun st => ?_)
  exact Or.inl ⟨rfl, hp st⟩

/-- A full 64-bit general register reads as itself. -/
theorem get_low64 (regs : Reg64s) (r : Reg64) : regs.get (.low r .W64) = regs.get64 r := by
  simp [Reg64s.get, Reg.base, Reg.offset, BitVec.drop, BitVec.take]

/-- A full 64-bit general register writes as itself. -/
theorem set_low64 (regs : Reg64s) (r : Reg64) (v : BitVec 64) : regs.set (.low r .W64) v = regs.set64 r v := rfl

/-- Reading a general register after a write of one. -/
theorem get64_set64 (regs : Reg64s) (r r' : Reg64) (v : BitVec 64) :
    (regs.set64 r v).get64 r' = if r = r' then v else regs.get64 r' := by
  cases r <;> cases r' <;> rfl

/-- `mov %src, %dst`. -/
def movq (src dst : Reg64) : Directive :=
  .instr (.regular .W64 .W64 (.mov (.reg (.low dst .W64)) (.regOrMem (.reg (.low src .W64)))))

/-- `shr $c, %rcx`. -/
def shrRcx (c : Nat) : Directive :=
  .instr (.regular .W64 .W64 (.shr (.reg (.low .rcx .W64)) (.imm8 (.int64 (.ofNat c)))))

/-- `and $15, %rcx`. -/
def andRcx : Directive :=
  .instr (.regular .W64 .W64 (.and (.reg (.low .rcx .W64)) (.imm (.int64 15))))

/-- The table word at `disp(%rdi, %rcx, 8)`. -/
def tableWord (disp : Nat) : Operand .W64 :=
  .regOrMem (.mem ⟨some (.reg .rdi), some ⟨.rcx, .W64⟩, .int64 (.ofNat disp)⟩)

/-- `mov disp(%rdi, %rcx, 8), %acc`. -/
def movLoad (disp : Nat) (acc : Reg64) : Directive :=
  .instr (.regular .W64 .W64 (.mov (.reg (.low acc .W64)) (tableWord disp)))

/-- `xor disp(%rdi, %rcx, 8), %acc`. -/
def xorLoad (disp : Nat) (acc : Reg64) : Directive :=
  .instr (.regular .W64 .W64 (.xor (.reg (.low acc .W64)) (tableWord disp)))

/-- The address of word `16 p + x` of table `j`. -/
theorem table_addr (base x : BitVec 64) (d j p : Nat) (hx : x.toNat < 16) (hd : d = 2048 * j + 128 * p)
    (hd' : d < 2 ^ 63) :
    BitVec.ofInt 64 ((BitVec.toAddressSize (address_size := ⟨.W64⟩) base).signed +
      (BitVec.toAddressSize (address_size := ⟨.W64⟩) x).signed * ↑Width.W64.bytes +
        (Int64.ofNat d).toInt) = base + BitVec.ofNat 64 (8 * (256 * j + (16 * p + x.toNat))) := by
  have hx' : x.toInt = x.toNat := BitVec.toInt_eq_toNat_of_lt (by omega)
  subst hd
  simp only [BitVec.toAddressSize, BitVec.take, BitVec.extractLsb'_eq_self, BitVec.signed, hx',
    Int64.toInt_ofNat_of_lt hd']
  change BitVec.ofInt 64 (base.toInt + (x.toNat : Int) * 8 + ((2048 * j + 128 * p : Nat) : Int)) = _
  rw [Int.add_assoc,
    show (x.toNat : Int) * 8 + ((2048 * j + 128 * p : Nat) : Int) =
      ((8 * (256 * j + (16 * p + x.toNat)) : Nat) : Int) by omega,
    BitVec.ofInt_add, BitVec.ofInt_toInt, BitVec.ofInt_natCast]

/-- Writing a general register twice keeps the second value. -/
theorem set64_set64 (regs : Reg64s) (r : Reg64) (v w : BitVec 64) : (regs.set64 r v).set64 r w = regs.set64 r w := by
  cases r <;> rfl

/-- The immediate of `and $15`. -/
theorem imm15 (x : Int64) : BitVec.truncate Width.W64.bits x.toBitVec = x.toBitVec := BitVec.setWidth_eq _

/-- Runs the next instruction that writes only general registers and the flags, rewriting with `hs`. -/
scoped macro "gpr_step" " [" hs:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  refine wp_regs ?gprR (fun r next jmp post hn => ?gprH) ?gprP
  case gprH =>
    simp only [movq, shrRcx, andRcx, xorLoad, movLoad, tableWord, Directive.interp, Instr.interp, Operation.interp,
      Effects.All, RegOrMem.interp, Operand.interp, MachineData.set, MachineData.setReg, MachineData.load,
      Effects.All_require_read_access, AddrExpr.interp, ShiftCountExpr.interpMasked, ShiftCountExpr.interp,
      ConstExpr.interp, get_low64, set_low64, get64_set64, set64_set64, reduceCtorEq, ite_true, ite_false,
      Bool.false_eq_true, BitVec.ushiftRight_eq, Width.bits, BitVec.setWidth_eq, Int64.toBitVec_ofNat, $hs,*] at hn ⊢
    intros
    exact hn _
  intro st
  try dsimp only))

/-- A write of a register the `K` inverse may write leaves the others. -/
theorem keep_set64 {r : Reg64} (hr : r ∉ kInvGprs) (x : Reg64) (hx : x ∈ kInvGprs) (regs : Reg64s) (v : BitVec 64) :
    (regs.set64 x v).get64 r = regs.get64 r := by
  rw [get64_set64]
  split
  · subst_vars
    exact absurd hx hr
  · rfl

/-- A shift count below 64, as `shr` reads it. -/
theorem shift_count (c : Nat) (hc : c < 64) : ((Int64.ofNat c).toBitVec.take 8).toNat &&& 63 = c := by
  rw [show 63 = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  simp [BitVec.take]
  omega

/-- After the table's nibbles below `p`: `rax` holds `v`, `rdx ^^^ rsi` the sum of their words, nothing else moved. -/
structure TabState (j : Fin 3) (v : BitVec 64) (s₀ s : MachineData) (p : Nat) : Prop where
  rax : s.regs.get64 .rax = v
  sum : s.regs.get64 .rdx ^^^ s.regs.get64 .rsi = bits (sumUpTo (word j v) p)
  keep : ∀ r ∉ kInvGprs, s.regs.get64 r = s₀.regs.get64 r
  zmms : s.zmms = s₀.zmms
  df : s.df = s₀.df
  dmem : s.dmem = s₀.dmem

/-- Nibble `p` of `rax`, XORed into `acc` from table `j`. -/
def nibbleXor (j : Fin 3) (p : Nat) (acc : Reg64) : Program :=
  [movq .rax .rcx, shrRcx (4 * p), andRcx, xorLoad (2048 * j + 128 * p) acc]

/-- A nibble block adds its word to `rdx ^^^ rsi`. -/
theorem wp_nibbleXor [Host] {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    (j : Fin 3) (v : BitVec 64) (s₀ s : MachineData) (p : Nat) (acc : Reg64) (hp : 1 ≤ p) (hp' : p < 16)
    (hacc : acc = .rdx ∨ acc = .rsi) (hP : Powers s₀.dmem (s₀.regs.get64 .rdi)) (hs : TabState j v s₀ s p)
    (hk : ∀ s', TabState j v s₀ s' (p + 1) → Program.wp rest Q E s') :
    Program.wp (nibbleXor j p acc ++ rest) Q E s := by
  have hne : Reg64.rcx ≠ acc := by rcases hacc with rfl | rfl <;> decide
  have hx := toNat_and_15 (v >>> (4 * p))
  have hw := hP.word j (16 * p + ((v >>> (4 * p)) &&& 15).toNat) (by omega)
  rw [← hs.dmem, ← hs.keep .rdi (by simp)] at hw
  gpr_step [hs.rax]
  gpr_step [shift_count (4 * p) (by omega), show (4 * p == 0) = false by simp; omega,
    show (4 * p == 1) = false by simp; omega, show 4 * p < Width.W64.bits from show 4 * p < 64 by omega]
  gpr_step []
  gpr_step [hne, table_addr _ _ _ j p hx rfl (by omega), show Width.W64.bytes = 8 from rfl, hw, ofInt_lane]
  refine hk _ ⟨?_, ?_, fun r hr => ?_, hs.zmms, hs.df, hs.dmem⟩
  · rcases hacc with rfl | rfl <;> simp only [get64_set64, reduceCtorEq, ite_false, hs.rax]
  · rcases hacc with rfl | rfl <;> simp only [get64_set64, reduceCtorEq, ite_true, ite_false] <;>
      rw [sumUpTo, bits_add, ← hs.sum, word] <;> ac_rfl
  · rw [keep_set64 hr acc (by rcases hacc with rfl | rfl <;> simp), keep_set64 hr .rcx (by simp)]
    exact hs.keep r hr

/-- Nibbles `p` to `p + n - 1`, XORed into `rdx` when even and `rsi` when odd. -/
def nibbles (j : Fin 3) : Nat → Nat → Program
  | _, 0 => []
  | p, n + 1 => nibbleXor j p (if p % 2 = 0 then .rdx else .rsi) ++ nibbles j (p + 1) n

/-- Nibbles `p` to `p + n - 1` add their words to `rdx ^^^ rsi`. -/
theorem wp_nibbles [Host] {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    (j : Fin 3) (v : BitVec 64) (s₀ : MachineData) (hP : Powers s₀.dmem (s₀.regs.get64 .rdi)) :
    ∀ (n p : Nat) (s : MachineData), 1 ≤ p → p + n ≤ 16 → TabState j v s₀ s p →
      (∀ s', TabState j v s₀ s' (p + n) → Program.wp rest Q E s') → Program.wp (nibbles j p n ++ rest) Q E s
  | 0, _, _, _, _, hs, hk => hk _ hs
  | n + 1, p, s, hp, hn, hs, hk => by
    rw [nibbles, List.append_assoc]
    refine wp_nibbleXor j v s₀ s p _ hp (by omega) (by split <;> simp) hP hs fun s' hs' => ?_
    refine wp_nibbles j v s₀ hP n (p + 1) s' (by omega) (by omega) hs' fun s'' h => hk s'' ?_
    rwa [show p + 1 + n = p + (n + 1) by omega] at h

/-- The low quadword, as `take 64` reads it. -/
theorem take_low (v : BitVec 128) : v.take 64 = low v := extractLsb'_eq_low v

/-- Table `j`'s block: the power of `xmm0`'s low word by a sum of sixteen lookups. -/
def tableBlock (j : Fin 3) : Program :=
  ⸨prog| vmovq %xmm0, %rax ⸩ ++
    [movq .rax .rcx, andRcx, movLoad (2048 * j) .rdx,
      movq .rax .rcx, shrRcx 4, andRcx, movLoad (2048 * j + 128) .rsi] ++
    nibbles j 2 14 ++ ⸨prog| xor %rsi, %rdx; vmovq %rdx, %xmm0 ⸩

/-- Table `j`'s block raises `xmm0`'s low word to `2^(powerRuns j)`. -/
theorem wp_table [Host] {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    (j : Fin 3) (u : K) (s : MachineData) (h0 : low (xmm s .mm0) = bits u) (hP : Powers s.dmem (s.regs.get64 .rdi))
    (hk : ∀ s', low (xmm s' .mm0) = bits (K.powTwoPow u (powerRuns j)) → KeepsGprs kInvGprs [.mm0] s s' →
      Program.wp rest Q E s') :
    Program.wp (tableBlock j ++ rest) Q E s := by
  simp only [tableBlock, List.append_assoc, List.cons_append, List.nil_append]
  have hx0 := toNat_and_15 (bits u)
  have hx1 := toNat_and_15 (bits u >>> 4)
  have hw0 := hP.word j (16 * 0 + (bits u &&& 15).toNat) (by omega)
  have hw1 := hP.word j (16 * 1 + (bits u >>> 4 &&& 15).toNat) (by omega)
  gpr_step [AvxOperation.interp, take_low, show low (s.zmms.get (.xmm .mm0)) = bits u from h0]
  gpr_step []
  gpr_step []
  gpr_step [table_addr _ _ (2048 * j) j 0 hx0 (by omega) (by omega), show Width.W64.bytes = 8 from rfl, hw0, ofInt_lane]
  gpr_step []
  gpr_step [shift_count 4 (by decide), show 4 < 64 by decide]
  gpr_step []
  gpr_step [table_addr _ _ (2048 * j + 128) j 1 hx1 (by omega) (by omega), show Width.W64.bytes = 8 from rfl, hw1,
    ofInt_lane]
  refine wp_nibbles j (bits u) s hP 14 2 _ (by omega) (by omega) ⟨?_, ?_, fun r hr => ?_, rfl, rfl, rfl⟩
    fun s' hs => ?_
  · simp only [get64_set64, reduceCtorEq, ite_true, ite_false]
  · simp only [get64_set64, reduceCtorEq, ite_true, ite_false, sumUpTo, bits_add, word, Nat.mul_zero, Nat.mul_one,
      BitVec.ushiftRight_zero, show bits 0 = 0#64 from rfl, BitVec.zero_xor]
  · simp (disch := simp) only [keep_set64 hr]
  · gpr_step []
    refine wp_step ?vmovS (fun r next jmp post hn => ?vmovH) ?vmovP
    case vmovH =>
      simp only [Directive.interp, Instr.interp, AvxOperation.interp, Effects.All, RegOrMem.interp, get_low64] at hn ⊢
      exact hn
    refine hk _ ?_ ⟨fun r hr => ?_, hs.df, hs.dmem, fun r hr => ?_⟩
    · simp only [xmm, get_setAvxReg, ite_true, get64_set64, low, AvxWidth.bits]
      rw [BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_eq, hs.sum, sumUpTo_word]
    · simp only [MachineData.setAvxReg]
      rw [keep_set64 hr .rdx (by simp), hs.keep r hr]
    · rw [get512_setAvxReg _ _ _ _ (by rintro rfl; simp at hr), hs.zmms]

end FieldAsm.X64
