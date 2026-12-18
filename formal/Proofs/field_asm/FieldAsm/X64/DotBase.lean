module

public import FieldAsm.X64.Inv
public import FieldAsm.X64.Blocks

/-!
# The mixed inner product

`dot_base_avx512.s` zeroes three accumulators, adds each block's six products to them in a loop, and folds each one's
four 128-bit blocks into its low block.

The proof splits the fragment at its labels: the prologue jumps to `.L2` when `rdx = 0`, the body jumps back to `.L1`
while `rdx` is not zero, and the fold runs straight to the end.

Each part is a `Program.wp` with its jump in the exceptional postcondition, and an induction on the count left joins
the passes of the body.

`dotBase_of` joins the parts of any fragment of this shape, so the AVX2 loop reuses it with its own body and fold.
-/

@[expose] public section

namespace FieldAsm.X64

open LeanVM.Parameters FieldAsm.Statement FieldAsm.Statement.X64

/-- The prologue of `code`, its labels renamed by `ρ`: the zeroed accumulators, `test` and `je .L2`. -/
def dotBasePro (code : Program) (ρ : Label → Label) : Program := (code.take 5).map (relabel ρ)

/-- The loop's body of `L` directives, its labels renamed by `ρ`, from `.L1` to `jne .L1`. -/
def dotBaseBody (code : Program) (L : Nat) (ρ : Label → Label) : Program := ((code.drop 5).take L).map (relabel ρ)

/-- The fold, its labels renamed by `ρ`, from `.L2` to the end. -/
def dotBaseFold (code : Program) (L : Nat) (ρ : Label → Label) : Program := (code.drop (5 + L)).map (relabel ρ)

/-- The renamed fragment is its three parts. -/
theorem dotBase_eq (code : Program) (L : Nat) (ρ : Label → Label) :
    code.map (relabel ρ) = dotBasePro code ρ ++ (dotBaseBody code L ρ ++ dotBaseFold code L ρ) := by
  rw [dotBasePro, dotBaseBody, dotBaseFold, ← List.map_append, ← List.map_append, ← List.drop_drop,
    List.take_append_drop, List.take_append_drop]

/-- A load's address: a 64-bit base register plus a displacement. -/
theorem addr_base [Labels] (r : Reg64) (d : Int64) (regs : Reg64s) (p : Std.Rco Int64) :
    @AddrExpr.interp _ ⟨.W64⟩ { base := some (.reg r), idx := none, disp := .int64 d } regs p =
      @HAdd.hAdd (BitVec 64) (BitVec 64) (BitVec 64) instHAdd (regs.get64 r) d.toBitVec := by
  simp only [AddrExpr.interp, ConstExpr.interp, BitVec.toAddressSize, BitVec.take, Width.bits,
    BitVec.extractLsb'_eq_self, BitVec.signed, Int.add_zero]
  rw [BitVec.ofInt_add]
  simp

/-- A zero displacement, as the loads' addresses carry it. -/
theorem add_zero64 (x : BitVec 64) : x + 0 = x := BitVec.add_zero x

/-- Runs the next instruction, a 512-bit load, whose memory `hs` gives. -/
scoped macro "load_step" " [" hs:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  refine wp_step ?s (fun r next jmp post hn => ?h) ?p
  case h =>
    simp only [Directive.interp, Instr.interp, AvxOperation.interp, AvxRegOrMem.interp,
      MachineData.setAvx, Effects.All, MachineData.loadAvx, addr_base, Bool.false_and, Bool.false_eq_true,
      ite_false, Effects.All_require_read_access, regs_setAvxReg, dmem_setAvxReg,
      show AvxWidth.W512.bytes = 64 from rfl, Int64.toBitVec_ofNat, add_zero64, BitVec.ofInt_natCast,
      BitVec.ofNat_toNat, AvxWidth.bits, BitVec.setWidth_eq, $hs,*] at hn ⊢
    exact hn))

/-- Runs the next instruction, an arithmetic one on a general register. -/
scoped macro "reg_step" : tactic => `(tactic| (
  refine wp_step ?s (fun r next jmp post hn => ?h) ?p
  case h =>
    simp only [Directive.interp, Instr.interp, Operation.interp, Effects.All, RegOrMem.interp, Operand.interp,
      MachineData.set, MachineData.setReg, ConstExpr.interp, get_low64, set_low64, regs_setAvxReg] at hn ⊢
    exact hn))

/-- `$0x00` on rows of pairs: the products of the even lanes' low elements. -/
theorem clmul_evens_lo (f g k : Fin 8 → K) :
    BitVec.clmulLanes (evens fun i => pair (f i) (g i)) (plane k) 0#8 = evens fun i => clmulK (f i) (k i) := by
  refine eq_of_blocks fun j => ?_
  rw [block_clmulLanes _ _ _ _ j.isLt, block_evens, block_plane, block_evens, pair_eq_q2, clmulLanes_lo,
    q2_high_low, clmul_bits]

/-- `$0x01` on rows of pairs: the products of the even lanes' high elements. -/
theorem clmul_evens_hi (f g k : Fin 8 → K) :
    BitVec.clmulLanes (evens fun i => pair (f i) (g i)) (plane k) 1#8 = evens fun i => clmulK (g i) (k i) := by
  refine eq_of_blocks fun j => ?_
  rw [block_clmulLanes _ _ _ _ j.isLt, block_evens, block_plane, block_evens, pair_eq_q2, clmulLanes_hl,
    q2_high_low, clmul_bits]

/-- `$0x10` on rows of pairs: the products of the odd lanes' low elements. -/
theorem clmul_odds_lo (f g k : Fin 8 → K) :
    BitVec.clmulLanes (odds fun i => pair (f i) (g i)) (plane k) 16#8 = odds fun i => clmulK (f i) (k i) := by
  refine eq_of_blocks fun j => ?_
  rw [block_clmulLanes _ _ _ _ j.isLt, block_odds, block_plane, block_odds, pair_eq_q2, clmulLanes_lh,
    q2_high_low, clmul_bits]

/-- `$0x11` on rows of pairs: the products of the odd lanes' high elements. -/
theorem clmul_odds_hi (f g k : Fin 8 → K) :
    BitVec.clmulLanes (odds fun i => pair (f i) (g i)) (plane k) 17#8 = odds fun i => clmulK (g i) (k i) := by
  refine eq_of_blocks fun j => ?_
  rw [block_clmulLanes _ _ _ _ j.isLt, block_odds, block_plane, block_odds, pair_eq_q2, clmulLanes_hi,
    q2_high_low, clmul_bits]

/-- `$0x00` on two planes: the products of the even lanes. -/
theorem clmul_plane_lo (c k : Fin 8 → K) :
    BitVec.clmulLanes (plane c) (plane k) 0#8 = evens fun i => clmulK (c i) (k i) := by
  refine eq_of_blocks fun j => ?_
  rw [block_clmulLanes _ _ _ _ j.isLt, block_plane, block_plane, block_evens, clmulLanes_lo, q2_high_low, clmul_bits]

/-- `$0x11` on two planes: the products of the odd lanes. -/
theorem clmul_plane_hi (c k : Fin 8 → K) :
    BitVec.clmulLanes (plane c) (plane k) 17#8 = odds fun i => clmulK (c i) (k i) := by
  refine eq_of_blocks fun j => ?_
  rw [block_clmulLanes _ _ _ _ j.isLt, block_plane, block_plane, block_odds, clmulLanes_hi, q2_high_low, clmul_bits]

/-- Adding a block's even and odd products to an accumulator adds the block's dot product to its block sum. -/
theorem blockSum_acc (x : BitVec 512) (f : E → K) (w : Fin 8 → E) (k : Fin 8 → K) :
    blockSum (x ^^^ evens (fun i => clmulK (f (w i)) (k i)) ^^^ odds fun i => clmulK (f (w i)) (k i)) =
      blockSum x ^^^ blockDot f w k := by
  rw [BitVec.xor_assoc, blockSum_xor, blockSum_evens_odds]
  rfl

/-- A zeroed accumulator sums to zero. -/
theorem blockSum_zero : blockSum 0 = 0 := by simp [blockSum]

/-- A state with registers `R` and the rest of `Z` keeps the frame of `Z`'s vector writes and `R`'s. -/
theorem keepsGprs_of {g : List Reg64} {ws : List RegMm} {s Z : MachineData} {R : Reg64s} {st : StatusFlags}
    (hz : Keeps ws s Z) (hr : ∀ r ∉ g, R.get64 r = s.regs.get64 r) :
    KeepsGprs g ws s { regs := R, zmms := Z.zmms, status := st, df := Z.df, dmem := Z.dmem } :=
  ⟨hr, hz.2.2.1, hz.2.2.2.1, hz.2.2.2.2⟩

/-- `je`, after `test` of `x`: taken when `x` is zero. -/
theorem je_of [Host] {l : Label} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {x : BitVec 64} (hz : s.status.zf = (x == 0)) (h : if x = 0 then E (label l) s else Q s) :
    if CondCode.z.interp s.status then E (label l) s else Program.wp [] Q E s := by
  by_cases h0 : x = 0
  · rw [ite_eq_left h0] at h
    simp only [CondCode.interp, hz, beq_iff_eq.2 h0, ite_true]
    exact h
  · rw [ite_eq_right h0] at h
    simp only [CondCode.interp, hz, beq_eq_false_iff_ne.2 h0, Bool.false_eq_true, ite_false]
    exact wp_nil h

/-- `jne`, after `dec` of `rdx`: taken while `rdx` is not zero. -/
theorem jne_of [Host] {l : Label} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    (hz : s.status.zf = (s.regs.get64 .rdx == 0)) (h : if s.regs.get64 .rdx = 0 then Q s else E (label l) s) :
    if CondCode.nz.interp s.status then E (label l) s else Program.wp [] Q E s := by
  by_cases h0 : s.regs.get64 .rdx = 0
  · rw [ite_eq_left h0] at h
    simp only [CondCode.interp, hz, beq_iff_eq.2 h0, Bool.not_true, Bool.false_eq_true, ite_false]
    exact wp_nil h
  · rw [ite_eq_right h0] at h
    simp only [CondCode.interp, hz, beq_eq_false_iff_ne.2 h0, Bool.not_false, ite_true]
    exact h

/-- The prologue zeroes the accumulators, then jumps to `.L2` when `rdx = 0` and falls through to `.L1` otherwise. -/
theorem wp_dotBasePro [Host] {code : Program} {ρ : Label → Label} {Q : MachineData → Prop}
    {E' : Int64 → MachineData → Prop} (hc : code = Code.X64.dotBaseAvx512 ∨ code = Code.X64.dotBaseAvx2)
    (s : MachineData)
    (hq : ∀ s', zmm s' .mm0 = 0 → zmm s' .mm1 = 0 → zmm s' .mm2 = 0 → s'.regs = s.regs →
      KeepsGprs dotBaseGprs dotBaseWrites s s' →
      if s.regs.get64 .rdx = 0 then E' (label (ρ ".L2")) s' else Q s') :
    (dotBasePro code ρ).wp Q E' s := by
  rcases hc with rfl | rfl
  all_goals
    simp only [dotBasePro, Code.X64.dotBaseAvx512, Code.X64.dotBaseAvx2, List.take_succ_cons, List.take_zero,
      List.map_cons, List.map_nil, relabel]
    repeat field_step
    refine wp_undef (α := Bool) ?_ (fun r next jmp post hn => ?_) fun af => ?_
    rotate_left
    · simp only [Directive.interp, Instr.interp, Operation.interp, Effects.All, RegOrMem.interp, Operand.interp,
        get_low64] at hn ⊢
      exact hn
    refine wp_jcc (je_of ?_ (hq _ ?_ ?_ ?_ (by simp only [regs_setAvxReg])
      (keepsGprs_of (by field_keeps) fun r _ => by simp only [regs_setAvxReg])))
    · simp only [StatusFlags.from_result, regs_setAvxReg, BitVec.and_self]
      rfl
    all_goals
      simp only [zmm, get_setAvxReg_zmm, get_zmm_setAvxReg_ymm, reduceCtorEq, ite_true, ite_false, BitVec.xor_self,
        BitVec.zeroExtend_eq_setWidth, BitVec.setWidth_zero] <;> rfl

/-- What a pass of the body does to the accumulators' sums `sum`, the pointers, the count and the frame. -/
structure DotBaseStep (sum : BitVec 512 → BitVec 128) (w : Fin 8 → E) (k : Fin 8 → K) (s s' : MachineData) :
    Prop where
  acc0 : sum (zmm s' .mm0) = sum (zmm s .mm0) ^^^ blockDot E.c0 w k
  acc1 : sum (zmm s' .mm1) = sum (zmm s .mm1) ^^^ blockDot E.c1 w k
  acc2 : sum (zmm s' .mm2) = sum (zmm s .mm2) ^^^ blockDot E.c2 w k
  rdi : s'.regs.get64 .rdi = s.regs.get64 .rdi + 192
  rsi : s'.regs.get64 .rsi = s.regs.get64 .rsi + 64
  rdx : s'.regs.get64 .rdx = s.regs.get64 .rdx - 1
  keep : KeepsGprs dotBaseGprs dotBaseWrites s s'

/-- The body's contract: a pass adds a block to the sums `sum`, then loops back to `.L1` unless the count is zero. -/
def DotBaseBodyWp (code : Program) (L : Nat) (sum : BitVec 512 → BitVec 128) : Prop :=
  ∀ [Host] (ρ : Label → Label) (Q : MachineData → Prop) (E' : Int64 → MachineData → Prop) (w : Fin 8 → E)
    (k : Fin 8 → K) (s : MachineData),
    Holds s.dmem (s.regs.get64 .rsi) (plane k) → Holds s.dmem (s.regs.get64 .rdi) (weightRow w 0) →
    Holds s.dmem (s.regs.get64 .rdi + (64 : BitVec 64)) (weightRow w 1) →
    Holds s.dmem (s.regs.get64 .rdi + (128 : BitVec 64)) (weightRow w 2) →
    (∀ s', DotBaseStep sum w k s s' → if s'.regs.get64 .rdx = 0 then Q s' else E' (label (ρ ".L1")) s') →
    (dotBaseBody code L ρ).wp Q E' s

/-- The fold's contract: it leaves each accumulator's sum `sum` in its low block. -/
def DotBaseFoldWp (code : Program) (L : Nat) (sum : BitVec 512 → BitVec 128) : Prop :=
  ∀ [Host] (ρ : Label → Label) (Q : MachineData → Prop) (E' : Int64 → MachineData → Prop) (s : MachineData),
    (∀ s', xmm s' .mm0 = sum (zmm s .mm0) → xmm s' .mm1 = sum (zmm s .mm1) → xmm s' .mm2 = sum (zmm s .mm2) →
      Keeps dotBaseWrites s s' → Q s') →
    (dotBaseFold code L ρ).wp Q E' s

/-- A pass of the body adds a block, then jumps back to `.L1` unless the count reaches zero. -/
theorem wp_dotBaseBody : DotBaseBodyWp Code.X64.dotBaseAvx512 18 blockSum := by
  intro _ ρ Q E' w k s hk h0 h1 h2 hq
  simp only [Holds] at hk h0 h1 h2
  simp only [dotBaseBody, Code.X64.dotBaseAvx512, List.drop_succ_cons, List.drop_zero, List.take_succ_cons,
    List.take_zero, List.map_cons, List.map_nil, relabel]
  field_step
  load_step [hk]
  load_step [h0]
  load_step [h1]
  load_step [h2]
  repeat field_step
  repeat reg_step
  refine wp_jcc (jne_of ?_ (hq _ ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩))
  · simp only [StatusFlags.from_result, get64_set64, reduceCtorEq, ite_true, ite_false]
    rfl
  any_goals
    simp only [zmm, get_setAvxReg_zmm, reduceCtorEq, ite_true, ite_false, BitVec.reduceExtractLsb', ternaryLogic_xor3,
      weightRow, clmul_evens_lo, clmul_evens_hi, clmul_odds_lo, clmul_odds_hi, clmul_plane_lo, clmul_plane_hi]
    exact blockSum_acc _ _ w k
  any_goals
    simp only [get64_set64, reduceCtorEq, ite_true, ite_false, Int64.toBitVec_ofNat, BitVec.truncate_eq_setWidth,
      BitVec.setWidth_eq] <;> exact BitVec.add_comm _ _
  refine keepsGprs_of (by field_keeps) fun r hr => ?_
  simp only [dotBaseGprs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  obtain ⟨h1, h2, h3⟩ := hr
  simp only [get64_set64, Ne.symm h1, Ne.symm h2, Ne.symm h3, ite_false]

/-- The fold leaves each accumulator's block sum in its low block. -/
theorem wp_dotBaseFold : DotBaseFoldWp Code.X64.dotBaseAvx512 18 blockSum := by
  intro _ ρ Q E' s hq
  simp only [dotBaseFold, Code.X64.dotBaseAvx512, List.drop_succ_cons, List.drop_zero, List.map_cons, List.map_nil,
    relabel]
  repeat field_step
  refine wp_nil (hq _ ?_ ?_ ?_ (by field_keeps))
  all_goals
    simp only [xmm, zmm, get_xmm_setAvxReg_zmm, reduceCtorEq, ite_true, ite_false, BitVec.reduceExtractLsb', block_xor,
      block_shuffleBlocks, blockSum_def, show (0 : Nat) < 4 by decide, show (1 : Nat) < 4 by decide,
      show (0 : Nat) < 2 by decide, show (1 : Nat) < 2 by decide, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod,
      Nat.reduceMul, Nat.reduceShiftRight]
    ac_rfl

/-- One less, as a register. -/
private theorem ofNat_sub_one (a : Nat) (h : 0 < a) : BitVec.ofNat 64 a - 1 = BitVec.ofNat 64 (a - 1) := by
  obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
  rw [BitVec.ofNat_add, Nat.add_sub_cancel]
  exact BitVec.add_sub_cancel _ _

/-- A count below `2^64` is zero as a register exactly when it is zero. -/
private theorem ofNat_eq_zero_iff (a : Nat) (h : a < 2 ^ 64) : BitVec.ofNat 64 a = 0 ↔ a = 0 := by
  rw [← BitVec.toNat_inj, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]
  rfl

/-- At `.L1` after `j` of `n` passes: the pointers moved by `j` blocks, `n - j` left, the first `j` blocks summed. -/
structure DotBaseLoop (sum : BitVec 512 → BitVec 128) (n : Nat) (w : Nat → Fin 8 → E) (k : Nat → Fin 8 → K)
    (s₀ s : MachineData) (j : Nat) : Prop where
  rdi : s.regs.get64 .rdi = s₀.regs.get64 .rdi + BitVec.ofNat 64 (192 * j)
  rsi : s.regs.get64 .rsi = s₀.regs.get64 .rsi + BitVec.ofNat 64 (64 * j)
  rdx : s.regs.get64 .rdx = BitVec.ofNat 64 (n - j)
  acc0 : sum (zmm s .mm0) = dotBase E.c0 w k j
  acc1 : sum (zmm s .mm1) = dotBase E.c1 w k j
  acc2 : sum (zmm s .mm2) = dotBase E.c2 w k j
  keep : KeepsGprs dotBaseGprs dotBaseWrites s₀ s

/-- At `.L2`: all `n` blocks summed. -/
structure DotBaseExit (sum : BitVec 512 → BitVec 128) (n : Nat) (w : Nat → Fin 8 → E) (k : Nat → Fin 8 → K)
    (s₀ s : MachineData) : Prop where
  acc0 : sum (zmm s .mm0) = dotBase E.c0 w k n
  acc1 : sum (zmm s .mm1) = dotBase E.c1 w k n
  acc2 : sum (zmm s .mm2) = dotBase E.c2 w k n
  keep : KeepsGprs dotBaseGprs dotBaseWrites s₀ s

/-- From `.L1` with passes left, the loop reaches `.L2` with all blocks summed, by induction on the count left. -/
theorem eventually_dotBaseLoop [Host] {code : Program} {L : Nat} {sum : BitVec 512 → BitVec 128}
    (hb : DotBaseBodyWp code L sum) {n : Nat} {w : Nat → Fin 8 → E} {k : Nat → Fin 8 → K} {s₀ : MachineData}
    {ρ : Label → Label} {p : Nat} {post : MachineState → Prop} (hn64 : n < 2 ^ 64)
    (hbody : (dotBaseBody code L ρ).IsInfixAt Host.prog (p + 5)) (l1 : label (ρ ".L1") = Host.addrOf (p + 5))
    (hw : ∀ b < n, ∀ r : Fin 3,
      Holds s₀.dmem (s₀.regs.get64 .rdi + BitVec.ofNat 64 (192 * b + 64 * r.val)) (weightRow (w b) r))
    (hk : ∀ b < n, Holds s₀.dmem (s₀.regs.get64 .rsi + BitVec.ofNat 64 (64 * b)) (plane (k b)))
    (hexit : ∀ s, DotBaseExit sum n w k s₀ s →
      Eventually (step1 Host.exe) post ⟨s, Host.addrOf (p + 5 + (dotBaseBody code L ρ).length)⟩) :
    ∀ m j s, n - j = m → j < n → DotBaseLoop sum n w k s₀ s j →
      Eventually (step1 Host.exe) post ⟨s, Host.addrOf (p + 5)⟩ := by
  intro m
  induction m with
  | zero => intro j s hm hj; omega
  | succ m ih =>
    intro j s hm hj hI
    have hd := hI.keep.2.2.1
    have row (r : Fin 3) (c : Nat) (hc : 64 * r.val = c) :
        Holds s.dmem (s.regs.get64 .rdi + BitVec.ofNat 64 c) (weightRow (w j) r) := by
      have h := hw j hj r
      rw [hc, BitVec.ofNat_add, ← BitVec.add_assoc] at h
      rwa [hd, hI.rdi]
    refine eventually_trans _ _ _ _ (hb ρ (DotBaseExit sum n w k s₀)
      (fun a s' => a = Host.addrOf (p + 5) ∧ j + 1 < n ∧ DotBaseLoop sum n w k s₀ s' (j + 1))
      (w j) (k j) s ?_ ?_ (row 1 64 rfl) (row 2 128 rfl) ?_ (p + 5) hbody) ?_
    · rw [hd, hI.rsi]
      exact hk j hj
    · rw [hd, hI.rdi]
      simpa only [Fin.val_zero, Nat.mul_zero, Nat.add_zero] using hw j hj 0
    · intro s' hS
      have hr : s'.regs.get64 .rdx = BitVec.ofNat 64 (n - (j + 1)) := by
        rw [hS.rdx, hI.rdx, ofNat_sub_one _ (by omega), Nat.sub_add_eq]
      have acc {f : E → K} {r : RegMm} (h : sum (zmm s' r) = sum (zmm s r) ^^^ blockDot f (w j) (k j))
          (hs : sum (zmm s r) = dotBase f w k j) : sum (zmm s' r) = dotBase f w k (j + 1) := by
        rw [h, hs]
        rfl
      have keep := hI.keep.trans hS.keep
      by_cases h0 : n - (j + 1) = 0
      · have hjn : j + 1 = n := by omega
        rw [ite_eq_left (by rw [hr, h0]; rfl)]
        exact hjn ▸ ⟨acc hS.acc0 hI.acc0, acc hS.acc1 hI.acc1, acc hS.acc2 hI.acc2, keep⟩
      · rw [ite_eq_right (by rw [hr, ofNat_eq_zero_iff _ (by omega)]; exact h0)]
        refine ⟨l1, by omega, ⟨?_, ?_, hr, acc hS.acc0 hI.acc0, acc hS.acc1 hI.acc1, acc hS.acc2 hI.acc2, keep⟩⟩
        · rw [hS.rdi, hI.rdi, BitVec.add_assoc, Nat.mul_succ, BitVec.ofNat_add]
          rfl
        · rw [hS.rsi, hI.rsi, BitVec.add_assoc, Nat.mul_succ, BitVec.ofNat_add]
          rfl
    · rintro ⟨s', a⟩ (⟨ha, hx⟩ | ⟨ha, hj', hI'⟩)
      · dsimp only at ha
        subst ha
        exact hexit s' hx
      · dsimp only at ha
        subst ha
        exact ih (j + 1) s' (by omega) hj' hI'

/-- A fragment made of the prologue, a body and a fold that meet their contracts computes the mixed inner product. -/
theorem dotBase_of {code : Program} {L : Nat} {sum : BitVec 512 → BitVec 128} (hsum : sum 0 = 0)
    (hc : code = Code.X64.dotBaseAvx512 ∨ code = Code.X64.dotBaseAvx2) (hL : 5 + L ≤ code.length)
    (hl1 : code[5]? = some (.label ".L1")) (hl2 : code[5 + L]? = some (.label ".L2"))
    (hb : DotBaseBodyWp code L sum) (hf : DotBaseFoldWp code L sum) :
    DotBase code dotBaseGprs dotBaseWrites := by
  intro _ n w k s₀ hn hw hk ρ p hinf hlab
  have l1 : label (ρ ".L1") = Host.addrOf (p + 5) := hlab 5 _ hl1
  -- `rw` rather than unification: `p + 5 + L =?= p + (5 + L)` unfolds `Nat.add` until it times out.
  have l2 : label (ρ ".L2") = Host.addrOf (p + 5 + L) := by rw [Nat.add_assoc]; exact hlab (5 + L) _ hl2
  have hn64 : n < 2 ^ 64 := hn ▸ (s₀.regs.get64 .rdx).isLt
  have hrdx : s₀.regs.get64 .rdx = BitVec.ofNat 64 n := by rw [← hn, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hbl : (dotBaseBody code L ρ).length = L := by simp [dotBaseBody]; omega
  have hend : p + 5 + L + (dotBaseFold code L ρ).length = p + code.length := by simp [dotBaseFold]; omega
  rw [dotBase_eq code L ρ] at hinf
  obtain ⟨hpro, hrest⟩ := hinf.append
  obtain ⟨hbody, hfold⟩ := hrest.append
  have hpl : (dotBasePro code ρ).length = 5 := by simp [dotBasePro]; omega
  rw [hpl, hbl] at hfold
  rw [hpl] at hbody
  -- From `.L2`, the fold runs to the end.
  have hexit (s : MachineData) (hx : DotBaseExit sum n w k s₀ s) : Eventually (step1 Host.exe)
      (fun st => st.pc = Host.addrOf (p + code.length) ∧ xmm st.data .mm0 = dotBase E.c0 w k n ∧
        xmm st.data .mm1 = dotBase E.c1 w k n ∧ xmm st.data .mm2 = dotBase E.c2 w k n ∧
        KeepsGprs dotBaseGprs dotBaseWrites s₀ st.data) ⟨s, Host.addrOf (p + 5 + L)⟩ := by
    refine eventually_weaken _ _ _ _ ?_ (hf ρ _ (fun _ _ => False) s (fun s' h0 h1 h2 h' =>
      (⟨h0.trans hx.acc0, h1.trans hx.acc1, h2.trans hx.acc2, hx.keep.trans (h'.keepsGprs dotBaseGprs)⟩ :
        _ ∧ _ ∧ _ ∧ _)) (p + 5 + L) hfold)
    rintro ⟨s', a⟩ (⟨ha, hq⟩ | h)
    · exact ⟨ha.trans (congrArg Host.addrOf hend), hq⟩
    · exact h.elim
  -- The prologue goes to `.L1` when `n > 0` and to `.L2` when `n = 0`.
  refine eventually_trans _ _ _ _ (wp_dotBasePro (Q := fun s => 0 < n ∧ DotBaseLoop sum n w k s₀ s 0)
    (E' := fun a s => a = Host.addrOf (p + 5 + L) ∧ DotBaseExit sum n w k s₀ s) hc s₀ ?_ p hpro) ?_
  · intro s z0 z1 z2 hregs keep
    have zero {f : E → K} {r : RegMm} (h : zmm s r = 0) : sum (zmm s r) = dotBase f w k 0 := by
      rw [h, hsum]
      rfl
    by_cases h0 : n = 0
    · subst h0
      rw [ite_eq_left (by rw [hrdx]; rfl)]
      exact ⟨l2, zero z0, zero z1, zero z2, keep⟩
    · rw [ite_eq_right (by rw [hrdx, ofNat_eq_zero_iff _ hn64]; exact h0)]
      refine ⟨by omega, ?_, ?_, ?_, zero z0, zero z1, zero z2, keep⟩
      · rw [hregs]
        exact (BitVec.add_zero _).symm
      · rw [hregs]
        exact (BitVec.add_zero _).symm
      · rw [hregs, hrdx, Nat.sub_zero]
  · rintro ⟨s, a⟩ (⟨ha, hpos, hI⟩ | ⟨ha, hx⟩)
    · dsimp only at ha
      subst ha
      rw [hpl]
      exact eventually_dotBaseLoop hb hn64 hbody l1 hw hk (fun s hx => by rw [hbl]; exact hexit s hx) n 0 s
        (Nat.sub_zero n) hpos hI
    · dsimp only at ha
      subst ha
      exact hexit s hx

/-- `dot_base_avx512.s` computes the mixed inner product's three coefficients, before the reductions of `K`. -/
theorem dot_base_avx512 : DotBase Code.X64.dotBaseAvx512 dotBaseGprs dotBaseWrites :=
  dotBase_of blockSum_zero (.inl rfl) (by decide) rfl rfl wp_dotBaseBody wp_dotBaseFold

end FieldAsm.X64
