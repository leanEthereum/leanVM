module

public import X86.Basic

/-!
# Renaming a program's labels

`relabel σ` renames every label of a directive by `σ`: label directives, branch targets, and the labels of every
constant expression (call targets, RIP-relative operands, data words). Nothing else changes, so a directive's size in
a layout is unchanged. When two label maps `L` and `L'` agree through `σ` (`LabelsRel σ L L'`: `L'` gives `σ l` what
`L` gives `l`), a renamed directive runs under `L'` as the directive runs under `L` (`X86.Cfg.CopyOp`, `CopyHost`).
-/

@[expose] public section

/-- A constant expression's labels renamed. -/
def ConstExpr.relabel (σ : Label → Label) : ConstExpr → ConstExpr
  | .label l => .label (σ l)
  | .gotSlot l => .gotSlot (σ l)
  | .tpoff l => .tpoff (σ l)
  | .int64 i => .int64 i
  | .before_current_instruction => .before_current_instruction
  | .after_current_instruction => .after_current_instruction
  | .add a b => .add (a.relabel σ) (b.relabel σ)
  | .sub a b => .sub (a.relabel σ) (b.relabel σ)

/-- An address expression's labels renamed. -/
def AddrExpr.relabel (σ : Label → Label) (a : AddrExpr) : AddrExpr := ⟨a.base, a.idx, a.disp.relabel σ⟩

/-- A register or memory operand's labels renamed. -/
def RegOrMem.relabel {w} (σ : Label → Label) : RegOrMem w → RegOrMem w
  | .reg r => .reg r
  | .mem a => .mem (a.relabel σ)

/-- A vector register or memory operand's labels renamed. -/
def AvxRegOrMem.relabel {w} (σ : Label → Label) : AvxRegOrMem w → AvxRegOrMem w
  | .avx r => .avx r
  | .mem a => .mem (a.relabel σ)

/-- An operand's labels renamed. -/
def Operand.relabel {w} (σ : Label → Label) : Operand w → Operand w
  | .regOrMem rm => .regOrMem (rm.relabel σ)
  | .imm c => .imm (c.relabel σ)

/-- A shift count's labels renamed. -/
def ShiftCountExpr.relabel (σ : Label → Label) : ShiftCountExpr → ShiftCountExpr
  | .cl => .cl
  | .imm8 c => .imm8 (c.relabel σ)

/-- A bit offset's labels renamed. -/
def BitOffset.relabel {w} (σ : Label → Label) : BitOffset w → BitOffset w
  | .reg r => .reg r
  | .imm c => .imm (c.relabel σ)

/-- A branch target's labels renamed. -/
def RelRegOrMem.relabel (σ : Label → Label) : RelRegOrMem → RelRegOrMem
  | .rel c => .rel (c.relabel σ)
  | .reg r => .reg r
  | .mem a => .mem (a.relabel σ)

/-- `Operation`'s labels renamed. -/
def Operation.relabel {w} (σ : Label → Label) : Operation w → Operation w
  | .mov x0 x1 => .mov (x0.relabel σ) (x1.relabel σ)
  | .movsx x0 x1 => .movsx (x0.relabel σ) (x1.relabel σ)
  | .movzx x0 x1 => .movzx (x0.relabel σ) (x1.relabel σ)
  | .push x0 => .push (x0.relabel σ)
  | .pop x0 => .pop (x0.relabel σ)
  | .setcc x0 x1 => .setcc x0 (x1.relabel σ)
  | .cmovcc x0 x1 x2 => .cmovcc x0 x1 (x2.relabel σ)
  | .movs x0 => .movs x0
  | .stos x0 => .stos x0
  | .lea x0 x1 => .lea x0 (x1.relabel σ)
  | .add x0 x1 => .add (x0.relabel σ) (x1.relabel σ)
  | .adc x0 x1 => .adc (x0.relabel σ) (x1.relabel σ)
  | .adcx x0 x1 => .adcx x0 (x1.relabel σ)
  | .adox x0 x1 => .adox x0 (x1.relabel σ)
  | .inc x0 => .inc (x0.relabel σ)
  | .dec x0 => .dec (x0.relabel σ)
  | .neg x0 => .neg (x0.relabel σ)
  | .sub x0 x1 => .sub (x0.relabel σ) (x1.relabel σ)
  | .sbb x0 x1 => .sbb (x0.relabel σ) (x1.relabel σ)
  | .cmp x0 x1 => .cmp (x0.relabel σ) (x1.relabel σ)
  | .mul x0 => .mul (x0.relabel σ)
  | .mulx x0 x1 x2 => .mulx x0 x1 (x2.relabel σ)
  | .imul1 x0 => .imul1 (x0.relabel σ)
  | .imul x0 x1 x2 => .imul (x0.map (RegOrMem.relabel σ)) (x1.relabel σ) (x2.relabel σ)
  | .div x0 => .div (x0.relabel σ)
  | .test x0 x1 => .test (x0.relabel σ) (x1.relabel σ)
  | .and x0 x1 => .and (x0.relabel σ) (x1.relabel σ)
  | .not x0 => .not (x0.relabel σ)
  | .or x0 x1 => .or (x0.relabel σ) (x1.relabel σ)
  | .xor x0 x1 => .xor (x0.relabel σ) (x1.relabel σ)
  | .shl x0 x1 => .shl (x0.relabel σ) (x1.relabel σ)
  | .shr x0 x1 => .shr (x0.relabel σ) (x1.relabel σ)
  | .sar x0 x1 => .sar (x0.relabel σ) (x1.relabel σ)
  | .shld x0 x1 x2 => .shld (x0.relabel σ) x1 (x2.relabel σ)
  | .shrd x0 x1 x2 => .shrd (x0.relabel σ) x1 (x2.relabel σ)
  | .rol x0 x1 => .rol (x0.relabel σ) (x1.relabel σ)
  | .ror x0 x1 => .ror (x0.relabel σ) (x1.relabel σ)
  | .rcl x0 x1 => .rcl (x0.relabel σ) (x1.relabel σ)
  | .rcr x0 x1 => .rcr (x0.relabel σ) (x1.relabel σ)
  | .bswap x0 => .bswap x0
  | .bt x0 x1 => .bt x0 (x1.relabel σ)
  | .bts x0 x1 => .bts x0 (x1.relabel σ)
  | .cld => .cld
  | .std => .std
  | .tzcnt x0 x1 => .tzcnt x0 (x1.relabel σ)
  | .lzcnt x0 x1 => .lzcnt x0 (x1.relabel σ)
  | .bsr x0 x1 => .bsr x0 (x1.relabel σ)
  | .popcnt x0 x1 => .popcnt x0 (x1.relabel σ)
  | .btc x0 x1 => .btc (x0.relabel σ) (x1.relabel σ)
  | .xchg x0 x1 => .xchg (x0.relabel σ) x1
  | .rorx x0 x1 x2 => .rorx x0 (x1.relabel σ) (x2.relabel σ)
  | .shlx x0 x1 x2 => .shlx x0 (x1.relabel σ) x2
  | .shrx x0 x1 x2 => .shrx x0 (x1.relabel σ) x2
  | .sarx x0 x1 x2 => .sarx x0 (x1.relabel σ) x2
  | .andn x0 x1 x2 => .andn x0 x1 (x2.relabel σ)
  | .blsr x0 x1 => .blsr x0 (x1.relabel σ)
  | .bzhi x0 x1 x2 => .bzhi x0 (x1.relabel σ) x2
  | .movbe x0 x1 => .movbe (x0.relabel σ) (x1.relabel σ)
  | .cmpxchg x0 x1 x2 => .cmpxchg x0 (x1.relabel σ) x2
  | .xadd x0 x1 x2 => .xadd x0 (x1.relabel σ) x2
  | .lockInc x0 => .lockInc (x0.relabel σ)
  | .lockDec x0 => .lockDec (x0.relabel σ)
  | .pause => .pause
  | .ud2 => .ud2
  | .jcc x0 x1 => .jcc x0 (σ x1)
  | .jmp x0 => .jmp (x0.relabel σ)
  | .call x0 => .call (x0.relabel σ)
  | .ret => .ret
  | .nop x0 => .nop x0
  | .nopalign x0 x1 => .nopalign x0 x1

/-- `AvxOperation`'s labels renamed. -/
def AvxOperation.relabel {w} (σ : Label → Label) : AvxOperation w → AvxOperation w
  | .movups x0 x1 => .movups (x0.relabel σ) (x1.relabel σ)
  | .vmovups x0 x1 => .vmovups (x0.relabel σ) (x1.relabel σ)
  | .movaps x0 x1 => .movaps (x0.relabel σ) (x1.relabel σ)
  | .vmovaps x0 x1 => .vmovaps (x0.relabel σ) (x1.relabel σ)
  | .subps x0 x1 => .subps (x0.relabel σ) (x1.relabel σ)
  | .addps x0 x1 => .addps (x0.relabel σ) (x1.relabel σ)
  | .movdqu x0 x1 => .movdqu (x0.relabel σ) (x1.relabel σ)
  | .movdqa x0 x1 => .movdqa (x0.relabel σ) (x1.relabel σ)
  | .paddd x0 x1 => .paddd (x0.relabel σ) (x1.relabel σ)
  | .pshufb x0 x1 => .pshufb (x0.relabel σ) (x1.relabel σ)
  | .pshufd x0 x1 x2 => .pshufd (x0.relabel σ) (x1.relabel σ) (x2.relabel σ)
  | .palignr x0 x1 x2 => .palignr (x0.relabel σ) (x1.relabel σ) (x2.relabel σ)
  | .pblendw x0 x1 x2 => .pblendw (x0.relabel σ) (x1.relabel σ) (x2.relabel σ)
  | .vmovdqu x0 x1 => .vmovdqu (x0.relabel σ) (x1.relabel σ)
  | .vmovIn x0 x1 x2 => .vmovIn x0 x1 (x2.relabel σ)
  | .vmovOut x0 x1 x2 => .vmovOut x0 (x1.relabel σ) x2
  | .vmovsd x0 x1 => .vmovsd x0 (x1.relabel σ)
  | .vmovq x0 x1 => .vmovq x0 x1
  | .vzeroupper => .vzeroupper
  | .sha256rnds2 x0 x1 => .sha256rnds2 (x0.relabel σ) (x1.relabel σ)
  | .sha256msg1 x0 x1 => .sha256msg1 (x0.relabel σ) (x1.relabel σ)
  | .sha256msg2 x0 x1 => .sha256msg2 (x0.relabel σ) (x1.relabel σ)
  | .vmovdqu32 x0 x1 => .vmovdqu32 (x0.relabel σ) (x1.relabel σ)
  | .vmovdqa32 x0 x1 => .vmovdqa32 (x0.relabel σ) (x1.relabel σ)
  | .vpaddd x0 x1 x2 => .vpaddd (x0.relabel σ) (x1.relabel σ) (x2.relabel σ)
  | .vprord x0 x1 x2 => .vprord (x0.relabel σ) (x1.relabel σ) (x2.relabel σ)
  | .vpsrld x0 x1 x2 => .vpsrld (x0.relabel σ) (x1.relabel σ) (x2.relabel σ)
  | .vpternlogd x0 x1 x2 x3 => .vpternlogd (x0.relabel σ) (x1.relabel σ) (x2.relabel σ) (x3.relabel σ)
  | .vpshufb x0 x1 x2 => .vpshufb (x0.relabel σ) (x1.relabel σ) (x2.relabel σ)
  | .vshufps x0 x1 x2 x3 => .vshufps (x0.relabel σ) (x1.relabel σ) (x2.relabel σ) (x3.relabel σ)
  | .vpermi2q x0 x1 x2 => .vpermi2q (x0.relabel σ) (x1.relabel σ) (x2.relabel σ)
  | .vpermi2d x0 x1 x2 => .vpermi2d (x0.relabel σ) (x1.relabel σ) (x2.relabel σ)
  | .vinserti64x4 x0 x1 x2 x3 => .vinserti64x4 (x0.relabel σ) (x1.relabel σ) (x2.relabel σ) (x3.relabel σ)
  | .vpslld x0 x1 x2 => .vpslld (x0.relabel σ) (x1.relabel σ) (x2.relabel σ)
  | .vmovdqa x0 x1 => .vmovdqa (x0.relabel σ) (x1.relabel σ)
  | .vpand x0 x1 x2 => .vpand (x0.relabel σ) (x1.relabel σ) (x2.relabel σ)
  | .vpandn x0 x1 x2 => .vpandn (x0.relabel σ) (x1.relabel σ) (x2.relabel σ)
  | .vpor x0 x1 x2 => .vpor (x0.relabel σ) (x1.relabel σ) (x2.relabel σ)
  | .vpxor x0 x1 x2 => .vpxor (x0.relabel σ) (x1.relabel σ) (x2.relabel σ)
  | .vpunpckldq x0 x1 x2 => .vpunpckldq (x0.relabel σ) (x1.relabel σ) (x2.relabel σ)
  | .vpunpckhdq x0 x1 x2 => .vpunpckhdq (x0.relabel σ) (x1.relabel σ) (x2.relabel σ)
  | .vpunpcklqdq x0 x1 x2 => .vpunpcklqdq (x0.relabel σ) (x1.relabel σ) (x2.relabel σ)
  | .vpunpckhqdq x0 x1 x2 => .vpunpckhqdq (x0.relabel σ) (x1.relabel σ) (x2.relabel σ)
  | .vpunpcklbw x0 x1 x2 => .vpunpcklbw (x0.relabel σ) (x1.relabel σ) (x2.relabel σ)
  | .vpunpckhbw x0 x1 x2 => .vpunpckhbw (x0.relabel σ) (x1.relabel σ) (x2.relabel σ)
  | .vpunpcklwd x0 x1 x2 => .vpunpcklwd (x0.relabel σ) (x1.relabel σ) (x2.relabel σ)
  | .vpunpckhwd x0 x1 x2 => .vpunpckhwd (x0.relabel σ) (x1.relabel σ) (x2.relabel σ)
  | .vmovlhps x0 x1 x2 => .vmovlhps (x0.relabel σ) (x1.relabel σ) (x2.relabel σ)
  | .vperm2i128 x0 x1 x2 x3 => .vperm2i128 (x0.relabel σ) (x1.relabel σ) (x2.relabel σ) (x3.relabel σ)
  | .vxorps x0 x1 x2 => .vxorps (x0.relabel σ) (x1.relabel σ) (x2.relabel σ)
  | .vpaddq x0 x1 x2 => .vpaddq (x0.relabel σ) (x1.relabel σ) (x2.relabel σ)
  | .vpsllq x0 x1 x2 => .vpsllq (x0.relabel σ) (x1.relabel σ) (x2.relabel σ)
  | .vpsrlq x0 x1 x2 => .vpsrlq (x0.relabel σ) (x1.relabel σ) (x2.relabel σ)
  | .vpslldq x0 x1 x2 => .vpslldq (x0.relabel σ) (x1.relabel σ) (x2.relabel σ)
  | .vpshufd x0 x1 x2 => .vpshufd (x0.relabel σ) (x1.relabel σ) (x2.relabel σ)
  | .vpblendw x0 x1 x2 x3 => .vpblendw (x0.relabel σ) (x1.relabel σ) (x2.relabel σ) (x3.relabel σ)
  | .vpblendvb x0 x1 x2 x3 => .vpblendvb (x0.relabel σ) (x1.relabel σ) (x2.relabel σ) x3
  | .vpclmulqdq x0 x1 x2 x3 => .vpclmulqdq (x0.relabel σ) (x1.relabel σ) (x2.relabel σ) (x3.relabel σ)
  | .vgf2p8affineqb x0 x1 x2 x3 => .vgf2p8affineqb (x0.relabel σ) (x1.relabel σ) (x2.relabel σ) (x3.relabel σ)
  | .vpbroadcast x0 x1 x2 => .vpbroadcast x0 (x1.relabel σ) (x2.relabel σ)
  | .vbroadcastsd x0 x1 => .vbroadcastsd (x0.relabel σ) (x1.relabel σ)
  | .vbroadcasti128 x0 x1 => .vbroadcasti128 (x0.relabel σ) (x1.relabel σ)
  | .vbroadcastf128 x0 x1 => .vbroadcastf128 (x0.relabel σ) (x1.relabel σ)
  | .vpmovx x0 x1 x2 x3 => .vpmovx x0 x1 (x2.relabel σ) (x3.relabel σ)
  | .vextracti128 x0 x1 x2 => .vextracti128 (x0.relabel σ) (x1.relabel σ) (x2.relabel σ)
  | .vinserti128 x0 x1 x2 x3 => .vinserti128 (x0.relabel σ) (x1.relabel σ) (x2.relabel σ) (x3.relabel σ)
  | .vinsertf128 x0 x1 x2 x3 => .vinsertf128 (x0.relabel σ) (x1.relabel σ) (x2.relabel σ) (x3.relabel σ)
  | .vpermq x0 x1 x2 => .vpermq (x0.relabel σ) (x1.relabel σ) (x2.relabel σ)
  | .vpermd x0 x1 x2 => .vpermd (x0.relabel σ) (x1.relabel σ) (x2.relabel σ)
  | .vpextrq x0 x1 x2 => .vpextrq (x0.relabel σ) x1 (x2.relabel σ)
  | .vptest x0 x1 => .vptest x0 (x1.relabel σ)

/-- An instruction's labels renamed. -/
def Instr.relabel (σ : Label → Label) : Instr → Instr
  | .regular a w op => .regular a w (op.relabel σ)
  | .avx a w op => .avx a w (op.relabel σ)

/-- A directive's labels renamed. -/
def Directive.relabel (σ : Label → Label) : Directive → Directive
  | .instr i => .instr (i.relabel σ)
  | .label l => .label (σ l)
  | .byteArray bs => .byteArray bs
  | .word n e => .word n (e.relabel σ)

/-- A sized directive's labels renamed. -/
def Directive.relabelSized (σ : Label → Label) (c : Kraken.Sized Directive) : Kraken.Sized Directive :=
  ⟨c.directive.relabel σ, c.size⟩

/-- Two label maps related by a renaming: `L'` gives `σ l` what `L` gives `l`. -/
structure LabelsRel (σ : Label → Label) (L L' : Labels) : Prop where
  label : ∀ l, @Labels.label L' (σ l) = @Labels.label L l
  gotSlot : ∀ l, @Labels.gotSlot L' (σ l) = @Labels.gotSlot L l
  tpoff : ∀ l, @Labels.tpoff L' (σ l) = @Labels.tpoff L l

section
variable {σ : Label → Label} {L L' : Labels} (h : LabelsRel σ L L') {A : AddressSize}
include h

theorem ConstExpr.interp_relabel (c : ConstExpr) (p : Std.Rco Int64) :
    @ConstExpr.interp L' (c.relabel σ) p = @ConstExpr.interp L c p := by
  induction c with
  | label l => exact h.label l
  | gotSlot l => exact h.gotSlot l
  | tpoff l => exact h.tpoff l
  | add a b iha ihb => simp only [ConstExpr.relabel, ConstExpr.interp, iha, ihb]
  | sub a b iha ihb => simp only [ConstExpr.relabel, ConstExpr.interp, iha, ihb]
  | _ => rfl

theorem AddrExpr.interp_relabel (a : AddrExpr) (s : Reg64s) (p : Std.Rco Int64) :
    @AddrExpr.interp L' A (a.relabel σ) s p = @AddrExpr.interp L A a s p := by
  obtain ⟨b, i, d⟩ := a
  simp only [AddrExpr.relabel, AddrExpr.interp, ConstExpr.interp_relabel h]

theorem RegOrMem.interp_relabel {w} (o : RegOrMem w) (s : MachineData) (p : Std.Rco Int64)
    (ret : w.type → MachineData → Effects) :
    @RegOrMem.interp w L' A (o.relabel σ) s p ret = @RegOrMem.interp w L A o s p ret := by
  cases o <;> simp only [RegOrMem.relabel, RegOrMem.interp, AddrExpr.interp_relabel h]

theorem AvxRegOrMem.interp_relabel {w} (o : AvxRegOrMem w) (s : MachineData) (p : Std.Rco Int64)
    (ret : w.type → MachineData → Effects) (c : Bool) :
    @AvxRegOrMem.interp w L' A (o.relabel σ) s p ret c = @AvxRegOrMem.interp w L A o s p ret c := by
  cases o <;> simp only [AvxRegOrMem.relabel, AvxRegOrMem.interp, AddrExpr.interp_relabel h]

theorem AvxRegOrMem.interpNarrow_relabel (o : AvxRegOrMem .W128) (bits : Nat) (s : MachineData)
    (p : Std.Rco Int64) (ret : BitVec 128 → MachineData → Effects) :
    @AvxRegOrMem.interpNarrow L' A (o.relabel σ) bits s p ret = @AvxRegOrMem.interpNarrow L A o bits s p ret := by
  cases o <;> simp only [AvxRegOrMem.relabel, AvxRegOrMem.interpNarrow, AddrExpr.interp_relabel h]

theorem MachineData.set_relabel {w} (s : MachineData) (d : Dst w) (v : w.type) (p : Std.Rco Int64)
    (ret : MachineData → Effects) :
    @MachineData.set w L' A s (d.relabel σ) v p ret = @MachineData.set w L A s d v p ret := by
  cases d <;> simp only [RegOrMem.relabel, MachineData.set, AddrExpr.interp_relabel h]

theorem MachineData.setAvx_relabel {w} (s : MachineData) (d : AvxDst w) (v : w.type) (p : Std.Rco Int64)
    (ret : MachineData → Effects) (c : Bool) :
    @MachineData.setAvx w L' A s (d.relabel σ) v p ret c = @MachineData.setAvx w L A s d v p ret c := by
  cases d <;> simp only [AvxRegOrMem.relabel, MachineData.setAvx, AddrExpr.interp_relabel h]

theorem MachineData.setAvxLegacy_relabel {w} (s : MachineData) (d : AvxDst w) (v : w.type) (p : Std.Rco Int64)
    (ret : MachineData → Effects) (c : Bool) :
    @MachineData.setAvxLegacy w L' A s (d.relabel σ) v p ret c = @MachineData.setAvxLegacy w L A s d v p ret c := by
  cases d <;> simp only [AvxRegOrMem.relabel, MachineData.setAvxLegacy, AddrExpr.interp_relabel h]

theorem Operand.interp_relabel {w} (o : Operand w) (s : MachineData) (p : Std.Rco Int64)
    (ret : w.type → MachineData → Effects) :
    @Operand.interp w L' A (o.relabel σ) s p ret = @Operand.interp w L A o s p ret := by
  cases o <;> simp only [Operand.relabel, Operand.interp, RegOrMem.interp_relabel h, ConstExpr.interp_relabel h]

theorem ShiftCountExpr.interp_relabel (c : ShiftCountExpr) (s : MachineData) (p : Std.Rco Int64) :
    @ShiftCountExpr.interp L' (c.relabel σ) s p = @ShiftCountExpr.interp L c s p := by
  cases c <;> simp only [ShiftCountExpr.relabel, ShiftCountExpr.interp, ConstExpr.interp_relabel h]

theorem ShiftCountExpr.interpMasked_relabel (c : ShiftCountExpr) (s : MachineData) (p : Std.Rco Int64)
    (w : Width) : @ShiftCountExpr.interpMasked L' (c.relabel σ) s p w = @ShiftCountExpr.interpMasked L c s p w := by
  simp only [ShiftCountExpr.interpMasked, ShiftCountExpr.interp_relabel h]

theorem BitOffset.interp_relabel {w} (o : BitOffset w) (s : MachineData) (p : Std.Rco Int64)
    (ret : Nat → Effects) : @BitOffset.interp L' w (o.relabel σ) s p ret = @BitOffset.interp L w o s p ret := by
  cases o <;> simp only [BitOffset.relabel, BitOffset.interp, ConstExpr.interp_relabel h]

theorem RelRegOrMem.interp_relabel (o : RelRegOrMem) (s : MachineData) (p : Std.Rco Int64)
    (ret : BitVec 64 → MachineData → Effects) :
    @RelRegOrMem.interp L' A (o.relabel σ) s p ret = @RelRegOrMem.interp L A o s p ret := by
  cases o <;> simp only [RelRegOrMem.relabel, RelRegOrMem.interp, AddrExpr.interp_relabel h, ConstExpr.interp_relabel h]

end

end
