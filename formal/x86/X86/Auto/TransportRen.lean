module

public import Kraken.X64.OmniSemantics

/-!
# Renaming the labels of x86 code

`rD f` renames every label a directive names (branch targets, symbols in constants, label
directives) by `f`. Kraken resolves a label only through `Labels`, so running renamed code under
labels renamed alike (`LabRel f L L'`: `L'` gives `f l` what `L` gives `l`) is running the code:
`rDs_interp`, the step's effects equal. `X86.Auto.TransportHost` lifts it to hosts and `Spec`.
-/

namespace X86.Auto.Transport

@[expose] public section

/-! ## The renaming -/

variable (f : String → String)

/-- A constant with its labels renamed. -/
def rC : ConstExpr → ConstExpr
  | .label l => .label (f l)
  | .gotSlot l => .gotSlot (f l)
  | .tpoff l => .tpoff (f l)
  | .int64 i => .int64 i
  | .before_current_instruction => .before_current_instruction
  | .after_current_instruction => .after_current_instruction
  | .add a b => .add (rC a) (rC b)
  | .sub a b => .sub (rC a) (rC b)

def rA (a : AddrExpr) : AddrExpr := { a with disp := rC f a.disp }

def rRM {w : Width} : RegOrMem w → RegOrMem w
  | .reg r => .reg r
  | .mem a => .mem (rA f a)

def rO {w : Width} : Operand w → Operand w
  | .regOrMem x => .regOrMem (rRM f x)
  | .imm v => .imm (rC f v)

def rSC : ShiftCountExpr → ShiftCountExpr
  | .cl => .cl
  | .imm8 v => .imm8 (rC f v)

def rBO {w : Width} : BitOffset w → BitOffset w
  | .reg r => .reg r
  | .imm v => .imm (rC f v)

def rRel : RelRegOrMem → RelRegOrMem
  | .rel c => .rel (rC f c)
  | .reg r => .reg r
  | .mem a => .mem (rA f a)

def rARM {w : AvxWidth} : AvxRegOrMem w → AvxRegOrMem w
  | .avx r => .avx r
  | .mem a => .mem (rA f a)

/-- `Operation` with its labels renamed. -/
def rOp {w : Width} : Operation w → Operation w
  | .mov x0 x1 => .mov (rRM f x0) (rO f x1)
  | .movsx x0 x1 => .movsx (rRM f x0) (rRM f x1)
  | .movzx x0 x1 => .movzx (rRM f x0) (rRM f x1)
  | .push x0 => .push (rO f x0)
  | .pop x0 => .pop (rRM f x0)
  | .setcc x0 x1 => .setcc x0 (rRM f x1)
  | .cmovcc x0 x1 x2 => .cmovcc x0 x1 (rRM f x2)
  | .movs x0 => .movs x0
  | .stos x0 => .stos x0
  | .lea x0 x1 => .lea x0 (rA f x1)
  | .add x0 x1 => .add (rRM f x0) (rO f x1)
  | .adc x0 x1 => .adc (rRM f x0) (rO f x1)
  | .adcx x0 x1 => .adcx x0 (rRM f x1)
  | .adox x0 x1 => .adox x0 (rRM f x1)
  | .inc x0 => .inc (rRM f x0)
  | .dec x0 => .dec (rRM f x0)
  | .lockInc x0 => .lockInc (rRM f x0)
  | .lockDec x0 => .lockDec (rRM f x0)
  | .neg x0 => .neg (rRM f x0)
  | .sub x0 x1 => .sub (rRM f x0) (rO f x1)
  | .sbb x0 x1 => .sbb (rRM f x0) (rO f x1)
  | .cmp x0 x1 => .cmp (rRM f x0) (rO f x1)
  | .mul x0 => .mul (rRM f x0)
  | .mulx x0 x1 x2 => .mulx x0 x1 (rRM f x2)
  | .imul1 x0 => .imul1 (rRM f x0)
  | .imul x0 x1 x2 => .imul (x0.map (rRM f)) (rRM f x1) (rO f x2)
  | .div x0 => .div (rRM f x0)
  | .test x0 x1 => .test (rRM f x0) (rO f x1)
  | .and x0 x1 => .and (rRM f x0) (rO f x1)
  | .not x0 => .not (rRM f x0)
  | .or x0 x1 => .or (rRM f x0) (rO f x1)
  | .xor x0 x1 => .xor (rRM f x0) (rO f x1)
  | .shl x0 x1 => .shl (rRM f x0) (rSC f x1)
  | .shr x0 x1 => .shr (rRM f x0) (rSC f x1)
  | .sar x0 x1 => .sar (rRM f x0) (rSC f x1)
  | .shld x0 x1 x2 => .shld (rRM f x0) x1 (rSC f x2)
  | .shrd x0 x1 x2 => .shrd (rRM f x0) x1 (rSC f x2)
  | .rol x0 x1 => .rol (rRM f x0) (rSC f x1)
  | .ror x0 x1 => .ror (rRM f x0) (rSC f x1)
  | .rcl x0 x1 => .rcl (rRM f x0) (rSC f x1)
  | .rcr x0 x1 => .rcr (rRM f x0) (rSC f x1)
  | .bswap x0 => .bswap x0
  | .bt x0 x1 => .bt x0 (rBO f x1)
  | .bts x0 x1 => .bts x0 (rBO f x1)
  | .cld => .cld
  | .std => .std
  | .tzcnt x0 x1 => .tzcnt x0 (rRM f x1)
  | .lzcnt x0 x1 => .lzcnt x0 (rRM f x1)
  | .bsr x0 x1 => .bsr x0 (rRM f x1)
  | .popcnt x0 x1 => .popcnt x0 (rRM f x1)
  | .btc x0 x1 => .btc (rRM f x0) (rO f x1)
  | .xchg x0 x1 => .xchg (rRM f x0) x1
  | .rorx x0 x1 x2 => .rorx x0 (rRM f x1) (rC f x2)
  | .shlx x0 x1 x2 => .shlx x0 (rRM f x1) x2
  | .shrx x0 x1 x2 => .shrx x0 (rRM f x1) x2
  | .sarx x0 x1 x2 => .sarx x0 (rRM f x1) x2
  | .andn x0 x1 x2 => .andn x0 x1 (rRM f x2)
  | .blsr x0 x1 => .blsr x0 (rRM f x1)
  | .bzhi x0 x1 x2 => .bzhi x0 (rRM f x1) x2
  | .movbe x0 x1 => .movbe (rRM f x0) (rRM f x1)
  | .cmpxchg x0 x1 x2 => .cmpxchg x0 (rRM f x1) x2
  | .xadd x0 x1 x2 => .xadd x0 (rRM f x1) x2
  | .pause => .pause
  | .ud2 => .ud2
  | .jcc x0 x1 => .jcc x0 (f x1)
  | .jmp x0 => .jmp (rRel f x0)
  | .call x0 => .call (rRel f x0)
  | .ret => .ret
  | .nop x0 => .nop x0
  | .nopalign x0 x1 => .nopalign x0 x1

/-- `AvxOperation` with its labels renamed. -/
def rAvx {w : AvxWidth} : AvxOperation w → AvxOperation w
  | .movups x0 x1 => .movups (rARM f x0) (rARM f x1)
  | .vmovups x0 x1 => .vmovups (rARM f x0) (rARM f x1)
  | .movaps x0 x1 => .movaps (rARM f x0) (rARM f x1)
  | .vmovaps x0 x1 => .vmovaps (rARM f x0) (rARM f x1)
  | .subps x0 x1 => .subps (rARM f x0) (rARM f x1)
  | .addps x0 x1 => .addps (rARM f x0) (rARM f x1)
  | .movdqu x0 x1 => .movdqu (rARM f x0) (rARM f x1)
  | .movdqa x0 x1 => .movdqa (rARM f x0) (rARM f x1)
  | .paddd x0 x1 => .paddd (rARM f x0) (rARM f x1)
  | .pshufb x0 x1 => .pshufb (rARM f x0) (rARM f x1)
  | .pshufd x0 x1 x2 => .pshufd (rARM f x0) (rARM f x1) (rC f x2)
  | .palignr x0 x1 x2 => .palignr (rARM f x0) (rARM f x1) (rC f x2)
  | .pblendw x0 x1 x2 => .pblendw (rARM f x0) (rARM f x1) (rC f x2)
  | .vmovdqu x0 x1 => .vmovdqu (rARM f x0) (rARM f x1)
  | .vmovIn x0 x1 x2 => .vmovIn x0 x1 (rRM f x2)
  | .vmovOut x0 x1 x2 => .vmovOut x0 (rRM f x1) x2
  | .vmovsd x0 x1 => .vmovsd x0 (rRM f x1)
  | .vmovq x0 x1 => .vmovq x0 x1
  | .vzeroupper => .vzeroupper
  | .sha256rnds2 x0 x1 => .sha256rnds2 (rARM f x0) (rARM f x1)
  | .sha256msg1 x0 x1 => .sha256msg1 (rARM f x0) (rARM f x1)
  | .sha256msg2 x0 x1 => .sha256msg2 (rARM f x0) (rARM f x1)
  | .vmovdqu32 x0 x1 => .vmovdqu32 (rARM f x0) (rARM f x1)
  | .vmovdqa32 x0 x1 => .vmovdqa32 (rARM f x0) (rARM f x1)
  | .vpaddd x0 x1 x2 => .vpaddd (rARM f x0) (rARM f x1) (rARM f x2)
  | .vprord x0 x1 x2 => .vprord (rARM f x0) (rARM f x1) (rC f x2)
  | .vpsrld x0 x1 x2 => .vpsrld (rARM f x0) (rARM f x1) (rC f x2)
  | .vpternlogd x0 x1 x2 x3 => .vpternlogd (rARM f x0) (rARM f x1) (rARM f x2) (rC f x3)
  | .vpshufb x0 x1 x2 => .vpshufb (rARM f x0) (rARM f x1) (rARM f x2)
  | .vshufps x0 x1 x2 x3 => .vshufps (rARM f x0) (rARM f x1) (rARM f x2) (rC f x3)
  | .vpermi2q x0 x1 x2 => .vpermi2q (rARM f x0) (rARM f x1) (rARM f x2)
  | .vpermi2d x0 x1 x2 => .vpermi2d (rARM f x0) (rARM f x1) (rARM f x2)
  | .vinserti64x4 x0 x1 x2 x3 => .vinserti64x4 (rARM f x0) (rARM f x1) (rARM f x2) (rC f x3)
  | .vpslld x0 x1 x2 => .vpslld (rARM f x0) (rARM f x1) (rC f x2)
  | .vmovdqa x0 x1 => .vmovdqa (rARM f x0) (rARM f x1)
  | .vpand x0 x1 x2 => .vpand (rARM f x0) (rARM f x1) (rARM f x2)
  | .vpandn x0 x1 x2 => .vpandn (rARM f x0) (rARM f x1) (rARM f x2)
  | .vpor x0 x1 x2 => .vpor (rARM f x0) (rARM f x1) (rARM f x2)
  | .vpxor x0 x1 x2 => .vpxor (rARM f x0) (rARM f x1) (rARM f x2)
  | .vpunpckldq x0 x1 x2 => .vpunpckldq (rARM f x0) (rARM f x1) (rARM f x2)
  | .vpunpckhdq x0 x1 x2 => .vpunpckhdq (rARM f x0) (rARM f x1) (rARM f x2)
  | .vpunpcklqdq x0 x1 x2 => .vpunpcklqdq (rARM f x0) (rARM f x1) (rARM f x2)
  | .vpunpckhqdq x0 x1 x2 => .vpunpckhqdq (rARM f x0) (rARM f x1) (rARM f x2)
  | .vpunpcklbw x0 x1 x2 => .vpunpcklbw (rARM f x0) (rARM f x1) (rARM f x2)
  | .vpunpckhbw x0 x1 x2 => .vpunpckhbw (rARM f x0) (rARM f x1) (rARM f x2)
  | .vpunpcklwd x0 x1 x2 => .vpunpcklwd (rARM f x0) (rARM f x1) (rARM f x2)
  | .vpunpckhwd x0 x1 x2 => .vpunpckhwd (rARM f x0) (rARM f x1) (rARM f x2)
  | .vmovlhps x0 x1 x2 => .vmovlhps (rARM f x0) (rARM f x1) (rARM f x2)
  | .vperm2i128 x0 x1 x2 x3 => .vperm2i128 (rARM f x0) (rARM f x1) (rARM f x2) (rC f x3)
  | .vxorps x0 x1 x2 => .vxorps (rARM f x0) (rARM f x1) (rARM f x2)
  | .vpaddq x0 x1 x2 => .vpaddq (rARM f x0) (rARM f x1) (rARM f x2)
  | .vpsllq x0 x1 x2 => .vpsllq (rARM f x0) (rARM f x1) (rC f x2)
  | .vpsrlq x0 x1 x2 => .vpsrlq (rARM f x0) (rARM f x1) (rC f x2)
  | .vpslldq x0 x1 x2 => .vpslldq (rARM f x0) (rARM f x1) (rC f x2)
  | .vpshufd x0 x1 x2 => .vpshufd (rARM f x0) (rARM f x1) (rC f x2)
  | .vpblendw x0 x1 x2 x3 => .vpblendw (rARM f x0) (rARM f x1) (rARM f x2) (rC f x3)
  | .vpblendvb x0 x1 x2 x3 => .vpblendvb (rARM f x0) (rARM f x1) (rARM f x2) x3
  | .vpclmulqdq x0 x1 x2 x3 => .vpclmulqdq (rARM f x0) (rARM f x1) (rARM f x2) (rC f x3)
  | .vgf2p8affineqb x0 x1 x2 x3 => .vgf2p8affineqb (rARM f x0) (rARM f x1) (rARM f x2) (rC f x3)
  | .vpbroadcast x0 x1 x2 => .vpbroadcast x0 (rARM f x1) (rARM f x2)
  | .vbroadcastsd x0 x1 => .vbroadcastsd (rARM f x0) (rARM f x1)
  | .vbroadcasti128 x0 x1 => .vbroadcasti128 (rARM f x0) (rARM f x1)
  | .vbroadcastf128 x0 x1 => .vbroadcastf128 (rARM f x0) (rARM f x1)
  | .vpmovx x0 x1 x2 x3 => .vpmovx x0 x1 (rARM f x2) (rARM f x3)
  | .vextracti128 x0 x1 x2 => .vextracti128 (rARM f x0) (rARM f x1) (rC f x2)
  | .vinserti128 x0 x1 x2 x3 => .vinserti128 (rARM f x0) (rARM f x1) (rARM f x2) (rC f x3)
  | .vinsertf128 x0 x1 x2 x3 => .vinsertf128 (rARM f x0) (rARM f x1) (rARM f x2) (rC f x3)
  | .vpermq x0 x1 x2 => .vpermq (rARM f x0) (rARM f x1) (rC f x2)
  | .vpermd x0 x1 x2 => .vpermd (rARM f x0) (rARM f x1) (rARM f x2)
  | .vpextrq x0 x1 x2 => .vpextrq (rRM f x0) x1 (rC f x2)
  | .vptest x0 x1 => .vptest x0 (rARM f x1)

def rI : Instr → Instr
  | .regular a o op => .regular a o (rOp f op)
  | .avx a o op => .avx a o (rAvx f op)

/-- **A directive with its labels renamed.** -/
def rD : Directive → Directive
  | .instr i => .instr (rI f i)
  | .label l => .label (f l)
  | .byteArray b => .byteArray b
  | .word n e => .word n (rC f e)

def rS (c : Kraken.Sized Directive) : Kraken.Sized Directive := ⟨rD f c.directive, c.size⟩

/-! ## Execution commutes with it -/

/-- `L'` resolves `f l` as `L` resolves `l`. -/
structure LabRel (L L' : Labels) : Prop where
  label : ∀ s, @Labels.label L' (f s) = @Labels.label L s
  got : ∀ s, @Labels.gotSlot L' (f s) = @Labels.gotSlot L s
  tp : ∀ s, @Labels.tpoff L' (f s) = @Labels.tpoff L s

variable {f} {L L' : Labels} (h : LabRel f L L') {A : AddressSize}
include h

theorem rC_interp (c : ConstExpr) (p : Std.Rco Int64) : @ConstExpr.interp L' (rC f c) p = @ConstExpr.interp L c p := by
  induction c with
  | label l => exact h.label l
  | gotSlot l => exact h.got l
  | tpoff l => exact h.tp l
  | add a b iha ihb => simp only [rC, ConstExpr.interp, iha, ihb]
  | sub a b iha ihb => simp only [rC, ConstExpr.interp, iha, ihb]
  | _ => rfl

theorem rA_interp (a : AddrExpr) (s : Reg64s) (p : Std.Rco Int64) :
    @AddrExpr.interp L' A (rA f a) s p = @AddrExpr.interp L A a s p := by
  simp only [AddrExpr.interp, rA, rC_interp h]

theorem rRM_interp {w : Width} (o : RegOrMem w) (s : MachineData) (p : Std.Rco Int64)
    (ret : w.type → MachineData → Effects) :
    @RegOrMem.interp w L' A (rRM f o) s p ret = @RegOrMem.interp w L A o s p ret := by
  cases o <;> simp only [rRM, RegOrMem.interp, rA_interp h]

theorem rRM_set {w : Width} (s : MachineData) (d : RegOrMem w) (v : w.type) (p : Std.Rco Int64)
    (ret : MachineData → Effects) :
    @MachineData.set w L' A s (rRM f d) v p ret = @MachineData.set w L A s d v p ret := by
  cases d <;> simp only [rRM, MachineData.set, rA_interp h]

theorem rO_interp {w : Width} (o : Operand w) (s : MachineData) (p : Std.Rco Int64)
    (ret : w.type → MachineData → Effects) :
    @Operand.interp w L' A (rO f o) s p ret = @Operand.interp w L A o s p ret := by
  cases o <;> simp only [rO, Operand.interp, rRM_interp h, rC_interp h]

theorem rARM_interp {w : AvxWidth} (o : AvxRegOrMem w) (s : MachineData) (p : Std.Rco Int64)
    (ret : w.type → MachineData → Effects) (ca : Bool) :
    @AvxRegOrMem.interp w L' A (rARM f o) s p ret ca = @AvxRegOrMem.interp w L A o s p ret ca := by
  cases o <;> simp only [rARM, AvxRegOrMem.interp, rA_interp h]

theorem rARM_narrow (o : AvxRegOrMem .W128) (bits : Nat) (s : MachineData) (p : Std.Rco Int64)
    (ret : BitVec 128 → MachineData → Effects) :
    @AvxRegOrMem.interpNarrow L' A (rARM f o) bits s p ret = @AvxRegOrMem.interpNarrow L A o bits s p ret := by
  cases o <;> simp only [rARM, AvxRegOrMem.interpNarrow, rA_interp h]

theorem rARM_setAvx {w : AvxWidth} (s : MachineData) (d : AvxRegOrMem w) (v : w.type) (p : Std.Rco Int64)
    (ret : MachineData → Effects) (ca : Bool) :
    @MachineData.setAvx w L' A s (rARM f d) v p ret ca = @MachineData.setAvx w L A s d v p ret ca := by
  cases d <;> simp only [rARM, MachineData.setAvx, rA_interp h]

theorem rARM_setAvxLegacy {w : AvxWidth} (s : MachineData) (d : AvxRegOrMem w) (v : w.type) (p : Std.Rco Int64)
    (ret : MachineData → Effects) (ca : Bool) :
    @MachineData.setAvxLegacy w L' A s (rARM f d) v p ret ca = @MachineData.setAvxLegacy w L A s d v p ret ca := by
  cases d <;> simp only [rARM, MachineData.setAvxLegacy, rA_interp h]

theorem rSC_interp (c : ShiftCountExpr) (s : MachineData) (p : Std.Rco Int64) :
    @ShiftCountExpr.interp L' (rSC f c) s p = @ShiftCountExpr.interp L c s p := by
  cases c <;> simp only [rSC, ShiftCountExpr.interp, rC_interp h]

theorem rSC_masked (c : ShiftCountExpr) (s : MachineData) (p : Std.Rco Int64) (w : Width) :
    @ShiftCountExpr.interpMasked L' (rSC f c) s p w = @ShiftCountExpr.interpMasked L c s p w := by
  simp only [ShiftCountExpr.interpMasked, rSC_interp h]

theorem rBO_interp {w : Width} (o : BitOffset w) (s : MachineData) (p : Std.Rco Int64) (ret : Nat → Effects) :
    @BitOffset.interp L' w (rBO f o) s p ret = @BitOffset.interp L w o s p ret := by
  cases o <;> simp only [rBO, BitOffset.interp, rC_interp h]

theorem rRel_interp (o : RelRegOrMem) (s : MachineData) (p : Std.Rco Int64)
    (ret : BitVec 64 → MachineData → Effects) :
    @RelRegOrMem.interp L' A (rRel f o) s p ret = @RelRegOrMem.interp L A o s p ret := by
  cases o <;> simp only [rRel, RelRegOrMem.interp, rC_interp h, rA_interp h]

theorem rOp_interp {w : Width} (i : Operation w) (p : Std.Rco Int64) (s : MachineData)
    (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects) :
    @Operation.interp L' A w (rOp f i) p s next jmp = @Operation.interp L A w i p s next jmp := by
  cases i <;> simp only [rOp, Operation.interp, rRM_interp h, rRM_set h, rO_interp h, rA_interp h, rC_interp h,
    rSC_masked h, rBO_interp h, rRel_interp h, h.label]
  case imul d _ _ => cases d <;> simp only [Option.map_none, Option.map_some, rRM_set h]
  case btc d s0 =>
    rcases d with _ | a <;> rcases s0 with (_ | _) | _ <;>
      simp only [rRM, rO, RegOrMem.interp, MachineData.set, Operand.interp, rA_interp h]
  case cmpxchg _ d _ => cases d <;> simp only [rRM, MachineData.set]
  case xadd _ d _ => cases d <;> simp only [rRM, RegOrMem.interp, MachineData.set]
  all_goals cases w <;> rfl

theorem rAvx_interp {w : AvxWidth} (i : AvxOperation w) (p : Std.Rco Int64) (s : MachineData)
    (next : MachineData → Effects) :
    @AvxOperation.interp L' A w (rAvx f i) p s next = @AvxOperation.interp L A w i p s next := by
  cases i <;> simp only [rAvx, AvxOperation.interp, rRM_interp h, rRM_set h, rARM_interp h, rARM_narrow h,
    rARM_setAvx h, rARM_setAvxLegacy h, rC_interp h]

theorem rI_interp (i : Instr) (s : MachineData) (p : Std.Rco Int64) (next : MachineData → Effects)
    (jmp : Int64 → MachineData → Effects) :
    @Instr.interp L' (rI f i) s p next jmp = @Instr.interp L i s p next jmp := by
  cases i <;> simp only [rI, Instr.interp, rOp_interp h, rAvx_interp h]

theorem rD_interp (d : Directive) (s : MachineData) (p : Std.Rco Int64) (next : MachineData → Effects)
    (jmp : Int64 → MachineData → Effects) :
    @Directive.interp L' (rD f d) s p next jmp = @Directive.interp L d s p next jmp := by
  cases d with
  | instr i => exact rI_interp h i s p next jmp
  | word n e => cases n <;> rfl
  | _ => rfl

/-- **Running renamed directives under renamed labels is running them.** -/
theorem rDs_interp (ds : List (Kraken.Sized Directive)) (s : MachineData) (pc : Int64)
    (ret : Int64 → MachineData → Effects) :
    @Directives.interp L' (ds.map (rS f)) s pc ret = @Directives.interp L ds s pc ret := by
  induction ds generalizing s pc with
  | nil => rfl
  | cons c ds ih =>
    obtain ⟨d, sz⟩ := c
    simp only [List.map_cons, rS, Directives.interp, rD_interp h, ih]

end

end X86.Auto.Transport
