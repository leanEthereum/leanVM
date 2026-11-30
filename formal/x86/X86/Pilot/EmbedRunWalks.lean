module

public import X86.Pilot.EmbedRunModel
public import X86.Spec.Kit
public import X86.Spec.CallStep
public import X86.Code.F.Kernels_embed_run_82bfd8a1
public meta import X86.Code.F.Kernels_embed_run_82bfd8a1
public meta import X86.Sym
public meta import X86.Pilot.EmbedRunModel

/-!
# `kernels::embed_run`'s walks

The entry to the frame's alignment (`wE`); the bounds checks and the copy of the eight positions to the frame
(`wA`, to `memcpy`); the 8 by 8 word transpose into the frame (`wB`, to `memcpy`), its index pairs' traps folded; the
loop's setup (`wS`, to the head at 122) and its eight turns (`wT c`), each `map_fields` of one transposed word into
`out[4 c..4 c + 4]`, the last returning. Region 0 is the frame from 64 below the aligned RSP (`memcpy`'s red zone and
return address included), region 1 the output, region 2 the pushes and the return address, then the tables. The
turns' output bytes are decided in `EmbedRunTurns*` (`outOk`).
-/

namespace X86.Pilot.EmbedRunWalks

open X86.Sym X86.Code.F.Kernels_embed_run_82bfd8a1 X86.Pilot.VecBytes X86.Pilot.EmbedRunModel

@[expose] public section

/-- At the entry: the pushes and the return address, 48 bytes from RSP - 40 (region 0). -/
def SE : SState := init [48] [(.rsp, .ptr 0 40)]
sym_walk wE := run code jumps [9] 0 SE

/-- RSP after the alignment, from the pushes' region. -/
def alS : Sym := .bin .sub .W64 (.bin .and .W64 (.ptr 0 0) (.lit 18446744073709551584)) (.lit 1664)

theorem wE_ok : (wE.S0.reg .rsp == some alS && wE.S0.reg .rbp == some (.ptr 0 32) &&
    [Reg64.rdi, .rsi, .rdx, .r13].all (fun q => wE.S0.reg q == some (.reg q)) &&
    (List.range 5).all (fun i =>
      loadSym wE.S0.mem 0 (8 * i) 8 == .reg ([Reg64.rbx, .r12, .r14, .r15, .rbp].getD i .rax)) &&
    writesWithin wE.S0 [(0, 0, 40)] && wE.S0.regions == [48]) = true := by decide +kernel

/-- After the alignment: the frame (region 0, 32-byte aligned). -/
def SA : SState := (init [1728] [(.rsp, .ptr 0 64)]).withAlign 0 5
sym_walk wA := run code jumps [] 9 SA

/-- `rsi << 3`, the slice's start in words. -/
def jS : Sym := .bin .shl .W64 (.reg .rsi) (.lit 3)
/-- The slice's address. -/
def srcS : Sym := .bin .add .W64 (.reg .rdi) (.bin .mul .W64 jS (.lit 8))
/-- The checks: past the block (`ja`), the slice past it (`jae`). -/
def c1 : SBool := .and (.not (.cmp .ult .W64 jS (.lit 12800))) (.not (.cmp .eq .W64 jS (.lit 12800)))
def c2 : SBool := .not (.cmp .ult .W64 jS (.lit 12737))

theorem wA_ok : (wA.S0.reg .rsi == some jS && wA.S1.reg .rsi == some jS &&
    wA.S2.reg .rdi == some (.ptr 0 672) && wA.S2.reg .rsi == some srcS && wA.S2.reg .rdx == some (.lit 512) &&
    wA.S2.reg .rsp == some (.ptr 0 56) && wA.S2.reg .rbx == some (.reg .rdx) && wA.S2.reg .r15 == some (.ptr 0 192) &&
    [Reg64.rbp, .r12, .r13, .r14].all (fun q => wA.S2.reg q == some (.reg q)) &&
    writesWithin wA.S2 [(0, 56, 64)] && wA.S2.regions == [1728]) = true := by decide +kernel

/-- After the first copy: the frame (region 0), `.LCPI135_0` (region 1), both 32-byte aligned. -/
def SB : SState := (((init [1728, 32] [(.rsp, .ptr 0 64), (.r15, .ptr 0 192)] [(".LCPI.Kernels_embed_run_82bfd8a1.0", 1)]).withAlign 0
  5).withAlign 1 5).withKnownList (knownOf 1 t0B)
sym_walk wB := run code jumps [] 20 SB

theorem wB_ok : (wB.S0.reg .rdi == some (.ptr 0 1184) && wB.S0.reg .rsi == some (.ptr 0 160) &&
    wB.S0.reg .rdx == some (.lit 512) && wB.S0.reg .rsp == some (.ptr 0 56) && wB.S0.reg .r12 == some (.ptr 0 96) &&
    wB.S0.reg .r14 == some (.ptr 0 160) && wB.S0.reg .r15 == some (.ptr 0 192) &&
    [Reg64.rbx, .rbp, .r13].all (fun q => wB.S0.reg q == some (.reg q)) &&
    writesWithin wB.S0 [(0, 56, 64), (0, 96, 672), (0, 1216, 1352)] && wB.S0.regions == [1728, 32]) = true := by
  decide +kernel

/-- Byte `o` of the transposed words (region 0 from 160): byte `o % 8` of row `o % 64 / 8`'s word `o / 64` (from
672). -/
def srcB (o : Nat) : Nat := 672 + 64 * (o % 64 / 8) + 8 * (o / 64) + o % 8

theorem wB_moved : (List.range 512).all (fun o => (List.range 8).all fun t =>
    symBitF 200 (loadSym wB.S0.mem 0 (160 + o) 1) t == some ⟨false, [.bit 0 (srcB o) t]⟩) = true := by decide +kernel

/-- The registers at the loop's head. -/
def regsC : List (Reg64 × Sym) :=
  [(.rsp, .ptr 0 64), (.r15, .ptr 0 192), (.r12, .ptr 0 96), (.r14, .ptr 0 160), (.rbx, .ptr 1 0), (.rbp, .ptr 2 32)]
/-- The tables' regions, bytes and literals. -/
def tabsL : List (Nat × List UInt8 × List Write) :=
  (List.range 16).map fun i => (3 + i, tabB.getD i [], knownOf (3 + i) (tabB.getD i []))
def labsC : List (Label × Nat) := (List.range 16).map fun i => (tabL.getD i "", 3 + i)
def sizesC : List Nat := [1728, 2048, 48] ++ tabB.map List.length
/-- The frame (0), the output (1), the pushes (2), the tables (3 to 18), the frame and the gathers aligned. -/
def baseC (regs : List (Reg64 × Sym)) : SState :=
  ((((init sizesC regs labsC).withAlign 0 5).withAlign 17 5).withAlign 18 5).withKnownList
    (tabsL.flatMap fun p => p.2.2)

/-- After the second copy. -/
def SC : SState := baseC regsC
sym_walk wS := run code jumps [122] 108 SC

/-- A 16-byte table broadcast to both lanes; a word in all four lanes. -/
def bcT (i : Nat) : VSym := .un .broadcast128 .W256 (.lanes4 (.lit (leNat ((tabB.getD i []).take 8)))
  (.lit (leNat ((tabB.getD i []).drop 8))) (.lit 0) (.lit 0))
def sp4 (a : Nat) : VSym := .lanes4 (.lit a) (.lit a) (.lit a) (.lit a)
/-- The vector registers the loop keeps: zero, `NIBBLES`, eight nibble tables, `LOW_BYTES`. -/
def vT : List (RegMm × VSym) := [(.mm0, sp4 0), (.mm1, sp4 0x0f0f0f0f0f0f0f0f), (.mm7, bcT 1),
  (.mm8, sp4 0x00ff00ff00ff00ff), (.mm9, bcT 2), (.mm10, bcT 3), (.mm11, bcT 4), (.mm12, bcT 8), (.mm13, bcT 5),
  (.mm14, bcT 6), (.mm15, bcT 7)]

/-- The registers at turn `c`'s head. -/
def regsT (c : Nat) : List (Reg64 × Sym) := regsC ++ [(.rax, .ptr 0 688), (.rcx, .lit c)]
/-- Turn `c`'s head. -/
def STn (c : Nat) : SState := vT.foldl (fun S p => S.setVReg p.1 (some p.2)) (baseC (regsT c))
def wT (c : Nat) : Option (List Leaf) := run code jumps [122] 122 (STn c)

/-- A vector through register moves (`.low` at 256 bits, which a turn leaves), down to a 256-bit value. -/
def stripLow : Nat → VSym → Option VSym
  | 0, _ => none
  | n + 1, .un op .W256 v => match op with
    | .low => stripLow n v
    | _ => some (.un op .W256 v)
  | _ + 1, .lanes4 a b c d => some (.lanes4 a b c d)
  | _ + 1, _ => none

/-- The head's registers and vector registers. -/
def headOk (S : SState) (c : Nat) : Bool :=
  (regsT c).all (fun p => S.reg p.1 == some p.2) && S.reg .r13 == some (.reg .r13) &&
    vT.all (fun p => (S.vreg p.1).bind (stripLow 64) == some p.2) && S.regions == sizesC

theorem wS_ok : (headOk wS.S0 0 && wS.S0.mem == []) = true := by decide +kernel

/-- Turn `c`'s writes: the frame's scratch, its output. -/
def limT (c : Nat) : List (Nat × Nat × Nat) := [(0, 96, 416), (0, 672, 928), (1, 256 * c, 256 * c + 256)]

/-- The pops: each callee-saved register the function pushed, from its push. -/
def pops : List (Reg64 × Nat) := [(.rbx, 0), (.r12, 8), (.r14, 16), (.r15, 24), (.rbp, 32)]

/-- Turn `c` returns to the head with `c + 1`, or, the last, returns. -/
def tOk (c : Nat) : Bool :=
  match wT c with
  | some [lf] =>
    writesWithin lf.S (limT c) &&
      if c < 7 then lf.stop == .at 122 && headOk lf.S (c + 1)
      else lf.stop == .ret (.load 2 40 8) && lf.S.reg .rsp == some (.ptr 2 48) && popsOk lf.S 2 pops &&
        lf.S.regions == sizesC
  | _ => false

theorem t_ok : ∀ c < 8, tOk c = true := by decide +kernel

/-- Bit `t` of turn `c`'s output byte `x` (byte `x % 8` of lane `x % 64 / 8` of `out[4 c + x / 64]`): the four
lookups at the bytes of field `x / 64` of the transposed word `c`'s lane, below byte 3; zero above. -/
def mNF (c x t : Nat) : NF :=
  let s := 1184 + 64 * c + 8 * (x % 64 / 8) + 2 * (x / 64)
  if x % 8 < 3 then ⟨false, [.lut (nibT (x % 8) 0) 0 s 0 t, .lut (nibT (x % 8) 1) 0 s 4 t,
    .lut (nibT (x % 8) 2) 0 (s + 1) 0 t, .lut (nibT (x % 8) 3) 0 (s + 1) 4 t]⟩
  else NF.zero

/-- Turn `c`'s output bytes from `lo`, 64 of them, against the model. -/
def outOk (c lo : Nat) : Bool :=
  match wT c with
  | some [lf] => (List.range 64).all fun o => (List.range 8).all fun t =>
      match symBitF 200 (loadSym lf.S.mem 1 (256 * c + lo + o) 1) t with
      | some n => n.equiv (mNF c (lo + o) t)
      | none => false
  | _ => false

/-- A 256-bit value: a 256-bit operation's, or four lanes. -/
def Is256 (v : VSym) : Prop := (∃ op x, v = .un op .W256 x) ∨ ∃ a b c d, v = .lanes4 a b c d

section
variable [Labels]

theorem top_zero (E : Env) {v : VSym} (hv : Is256 v) {p : Nat} (hp : 256 ≤ p) : (v.eval E).getLsbD p = false := by
  rcases hv with ⟨op, x, rfl⟩ | ⟨a, b, c, d, rfl⟩
  · rw [VSym.eval]
    cases op <;> simp only [VUn.apply, vext_bit] <;>
      exact BitVec.getLsbD_of_ge _ _ (by simp only [AvxWidth.bits]; omega)
  · rw [VSym.eval, show (Sym.eval E d ++ Sym.eval E c ++ (Sym.eval E b ++ Sym.eval E a)).zeroExtend 512 =
      (Sym.eval E d ++ Sym.eval E c ++ (Sym.eval E b ++ Sym.eval E a)).setWidth 512 from rfl, lanes4_bit]
    simp [show ¬p < 256 by omega]

/-- **Register moves keep a 256-bit value.** -/
theorem stripLow_eval (E : Env) : ∀ n v v', stripLow n v = some v' → v.eval E = v'.eval E ∧ Is256 v'
  | 0, _, _, h => by simp [stripLow] at h
  | n + 1, v, v', h => by
    cases v with
    | lanes4 a b c d =>
      simp only [stripLow, Option.some.injEq] at h
      subst h
      exact ⟨rfl, .inr ⟨_, _, _, _, rfl⟩⟩
    | un op w x =>
      cases w
      case W256 =>
        cases op
        case low =>
          simp only [stripLow] at h
          obtain ⟨ih, h256⟩ := stripLow_eval E n x v' h
          refine ⟨?_, h256⟩
          rw [← ih]
          apply BitVec.eq_of_getLsbD_eq
          intro p hp
          show (VUn.apply .low .W256 (x.eval E)).getLsbD p = _
          rw [low_bit]
          by_cases h2 : p < 256
          · simp [show p < AvxWidth.W256.bits from h2]
          · rw [ih, top_zero E h256 (by omega)]
            simp [show ¬p < AvxWidth.W256.bits from h2]
        all_goals
          simp only [stripLow, Option.some.injEq] at h
          subst h
          exact ⟨rfl, .inl ⟨_, _, rfl⟩⟩
      all_goals simp [stripLow] at h
    | _ => simp [stripLow] at h

end

end

end X86.Pilot.EmbedRunWalks
