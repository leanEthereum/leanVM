module

public import ProverX64V3Clmul.Shim.Start.Callees.PushMut
public meta import ProverX64V3Clmul.Shim.Start.Callees.PushMut
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import ProverAsm.Heavy
public import Bridge.ProverX64V3Clmul.Code.Isa.IsaRHintPushMut
public meta import Bridge.ProverX64V3Clmul.Code.Isa.IsaRHintPushMut
public import Bridge.ProverX64V3Clmul.Code.Field.Gf264x3F192PushMut
public meta import Bridge.ProverX64V3Clmul.Code.Field.Gf264x3F192PushMut
public import Bridge.ProverX64V3Clmul.Code.Field.Gf264x3F192PushMut2
public meta import Bridge.ProverX64V3Clmul.Code.Field.Gf264x3F192PushMut2

/-!
# `push_mut`'s three copies meet `PushMutSpec`

Each copy's walks (`sym_walk`) and their checks (`Copy.Ok`), then `push_mut_gen`
(`Shim/Start/Callees/PushMut.lean`): `isa::RHint` (40 bytes), `Vec<F192>` (24) and
`(String, Vec<Vec<F192>>)` (48).
-/

namespace ProverX64V3Clmul.Shim.Start.PushMut

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime

set_option Elab.async false

/-! ## The copies -/

@[expose] public section

/-- `x · 40`, as `push_mut::<RHint>` computes it (`leaq (x,x,4)`, scale 8). -/
def off40 (x : Sym) : Sym := .bin .mul .W64 (.bin .add .W64 x (.bin .mul .W64 x (.lit 4))) (.lit 8)
/-- `x · 24` (`leaq (x,x,2)`, scale 8). -/
def off24 (x : Sym) : Sym := .bin .mul .W64 (.bin .add .W64 x (.bin .mul .W64 x (.lit 2))) (.lit 8)
/-- `x · 48` (`leaq (x,x,2)`, `shlq $4`). -/
def off48 (x : Sym) : Sym := .bin .shl .W64 (.bin .add .W64 x (.bin .mul .W64 x (.lit 2))) (.lit 4)

end

sym_walk wE40 := run ProverX64V3Clmul.Isa.IsaRHintPushMut.code
  (jumpTable ProverX64V3Clmul.Isa.IsaRHintPushMut.code) [11] (entry 40).i (entry 40).S
sym_walk wS40 := run ProverX64V3Clmul.Isa.IsaRHintPushMut.code
  (jumpTable ProverX64V3Clmul.Isa.IsaRHintPushMut.code) [] (slot 40 off40).i (slot 40 off40).S
sym_walk wE24 := run ProverX64V3Clmul.Field.Gf264x3F192PushMut.code
  (jumpTable ProverX64V3Clmul.Field.Gf264x3F192PushMut.code) [11] (entry 24).i (entry 24).S
sym_walk wS24 := run ProverX64V3Clmul.Field.Gf264x3F192PushMut.code
  (jumpTable ProverX64V3Clmul.Field.Gf264x3F192PushMut.code) [] (slot 24 off24).i (slot 24 off24).S
sym_walk wE48 := run ProverX64V3Clmul.Field.Gf264x3F192PushMut2.code
  (jumpTable ProverX64V3Clmul.Field.Gf264x3F192PushMut2.code) [11] (entry 48).i (entry 48).S
sym_walk wS48 := run ProverX64V3Clmul.Field.Gf264x3F192PushMut2.code
  (jumpTable ProverX64V3Clmul.Field.Gf264x3F192PushMut2.code) [] (slot 48 off48).i (slot 48 off48).S

@[expose] public section

/-- `push_mut::<isa::RHint>`. -/
def rhintC : Copy where
  code := ProverX64V3Clmul.Isa.IsaRHintPushMut.code
  sym := ProverX64V3Clmul.Isa.IsaRHintPushMut.entryLabel
  size := 40
  off := off40
  grow := "_RNvMs4_NtCsgFX3jaOk65H_5alloc7raw_vecINtB5_6RawVecNtCsd8h9mZOP97a_3isa5RHintE8grow_oneCs4d0hOShpCcT_17leanvm_prover_pin"
  SE0 := wE40.S0
  SE1 := wE40.S1
  SS := wS40.S0

/-- `push_mut::<Vec<F192>>`. -/
def f192VecC : Copy where
  code := ProverX64V3Clmul.Field.Gf264x3F192PushMut.code
  sym := ProverX64V3Clmul.Field.Gf264x3F192PushMut.entryLabel
  size := 24
  off := off24
  grow := "_RNvMs4_NtCsgFX3jaOk65H_5alloc7raw_vecINtB5_6RawVecINtNtB7_3vec3VecNtNtNtCs7VU6Pm764Vb_21primitives_x86v3clmul5field8gf2_64x34F192EE8grow_oneCs4d0hOShpCcT_17leanvm_prover_pin"
  SE0 := wE24.S0
  SE1 := wE24.S1
  SS := wS24.S0

/-- `push_mut::<(String, Vec<Vec<F192>>)>`; its `grow_one` is `Op`'s (48 bytes, folded). -/
def entryC48 : Copy where
  code := ProverX64V3Clmul.Field.Gf264x3F192PushMut2.code
  sym := ProverX64V3Clmul.Field.Gf264x3F192PushMut2.entryLabel
  size := 48
  off := off48
  grow := "_RNvMs4_NtCsgFX3jaOk65H_5alloc7raw_vecINtB5_6RawVecNtCsd8h9mZOP97a_3isa2OpE8grow_oneCs4d0hOShpCcT_17leanvm_prover_pin"
  SE0 := wE48.S0
  SE1 := wE48.S1
  SS := wS48.S0

theorem off40_eval [Kraken.Labels] (env : Env) (x : Sym) :
    (off40 x).eval env = x.eval env * BitVec.ofNat 64 40 := by
  simp only [off40, Sym.eval, BinOp.apply, low_W64, ext_W64]
  generalize x.eval env = y
  rw [show BitVec.ofNat 64 40 = BitVec.ofNat 64 5 * BitVec.ofNat 64 8 from rfl,
    show y + y * BitVec.ofNat 64 4 = y * BitVec.ofNat 64 5 by
      rw [show BitVec.ofNat 64 5 = 1 + BitVec.ofNat 64 4 from rfl, BitVec.mul_add, show (1 : BitVec 64) = 1#64 from rfl, BitVec.mul_one],
    BitVec.mul_assoc]

theorem off24_eval [Kraken.Labels] (env : Env) (x : Sym) :
    (off24 x).eval env = x.eval env * BitVec.ofNat 64 24 := by
  simp only [off24, Sym.eval, BinOp.apply, low_W64, ext_W64]
  generalize x.eval env = y
  rw [show BitVec.ofNat 64 24 = BitVec.ofNat 64 3 * BitVec.ofNat 64 8 from rfl,
    show y + y * BitVec.ofNat 64 2 = y * BitVec.ofNat 64 3 by
      rw [show BitVec.ofNat 64 3 = 1 + BitVec.ofNat 64 2 from rfl, BitVec.mul_add, show (1 : BitVec 64) = 1#64 from rfl, BitVec.mul_one],
    BitVec.mul_assoc]

theorem off48_eval [Kraken.Labels] (env : Env) (x : Sym) :
    (off48 x).eval env = x.eval env * BitVec.ofNat 64 48 := by
  simp only [off48, Sym.eval, BinOp.apply, low_W64, ext_W64]
  generalize x.eval env = y
  rw [show shiftCount .W64 (BitVec.ofNat 64 4) = 4 from rfl, BitVec.shiftLeft_eq_mul_twoPow,
    show BitVec.twoPow 64 4 = BitVec.ofNat 64 16 from rfl,
    show BitVec.ofNat 64 48 = BitVec.ofNat 64 3 * BitVec.ofNat 64 16 from rfl,
    show y + y * BitVec.ofNat 64 2 = y * BitVec.ofNat 64 3 by
      rw [show BitVec.ofNat 64 3 = 1 + BitVec.ofNat 64 2 from rfl, BitVec.mul_add, show (1 : BitVec 64) = 1#64 from rfl, BitVec.mul_one],
    BitVec.mul_assoc]

theorem rhintC_ok : rhintC.Ok where
  sym := by decide +kernel
  wE := wE40
  wE0 := by decide +kernel
  edge := by decide +kernel
  cov := by decide +kernel
  e1 := by decide +kernel
  e2 := by decide +kernel
  wS := wS40
  exit := by decide +kernel
  x1 := by decide +kernel
  xl := by decide +kernel
  xs := by decide +kernel
  off := off40_eval
  pos := by decide
  mul8 := by decide

theorem f192VecC_ok : f192VecC.Ok where
  sym := by decide +kernel
  wE := wE24
  wE0 := by decide +kernel
  edge := by decide +kernel
  cov := by decide +kernel
  e1 := by decide +kernel
  e2 := by decide +kernel
  wS := wS24
  exit := by decide +kernel
  x1 := by decide +kernel
  xl := by decide +kernel
  xs := by decide +kernel
  off := off24_eval
  pos := by decide
  mul8 := by decide

theorem entryC48_ok : entryC48.Ok where
  sym := by decide +kernel
  wE := wE48
  wE0 := by decide +kernel
  edge := by decide +kernel
  cov := by decide +kernel
  e1 := by decide +kernel
  e2 := by decide +kernel
  wS := wS48
  exit := by decide +kernel
  x1 := by decide +kernel
  xl := by decide +kernel
  xs := by decide +kernel
  off := off48_eval
  pos := by decide
  mul8 := by decide

variable [Host] {k : Nat} {rt : Runtime} {S : Nat}

/-- **`push_mut::<isa::RHint>` meets `PushMutSpec`** (40 bytes). -/
theorem rhintPushMut_spec (hp : Placed ProverX64V3Clmul.Isa.IsaRHintPushMut.code k) (hS : 32 ≤ S) :
    PushMutSpec ProverX64V3Clmul.Isa.IsaRHintPushMut.entryLabel 40 rt S :=
  push_mut_gen (c := rhintC) rhintC_ok hp hS

/-- **`push_mut::<Vec<F192>>` meets `PushMutSpec`** (24 bytes). -/
theorem f192VecPushMut_spec (hp : Placed ProverX64V3Clmul.Field.Gf264x3F192PushMut.code k)
    (hS : 32 ≤ S) : PushMutSpec ProverX64V3Clmul.Field.Gf264x3F192PushMut.entryLabel 24 rt S :=
  push_mut_gen (c := f192VecC) f192VecC_ok hp hS

/-- **`push_mut::<(String, Vec<Vec<F192>>)>` meets `PushMutSpec`** (48 bytes). -/
theorem entryPushMut_spec (hp : Placed ProverX64V3Clmul.Field.Gf264x3F192PushMut2.code k)
    (hS : 32 ≤ S) : PushMutSpec ProverX64V3Clmul.Field.Gf264x3F192PushMut2.entryLabel 48 rt S :=
  push_mut_gen (c := entryC48) entryC48_ok hp hS

end


#guard_axioms rhintPushMut_spec
#guard_axioms f192VecPushMut_spec
#guard_axioms entryPushMut_spec

end ProverX64V3Clmul.Shim.Start.PushMut
