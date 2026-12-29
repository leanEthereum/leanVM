module

public import Bridge.Elf.X64.Basic
public import Bridge.ProverX64V3Clmul.Code.Isa.RawVecInnerFinishGrow
public import Bridge.ProverX64V3Clmul.Code.Runtime.FmtPad
public import Bridge.ProverX64V3Clmul.Code.Runtime.FmtPadIntegral
public import Bridge.ProverX64V3Clmul.Code.Runtime.FmtStrCore
public import Bridge.ProverX64V3Clmul.Code.Runtime.FmtStrVerifier
public import Bridge.ProverX64V3Clmul.Code.Runtime.FmtString
public import Bridge.ProverX64V3Clmul.Code.Runtime.FmtU32
public import Bridge.ProverX64V3Clmul.Code.Runtime.FmtUsize
public import Bridge.ProverX64V3Clmul.Code.Runtime.FmtWrite
public import Bridge.ProverX64V3Clmul.Code.Runtime.FmtWritePrefix
public import Bridge.ProverX64V3Clmul.Code.Runtime.FormatInner
public import Bridge.ProverX64V3Clmul.Code.Runtime.ReserveAlloc
public import Bridge.ProverX64V3Clmul.Code.Runtime.StringWriteStr

/-!
# The code of `format!` in the program

`FmtPlaced`: the thirteen functions that `format_inner` runs are placed, a part of the image's placement
(`AllPlaced`).
-/

namespace ProverAsm.Runtime.X64.Fmt

open NativeRustcX64

@[expose] public section

/-- **The code of `format!`** is in the program. -/
structure FmtPlaced [Host] : Prop where
  inner : ∃ k, NativeRustcX64.Placed ProverX64V3Clmul.Runtime.FormatInner.code k
  write : ∃ k, NativeRustcX64.Placed ProverX64V3Clmul.Runtime.FmtWrite.code k
  writeStr : ∃ k, NativeRustcX64.Placed ProverX64V3Clmul.Runtime.StringWriteStr.code k
  reserve : ∃ k, NativeRustcX64.Placed ProverX64V3Clmul.Runtime.ReserveAlloc.code k
  grow : ∃ k, NativeRustcX64.Placed ProverX64V3Clmul.Isa.RawVecInnerFinishGrow.code k
  pad : ∃ k, NativeRustcX64.Placed ProverX64V3Clmul.Runtime.FmtPad.code k
  padIntegral : ∃ k, NativeRustcX64.Placed ProverX64V3Clmul.Runtime.FmtPadIntegral.code k
  writePrefix : ∃ k, NativeRustcX64.Placed ProverX64V3Clmul.Runtime.FmtWritePrefix.code k
  strVerifier : ∃ k, NativeRustcX64.Placed ProverX64V3Clmul.Runtime.FmtStrVerifier.code k
  strCore : ∃ k, NativeRustcX64.Placed ProverX64V3Clmul.Runtime.FmtStrCore.code k
  string : ∃ k, NativeRustcX64.Placed ProverX64V3Clmul.Runtime.FmtString.code k
  usize : ∃ k, NativeRustcX64.Placed ProverX64V3Clmul.Runtime.FmtUsize.code k
  u32 : ∃ k, NativeRustcX64.Placed ProverX64V3Clmul.Runtime.FmtU32.code k

end

end ProverAsm.Runtime.X64.Fmt
