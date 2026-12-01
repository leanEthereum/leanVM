module

public import X86.Cfg.SpecWProgram7
public import X86.Cfg.SpecWNC10Kit
public import X86.Cfg.SpecWKit
public import X86.Pilot.NC10Program
public import X86.Cfg.SpecWNC10RowD
public import X86.Cfg.SpecWFromElemF128
public import X86.Cfg.SpecWEndRun
public import X86.Cfg.SpecWFieldDot

/-!
# Callees of allocating pool tasks, every step's writes confined

`F64::inv`; `spec_extend_with` for `F64` with room for its elements (no growth); `vec![F64::ZERO; n]` over the
machine's step with libc's allocator; `end_run`, `field::dot`, `vec![F128::ZERO; n]` with the registry (its
`spec_extend_with` without growth).
-/

namespace X86.Pilot.ProgramW

open X86.Pilot X86.Pilot.NC10Model X86.Pilot.NC10StageModel X86.Pilot.NC10RowModel X86.Pilot.NC10RowSteps
open X86.Pilot.NC10RowFin X86.Pilot.NC10RowPre X86.Pilot.NC10RowCuts X86.Pilot.NC10RowTab

@[expose] public section

/-- `F64::inv`, confined to its red zone. -/
theorem f64InvW [XHostV] (h : Host.prog = X86.Code.prog) :
    SpecW (Host.addrOf X86.Code.F.Inv_3a9d846e.offset) F64Inv.Pre F64Inv.Wt F64Inv.Post :=
  F64Inv.specW (X86.Code.F.Inv_3a9d846e.placed h)

/-- `<Vec<F64> as SpecExtendWith<F64>>::spec_extend_with` with room for the `n` elements, confined to its window, the
header, the old buffer and the bytes not data memory at the entry. -/
theorem specExtendWith2NG [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) :
    SpecWX Alloc.Reg (Host.addrOf X86.Code.F.Spec_extend_with_e5b0e19e.offset) SpecExtendWith2.PreN SpecExtendWith2.Wt
      SpecExtendWith2.Post :=
  SpecExtendWith2.specNG (X86.Code.F.Spec_extend_with_e5b0e19e.placed h)

/-- `vec![F64::ZERO; n]`, confined to `out`, its stack and the bytes not data memory at the entry (its buffer),
`__rust_alloc`'s and `spec_extend_with`'s confined contracts discharged. -/
theorem fromElemF64WX [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    SpecWX Alloc.Reg (Host.addrOf X86.Code.F.From_elem_3d89b9f5.offset) FromElemF64.Pre FromElemF64.Wt FromElemF64.Post :=
  FromElemF64.specW (X86.Code.F.From_elem_3d89b9f5.placed h)
    (SpecWX.at_entry (X86.Code.F.Rustc_rust_alloc_f38707ec.placed h) X86.Code.F.Rustc_rust_alloc_f38707ec.entry_at (rustAllocWX h hlibc))
    (SpecWX.at_entry (X86.Code.F.Spec_extend_with_e5b0e19e.placed h) X86.Code.F.Spec_extend_with_e5b0e19e.entry_at
      (specExtendWith2NG h))

/-- `end_run`, confined to the runs and its stack, `mul_unreduced`'s confined contract discharged. -/
theorem endRunW [XHostV] (h : Host.prog = X86.Code.prog) :
    SpecW (Host.addrOf X86.Code.F.End_run_6e55a72e.offset) EndRun.Pre EndRun.Wt EndRun.Post :=
  EndRun.specW (X86.Code.F.End_run_6e55a72e.placed h)
    (SpecW.at_entry (X86.Code.F.Mul_unreduced_f67eb49f.placed h) X86.Code.F.Mul_unreduced_f67eb49f.entry_at (mulUnreducedW h))

/-- `field::dot`, confined to its stack, `mul_unreduced`'s and `field::mul`'s confined contracts discharged. -/
theorem fieldDotW [XHostV] (h : Host.prog = X86.Code.prog) :
    SpecW (Host.addrOf X86.Code.F.Field_dot_132b9ce2.offset) FieldDot.Pre FieldDot.Wt FieldDot.Post :=
  FieldDot.specW (X86.Code.F.Field_dot_132b9ce2.placed h)
    (SpecW.at_entry (X86.Code.F.Mul_unreduced_f67eb49f.placed h) X86.Code.F.Mul_unreduced_f67eb49f.entry_at (mulUnreducedW h))
    (SpecW.at_entry (X86.Code.F.Field_mul_34eb0621.placed h) X86.Code.F.Field_mul_34eb0621.entry_at (fieldMulW h))

/-- `<Vec<F128> as SpecExtendWith<F128>>::spec_extend_with` with room for the `n` elements, the registry kept for
`n = 0`, confined to its window, the header, the old buffer and the bytes not data memory at the entry. -/
theorem specExtendWithNGLv [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) :
    SpecWX Alloc.Reg (Host.addrOf X86.Code.F.Spec_extend_with_c4986e68.offset) SpecExtendWith.PreN SpecExtendWith.Wt
      SpecExtendWith.PostLv :=
  SpecExtendWith.specNGLv (X86.Code.F.Spec_extend_with_c4986e68.placed h)

/-- `vec![F128::ZERO; n]` with the registry kept but the new buffer's, confined to `out`, its stack and the bytes
not data memory at the entry, `__rust_alloc`'s and `spec_extend_with`'s confined contracts discharged. -/
theorem fromElemF128LvWX [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    SpecWX Alloc.Reg (Host.addrOf X86.Code.F.From_elem_7ea7f35c.offset) FromElemF128.Pre FromElemF128.Wt
      FromElemF128.PostLv :=
  FromElemF128.specLvW (X86.Code.F.From_elem_7ea7f35c.placed h)
    (SpecWX.at_entry (X86.Code.F.Rustc_rust_alloc_f38707ec.placed h) X86.Code.F.Rustc_rust_alloc_f38707ec.entry_at (rustAllocWX h hlibc))
    (SpecWX.at_entry (X86.Code.F.Spec_extend_with_c4986e68.placed h) X86.Code.F.Spec_extend_with_c4986e68.entry_at
      (specExtendWithNGLv h))

end

end X86.Pilot.ProgramW
