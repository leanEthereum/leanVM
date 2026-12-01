module

public import X86.Cfg.SpecWProgram5
public import X86.Cfg.SpecWNC39Spec
public import X86.Cfg.SpecWTail
public import X86.Cfg.SpecWPermute
public import X86.Cfg.SpecWTranspose64
public import X86.Cfg.SpecWLanesOfCells
public import X86.Cfg.SpecWKeccakInputs
public import X86.Cfg.SpecWNC5Spec
public import X86.Code.F.New_call_08289a04

/-!
# More pool tasks and callees, every step's writes confined; the first allocating task

`lanes::permute::<u64>` and `keccak_f` (its tail jump), `transpose64`, `lanes_of_cells`, the pool tasks of the keccak
inputs (`New_call_19`) and of `open::slices` (`New_call_5`); and `eq_sums`' fold block
task (`New_call_39`), which calls `malloc`, over the machine's step with libc's allocator (`SpecWX Alloc.Reg`).
-/

namespace X86.Pilot.ProgramW

open X86.Pilot

@[expose] public section

/-- `keccak256::lanes::permute::<u64>`, confined to the lanes and its stack. -/
theorem permuteW [XHostV] (h : Host.prog = X86.Code.prog) :
    SpecW (Host.addrOf X86.Code.F.Lanes_permute_d8b14267.offset) Permute.Pre Permute.Wt Permute.Post :=
  Permute.specW (X86.Code.F.Lanes_permute_d8b14267.placed h)

/-- `keccak256::keccak_f`, a tail jump to `lanes::permute::<u64>`, confined as it. -/
theorem keccakFW [XHostV] (h : Host.prog = X86.Code.prog) :
    SpecW (Host.addrOf X86.Code.F.Keccak256_keccak_f_eceb2b89.offset) Permute.Pre Permute.Wt Permute.Post := by
  have hperm := permuteW h
  rw [← Nat.add_zero X86.Code.F.Lanes_permute_d8b14267.offset,
    ← (X86.Code.F.Lanes_permute_d8b14267.placed h).label X86.Code.F.Lanes_permute_d8b14267.entry_at] at hperm
  have hk := (X86.Code.F.Keccak256_keccak_f_eceb2b89.placed h).1
  rw [show X86.Code.F.Keccak256_keccak_f_eceb2b89.code = (.label X86.Code.F.Keccak256_keccak_f_eceb2b89.sym : Directive) ::
    Sym.jmpD "_RINvNtCsdMKr2rK1sPb_9keccak2565lanes7permuteyEB4_" :: [] from rfl] at hk
  exact Sym.SpecW.of_tail hk hperm

/-- `keccak_gkr::witness::transpose64`, confined to the rows and 96 bytes below RSP. -/
theorem transpose64W [XHostV] (h : Host.prog = X86.Code.prog) :
    SpecW (Host.addrOf X86.Code.F.Witness_transpose64_595313c2.offset) Transpose64.Pre Transpose64.Wt Transpose64.Post :=
  Transpose64.specW (X86.Code.F.Witness_transpose64_595313c2.placed h)

/-- `keccak::lanes_of_cells`, confined to its output. -/
theorem lanesOfCellsW [XHostV] (h : Host.prog = X86.Code.prog) :
    SpecW (Host.addrOf X86.Code.F.Keccak_lanes_of_cells_4e45055c.offset) LanesOfCells.Pre LanesOfCells.Wt
      LanesOfCells.Post :=
  LanesOfCells.specW (X86.Code.F.Keccak_lanes_of_cells_4e45055c.placed h)

/-- **The keccak inputs' pool task** (`New_call_19`), confined to the range's slots and its frame, `memcpy`'s and
`lanes_of_cells`' confined contracts discharged. -/
theorem keccakInputsTaskW [XHostV] (h : Host.prog = X86.Code.prog) :
    SpecW (Host.addrOf X86.Code.F.New_call_8c44fde2.offset) KeccakInputsTask.Pre KeccakInputsTask.Wt
      KeccakInputsTask.Post :=
  KeccakInputsTask.specW (X86.Code.F.New_call_8c44fde2.placed h) (memcpyW h)
    (SpecW.at_entry (X86.Code.F.Keccak_lanes_of_cells_4e45055c.placed h) X86.Code.F.Keccak_lanes_of_cells_4e45055c.entry_at
      (lanesOfCellsW h))

theorem keccakInputsTaskG [XHostV] (h : Host.prog = X86.Code.prog) :
    Conc.SpecG Conc.Oracle1.none (Host.addrOf X86.Code.F.New_call_8c44fde2.offset) KeccakInputsTask.Pre
      KeccakInputsTask.Wt KeccakInputsTask.Post :=
  (keccakInputsTaskW h).specG

/-- **`open::slices`' pool task** (`New_call_5`), confined to the range's output and its stack, `memcpy`'s and
`transpose64`'s confined contracts discharged. -/
theorem slicesTaskW [XHostV] (h : Host.prog = X86.Code.prog) :
    SpecW (Host.addrOf X86.Code.F.New_call_a0181791.offset) NC5Model.Pre NC5Model.Wt NC5Model.Post :=
  NC5Model.specW (X86.Code.F.New_call_a0181791.placed h)
    ⟨memcpyW h, SpecW.at_entry (X86.Code.F.Witness_transpose64_595313c2.placed h) X86.Code.F.Witness_transpose64_595313c2.entry_at
      (transpose64W h)⟩

theorem slicesTaskG [XHostV] (h : Host.prog = X86.Code.prog) :
    Conc.SpecG Conc.Oracle1.none (Host.addrOf X86.Code.F.New_call_a0181791.offset) NC5Model.Pre NC5Model.Wt NC5Model.Post :=
  (slicesTaskW h).specG

/-- **`eq_sums`' fold block pool task** (`New_call_39`), every step's writes, `malloc`'s included, confined to the
outputs of the range, its stack, the allocator's registry and the bytes not data memory at the entry; its callees'
confined contracts discharged, libc's allocator succeeding. -/
theorem eqSumsTaskWX [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    SpecWX Alloc.Reg (Host.addrOf X86.Code.F.New_call_08289a04.offset) NC39Model.Pre NC39Iface.Wt NC39Model.Post :=
  NC39.specWX (X86.Code.F.New_call_08289a04.placed h) hlibc.mallocWX (memsetW h).toX
    (SpecW.at_entry (X86.Code.F.Stable_parallel_block_433b8b13.placed h) X86.Code.F.Stable_parallel_block_433b8b13.entry_at
      (blockW h)).toX
    (SpecW.at_entry (X86.Code.F.Field_mul_34eb0621.placed h) X86.Code.F.Field_mul_34eb0621.entry_at (fieldMulW h)).toX

/-- `eq_sums`' fold block pool task's frame: at the return, memory as at the entry outside its window, the registry
and the bytes not data memory at the entry. -/
theorem eqSumsTaskFrame [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    SpecWX Alloc.Reg (Host.addrOf X86.Code.F.New_call_08289a04.offset) NC39Model.Pre NC39Iface.Wt fun m m' =>
      NC39Model.Post m m' ∧
        SameOutside m.dmem m'.dmem (fun p => NC39Iface.Wt m p ∨ Alloc.Reg p ∨ m.dmem.get? p = none) :=
  (eqSumsTaskWX h hlibc).frame

end

end X86.Pilot.ProgramW
