module

public import X86.Cfg.SpecWProgram7
public import X86.Cfg.SpecWMessageSpec
public import X86.Cfg.SpecWKeccakOutputsD
public import X86.Cfg.SpecWMapSumsB
public import X86.Cfg.SpecWNC3Spec
public import X86.Cfg.SpecWNC3BodyKit

/-!
# Pool tasks, every step's writes confined (continued)

`constraints::message_joined`'s pool task (`New_call_14`); `tables::keccak_outputs`' (`New_call_9`); `transpose_bytes`
and `kernels::map_sums`; `product::polynomial`'s (`New_call_3`) item loop, given its fold's body confined.
-/

namespace X86.Pilot.ProgramW

open X86.Pilot

@[expose] public section

/-- **`constraints::message_joined`'s pool task** (`New_call_14`), every step's writes confined to the outputs of the
range and the stack below the return address; `block`'s, `memset`'s, `partial::<F128>`'s, `mul_unreduced`'s and
`reduce`'s confined contracts discharged. -/
theorem messageTaskW [XHostV] (h : Host.prog = X86.Code.prog) :
    SpecW (Host.addrOf X86.Code.F.New_call_9c1f59df.offset) MessageModel.Pre MessageModel.Wt MessageModel.Post :=
  MessageSpec.specW (X86.Code.F.New_call_9c1f59df.placed h)
    (SpecW.at_entry (X86.Code.F.Stable_parallel_block_433b8b13.placed h) X86.Code.F.Stable_parallel_block_433b8b13.entry_at (blockW h))
    (memsetW h)
    (SpecW.at_entry (X86.Code.F.Multilinear_partial_5e18b88d.placed h) X86.Code.F.Multilinear_partial_5e18b88d.entry_at
      (partialF128W h))
    (SpecW.at_entry (X86.Code.F.Mul_unreduced_f67eb49f.placed h) X86.Code.F.Mul_unreduced_f67eb49f.entry_at (mulUnreducedW h))
    (SpecW.at_entry (X86.Code.F.Reduce_52eedc55.placed h) X86.Code.F.Reduce_52eedc55.entry_at (accReduceW h))

theorem messageTaskG [XHostV] (h : Host.prog = X86.Code.prog) :
    Conc.SpecG Conc.Oracle1.none (Host.addrOf X86.Code.F.New_call_9c1f59df.offset) MessageModel.Pre MessageModel.Wt
      MessageModel.Post :=
  (messageTaskW h).specG

/-- **`tables::keccak_outputs`' pool task** (`New_call_9`), every step's writes confined to the states and the stack
below the return address; `memset`'s, `lanes::permute::<Avx2>`'s and `keccak256::keccak_f`'s confined contracts
discharged. -/
theorem keccakOutputsTaskW [XHostV] (h : Host.prog = X86.Code.prog) :
    SpecW (Host.addrOf X86.Code.F.New_call_b9e235f4.offset) KeccakOutputs.Pre KeccakOutputs.Wt KeccakOutputs.Post :=
  KeccakOutputs.specW (X86.Code.F.New_call_b9e235f4.placed h) (memsetW h)
    (SpecW.at_entry (X86.Code.F.Lanes_permute_a37c7c33.placed h) X86.Code.F.Lanes_permute_a37c7c33.entry_at (permuteAvx2W h))
    (SpecW.at_entry (X86.Code.F.Keccak256_keccak_f_eceb2b89.placed h) X86.Code.F.Keccak256_keccak_f_eceb2b89.entry_at (keccakFW h))

theorem keccakOutputsTaskG [XHostV] (h : Host.prog = X86.Code.prog) :
    Conc.SpecG Conc.Oracle1.none (Host.addrOf X86.Code.F.New_call_b9e235f4.offset) KeccakOutputs.Pre KeccakOutputs.Wt
      KeccakOutputs.Post :=
  (keccakOutputsTaskW h).specG

/-- `transpose_bytes`, confined to the output and its stack, `memcpy`'s confined contract discharged. -/
theorem transposeBytesW [XHostV] (h : Host.prog = X86.Code.prog) :
    SpecW (Host.addrOf X86.Code.F.X86_transpose_bytes_83be3869.offset) TransposeBytes.Pre TransposeBytes.Wt
      TransposeBytes.Post :=
  TransposeBytes.specW (X86.Code.F.X86_transpose_bytes_83be3869.placed h) (memcpyW h)

/-- `kernels::map_sums`, confined to its frame and the output, `memset`'s and `transpose_bytes`' confined contracts
discharged. -/
theorem mapSumsW [XHostV] (h : Host.prog = X86.Code.prog) :
    SpecW (Host.addrOf X86.Code.F.Kernels_map_sums_ea3dd269.offset) MapSums.Pre MapSums.Wt MapSums.Post :=
  MapSums.specW (X86.Code.F.Kernels_map_sums_ea3dd269.placed h) (memsetW h)
    (SpecW.at_entry (X86.Code.F.X86_transpose_bytes_83be3869.placed h) X86.Code.F.X86_transpose_bytes_83be3869.entry_at
      (transposeBytesW h))

/-- **`product::polynomial`'s pool task** (`New_call_3`), every step's writes, the allocator's included, confined to
the range's slots, its stack, the registry and the bytes not data memory at the entry, given its fold's body confined
(`NC3Model.BodyOkW`); `posix_memalign`'s, `memset`'s and `block`'s confined contracts discharged, libc's allocator
succeeding. -/
theorem polynomialTaskWX [AllocModel] [XHostV] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) {c : NC3Model.Cf}
    {BP : MachineData → Prop} (hbody : NC3Model.BodyOkW X86.Code.F.New_call_b312df2e.offset c BP) :
    SpecWX Alloc.Reg (Host.addrOf X86.Code.F.New_call_b312df2e.offset) (fun m => NC3Model.Pre m ∧ BP m) NC3Model.Wt
      (NC3Model.Post c) :=
  NC3Spec.specW (X86.Code.F.New_call_b312df2e.placed h) hbody hlibc.posixMemalignWX (memsetW h).toX
    (SpecW.at_entry (X86.Code.F.Stable_parallel_block_433b8b13.placed h) X86.Code.F.Stable_parallel_block_433b8b13.entry_at
      (blockW h)).toX

end

end X86.Pilot.ProgramW
