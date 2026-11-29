module

public import X86.Pilot.FieldAxpy
public import X86.Pilot.PolyEval
public import X86.Pilot.MulBaseUnreduced
public import X86.Pilot.KeccakF
public import X86.Pilot.Memset
public import X86.Pilot.Permute
public import X86.Pilot.PermuteAvx2
public import X86.Pilot.KeccakOutputs
public import X86.Pilot.FirstNonceSpec
public import X86.Pilot.Block
public import X86.Pilot.Twiddle
public import X86.Pilot.GkrKnown
public import X86.Pilot.HashScalars
public import X86.Pilot.Along
public import X86.Pilot.WhirRow
public import X86.Pilot.MemCell
public import X86.Pilot.PathRange
public import X86.Pilot.Filled
public import X86.Pilot.Filled16
public import X86.Pilot.Filled16b
public import X86.Pilot.Filled32
public import X86.Pilot.WhirRow8
public import X86.Pilot.XiFormBase
public import X86.Pilot.ReaderFill
public import X86.Pilot.LanesOfCells
public import X86.Pilot.LayerState
public import X86.Pilot.Partial
public import X86.Pilot.Partial16
public import X86.Pilot.Sample
public import X86.Pilot.HintName
public import X86.Pilot.ReduceMap
public import X86.Pilot.SpongeNew
public import X86.Pilot.Duplex
public import X86.Pilot.Finalize
public import X86.Pilot.HashFromState
public import X86.Pilot.KeccakHash
public import X86.Pilot.SpongeSample
public import X86.Pilot.SpongeAbsorb
public import X86.Pilot.GrindCheck
public import X86.Pilot.LayerRead
public import X86.Pilot.FoldedCount
public import X86.Pilot.LanesCount
public import X86.Pilot.WordMapSlot
public import X86.Pilot.FillCounts
public import X86.Pilot.WotsCodeword
public import X86.Pilot.XmulXAt
public import X86.Pilot.WordMapGet
public import X86.Pilot.SkipSamples
public import X86.Pilot.NextScalar
public import X86.Pilot.FsAbsorb
public import X86.Pilot.HasherUpdate
public import X86.Pilot.Memmove
public import X86.Pilot.CommitStatesTask
public import X86.Pilot.F64Inv
public import X86.Pilot.SkipScalars
public import X86.Pilot.MerklePaths
public import X86.Pilot.HashTh
public import X86.Pilot.HashHasher
public import X86.Pilot.ClmulLow
public import X86.Pilot.NttButterfly
public import X86.Pilot.GrindTask
public import X86.Pilot.AccReduce
public import X86.Pilot.MulUnreduced
public import X86.Pilot.XmssTh
public import X86.Pilot.WotsMessageDigest
public import X86.Pilot.F128Inv
public import X86.Pilot.DaDigest
public import X86.Pilot.LayerMulAdd
public import X86.Pilot.Transpose64
public import X86.Pilot.EndRun
public import X86.Pilot.GPow
public import X86.Pilot.XmulXAtF128
public import X86.Pilot.FieldMap
public import X86.Pilot.WrittenTask
public import X86.Pilot.DotRowsTask
public import X86.Pilot.FoldStateTask
public import X86.Pilot.FieldDot
public import X86.Pilot.MbuFrame
public import X86.Pilot.KeccakInputsTask
public import X86.Pilot.SplitEqLanes
public import X86.Pilot.RustAlloc
public import X86.Pilot.LanesDrop
public import X86.Pilot.ProductsTask
public import X86.Pilot.PolyEvalFrame
public import X86.Pilot.AllocZeroed
public import X86.Pilot.CellsTask
public import X86.Code.F.Field_g_pow
public import X86.Pilot.Realloc
public import X86.Pilot.DropVec2
public import X86.Pilot.DropFields
public import X86.Pilot.InduceBasisSpec
public import X86.Pilot.PairSpec
public import X86.Pilot.ExpandSpec
public import X86.Pilot.GPowersTask
public import X86.Pilot.ToVec
public import X86.Pilot.ClaimCells
public import X86.Pilot.ExecFault
public import X86.Pilot.FromElemU8
public import X86.Pilot.FromElemU64
public import X86.Pilot.VecClone
public import X86.Pilot.TransposeBytes
public import X86.Pilot.EmbedRun
public import X86.Pilot.WordAt
public import X86.Pilot.ListSplit
public import X86.Pilot.GkrMsgSpec
public import X86.Pilot.TransformCache
public import X86.Pilot.RustAllocNN
public import X86.Pilot.AllocZeroedNN
public import X86.Pilot.FromElemUsize
public import X86.Pilot.FromElemB32
public import X86.Pilot.FromElemZ
public import X86.Pilot.FieldPowers
public import X86.Pilot.ExecErrorNew
public import X86.Pilot.LiftSpec
public import X86.Pilot.KWordAt
public import X86.Pilot.Unpack
public import X86.Pilot.NC33Spec
public import X86.Pilot.LeavesSpec
public import X86.Pilot.MessageSpec
public import X86.Pilot.ClaimLists
public import X86.Pilot.Concat
public import X86.Pilot.LeafCoord
public import X86.Pilot.HashMany
public import X86.Pilot.NC28Spec
public import X86.Pilot.Coord
public import X86.Pilot.NC5Spec
public import X86.Pilot.NC13BodyAll
public import X86.Sym.Jump
public import X86.Spec.Kit
public import X86.Code.Placed

/-!
# The pilots' contracts in the program

Each contract holds wherever its function and callees are placed (`Placed`); in the program the binary is (a
`Host` whose program is `X86.Code.prog`), every function is placed where it sits (`X86.Code.F.<Fn>.placed`), so the
contract holds at its function's address with nothing left to assume.
-/

namespace X86.Pilot

@[expose] public section

/-- `field::axpy`'s contract at its address in the program. -/
theorem fieldAxpy [Host] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Field_axpy.offset) FieldAxpy.Pre FieldAxpy.Post :=
  FieldAxpy.spec (X86.Code.F.Field_axpy.placed h) (X86.Code.F.Field_mul.placed h)

/-- `field::mul`'s contract at its address in the program. -/
theorem fieldMul [Host] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Field_mul.offset) FieldMul.Pre FieldMul.Post :=
  FieldMul.spec (X86.Code.F.Field_mul.placed h)

/-- `multilinear::poly_eval`'s contract at its address in the program. -/
theorem polyEval [Host] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Multilinear_poly_eval.offset) PolyEval.Pre PolyEval.Post :=
  PolyEval.spec (X86.Code.F.Multilinear_poly_eval.placed h)

/-- `mul_base_unreduced`'s contract at its address in the program. -/
theorem mulBaseUnreduced [Host] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Mul_base_unreduced.offset) MulBaseUnreduced.Pre MulBaseUnreduced.Post :=
  MulBaseUnreduced.spec (X86.Code.F.Mul_base_unreduced.placed h)

/-- `memcpy`'s contract at its label in the program. -/
theorem memcpy [Host] (h : Host.prog = X86.Code.prog) : Spec (Labels.label "memcpy") Memcpy.Pre Memcpy.Post := by
  have hp := X86.Code.F.Memcpy.placed h
  have hs := Memcpy.spec hp
  rwa [← Nat.add_zero X86.Code.F.Memcpy.offset, ← hp.label X86.Code.F.Memcpy.entry_at] at hs

/-- `memset`'s contract at its label in the program. -/
theorem memset [Host] (h : Host.prog = X86.Code.prog) : Spec (Labels.label "memset") Memset.Pre Memset.Post := by
  have hp := X86.Code.F.Memset.placed h
  have hs := Memset.spec hp
  rwa [← Nat.add_zero X86.Code.F.Memset.offset, ← hp.label X86.Code.F.Memset.entry_at] at hs

/-- `verifier::hash::keccak_f`'s contract at its address in the program. -/
theorem keccakF [Host] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Hash_keccak_f.offset) KeccakF.Pre KeccakF.Post :=
  KeccakF.spec (X86.Code.F.Hash_keccak_f.placed h) (memcpy h)

/-- `keccak256::lanes::permute::<u64>`'s contract at its address in the program: the prover's Keccak-f[1600]. -/
theorem permute [Host] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Lanes_permute.offset) Permute.Pre Permute.Post :=
  Permute.spec (X86.Code.F.Lanes_permute.placed h)

/-- `keccak256::lanes::permute::<Avx2>`'s contract at its address in the program: four Keccak-f[1600] at once. -/
theorem permuteAvx2 [Host] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Lanes_permute_2.offset) PermuteAvx2.Pre PermuteAvx2.Post :=
  PermuteAvx2.spec (X86.Code.F.Lanes_permute_2.placed h)

/-- `keccak256::keccak_f`, a tail jump to `lanes::permute::<u64>`: its contract at its address in the program. -/
theorem keccak256KeccakF [Host] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Keccak256_keccak_f.offset) Permute.Pre Permute.Post := by
  have hpp := X86.Code.F.Lanes_permute.placed h
  have hperm := permute h
  rw [← Nat.add_zero X86.Code.F.Lanes_permute.offset, ← hpp.label X86.Code.F.Lanes_permute.entry_at] at hperm
  have hk := (X86.Code.F.Keccak256_keccak_f.placed h).1
  rw [show X86.Code.F.Keccak256_keccak_f.code = (.label X86.Code.F.Keccak256_keccak_f.sym : Directive) ::
    Sym.jmpD "_RINvNtCs2PBT4gprX9H_9keccak2565lanes7permuteyEB4_" :: [] from rfl] at hk
  exact Sym.Spec.of_tail hk hperm

/-- The pool task of `lean_vm_core::tables::keccak_outputs`: its contract at its address in the program, its callees'
contracts (`memset`, `lanes::permute::<Avx2>`, `keccak256::keccak_f`) discharged. -/
theorem keccakOutputsTask [Host] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.New_call_9.offset) KeccakOutputs.Pre KeccakOutputs.Post := by
  have hpa := Spec.at_entry (X86.Code.F.Lanes_permute_2.placed h) X86.Code.F.Lanes_permute_2.entry_at (permuteAvx2 h)
  have hkf := Spec.at_entry (X86.Code.F.Keccak256_keccak_f.placed h) X86.Code.F.Keccak256_keccak_f.entry_at
    (keccak256KeccakF h)
  exact KeccakOutputs.spec (X86.Code.F.New_call_9.placed h) (memset h) hpa hkf

/-- `stable_parallel::block`, a block's range of indices: its contract at its address in the program. -/
theorem block [Host] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Stable_parallel_block.offset) Block.Pre Block.Post :=
  Block.spec (X86.Code.F.Stable_parallel_block.placed h)

/-- `AdditiveNttF64::twiddle`, an NTT twiddle: its contract at its address in the program. -/
theorem twiddle [Host] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Twiddle.offset) Twiddle.Pre Twiddle.Post :=
  Twiddle.spec (X86.Code.F.Twiddle.placed h)

/-- `lean_vm_core::gkr::known`, a binary search: its contract at its address in the program. -/
theorem gkrKnown [Host] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Gkr_known.offset) GkrKnown.Pre GkrKnown.Post :=
  GkrKnown.spec (X86.Code.F.Gkr_known.placed h)

/-- `merkle::hash_to_scalars::<F128>`, a digest as two scalars: its contract at its address in the program. -/
theorem hashToScalars [Host] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Merkle_hash_to_scalars.offset) HashScalars.Pre HashScalars.Post :=
  HashScalars.spec (X86.Code.F.Merkle_hash_to_scalars.placed h)

/-- `keccak_gkr::kernels::along`, a Keccak position along its row: its contract at its address in the program. -/
theorem along [Host] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Kernels_along.offset) Along.Pre Along.Post :=
  Along.spec (X86.Code.F.Kernels_along.placed h)

/-- `whir_lanes::row::<F128>`, a row of a lane matrix: its contract at its address in the program. -/
theorem whirRow [Host] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Whir_lanes_row.offset) WhirRow.Pre WhirRow.Post :=
  WhirRow.spec (X86.Code.F.Whir_lanes_row.placed h)

/-- `cpu::execute::Mem::cell`, a cell of the VM's memory: its contract at its address in the program. -/
theorem memCell [Host] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Cell.offset) MemCell.Pre MemCell.Post :=
  MemCell.spec (X86.Code.F.Cell.placed h)

/-- `lean_sphincs::scheme::path_range`, a layer's path among a signature's nodes: its contract at its address in the
program. -/
theorem pathRange [Host] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Scheme_path_range.offset) PathRange.Pre PathRange.Post :=
  PathRange.spec (X86.Code.F.Scheme_path_range.placed h)

/-- The pool task of `stable_parallel::filled::<F64>`: its contract at its address in the program. -/
theorem filledTask [Host] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.New_call_21.offset) Filled.Pre Filled.Post :=
  Filled.spec (X86.Code.F.New_call_21.placed h)

/-- The pool tasks of `stable_parallel::filled::<F128>` (two copies): their contracts at their addresses in the
program. -/
theorem filled16Task [Host] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.New_call_22.offset) Filled16.Pre Filled16.Post :=
  Filled16.spec (X86.Code.F.New_call_22.placed h)

theorem filled16bTask [Host] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.New_call_2.offset) Filled16b.Pre Filled16b.Post :=
  Filled16b.spec (X86.Code.F.New_call_2.placed h)

/-- The pool task of `stable_parallel::filled::<[u8; 32]>`: its contract at its address in the program. -/
theorem filled32Task [Host] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.New_call_34.offset) Filled32.Pre Filled32.Post :=
  Filled32.spec (X86.Code.F.New_call_34.placed h)

/-- `whir_lanes::row::<F64>`, a row of a lane matrix: its contract at its address in the program. -/
theorem whirRow8 [Host] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Whir_lanes_row_2.offset) WhirRow8.Pre WhirRow8.Post :=
  WhirRow8.spec (X86.Code.F.Whir_lanes_row_2.placed h)

/-- `cpu::xi_form_base`, the batch's first bus power: its contract at its address in the program. -/
theorem xiFormBase [Host] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Cpu_xi_form_base.offset) XiFormBase.Pre XiFormBase.Post :=
  XiFormBase.spec (X86.Code.F.Cpu_xi_form_base.placed h)

/-- `isa::bytes::Reader::fill`, little-endian words from a byte reader: its contract at its address in the program. -/
theorem readerFill [Host] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Fill.offset) ReaderFill.Pre ReaderFill.Post :=
  ReaderFill.spec (X86.Code.F.Fill.placed h)

/-- `keccak::lanes_of_cells`, a Keccak state from its VM cells: its contract at its address in the program. -/
theorem lanesOfCells [Host] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Keccak_lanes_of_cells.offset) LanesOfCells.Pre LanesOfCells.Post :=
  LanesOfCells.spec (X86.Code.F.Keccak_lanes_of_cells.placed h)

/-- `keccak_gkr::Layer::state`, a segment's block of a layer: its contract at its address in the program. -/
theorem layerState [Host] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.State.offset) LayerState.Pre LayerState.Post :=
  LayerState.spec (X86.Code.F.State.placed h)

/-- `multilinear::partial::<F64>`, the last vector of a pass: its contract at its address in the program. -/
theorem partialF64 [Host] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Multilinear_partial.offset) Partial.Pre Partial.Post :=
  Partial.spec (X86.Code.F.Multilinear_partial.placed h)

/-- `multilinear::partial::<F128>`, the last vector of a pass: its contract at its address in the program. -/
theorem partialF128 [Host] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Multilinear_partial_2.offset) Partial16.Pre Partial16.Post :=
  Partial16.spec (X86.Code.F.Multilinear_partial_2.placed h)

/-- `keccak256::lanes::first_nonce`, the prover's grinding search: its contract at its address in the program, its
callees' contracts (`memset`, `memcpy`, `lanes::permute::<Avx2>`) discharged. -/
theorem firstNonce [Host] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Lanes_first_nonce.offset) FirstNonce.Pre FirstNonce.Post := by
  have hpa := Spec.at_entry (X86.Code.F.Lanes_permute_2.placed h) X86.Code.F.Lanes_permute_2.entry_at (permuteAvx2 h)
  exact FirstNonce.spec (X86.Code.F.Lanes_first_nonce.placed h) (memset h) (memcpy h) hpa

/-- `ProverState::sample`, the next challenge: its contract at its address in the program, `keccak256::keccak_f`'s
contract discharged. -/
theorem sample [Host] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Sample.offset) Sample.Pre Sample.Post := by
  have hkf := Spec.at_entry (X86.Code.F.Keccak256_keccak_f.placed h) X86.Code.F.Keccak256_keccak_f.entry_at
    (keccak256KeccakF h)
  exact Sample.spec (X86.Code.F.Sample.placed h) hkf

/-- `cpu::execute::hint_name`, a hint's name: its contract at its address in the program. -/
theorem hintName [Host] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Execute_hint_name.offset) HintName.Pre HintName.Post :=
  HintName.spec (X86.Code.F.Execute_hint_name.placed h)

/-- `[u128; 2]::map(gf2_64::reduce)`, two products reduced: its contract at its address in the program. -/
theorem reduceMap [Host] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Try_map_2.offset) ReduceMap.Pre ReduceMap.Post :=
  ReduceMap.spec (X86.Code.F.Try_map_2.placed h)

/-- `verifier::transcript::Sponge::new`, the transcript's first permutation: its contract at its address in the
program, its callees' contracts (`verifier::hash::keccak_f`, `memcpy`) discharged. -/
theorem spongeNew [Host] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.New_5.offset) SpongeNew.Pre SpongeNew.Post := by
  have hkf := Spec.at_entry (X86.Code.F.Hash_keccak_f.placed h) X86.Code.F.Hash_keccak_f.entry_at (keccakF h)
  exact SpongeNew.spec (X86.Code.F.New_5.placed h) hkf (memcpy h)

/-- `verifier::transcript::Sponge::duplex`, the pending scalars absorbed: its contract at its address in the program,
its callees' contracts (`memcpy`, `verifier::hash::keccak_f`) discharged. -/
theorem duplex [Host] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Duplex.offset) Duplex.Pre Duplex.Post := by
  have hkf := Spec.at_entry (X86.Code.F.Hash_keccak_f.placed h) X86.Code.F.Hash_keccak_f.entry_at (keccakF h)
  exact Duplex.spec (X86.Code.F.Duplex.placed h) hkf (memcpy h)

/-- `keccak256::Hasher::finalize`, the digest of the buffered bytes: its contract at its address in the program, its
callees' contracts (`memcpy`, `keccak256::keccak_f`) discharged. -/
theorem finalize [Host] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Finalize.offset) Finalize.Pre Finalize.Post := by
  have hkf := Spec.at_entry (X86.Code.F.Keccak256_keccak_f.placed h) X86.Code.F.Keccak256_keccak_f.entry_at
    (keccak256KeccakF h)
  exact Finalize.spec (X86.Code.F.Finalize.placed h) hkf (memcpy h)

/-- `keccak256::hash_from_state`, Keccak-256 of `data` from a state: its contract at its address in the program, its
callees' contracts (`memcpy`, `keccak256::keccak_f`) discharged. -/
theorem hashFromState [Host] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Keccak256_hash_from_state.offset) HashFromState.Pre HashFromState.Post := by
  have hkf := Spec.at_entry (X86.Code.F.Keccak256_keccak_f.placed h) X86.Code.F.Keccak256_keccak_f.entry_at
    (keccak256KeccakF h)
  exact HashFromState.spec (X86.Code.F.Keccak256_hash_from_state.placed h) hkf (memcpy h)

/-- `verifier::hash::keccak_hash`, Keccak-256 of `data`: its contract at its address in the program, its callees'
contracts (`memcpy`, `verifier::hash::keccak_f`) discharged. -/
theorem keccakHash [Host] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Hash_keccak_hash.offset) KeccakHash.Pre KeccakHash.Post := by
  have hkf := Spec.at_entry (X86.Code.F.Hash_keccak_f.placed h) X86.Code.F.Hash_keccak_f.entry_at (keccakF h)
  exact KeccakHash.spec (X86.Code.F.Hash_keccak_hash.placed h) hkf (memcpy h)

/-- `verifier::transcript::Sponge::sample`, the next challenge: its contract at its address in the program,
`Sponge::duplex`'s contract discharged. -/
theorem spongeSample [Host] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Sample_2.offset) SpongeSample.Pre SpongeSample.Post := by
  have hdx := Spec.at_entry (X86.Code.F.Duplex.placed h) X86.Code.F.Duplex.entry_at (duplex h)
  exact SpongeSample.spec (X86.Code.F.Sample_2.placed h) hdx

/-- `verifier::transcript::Sponge::absorb`, a pending scalar recorded: its contract at its address in the program,
`Sponge::duplex`'s contract discharged. -/
theorem spongeAbsorb [Host] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Absorb_2.offset) SpongeAbsorb.Pre SpongeAbsorb.Post := by
  have hdx := Spec.at_entry (X86.Code.F.Duplex.placed h) X86.Code.F.Duplex.entry_at (duplex h)
  exact SpongeAbsorb.spec (X86.Code.F.Absorb_2.placed h) hdx

/-- `verifier::transcript::Transcript::grind_check`, a grinding nonce checked: its contract at its address in the
program, `Sponge::absorb`'s and `Sponge::duplex`'s contracts discharged. -/
theorem grindCheck [Host] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Grind_check.offset) GrindCheck.Pre GrindCheck.Post := by
  have hab := Spec.at_entry (X86.Code.F.Absorb_2.placed h) X86.Code.F.Absorb_2.entry_at (spongeAbsorb h)
  have hdx := Spec.at_entry (X86.Code.F.Duplex.placed h) X86.Code.F.Duplex.entry_at (duplex h)
  exact GrindCheck.spec (X86.Code.F.Grind_check.placed h) hab hdx

/-- `lean_xmss::LayerSignature::read`, a layer signature decoded from a byte slice: its contract at its address in the
program, `memcpy`'s contract discharged. -/
theorem layerRead [Host] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Read.offset) LayerRead.Pre LayerRead.Post :=
  LayerRead.spec (X86.Code.F.Read.placed h) (memcpy h)

/-- `stable_pcs::whir_lanes::Folded::count`, the number of folded rows: its contract at its address in the program. -/
theorem foldedCount [Host] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Count_2.offset) FoldedCount.Pre FoldedCount.Post :=
  FoldedCount.spec (X86.Code.F.Count_2.placed h)

/-- `stable_pcs::whir_lanes::Lanes::count`: its contract at its address in the program, `Folded::count`'s contract
discharged. -/
theorem lanesCount [Host] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Count.offset) LanesCount.Pre LanesCount.Post := by
  have hfc := Spec.at_entry (X86.Code.F.Count_2.placed h) X86.Code.F.Count_2.entry_at (foldedCount h)
  exact LanesCount.spec (X86.Code.F.Count.placed h) hfc

/-- `stable_lean_vm_core::cpu::hints::WordMap::slot`, linear probing: its contract at its address in the program. -/
theorem wordMapSlot [Host] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Slot.offset) WordMapSlot.Pre WordMapSlot.Post :=
  WordMapSlot.spec (X86.Code.F.Slot.placed h)

/-- The pool task of `stable_lean_vm_core::cpu::layout::build`'s bytecode counters (`parallel::fill`): its contract at
its address in the program. -/
theorem fillCounts [Host] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.New_call_11.offset) FillCounts.Pre FillCounts.Post :=
  FillCounts.spec (X86.Code.F.New_call_11.placed h)

/-- `lean_xmss::wots::codeword`, a digest's codeword digits: its contract at its address in the program. -/
theorem wotsCodeword [Host] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Wots_codeword.offset) WotsCodeword.Pre WotsCodeword.Post :=
  WotsCodeword.spec (X86.Code.F.Wots_codeword.placed h)

/-- `stable_pcs::xmul::x_at::<F64>`, an entry of the additive NTT's twisted product: its contract at its address in the
program. -/
theorem xmulXAt [Host] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Xmul_x_at_2.offset) XmulXAt.Pre XmulXAt.Post :=
  XmulXAt.spec (X86.Code.F.Xmul_x_at_2.placed h)

/-- `stable_lean_vm_core::cpu::hints::WordMap::get`: its contract at its address in the program, `WordMap::slot`'s
contract discharged. -/
theorem wordMapGet [Host] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Get.offset) WordMapGet.Pre WordMapGet.Post := by
  have hs := Spec.at_entry (X86.Code.F.Slot.placed h) X86.Code.F.Slot.entry_at (wordMapSlot h)
  exact WordMapGet.spec (X86.Code.F.Get.placed h) hs

/-- `verifier::transcript::Transcript::skip_samples`: its contract at its address in the program, `Sponge::sample`'s
contract discharged. -/
theorem skipSamples [Host] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Skip_samples.offset) SkipSamples.Pre SkipSamples.Post := by
  have hs := Spec.at_entry (X86.Code.F.Sample_2.placed h) X86.Code.F.Sample_2.entry_at (spongeSample h)
  exact SkipSamples.spec (X86.Code.F.Skip_samples.placed h) hs

/-- `verifier::transcript::Transcript::next_scalar`, a stream scalar read and observed: its contract at its address in
the program, `Sponge::absorb`'s contract discharged. -/
theorem nextScalar [Host] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Next_scalar.offset) NextScalar.Pre NextScalar.Post := by
  have hab := Spec.at_entry (X86.Code.F.Absorb_2.placed h) X86.Code.F.Absorb_2.entry_at (spongeAbsorb h)
  exact NextScalar.spec (X86.Code.F.Next_scalar.placed h) hab

/-- `FiatShamirState::<F128>::absorb`, the prover's transcript recording a scalar: its contract at its address in the
program, `keccak256::keccak_f`'s contract discharged. -/
theorem fsAbsorb [Host] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Absorb.offset) FsAbsorb.Pre FsAbsorb.Post := by
  have hkf := Spec.at_entry (X86.Code.F.Keccak256_keccak_f.placed h) X86.Code.F.Keccak256_keccak_f.entry_at
    (keccak256KeccakF h)
  exact FsAbsorb.spec (X86.Code.F.Absorb.placed h) hkf

/-- `keccak256::Hasher::update`: its contract at its address in the program, `keccak_f`'s and `memcpy`'s contracts
discharged. -/
theorem hasherUpdate [Host] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Update.offset) HasherUpdate.Pre HasherUpdate.Post := by
  have hkf := Spec.at_entry (X86.Code.F.Keccak256_keccak_f.placed h) X86.Code.F.Keccak256_keccak_f.entry_at
    (keccak256KeccakF h)
  exact HasherUpdate.spec (X86.Code.F.Update.placed h) hkf (memcpy h)

/-- `memmove`, the program's own: its contract at its address in the program, `memcpy`'s contract discharged. -/
theorem memmove [Host] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Memmove.offset) Memmove.Pre Memmove.Post :=
  Memmove.spec (X86.Code.F.Memmove.placed h) (memcpy h)

/-- The pool task of `stable_keccak_gkr::witness::commit_states` (`parallel::chunks_mut`): its contract at its address
in the program, `memcpy`'s contract discharged. -/
theorem commitStatesTask [Host] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.New_call_8.offset) CommitStatesTask.Pre CommitStatesTask.Post :=
  CommitStatesTask.spec (X86.Code.F.New_call_8.placed h) (memcpy h)

/-- `stable_primitives::field::gf2_64::F64::inv`, Itoh-Tsujii: its contract at its address in the program. -/
theorem f64Inv [Host] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Inv.offset) F64Inv.Pre F64Inv.Post :=
  F64Inv.spec (X86.Code.F.Inv.placed h)

/-- `verifier::transcript::Transcript::skip_scalars`: its contract at its address in the program, `next_scalar`'s
contract discharged. -/
theorem skipScalars [Host] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Skip_scalars.offset) SkipScalars.Pre SkipScalars.Post := by
  have hns := Spec.at_entry (X86.Code.F.Next_scalar.placed h) X86.Code.F.Next_scalar.entry_at (nextScalar h)
  exact SkipScalars.spec (X86.Code.F.Skip_scalars.placed h) hns

/-- `verifier::transcript::Transcript::merkle_paths`, the next opening's paths with their shapes and positions
checked: its contract at its address in the program. -/
theorem merklePaths [Host] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Merkle_paths.offset) MerklePaths.Pre MerklePaths.Post :=
  MerklePaths.spec (X86.Code.F.Merkle_paths.placed h)

/-- `lean_sphincs::hash::th`, the tweakable hash: its contract at its address in the program, `memset`'s,
`Hasher::update`'s and `Hasher::finalize`'s contracts discharged. -/
theorem hashTh [Host] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Hash_th.offset) HashTh.Pre HashTh.Post := by
  have hup := Spec.at_entry (X86.Code.F.Update.placed h) X86.Code.F.Update.entry_at (hasherUpdate h)
  have hfin := Spec.at_entry (X86.Code.F.Finalize.placed h) X86.Code.F.Finalize.entry_at (finalize h)
  exact HashTh.spec (X86.Code.F.Hash_th.placed h) (memset h) hup hfin

/-- `lean_xmss::hash::hasher`, the prefixed hasher of a parameter and a tweak: its contract at its address in the
program, `memset`'s, `Hasher::update`'s and `memcpy`'s contracts discharged. -/
theorem hashHasher [Host] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Hash_hasher.offset) HashHasher.Pre HashHasher.Post := by
  have hup := Spec.at_entry (X86.Code.F.Update.placed h) X86.Code.F.Update.entry_at (hasherUpdate h)
  exact HashHasher.spec (X86.Code.F.Hash_hasher.placed h) (memset h) hup (memcpy h)

/-- `verifier::field::clmul_low`, the low half of a carry-less product: its contract at its address in the program. -/
theorem clmulLow [Host] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Field_clmul_low.offset) ClmulLow.Pre ClmulLow.Post :=
  ClmulLow.spec (X86.Code.F.Field_clmul_low.placed h)

/-- `stable_pcs::ntt::butterfly`, `forward` over a pair of rows: its contract at its address in the program. -/
theorem nttButterfly [Host] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Ntt_butterfly.offset) NttButterfly.Pre NttButterfly.Post :=
  NttButterfly.spec (X86.Code.F.Ntt_butterfly.placed h)

/-- The pool task of `FiatShamirState::grind_from`'s search (`parallel::find_first`): its contract at its address in
the program, `stable_parallel::block`'s and `keccak256::lanes::first_nonce`'s contracts discharged. -/
theorem grindTask [Host] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.New_call_29.offset) GrindTask.Pre GrindTask.Post := by
  have hb := Spec.at_entry (X86.Code.F.Stable_parallel_block.placed h) X86.Code.F.Stable_parallel_block.entry_at
    (block h)
  have hf := Spec.at_entry (X86.Code.F.Lanes_first_nonce.placed h) X86.Code.F.Lanes_first_nonce.entry_at (firstNonce h)
  exact GrindTask.spec (X86.Code.F.New_call_29.placed h) hb hf

/-- `stable_primitives::field::lanes::x86::Acc8::reduce`: its contract at its address in the program. -/
theorem accReduce [Host] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Reduce.offset) AccReduce.Pre AccReduce.Post :=
  AccReduce.spec (X86.Code.F.Reduce.placed h)

/-- `stable_primitives::field::lanes::x86::F128x8::mul_unreduced`, eight Karatsuba products: its contract at its
address in the program. -/
theorem mulUnreduced [Host] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Mul_unreduced.offset) MulUnreduced.Pre MulUnreduced.Post :=
  MulUnreduced.spec (X86.Code.F.Mul_unreduced.placed h)

/-- `lean_xmss::hash::th`: its contract at its address in the program, `hash::hasher`'s, `Hasher::update`'s and
`Hasher::finalize`'s contracts discharged. -/
theorem xmssTh [Host] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Hash_th_2.offset) XmssTh.Pre XmssTh.Post := by
  have hhs := Spec.at_entry (X86.Code.F.Hash_hasher.placed h) X86.Code.F.Hash_hasher.entry_at (hashHasher h)
  have hup := Spec.at_entry (X86.Code.F.Update.placed h) X86.Code.F.Update.entry_at (hasherUpdate h)
  have hfin := Spec.at_entry (X86.Code.F.Finalize.placed h) X86.Code.F.Finalize.entry_at (finalize h)
  exact XmssTh.spec (X86.Code.F.Hash_th_2.placed h) hhs hup hfin

/-- `lean_xmss::wots::message_digest`: its contract at its address in the program, `hash::hasher`'s,
`Hasher::update`'s and `Hasher::finalize`'s contracts discharged. -/
theorem wotsMessageDigest [Host] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Wots_message_digest.offset) WotsMessageDigest.Pre WotsMessageDigest.Post := by
  have hhs := Spec.at_entry (X86.Code.F.Hash_hasher.placed h) X86.Code.F.Hash_hasher.entry_at (hashHasher h)
  have hup := Spec.at_entry (X86.Code.F.Update.placed h) X86.Code.F.Update.entry_at (hasherUpdate h)
  have hfin := Spec.at_entry (X86.Code.F.Finalize.placed h) X86.Code.F.Finalize.entry_at (finalize h)
  exact WotsMessageDigest.spec (X86.Code.F.Wots_message_digest.placed h) hhs hup hfin

/-- `stable_primitives::field::gf2_64x2::F128::inv`: its contract at its address in the program, `F64::inv`'s contract
discharged. -/
theorem f128Inv [Host] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Inv_2.offset) F128Inv.Pre F128Inv.Post := by
  have hi := Spec.at_entry (X86.Code.F.Inv.placed h) X86.Code.F.Inv.entry_at (f64Inv h)
  exact F128Inv.spec (X86.Code.F.Inv_2.placed h) hi

/-- `verifier::da::digest`, LeanDA's root digest: its contract at its address in the program, `keccak_hash`'s,
`Sponge::new`'s, `memcpy`'s, `Sponge::absorb`'s, `Sponge::duplex`'s and `Sponge::sample`'s contracts discharged. -/
theorem daDigest [Host] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Da_digest.offset) DaDigest.Pre DaDigest.Post := by
  have hkh := Spec.at_entry (X86.Code.F.Hash_keccak_hash.placed h) X86.Code.F.Hash_keccak_hash.entry_at (keccakHash h)
  have hnw := Spec.at_entry (X86.Code.F.New_5.placed h) X86.Code.F.New_5.entry_at (spongeNew h)
  have hab := Spec.at_entry (X86.Code.F.Absorb_2.placed h) X86.Code.F.Absorb_2.entry_at (spongeAbsorb h)
  have hdx := Spec.at_entry (X86.Code.F.Duplex.placed h) X86.Code.F.Duplex.entry_at (duplex h)
  have hsm := Spec.at_entry (X86.Code.F.Sample_2.placed h) X86.Code.F.Sample_2.entry_at (spongeSample h)
  exact DaDigest.spec (X86.Code.F.Da_digest.placed h) hkh hnw (memcpy h) hab hdx hsm

/-- `stable_keccak_gkr::layer::mul_add`, `acc += a * b` over polynomials of `F128`: its contract at its address in
the program. -/
theorem layerMulAdd [Host] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Layer_mul_add.offset) LayerMulAdd.Pre LayerMulAdd.Post :=
  LayerMulAdd.spec (X86.Code.F.Layer_mul_add.placed h)

/-- `stable_keccak_gkr::witness::transpose64`, a 64 by 64 bit matrix transposed in place: its contract at its address
in the program. -/
theorem transpose64 [Host] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Witness_transpose64.offset) Transpose64.Pre Transpose64.Post :=
  Transpose64.spec (X86.Code.F.Witness_transpose64.placed h)

/-- `stable_pcs::stack_open::basis::Projection::end_run`: its contract at its address in the program,
`F128x8::mul_unreduced`'s contract discharged. -/
theorem endRun [Host] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.End_run.offset) EndRun.Pre EndRun.Post := by
  have hm := Spec.at_entry (X86.Code.F.Mul_unreduced.placed h) X86.Code.F.Mul_unreduced.entry_at (mulUnreduced h)
  exact EndRun.spec (X86.Code.F.End_run.placed h) hm

/-- `isa::program::g_pow`, `g^e` from two tables and a product: its contract at its address in the program,
`verifier::field::clmul_low`'s contract discharged. -/
theorem gPow [Host] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Program_g_pow.offset) GPow.Pre GPow.Post := by
  have hc := Spec.at_entry (X86.Code.F.Field_clmul_low.placed h) X86.Code.F.Field_clmul_low.entry_at (clmulLow h)
  exact GPow.spec (X86.Code.F.Program_g_pow.placed h) hc

/-- `stable_pcs::xmul::x_at::<F128>`: its contract at its address in the program, `[u128; 2]::try_map`'s contract
discharged. -/
theorem xmulXAtF128 [Host] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Xmul_x_at.offset) XmulXAtF128.Pre XmulXAtF128.Post := by
  have htm := Spec.at_entry (X86.Code.F.Try_map_2.placed h) X86.Code.F.Try_map_2.entry_at (reduceMap h)
  exact XmulXAtF128.spec (X86.Code.F.Xmul_x_at.placed h) htm

/-- `stable_keccak_gkr::kernels::field_map`, eight images spread into sixteen byte maps: its contract at its address in
the program. -/
theorem kernelsFieldMap [Host] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Kernels_field_map.offset) FieldMap.Pre FieldMap.Post :=
  FieldMap.spec (X86.Code.F.Kernels_field_map.placed h)

/-- The pool task of `stable_pcs::ntt::written` in `AdditiveNttF64::encode` (`map_collect` of 4096-word items): its
contract at its address in the program, `memset`'s and `memcpy`'s contracts discharged. -/
theorem writtenTask [Host] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.New_call_30.offset) WrittenTask.Pre WrittenTask.Post :=
  WrittenTask.spec (X86.Code.F.New_call_30.placed h) (memset h) (memcpy h)

/-- The pool task of `StableProver::dot_rows` (`parallel::map_collect`): its contract at its address in the program,
`[u128; 2]::try_map`'s contract discharged. -/
theorem dotRowsTask [Host] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.New_call_20.offset) DotRowsTask.Pre DotRowsTask.Post := by
  have htm := Spec.at_entry (X86.Code.F.Try_map_2.placed h) X86.Code.F.Try_map_2.entry_at (reduceMap h)
  exact DotRowsTask.spec (X86.Code.F.New_call_20.placed h) htm

/-- The pool task of `stable_lean_vm_core::constraints::fold_state` (`parallel::chunks_mut`): its contract at its
address in the program, `F128x8::mul_unreduced`'s and `Acc8::reduce`'s contracts discharged. -/
theorem foldStateTask [Host] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.New_call_12.offset) FoldStateTask.Pre FoldStateTask.Post := by
  have hm := Spec.at_entry (X86.Code.F.Mul_unreduced.placed h) X86.Code.F.Mul_unreduced.entry_at (mulUnreduced h)
  have hr := Spec.at_entry (X86.Code.F.Reduce.placed h) X86.Code.F.Reduce.entry_at (accReduce h)
  exact FoldStateTask.spec (X86.Code.F.New_call_12.placed h) hm hr

/-- `stable_primitives::field::dot`, `sum_i a[i] b[i]` reduced once: its contract at its address in the program,
`F128x8::mul_unreduced`'s and `field::mul`'s contracts discharged. -/
theorem fieldDot [Host] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Field_dot.offset) FieldDot.Pre FieldDot.Post := by
  have hm := Spec.at_entry (X86.Code.F.Mul_unreduced.placed h) X86.Code.F.Mul_unreduced.entry_at (mulUnreduced h)
  have hf := Spec.at_entry (X86.Code.F.Field_mul.placed h) X86.Code.F.Field_mul.entry_at (fieldMul h)
  exact FieldDot.spec (X86.Code.F.Field_dot.placed h) hm hf

/-- `F128x8::mul_base_unreduced` with its frame and the callee-saved registers, for callers that keep state across it:
its contract at its address in the program. -/
theorem mulBaseUnreducedS [Host] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Mul_base_unreduced.offset) MulBaseUnreduced.Pre MbuFrame.PostS :=
  MbuFrame.spec (X86.Code.F.Mul_base_unreduced.placed h)

/-- The pool task of `stable_lean_vm_core::cpu::layout::build`'s keccak inputs (`map_collect`): its contract at its
address in the program, `memcpy`'s and `lanes_of_cells`' contracts discharged. -/
theorem keccakInputsTask [Host] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.New_call_19.offset) KeccakInputsTask.Pre KeccakInputsTask.Post :=
  KeccakInputsTask.spec (X86.Code.F.New_call_19.placed h) (memcpy h)
    (Spec.at_entry (X86.Code.F.Keccak_lanes_of_cells.placed h) X86.Code.F.Keccak_lanes_of_cells.entry_at
      (lanesOfCells h))

/-- `stable_primitives::multilinear::SplitEq::lanes`, eight `eq` values: its contract at its address in the program,
`partial::<F128>`'s, `F128x8::mul_unreduced`'s and `Acc8::reduce`'s contracts discharged. -/
theorem splitEqLanes [Host] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Lanes.offset) SplitEqLanes.Pre SplitEqLanes.Post :=
  SplitEqLanes.spec (X86.Code.F.Lanes.placed h)
    (Spec.at_entry (X86.Code.F.Multilinear_partial_2.placed h) X86.Code.F.Multilinear_partial_2.entry_at
      (partialF128 h))
    (Spec.at_entry (X86.Code.F.Mul_unreduced.placed h) X86.Code.F.Mul_unreduced.entry_at (mulUnreduced h))
    (Spec.at_entry (X86.Code.F.Reduce.placed h) X86.Code.F.Reduce.entry_at (accReduce h))

/-- `__rust_alloc`: its contract at its address in the program, libc's `malloc` and `posix_memalign` assumed. -/
theorem rustAlloc [Host] [AllocModel] (h : Host.prog = X86.Code.prog)
    (hmal : Spec (Labels.label "malloc") Alloc.MallocPre Alloc.MallocPost)
    (hpm : Spec (Labels.label "posix_memalign") Alloc.PosixMemalignPre Alloc.PosixMemalignPost) :
    Spec (Host.addrOf X86.Code.F.Rustc_rust_alloc.offset) RustAlloc.Pre RustAlloc.Post :=
  RustAlloc.spec (X86.Code.F.Rustc_rust_alloc.placed h) hmal hpm

/-- `drop_glue::<whir_lanes::Lanes>`: its contract at its address in the program, libc's `free` assumed. -/
theorem lanesDrop [Host] [AllocModel] (h : Host.prog = X86.Code.prog)
    (hfree : Spec (Labels.label "free") Alloc.FreePre Alloc.FreePost) :
    Spec (Host.addrOf X86.Code.F.Ptr_drop_glue_18.offset) LanesDrop.Pre LanesDrop.Post :=
  LanesDrop.spec (X86.Code.F.Ptr_drop_glue_18.placed h) hfree

/-- The pool task of `stable_lean_vm_core::gkr::products` (`parallel::map_collect`): its contract at its address in the
program, `gkr::known`'s, `F128x8::mul_unreduced`'s and `Acc8::reduce`'s contracts discharged. -/
theorem productsTask [Host] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.New_call_17.offset) ProductsTask.Pre ProductsTask.Post :=
  ProductsTask.spec (X86.Code.F.New_call_17.placed h)
    (Spec.at_entry (X86.Code.F.Gkr_known.placed h) X86.Code.F.Gkr_known.entry_at (gkrKnown h))
    (Spec.at_entry (X86.Code.F.Mul_unreduced.placed h) X86.Code.F.Mul_unreduced.entry_at (mulUnreduced h))
    (Spec.at_entry (X86.Code.F.Reduce.placed h) X86.Code.F.Reduce.entry_at (accReduce h))

/-- `stable_primitives::multilinear::poly_eval` with its frame: its contract at its address in the program. -/
theorem polyEvalS [Host] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Multilinear_poly_eval.offset) PolyEval.Pre PolyEvalFrame.PostS :=
  PolyEvalFrame.spec (X86.Code.F.Multilinear_poly_eval.placed h)

/-- `__rust_alloc_zeroed`: its contract at its address in the program, libc's `calloc` and `posix_memalign` assumed,
`memset`'s contract discharged. -/
theorem rustAllocZeroed [Host] [AllocModel] (h : Host.prog = X86.Code.prog)
    (hmc : Spec (Labels.label "calloc") Alloc.CallocPre Alloc.CallocPost)
    (hpm : Spec (Labels.label "posix_memalign") Alloc.PosixMemalignPre Alloc.PosixMemalignPost) :
    Spec (Host.addrOf X86.Code.F.Rustc_rust_alloc_zeroed.offset) AllocZeroed.Pre AllocZeroed.Post :=
  AllocZeroed.spec (X86.Code.F.Rustc_rust_alloc_zeroed.placed h) hmc hpm (memset h)

/-- The pool task of `layout::build`'s cells pass (`map_reduce_chunks_mut` over three `F64` buffers): its contract
at its address in the program, `stable_parallel::block`'s contract discharged. -/
theorem cellsTask [Host] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.New_call_16.offset) CellsTask.Pre CellsTask.Post :=
  CellsTask.spec (X86.Code.F.New_call_16.placed h)
    (Spec.at_entry (X86.Code.F.Stable_parallel_block.placed h) X86.Code.F.Stable_parallel_block.entry_at (block h))

/-- `stable_primitives::field::g_pow`, a tail jump to `isa::program::g_pow`: its contract at its address in the
program, the target's contract. -/
theorem fieldGPow [Host] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Field_g_pow.offset) GPow.Pre GPow.Post := by
  have hk := (X86.Code.F.Field_g_pow.placed h).1
  rw [show X86.Code.F.Field_g_pow.code = (.label X86.Code.F.Field_g_pow.sym : Directive) ::
    Sym.jmpD "_RNvNtCsaLbVFTWdKgj_3isa7program5g_pow" :: [] from rfl] at hk
  exact Sym.Spec.of_tail hk
    (Spec.at_entry (X86.Code.F.Program_g_pow.placed h) X86.Code.F.Program_g_pow.entry_at (gPow h))

/-- `__rust_realloc`: its contract at its address in the program, libc's `realloc`, `posix_memalign` and `free` assumed,
`memcpy`'s contract discharged. -/
theorem rustRealloc [Host] [AllocModel] (h : Host.prog = X86.Code.prog)
    (hrl : Spec (Labels.label "realloc") Alloc.ReallocPre Alloc.ReallocPost)
    (hpm : Spec (Labels.label "posix_memalign") Alloc.PosixMemalignPre Alloc.PosixMemalignPost)
    (hfree : Spec (Labels.label "free") Alloc.FreePre Alloc.FreePost) :
    Spec (Host.addrOf X86.Code.F.Rustc_rust_realloc.offset) Realloc.Pre Realloc.Post :=
  Realloc.spec (X86.Code.F.Rustc_rust_realloc.placed h) hrl hpm (memcpy h) hfree

/-- The drop glue of `(Vec<F128>, Vec<Range>)`, two vectors freed: its contract at its address in the program,
libc's `free` assumed. -/
theorem dropVec2_11 [Host] [AllocModel] (h : Host.prog = X86.Code.prog)
    (hfree : Spec (Labels.label "free") Alloc.FreePre Alloc.FreePost) :
    Spec (Host.addrOf X86.Code.F.Ptr_drop_glue_11.offset) DropVec2.Pre DropVec2.Post :=
  DropVec2.spec (X86.Code.F.Ptr_drop_glue_11.placed h) rfl rfl hfree

/-- The drop glue of `WhirConfig`, two vectors freed: its contract at its address in the program,
libc's `free` assumed. -/
theorem dropVec2_22 [Host] [AllocModel] (h : Host.prog = X86.Code.prog)
    (hfree : Spec (Labels.label "free") Alloc.FreePre Alloc.FreePost) :
    Spec (Host.addrOf X86.Code.F.Ptr_drop_glue_22.offset) DropVec2.Pre DropVec2.Post :=
  DropVec2.spec (X86.Code.F.Ptr_drop_glue_22.placed h) DropVec2.a22 DropVec2.b22 hfree

/-- The drop glue of `Summary`, two vectors freed: its contract at its address in the program,
libc's `free` assumed. -/
theorem dropVec2_3 [Host] [AllocModel] (h : Host.prog = X86.Code.prog)
    (hfree : Spec (Labels.label "free") Alloc.FreePre Alloc.FreePost) :
    Spec (Host.addrOf X86.Code.F.Ptr_drop_glue_3.offset) DropVec2.Pre DropVec2.Post :=
  DropVec2.spec (X86.Code.F.Ptr_drop_glue_3.placed h) DropVec2.a3 DropVec2.b3 hfree

/-- The drop glue of `AggregateClaims`, two vectors freed: its contract at its address in the program,
libc's `free` assumed. -/
theorem dropVec2_8 [Host] [AllocModel] (h : Host.prog = X86.Code.prog)
    (hfree : Spec (Labels.label "free") Alloc.FreePre Alloc.FreePost) :
    Spec (Host.addrOf X86.Code.F.Ptr_drop_glue_8.offset) DropVec2.Pre DropVec2.Post :=
  DropVec2.spec (X86.Code.F.Ptr_drop_glue_8.placed h) DropVec2.a8 DropVec2.b8 hfree

/-- The drop glue of `Trace`, seven vectors freed: its contract at its address in the program, libc's `free` assumed. -/
theorem dropFields_12 [Host] [AllocModel] (h : Host.prog = X86.Code.prog)
    (hfree : Spec (Labels.label "free") Alloc.FreePre Alloc.FreePost) :
    Spec (Host.addrOf X86.Code.F.Ptr_drop_glue_12.offset) (DropFields.Pre DropFields.trace)
      (DropFields.Post DropFields.trace) :=
  DropFields.spec (X86.Code.F.Ptr_drop_glue_12.placed h) DropFields.trace_ok hfree

/-- The drop glue of `[Region; 2]`, eight vectors freed: its contract at its address in the program, libc's `free`
assumed. -/
theorem dropFields_5 [Host] [AllocModel] (h : Host.prog = X86.Code.prog)
    (hfree : Spec (Labels.label "free") Alloc.FreePre Alloc.FreePost) :
    Spec (Host.addrOf X86.Code.F.Ptr_drop_glue_5.offset) (DropFields.Pre DropFields.regions)
      (DropFields.Post DropFields.regions) :=
  DropFields.spec (X86.Code.F.Ptr_drop_glue_5.placed h) DropFields.regions_ok hfree

/-- The pool task of `stable_pcs::whir_induce::induce_basis` (closure #1, `parallel::chunks_mut`): its contract at its
address in the program, `field::axpy`'s, `F128x8::mul_base_unreduced`'s (with its frame) and `Acc8::reduce`'s contracts
discharged. -/
theorem induceBasisTask [Host] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.New_call_25.offset) InduceBasisTask.Pre InduceBasisTask.Post :=
  InduceBasisSpec.spec (X86.Code.F.New_call_25.placed h)
    (Spec.at_entry (X86.Code.F.Field_axpy.placed h) X86.Code.F.Field_axpy.entry_at (fieldAxpy h))
    (Spec.at_entry (X86.Code.F.Mul_base_unreduced.placed h) X86.Code.F.Mul_base_unreduced.entry_at
      (mulBaseUnreducedS h))
    (Spec.at_entry (X86.Code.F.Reduce.placed h) X86.Code.F.Reduce.entry_at (accReduce h))

/-- `stable_keccak_gkr::table::Summand::pair`: its contract at its address in the program, `kernels::along`'s,
`F128x8::mul_unreduced`'s, `Acc8::reduce`'s and `memcpy`'s contracts discharged. -/
theorem summandPair [Host] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Pair.offset) (fun m => PairModel.Pre m ∧ PairSteps.Apt m) PairModel.Post :=
  PairSpec.spec (X86.Code.F.Pair.placed h)
    (Spec.at_entry (X86.Code.F.Kernels_along.placed h) X86.Code.F.Kernels_along.entry_at (along h))
    (Spec.at_entry (X86.Code.F.Mul_unreduced.placed h) X86.Code.F.Mul_unreduced.entry_at (mulUnreduced h))
    (Spec.at_entry (X86.Code.F.Reduce.placed h) X86.Code.F.Reduce.entry_at (accReduce h))
    (memcpy h)

/-- The pool task of `stable_lean_vm_core::constraints::expand` (`map_collect`): its contract at its address in the
program, `partial::<F64>`'s, `F128x8::mul_base_unreduced`'s (with its frame) and `Acc8::reduce`'s contracts
discharged. -/
theorem expandTask [Host] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.New_call_23.offset) ExpandModel.Pre ExpandModel.Post :=
  ExpandSpec.spec (X86.Code.F.New_call_23.placed h)
    (Spec.at_entry (X86.Code.F.Multilinear_partial.placed h) X86.Code.F.Multilinear_partial.entry_at (partialF64 h))
    (Spec.at_entry (X86.Code.F.Mul_base_unreduced.placed h) X86.Code.F.Mul_base_unreduced.entry_at
      (mulBaseUnreducedS h))
    (Spec.at_entry (X86.Code.F.Reduce.placed h) X86.Code.F.Reduce.entry_at (accReduce h))

/-- The pool task of `stable_primitives::field::g_powers`: its contract at its address in the program, `g_pow`'s
contract discharged. -/
theorem gPowersTask [Host] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.New_call_40.offset) GPowersTask.Pre GPowersTask.Post :=
  GPowersTask.spec (X86.Code.F.New_call_40.placed h)
    (Spec.at_entry (X86.Code.F.Program_g_pow.placed h) X86.Code.F.Program_g_pow.entry_at (gPow h))

/-- `[F128]::to_vec` at length 2: its contract at its address in the program, given a `malloc` that succeeds. -/
theorem toVec [Host] [AllocModel] (h : Host.prog = X86.Code.prog)
    (hmal : Spec (Labels.label "malloc") Alloc.MallocPre (MallocKit.NonNull Alloc.MallocPost)) :
    Spec (Host.addrOf X86.Code.F.To_vec.offset) ToVec.Pre ToVec.Post :=
  ToVec.spec (X86.Code.F.To_vec.placed h) hmal

/-- `statement::claim_cells`: its contract at its address in the program, given a `malloc` that succeeds. -/
theorem claimCells [Host] [AllocModel] (h : Host.prog = X86.Code.prog)
    (hmal : Spec (Labels.label "malloc") Alloc.MallocPre (MallocKit.NonNull Alloc.MallocPost)) :
    Spec (Host.addrOf X86.Code.F.Statement_claim_cells.offset) ClaimCells.Pre ClaimCells.Post :=
  ClaimCells.spec (X86.Code.F.Statement_claim_cells.placed h) hmal

/-- `cpu::execute::fault` (`Box::new`): its contract at its address in the program, given a `malloc` that
succeeds. -/
theorem execFault [Host] [AllocModel] (h : Host.prog = X86.Code.prog)
    (hmal : Spec (Labels.label "malloc") Alloc.MallocPre (MallocKit.NonNull Alloc.MallocPost)) :
    Spec (Host.addrOf X86.Code.F.Execute_fault.offset) ExecFault.Pre ExecFault.Post :=
  ExecFault.spec (X86.Code.F.Execute_fault.placed h) hmal

/-- `stable_primitives::field::lanes::x86::transpose_bytes`, a 16 by 64 byte transpose: its contract at its address in
the program, `memcpy`'s contract discharged. -/
theorem transposeBytes [Host] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.X86_transpose_bytes.offset) TransposeBytes.Pre TransposeBytes.Post :=
  TransposeBytes.spec (X86.Code.F.X86_transpose_bytes.placed h) (memcpy h)

/-- `stable_keccak_gkr::kernels::embed_run`: its contract at its address in the program, `memcpy`'s contract
discharged. -/
theorem embedRun [Host] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Kernels_embed_run.offset) EmbedRun.Pre EmbedRun.Post :=
  EmbedRun.spec (X86.Code.F.Kernels_embed_run.placed h) (memcpy h)

/-- `cpu::execute::word_at`, a frame's word or a boxed fault: its contract at its address in the program, given a
`malloc` that succeeds. -/
theorem wordAt [Host] [AllocModel] (h : Host.prog = X86.Code.prog)
    (hmal : Spec (Labels.label "malloc") Alloc.MallocPre (MallocKit.NonNull Alloc.MallocPost)) :
    Spec (Host.addrOf X86.Code.F.Execute_word_at.offset) WordAt.Pre WordAt.Post :=
  WordAt.spec (X86.Code.F.Execute_word_at.placed h)
    (Spec.at_entry (X86.Code.F.Cell.placed h) X86.Code.F.Cell.entry_at (memCell h))
    (Spec.at_entry (X86.Code.F.Execute_fault.placed h) X86.Code.F.Execute_fault.entry_at (execFault h hmal))

/-- `aggregation::statement::list_split`: its contract at its address in the program, given a `malloc` that succeeds,
`g_pow`'s contract discharged. -/
theorem listSplit [Host] [AllocModel] (h : Host.prog = X86.Code.prog)
    (hmal : Spec (Labels.label "malloc") Alloc.MallocPre (MallocKit.NonNull Alloc.MallocPost)) :
    Spec (Host.addrOf X86.Code.F.Statement_list_split.offset) ListSplit.Pre ListSplit.Post :=
  ListSplit.spec (X86.Code.F.Statement_list_split.placed h) hmal
    (Spec.at_entry (X86.Code.F.Field_g_pow.placed h) X86.Code.F.Field_g_pow.entry_at (fieldGPow h))

/-- `stable_lean_vm_core::gkr::add_message`, `acc[i] += message[i]` over a group: its contract at its address in the
program, `F128x8::mul_unreduced`'s and `Acc8::reduce`'s contracts discharged. -/
theorem gkrAddMessage [Host] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Gkr_add_message.offset) GkrMsgModel.Pre GkrMsgModel.Post :=
  GkrMsgSpec.spec (X86.Code.F.Gkr_add_message.placed h)
    (Spec.at_entry (X86.Code.F.Mul_unreduced.placed h) X86.Code.F.Mul_unreduced.entry_at (mulUnreduced h))
    (Spec.at_entry (X86.Code.F.Reduce.placed h) X86.Code.F.Reduce.entry_at (accReduce h))

/-- `AdditiveNttF64::transform_in_cache`, the NTT's in-cache layers, recursive: its contract at its address in the
program. -/
theorem transformInCache [Host] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Transform_in_cache.offset) TransformCache.Pre TransformCache.Post :=
  TransformCache.spec (X86.Code.F.Transform_in_cache.placed h)
    (Spec.at_entry (X86.Code.F.Twiddle.placed h) X86.Code.F.Twiddle.entry_at (twiddle h))
    (Spec.at_entry (X86.Code.F.Ntt_butterfly.placed h) X86.Code.F.Ntt_butterfly.entry_at (nttButterfly h))

/-- `__rust_alloc` with a nonnull result, given a `malloc` and a `posix_memalign` that succeed. -/
theorem rustAllocNN [Host] [AllocModel] (h : Host.prog = X86.Code.prog)
    (hmal : Spec (Labels.label "malloc") Alloc.MallocPre (MallocKit.NonNull Alloc.MallocPost))
    (hpm : Spec (Labels.label "posix_memalign") Alloc.PosixMemalignPre RustAllocNN.PmOk) :
    Spec (Host.addrOf X86.Code.F.Rustc_rust_alloc.offset) RustAlloc.Pre (MallocKit.NonNull RustAlloc.Post) :=
  RustAllocNN.spec (X86.Code.F.Rustc_rust_alloc.placed h) hmal hpm

/-- `__rust_alloc_zeroed` with a nonnull result, given a `calloc` and a `posix_memalign` that succeed. -/
theorem rustAllocZeroedNN [Host] [AllocModel] (h : Host.prog = X86.Code.prog)
    (hmc : Spec (Labels.label "calloc") Alloc.CallocPre (MallocKit.NonNull Alloc.CallocPost))
    (hpm : Spec (Labels.label "posix_memalign") Alloc.PosixMemalignPre RustAllocNN.PmOk) :
    Spec (Host.addrOf X86.Code.F.Rustc_rust_alloc_zeroed.offset) AllocZeroed.Pre
      (MallocKit.NonNull AllocZeroed.Post) :=
  AllocZeroedNN.spec (X86.Code.F.Rustc_rust_alloc_zeroed.placed h) hmc hpm (memset h)

/-- `vec![0u8; n]`: its contract at its address in the program, given allocators that succeed. -/
theorem fromElemU8 [Host] [AllocModel] (h : Host.prog = X86.Code.prog)
    (hmc : Spec (Labels.label "calloc") Alloc.CallocPre (MallocKit.NonNull Alloc.CallocPost))
    (hpm : Spec (Labels.label "posix_memalign") Alloc.PosixMemalignPre RustAllocNN.PmOk) :
    Spec (Host.addrOf X86.Code.F.Vec_from_elem_global_2.offset) FromElemU8.Pre FromElemU8.Post :=
  FromElemU8.spec (X86.Code.F.Vec_from_elem_global_2.placed h)
    (Spec.at_entry (X86.Code.F.Rustc_rust_alloc_zeroed.placed h) X86.Code.F.Rustc_rust_alloc_zeroed.entry_at
      (rustAllocZeroedNN h hmc hpm))

/-- `vec![0u64; n]`: its contract at its address in the program, given allocators that succeed. -/
theorem fromElemU64 [Host] [AllocModel] (h : Host.prog = X86.Code.prog)
    (hmc : Spec (Labels.label "calloc") Alloc.CallocPre (MallocKit.NonNull Alloc.CallocPost))
    (hpm : Spec (Labels.label "posix_memalign") Alloc.PosixMemalignPre RustAllocNN.PmOk) :
    Spec (Host.addrOf X86.Code.F.Vec_from_elem_global_4.offset) FromElemU64.Pre FromElemU64.Post :=
  FromElemU64.spec (X86.Code.F.Vec_from_elem_global_4.placed h)
    (Spec.at_entry (X86.Code.F.Rustc_rust_alloc_zeroed.placed h) X86.Code.F.Rustc_rust_alloc_zeroed.entry_at
      (rustAllocZeroedNN h hmc hpm))

/-- `Vec<F128>::clone`: its contract at its address in the program, given allocators that succeed, `memcpy`'s
contract discharged. -/
theorem vecClone [Host] [AllocModel] (h : Host.prog = X86.Code.prog)
    (hmal : Spec (Labels.label "malloc") Alloc.MallocPre (MallocKit.NonNull Alloc.MallocPost))
    (hpm : Spec (Labels.label "posix_memalign") Alloc.PosixMemalignPre RustAllocNN.PmOk) :
    Spec (Host.addrOf X86.Code.F.Clone.offset) VecClone.Pre VecClone.Post :=
  VecClone.spec (X86.Code.F.Clone.placed h)
    (Spec.at_entry (X86.Code.F.Rustc_rust_alloc.placed h) X86.Code.F.Rustc_rust_alloc.entry_at
      (rustAllocNN h hmal hpm)) (memcpy h)

/-- `vec![e; n]` for `usize` (`e` zero or all ones): its contract at its address in the program, given allocators
that succeed. -/
theorem fromElemUsize [Host] [AllocModel] (h : Host.prog = X86.Code.prog)
    (hmc : Spec (Labels.label "calloc") Alloc.CallocPre (MallocKit.NonNull Alloc.CallocPost))
    (hmal : Spec (Labels.label "malloc") Alloc.MallocPre (MallocKit.NonNull Alloc.MallocPost))
    (hpm : Spec (Labels.label "posix_memalign") Alloc.PosixMemalignPre RustAllocNN.PmOk) :
    Spec (Host.addrOf X86.Code.F.Vec_from_elem_global_3.offset) FromElemUsize.Pre FromElemUsize.Post :=
  FromElemUsize.spec (X86.Code.F.Vec_from_elem_global_3.placed h)
    (Spec.at_entry (X86.Code.F.Rustc_rust_alloc_zeroed.placed h) X86.Code.F.Rustc_rust_alloc_zeroed.entry_at
      (rustAllocZeroedNN h hmc hpm))
    (Spec.at_entry (X86.Code.F.Rustc_rust_alloc.placed h) X86.Code.F.Rustc_rust_alloc.entry_at
      (rustAllocNN h hmal hpm))

/-- `vec![e; n]` for `[u8; 32]`: its contract at its address in the program, given allocators that succeed. -/
theorem fromElemB32 [Host] [AllocModel] (h : Host.prog = X86.Code.prog)
    (hmal : Spec (Labels.label "malloc") Alloc.MallocPre (MallocKit.NonNull Alloc.MallocPost))
    (hpm : Spec (Labels.label "posix_memalign") Alloc.PosixMemalignPre RustAllocNN.PmOk) :
    Spec (Host.addrOf X86.Code.F.Vec_from_elem_global.offset) FromElemB32.Pre FromElemB32.Post :=
  FromElemB32.spec (X86.Code.F.Vec_from_elem_global.placed h)
    (Spec.at_entry (X86.Code.F.Rustc_rust_alloc.placed h) X86.Code.F.Rustc_rust_alloc.entry_at
      (rustAllocNN h hmal hpm))

/-- `vec![F128Unreduced::ZERO; n]`: its contract at its address in the program, given allocators that succeed. -/
theorem fromElemZ [Host] [AllocModel] (h : Host.prog = X86.Code.prog)
    (hmal : Spec (Labels.label "malloc") Alloc.MallocPre (MallocKit.NonNull Alloc.MallocPost))
    (hpm : Spec (Labels.label "posix_memalign") Alloc.PosixMemalignPre RustAllocNN.PmOk) :
    Spec (Host.addrOf X86.Code.F.From_elem.offset) FromElemZ.Pre FromElemZ.Post :=
  FromElemZ.spec (X86.Code.F.From_elem.placed h)
    (Spec.at_entry (X86.Code.F.Rustc_rust_alloc.placed h) X86.Code.F.Rustc_rust_alloc.entry_at
      (rustAllocNN h hmal hpm))

/-- `field::powers`: its contract at its address in the program, given a `malloc` that succeeds, `field::mul`'s
contract discharged. -/
theorem fieldPowers [Host] [AllocModel] (h : Host.prog = X86.Code.prog)
    (hmal : Spec (Labels.label "malloc") Alloc.MallocPre (MallocKit.NonNull Alloc.MallocPost)) :
    Spec (Host.addrOf X86.Code.F.Field_powers.offset) FieldPowers.Pre FieldPowers.Post :=
  FieldPowers.spec (X86.Code.F.Field_powers.placed h) hmal
    (Spec.at_entry (X86.Code.F.Field_mul.placed h) X86.Code.F.Field_mul.entry_at (fieldMul h))

/-- `ExecError::new`: its contract at its address in the program, given allocators that succeed, `memcpy`'s contract
discharged. -/
theorem execErrorNew [Host] [AllocModel] (h : Host.prog = X86.Code.prog)
    (hmal : Spec (Labels.label "malloc") Alloc.MallocPre (MallocKit.NonNull Alloc.MallocPost))
    (hpm : Spec (Labels.label "posix_memalign") Alloc.PosixMemalignPre RustAllocNN.PmOk) :
    Spec (Host.addrOf X86.Code.F.New_2.offset) ExecErrorNew.Pre ExecErrorNew.Post :=
  ExecErrorNew.spec (X86.Code.F.New_2.placed h)
    (Spec.at_entry (X86.Code.F.Rustc_rust_alloc.placed h) X86.Code.F.Rustc_rust_alloc.entry_at
      (rustAllocNN h hmal hpm)) (memcpy h)

/-- `stack_open::basis::Terms::lift`'s pool task (`New_call_31`): its contract at its address in the program,
`memset`'s, `memcpy`'s, `field::mul`'s, `mul_unreduced`'s and `Acc8::reduce`'s discharged. -/
theorem liftTask [Host] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.New_call_31.offset) LiftModel.Pre LiftModel.Post :=
  LiftSpec.spec (X86.Code.F.New_call_31.placed h) (memset h) (memcpy h)
    (Spec.at_entry (X86.Code.F.Field_mul.placed h) X86.Code.F.Field_mul.entry_at (fieldMul h))
    (Spec.at_entry (X86.Code.F.Mul_unreduced.placed h) X86.Code.F.Mul_unreduced.entry_at (mulUnreduced h))
    (Spec.at_entry (X86.Code.F.Reduce.placed h) X86.Code.F.Reduce.entry_at (accReduce h))

/-- `cpu::execute::k_word_at`, a frame's word that must lie in `K`: its contract at its address in the program, given a
`malloc` that succeeds. -/
theorem kWordAt [Host] [AllocModel] (h : Host.prog = X86.Code.prog)
    (hmal : Spec (Labels.label "malloc") Alloc.MallocPre (MallocKit.NonNull Alloc.MallocPost)) :
    Spec (Host.addrOf X86.Code.F.Execute_k_word_at.offset) KWordAt.Pre KWordAt.Post :=
  KWordAt.spec (X86.Code.F.Execute_k_word_at.placed h)
    (Spec.at_entry (X86.Code.F.Execute_word_at.placed h) X86.Code.F.Execute_word_at.entry_at (wordAt h hmal))
    (Spec.at_entry (X86.Code.F.Execute_fault.placed h) X86.Code.F.Execute_fault.entry_at (execFault h hmal))

/-- `stable_lean_vm_core::constraints::unpack`: its contract at its address in the program, given a
`posix_memalign` that succeeds. -/
theorem constraintsUnpack [Host] [AllocModel] (h : Host.prog = X86.Code.prog)
    (hpm : Spec (Labels.label "posix_memalign") Alloc.PosixMemalignPre RustAllocNN.PmOk) :
    Spec (Host.addrOf X86.Code.F.Constraints_unpack.offset) Unpack.Pre Unpack.Post :=
  Unpack.spec (X86.Code.F.Constraints_unpack.placed h) hpm

/-- The pool task of `stable_pcs::whir_lanes::Lanes::fold` (`collect_chunks`): its contract at its address in the
program, `row`'s (both), `x_at`'s (both), `mul_unreduced`'s, `mul_base_unreduced`'s (with its frame) and
`Acc8::reduce`'s contracts discharged. -/
theorem foldTask [Host] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.New_call_33.offset) NC33Model.Pre NC33Model.Post :=
  NC33Model.spec (X86.Code.F.New_call_33.placed h)
    ⟨Spec.at_entry (X86.Code.F.Whir_lanes_row.placed h) X86.Code.F.Whir_lanes_row.entry_at (whirRow h),
      Spec.at_entry (X86.Code.F.Whir_lanes_row_2.placed h) X86.Code.F.Whir_lanes_row_2.entry_at (whirRow8 h),
      Spec.at_entry (X86.Code.F.Xmul_x_at.placed h) X86.Code.F.Xmul_x_at.entry_at (xmulXAtF128 h),
      Spec.at_entry (X86.Code.F.Xmul_x_at_2.placed h) X86.Code.F.Xmul_x_at_2.entry_at (xmulXAt h),
      Spec.at_entry (X86.Code.F.Mul_unreduced.placed h) X86.Code.F.Mul_unreduced.entry_at (mulUnreduced h),
      Spec.at_entry (X86.Code.F.Mul_base_unreduced.placed h) X86.Code.F.Mul_base_unreduced.entry_at
        (mulBaseUnreducedS h),
      Spec.at_entry (X86.Code.F.Reduce.placed h) X86.Code.F.Reduce.entry_at (accReduce h)⟩

/-- `stable_lean_vm_core::leaf::Formula::leaves`: its contract at its address in the program, `partial::<F64>`'s,
`mul_base_unreduced`'s (with its frame), `Acc8::reduce`'s, `field::g_pow`'s, `[u128; 2]::try_map`'s and `memcpy`'s
contracts discharged. -/
theorem leaves [Host] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Leaves.offset) LeavesModel.Pre LeavesModel.Post :=
  LeavesSpec.spec (X86.Code.F.Leaves.placed h)
    (Spec.at_entry (X86.Code.F.Multilinear_partial.placed h) X86.Code.F.Multilinear_partial.entry_at (partialF64 h))
    (Spec.at_entry (X86.Code.F.Mul_base_unreduced.placed h) X86.Code.F.Mul_base_unreduced.entry_at
      (mulBaseUnreducedS h))
    (Spec.at_entry (X86.Code.F.Reduce.placed h) X86.Code.F.Reduce.entry_at (accReduce h))
    (Spec.at_entry (X86.Code.F.Field_g_pow.placed h) X86.Code.F.Field_g_pow.entry_at (fieldGPow h))
    (Spec.at_entry (X86.Code.F.Try_map_2.placed h) X86.Code.F.Try_map_2.entry_at (reduceMap h))
    (memcpy h)

/-- The pool task of `constraints::message_joined` (`fold_reduce(sum_vectors(...))`): its contract at its address in
the program, `stable_parallel::block`'s, `memset`'s, `multilinear::partial`'s, `F128x8::mul_unreduced`'s and
`Acc8::reduce`'s contracts discharged. -/
theorem messageTask [Host] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.New_call_14.offset) MessageModel.Pre MessageModel.Post :=
  MessageSpec.spec (X86.Code.F.New_call_14.placed h)
    (Spec.at_entry (X86.Code.F.Stable_parallel_block.placed h) X86.Code.F.Stable_parallel_block.entry_at (block h))
    (memset h)
    (Spec.at_entry (X86.Code.F.Multilinear_partial_2.placed h) X86.Code.F.Multilinear_partial_2.entry_at
      (partialF128 h))
    (Spec.at_entry (X86.Code.F.Mul_unreduced.placed h) X86.Code.F.Mul_unreduced.entry_at (mulUnreduced h))
    (Spec.at_entry (X86.Code.F.Reduce.placed h) X86.Code.F.Reduce.entry_at (accReduce h))

/-- `statement::claim_lists`: its contract at its address in the program, given allocators that succeed. -/
theorem claimLists [Host] [AllocModel] (h : Host.prog = X86.Code.prog)
    (hmal : Spec (Labels.label "malloc") Alloc.MallocPre (MallocKit.NonNull Alloc.MallocPost))
    (hpm : Spec (Labels.label "posix_memalign") Alloc.PosixMemalignPre RustAllocNN.PmOk) :
    Spec (Host.addrOf X86.Code.F.Statement_claim_lists.offset) ClaimLists.Pre ClaimLists.Post :=
  ClaimLists.spec (X86.Code.F.Statement_claim_lists.placed h)
    (Spec.at_entry (X86.Code.F.Rustc_rust_alloc.placed h) X86.Code.F.Rustc_rust_alloc.entry_at
      (rustAllocNN h hmal hpm))

/-- `<[&[F128]] as Concat<F128>>::concat`: its contract at its address in the program, given a `malloc` that
succeeds, `memcpy`'s contract discharged. -/
theorem concat [Host] [AllocModel] (h : Host.prog = X86.Code.prog)
    (hmal : Spec (Labels.label "malloc") Alloc.MallocPre (MallocKit.NonNull Alloc.MallocPost)) :
    Spec (Host.addrOf X86.Code.F.Concat.offset) Concat.Pre Concat.Post :=
  Concat.spec (X86.Code.F.Concat.placed h) hmal (memcpy h)

/-- `leaf::coord_at`, recursive: its contract at its address in the program, `g_pow`'s contract discharged. -/
theorem leafCoordAt [Host] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Leaf_coord_at.offset) LeafCoord.Pre LeafCoord.Post :=
  LeafCoord.spec (X86.Code.F.Leaf_coord_at.placed h)
    (Spec.at_entry (X86.Code.F.Field_g_pow.placed h) X86.Code.F.Field_g_pow.entry_at (fieldGPow h))

/-- `keccak256::lanes::hash_many_from_state_uninit`: its contract at its address in the program, `memset`'s,
`memcpy`'s, `permute::<Avx2>`'s and `hash_from_state`'s contracts discharged. -/
theorem hashMany [Host] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Lanes_hash_many_from_state_uninit.offset) HashMany.Pre HashMany.Post :=
  HashMany.spec (X86.Code.F.Lanes_hash_many_from_state_uninit.placed h) (memset h) (memcpy h)
    (Spec.at_entry (X86.Code.F.Lanes_permute_2.placed h) X86.Code.F.Lanes_permute_2.entry_at (permuteAvx2 h))
    (Spec.at_entry (X86.Code.F.Keccak256_hash_from_state.placed h) X86.Code.F.Keccak256_hash_from_state.entry_at
      (hashFromState h))

/-- The pool task of `stable_pcs::whir::Dense::table` (`fold_reduce` of `map_reduce` over blocks): its contract at its
address in the program, `block`'s, `row`'s, `memset`'s, `x_at`'s, `mul_unreduced`'s and `memcpy`'s contracts
discharged. -/
theorem denseTableTask [Host] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.New_call_28.offset) NC28Model.Pre NC28Model.Post :=
  NC28Spec.spec (X86.Code.F.New_call_28.placed h)
    (Spec.at_entry (X86.Code.F.Stable_parallel_block.placed h) X86.Code.F.Stable_parallel_block.entry_at (block h))
    (Spec.at_entry (X86.Code.F.Whir_lanes_row.placed h) X86.Code.F.Whir_lanes_row.entry_at (whirRow h))
    (memset h)
    (Spec.at_entry (X86.Code.F.Xmul_x_at.placed h) X86.Code.F.Xmul_x_at.entry_at (xmulXAtF128 h))
    (Spec.at_entry (X86.Code.F.Mul_unreduced.placed h) X86.Code.F.Mul_unreduced.entry_at (mulUnreduced h))
    (memcpy h)

/-- `tables::C::coord`, recursive: its contract at its address in the program, given a `malloc` and a
`posix_memalign` that succeed, `__rust_alloc`'s contract discharged. -/
theorem coord [Host] [AllocModel] (h : Host.prog = X86.Code.prog)
    (hmal : Spec (Labels.label "malloc") Alloc.MallocPre (MallocKit.NonNull Alloc.MallocPost))
    (hpm : Spec (Labels.label "posix_memalign") Alloc.PosixMemalignPre RustAllocNN.PmOk) :
    Spec (Host.addrOf X86.Code.F.Coord.offset) Coord.Pre Coord.Post :=
  Coord.spec (X86.Code.F.Coord.placed h)
    (Spec.at_entry (X86.Code.F.Rustc_rust_alloc.placed h) X86.Code.F.Rustc_rust_alloc.entry_at
      (rustAllocNN h hmal hpm))

/-- The pool task of `stable_keccak_gkr::open::slices`: its contract at its address in the program, `memcpy`'s and
`transpose64`'s contracts discharged. -/
theorem slicesTask [Host] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.New_call_5.offset) NC5Model.Pre NC5Model.Post :=
  NC5Model.spec (X86.Code.F.New_call_5.placed h)
    ⟨memcpy h, Spec.at_entry (X86.Code.F.Witness_transpose64.placed h) X86.Code.F.Witness_transpose64.entry_at
      (transpose64 h)⟩

/-- The pool task of `stable_lean_vm_core::gkr::Layer::pass`: its contract at its address in the program, `block`'s,
`memset`'s, `known`'s, `mul_unreduced`'s, `reduce`'s, `SplitEq::lanes`'s, `add_message`'s and `memcpy`'s contracts
discharged. -/
theorem layerPassTask [Host] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.New_call_13.offset) NC13SpecY.PreY NC13Model.Post :=
  NC13BodyAll.spec (X86.Code.F.New_call_13.placed h)
    (Spec.at_entry (X86.Code.F.Stable_parallel_block.placed h) X86.Code.F.Stable_parallel_block.entry_at (block h))
    (memset h)
    (Spec.at_entry (X86.Code.F.Gkr_known.placed h) X86.Code.F.Gkr_known.entry_at (gkrKnown h))
    (Spec.at_entry (X86.Code.F.Mul_unreduced.placed h) X86.Code.F.Mul_unreduced.entry_at (mulUnreduced h))
    (Spec.at_entry (X86.Code.F.Reduce.placed h) X86.Code.F.Reduce.entry_at (accReduce h))
    (Spec.at_entry (X86.Code.F.Lanes.placed h) X86.Code.F.Lanes.entry_at (splitEqLanes h))
    (Spec.at_entry (X86.Code.F.Gkr_add_message.placed h) X86.Code.F.Gkr_add_message.entry_at (gkrAddMessage h))
    (memcpy h)

end

end X86.Pilot
