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
public import X86.Code.F.Field_g_pow_4c6df8db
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
theorem fieldAxpy [XHostV] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Field_axpy_9a733bc7.offset) FieldAxpy.Pre FieldAxpy.Post :=
  FieldAxpy.spec (X86.Code.F.Field_axpy_9a733bc7.placed h) (X86.Code.F.Field_mul_34eb0621.placed h)
    (X86.Code.F.X86_mul_b93ad682.placed h)

/-- `field::mul`'s contract at its address in the program. -/
theorem fieldMul [XHostV] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Field_mul_34eb0621.offset) FieldMul.Pre FieldMul.Post :=
  FieldMul.spec (X86.Code.F.Field_mul_34eb0621.placed h) (X86.Code.F.X86_mul_b93ad682.placed h)

/-- `mul_base_unreduced`'s contract at its address in the program. -/
theorem mulBaseUnreduced [XHostV] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Mul_base_unreduced_c2f8be89.offset) MulBaseUnreduced.Pre MulBaseUnreduced.Post :=
  MulBaseUnreduced.spec (X86.Code.F.Mul_base_unreduced_c2f8be89.placed h)

/-- `memcpy`'s contract at its label in the program. -/
theorem memcpy [XHostV] (h : Host.prog = X86.Code.prog) : Spec (Labels.label "memcpy") Memcpy.Pre Memcpy.Post := by
  have hp := X86.Code.F.Memcpy.placed h
  have hs := Memcpy.spec hp
  rwa [← Nat.add_zero X86.Code.F.Memcpy.offset, ← hp.label X86.Code.F.Memcpy.entry_at] at hs

/-- `memset`'s contract at its label in the program. -/
theorem memset [XHostV] (h : Host.prog = X86.Code.prog) : Spec (Labels.label "memset") Memset.Pre Memset.Post := by
  have hp := X86.Code.F.Memset.placed h
  have hs := Memset.spec hp
  rwa [← Nat.add_zero X86.Code.F.Memset.offset, ← hp.label X86.Code.F.Memset.entry_at] at hs

/-- `verifier::hash::keccak_f`'s contract at its address in the program. -/
theorem keccakF [XHostV] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Hash_keccak_f_9e91eb10.offset) KeccakF.Pre KeccakF.Post :=
  KeccakF.spec (X86.Code.F.Hash_keccak_f_9e91eb10.placed h) (memcpy h)

/-- `keccak256::lanes::permute::<u64>`'s contract at its address in the program: the prover's Keccak-f[1600]. -/
theorem permute [XHostV] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Lanes_permute_d8b14267.offset) Permute.Pre Permute.Post :=
  Permute.spec (X86.Code.F.Lanes_permute_d8b14267.placed h)

/-- `keccak256::lanes::permute::<Avx2>`'s contract at its address in the program: four Keccak-f[1600] at once. -/
theorem permuteAvx2 [XHostV] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Lanes_permute_a37c7c33.offset) PermuteAvx2.Pre PermuteAvx2.Post :=
  PermuteAvx2.spec (X86.Code.F.Lanes_permute_a37c7c33.placed h)

/-- `keccak256::keccak_f`, a tail jump to `lanes::permute::<u64>`: its contract at its address in the program. -/
theorem keccak256KeccakF [XHostV] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Keccak256_keccak_f_eceb2b89.offset) Permute.Pre Permute.Post := by
  have hpp := X86.Code.F.Lanes_permute_d8b14267.placed h
  have hperm := permute h
  rw [← Nat.add_zero X86.Code.F.Lanes_permute_d8b14267.offset, ← hpp.label X86.Code.F.Lanes_permute_d8b14267.entry_at] at hperm
  have hk := (X86.Code.F.Keccak256_keccak_f_eceb2b89.placed h).1
  rw [show X86.Code.F.Keccak256_keccak_f_eceb2b89.code = (.label X86.Code.F.Keccak256_keccak_f_eceb2b89.sym : Directive) ::
    Sym.jmpD "_RINvNtCsdMKr2rK1sPb_9keccak2565lanes7permuteyEB4_" :: [] from rfl] at hk
  exact Sym.Spec.of_tail hk hperm

/-- The pool task of `lean_vm_core::tables::keccak_outputs`: its contract at its address in the program, its callees'
contracts (`memset`, `lanes::permute::<Avx2>`, `keccak256::keccak_f`) discharged. -/
theorem keccakOutputsTask [XHostV] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.New_call_b9e235f4.offset) KeccakOutputs.Pre KeccakOutputs.Post := by
  have hpa := Spec.at_entry (X86.Code.F.Lanes_permute_a37c7c33.placed h) X86.Code.F.Lanes_permute_a37c7c33.entry_at (permuteAvx2 h)
  have hkf := Spec.at_entry (X86.Code.F.Keccak256_keccak_f_eceb2b89.placed h) X86.Code.F.Keccak256_keccak_f_eceb2b89.entry_at
    (keccak256KeccakF h)
  exact KeccakOutputs.spec (X86.Code.F.New_call_b9e235f4.placed h) (memset h) hpa hkf

/-- `stable_parallel::block`, a block's range of indices: its contract at its address in the program. -/
theorem block [XHostV] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Stable_parallel_block_433b8b13.offset) Block.Pre Block.Post :=
  Block.spec (X86.Code.F.Stable_parallel_block_433b8b13.placed h)

/-- `AdditiveNttF64::twiddle`, an NTT twiddle: its contract at its address in the program. -/
theorem twiddle [XHostV] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Twiddle_df208b16.offset) Twiddle.Pre Twiddle.Post :=
  Twiddle.spec (X86.Code.F.Twiddle_df208b16.placed h)

/-- `lean_vm_core::gkr::known`, a binary search: its contract at its address in the program. -/
theorem gkrKnown [XHostV] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Gkr_known_f997f556.offset) GkrKnown.Pre GkrKnown.Post :=
  GkrKnown.spec (X86.Code.F.Gkr_known_f997f556.placed h)

/-- `merkle::hash_to_scalars::<F128>`, a digest as two scalars: its contract at its address in the program. -/
theorem hashToScalars [XHostV] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Merkle_hash_to_scalars_729d8cd6.offset) HashScalars.Pre HashScalars.Post :=
  HashScalars.spec (X86.Code.F.Merkle_hash_to_scalars_729d8cd6.placed h)

/-- `keccak_gkr::kernels::along`, a Keccak position along its row: its contract at its address in the program. -/
theorem along [XHostV] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Kernels_along_0a7fbf93.offset) Along.Pre Along.Post :=
  Along.spec (X86.Code.F.Kernels_along_0a7fbf93.placed h)

/-- `whir_lanes::row::<F128>`, a row of a lane matrix: its contract at its address in the program. -/
theorem whirRow [XHostV] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Whir_lanes_row_5dede984.offset) WhirRow.Pre WhirRow.Post :=
  WhirRow.spec (X86.Code.F.Whir_lanes_row_5dede984.placed h)

/-- `cpu::execute::Mem::cell`, a cell of the VM's memory: its contract at its address in the program. -/
theorem memCell [XHostV] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Cell_9a8a1c51.offset) MemCell.Pre MemCell.Post :=
  MemCell.spec (X86.Code.F.Cell_9a8a1c51.placed h)

/-- `lean_sphincs::scheme::path_range`, a layer's path among a signature's nodes: its contract at its address in the
program. -/
theorem pathRange [XHostV] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Scheme_path_range_62f08758.offset) PathRange.Pre PathRange.Post :=
  PathRange.spec (X86.Code.F.Scheme_path_range_62f08758.placed h)

/-- The pool task of `stable_parallel::filled::<F64>`: its contract at its address in the program. -/
theorem filledTask [XHostV] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.New_call_02b4ebba.offset) Filled.Pre Filled.Post :=
  Filled.spec (X86.Code.F.New_call_02b4ebba.placed h)

theorem filled16bTask [XHostV] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.New_call_bc1a32db.offset) Filled16b.Pre Filled16b.Post :=
  Filled16b.spec (X86.Code.F.New_call_bc1a32db.placed h)

/-- The pool task of `stable_parallel::filled::<[u8; 32]>`: its contract at its address in the program. -/
theorem filled32Task [XHostV] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.New_call_2d27f094.offset) Filled32.Pre Filled32.Post :=
  Filled32.spec (X86.Code.F.New_call_2d27f094.placed h)

/-- `whir_lanes::row::<F64>`, a row of a lane matrix: its contract at its address in the program. -/
theorem whirRow8 [XHostV] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Whir_lanes_row_47b037e3.offset) WhirRow8.Pre WhirRow8.Post :=
  WhirRow8.spec (X86.Code.F.Whir_lanes_row_47b037e3.placed h)

/-- `cpu::xi_form_base`, the batch's first bus power: its contract at its address in the program. -/
theorem xiFormBase [XHostV] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Cpu_xi_form_base_9c3ce6d9.offset) XiFormBase.Pre XiFormBase.Post :=
  XiFormBase.spec (X86.Code.F.Cpu_xi_form_base_9c3ce6d9.placed h)

/-- `isa::bytes::Reader::fill`, little-endian words from a byte reader: its contract at its address in the program. -/
theorem readerFill [XHostV] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Fill_28bc93f7.offset) ReaderFill.Pre ReaderFill.Post :=
  ReaderFill.spec (X86.Code.F.Fill_28bc93f7.placed h)

/-- `keccak::lanes_of_cells`, a Keccak state from its VM cells: its contract at its address in the program. -/
theorem lanesOfCells [XHostV] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Keccak_lanes_of_cells_4e45055c.offset) LanesOfCells.Pre LanesOfCells.Post :=
  LanesOfCells.spec (X86.Code.F.Keccak_lanes_of_cells_4e45055c.placed h)

/-- `keccak_gkr::Layer::state`, a segment's block of a layer: its contract at its address in the program. -/
theorem layerState [XHostV] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.State_81c6c04b.offset) LayerState.Pre LayerState.Post :=
  LayerState.spec (X86.Code.F.State_81c6c04b.placed h)

/-- `multilinear::partial::<F64>`, the last vector of a pass: its contract at its address in the program. -/
theorem partialF64 [XHostV] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Multilinear_partial_6cec9a6e.offset) Partial.Pre Partial.Post :=
  Partial.spec (X86.Code.F.Multilinear_partial_6cec9a6e.placed h)

/-- `multilinear::partial::<F128>`, the last vector of a pass: its contract at its address in the program. -/
theorem partialF128 [XHostV] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Multilinear_partial_5e18b88d.offset) Partial16.Pre Partial16.Post :=
  Partial16.spec (X86.Code.F.Multilinear_partial_5e18b88d.placed h)

/-- `keccak256::lanes::first_nonce`, the prover's grinding search: its contract at its address in the program, its
callees' contracts (`memset`, `memcpy`, `lanes::permute::<Avx2>`) discharged. -/
theorem firstNonce [XHostV] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Lanes_first_nonce_b25aaf49.offset) FirstNonce.Pre FirstNonce.Post := by
  have hpa := Spec.at_entry (X86.Code.F.Lanes_permute_a37c7c33.placed h) X86.Code.F.Lanes_permute_a37c7c33.entry_at (permuteAvx2 h)
  exact FirstNonce.spec (X86.Code.F.Lanes_first_nonce_b25aaf49.placed h) (memset h) (memcpy h) hpa

/-- `ProverState::sample`, the next challenge: its contract at its address in the program, `keccak256::keccak_f`'s
contract discharged. -/
theorem sample [XHostV] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Sample_373eccbb.offset) Sample.Pre Sample.Post := by
  have hkf := Spec.at_entry (X86.Code.F.Keccak256_keccak_f_eceb2b89.placed h) X86.Code.F.Keccak256_keccak_f_eceb2b89.entry_at
    (keccak256KeccakF h)
  exact Sample.spec (X86.Code.F.Sample_373eccbb.placed h) hkf

/-- `cpu::execute::hint_name`, a hint's name: its contract at its address in the program. -/
theorem hintName [XHostV] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Execute_hint_name_3cf3100f.offset) HintName.Pre HintName.Post :=
  HintName.spec (X86.Code.F.Execute_hint_name_3cf3100f.placed h)

/-- `[u128; 2]::map(gf2_64::reduce)`, two products reduced: its contract at its address in the program. -/
theorem reduceMap [XHostV] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Try_map_d5110cf3.offset) ReduceMap.Pre ReduceMap.Post :=
  ReduceMap.spec (X86.Code.F.Try_map_d5110cf3.placed h)

/-- `verifier::transcript::Sponge::new`, the transcript's first permutation: its contract at its address in the
program, its callees' contracts (`verifier::hash::keccak_f`, `memcpy`) discharged. -/
theorem spongeNew [XHostV] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.New_ddd642e3.offset) SpongeNew.Pre SpongeNew.Post := by
  have hkf := Spec.at_entry (X86.Code.F.Hash_keccak_f_9e91eb10.placed h) X86.Code.F.Hash_keccak_f_9e91eb10.entry_at (keccakF h)
  exact SpongeNew.spec (X86.Code.F.New_ddd642e3.placed h) hkf (memcpy h)

/-- `verifier::transcript::Sponge::duplex`, the pending scalars absorbed: its contract at its address in the program,
its callees' contracts (`memcpy`, `verifier::hash::keccak_f`) discharged. -/
theorem duplex [XHostV] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Duplex_e347ad61.offset) Duplex.Pre Duplex.Post := by
  have hkf := Spec.at_entry (X86.Code.F.Hash_keccak_f_9e91eb10.placed h) X86.Code.F.Hash_keccak_f_9e91eb10.entry_at (keccakF h)
  exact Duplex.spec (X86.Code.F.Duplex_e347ad61.placed h) hkf (memcpy h)

/-- `keccak256::Hasher::finalize`, the digest of the buffered bytes: its contract at its address in the program, its
callees' contracts (`memcpy`, `keccak256::keccak_f`) discharged. -/
theorem finalize [XHostV] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Finalize_1ce9c809.offset) Finalize.Pre Finalize.Post := by
  have hkf := Spec.at_entry (X86.Code.F.Keccak256_keccak_f_eceb2b89.placed h) X86.Code.F.Keccak256_keccak_f_eceb2b89.entry_at
    (keccak256KeccakF h)
  exact Finalize.spec (X86.Code.F.Finalize_1ce9c809.placed h) hkf (memcpy h)

/-- `keccak256::hash_from_state`, Keccak-256 of `data` from a state: its contract at its address in the program, its
callees' contracts (`memcpy`, `keccak256::keccak_f`) discharged. -/
theorem hashFromState [XHostV] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Keccak256_hash_from_state_5df1209d.offset) HashFromState.Pre HashFromState.Post := by
  have hkf := Spec.at_entry (X86.Code.F.Keccak256_keccak_f_eceb2b89.placed h) X86.Code.F.Keccak256_keccak_f_eceb2b89.entry_at
    (keccak256KeccakF h)
  exact HashFromState.spec (X86.Code.F.Keccak256_hash_from_state_5df1209d.placed h) hkf (memcpy h)

/-- `verifier::hash::keccak_hash`, Keccak-256 of `data`: its contract at its address in the program, its callees'
contracts (`memcpy`, `verifier::hash::keccak_f`) discharged. -/
theorem keccakHash [XHostV] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Hash_keccak_hash_82f82e2e.offset) KeccakHash.Pre KeccakHash.Post := by
  have hkf := Spec.at_entry (X86.Code.F.Hash_keccak_f_9e91eb10.placed h) X86.Code.F.Hash_keccak_f_9e91eb10.entry_at (keccakF h)
  exact KeccakHash.spec (X86.Code.F.Hash_keccak_hash_82f82e2e.placed h) hkf (memcpy h)

/-- `verifier::transcript::Sponge::sample`, the next challenge: its contract at its address in the program,
`Sponge::duplex`'s contract discharged. -/
theorem spongeSample [XHostV] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Sample_527dd245.offset) SpongeSample.Pre SpongeSample.Post := by
  have hdx := Spec.at_entry (X86.Code.F.Duplex_e347ad61.placed h) X86.Code.F.Duplex_e347ad61.entry_at (duplex h)
  exact SpongeSample.spec (X86.Code.F.Sample_527dd245.placed h) hdx

/-- `verifier::transcript::Sponge::absorb`, a pending scalar recorded: its contract at its address in the program,
`Sponge::duplex`'s contract discharged. -/
theorem spongeAbsorb [XHostV] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Absorb_c562d808.offset) SpongeAbsorb.Pre SpongeAbsorb.Post := by
  have hdx := Spec.at_entry (X86.Code.F.Duplex_e347ad61.placed h) X86.Code.F.Duplex_e347ad61.entry_at (duplex h)
  exact SpongeAbsorb.spec (X86.Code.F.Absorb_c562d808.placed h) hdx

/-- `verifier::transcript::Transcript::grind_check`, a grinding nonce checked: its contract at its address in the
program, `Sponge::absorb`'s and `Sponge::duplex`'s contracts discharged. -/
theorem grindCheck [XHostV] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Grind_check_b736ba0a.offset) GrindCheck.Pre GrindCheck.Post := by
  have hab := Spec.at_entry (X86.Code.F.Absorb_c562d808.placed h) X86.Code.F.Absorb_c562d808.entry_at (spongeAbsorb h)
  have hdx := Spec.at_entry (X86.Code.F.Duplex_e347ad61.placed h) X86.Code.F.Duplex_e347ad61.entry_at (duplex h)
  exact GrindCheck.spec (X86.Code.F.Grind_check_b736ba0a.placed h) hab hdx

/-- `lean_xmss::LayerSignature::read`, a layer signature decoded from a byte slice: its contract at its address in the
program, `memcpy`'s contract discharged. -/
theorem layerRead [XHostV] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Read_c1934bed.offset) LayerRead.Pre LayerRead.Post :=
  LayerRead.spec (X86.Code.F.Read_c1934bed.placed h) (memcpy h)

/-- `stable_pcs::whir_lanes::Folded::count`, the number of folded rows: its contract at its address in the program. -/
theorem foldedCount [XHostV] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Count_d1f9d08a.offset) FoldedCount.Pre FoldedCount.Post :=
  FoldedCount.spec (X86.Code.F.Count_d1f9d08a.placed h)

/-- `stable_pcs::whir_lanes::Lanes::count`: its contract at its address in the program, `Folded::count`'s contract
discharged. -/
theorem lanesCount [XHostV] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Count_549ee9b3.offset) LanesCount.Pre LanesCount.Post := by
  have hfc := Spec.at_entry (X86.Code.F.Count_d1f9d08a.placed h) X86.Code.F.Count_d1f9d08a.entry_at (foldedCount h)
  exact LanesCount.spec (X86.Code.F.Count_549ee9b3.placed h) hfc

/-- `stable_lean_vm_core::cpu::hints::WordMap::slot`, linear probing: its contract at its address in the program. -/
theorem wordMapSlot [XHostV] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Slot_a08c5409.offset) WordMapSlot.Pre WordMapSlot.Post :=
  WordMapSlot.spec (X86.Code.F.Slot_a08c5409.placed h)

/-- The pool task of `stable_lean_vm_core::cpu::layout::build`'s bytecode counters (`parallel::fill`): its contract at
its address in the program. -/
theorem fillCounts [XHostV] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.New_call_10801be7.offset) FillCounts.Pre FillCounts.Post :=
  FillCounts.spec (X86.Code.F.New_call_10801be7.placed h)

/-- `lean_xmss::wots::codeword`, a digest's codeword digits: its contract at its address in the program. -/
theorem wotsCodeword [XHostV] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Wots_codeword_4f51722f.offset) WotsCodeword.Pre WotsCodeword.Post :=
  WotsCodeword.spec (X86.Code.F.Wots_codeword_4f51722f.placed h)

/-- `stable_pcs::xmul::x_at::<F64>`, an entry of the additive NTT's twisted product: its contract at its address in the
program. -/
theorem xmulXAt [XHostV] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Xmul_x_at_940e32ff.offset) XmulXAt.Pre XmulXAt.Post :=
  XmulXAt.spec (X86.Code.F.Xmul_x_at_940e32ff.placed h)

/-- `stable_lean_vm_core::cpu::hints::WordMap::get`: its contract at its address in the program, `WordMap::slot`'s
contract discharged. -/
theorem wordMapGet [XHostV] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Get_19ec259b.offset) WordMapGet.Pre WordMapGet.Post := by
  have hs := Spec.at_entry (X86.Code.F.Slot_a08c5409.placed h) X86.Code.F.Slot_a08c5409.entry_at (wordMapSlot h)
  exact WordMapGet.spec (X86.Code.F.Get_19ec259b.placed h) hs

/-- `verifier::transcript::Transcript::skip_samples`: its contract at its address in the program, `Sponge::sample`'s
contract discharged. -/
theorem skipSamples [XHostV] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Skip_samples_42bcc216.offset) SkipSamples.Pre SkipSamples.Post := by
  have hs := Spec.at_entry (X86.Code.F.Sample_527dd245.placed h) X86.Code.F.Sample_527dd245.entry_at (spongeSample h)
  exact SkipSamples.spec (X86.Code.F.Skip_samples_42bcc216.placed h) hs

/-- `verifier::transcript::Transcript::next_scalar`, a stream scalar read and observed: its contract at its address in
the program, `Sponge::absorb`'s contract discharged. -/
theorem nextScalar [XHostV] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Next_scalar_de082897.offset) NextScalar.Pre NextScalar.Post := by
  have hab := Spec.at_entry (X86.Code.F.Absorb_c562d808.placed h) X86.Code.F.Absorb_c562d808.entry_at (spongeAbsorb h)
  exact NextScalar.spec (X86.Code.F.Next_scalar_de082897.placed h) hab

/-- `FiatShamirState::<F128>::absorb`, the prover's transcript recording a scalar: its contract at its address in the
program, `keccak256::keccak_f`'s contract discharged. -/
theorem fsAbsorb [XHostV] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Absorb_b294ecf2.offset) FsAbsorb.Pre FsAbsorb.Post := by
  have hkf := Spec.at_entry (X86.Code.F.Keccak256_keccak_f_eceb2b89.placed h) X86.Code.F.Keccak256_keccak_f_eceb2b89.entry_at
    (keccak256KeccakF h)
  exact FsAbsorb.spec (X86.Code.F.Absorb_b294ecf2.placed h) hkf

/-- `keccak256::Hasher::update`: its contract at its address in the program, `keccak_f`'s and `memcpy`'s contracts
discharged. -/
theorem hasherUpdate [XHostV] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Update_26e13f78.offset) HasherUpdate.Pre HasherUpdate.Post := by
  have hkf := Spec.at_entry (X86.Code.F.Keccak256_keccak_f_eceb2b89.placed h) X86.Code.F.Keccak256_keccak_f_eceb2b89.entry_at
    (keccak256KeccakF h)
  exact HasherUpdate.spec (X86.Code.F.Update_26e13f78.placed h) hkf (memcpy h)

/-- `memmove`, the program's own: its contract at its address in the program, `memcpy`'s contract discharged. -/
theorem memmove [XHostV] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Memmove.offset) Memmove.Pre Memmove.Post :=
  Memmove.spec (X86.Code.F.Memmove.placed h) (memcpy h)

/-- The pool task of `stable_keccak_gkr::witness::commit_states` (`parallel::chunks_mut`): its contract at its address
in the program, `memcpy`'s contract discharged. -/
theorem commitStatesTask [XHostV] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.New_call_32d0c18a.offset) CommitStatesTask.Pre CommitStatesTask.Post :=
  CommitStatesTask.spec (X86.Code.F.New_call_32d0c18a.placed h) (memcpy h)

/-- `stable_primitives::field::gf2_64::F64::inv`, Itoh-Tsujii: its contract at its address in the program. -/
theorem f64Inv [XHostV] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Inv_3a9d846e.offset) F64Inv.Pre F64Inv.Post :=
  F64Inv.spec (X86.Code.F.Inv_3a9d846e.placed h)

/-- `verifier::transcript::Transcript::skip_scalars`: its contract at its address in the program, `next_scalar`'s
contract discharged. -/
theorem skipScalars [XHostV] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Skip_scalars_b37c0158.offset) SkipScalars.Pre SkipScalars.Post := by
  have hns := Spec.at_entry (X86.Code.F.Next_scalar_de082897.placed h) X86.Code.F.Next_scalar_de082897.entry_at (nextScalar h)
  exact SkipScalars.spec (X86.Code.F.Skip_scalars_b37c0158.placed h) hns

/-- `verifier::transcript::Transcript::merkle_paths`, the next opening's paths with their shapes and positions
checked: its contract at its address in the program. -/
theorem merklePaths [XHostV] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Merkle_paths_ccc77754.offset) MerklePaths.Pre MerklePaths.Post :=
  MerklePaths.spec (X86.Code.F.Merkle_paths_ccc77754.placed h)

/-- `lean_sphincs::hash::th`, the tweakable hash: its contract at its address in the program, `memset`'s,
`Hasher::update`'s and `Hasher::finalize`'s contracts discharged. -/
theorem hashTh [XHostV] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Hash_th_f887c0e6.offset) HashTh.Pre HashTh.Post := by
  have hup := Spec.at_entry (X86.Code.F.Update_26e13f78.placed h) X86.Code.F.Update_26e13f78.entry_at (hasherUpdate h)
  have hfin := Spec.at_entry (X86.Code.F.Finalize_1ce9c809.placed h) X86.Code.F.Finalize_1ce9c809.entry_at (finalize h)
  exact HashTh.spec (X86.Code.F.Hash_th_f887c0e6.placed h) (memset h) hup hfin

/-- `lean_xmss::hash::hasher`, the prefixed hasher of a parameter and a tweak: its contract at its address in the
program, `memset`'s, `Hasher::update`'s and `memcpy`'s contracts discharged. -/
theorem hashHasher [XHostV] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Hash_hasher_0cede920.offset) HashHasher.Pre HashHasher.Post := by
  have hup := Spec.at_entry (X86.Code.F.Update_26e13f78.placed h) X86.Code.F.Update_26e13f78.entry_at (hasherUpdate h)
  exact HashHasher.spec (X86.Code.F.Hash_hasher_0cede920.placed h) (memset h) hup (memcpy h)

/-- `verifier::field::clmul_low`, the low half of a carry-less product: its contract at its address in the program. -/
theorem clmulLow [XHostV] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Field_clmul_low_9a83680f.offset) ClmulLow.Pre ClmulLow.Post :=
  ClmulLow.spec (X86.Code.F.Field_clmul_low_9a83680f.placed h)

/-- `stable_pcs::ntt::butterfly`, `forward` over a pair of rows: its contract at its address in the program. -/
theorem nttButterfly [XHostV] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Ntt_butterfly_924a78d6.offset) NttButterfly.Pre NttButterfly.Post :=
  NttButterfly.spec (X86.Code.F.Ntt_butterfly_924a78d6.placed h)

/-- The pool task of `FiatShamirState::grind_from`'s search (`parallel::find_first`): its contract at its address in
the program, `stable_parallel::block`'s and `keccak256::lanes::first_nonce`'s contracts discharged. -/
theorem grindTask [XHostV] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.New_call_6d209e4f.offset) GrindTask.Pre GrindTask.Post := by
  have hb := Spec.at_entry (X86.Code.F.Stable_parallel_block_433b8b13.placed h) X86.Code.F.Stable_parallel_block_433b8b13.entry_at
    (block h)
  have hf := Spec.at_entry (X86.Code.F.Lanes_first_nonce_b25aaf49.placed h) X86.Code.F.Lanes_first_nonce_b25aaf49.entry_at (firstNonce h)
  exact GrindTask.spec (X86.Code.F.New_call_6d209e4f.placed h) hb hf

/-- `stable_primitives::field::lanes::x86::Acc8::reduce`: its contract at its address in the program. -/
theorem accReduce [XHostV] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Reduce_52eedc55.offset) AccReduce.Pre AccReduce.Post :=
  AccReduce.spec (X86.Code.F.Reduce_52eedc55.placed h)

/-- `stable_primitives::field::lanes::x86::F128x8::mul_unreduced`, eight Karatsuba products: its contract at its
address in the program. -/
theorem mulUnreduced [XHostV] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Mul_unreduced_f67eb49f.offset) MulUnreduced.Pre MulUnreduced.Post :=
  MulUnreduced.spec (X86.Code.F.Mul_unreduced_f67eb49f.placed h)

/-- `lean_xmss::hash::th`: its contract at its address in the program, `hash::hasher`'s, `Hasher::update`'s and
`Hasher::finalize`'s contracts discharged. -/
theorem xmssTh [XHostV] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Hash_th_f3ef5305.offset) XmssTh.Pre XmssTh.Post := by
  have hhs := Spec.at_entry (X86.Code.F.Hash_hasher_0cede920.placed h) X86.Code.F.Hash_hasher_0cede920.entry_at (hashHasher h)
  have hup := Spec.at_entry (X86.Code.F.Update_26e13f78.placed h) X86.Code.F.Update_26e13f78.entry_at (hasherUpdate h)
  have hfin := Spec.at_entry (X86.Code.F.Finalize_1ce9c809.placed h) X86.Code.F.Finalize_1ce9c809.entry_at (finalize h)
  exact XmssTh.spec (X86.Code.F.Hash_th_f3ef5305.placed h) hhs hup hfin

/-- `lean_xmss::wots::message_digest`: its contract at its address in the program, `hash::hasher`'s,
`Hasher::update`'s and `Hasher::finalize`'s contracts discharged. -/
theorem wotsMessageDigest [XHostV] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Wots_message_digest_73f34978.offset) WotsMessageDigest.Pre WotsMessageDigest.Post := by
  have hhs := Spec.at_entry (X86.Code.F.Hash_hasher_0cede920.placed h) X86.Code.F.Hash_hasher_0cede920.entry_at (hashHasher h)
  have hup := Spec.at_entry (X86.Code.F.Update_26e13f78.placed h) X86.Code.F.Update_26e13f78.entry_at (hasherUpdate h)
  have hfin := Spec.at_entry (X86.Code.F.Finalize_1ce9c809.placed h) X86.Code.F.Finalize_1ce9c809.entry_at (finalize h)
  exact WotsMessageDigest.spec (X86.Code.F.Wots_message_digest_73f34978.placed h) hhs hup hfin

/-- `verifier::da::digest`, LeanDA's root digest: its contract at its address in the program, `keccak_hash`'s,
`Sponge::new`'s, `memcpy`'s, `Sponge::absorb`'s, `Sponge::duplex`'s and `Sponge::sample`'s contracts discharged. -/
theorem daDigest [XHostV] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Da_digest_f98daad0.offset) DaDigest.Pre DaDigest.Post := by
  have hkh := Spec.at_entry (X86.Code.F.Hash_keccak_hash_82f82e2e.placed h) X86.Code.F.Hash_keccak_hash_82f82e2e.entry_at (keccakHash h)
  have hnw := Spec.at_entry (X86.Code.F.New_ddd642e3.placed h) X86.Code.F.New_ddd642e3.entry_at (spongeNew h)
  have hab := Spec.at_entry (X86.Code.F.Absorb_c562d808.placed h) X86.Code.F.Absorb_c562d808.entry_at (spongeAbsorb h)
  have hdx := Spec.at_entry (X86.Code.F.Duplex_e347ad61.placed h) X86.Code.F.Duplex_e347ad61.entry_at (duplex h)
  have hsm := Spec.at_entry (X86.Code.F.Sample_527dd245.placed h) X86.Code.F.Sample_527dd245.entry_at (spongeSample h)
  exact DaDigest.spec (X86.Code.F.Da_digest_f98daad0.placed h) hkh hnw (memcpy h) hab hdx hsm

/-- `stable_keccak_gkr::witness::transpose64`, a 64 by 64 bit matrix transposed in place: its contract at its address
in the program. -/
theorem transpose64 [XHostV] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Witness_transpose64_595313c2.offset) Transpose64.Pre Transpose64.Post :=
  Transpose64.spec (X86.Code.F.Witness_transpose64_595313c2.placed h)

/-- `stable_pcs::stack_open::basis::Projection::end_run`: its contract at its address in the program,
`F128x8::mul_unreduced`'s contract discharged. -/
theorem endRun [XHostV] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.End_run_6e55a72e.offset) EndRun.Pre EndRun.Post := by
  have hm := Spec.at_entry (X86.Code.F.Mul_unreduced_f67eb49f.placed h) X86.Code.F.Mul_unreduced_f67eb49f.entry_at (mulUnreduced h)
  exact EndRun.spec (X86.Code.F.End_run_6e55a72e.placed h) hm

/-- `isa::program::g_pow`, `g^e` from two tables and a product: its contract at its address in the program,
`verifier::field::clmul_low`'s contract discharged. -/
theorem gPow [XHostV] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Program_g_pow_e150fc98.offset) GPow.Pre GPow.Post := by
  have hc := Spec.at_entry (X86.Code.F.Field_clmul_low_9a83680f.placed h) X86.Code.F.Field_clmul_low_9a83680f.entry_at (clmulLow h)
  exact GPow.spec (X86.Code.F.Program_g_pow_e150fc98.placed h) hc

/-- `stable_pcs::xmul::x_at::<F128>`: its contract at its address in the program, `[u128; 2]::try_map`'s contract
discharged. -/
theorem xmulXAtF128 [XHostV] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Xmul_x_at_5fe99578.offset) XmulXAtF128.Pre XmulXAtF128.Post := by
  have htm := Spec.at_entry (X86.Code.F.Try_map_d5110cf3.placed h) X86.Code.F.Try_map_d5110cf3.entry_at (reduceMap h)
  exact XmulXAtF128.spec (X86.Code.F.Xmul_x_at_5fe99578.placed h) htm

/-- `stable_keccak_gkr::kernels::field_map`, eight images spread into sixteen byte maps: its contract at its address in
the program. -/
theorem kernelsFieldMap [XHostV] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Kernels_field_map_4c89e21b.offset) FieldMap.Pre FieldMap.Post :=
  FieldMap.spec (X86.Code.F.Kernels_field_map_4c89e21b.placed h)

/-- The pool task of `stable_pcs::ntt::written` in `AdditiveNttF64::encode` (`map_collect` of 4096-word items): its
contract at its address in the program, `memset`'s and `memcpy`'s contracts discharged. -/
theorem writtenTask [XHostV] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.New_call_9b5348ec.offset) WrittenTask.Pre WrittenTask.Post :=
  WrittenTask.spec (X86.Code.F.New_call_9b5348ec.placed h) (memset h) (memcpy h)

/-- The pool task of `StableProver::dot_rows` (`parallel::map_collect`): its contract at its address in the program,
`[u128; 2]::try_map`'s contract discharged. -/
theorem dotRowsTask [XHostV] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.New_call_69122d05.offset) DotRowsTask.Pre DotRowsTask.Post := by
  have htm := Spec.at_entry (X86.Code.F.Try_map_d5110cf3.placed h) X86.Code.F.Try_map_d5110cf3.entry_at (reduceMap h)
  exact DotRowsTask.spec (X86.Code.F.New_call_69122d05.placed h) htm

/-- The pool task of `stable_lean_vm_core::constraints::fold_state` (`parallel::chunks_mut`): its contract at its
address in the program, `F128x8::mul_unreduced`'s and `Acc8::reduce`'s contracts discharged. -/
theorem foldStateTask [XHostV] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.New_call_f5c4ae36.offset) FoldStateTask.Pre FoldStateTask.Post := by
  have hm := Spec.at_entry (X86.Code.F.Mul_unreduced_f67eb49f.placed h) X86.Code.F.Mul_unreduced_f67eb49f.entry_at (mulUnreduced h)
  have hr := Spec.at_entry (X86.Code.F.Reduce_52eedc55.placed h) X86.Code.F.Reduce_52eedc55.entry_at (accReduce h)
  exact FoldStateTask.spec (X86.Code.F.New_call_f5c4ae36.placed h) hm hr

/-- `stable_primitives::field::dot`, `sum_i a[i] b[i]` reduced once: its contract at its address in the program,
`F128x8::mul_unreduced`'s and `field::mul`'s contracts discharged. -/
theorem fieldDot [XHostV] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Field_dot_132b9ce2.offset) FieldDot.Pre FieldDot.Post := by
  have hm := Spec.at_entry (X86.Code.F.Mul_unreduced_f67eb49f.placed h) X86.Code.F.Mul_unreduced_f67eb49f.entry_at (mulUnreduced h)
  have hf := Spec.at_entry (X86.Code.F.Field_mul_34eb0621.placed h) X86.Code.F.Field_mul_34eb0621.entry_at (fieldMul h)
  exact FieldDot.spec (X86.Code.F.Field_dot_132b9ce2.placed h) hm hf

/-- `F128x8::mul_base_unreduced` with its frame and the callee-saved registers, for callers that keep state across it:
its contract at its address in the program. -/
theorem mulBaseUnreducedS [XHostV] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Mul_base_unreduced_c2f8be89.offset) MulBaseUnreduced.Pre MbuFrame.PostS :=
  MbuFrame.spec (X86.Code.F.Mul_base_unreduced_c2f8be89.placed h)

/-- `stable_primitives::multilinear::SplitEq::lanes`, eight `eq` values: its contract at its address in the program,
`partial::<F128>`'s, `F128x8::mul_unreduced`'s and `Acc8::reduce`'s contracts discharged. -/
theorem splitEqLanes [XHostV] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Lanes_1083684c.offset) SplitEqLanes.Pre SplitEqLanes.Post :=
  SplitEqLanes.spec (X86.Code.F.Lanes_1083684c.placed h)
    (Spec.at_entry (X86.Code.F.Multilinear_partial_5e18b88d.placed h) X86.Code.F.Multilinear_partial_5e18b88d.entry_at
      (partialF128 h))
    (Spec.at_entry (X86.Code.F.Mul_unreduced_f67eb49f.placed h) X86.Code.F.Mul_unreduced_f67eb49f.entry_at (mulUnreduced h))
    (Spec.at_entry (X86.Code.F.Reduce_52eedc55.placed h) X86.Code.F.Reduce_52eedc55.entry_at (accReduce h))

/-- `__rust_alloc`: its contract at its address in the program, libc's `malloc` and `posix_memalign` assumed. -/
theorem rustAlloc [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Rustc_rust_alloc_f38707ec.offset) RustAlloc.Pre RustAlloc.Post :=
  RustAlloc.spec (X86.Code.F.Rustc_rust_alloc_f38707ec.placed h) hlibc.malloc hlibc.posixMemalign

/-- `drop_glue::<whir_lanes::Lanes>`: its contract at its address in the program, libc's `free` assumed. -/
theorem lanesDrop [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Ptr_drop_glue_48157cda.offset) LanesDrop.Pre LanesDrop.Post :=
  LanesDrop.spec (X86.Code.F.Ptr_drop_glue_48157cda.placed h) hlibc.free

/-- The pool task of `stable_lean_vm_core::gkr::products` (`parallel::map_collect`): its contract at its address in the
program, `gkr::known`'s, `F128x8::mul_unreduced`'s and `Acc8::reduce`'s contracts discharged. -/
theorem productsTask [XHostV] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.New_call_9e4341ad.offset) ProductsTask.Pre ProductsTask.Post :=
  ProductsTask.spec (X86.Code.F.New_call_9e4341ad.placed h)
    (Spec.at_entry (X86.Code.F.Gkr_known_f997f556.placed h) X86.Code.F.Gkr_known_f997f556.entry_at (gkrKnown h))
    (Spec.at_entry (X86.Code.F.Mul_unreduced_f67eb49f.placed h) X86.Code.F.Mul_unreduced_f67eb49f.entry_at (mulUnreduced h))
    (Spec.at_entry (X86.Code.F.Reduce_52eedc55.placed h) X86.Code.F.Reduce_52eedc55.entry_at (accReduce h))

/-- `__rust_alloc_zeroed`: its contract at its address in the program, libc's `calloc` and `posix_memalign` assumed,
`memset`'s contract discharged. -/
theorem rustAllocZeroed [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Rustc_rust_alloc_zeroed_9edba4aa.offset) AllocZeroed.Pre AllocZeroed.Post :=
  AllocZeroed.spec (X86.Code.F.Rustc_rust_alloc_zeroed_9edba4aa.placed h) hlibc.calloc hlibc.posixMemalign (memset h)

/-- The pool task of `layout::build`'s cells pass (`map_reduce_chunks_mut` over three `F64` buffers): its contract
at its address in the program, `stable_parallel::block`'s contract discharged. -/
theorem cellsTask [XHostV] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.New_call_f0940e8a.offset) CellsTask.Pre CellsTask.Post :=
  CellsTask.spec (X86.Code.F.New_call_f0940e8a.placed h)
    (Spec.at_entry (X86.Code.F.Stable_parallel_block_433b8b13.placed h) X86.Code.F.Stable_parallel_block_433b8b13.entry_at (block h))

/-- `stable_primitives::field::g_pow`, a tail jump to `isa::program::g_pow`: its contract at its address in the
program, the target's contract. -/
theorem fieldGPow [XHostV] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Field_g_pow_4c6df8db.offset) GPow.Pre GPow.Post := by
  have hk := (X86.Code.F.Field_g_pow_4c6df8db.placed h).1
  rw [show X86.Code.F.Field_g_pow_4c6df8db.code = (.label X86.Code.F.Field_g_pow_4c6df8db.sym : Directive) ::
    Sym.jmpD "_RNvNtCsbGroKH0PH6o_3isa7program5g_pow" :: [] from rfl] at hk
  exact Sym.Spec.of_tail hk
    (Spec.at_entry (X86.Code.F.Program_g_pow_e150fc98.placed h) X86.Code.F.Program_g_pow_e150fc98.entry_at (gPow h))

/-- `__rust_realloc`: its contract at its address in the program, libc's `realloc`, `posix_memalign` and `free` assumed,
`memcpy`'s contract discharged. -/
theorem rustRealloc [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Rustc_rust_realloc_db82aac5.offset) Realloc.Pre Realloc.Post :=
  Realloc.spec (X86.Code.F.Rustc_rust_realloc_db82aac5.placed h) hlibc.realloc hlibc.posixMemalign (memcpy h) hlibc.free

/-- The drop glue of `(Vec<F128>, Vec<Range>)`, two vectors freed: its contract at its address in the program,
libc's `free` assumed. -/
theorem dropVec2_11 [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Ptr_drop_glue_b5b0efbc.offset) DropVec2.Pre DropVec2.Post :=
  DropVec2.spec (X86.Code.F.Ptr_drop_glue_b5b0efbc.placed h) rfl rfl hlibc.free

/-- The drop glue of `WhirConfig`, two vectors freed: its contract at its address in the program,
libc's `free` assumed. -/
theorem dropVec2_22 [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Ptr_drop_glue_93b5a979.offset) DropVec2.Pre DropVec2.Post :=
  DropVec2.spec (X86.Code.F.Ptr_drop_glue_93b5a979.placed h) DropVec2.a22 DropVec2.b22 hlibc.free

/-- The drop glue of `Summary`, two vectors freed: its contract at its address in the program,
libc's `free` assumed. -/
theorem dropVec2_3 [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Ptr_drop_glue_5ec22824.offset) DropVec2.Pre DropVec2.Post :=
  DropVec2.spec (X86.Code.F.Ptr_drop_glue_5ec22824.placed h) DropVec2.a3 DropVec2.b3 hlibc.free

/-- The drop glue of `AggregateClaims`, two vectors freed: its contract at its address in the program,
libc's `free` assumed. -/
theorem dropVec2_8 [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Ptr_drop_glue_be10d26f.offset) DropVec2.Pre DropVec2.Post :=
  DropVec2.spec (X86.Code.F.Ptr_drop_glue_be10d26f.placed h) DropVec2.a8 DropVec2.b8 hlibc.free

/-- The drop glue of `Trace`, seven vectors freed: its contract at its address in the program, libc's `free` assumed. -/
theorem dropFields_12 [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Ptr_drop_glue_72617f71.offset) (DropFields.Pre DropFields.trace)
      (DropFields.Post DropFields.trace) :=
  DropFields.spec (X86.Code.F.Ptr_drop_glue_72617f71.placed h) DropFields.trace_ok hlibc.free

/-- The drop glue of `[Region; 2]`, eight vectors freed: its contract at its address in the program, libc's `free`
assumed. -/
theorem dropFields_5 [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Ptr_drop_glue_e10e0473.offset) (DropFields.Pre DropFields.regions)
      (DropFields.Post DropFields.regions) :=
  DropFields.spec (X86.Code.F.Ptr_drop_glue_e10e0473.placed h) DropFields.regions_ok hlibc.free

/-- The pool task of `stable_pcs::whir_induce::induce_basis` (closure #1, `parallel::chunks_mut`): its contract at its
address in the program, `field::axpy`'s, `F128x8::mul_base_unreduced`'s (with its frame) and `Acc8::reduce`'s contracts
discharged. -/
theorem induceBasisTask [XHostV] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.New_call_def13893.offset) InduceBasisTask.Pre InduceBasisTask.Post :=
  InduceBasisSpec.spec (X86.Code.F.New_call_def13893.placed h)
    (Spec.at_entry (X86.Code.F.Field_axpy_9a733bc7.placed h) X86.Code.F.Field_axpy_9a733bc7.entry_at (fieldAxpy h))
    (Spec.at_entry (X86.Code.F.Mul_base_unreduced_c2f8be89.placed h) X86.Code.F.Mul_base_unreduced_c2f8be89.entry_at
      (mulBaseUnreducedS h))
    (Spec.at_entry (X86.Code.F.Reduce_52eedc55.placed h) X86.Code.F.Reduce_52eedc55.entry_at (accReduce h))

/-- `stable_keccak_gkr::table::Summand::pair`: its contract at its address in the program, `kernels::along`'s,
`F128x8::mul_unreduced`'s, `Acc8::reduce`'s and `memcpy`'s contracts discharged. -/
theorem summandPair [XHostV] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Pair_5591b055.offset) (fun m => PairModel.Pre m ∧ PairSteps.Apt m) PairModel.Post :=
  PairSpec.spec (X86.Code.F.Pair_5591b055.placed h)
    (Spec.at_entry (X86.Code.F.Kernels_along_0a7fbf93.placed h) X86.Code.F.Kernels_along_0a7fbf93.entry_at (along h))
    (Spec.at_entry (X86.Code.F.Mul_unreduced_f67eb49f.placed h) X86.Code.F.Mul_unreduced_f67eb49f.entry_at (mulUnreduced h))
    (Spec.at_entry (X86.Code.F.Reduce_52eedc55.placed h) X86.Code.F.Reduce_52eedc55.entry_at (accReduce h))
    (memcpy h)

/-- The pool task of `stable_lean_vm_core::constraints::expand` (`map_collect`): its contract at its address in the
program, `partial::<F64>`'s, `F128x8::mul_base_unreduced`'s (with its frame) and `Acc8::reduce`'s contracts
discharged. -/
theorem expandTask [XHostV] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.New_call_50580ca7.offset) ExpandModel.Pre ExpandModel.Post :=
  ExpandSpec.spec (X86.Code.F.New_call_50580ca7.placed h)
    (Spec.at_entry (X86.Code.F.Multilinear_partial_6cec9a6e.placed h) X86.Code.F.Multilinear_partial_6cec9a6e.entry_at (partialF64 h))
    (Spec.at_entry (X86.Code.F.Mul_base_unreduced_c2f8be89.placed h) X86.Code.F.Mul_base_unreduced_c2f8be89.entry_at
      (mulBaseUnreducedS h))
    (Spec.at_entry (X86.Code.F.Reduce_52eedc55.placed h) X86.Code.F.Reduce_52eedc55.entry_at (accReduce h))

/-- The pool task of `stable_primitives::field::g_powers`: its contract at its address in the program, `g_pow`'s
contract discharged. -/
theorem gPowersTask [XHostV] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.New_call_390ccfe5.offset) GPowersTask.Pre GPowersTask.Post :=
  GPowersTask.spec (X86.Code.F.New_call_390ccfe5.placed h)
    (Spec.at_entry (X86.Code.F.Program_g_pow_e150fc98.placed h) X86.Code.F.Program_g_pow_e150fc98.entry_at (gPow h))

/-- `[F128]::to_vec` at length 2: its contract at its address in the program, given a `malloc` that succeeds. -/
theorem toVec [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.To_vec_48c7530f.offset) ToVec.Pre ToVec.Post :=
  ToVec.spec (X86.Code.F.To_vec_48c7530f.placed h) hlibc.mallocOk

/-- `statement::claim_cells`: its contract at its address in the program, given a `malloc` that succeeds. -/
theorem claimCells [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Statement_claim_cells_4b72d3d4.offset) ClaimCells.Pre ClaimCells.Post :=
  ClaimCells.spec (X86.Code.F.Statement_claim_cells_4b72d3d4.placed h) hlibc.mallocOk

/-- `cpu::execute::fault` (`Box::new`): its contract at its address in the program, given a `malloc` that
succeeds. -/
theorem execFault [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Execute_fault_890cbd70.offset) ExecFault.Pre ExecFault.Post :=
  ExecFault.spec (X86.Code.F.Execute_fault_890cbd70.placed h) hlibc.mallocOk

/-- `stable_primitives::field::lanes::x86::transpose_bytes`, a 16 by 64 byte transpose: its contract at its address in
the program, `memcpy`'s contract discharged. -/
theorem transposeBytes [XHostV] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.X86_transpose_bytes_83be3869.offset) TransposeBytes.Pre TransposeBytes.Post :=
  TransposeBytes.spec (X86.Code.F.X86_transpose_bytes_83be3869.placed h) (memcpy h)

/-- `stable_keccak_gkr::kernels::embed_run`: its contract at its address in the program, `memcpy`'s contract
discharged. -/
theorem embedRun [XHostV] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Kernels_embed_run_82bfd8a1.offset) EmbedRun.Pre EmbedRun.Post :=
  EmbedRun.spec (X86.Code.F.Kernels_embed_run_82bfd8a1.placed h) (memcpy h)

/-- `cpu::execute::word_at`, a frame's word or a boxed fault: its contract at its address in the program, given a
`malloc` that succeeds. -/
theorem wordAt [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Execute_word_at_435558bc.offset) WordAt.Pre WordAt.Post :=
  WordAt.spec (X86.Code.F.Execute_word_at_435558bc.placed h)
    (Spec.at_entry (X86.Code.F.Cell_9a8a1c51.placed h) X86.Code.F.Cell_9a8a1c51.entry_at (memCell h))
    (Spec.at_entry (X86.Code.F.Execute_fault_890cbd70.placed h) X86.Code.F.Execute_fault_890cbd70.entry_at (execFault h hlibc))

/-- `aggregation::statement::list_split`: its contract at its address in the program, given a `malloc` that succeeds,
`g_pow`'s contract discharged. -/
theorem listSplit [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Statement_list_split_51ac7473.offset) ListSplit.Pre ListSplit.Post :=
  ListSplit.spec (X86.Code.F.Statement_list_split_51ac7473.placed h) hlibc.mallocOk
    (Spec.at_entry (X86.Code.F.Field_g_pow_4c6df8db.placed h) X86.Code.F.Field_g_pow_4c6df8db.entry_at (fieldGPow h))

/-- `stable_lean_vm_core::gkr::add_message`, `acc[i] += message[i]` over a group: its contract at its address in the
program, `F128x8::mul_unreduced`'s and `Acc8::reduce`'s contracts discharged. -/
theorem gkrAddMessage [XHostV] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Gkr_add_message_d8ca4e3e.offset) GkrMsgModel.Pre GkrMsgModel.Post :=
  GkrMsgSpec.spec (X86.Code.F.Gkr_add_message_d8ca4e3e.placed h)
    (Spec.at_entry (X86.Code.F.Mul_unreduced_f67eb49f.placed h) X86.Code.F.Mul_unreduced_f67eb49f.entry_at (mulUnreduced h))
    (Spec.at_entry (X86.Code.F.Reduce_52eedc55.placed h) X86.Code.F.Reduce_52eedc55.entry_at (accReduce h))

/-- `AdditiveNttF64::transform_in_cache`, the NTT's in-cache layers, recursive: its contract at its address in the
program. -/
theorem transformInCache [XHostV] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Transform_in_cache_c61cfb78.offset) TransformCache.Pre TransformCache.Post :=
  TransformCache.spec (X86.Code.F.Transform_in_cache_c61cfb78.placed h)
    (Spec.at_entry (X86.Code.F.Twiddle_df208b16.placed h) X86.Code.F.Twiddle_df208b16.entry_at (twiddle h))
    (Spec.at_entry (X86.Code.F.Ntt_butterfly_924a78d6.placed h) X86.Code.F.Ntt_butterfly_924a78d6.entry_at (nttButterfly h))

/-- `__rust_alloc` with a nonnull result, given a `malloc` and a `posix_memalign` that succeed. -/
theorem rustAllocNN [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Rustc_rust_alloc_f38707ec.offset) RustAlloc.Pre (MallocKit.NonNull RustAlloc.Post) :=
  RustAllocNN.spec (X86.Code.F.Rustc_rust_alloc_f38707ec.placed h) hlibc.mallocOk hlibc.posixMemalignOk

/-- `__rust_alloc_zeroed` with a nonnull result, given a `calloc` and a `posix_memalign` that succeed. -/
theorem rustAllocZeroedNN [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Rustc_rust_alloc_zeroed_9edba4aa.offset) AllocZeroed.Pre
      (MallocKit.NonNull AllocZeroed.Post) :=
  AllocZeroedNN.spec (X86.Code.F.Rustc_rust_alloc_zeroed_9edba4aa.placed h) hlibc.callocOk hlibc.posixMemalignOk (memset h)

/-- `vec![0u8; n]`: its contract at its address in the program, given allocators that succeed. -/
theorem fromElemU8 [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Vec_from_elem_global_bcfacf79.offset) FromElemU8.Pre FromElemU8.Post :=
  FromElemU8.spec (X86.Code.F.Vec_from_elem_global_bcfacf79.placed h)
    (Spec.at_entry (X86.Code.F.Rustc_rust_alloc_zeroed_9edba4aa.placed h) X86.Code.F.Rustc_rust_alloc_zeroed_9edba4aa.entry_at
      (rustAllocZeroedNN h hlibc))

/-- `vec![0u64; n]`: its contract at its address in the program, given allocators that succeed. -/
theorem fromElemU64 [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Vec_from_elem_global_cd222801.offset) FromElemU64.Pre FromElemU64.Post :=
  FromElemU64.spec (X86.Code.F.Vec_from_elem_global_cd222801.placed h)
    (Spec.at_entry (X86.Code.F.Rustc_rust_alloc_zeroed_9edba4aa.placed h) X86.Code.F.Rustc_rust_alloc_zeroed_9edba4aa.entry_at
      (rustAllocZeroedNN h hlibc))

/-- `Vec<F128>::clone`: its contract at its address in the program, given allocators that succeed, `memcpy`'s
contract discharged. -/
theorem vecClone [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Clone_07e8bec9.offset) VecClone.Pre VecClone.Post :=
  VecClone.spec (X86.Code.F.Clone_07e8bec9.placed h)
    (Spec.at_entry (X86.Code.F.Rustc_rust_alloc_f38707ec.placed h) X86.Code.F.Rustc_rust_alloc_f38707ec.entry_at
      (rustAllocNN h hlibc)) (memcpy h)

/-- `vec![e; n]` for `usize` (`e` zero or all ones): its contract at its address in the program, given allocators
that succeed. -/
theorem fromElemUsize [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Vec_from_elem_global_420bc056.offset) FromElemUsize.Pre FromElemUsize.Post :=
  FromElemUsize.spec (X86.Code.F.Vec_from_elem_global_420bc056.placed h)
    (Spec.at_entry (X86.Code.F.Rustc_rust_alloc_zeroed_9edba4aa.placed h) X86.Code.F.Rustc_rust_alloc_zeroed_9edba4aa.entry_at
      (rustAllocZeroedNN h hlibc))
    (Spec.at_entry (X86.Code.F.Rustc_rust_alloc_f38707ec.placed h) X86.Code.F.Rustc_rust_alloc_f38707ec.entry_at
      (rustAllocNN h hlibc))

/-- `vec![e; n]` for `[u8; 32]`: its contract at its address in the program, given allocators that succeed. -/
theorem fromElemB32 [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Vec_from_elem_global_e0acb8c1.offset) FromElemB32.Pre FromElemB32.Post :=
  FromElemB32.spec (X86.Code.F.Vec_from_elem_global_e0acb8c1.placed h)
    (Spec.at_entry (X86.Code.F.Rustc_rust_alloc_f38707ec.placed h) X86.Code.F.Rustc_rust_alloc_f38707ec.entry_at
      (rustAllocNN h hlibc))

/-- `vec![F128Unreduced::ZERO; n]`: its contract at its address in the program, given allocators that succeed. -/
theorem fromElemZ [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.From_elem_454346b3.offset) FromElemZ.Pre FromElemZ.Post :=
  FromElemZ.spec (X86.Code.F.From_elem_454346b3.placed h)
    (Spec.at_entry (X86.Code.F.Rustc_rust_alloc_f38707ec.placed h) X86.Code.F.Rustc_rust_alloc_f38707ec.entry_at
      (rustAllocNN h hlibc))

/-- `field::powers`: its contract at its address in the program, given a `malloc` that succeeds, `field::mul`'s
contract discharged. -/
theorem fieldPowers [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Field_powers_c14b1e57.offset) FieldPowers.Pre FieldPowers.Post :=
  FieldPowers.spec (X86.Code.F.Field_powers_c14b1e57.placed h) hlibc.mallocOk
    (Spec.at_entry (X86.Code.F.Field_mul_34eb0621.placed h) X86.Code.F.Field_mul_34eb0621.entry_at (fieldMul h))

/-- `ExecError::new`: its contract at its address in the program, given allocators that succeed, `memcpy`'s contract
discharged. -/
theorem execErrorNew [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.New_d537d7ad.offset) ExecErrorNew.Pre ExecErrorNew.Post :=
  ExecErrorNew.spec (X86.Code.F.New_d537d7ad.placed h)
    (Spec.at_entry (X86.Code.F.Rustc_rust_alloc_f38707ec.placed h) X86.Code.F.Rustc_rust_alloc_f38707ec.entry_at
      (rustAllocNN h hlibc)) (memcpy h)

/-- `cpu::execute::k_word_at`, a frame's word that must lie in `K`: its contract at its address in the program, given a
`malloc` that succeeds. -/
theorem kWordAt [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Execute_k_word_at_8244f796.offset) KWordAt.Pre KWordAt.Post :=
  KWordAt.spec (X86.Code.F.Execute_k_word_at_8244f796.placed h)
    (Spec.at_entry (X86.Code.F.Execute_word_at_435558bc.placed h) X86.Code.F.Execute_word_at_435558bc.entry_at (wordAt h hlibc))
    (Spec.at_entry (X86.Code.F.Execute_fault_890cbd70.placed h) X86.Code.F.Execute_fault_890cbd70.entry_at (execFault h hlibc))

/-- `stable_lean_vm_core::constraints::unpack`: its contract at its address in the program, given a
`posix_memalign` that succeeds. -/
theorem constraintsUnpack [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Constraints_unpack_f164af3b.offset) Unpack.Pre Unpack.Post :=
  Unpack.spec (X86.Code.F.Constraints_unpack_f164af3b.placed h) hlibc.posixMemalignOk

/-- The pool task of `stable_pcs::whir_lanes::Lanes::fold` (`collect_chunks`): its contract at its address in the
program, `row`'s (both), `x_at`'s (both), `mul_unreduced`'s, `mul_base_unreduced`'s (with its frame) and
`Acc8::reduce`'s contracts discharged. -/
theorem foldTask [XHostV] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.New_call_e2812849.offset) NC33Model.Pre NC33Model.Post :=
  NC33Model.spec (X86.Code.F.New_call_e2812849.placed h)
    ⟨Spec.at_entry (X86.Code.F.Whir_lanes_row_5dede984.placed h) X86.Code.F.Whir_lanes_row_5dede984.entry_at (whirRow h),
      Spec.at_entry (X86.Code.F.Whir_lanes_row_47b037e3.placed h) X86.Code.F.Whir_lanes_row_47b037e3.entry_at (whirRow8 h),
      Spec.at_entry (X86.Code.F.Xmul_x_at_5fe99578.placed h) X86.Code.F.Xmul_x_at_5fe99578.entry_at (xmulXAtF128 h),
      Spec.at_entry (X86.Code.F.Xmul_x_at_940e32ff.placed h) X86.Code.F.Xmul_x_at_940e32ff.entry_at (xmulXAt h),
      Spec.at_entry (X86.Code.F.Mul_unreduced_f67eb49f.placed h) X86.Code.F.Mul_unreduced_f67eb49f.entry_at (mulUnreduced h),
      Spec.at_entry (X86.Code.F.Mul_base_unreduced_c2f8be89.placed h) X86.Code.F.Mul_base_unreduced_c2f8be89.entry_at
        (mulBaseUnreducedS h),
      Spec.at_entry (X86.Code.F.Reduce_52eedc55.placed h) X86.Code.F.Reduce_52eedc55.entry_at (accReduce h)⟩

/-- `stable_lean_vm_core::leaf::Formula::leaves`: its contract at its address in the program, `partial::<F64>`'s,
`mul_base_unreduced`'s (with its frame), `Acc8::reduce`'s, `field::g_pow`'s, `[u128; 2]::try_map`'s and `memcpy`'s
contracts discharged. -/
theorem leaves [XHostV] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Leaves_4f5325c5.offset) LeavesModel.Pre LeavesModel.Post :=
  LeavesSpec.spec (X86.Code.F.Leaves_4f5325c5.placed h)
    (Spec.at_entry (X86.Code.F.Multilinear_partial_6cec9a6e.placed h) X86.Code.F.Multilinear_partial_6cec9a6e.entry_at (partialF64 h))
    (Spec.at_entry (X86.Code.F.Mul_base_unreduced_c2f8be89.placed h) X86.Code.F.Mul_base_unreduced_c2f8be89.entry_at
      (mulBaseUnreducedS h))
    (Spec.at_entry (X86.Code.F.Reduce_52eedc55.placed h) X86.Code.F.Reduce_52eedc55.entry_at (accReduce h))
    (Spec.at_entry (X86.Code.F.Field_g_pow_4c6df8db.placed h) X86.Code.F.Field_g_pow_4c6df8db.entry_at (fieldGPow h))
    (Spec.at_entry (X86.Code.F.Try_map_d5110cf3.placed h) X86.Code.F.Try_map_d5110cf3.entry_at (reduceMap h))
    (memcpy h)

/-- The pool task of `constraints::message_joined` (`fold_reduce(sum_vectors(...))`): its contract at its address in
the program, `stable_parallel::block`'s, `memset`'s, `multilinear::partial`'s, `F128x8::mul_unreduced`'s and
`Acc8::reduce`'s contracts discharged. -/
theorem messageTask [XHostV] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.New_call_9c1f59df.offset) MessageModel.Pre MessageModel.Post :=
  MessageSpec.spec (X86.Code.F.New_call_9c1f59df.placed h)
    (Spec.at_entry (X86.Code.F.Stable_parallel_block_433b8b13.placed h) X86.Code.F.Stable_parallel_block_433b8b13.entry_at (block h))
    (memset h)
    (Spec.at_entry (X86.Code.F.Multilinear_partial_5e18b88d.placed h) X86.Code.F.Multilinear_partial_5e18b88d.entry_at
      (partialF128 h))
    (Spec.at_entry (X86.Code.F.Mul_unreduced_f67eb49f.placed h) X86.Code.F.Mul_unreduced_f67eb49f.entry_at (mulUnreduced h))
    (Spec.at_entry (X86.Code.F.Reduce_52eedc55.placed h) X86.Code.F.Reduce_52eedc55.entry_at (accReduce h))

/-- `statement::claim_lists`: its contract at its address in the program, given allocators that succeed. -/
theorem claimLists [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Statement_claim_lists_04e726e0.offset) ClaimLists.Pre ClaimLists.Post :=
  ClaimLists.spec (X86.Code.F.Statement_claim_lists_04e726e0.placed h)
    (Spec.at_entry (X86.Code.F.Rustc_rust_alloc_f38707ec.placed h) X86.Code.F.Rustc_rust_alloc_f38707ec.entry_at
      (rustAllocNN h hlibc))

/-- `<[&[F128]] as Concat<F128>>::concat`: its contract at its address in the program, given a `malloc` that
succeeds, `memcpy`'s contract discharged. -/
theorem concat [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Concat_3cd5b863.offset) Concat.Pre Concat.Post :=
  Concat.spec (X86.Code.F.Concat_3cd5b863.placed h) hlibc.mallocOk (memcpy h)

/-- `leaf::coord_at`, recursive: its contract at its address in the program, `g_pow`'s contract discharged. -/
theorem leafCoordAt [XHostV] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Leaf_coord_at_a248cf66.offset) LeafCoord.Pre LeafCoord.Post :=
  LeafCoord.spec (X86.Code.F.Leaf_coord_at_a248cf66.placed h)
    (Spec.at_entry (X86.Code.F.Field_g_pow_4c6df8db.placed h) X86.Code.F.Field_g_pow_4c6df8db.entry_at (fieldGPow h))

/-- `keccak256::lanes::hash_many_from_state_uninit`: its contract at its address in the program, `memset`'s,
`memcpy`'s, `permute::<Avx2>`'s and `hash_from_state`'s contracts discharged. -/
theorem hashMany [XHostV] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Lanes_hash_many_from_state_uninit_ef7f690a.offset) HashMany.Pre HashMany.Post :=
  HashMany.spec (X86.Code.F.Lanes_hash_many_from_state_uninit_ef7f690a.placed h) (memset h) (memcpy h)
    (Spec.at_entry (X86.Code.F.Lanes_permute_a37c7c33.placed h) X86.Code.F.Lanes_permute_a37c7c33.entry_at (permuteAvx2 h))
    (Spec.at_entry (X86.Code.F.Keccak256_hash_from_state_5df1209d.placed h) X86.Code.F.Keccak256_hash_from_state_5df1209d.entry_at
      (hashFromState h))

/-- The pool task of `stable_pcs::whir::Dense::table` (`fold_reduce` of `map_reduce` over blocks): its contract at its
address in the program, `block`'s, `row`'s, `memset`'s, `x_at`'s, `mul_unreduced`'s and `memcpy`'s contracts
discharged. -/
theorem denseTableTask [XHostV] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.New_call_256db43a.offset) NC28Model.Pre NC28Model.Post :=
  NC28Spec.spec (X86.Code.F.New_call_256db43a.placed h)
    (Spec.at_entry (X86.Code.F.Stable_parallel_block_433b8b13.placed h) X86.Code.F.Stable_parallel_block_433b8b13.entry_at (block h))
    (Spec.at_entry (X86.Code.F.Whir_lanes_row_5dede984.placed h) X86.Code.F.Whir_lanes_row_5dede984.entry_at (whirRow h))
    (memset h)
    (Spec.at_entry (X86.Code.F.Xmul_x_at_5fe99578.placed h) X86.Code.F.Xmul_x_at_5fe99578.entry_at (xmulXAtF128 h))
    (Spec.at_entry (X86.Code.F.Mul_unreduced_f67eb49f.placed h) X86.Code.F.Mul_unreduced_f67eb49f.entry_at (mulUnreduced h))
    (memcpy h)

/-- `tables::C::coord`, recursive: its contract at its address in the program, given a `malloc` and a
`posix_memalign` that succeed, `__rust_alloc`'s contract discharged. -/
theorem coord [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Coord_83ad8409.offset) Coord.Pre Coord.Post :=
  Coord.spec (X86.Code.F.Coord_83ad8409.placed h)
    (Spec.at_entry (X86.Code.F.Rustc_rust_alloc_f38707ec.placed h) X86.Code.F.Rustc_rust_alloc_f38707ec.entry_at
      (rustAllocNN h hlibc))

/-- The pool task of `stable_keccak_gkr::open::slices`: its contract at its address in the program, `memcpy`'s and
`transpose64`'s contracts discharged. -/
theorem slicesTask [XHostV] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.New_call_a0181791.offset) NC5Model.Pre NC5Model.Post :=
  NC5Model.spec (X86.Code.F.New_call_a0181791.placed h)
    ⟨memcpy h, Spec.at_entry (X86.Code.F.Witness_transpose64_595313c2.placed h) X86.Code.F.Witness_transpose64_595313c2.entry_at
      (transpose64 h)⟩

/-- The pool task of `stable_lean_vm_core::gkr::Layer::pass`: its contract at its address in the program, `block`'s,
`memset`'s, `known`'s, `mul_unreduced`'s, `reduce`'s, `SplitEq::lanes`'s, `add_message`'s and `memcpy`'s contracts
discharged. -/
theorem layerPassTask [XHostV] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.New_call_48a0ed0b.offset) NC13SpecY.PreY NC13Model.Post :=
  NC13BodyAll.spec (X86.Code.F.New_call_48a0ed0b.placed h)
    (Spec.at_entry (X86.Code.F.Stable_parallel_block_433b8b13.placed h) X86.Code.F.Stable_parallel_block_433b8b13.entry_at (block h))
    (memset h)
    (Spec.at_entry (X86.Code.F.Gkr_known_f997f556.placed h) X86.Code.F.Gkr_known_f997f556.entry_at (gkrKnown h))
    (Spec.at_entry (X86.Code.F.Mul_unreduced_f67eb49f.placed h) X86.Code.F.Mul_unreduced_f67eb49f.entry_at (mulUnreduced h))
    (Spec.at_entry (X86.Code.F.Reduce_52eedc55.placed h) X86.Code.F.Reduce_52eedc55.entry_at (accReduce h))
    (Spec.at_entry (X86.Code.F.Lanes_1083684c.placed h) X86.Code.F.Lanes_1083684c.entry_at (splitEqLanes h))
    (Spec.at_entry (X86.Code.F.Gkr_add_message_d8ca4e3e.placed h) X86.Code.F.Gkr_add_message_d8ca4e3e.entry_at (gkrAddMessage h))
    (memcpy h)

end

end X86.Pilot
