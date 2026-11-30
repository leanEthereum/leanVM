module

public import X86.Pilot.Program
public import X86.Pilot.SOCS0Step
public import X86.Pilot.SOCS35
public import X86.Pilot.SOCRest
public import X86.Pilot.SweepRPProgram
public import X86.Pilot.SweepGF2Program
public import X86.Pilot.SweepNProgram
public import X86.Pilot.WhirCommitPDTLProgram
public import X86.Pilot.AddScalarsRgT
public import X86.Pilot.EqSumsAdSOC2
public import X86.Pilot.EqSumsAdPost
public import X86.Pilot.PoolBridgeSpec
public import X86.Pilot.PoolBridgeAlloc
public import X86.Code.F.Sample_vec
public import X86.Code.F.Multilinear_eq_sums
public import X86.Code.F.Add_scalar
public import X86.Code.F.Rustc_rust_alloc
public import X86.Code.F.Sample
public import X86.Code.F.Stack_open_commit
public import X86.Code.F.Whir_commit_words
public import X86.Code.Placed

/-!
# `stack_open::commit` in the program

`Stack_open_commit` by `SOCCuts.spec_of`, every step proved: its entry to `commit_words`' return (`SOCS0.s0`), on to
`hash_to_scalars`' (`SOCS35.s35`), `add_scalars`' (`SOCS48.s48`), `grind`'s (`SOCS52.s52`), then `sample_vec`,
`eq_sums`, `add_scalar`, the sums' `free` and the return (`SOCCuts.rest55`). Discharged by program theorems:
`hash_to_scalars`, `grind` (`proverGrindN'`, given `dispatch`'s contract and the pool task's label below `2 ^ 32`),
`sample_vec` with `self`'s first word zero after a sample (`sampleVecZ`, here), `add_scalar` (`proverAddScalar`),
libc's `free`, `commit_words` keeping the registry's invariant `Alloc.RegInv` (`whirCommitWordsCW`, its allocating
dispatches by `adispatchSpecRg_of_poolK`), `add_scalars` keeping it (`proverAddScalarsRg`, here; `grind` needs
`Reg0`, from `RegInv`, at its entry), `eq_sums` in its callers' terms (`EqSumsAd.eqSumsW`, over the pool's
`dispatch`, for `Dp + 944` bytes of stack; `S60` by `EqSumsAdSOC.s60W`).
-/

namespace X86.Pilot

@[expose] public section

/-- `ProverState::sample_vec` with `self`'s first word zero after a sample: its contract at its address in the
program, `sample`'s and `__rust_alloc`'s (nonnull) discharged. -/
theorem sampleVecZ [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Sample_vec.offset) SampleVec.Pre SVz.PostZ :=
  SVz.specZ (X86.Code.F.Sample_vec.placed h)
    (Spec.at_entry (X86.Code.F.Rustc_rust_alloc.placed h) X86.Code.F.Rustc_rust_alloc.entry_at
      (rustAllocNN h hlibc))
    (Spec.at_entry (X86.Code.F.Sample.placed h) X86.Code.F.Sample.entry_at (sample h))

/-- `ProverState::add_scalars` keeping `Alloc.RegInv`: its contract at its address in the program, `add_scalar`'s
discharged, libc's allocator succeeding. -/
theorem proverAddScalarsRg [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Add_scalars.offset) AddScalars.Pre SOCS48.ASPost :=
  AddScalars.specRg (X86.Code.F.Add_scalars.placed h)
    (Spec.at_entry (X86.Code.F.Add_scalar.placed h) X86.Code.F.Add_scalar.entry_at (proverAddScalar h hlibc))

/-- **`stable_pcs::stack_open::commit`**: its contract at its address in the program, for `K` bytes of stack below its
frame (`SX` of them for `commit_words`, `KG` for `grind`, `D` for `dispatch`, `Dp` for the pool and, with `944`,
`eq_sums`), given `dispatch`'s contract, the pool's (`End.PoolContractK`), no live block ending at the top of the
address space (`Sd.TopOk`), a nonempty registry, the pool tasks' and tables' labels below `2 ^ 32`, and `eq_sums`'
tables' layout and task labels (`EqSumsAd.Consts`). -/
theorem stackOpenCommit [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc)
    {K SX KG D Dp : Nat} (hK : SX + 1128 ≤ K) (hKG : KG + 16 ≤ K) (hD : D + 3696 ≤ KG)
    (hd : DispatchKit.DispatchSpec D) (hz : (Labels.label FoldReduceWalks.taskL).toBitVec.toNat < 2 ^ 32)
    (htop : Sd.TopOk) (hpool : End.PoolContractK Dp) (hsz : 0 < AllocModel.size)
    (hz34 : (Labels.label WhirCommitWalks.t34L).toBitVec.toNat < 2 ^ 32)
    (hz30 : (Labels.label WhirCommitWalks.t30L).toBitVec.toNat < 2 ^ 32)
    (hz24 : (Labels.label WhirCommitWalks.t24L).toBitVec.toNat < 2 ^ 32)
    (hz26 : (Labels.label WhirCommitPDTWalks.t26L).toBitVec.toNat < 2 ^ 32)
    (hz27 : (Labels.label WhirCommitPDTWalks.t27L).toBitVec.toNat < 2 ^ 32)
    (hzL : (KeccakF.tbl NC24Walks.zL).toNat < 2 ^ 32)
    (hbL : (Labels.label NttButterfly.tblL).toBitVec.toNat < 2 ^ 32)
    (hvL : (Labels.label WhirCommit.vtL).toBitVec.toNat < 2 ^ 32) (hSX : 296 ≤ SX)
    (hS : AllocModel.stack + 304 ≤ SX) (hDw : D + 65680 ≤ SX) (hDp : Dp + AllocModel.stack + 18200 ≤ SX)
    (hc : EqSumsAd.Consts) :
    Spec (Host.addrOf X86.Code.F.Stack_open_commit.offset) (SOCModel.Pre K) (SOCModel.Post K) :=
  SOCCuts.spec_of (((EqSumsAdSOC.rest55W (X86.Code.F.Stack_open_commit.placed h) (by omega)
    (KE := Dp + 944) (by omega) hsz
    (Spec.at_entry (X86.Code.F.Sample_vec.placed h) X86.Code.F.Sample_vec.entry_at (sampleVecZ h hlibc))
    (Spec.at_entry (X86.Code.F.Multilinear_eq_sums.placed h) X86.Code.F.Multilinear_eq_sums.entry_at
      (EqSumsAd.eqSumsW h hlibc (PoolBridge.dispatchSpec_of_poolK hpool (Nat.le_refl _))
        (PoolBridge.adispatchSpec_of_poolK hpool (Nat.le_refl _)) hc))
    (Spec.at_entry (X86.Code.F.Add_scalar.placed h) X86.Code.F.Add_scalar.entry_at (proverAddScalar h hlibc))
    hlibc.free).rest (SOCS48.s48 (X86.Code.F.Stack_open_commit.placed h) (by omega)
    (Spec.at_entry (X86.Code.F.Add_scalars.placed h) X86.Code.F.Add_scalars.entry_at (proverAddScalarsRg h hlibc)))
    (SOCS52.s52 (X86.Code.F.Stack_open_commit.placed h) hKG hD
      (Spec.at_entry (X86.Code.F.Grind.placed h) X86.Code.F.Grind.entry_at (proverGrindN' h hlibc hd hz)))).steps
    (SOCS0.s0 (X86.Code.F.Stack_open_commit.placed h) hK
      (Spec.at_entry (X86.Code.F.Whir_commit_words.placed h) X86.Code.F.Whir_commit_words.entry_at
        (whirCommitWordsCW h hlibc htop hd (DispatchAllocRg.adispatchSpecRg_of_poolK hpool (Nat.le_refl _)) hz34 hz30
          hz24 hz26 hz27 hzL hsz hbL hvL hSX hS hDw hDp)))
    (SOCS35.s35 (X86.Code.F.Stack_open_commit.placed h) hK
      (Spec.at_entry (X86.Code.F.Merkle_hash_to_scalars.placed h) X86.Code.F.Merkle_hash_to_scalars.entry_at
        (hashToScalars h))))

end

end X86.Pilot
