module

public import X86.Pilot.SweepHint6Program
public import X86.Pilot.SweepBumpProgram
public import X86.Pilot.GrowNNProgram
public import X86.Pilot.ExecScalarsSetStep1
public import X86.Pilot.ExecScalarsSetDefs
public import X86.Pilot.ExecScalarsSetWalks
public import X86.Pilot.ExecScalarsHead
public import X86.Code.F.Execute_execute_scalars_3f9f3033
public import X86.Sym
public import X86.Pilot.ExecScalarsRowCopy6
public import X86.Pilot.ExecScalarsMulDefs
public import X86.Pilot.ExecScalarsXorWalks
public import X86.Spec.Kit
public import X86.Pilot.ExecScalarsXorStep1
public import X86.Pilot.ExecScalarsFetchEnv
public import X86.Pilot.ExecScalarsXorStep3
public import X86.Pilot.ExecScalarsBackCuts
public import X86.Pilot.ExecScalarsPutLink
public import X86.Pilot.ExecScalarsJumpCuts
public import X86.Pilot.ExecScalarsXorStep4
public import X86.Pilot.ExecScalarsGKeep2
public import X86.Pilot.ExecScalarsDerefACuts
public import X86.Pilot.ExecScalarsDerefMDefs
public import X86.Pilot.ExecScalarsCellCall
public import X86.Pilot.ExecScalarsLinkEnd
public import X86.Pilot.ExecScalarsKKit2
public import X86.Pilot.Permute
public import X86.Code.F.Keccak_lanes_of_cells_4e45055c
public import X86.Code.F.Keccak256_keccak_f_eceb2b89
public import X86.Pilot.ExecScalarsXorOk
public import X86.Pilot.ExecScalarsDerefPost
public import X86.Pilot.ExecScalarsDerefStep1
public import X86.Pilot.ExecScalarsLinkBAt
public import X86.Pilot.ExecScalarsLinkBGoi
public import X86.Pilot.ExecScalarsLinkBGrow
public import X86.Pilot.ExecProgram
public import X86.Pilot.SweepPProgram
public import X86.Code.F.At_69501356
public import X86.Code.F.Get_or_insert_9a0e55ef
public import X86.Code.F.Grow_one_ba66cf3c
public import X86.Code.F.Field_g_pow_4c6df8db
public import X86.Code.F.Cell_9a8a1c51
public import X86.Code.F.Inv_26c87f07
public import X86.Code.F.Field_mul_34eb0621
public import X86.Pilot.SweepReadSProgram
public import X86.Code.F.Grow_amortized_85c4b444
public import X86.Code.Placed

/-!
# `cpu::execute::execute_scalars`' steps in the program

The steps whose callees' contracts are proved, with them discharged: `SET`'s arm (`Mem::put` by `putSpec`,
`bump_access_counts`), `XOR`'s (also `Mem::read` by `readSpec`), `MUL`'s (also `field::mul` by `fieldMul`, and the
back-solve's `Mem::cell` by `memCell`, `F128::inv` by `f128Inv`; the model's product and inverse laws taken), `JUMP`'s
(`GPow::log_below` in the model's terms taken), `DEREF`'s but the `Cell` mode's link (`field::g_pow` by `fieldGPow`,
`Mem::cell` by `memCell`, the link's `Mem::at` by `execAt`, `get_or_insert` by `getOrInsertNz`, `grow_one` by
`growOne_17`; `note` and the `GPow`'s representation laws taken), `KECCAK`'s (`memcpy`, `lanes_of_cells` by
`lanesOfCells`, `keccak_f` by `keccak256KeccakF`), and the row (`grow_amortized`, `memcpy`), libc's allocator
succeeding.
-/

namespace X86.Pilot.ExecScalarsProgram

open X86 X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsCuts X86.Pilot.ExecScalarsMemSpec

@[expose] public section

variable [XHostV] [AllocModel]

/-- **`Mem::at` in the model's terms** (`ExecScalarsLink.AtSpec`) in the program. -/
theorem atSpecP (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) : ExecScalarsLink.AtSpec :=
  Spec.post (Spec.pre (Spec.at_entry (X86.Code.F.At_69501356.placed h) X86.Code.F.At_69501356.entry_at (execAt h hlibc))
    fun _ hm => ExecScalarsLink.at_pre hm) fun _ _ hm hq => ExecScalarsLink.at_post hm hq

/-- **`get_or_insert` on the links in the model's terms** (`ExecScalarsLink.GoiSpec`) in the program. -/
theorem goiSpecP (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) : ExecScalarsLink.GoiSpec :=
  Spec.post (Spec.pre (Spec.at_entry (X86.Code.F.Get_or_insert_9a0e55ef.placed h) X86.Code.F.Get_or_insert_9a0e55ef.entry_at
    (getOrInsertNz h hlibc)) fun _ hm => ExecScalarsLink.goi_pre hm) fun _ _ hm hq => ExecScalarsLink.goi_post hm hq

/-- **`grow_one` on the chains or the edges in the model's terms** (`ExecScalarsLink.GrowPSpec`) in the program. -/
theorem growPSpecP (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) : ExecScalarsLink.GrowPSpec :=
  Spec.post (Spec.pre (Spec.at_entry (X86.Code.F.Grow_one_ba66cf3c.placed h) X86.Code.F.Grow_one_ba66cf3c.entry_at
    (GrowNN.growOne_17 h hlibc)) fun _ hm => ExecScalarsLink.grow_pre hm) fun _ _ hm hq =>
    ExecScalarsLink.grow_post hm hq

end

end X86.Pilot.ExecScalarsProgram
