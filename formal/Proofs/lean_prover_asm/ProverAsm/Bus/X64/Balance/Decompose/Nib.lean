module

public import ProverAsm.Bus.X64.Balance.Decompose.Owners
public import ProverAsm.Bus.X64.Balance.Decompose.Boundary

/-!
# `prove_balance`'s blocks loop: `.LCPI332_6`

The products' reduction reads `.LCPI332_6` (`reduceNibbles`, 16 bytes) by `vmovdqa`, a region of the blocks
loop's cuts. `BalancePre` gives it (`nib_facts`): its bytes at the entry, data memory, not wrapping, 16-aligned
(`RodataPre`); apart from the frame (off the stack, apart from the stack arguments) and the result (`Regions`); not
outer memory (none of the runtime's or the pool's, `RodataSafe`; none of the scratches', `ScratchPre`; off the
stack).
-/

namespace ProverAsm.Bus.X64.Balance.Decompose

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Bus ProverAsm.Contract.Bus.Balance ProverAsm.Bus.X64 ProverAsm.Bus.X64.Balance
open ProverAsm.Commit.X64 (toNat_sub_ofNat)

@[expose] public section

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {a : BalanceArgs} {m0 : MachineData}

/-- `.LCPI332_6`'s address. -/
abbrev nibAt : BitVec 64 := (Kraken.label! ".LCPI332_6").toBitVec

omit [Kraken.Labels] in
theorem nib_mem : (".LCPI332_6", reduceNibbles) ∈ balanceRodata := by simp [balanceRodata]

theorem nib_region : (nibAt, 16) ∈ tableRegions balanceRodata :=
  List.mem_map.mpr ⟨_, nib_mem, rfl⟩

/-- **`.LCPI332_6`'s facts at the entry.** -/
theorem nib_facts (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) :
    BytesAt m0.dmem nibAt reduceNibbles ∧ Mapped m0.dmem nibAt 16 ∧ NoWrap nibAt 16 ∧ nibAt.toNat % 16 = 0 ∧
      Apart nibAt 16 (rspOf m0 - BitVec.ofNat 64 fsz) (fsz + 72) ∧ Apart nibAt 16 (reg m0 .rdi) 120 ∧
      ∀ i < 16, ¬Out σ0 S pool wp T sc m0 (nibAt + BitVec.ofNat 64 i) := by
  obtain ⟨-, -, hrt, -, -, h72, -, -, -, -, -, -, -, -, hrod, -, hreg, hscp, -, -, hsafe, -⟩ := h
  obtain ⟨hby, ⟨hmap, hnw, hstk⟩, hal⟩ := hrod.1 _ nib_mem
  change BytesAt m0.dmem nibAt reduceNibbles at hby
  change nibAt.toNat % tableAlign ".LCPI332_6" = 0 at hal
  change Mapped m0.dmem nibAt reduceNibbles.length at hmap
  change NoWrap nibAt reduceNibbles.length at hnw
  change Apart nibAt reduceNibbles.length (stackOf m0 S) (S + 8) at hstk
  have hS0 : S ≤ (rspOf m0).toNat := hrt.1.1
  have hlo : (rspOf m0 - BitVec.ofNat 64 S).toNat = (rspOf m0).toNat - S := toNat_sub_ofNat hS0
  have hlf : (rspOf m0 - BitVec.ofNat 64 fsz).toNat = (rspOf m0).toNat - fsz := toNat_sub_ofNat (by omega)
  have hargs : (off (rspOf m0) 8).toNat = (rspOf m0).toNat + 8 := toNat_add_ofNat _ _ (by omega)
  have hlen : reduceNibbles.length = 16 := rfl
  rw [hlen] at hmap hnw hstk
  have hin : (nibAt, 16) ∈ (a.ps.regions (BitVec.ofNat 64 (stackArg m0 8)) ++ balanceBlocks m0 a ++
      tableRegions balanceRodata) := List.mem_append_right _ nib_region
  have hreg' : Regions σ0 m0 S ((off (rspOf m0) 8, 64) :: (reg m0 .rdi, 120) ::
      (a.ps.regions (BitVec.ofNat 64 (stackArg m0 8)) ++ balanceBlocks m0 a ++ tableRegions balanceRodata)) := by
    simpa [balanceArgs, List.append_assoc] using hreg
  have hA : Apart (off (rspOf m0) 8) 64 nibAt 16 :=
    (List.pairwise_cons.mp hreg'.2).1 _ (List.mem_cons_of_mem _ hin)
  have hR : Apart (reg m0 .rdi) 120 nibAt 16 :=
    (List.pairwise_cons.mp (List.pairwise_cons.mp hreg'.2).2).1 _ hin
  unfold stackOf Apart at hstk
  unfold Apart at hA
  unfold NoWrap at hnw
  rw [hlo] at hstk
  rw [hargs] at hA
  have hfz : fsz = 2464 := rfl
  -- a byte of the table is off the entry's stack
  have hoff : ∀ i < 16, ¬scratchRet m0 S (nibAt + BitVec.ofNat 64 i) := fun i hi hs => by
    unfold scratchRet at hs
    rw [inRange_iff (by rw [hlo]; omega), hlo, toNat_add_ofNat _ _ (by omega)] at hs
    omega
  have hoff' : ∀ i < 16, ∀ n ≤ S + 8, ¬InRange (rspOf m0 - BitVec.ofNat 64 S) n (nibAt + BitVec.ofNat 64 i) :=
    fun i hi n hn hs => hoff i hi (Nat.lt_of_lt_of_le hs hn)
  have hown : ∀ i < 16, ¬σ0.own (nibAt + BitVec.ofNat 64 i) ∧ ¬PoolMem pool wp T m0.dmem (nibAt + BitVec.ofNat 64 i) :=
    fun i hi => hsafe _ (List.mem_append_left _ nib_region) i hi
  refine ⟨hby, hmap, hnw, by rw [show tableAlign ".LCPI332_6" = 16 by decide] at hal; exact hal,
    ?_, Or.comm.mp hR, fun i hi ho => ?_⟩
  · unfold Apart
    rw [hlf]
    omega
  · have hr : InRegions (balanceArgs m0 ++ ((reg m0 .rdi, 120) :: a.ps.regions (BitVec.ofNat 64 (stackArg m0 8))) ++
        balanceBlocks m0 a ++ tableRegions balanceRodata) (nibAt + BitVec.ofNat 64 i) :=
      ⟨_, List.mem_append_right _ nib_region, inRange_off hi⟩
    rcases ho with ho | hs | ⟨hd, -⟩
    · exact (hown i hi).1 ho
    · exact hoff' i hi _ (by omega) hs
    · rcases hd with hs | ho | hu | hpm | (⟨j, hj, hc⟩ | ho | hu)
      · exact hoff' i hi _ (by omega) hs
      · exact (hown i hi).1 ho
      · have := hmap i hi
        rw [Option.isNone_iff_eq_none.mp hu] at this
        cases this
      · exact (hown i hi).2 hpm
      · refine hscp _ ?_ hr
        rcases hc with hc | hl
        · exact ⟨_, List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj, List.mem_cons_self⟩, hc⟩
        · exact ⟨_, List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj, List.mem_cons_of_mem _ List.mem_cons_self⟩, hl⟩
      · exact (hown i hi).1 ho
      · have := hmap i hi
        rw [Option.isNone_iff_eq_none.mp hu] at this
        cases this

end

end

end ProverAsm.Bus.X64.Balance.Decompose
