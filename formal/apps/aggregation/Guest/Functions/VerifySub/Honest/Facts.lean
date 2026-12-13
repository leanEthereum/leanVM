/-
  Guest.Functions.VerifySub.Honest.Facts

  An honest child's segments give `verify_sub`'s run facts (`VsRunFacts`, `VsSigFacts`) and its own
  buffers' honest words their shape (`VsOwnShape`): the segments read back (`Honest/Runs`) and the tables'
  words (`Honest/Vt`).
-/

module

public import Guest.Functions.VerifySub.KidsV
public import Guest.Functions.VerifySub.CSig
import Guest.Functions.VerifySub.Honest.Runs
import Guest.Functions.VerifySub.Honest.Vt
import Guest.Functions.Gkr.SpecInv
import Guest.Functions.Tables.VerifyTablesComplete.SShared
import Guest.Functions.Tables.Squares
public import Guest.Functions.VerifySub.Honest.Defs

namespace LeanVM.Guest.Functions.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Functions
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Node
open Common Common.Parameters Iop

@[expose] public section

namespace ChildSegs

variable {bytecode : List K} {iv : Digest256} {c : Child} (S : ChildSegs bytecode iv c)

/-- `n` reads return `n` words. -/
theorem runT_readN_length : ∀ (n : ℕ) {st st' : Tables.TSt} {xs : List E},
    Tables.runT (VerifierProgram.readScalars n) st = some (xs, st') → xs.length = n
  | 0, _, _, _, h => by
    obtain ⟨rfl, -⟩ := Tables.runT_pure_some (a := ([] : List E)) h
    rfl
  | n + 1, _, _, _, h => by
    simp only [VerifierProgram.readScalars] at h
    obtain ⟨x, st1, -, h2⟩ := Tables.runT_bind_some h
    obtain ⟨ys, st2, h3, h4⟩ := Tables.runT_bind_some h2
    obtain ⟨rfl, -⟩ := Tables.runT_pure_some h4
    simp [runT_readN_length n h3]

/-- The Keccak reduction's slices: `kBits` of them, its last read. -/
theorem kcS_length : S.kc.2.2.length = 64 := by
  obtain ⟨_, -, h⟩ := Tables.RunsTo.toT S.runKk []
  rw [List.append_nil] at h
  unfold verifyKeccak at h
  dsimp only at h
  obtain ⟨_, _, -, h⟩ := Tables.runT_bind_some h
  obtain ⟨_, _, -, h⟩ := Tables.runT_bind_some h
  obtain ⟨_, _, -, h⟩ := Tables.runT_bind_some h
  obtain ⟨_, _, -, h⟩ := Tables.runT_bind_some h
  obtain ⟨_, _, -, h⟩ := Tables.runT_bind_some h
  obtain ⟨_, _, -, h⟩ := Tables.runT_bind_some h
  obtain ⟨⟨_, _⟩, _, -, h⟩ := Tables.runT_bind_some h
  dsimp only at h
  obtain ⟨sl, _, hs, h⟩ := Tables.runT_bind_some h
  obtain ⟨_, _, -, h⟩ := Tables.runT_bind_some h
  obtain ⟨e, -⟩ := Tables.runT_pure_some h
  simp only [Prod.mk.injEq] at e
  rw [e.2]
  exact runT_readN_length _ hs

/-- The GKR ends with nothing waiting. -/
theorem s4_pend (hbl : bytecode.length = 2 ^ 23) : S.s4.pend = [] :=
  congrArg Fs.pend (S.gkr_inv hbl).2.1

/-- **`verify_sub`'s run facts on an honest child.** -/
theorem vsRunFacts (hbl : bytecode.length = 2 ^ 23) : VsRunFacts S where
  hd := S.d_bounds hbl
  hdE := S.d_eq hbl
  hst := S.stackTotal_le hbl
  hbp := S.busPow hbl
  hs3 := S.s3_pend hbl
  hring := S.ring_inv.2.2.1
  hsl := S.kcS_length
  hrchs := S.rchs_length

/-- **`verify_sub`'s signature facts on an honest child.** -/
theorem vsSigFacts (hbl : bytecode.length = 2 ^ 23) : VsSigFacts S where
  hs31 := (S.hs_bounds hbl).1
  hτ := by
    show _ = S.layout.tableLogHeights.getD opKeccak 0
    rw [S.hlayout]; rfl
  hμ := by
    show S.layout.stackLog = _
    rw [S.hlayout, stackLog_eq hbl]; rfl
  oodPow := S.oodPow
  ringPow := S.ringPow
  hxsO := by rw [S.ood_inv.1]; rfl
  hxsB := by rw [(S.bus_inv hbl).1]; rfl
  hzl := (S.gkr_inv hbl).2.2.1
  hxsT := by
    rw [(S.H_run (S.s4_pend hbl)).2.2.2]
    have : Tables.nColEvals ≤ Tables.vtNW := by decide +kernel
    omega
  hxsR := by rw [S.ring_inv.1]; simp

/-- `idx_tab`'s constants are the squares' bits plus one. -/
theorem vs_idxWords : ∀ t < 34, vsIdxWords.getD t 0 = Tables.tbGSquaresBits.getD t 0 ^^^ 1 := by
  decide +kernel

/-- **The own buffers' honest words have the shape the body reads.** -/
theorem vsOwnShape (hbl : bytecode.length = 2 ^ 23) : VsOwnShape S S.ownW where
  pool := by
    show S.H.poolW.length = 195
    have hx4 : S.H.xs4.length = 4 := (S.H_run (S.s4_pend hbl)).1.hx4
    simp only [Tables.VtHonest.poolW, Tables.VtHonest.pcW, List.length_append, List.length_replicate,
      List.length_map, hx4]
    rfl
  stream := rfl
  rows := rfl
  dims := rfl
  kb := rfl
  zeta := rfl
  oodV := rfl
  fpw := rfl
  idx := by
    show Tables.vtIdxcW = _
    refine List.map_congr_left fun t ht ↦ ?_
    rw [List.mem_range] at ht
    rw [vs_idxWords t ht, Tables.vtIdxc_word ht]
  slots := by
    show S.H.slots.length = 4
    simp [Tables.VtHonest.slots, Tables.bcSlots, busBits]
  maps := rfl
  ctab := rfl

end ChildSegs

end
end LeanVM.Guest.Functions.VerifySub
