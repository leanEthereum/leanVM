module

public import X86.Pilot.WhirCommitPDTXE1
public import X86.Pilot.WhirCommitPDMTA
public import X86.Spec.Kit
public import X86.Pilot.WhirCommitWalks
public import X86.Pilot.WhirCommitPDMFam
public import X86.Pilot.WhirCommitPDMHash
public import X86.Pilot.WhirCommitPBKit
public import X86.Pilot.AllocZeroed
public import X86.Pilot.WhirCommitPBFam
public import X86.Pilot.FromElemUsize
public import X86.Code.F.Whir_commit_words_41efdcb8
public import X86.Sym

/-!
# `transform`'s dispatch entry: `TXF.At`

`XN`: the blocks' numbers (`2^split` blocks of `slab` words, `out`s of `2^bR` digests). `atX`: at the dispatch of
`New_call_27`, with `XB`, the pairs (`ElAt`), `butterfly`'s table, `done`'s vtable and the closure's words at
`G + 336` (`self = G + 112`, `&num_ntts = G + 304`, `&split = G + 208`, `done = G + 288`, the vtable, the pairs `q`,
the chunk 1, the count), the family's entry facts `TXF.At` with the codeword's block at `p` and the leaves.
-/

namespace X86.Pilot.WhirCommit

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.DispatchKit X86.Pilot.NC27Fam
open X86.Pilot.HashManyCall (Tabs TabsAp)

@[expose] public section

/-- The blocks' numbers. -/
structure XN (a : Args) : Prop where
  sl : a.lir ≤ a.split
  sd : a.split ≤ a.ld
  ld : a.ld ≤ 56
  rw0 : 0 < a.rw
  nb : a.nbk * 2 ^ a.bR = 2 ^ a.ld
  sl0 : a.slab = a.rw * 2 ^ a.bR
  cl : a.cwLen = a.slab * a.nbk
  cb : 8 * a.cwLen < 2 ^ 60
  it : a.cwLen ≤ 4096 * a.items
  ib : 32768 * a.items < 2 ^ 61
  rbI : 8 * a.rw ≤ a.img
  l63 : a.img * 2 ^ a.bR < 2 ^ 63

section
variable [XHostV] [AllocModel]

theorem xnE {SX : Nat} {m : MachineData} (hpre : Pre SX m) : XN (argsOf m) := by
  have cn := cwN hpre
  have hl := hpre.lirl
  have hb := hpre.bnd
  have hrl := hpre.rwl
  have hsp : (argsOf m).lir ≤ (argsOf m).split ∧ (argsOf m).split ≤ (argsOf m).ld := by
    unfold Args.split; split <;> omega
  have hnb : (argsOf m).nbk * 2 ^ (argsOf m).bR = 2 ^ (argsOf m).ld := by
    unfold Args.nbk Args.bR; rw [← Nat.pow_add]; congr 1; omega
  have hp : 2 ^ (argsOf m).bR ≤ 2 ^ (argsOf m).ld := Nat.pow_le_pow_right (by decide) (by unfold Args.bR; omega)
  have hzb : 136 * (argsOf m).zb ≤ 8 * (argsOf m).lw - 8 * (argsOf m).rw := by
    unfold Args.zb; exact Nat.mul_div_le _ _
  have him : (argsOf m).img ≤ 8 * (argsOf m).lw := by unfold Args.img; omega
  have h1 : (argsOf m).img * 2 ^ (argsOf m).bR ≤ 8 * (argsOf m).lw * 2 ^ (argsOf m).ld :=
    Nat.mul_le_mul him hp
  refine ⟨hsp.1, hsp.2, cn.ld, hpre.rw0, hnb, rfl, ?_, cn.cb, cn.it.1, cn.ib, ?_, ?_⟩
  · rw [cn.cl, Args.slab, Nat.mul_assoc, ← hnb, Nat.mul_comm (2 ^ _)]; rfl
  · unfold Args.img; omega
  · have : 8 * (argsOf m).lw * 2 ^ (argsOf m).ld ≤ 64 * (argsOf m).lw * 2 ^ (argsOf m).ld :=
      Nat.mul_le_mul_right _ (by omega)
    omega

/-- A twiddle row of `self` lies in the rows' block. -/
theorem rowX_in {SX : Nat} {m d : MachineData} {p : BitVec 64} (hpre : Pre SX m) (hb : TQ0 SX m p d) {L : Nat}
    (hL1 : 0 < L) (hL : L < (argsOf m).ld) :
    (fw m d.dmem 112).toNat ≠ 0 ∧
      (fw m d.dmem 120).toNat ≤ (TransformCache.rowAt d.dmem (G m + BitVec.ofNat 64 112) L).toNat ∧
      (TransformCache.rowAt d.dmem (G m + BitVec.ofNat 64 112) L).toNat + 8 * L ≤
        (fw m d.dmem 120).toNat + 8 * (fw m d.dmem 112).toNat := by
  have cn := cwN hpre
  have hmf := hb.mf
  have hdm : word d.dmem (G m + BitVec.ofNat 64 112 + BitVec.ofNat 64 24) = BitVec.ofNat 64 (argsOf m).ld := by
    rw [add_add]; exact hmf.dm
  have h8 : word d.dmem (G m + BitVec.ofNat 64 112 + BitVec.ofNat 64 8) = fw m d.dmem 120 := by rw [add_add]; rfl
  have hre := row_eq hdm (by have := cn.ld; omega) hL
  rw [h8] at hre
  have hs := rowAt_succ (dim := (argsOf m).ld) (i := (argsOf m).ld - L - 1) (by omega)
  have hmo := rowAt_mono (dim := (argsOf m).ld) (i := (argsOf m).ld - L - 1 + 1) (by omega)
  have hrc := hmf.rc
  have hcb := hmf.cb
  have h0 : (fw m d.dmem 112).toNat ≠ 0 := by omega
  have hbn := (hmf.rbk h0).nw
  unfold NoWrap at hbn
  rw [hre, toNat_add_ofNat _ _ (by omega)]
  omega

/-- The family's accessors at the dispatch. -/
structure Acx (m d : MachineData) (p q : BitVec 64) : Prop where
  self : selfA d = G m + BitVec.ofNat 64 112
  nn : nnN d = (argsOf m).rw
  spl : splN d = (argsOf m).split
  hs : hsA d = G m + BitVec.ofNat 64 864
  bk : bkA d = q
  cs : csA d = 1
  n : nOf d = (argsOf m).nbk
  bN : bNA d (argsOf m).bR = (argsOf m).slab
  bT : ∀ t < (argsOf m).nbk, bTA d t = p + BitVec.ofNat 64 (8 * ((argsOf m).slab * t))
  oT : ∀ t < (argsOf m).nbk, oTA d t = fw m d.dmem 176 + BitVec.ofNat 64 (32 * (t * 2 ^ (argsOf m).bR))
  nnA : nnA d = G m + BitVec.ofNat 64 304
  spA : spA d = G m + BitVec.ofNat 64 208
  clo : cloA d = G m + BitVec.ofNat 64 288
  vt : vtA d = (Labels.label vtL).toBitVec
  tot : totA d = (argsOf m).nbk

end

end

end X86.Pilot.WhirCommit
