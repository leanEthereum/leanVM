module

public import X86.Pilot.WhirCommitPDTJFam2
public import X86.Pilot.WhirCommitPDTKit9

/-!
# `top_layers`' dispatch entry

`Bfly`: `butterfly`'s table at `commit_words`' entry (data memory, apart from the window and the registry, its words
`G0`, `G1`); `BflyOk`: at every entry. `rowA_of`: a twiddle row of `self` (the rows' `Vec` at `G + 112`) as `TJF.At`
asks. `at392`: `TJF.At` at the dispatch of `New_call_26` from `TB`, the runs and the closure's words.
-/

namespace X86.Pilot.WhirCommit

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.DispatchKit X86.Pilot.NC26Fam

@[expose] public section

section
variable [XHostV] [AllocModel]

/-- `butterfly`'s table at the entry. -/
structure Bfly (SX : Nat) (m : MachineData) : Prop where
  map : Mapped m.dmem Lay.tbl 16
  nw : NoWrap Lay.tbl 16
  w : Apart Lay.tbl 16 (W SX m) (SX + 1152)
  g : Apart Lay.tbl 16 base size
  g0 : word m.dmem Lay.tbl = BitVec.ofNat 64 VecLanes.G0
  g1 : word m.dmem (Lay.tbl + BitVec.ofNat 64 8) = BitVec.ofNat 64 VecLanes.G1

/-- `butterfly`'s table at every entry. -/
def BflyOk (SX : Nat) : Prop := ∀ m, Pre SX m → Bfly SX m

omit [XHostV] [AllocModel] in
theorem add_add (a : BitVec 64) (x y : Nat) : a + BitVec.ofNat 64 x + BitVec.ofNat 64 y = a + BitVec.ofNat 64 (x + y) :=
  by rw [BitVec.add_assoc, ← BitVec.ofNat_add]

/-- **A twiddle row of `self`**. -/
theorem rowA_of {SX : Nat} {m d : MachineData} {p q : BitVec 64} (hpre : Pre SX m) (hb : TB SX m p q d) {L : Nat}
    (hL1 : 0 < L) (hL : L < (argsOf m).ld) :
    TJF.RowA d.dmem (G m + BitVec.ofNat 64 112) L p (8 * (argsOf m).cwLen) := by
  have cn := cwN hpre
  have hmf := hb.mf
  have hdm : word d.dmem (G m + BitVec.ofNat 64 112 + BitVec.ofNat 64 24) = BitVec.ofNat 64 (argsOf m).ld := by
    rw [add_add]; exact hmf.dm
  have h8 : word d.dmem (G m + BitVec.ofNat 64 112 + BitVec.ofNat 64 8) = fw m d.dmem 120 := by rw [add_add]; rfl
  have h16 : word d.dmem (G m + BitVec.ofNat 64 112 + BitVec.ofNat 64 16) = BitVec.ofNat 64 (nRows (argsOf m).ld) :=
    by rw [add_add]; exact hmf.rl
  have h64 : (argsOf m).ld < 64 := by have := cn.ld; omega
  have hre := row_eq hdm h64 hL
  have hst : TransformCache.startAt d.dmem (G m + BitVec.ofNat 64 112) L =
      BitVec.ofNat 64 (rowAt (argsOf m).ld ((argsOf m).ld - L - 1)) := by
    unfold TransformCache.startAt; rw [hdm]; exact start_tab _ h64 L hL
  rw [h8] at hre
  have hs := rowAt_succ (dim := (argsOf m).ld) (i := (argsOf m).ld - L - 1) (by omega)
  have hmo := rowAt_mono (dim := (argsOf m).ld) (i := (argsOf m).ld - L - 1 + 1) (by omega)
  have hnr := nRows_lt (ld := (argsOf m).ld) (by omega)
  have hrc := hmf.rc
  have hcb := hmf.cb
  have h0 : (fw m d.dmem 112).toNat ≠ 0 := by omega
  have hbk := hmf.rbk h0
  have hbn := hbk.nw
  have hrg := hbk.rg
  have haR := hb.cb.aR h0
  have hit := cn.it
  unfold NoWrap at hbn
  unfold Apart at hrg haR
  have e : (fw m d.dmem 120 + BitVec.ofNat 64 (8 * rowAt (argsOf m).ld ((argsOf m).ld - L - 1))).toNat =
      (fw m d.dmem 120).toNat + 8 * rowAt (argsOf m).ld ((argsOf m).ld - L - 1) := toNat_add_ofNat _ _ (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hst, h16, tnl (by omega), tnl (by omega)]; omega
  · rw [hst, h16, BitVec.toNat_sub, tnl (by omega), tnl (by omega)]; omega
  · rw [hre]; exact hbk.map.shift (by omega)
  · rw [hre]; unfold NoWrap; rw [e]; omega
  · rw [hre]; unfold Apart; rw [e]; omega
  · rw [hre]; unfold Apart; rw [e]; omega

/-- A twiddle row of `self` lies in the rows' block. -/
theorem row_in {SX : Nat} {m d : MachineData} {p q : BitVec 64} (hpre : Pre SX m) (hb : TB SX m p q d) {L : Nat}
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

end

end

end X86.Pilot.WhirCommit
