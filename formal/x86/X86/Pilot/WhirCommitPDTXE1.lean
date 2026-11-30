module

public import X86.Pilot.WhirCommitPDTXDefs
public import X86.Pilot.WhirCommitPDTXFam3
public import X86.Pilot.WhirCommitPDTJAt

/-!
# `transform`'s dispatch: the kit

`Vt`: the vtable `done` carries at the entry (data memory, apart from the window and the registry, word 5 the leaf
closure `TfB.clL`); `VtOk`: at every entry. `XB.walk`: `XB` through a walk writing the frame off what it reads.
`rowX_of`: a twiddle row of `self` as `TXF.At` asks.
-/

namespace X86.Pilot.WhirCommit

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel

@[expose] public section

/-- The vtable of `done` (`&dyn Fn`) `transform` gets. -/
def vtL : Label := ".Lanon.1857986d5c33f104646d32d847f0371c.5"

/-- The frame words `XB` reads below the hasher's state. -/
def xbWE : List Nat := tq0W ++ [304, 208, 40, 96, 56]

section
variable [XHost] [AllocModel]

/-- `done`'s vtable at the entry. -/
structure Vt (SX : Nat) (m : MachineData) : Prop where
  map : Mapped m.dmem (Labels.label vtL).toBitVec 48
  nw : NoWrap (Labels.label vtL).toBitVec 48
  w : Apart (Labels.label vtL).toBitVec 48 (W SX m) (SX + 1152)
  g : Apart (Labels.label vtL).toBitVec 48 base size
  cl : word m.dmem ((Labels.label vtL).toBitVec + 40#64) = (Labels.label TfB.clL).toBitVec

/-- `done`'s vtable at every entry. -/
def VtOk (SX : Nat) : Prop := ∀ m, Pre SX m → Vt SX m

/-- **`XB` through a walk** writing region 0 off the caller's words and `XB`'s frame words. -/
theorem XB.walk [Labels] {SX : Nat} {m : MachineData} {p q : BitVec 64} {d : MachineData} (hpre : Pre SX m)
    (hSX : 16 ≤ SX) (h : XB SX m p q d) {R : List (BitVec 64 × Nat)} {vars : Nat → BitVec 64} {ret : BitVec 64}
    {S : SState} {st : MachineState} {lim : List (Nat × Nat × Nat)}
    (hm : Match (Env.ofMachine d R vars ret) S st.data) (hwf : (Env.ofMachine d R vars ret).WF)
    (hww : writesWithin S lim = true) (hr : R[0]? = some (B0 m, 1168)) (hl : lim.all (fun p => p.1 == 0) = true)
    (hav : wordsAvoid ((ws m).map fun p => (p.1 + 16, p.2)) 0 1168 lim = true) (hw0 : limW tq0W lim = true)
    (hw : limW xbWE lim = true) :
    XB SX m p q st.data ∧ SameOutside d.dmem st.data.dmem
      (fun q => ∃ p ∈ lim, (B0 m).toNat + p.2.1 ≤ q.toNat ∧ q.toNat < (B0 m).toNat + p.2.2) := by
  obtain ⟨h0, hf⟩ := TQ0.walk hpre hSX h.toTQ0 hm hwf hww hr hl hav hw0
  have hX := fun x hx => notTQ_lim hpre hSX h.mf hw (d := d) (x := x) hx
  have fK : ∀ o, wO xbWE o → fw m st.data.dmem o = fw m d.dmem o := fun o ho =>
    tq_fw hpre hSX (l := xbWE) (by decide) hf (fun x hx => (hX x hx).2) ho
  have cn := cwN hpre
  refine ⟨⟨⟨h0, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, h.qp, ?_, ?_⟩, hf⟩
  · rw [fK 304 (.inl (by simp [xbWE]))]; exact h.n304
  · rw [fK 208 (.inl (by simp [xbWE]))]; exact h.n208
  · rw [fK 40 (.inl (by simp [xbWE]))]; exact h.w40
  · rw [fK 96 (.inl (by simp [xbWE]))]; exact h.w96
  · exact h.cw.keep hpre h.cb.db.nw hf fun x hx =>
      lim_notBlk hpre hSX h.cb.db (by have := cn.c0; have := cn.it; omega) hw hx
  · rw [fK 56 (.inl (by simp [xbWE]))]; exact h.w56
  · exact ⟨h.qb.ne, h.qb.nw, h.qb.map.of_kept (hm.kept hwf), h.qb.rg, h.qb.fresh,
      (live_lim hpre hSX hw hf q).trans h.qb.lv⟩
  · rw [fK 176 (.inl (by simp [xbWE, tq0W]))]; exact h.qL
  · rw [fK 112 (.inl (by simp [xbWE, tq0W])), fK 120 (.inl (by simp [xbWE, tq0W]))]; exact h.qR

/-- **A twiddle row of `self`**: in the rows' block, apart from the codeword's and the leaves'. -/
theorem rowX_of {SX : Nat} {m d : MachineData} {p : BitVec 64} (hpre : Pre SX m) (hb : TQ0 SX m p d) {L : Nat}
    (hL1 : 0 < L) (hL : L < (argsOf m).ld) :
    TXF.RdB d.dmem (TransformCache.rowAt d.dmem (G m + BitVec.ofNat 64 112) L) (8 * L) p
        (32768 * (argsOf m).items) (fw m d.dmem 176) (32 * 2 ^ (argsOf m).ld) ∧
      (TransformCache.startAt d.dmem (G m + BitVec.ofNat 64 112) L).toNat ≤
        (word d.dmem (G m + BitVec.ofNat 64 112 + BitVec.ofNat 64 16)).toNat ∧
      L ≤ (word d.dmem (G m + BitVec.ofNat 64 112 + BitVec.ofNat 64 16) -
        TransformCache.startAt d.dmem (G m + BitVec.ofNat 64 112) L).toNat := by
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
  have haL := hmf.ap h0
  have hit := cn.it
  unfold NoWrap at hbn
  unfold Apart at hrg haR haL
  have e : (fw m d.dmem 120 + BitVec.ofNat 64 (8 * rowAt (argsOf m).ld ((argsOf m).ld - L - 1))).toNat =
      (fw m d.dmem 120).toNat + 8 * rowAt (argsOf m).ld ((argsOf m).ld - L - 1) := toNat_add_ofNat _ _ (by omega)
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [hre]; exact hbk.map.shift (by omega)
  · rw [hre]; unfold NoWrap; rw [e]; omega
  · rw [hre]; unfold Apart; rw [e]; omega
  · rw [hre]; unfold Apart; rw [e]; omega
  · rw [hre]; unfold Apart; rw [e]; omega
  · rw [hst, h16, tnl (by omega), tnl (by omega)]; omega
  · rw [hst, h16, BitVec.toNat_sub, tnl (by omega), tnl (by omega)]; omega

end

end

end X86.Pilot.WhirCommit
