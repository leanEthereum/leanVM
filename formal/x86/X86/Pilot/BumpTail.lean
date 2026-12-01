module

public import X86.Pilot.BumpCall2

/-!
# `Mem::bump_access_counts`: the turn's writes

`E18`: `w18`'s environment back from `at` (the frame, the cell, the `Mem`'s header, output slot `i`), well formed
(`env18`) and matched (`match18`). `post18`: a leaf of `w18` (its writes `wrOk`) leaves turn `i + 1`'s memory facts
(`Mem19`): the count and `counts` bumped as `bstep` (`count_write`), output slot `i` the old count.
-/

namespace X86.Pilot.Bump

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.ExecPages X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsCongr X86.Pilot.ExecScalarsKeep
  X86.Pilot.ExecScalarsMemCall X86.Pilot.PutStore X86.Pilot.Put X86.Pilot.ExecScalarsMemSpec
  X86.Pilot.ExecScalarsCuts X86.Code.F.Bump_access_counts_e4dfe3e1

@[expose] public section

theorem apart_sub1 {a a' b : BitVec 64} {n n' k : Nat} (h : Apart a' n' b k) (h1 : a'.toNat ≤ a.toNat)
    (h2 : a.toNat + n ≤ a'.toNat + n') : Apart a n b k := by
  unfold Apart at *; omega

variable [AllocModel] [XHostV] {m : MachineData}

/-- `w18`'s environment. -/
def E18 (m : MachineData) (i : Nat) (st : MachineState) : Env :=
  Env.ofMachine st.data [(F m, 72), (cellAddr st.data.dmem (MOf m) (cAt m i), 20), (MOf m, 140),
    (oOf m + BitVec.ofNat 64 (4 * i), 4)] (fun _ => 0) 0

omit [XHostV] in
/-- The cell inside its page. -/
theorem cell_in {d : DataMem} {M : BitVec 64} (hi : MemInv d M) {c : Nat} (hc : c / 65536 < lenAt d M) :
    (cellAddr d M c).toNat = (pptr d M (c / 65536)).toNat + 24 * (c % 65536) ∧
      24 * (c % 65536) + 24 ≤ 1572864 ∧ (pptr d M (c / 65536)).toNat + 1572864 ≤ 2 ^ 64 := by
  have hP := (hi.pages.own _ hc).2.2.2.1
  have hr : c % 65536 < 65536 := Nat.mod_lt _ (by decide)
  unfold NoWrap at hP
  exact ⟨by unfold cellAddr; exact X86.Sym.toNat_add_ofNat _ _ (by omega), by omega, hP⟩

omit [XHostV] in
/-- The header: data memory now. -/
theorem hdr_ok (hp : P m) {d : DataMem} (he : Eff m.dmem d (MOf m) (Xs m)) : Mapped d (MOf m) 144 :=
  kept_of he hp.mc.hMap fun j hj ⟨b, hb, hin⟩ => by
    have hb0 : b.2 ≠ 0 := fun h0 => by unfold InRange at hin; omega
    exact inRange_both (hp.mc.hdr b hb hb0) (hp.mc.inv.own b hb hb0).2 hp.mc.hNw hin (inRange_self hp.mc.hNw hj)

theorem env18 {k i : Nat} (hpre : BumpPre m) {st : MachineState} (hA : A18 k m i st) : (E18 m i st).WF := by
  have hp := P.of hpre
  obtain ⟨g1, g2, g3, g4⟩ := geo hp
  have hi := hA.lt
  have mF := win_mapped hp hA.eff (a := F m) (k := 72) (by rw [g2]; omega_only [g3]) (by rw [g2]; omega_only [g3])
  obtain ⟨c1, c2, c3⟩ := cell_in hA.inv hA.clt
  have hP := hA.inv.pages.own _ hA.clt
  have mC := part_ok hP.2.2.1 hP.2.2.2.1 (Kept.refl _) (b := cellAddr st.data.dmem (MOf m) (cAt m i)) (n := 20)
    (by rw [c1]; omega_only []) (by rw [c1]; omega_only [c2])
  have mM : Mapped st.data.dmem (MOf m) 140 ∧ NoWrap (MOf m) 140 :=
    ⟨(hdr_ok hp hA.eff).mono (by decide), hp.mc.hNw.mono (by decide)⟩
  have hOn := slot_nw hp.oN hi
  have hOin : ∀ j < 4, InRange (oOf m) (4 * nOf m) (oOf m + BitVec.ofNat 64 (4 * i) + BitVec.ofNat 64 j) :=
    fun j hj => slot_in hp.oN hi hj
  have hOm : Mapped m.dmem (oOf m + BitVec.ofNat 64 (4 * i)) 4 := fun j hj => by
    have := hp.oM (4 * i + j) (by omega_only [hi, hj])
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact this
  have mO : Mapped st.data.dmem (oOf m + BitVec.ofNat 64 (4 * i)) 4 :=
    kept_of hA.eff hOm fun j hj => (hp.oX _ (hOin j hj)).1
  have hFm : Mapped m.dmem (F m) 72 := fun j hj => win_map hp (frame_win hp hj)
  -- the cell's page against the frame and the output slot
  have pF := blk_apart hA.eff hA.inv (mem_page hA.clt) (show (1572864 : Nat) ≠ 0 by decide) (by decide) hFm mF.2
    fun j hj => win_notMem hp (frame_win hp hj)
  have pO := blk_apart hA.eff hA.inv (mem_page hA.clt) (show (1572864 : Nat) ≠ 0 by decide) (by decide) hOm hOn
    fun j hj => (hp.oX _ (hOin j hj)).1
  have aCF : Apart (cellAddr st.data.dmem (MOf m) (cAt m i)) 20 (F m) 72 :=
    apart_sub1 pF (by rw [c1]; omega_only []) (by rw [c1]; omega_only [c2])
  have aCO : Apart (cellAddr st.data.dmem (MOf m) (cAt m i)) 20 (oOf m + BitVec.ofNat 64 (4 * i)) 4 :=
    apart_sub1 pO (by rw [c1]; omega_only []) (by rw [c1]; omega_only [c2])
  have aCM : Apart (cellAddr st.data.dmem (MOf m) (cAt m i)) 20 (MOf m) 140 :=
    (apart_sub1 (hA.hdr _ (mem_page hA.clt) (show (1572864 : Nat) ≠ 0 by decide)) (by rw [c1]; omega_only [])
      (by rw [c1]; omega_only [c2])).mono (Nat.le_refl _) (by decide)
  have aFM : Apart (F m) 72 (MOf m) 140 := by
    have h := apart_symm (apart_sub hp.mc.hW (b := F m) (k := 72) (by rw [g1, g2]; omega_only [g3])
      (by rw [g1, g2, cStk_eq]; omega_only [g3]))
    exact h.mono (Nat.le_refl _) (by decide)
  have aFO : Apart (F m) 72 (oOf m + BitVec.ofNat 64 (4 * i)) 4 := apart_of_out mF.2 (by decide) (by decide)
    fun j hj h => by
      obtain ⟨hk, he⟩ := inRange_eq h
      have hw := frame_win hp hk
      rw [he] at hw
      exact (hp.oX _ (hOin j hj)).2.1 hw
  have hoN := hp.oN
  unfold NoWrap at hoN
  have eo : (oOf m + BitVec.ofNat 64 (4 * i)).toNat = (oOf m).toNat + 4 * i :=
    X86.Sym.toNat_add_ofNat _ _ (by omega_only [hoN, hi])
  have aMO : Apart (MOf m) 140 (oOf m + BitVec.ofNat 64 (4 * i)) 4 :=
    (apart_symm (apart_sub1 hp.oH (a := oOf m + BitVec.ofNat 64 (4 * i)) (n := 4) (by rw [eo]; omega_only [])
      (by rw [eo]; omega_only [hi]))).mono (by decide) (Nat.le_refl _)
  rw [Apart] at aCF aCO aCM aFM aFO aMO
  unfold E18
  env_with [mF, mC, mM, ⟨mO, hOn⟩] [aCF, aCO, aCM, aFM, aFO, aMO]

theorem match18 {k i : Nat} {st : MachineState} (hA : A18 k m i st) : Match (E18 m i st) S18 st.data := by
  have h1 := hA.rsp
  have h2 := hA.rax
  have h3 := hA.r12
  have h4 := hA.rbx
  have h5 := hA.r13
  unfold E18
  match_with using [S18] [h1, h2, h3, h4, h5] []

end

end X86.Pilot.Bump
