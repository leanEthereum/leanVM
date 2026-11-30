module

public import X86.Pilot.NodeAggCallees
public import X86.Pilot.NewCall0XChHmLab

/-!
# `New_call`'s adapter: the signer arms' preconditions from the node's

The node states the pool task's precondition as `NodeAggCallees.TaskH.TaskP`; the leanXMSS arm asks
`NewCall0XModel.PX`, the leanSPHINCS one `NewCall0SModel.PS`. `px_of`, `ps_of`: `TaskP` gives both. The placement of
the tables the arms read (`g_pow`'s, Keccak's round constants, `path_range`'s heights) and the stream names' labels
below `2 ^ 32` come from every data item at its address in the binary (`TaskP.bin`), decided.
-/

namespace X86.Pilot.NewCall0AdPre

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Code X86.Pilot.PushKit X86.Pilot.ADCallees X86.Pilot.NewCall0Model
open X86.Pilot.NodeAggModel X86.Pilot.NodeAggCallees X86.Pilot.NodeAggCallees.TaskH
open X86.Pilot.NewCall0XChHmLab (atB atB2)

@[expose] public section

/-- A range apart from another: so is its part. -/
theorem apart_shift {a b : BitVec 64} {n n' o k : Nat} (h : Apart a n b n') (ha : NoWrap a n) (hle : o + k ≤ n)
    (hk : 0 < k) : Apart (a + BitVec.ofNat 64 o) k b n' := by
  unfold Apart NoWrap at *
  rw [toNat_add_ofNat _ _ (by omega)]
  omega

section
variable [XHost]

theorem imgApart_rev {A B C : BitVec 64 × Nat} (h : ImgApart [A, B, C]) : ImgApart [C, B, A] :=
  fun q hq ⟨r, hr, hin⟩ => h q hq ⟨r, List.mem_reverse.mp (show r ∈ [A, B, C].reverse from hr), hin⟩

end

section
variable [AllocModel]

theorem RdOk.mono {m : MachineData} {a : BitVec 64} {n k : Nat} (h : RdOk m a n) (hk : k ≤ n) : RdOk m a k :=
  ⟨h.1.mono hk, h.2.1.mono hk, h.2.2.1.mono hk (Nat.le_refl _), h.2.2.2.1.mono hk (Nat.le_refl _),
    h.2.2.2.2.mono hk (Nat.le_refl _)⟩

theorem RdOk.sub {m : MachineData} {a : BitVec 64} {n o k : Nat} (h : RdOk m a n) (hle : o + k ≤ n) (hk : 0 < k) :
    RdOk m (a + BitVec.ofNat 64 o) k :=
  ⟨h.1.shift hle, h.2.1.shift hle hk, apart_shift h.2.2.1 h.2.1 hle hk, apart_shift h.2.2.2.1 h.2.1 hle hk,
    apart_shift h.2.2.2.2 h.2.1 hle hk⟩

theorem ro_of {m : MachineData} {a : BitVec 64} {n : Nat} (h : RdOk m a n) : NewCall0XModel.RO m a n :=
  ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2, h.2.2.1⟩

end

/-! ## The image's placement -/

section
variable [XHost]

theorem labX (hb : image.AtBinary) :
    ∀ j ∈ [15, 16, 17, 18, 19, 20], (Labels.label (NewCall0XModel.anonL j)).toBitVec.toNat < 2 ^ 32 := by
  intro j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact atB (P := fun a => a < 2 ^ 32) hb (by decide +kernel)

theorem labS (hb : image.AtBinary) :
    ∀ j ∈ [3, 4, 19, 21, 22, 23, 24, 25], (Labels.label (NewCall0SModel.anonS j)).toBitVec.toNat < 2 ^ 32 := by
  intro j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact atB (P := fun a => a < 2 ^ 32) hb (by decide +kernel)

theorem gLo (hb : image.AtBinary) : NoWrap GPow.loT 524288 :=
  atB (l := GPow.loL) (P := fun a => a + 524288 ≤ 2 ^ 64) hb (by decide +kernel)

theorem gHi (hb : image.AtBinary) : NoWrap GPow.hiT 524288 :=
  atB (l := GPow.hiL) (P := fun a => a + 524288 ≤ 2 ^ 64) hb (by decide +kernel)

theorem gM (hb : image.AtBinary) : NoWrap GPow.mT 8 :=
  atB (l := GPow.mL) (P := fun a => a + 8 ≤ 2 ^ 64) hb (by decide +kernel)

theorem gAp (hb : image.AtBinary) : Apart GPow.loT 524288 GPow.hiT 524288 :=
  atB2 (l := GPow.loL) (l' := GPow.hiL) (P := fun a b => a + 524288 ≤ b ∨ b + 524288 ≤ a) hb (by decide +kernel)

theorem prN (hb : image.AtBinary) : NoWrap (Labels.label ".Lanon.2a5b96b8005186808ee6a69cd09d91e1.1").toBitVec 24 :=
  atB (P := fun a => a + 24 ≤ 2 ^ 64) hb (by decide +kernel)

theorem rcN (hb : image.AtBinary) : NoWrap (KeccakF.tbl KeccakF.rcL) 192 :=
  (NewCall0XChHmLab.Lab.of_atBinary hb).rc.nw

end

/-! ## The arms' preconditions -/

section
variable [XHost] [AllocModel] {F : Fns} {m : MachineData}

/-- A leanXMSS slot's indices and element. -/
theorem slotX (hp : TaskP F m) {i : Nat} (h1 : nC m ≤ i) (h2 : i < nC m + nX m) :
    (i - nC m < lenAt m.dmem (NewCall0XModel.roX m) ∧
      (NewCall0XModel.xJ m i).toNat < lenAt m.dmem (NewCall0XModel.rxV m)) ∧
    RdOk m (NewCall0XModel.xT m i) 2468 := by
  obtain ⟨hi, hr⟩ := hp.sig i h1 (.inl h2)
  simp only [IdxOk, rdI, show ¬i < nC m by omega, h2, ite_false, ite_true] at hi hr
  exact ⟨hi, hr _ (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr
    (List.mem_singleton_self _)))))))⟩

/-- A leanSPHINCS slot's indices and element. -/
theorem slotS (hp : TaskP F m) {i : Nat} (h1 : nC m + nX m ≤ i) (h2 : i < eOf m) :
    (NewCall0SModel.sI m i < lenAt m.dmem (NewCall0SModel.roS m) ∧
      (NewCall0SModel.sJ m i).toNat < lenAt m.dmem (NewCall0SModel.rsV m)) ∧
    RdOk m (NewCall0SModel.sT m i) 7804 := by
  obtain ⟨hi, hr⟩ := hp.sig i (by omega) (.inr h2)
  simp only [IdxOk, rdI, show ¬i < nC m by omega, show ¬i < nC m + nX m by omega, ite_false] at hi hr
  exact ⟨hi, hr _ (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr
    (List.mem_singleton_self _)))))))⟩

/-- **The leanXMSS arm's precondition** from the node's. -/
theorem px_of (hp : TaskP F m) : NewCall0XModel.PX m := by
  obtain ⟨hro, hrx, -, -, hroE, -⟩ := hp.raw
  have hb := hp.bin
  refine {
    img := hp.img, roM := ⟨hro.1, hro.2.1⟩, rxM := ⟨hrx.1, hrx.2.1⟩, nXl := ?_, roE := ⟨hroE.1, hroE.2.1⟩,
    jLt := fun i h1 h2 => (slotX hp h1 h2).1.2,
    tM := fun i h1 h2 => ro_of (slotX hp h1 h2).2,
    imgA := hp.imgA, lab := labX hb, gT := ⟨gLo hb, gHi hb, gM hb, gAp hb⟩, rcN := rcN hb,
    c0R := ro_of hp.cnt.1, c48R := ro_of hp.cnt.2.1, c64R := ro_of (RdOk.mono hp.cnt.2.2 (by omega)), roR := ro_of hro,
    roER := fun i h1 h2 => ro_of (RdOk.sub hroE (by have := (slotX hp h1 h2).1.1; omega) (by omega)),
    rxR := ro_of hrx, nCX := hp.nCX }
  rcases Nat.eq_zero_or_pos (nX m) with h0 | h0
  · omega
  · have := (slotX hp (i := nC m + nX m - 1) (by omega) (by omega)).1.1
    omega

/-- **The leanSPHINCS arm's precondition** from the node's. -/
theorem ps_of (hp : TaskP F m) : NewCall0SModel.PS m := by
  obtain ⟨-, -, hro, hrs, -, hroE⟩ := hp.raw
  have hb := hp.bin
  have hc := hp.cnt.2.2
  exact {
    img := hp.img, cM := ⟨hc.1.shift (by omega), hc.2.1.shift (by omega) (by omega)⟩,
    roM := ⟨hro.1, hro.2.1⟩, rsM := ⟨hrs.1, hrs.2.1⟩, iLt := fun i h1 h2 => (slotS hp h1 h2).1.1,
    roE := ⟨hroE.1, hroE.2.1⟩, jLt := fun i h1 h2 => (slotS hp h1 h2).1.2,
    tM := fun i h1 h2 => (fun h => ⟨h.1, hp.sEnd i h1 h2, h.2.2.2.1, h.2.2.2.2, h.2.2.1⟩) (slotS hp h1 h2).2,
    imgK := imgApart_rev hp.imgA, rcNw := rcN hb, gNw := ⟨gLo hb, gHi hb, gM hb⟩, gA := gAp hb, lab := labS hb,
    sz := hp.sz, prNw := prN hb, c64R := ro_of hc, roR := ro_of hro,
    roER := fun i h1 h2 => ro_of (RdOk.sub hroE (by have := (slotS hp h1 h2).1.1; omega) (by omega)),
    rsR := ro_of hrs }

end

end

end X86.Pilot.NewCall0AdPre
