module

public import X86.Pilot.LayoutBuildKiDefs
public import X86.Pilot.DispatchView

/-!
# `cpu::layout::build`: the inputs' task sees the entry's rows

In a task's view `m1` whose closure holds the rows, `nrows`, the program, the execution and `I` (`KiCl`), and whose
memory agrees with the entry's on the footprint (`kiRo`), every value `KeccakInputsTask` reads is the entry's: the
headers' words, each row's `pc`, `fp`, instruction, cells, pages, sources and lanes (`ki_lane`).
-/

namespace X86.Pilot.LayoutBuild

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.KeccakInputsWalks X86.Pilot.KeccakInputsTask
open X86.Pilot.DispatchKit (inRange_self word_of_agree)

@[expose] public section

/-- A byte of a range at two offsets. -/
theorem inR {a : BitVec 64} {N o j : Nat} (hnw : NoWrap a N) (h : o + j < N) :
    InRange a N (a + BitVec.ofNat 64 o + BitVec.ofNat 64 j) := by
  rw [addr_add]
  exact inRange_self hnw h

theorem kcIdx_le (c : Nat) : kcIdx c ≤ 6 := by unfold kcIdx; split <;> (try split) <;> (try split) <;> omega

/-- The closure in the task's view. -/
structure KiCl (m m1 : MachineData) (I : BitVec 64) : Prop where
  rows : rowsOf m1 = rowsP m 5
  len : lenOf m1 = BitVec.ofNat 64 (nrows m)
  prog : progOf m1 = progP m
  mem : memOf m1 = execP m
  out : KeccakInputsTask.outOf m1 = I

section
variable [XHostV] [AllocModel] {D : Nat} {V : Vals} {m m1 : MachineData} {I : BitVec 64}

omit [AllocModel] in
theorem ki_pPtr (hc : KiCl m m1 I) (hpn : NoWrap (progP m) 24) (hag : ∀ p, kiRo m p → m1.dmem.get? p = m.dmem.get? p) :
    pPtr m1 = pw m 8 := by
  unfold pPtr pw
  rw [hc.prog]
  exact word_of_agree hpn (by decide) fun p hp => hag p (.inl hp)

omit [AllocModel] in
theorem ki_pLen (hc : KiCl m m1 I) (hpn : NoWrap (progP m) 24) (hag : ∀ p, kiRo m p → m1.dmem.get? p = m.dmem.get? p) :
    pLen m1 = pw m 16 := by
  unfold pLen pw
  rw [hc.prog]
  exact word_of_agree hpn (by decide) fun p hp => hag p (.inl hp)

omit [AllocModel] in
theorem ki_mPtr (hc : KiCl m m1 I) (hen : NoWrap (execP m) 24) (hag : ∀ p, kiRo m p → m1.dmem.get? p = m.dmem.get? p) :
    mPtr m1 = ew m 8 := by
  unfold mPtr ew
  rw [hc.mem]
  exact word_of_agree hen (by decide) fun p hp => hag p (.inr (.inl hp))

omit [AllocModel] in
theorem ki_mLen (hc : KiCl m m1 I) (hen : NoWrap (execP m) 24) (hag : ∀ p, kiRo m p → m1.dmem.get? p = m.dmem.get? p) :
    mLen m1 = ew m 16 := by
  unfold mLen ew
  rw [hc.mem]
  exact word_of_agree hen (by decide) fun p hp => hag p (.inr (.inl hp))

omit [XHostV] [AllocModel] in
theorem ki_rowA (hc : KiCl m m1 I) (i : Nat) : rowA m1 i = kiRow m i := by
  unfold rowA kiRow
  rw [hc.rows]

variable (hk : KIn D V m) (hc : KiCl m m1 I) (hpn : NoWrap (progP m) 24) (hen : NoWrap (execP m) 24)
  (hag : ∀ p, kiRo m p → m1.dmem.get? p = m.dmem.get? p)
include hk hc hag

theorem ki_pc {i : Nat} (hi : i < nrows m) : pcOf m1 i = kiPc m i := by
  unfold pcOf kiPc
  rw [ki_rowA hc]
  congr 1
  exact wordN_congr fun j hj => hag _ (.inr (.inr (.inr (.inr (.inl (by
    unfold kiRow; exact inR hk.rNw (by omega)))))))

theorem ki_fp {i : Nat} (hi : i < nrows m) : fpOf m1 i = kiFp m i := by
  unfold fpOf kiFp
  rw [ki_rowA hc]
  exact wordN_congr fun j hj => hag _ (.inr (.inr (.inr (.inr (.inl (by
    unfold kiRow; rw [addr_add]; exact inR hk.rNw (by omega)))))))

include hpn in
theorem ki_ins {i : Nat} (hi : i < nrows m) : insA m1 i = kiIns m i := by
  unfold insA kiIns
  rw [ki_pPtr hc hpn hag, ki_pc hk hc hag hi]

omit hc in
/-- A byte of row `i`'s instruction. -/
theorem ki_byte {i j : Nat} (hi : i < nrows m) (hj : j < 40) :
    m1.dmem.get? (kiIns m i + BitVec.ofNat 64 j) = m.dmem.get? (kiIns m i + BitVec.ofNat 64 j) := by
  have hpc := (hk.rows i hi).pcLt
  exact hag _ (.inr (.inr (.inr (.inr (.inr (.inl (by unfold kiIns; exact inR hk.iNw (by omega))))))))

include hpn in
theorem ki_tag {i : Nat} (hi : i < nrows m) : byteAt m1.dmem (insA m1 i) = byteAt m.dmem (kiIns m i) := by
  unfold byteAt
  rw [ki_ins hk hc hpn hag hi]
  have := ki_byte hk hag hi (j := 0) (by decide)
  rw [BitVec.add_zero] at this
  rw [this]

include hpn in
theorem ki_odd {i : Nat} (hi : i < nrows m) : oddOf m1 i = kiOdd m i := by
  unfold oddOf kiOdd byteAt
  rw [ki_ins hk hc hpn hag hi, ki_byte hk hag hi (by decide)]

include hpn in
theorem ki_op {i k : Nat} (hi : i < nrows m) (hk6 : k ≤ 6) : opW m1 i k = kiOp m i k := by
  unfold opW kiOp
  rw [ki_ins hk hc hpn hag hi]
  exact wordN_congr fun j hj => by rw [addr_add]; exact ki_byte hk hag hi (by omega)

include hpn in
theorem ki_cell {i c : Nat} (hi : i < nrows m) : cellA m1 i c = kiCell m i c := by
  unfold cellA kiCell
  rw [ki_fp hk hc hag hi, ki_op hk hc hpn hag hi (kcIdx_le c)]

include hpn hen in
theorem ki_src {i c : Nat} (hi : i < nrows m) (hc13 : c < 13) : srcOf m1 i c = kiSrc m i c := by
  unfold srcOf kiSrc kiIn
  rw [ki_cell hk hc hpn hag hi, ki_mLen hc hen hag, ki_page]
  by_cases hh : kiCell m i c / 2 ^ 16 < (ew m 16).toNat
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hh), ite_eq_left_of_eq_true _ _ (eq_true hh)]
    rw [word_of_agree ((hk.rows i hi).pg c hc13 hh).1 (by decide) fun p hp =>
      hag p (.inr (.inr (.inr (.inr (.inr (.inr ⟨i, hi, c, hc13, .inl ⟨hh, hp⟩⟩))))))]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hh), ite_eq_right_of_eq_false _ _ (eq_false hh)]
where
  ki_page (p : Nat) : pageA m1 p = kiPage m p := by
    unfold pageA kiPage
    rw [ki_mPtr hc hen hag]

include hpn hen in
theorem ki_lane {i l : Nat} (hi : i < nrows m) (hl : l < 25) : laneOut m1 i l = kiLane m i l := by
  unfold laneOut kiLane
  rw [ki_odd hk hc hpn hag hi]
  rcases hls : LanesOfCells.laneSrc (kiOdd m i == 1) l with _ | o
  · rfl
  · obtain ⟨h1, h2⟩ := laneSrc_ok hl hls
    show word m1.dmem (srcOf m1 i (o / 16) + _) = word m.dmem (kiSrc m i (o / 16) + _)
    rw [ki_src hk hc hpn hen hag hi h1]
    exact word_of_agree ((hk.rows i hi).sNw _ h1) h2 fun p hp =>
      hag p (.inr (.inr (.inr (.inr (.inr (.inr ⟨i, hi, o / 16, h1, .inr hp⟩))))))

end

end

end X86.Pilot.LayoutBuild
