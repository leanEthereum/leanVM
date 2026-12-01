module

public import X86.Pilot.LayoutBuildKiView
public import X86.Pilot.LayoutBuildDisp

/-!
# `cpu::layout::build`: the inputs' dispatch family

`dispatch(nrows, New_call_19, &(rows, nrows, prog, exec, I))`'s tasks (`kiF m I`): stack 584, inputs the closure's
40 bytes and the entry's footprint (`kiRo`), range `s..e`'s outputs its slots of `I` (200 bytes a row), its result
each row's lanes `kiLane`. What the dispatch entry knows (`KiD`); a task's view agrees with the entry on the
footprint (`kiAg`); each row's `ItemOk` in a view (`ki_item`).
-/

namespace X86.Pilot.LayoutBuild

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.KeccakInputsWalks X86.Pilot.KeccakInputsTask
open X86.Pilot.DispatchKit
open X86.End (stackWin)

@[expose] public section

/-- A sub-range keeps apartness. -/
theorem apSub {a b : BitVec 64} {N k o n : Nat} (h : Apart a N b k) (hnw : NoWrap a N) (ho : o + n ≤ N) (hn : 0 < n) :
    Apart (a + BitVec.ofNat 64 o) n b k := by
  unfold Apart NoWrap at *
  rw [toNat_add_ofNat _ _ (by omega)]
  omega

section
variable [XHostV]

/-- **The inputs' dispatch family.** -/
def kiF (m : MachineData) (I : BitVec 64) : Family where
  S := 584
  ro := fun m0 p => InRange (dataOf m0) 40 p ∨ kiRo m p
  out := fun m0 s e p => e ≤ nOf m0 ∧ InRange (I + BitVec.ofNat 64 (200 * s)) (200 * (e - s)) p
  post := fun _ s e _ m1' => ∀ x, s ≤ x → x < e → ∀ l < 25,
    word m1'.dmem (I + BitVec.ofNat 64 (200 * x + 8 * l)) = kiLane m x l

variable [AllocModel]

/-- **What the dispatch entry knows**: the closure's words, `nrows` tasks, the closure data memory at the entry
(the frame), the footprint as at the entry, `I` data memory and fresh at the entry, the headers, the task's code. -/
structure KiD (D : Nat) (V : Vals) (m d : MachineData) (I : BitVec 64) : Prop where
  c0 : word d.dmem (dataOf d) = rowsP m 5
  c8 : word d.dmem (dataOf d + BitVec.ofNat 64 8) = BitVec.ofNat 64 (nrows m)
  c16 : word d.dmem (dataOf d + BitVec.ofNat 64 16) = progP m
  c24 : word d.dmem (dataOf d + BitVec.ofNat 64 24) = execP m
  c32 : word d.dmem (dataOf d + BitVec.ofNat 64 32) = I
  nn : nOf d = nrows m
  n64 : 200 * nrows m < 2 ^ 64
  cMap : Mapped d.dmem (dataOf d) 40
  cNw : NoWrap (dataOf d) 40
  cEnt : ∀ p, InRange (dataOf d) 40 p → (m.dmem.get? p).isSome
  agree : ∀ p, kiRo m p → d.dmem.get? p = m.dmem.get? p
  oMap : Mapped d.dmem I (200 * nrows m)
  oNw : NoWrap I (200 * nrows m)
  oNone : ∀ p, InRange I (200 * nrows m) p → m.dmem.get? p = none
  pn : NoWrap (progP m) 24
  en : NoWrap (execP m) 24
  pe : Apart (progP m) 24 (execP m) 24
  kin : KIn D V m
  call : callOf d = Labels.label X86.Code.F.New_call_8c44fde2.sym

section
variable {D : Nat} {V : Vals} {m d m1 : MachineData} {I : BitVec 64} {s e : Nat}

/-- Range `s..e`'s slots inside `I`. -/
theorem ki_sub (hD : KiD D V m d I) (hs : s ≤ e) (he : e ≤ nrows m) {p : BitVec 64}
    (hp : InRange (I + BitVec.ofNat 64 (200 * s)) (200 * (e - s)) p) : InRange I (200 * nrows m) p := by
  have := hD.n64
  have h := outIdx hp (by omega)
  unfold InRange
  omega

/-- A task's view agrees with the entry on the footprint. -/
theorem kiAg (hD : KiD D V m d I) (hi : TaskIn (kiF m I) d s e m1) :
    ∀ p, kiRo m p → m1.dmem.get? p = m.dmem.get? p := fun p hp =>
  (hi.shared p (.inl (.inr hp))).trans (hD.agree p hp)

theorem ki_se (hD : KiD D V m d I) (hi : TaskIn (kiF m I) d s e m1) (hs : s < e) (he : e ≤ nOf d) :
    sOf m1 = s ∧ eOf m1 = e ∧ KiCl m m1 I := by
  have hn := hD.n64
  rw [hD.nn] at he
  have hclo : clOf m1 = dataOf d := hi.data
  have cw : ∀ o, o + 8 ≤ 40 → word m1.dmem (clOf m1 + BitVec.ofNat 64 o) = word d.dmem (dataOf d + BitVec.ofNat 64 o) :=
    fun o ho => by rw [hclo]; exact word_of_agree hD.cNw ho fun p hp => hi.shared p (.inl (.inl hp))
  have c0 := cw 0 (by decide)
  rw [BitVec.add_zero, BitVec.add_zero] at c0
  refine ⟨?_, ?_, ⟨c0.trans hD.c0, (cw 8 (by decide)).trans hD.c8, (cw 16 (by decide)).trans hD.c16,
    (cw 24 (by decide)).trans hD.c24, (cw 32 (by decide)).trans hD.c32⟩⟩
  · unfold sOf
    rw [show m1.regs.get64 .rsi = BitVec.ofNat 64 s from hi.start, BitVec.toNat_ofNat]
    show s % 2 ^ 64 = s
    omega
  · unfold eOf
    rw [show m1.regs.get64 .rdx = BitVec.ofNat 64 e from hi.stop, BitVec.toNat_ofNat]
    show e % 2 ^ 64 = e
    omega

/-- A footprint region apart from the task's stack and its slots. -/
theorem ki_reg (hD : KiD D V m d I) (hi : TaskIn (kiF m I) d s e m1) (hs : s < e) (he : e ≤ nrows m)
    {a : BitVec 64} {n : Nat} (hn : 0 < n) (hnw : NoWrap a n) (hR : ∀ p, InRange a n p → kiRo m p) :
    Mapped m1.dmem a n ∧ Apart a n (G m1) 592 ∧
      Apart a n (I + BitVec.ofNat 64 (200 * s)) (200 * (e - s)) := by
  have hag := kiAg hD hi
  refine ⟨fun j hj => ?_, apart_of_notIn hn (by decide) fun p hp hk => hi.apart p hk (.inl (.inr (hR p hp))),
    apart_of_notIn hn (by omega) fun p hp ho => ?_⟩
  · have hr := hR _ (inRange_self hnw hj)
    rw [hag _ hr]
    exact (hD.kin.ro _ hr).1
  · have h1 := (hD.kin.ro p (hR p hp)).1
    rw [hD.oNone p (ki_sub hD (Nat.le_of_lt hs) he ho)] at h1
    exact absurd h1 (by decide)

end

end

end

end X86.Pilot.LayoutBuild
