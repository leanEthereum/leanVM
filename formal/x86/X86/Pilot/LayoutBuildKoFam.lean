module

public import X86.Pilot.LayoutBuildKiPre
public import X86.Pilot.LayoutBuildTailKit
public import X86.Spec.Kit
public import X86.Spec.CallFrame
public import X86.Code.F.Layout_build_449cb0cf
public import X86.Code.F.New_call_8c44fde2
public import X86.Code.F.New_call_b9e235f4
public import X86.Sym
public import X86.Pilot.LayoutBuildWinEntry
public import X86.Cfg.Tac2
public import X86.Pilot.KeccakOutputs

/-!
# `cpu::layout::build`: the outputs' dispatch family

`dispatch(ceil(nrows / 64), New_call_9, &(O, 64, nrows, n))`'s tasks (`koF m V O`): stack 2160, inputs the closure's
24 bytes and the permutation's tables (`koRo`), range `s..e`'s outputs the states of its chunks of 64 (`Rg`), its
result each of them Keccak-f[1600] of its inputs' lanes. `KOut`, what the precondition's `TP` must give for it: the
tables' bytes at the entry, data memory outside the window and the registry, not wrapping, aligned, apart, the task's
label below `2^32`. What the dispatch entry knows (`KoD`); the closure in a task's view (`ko_se`).
-/

namespace X86.Pilot.LayoutBuild

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Model.Keccak
open X86.Pilot.DispatchKit
open X86.Pilot.KeccakF (rcL rcBytes rcBytes_length tbl lanesAt)
open X86.Pilot.PermuteAvx2 (m0L m1L maskBytes)
open X86.Pilot.KeccakOutputs (Rg)
open X86.End (stackWin)

@[expose] public section

section
variable [XHostV]

/-- The permutation's tables: round constants, the two rotation masks. -/
def koRo (p : BitVec 64) : Prop := InRange (tbl rcL) 192 p ∨ InRange (tbl m0L) 32 p ∨ InRange (tbl m1L) 32 p

/-- **The outputs' dispatch family.** -/
def koF (m : MachineData) (V : Vals) (O : BitVec 64) : Family where
  S := 2160
  ro := fun m0 p => InRange (dataOf m0) 24 p ∨ koRo p
  out := fun m0 s e p => e ≤ nOf m0 ∧ Rg O (s * 64) (min (e * 64) (nrows m)) p
  post := fun _ s e _ m1' => ∀ t, s * 64 ≤ t → t < min (e * 64) (nrows m) → ∀ l < 25,
    word m1'.dmem (O + BitVec.ofNat 64 (200 * t + 8 * l)) = (lane (keccakF1600 (stOf (V.inp t))) l).toBitVec

variable [AllocModel]

/-- **What the outputs' dispatch needs at the entry.** -/
structure KOut (D : Nat) (m : MachineData) : Prop where
  ro : ∀ p, koRo p → (m.dmem.get? p).isSome ∧ ¬InRange (W D m) (wN D + 8) p ∧ ¬InRange base size p
  rcAt : BytesAt m.dmem (tbl rcL) rcBytes
  rcNw : NoWrap (tbl rcL) 192
  m0At : BytesAt m.dmem (tbl m0L) (maskBytes 1)
  m0Nw : NoWrap (tbl m0L) 32
  m0Al : (tbl m0L).toNat % 2 ^ 5 = 0
  m1At : BytesAt m.dmem (tbl m1L) (maskBytes 7)
  m1Nw : NoWrap (tbl m1L) 32
  m1Al : (tbl m1L).toNat % 2 ^ 5 = 0
  rcM0 : Apart (tbl rcL) 192 (tbl m0L) 32
  rcM1 : Apart (tbl rcL) 192 (tbl m1L) 32
  m0M1 : Apart (tbl m0L) 32 (tbl m1L) 32
  lab : (Labels.label X86.Code.F.New_call_b9e235f4.sym).toBitVec.toNat < 2 ^ 32

/-- **What the dispatch entry knows**: the closure's words, `ceil(nrows / 64)` tasks, the closure data memory at the
entry (the frame), the tables as at the entry, `O` data memory, fresh at the entry and holding the inputs' lanes. -/
structure KoD (D : Nat) (V : Vals) (m d : MachineData) (O : BitVec 64) : Prop where
  c0 : word d.dmem (dataOf d) = O
  c8 : word d.dmem (dataOf d + BitVec.ofNat 64 8) = BitVec.ofNat 64 64
  c16 : word d.dmem (dataOf d + BitVec.ofNat 64 16) = BitVec.ofNat 64 (nrows m)
  nn : nOf d = (nrows m + 63) / 64
  n64 : 200 * nrows m ≤ 2 ^ 63 - 8
  cMap : Mapped d.dmem (dataOf d) 24
  cNw : NoWrap (dataOf d) 24
  cEnt : ∀ p, InRange (dataOf d) 24 p → (m.dmem.get? p).isSome
  agree : ∀ p, koRo p → d.dmem.get? p = m.dmem.get? p
  oMap : Mapped d.dmem O (200 * nrows m)
  oNw : NoWrap O (200 * nrows m)
  oNone : ∀ p, InRange O (200 * nrows m) p → m.dmem.get? p = none
  inp : InAt V m d.dmem O
  kout : KOut D m
  call : callOf d = Labels.label X86.Code.F.New_call_b9e235f4.sym

section
variable {D : Nat} {V : Vals} {m d m1 : MachineData} {O : BitVec 64} {s e : Nat}

omit [XHostV] [AllocModel] in
/-- Range `s..e`'s states, as offsets of `O`. -/
theorem ko_idx {p : BitVec 64} {N : Nat} (hn : 200 * N < 2 ^ 64) (h : Rg O (s * 64) (min (e * 64) N) p) :
    200 * (s * 64) ≤ (p - O).toNat ∧ (p - O).toNat < 200 * min (e * 64) N := by
  unfold Rg at h
  by_cases hz : min (e * 64) N - s * 64 = 0
  · rw [hz] at h; unfold InRange at h; omega
  have := outIdx h (by omega)
  omega

/-- A task's view agrees with the entry on the tables. -/
theorem koAg (hD : KoD D V m d O) (hi : TaskIn (koF m V O) d s e m1) :
    ∀ p, koRo p → m1.dmem.get? p = m.dmem.get? p := fun p hp =>
  (hi.shared p (.inl (.inr hp))).trans (hD.agree p hp)

/-- The closure in a task's view. -/
theorem ko_se (hD : KoD D V m d O) (hi : TaskIn (koF m V O) d s e m1) (hs : s < e) (he : e ≤ nOf d) :
    KeccakOutputs.sOf m1 = s ∧ KeccakOutputs.eOf m1 = e ∧ KeccakOutputs.baseOf m1 = O ∧
      KeccakOutputs.wOf m1 = 64 ∧ KeccakOutputs.lenOf m1 = nrows m := by
  have hn := hD.n64
  rw [hD.nn] at he
  have hclo : KeccakOutputs.clo m1 = dataOf d := hi.data
  have cw : ∀ o, o + 8 ≤ 24 → word m1.dmem (KeccakOutputs.clo m1 + BitVec.ofNat 64 o) =
      word d.dmem (dataOf d + BitVec.ofNat 64 o) :=
    fun o ho => by rw [hclo]; exact word_of_agree hD.cNw ho fun p hp => hi.shared p (.inl (.inl hp))
  have c0 := cw 0 (by decide)
  rw [BitVec.add_zero, BitVec.add_zero] at c0
  refine ⟨?_, ?_, c0.trans hD.c0, ?_, ?_⟩
  · unfold KeccakOutputs.sOf
    rw [show m1.regs.get64 .rsi = BitVec.ofNat 64 s from hi.start, BitVec.toNat_ofNat]
    show s % 2 ^ 64 = s
    omega
  · unfold KeccakOutputs.eOf
    rw [show m1.regs.get64 .rdx = BitVec.ofNat 64 e from hi.stop, BitVec.toNat_ofNat]
    show e % 2 ^ 64 = e
    omega
  · unfold KeccakOutputs.wOf
    rw [cw 8 (by decide), hD.c8]
    rfl
  · unfold KeccakOutputs.lenOf
    rw [cw 16 (by decide), hD.c16, BitVec.toNat_ofNat]
    show nrows m % 2 ^ 64 = nrows m
    omega

/-- A table apart from the task's stack and from `O`. -/
theorem ko_tab (hD : KoD D V m d O) (hi : TaskIn (koF m V O) d s e m1) {a : BitVec 64} {n : Nat} (hn : 0 < n)
    (hR : ∀ p, InRange a n p → koRo p) :
    Apart (stackWin 2160 m1) 2168 a n ∧ (0 < nrows m → Apart O (200 * nrows m) a n) := by
  refine ⟨apart_of_notIn (by omega) hn fun p hk hp => hi.apart p hk (.inl (.inr (hR p hp))),
    fun h0 => apart_of_notIn (by omega) hn fun p ho hp => ?_⟩
  have h1 := (hD.kout.ro p (hR p hp)).1
  rw [hD.oNone p ho] at h1
  exact absurd h1 (by decide)

end

end

end

end X86.Pilot.LayoutBuild
