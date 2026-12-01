module

public import X86.Pilot.DispatchView
public import X86.Pilot.NC32Model

/-!
# `Folded::transpose`'s dispatch, through `DispatchSpec`

`Folded::transpose` (`Transpose`) calls `dispatch(chunks, New_call_32, &closure)`. Its task family (`fam`): stack 320,
inputs the closure's 48 bytes, the cells `stride`, `len`, `n_lanes` and `v`, range `s..e`'s outputs its chunks of 128
bytes, its result each chunk written (`NC32.RowOk`). At the call, from what `Transpose` knows there (`At`), the task's
contract (`NC32.spec` in the program) gives `Tasks fam m` (`tasks`), and the join every chunk below `chunks`
(`rows`), stated over the dispatch entry's own values (`RowAt`).
-/

namespace X86.Pilot.TransposeDispatch

open X86 X86.Sym X86.Pilot.DispatchKit

@[expose] public section

/-! ## The closure seen from the dispatch entry -/

def cw (m : MachineData) (o : Nat) : BitVec 64 := word m.dmem (dataOf m + BitVec.ofNat 64 o)
def wP (m : MachineData) : BitVec 64 := cw m 0
def hP (m : MachineData) : BitVec 64 := cw m 8
def srcP (m : MachineData) : BitVec 64 := cw m 16
def nP (m : MachineData) : BitVec 64 := cw m 32
def outP (m : MachineData) : BitVec 64 := cw m 40
def W (m : MachineData) : Nat := (word m.dmem (wP m)).toNat
def H (m : MachineData) : Nat := (word m.dmem (hP m)).toNat
def N (m : MachineData) : Nat := (word m.dmem (nP m)).toNat
def sLen (m : MachineData) : Nat := (cw m 24).toNat
def qOf (m : MachineData) (i : Nat) : Nat := 8 * i / W m
def rOf (m : MachineData) (i : Nat) : Nat := 8 * i % W m
def idx (m : MachineData) (i j : Nat) : Nat := (rOf m i + j) * N m + qOf m i
def eLo (m : MachineData) (i j : Nat) : BitVec 64 :=
  if rOf m i + j < H m then word m.dmem (srcP m + BitVec.ofNat 64 (16 * idx m i j)) else 0
def eHi (m : MachineData) (i j : Nat) : BitVec 64 :=
  if rOf m i + j < H m then word m.dmem (srcP m + BitVec.ofNat 64 (16 * idx m i j + 8)) else 0
def rowA (m : MachineData) (i : Nat) : BitVec 64 := outP m + BitVec.ofNat 64 (128 * i)

/-- Chunk `i` written, over the dispatch entry's values. -/
def RowAt (m : MachineData) (d : DataMem) (i : Nat) : Prop :=
  ∀ t < 8, word d (rowA m i + BitVec.ofNat 64 (16 * t)) = eLo m i t ∧
    word d (rowA m i + BitVec.ofNat 64 (16 * t + 8)) = eHi m i t

/-- The inputs. -/
def inp (m : MachineData) (p : BitVec 64) : Prop :=
  InRange (dataOf m) 48 p ∨ InRange (wP m) 8 p ∨ InRange (hP m) 8 p ∨ InRange (nP m) 8 p ∨
    InRange (srcP m) (16 * sLen m) p

/-- **The task family.** -/
def fam : Family where
  S := 320
  ro := inp
  out := fun m s e p ↦ InRange (rowA m s) (128 * (e - s)) p
  post := fun _ s e m1 m1' ↦ ∀ i, s ≤ i → i < e → NC32.RowOk m1'.dmem m1 i

/-- **What `Transpose` knows at the call**: the footprint mapped, not wrapping, the outputs apart from the inputs; a
nonzero stride when there are chunks; every index a chunk reads within `v`. -/
structure At (m : MachineData) : Prop where
  cMap : Mapped m.dmem (dataOf m) 48
  cNw : NoWrap (dataOf m) 48
  wMap : Mapped m.dmem (wP m) 8
  wNw : NoWrap (wP m) 8
  hMap : Mapped m.dmem (hP m) 8
  hNw : NoWrap (hP m) 8
  wh : Apart (wP m) 8 (hP m) 8
  nMap : Mapped m.dmem (nP m) 8
  nNw : NoWrap (nP m) 8
  sMap : Mapped m.dmem (srcP m) (16 * sLen m)
  sNw : NoWrap (srcP m) (16 * sLen m)
  oMap : Mapped m.dmem (outP m) (128 * nOf m)
  oNw : NoWrap (outP m) (128 * nOf m)
  oC : Apart (outP m) (128 * nOf m) (dataOf m) 48
  oW : Apart (outP m) (128 * nOf m) (wP m) 8
  oH : Apart (outP m) (128 * nOf m) (hP m) 8
  oN : Apart (outP m) (128 * nOf m) (nP m) 8
  oS : Apart (outP m) (128 * nOf m) (srcP m) (16 * sLen m)
  big : 8 * nOf m + 8 ≤ 2 ^ 64
  wnz : 0 < nOf m → W m ≠ 0
  sPos : 0 < nOf m → 0 < sLen m
  bnd : ∀ i, i < nOf m → ∀ j < 8, rOf m i + j < H m → idx m i j < sLen m

/-! ## The task's entry -/

section
variable {m m1 : MachineData} {s e : Nat}

theorem rowA_add (m : MachineData) {s : Nat} {i : Nat} (h : s ≤ i) :
    rowA m s + BitVec.ofNat 64 (128 * (i - s)) = rowA m i := by
  unfold rowA
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 128 * s + 128 * (i - s) = 128 * i by omega]

/-- The range's chunks inside the whole output. -/
theorem out_part (hA : At m) (hs : s < e) (he : e ≤ nOf m) :
    NoWrap (rowA m s) (128 * (e - s)) ∧ (rowA m s).toNat = (outP m).toNat + 128 * s := by
  have h := hA.oNw
  unfold NoWrap at h ⊢
  have e1 : (rowA m s).toNat = (outP m).toNat + 128 * s := frame_nat h (by omega)
  exact ⟨by rw [e1]; omega, e1⟩

/-- The closure's words at the task's entry are the dispatch entry's. -/
theorem cw_eq (hA : At m) (hi : TaskIn fam m s e m1) {o : Nat} (ho : o + 8 ≤ 48) : NC32.cw m1 o = cw m o := by
  unfold NC32.cw NC32.clo cw
  rw [show m1.regs.get64 .rdi = dataOf m from hi.data]
  exact word_of_agree hA.cNw ho fun p hp ↦ hi.shared p (.inl (.inl hp))

theorem cell_eq (hi : TaskIn fam m s e m1) {a : BitVec 64} (hn : NoWrap a 8)
    (hin : ∀ p, InRange a 8 p → inp m p) : word m1.dmem a = word m.dmem a := by
  have := word_of_agree (o := 0) hn (Nat.le_refl _) fun p hp ↦ hi.shared p (.inl (hin p hp))
  rwa [BitVec.add_zero] at this

theorem sOf_eq (hA : At m) (hi : TaskIn fam m s e m1) (hs : s < e) (he : e ≤ nOf m) : NC32.sOf m1 = s := by
  have := hA.big
  unfold NC32.sOf
  rw [show m1.regs.get64 .rsi = BitVec.ofNat 64 s from hi.start, BitVec.toNat_ofNat]
  show s % 2 ^ 64 = s
  omega

theorem eOf_eq (hA : At m) (hi : TaskIn fam m s e m1) (he : e ≤ nOf m) : NC32.eOf m1 = e := by
  have := hA.big
  unfold NC32.eOf
  rw [show m1.regs.get64 .rdx = BitVec.ofNat 64 e from hi.stop, BitVec.toNat_ofNat]
  show e % 2 ^ 64 = e
  omega

/-- The values the task reads are the dispatch entry's. -/
structure Same (m m1 : MachineData) : Prop where
  wP : NC32.wP m1 = wP m
  hP : NC32.hP m1 = hP m
  srcP : NC32.srcP m1 = srcP m
  nP : NC32.nP m1 = nP m
  outP : NC32.outP m1 = outP m
  sLen : NC32.sLen m1 = sLen m
  W : NC32.W m1 = W m
  H : NC32.H m1 = H m
  N : NC32.N m1 = N m

theorem same (hA : At m) (hi : TaskIn fam m s e m1) : Same m m1 := by
  have e0 := cw_eq hA hi (o := 0) (by omega)
  have e8 := cw_eq hA hi (o := 8) (by omega)
  have e16 := cw_eq hA hi (o := 16) (by omega)
  have e24 := cw_eq hA hi (o := 24) (by omega)
  have e32 := cw_eq hA hi (o := 32) (by omega)
  have e40 := cw_eq hA hi (o := 40) (by omega)
  refine ⟨e0, e8, e16, e32, e40, by unfold NC32.sLen sLen; rw [e24], ?_, ?_, ?_⟩
  · unfold NC32.W W
    rw [show NC32.wP m1 = wP m from e0, cell_eq hi hA.wNw fun p hp ↦ .inr (.inl hp)]
  · unfold NC32.H H
    rw [show NC32.hP m1 = hP m from e8, cell_eq hi hA.hNw fun p hp ↦ .inr (.inr (.inl hp))]
  · unfold NC32.N N
    rw [show NC32.nP m1 = nP m from e32, cell_eq hi hA.nNw fun p hp ↦ .inr (.inr (.inr (.inl hp)))]

/-- An element the task reads is the dispatch entry's. -/
theorem elem_eq (hA : At m) (hi : TaskIn fam m s e m1) (he : e ≤ nOf m) {i j : Nat} (h2 : i < e) (hj : j < 8) :
    NC32.eLo m1 i j = eLo m i j ∧ NC32.eHi m1 i j = eHi m i j := by
  have hS := same hA hi
  have hq : NC32.qOf m1 i = qOf m i := by unfold NC32.qOf qOf; rw [hS.W]
  have hr : NC32.rOf m1 i = rOf m i := by unfold NC32.rOf rOf; rw [hS.W]
  have hx : NC32.idx m1 i j = idx m i j := by unfold NC32.idx idx; rw [hq, hr, hS.N]
  unfold NC32.eLo NC32.eHi eLo eHi
  rw [hr, hS.H, hx, hS.srcP]
  by_cases hc : rOf m i + j < H m
  · have hb := hA.bnd i (by omega) j hj hc
    have hag : ∀ p, InRange (srcP m) (16 * sLen m) p → m1.dmem.get? p = m.dmem.get? p :=
      fun p hp ↦ hi.shared p (.inl (.inr (.inr (.inr (.inr hp)))))
    simp only [hc, ↓reduceIte]
    exact ⟨word_of_agree hA.sNw (by omega) hag, word_of_agree hA.sNw (by omega) hag⟩
  · simp only [hc, ↓reduceIte, and_self]

/-- A chunk the task wrote, read over the dispatch entry's values. -/
theorem rowAt_of (hA : At m) (hi : TaskIn fam m s e m1) (he : e ≤ nOf m) {d : DataMem} {i : Nat} (h2 : i < e)
    (h : NC32.RowOk d m1 i) : RowAt m d i := by
  have hS := same hA hi
  intro t ht
  obtain ⟨hl, hh⟩ := elem_eq hA hi he h2 ht
  have ha : NC32.rowA m1 i = rowA m i := by unfold NC32.rowA rowA; rw [hS.outP]
  obtain ⟨r1, r2⟩ := h t ht
  rw [ha, hl] at r1
  rw [ha, hh] at r2
  exact ⟨r1, r2⟩

/-- **The task's precondition at every range's entry.** -/
theorem pre_of (hA : At m) (hi : TaskIn fam m s e m1) (hs : s < e) (he : e ≤ nOf m) : NC32.Pre m1 := by
  have hS := same hA hi
  have hs1 := sOf_eq hA hi hs he
  have he1 := eOf_eq hA hi he
  obtain ⟨onw, -⟩ := out_part hA hs he
  have hk := hi.stack
  have knw := stack_nw hk
  obtain ⟨klo, -, kmap⟩ := hk
  have hout : NC32.outOf m1 = rowA m s := by unfold NC32.outOf NC32.rowA rowA; rw [hS.outP, hs1]
  have hn : 128 * (NC32.eOf m1 - NC32.sOf m1) = 128 * (e - s) := by rw [hs1, he1]
  have hclo : NC32.clo m1 = dataOf m := hi.data
  have ag : ∀ p, inp m p → m1.dmem.get? p = m.dmem.get? p := fun p hp ↦ hi.shared p (.inl hp)
  have agO : ∀ p, InRange (rowA m s) (128 * (e - s)) p → m1.dmem.get? p = m.dmem.get? p :=
    fun p hp ↦ hi.shared p (.inr hp)
  have kA : ∀ (a : BitVec 64) (n : Nat), 0 < n → (∀ p, InRange a n p → inp m p ∨
      InRange (rowA m s) (128 * (e - s)) p) → Apart a n (NC32.F m1) 328 := fun a n hn0 hin ↦
    apart_of_notIn hn0 (by decide) fun p hp hk ↦ hi.apart p hk (hin p hp)
  have sp := hA.sPos (by omega)
  have oPart : ∀ (a : BitVec 64) (n : Nat), Apart (outP m) (128 * nOf m) a n →
      Apart (rowA m s) (128 * (e - s)) a n := fun a n h ↦ by
    have := frame_apart_out (o := 128 * s) (k := 128 * (e - s)) h hA.oNw (by
      have : 128 * s + 128 * (e - s) = 128 * e := by omega
      have : 128 * e ≤ 128 * nOf m := by omega
      omega) (by omega)
    exact this
  have oM : Mapped m.dmem (rowA m s) (128 * (e - s)) := fun i hi' ↦ by
    have := hA.oMap (128 * s + i) (by
      have : 128 * s + 128 * (e - s) = 128 * e := by omega
      have : 128 * e ≤ 128 * nOf m := by omega
      omega)
    unfold rowA
    rwa [BitVec.add_assoc, ← BitVec.ofNat_add]
  refine ⟨klo, kmap, knw, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hclo]; exact mapped_of_agree hA.cMap hA.cNw fun p hp ↦ ag p (.inl hp)
  · rw [hclo]; exact hA.cNw
  · rw [hclo]; exact kA _ _ (by decide) fun p hp ↦ .inl (.inl hp)
  · rw [hS.wP]; exact mapped_of_agree hA.wMap hA.wNw fun p hp ↦ ag p (.inr (.inl hp))
  · rw [hS.wP]; exact hA.wNw
  · rw [hS.wP]; exact kA _ _ (by decide) fun p hp ↦ .inl (.inr (.inl hp))
  · rw [hS.hP]; exact mapped_of_agree hA.hMap hA.hNw fun p hp ↦ ag p (.inr (.inr (.inl hp)))
  · rw [hS.hP]; exact hA.hNw
  · rw [hS.hP]; exact kA _ _ (by decide) fun p hp ↦ .inl (.inr (.inr (.inl hp)))
  · rw [hS.wP, hS.hP]; exact hA.wh
  · rw [hS.nP]; exact mapped_of_agree hA.nMap hA.nNw fun p hp ↦ ag p (.inr (.inr (.inr (.inl hp))))
  · rw [hS.nP]; exact hA.nNw
  · rw [hS.nP]; exact kA _ _ (by decide) fun p hp ↦ .inl (.inr (.inr (.inr (.inl hp))))
  · rw [hS.srcP, hS.sLen]; exact mapped_of_agree hA.sMap hA.sNw fun p hp ↦ ag p (.inr (.inr (.inr (.inr hp))))
  · rw [hS.srcP, hS.sLen]; exact hA.sNw
  · rw [hS.srcP, hS.sLen]; exact kA _ _ (by omega) fun p hp ↦ .inl (.inr (.inr (.inr (.inr hp))))
  · rw [hout, hn]; exact mapped_of_agree oM onw agO
  · rw [hout, hn]; exact onw
  · rw [hout, hn]; exact kA _ _ (by omega) fun p hp ↦ .inr hp
  · rw [hout, hn, hclo]; exact oPart _ _ hA.oC
  · rw [hout, hn, hS.wP]; exact oPart _ _ hA.oW
  · rw [hout, hn, hS.hP]; exact oPart _ _ hA.oH
  · rw [hout, hn, hS.nP]; exact oPart _ _ hA.oN
  · rw [hout, hn, hS.srcP, hS.sLen]; exact oPart _ _ hA.oS
  · rw [he1]; have := hA.big; omega
  · rw [hS.W]; exact hA.wnz (by omega)
  · intro i h1 h2 j hj hc
    rw [hs1] at h1
    rw [he1] at h2
    have hq : NC32.qOf m1 i = qOf m i := by unfold NC32.qOf qOf; rw [hS.W]
    have hr : NC32.rOf m1 i = rOf m i := by unfold NC32.rOf rOf; rw [hS.W]
    have hx : NC32.idx m1 i j = idx m i j := by unfold NC32.idx idx; rw [hq, hr, hS.N]
    rw [hr, hS.H] at hc
    rw [hx, hS.sLen]
    exact hA.bnd i (by omega) j hj hc

/-- **The task's postcondition is its return in the family.** -/
theorem out_of (hA : At m) (hi : TaskIn fam m s e m1) (hs : s < e) (he : e ≤ nOf m) {m1' : MachineData}
    (hq : NC32.Post m1 m1') : TaskOut fam m s e m1 m1' := by
  have hs1 := sOf_eq hA hi hs he
  have he1 := eOf_eq hA hi he
  have hS := same hA hi
  have hout : NC32.outOf m1 = rowA m s := by unfold NC32.outOf NC32.rowA rowA; rw [hS.outP, hs1]
  obtain ⟨hrows, hf, hsv⟩ := hq
  refine ⟨fun i h1 h2 ↦ hrows i (by omega) (by omega), hf.mono fun p hp ↦ ?_, hsv⟩
  unfold NC32.Xr at hp
  rw [hout, hs1, he1] at hp
  exact hp

end

/-! ## At the call -/

section
variable [XHostV]

/-- **`Tasks` from `New_call_32`'s contract** at the closure's code pointer. -/
theorem tasks {m : MachineData} {a : Int64} (h32 : Spec a NC32.Pre NC32.Post) (hc : callOf m = a) (hA : At m) :
    Tasks fam m := by
  subst hc
  exact tasks_of h32 (fun _ _ _ hs he hi ↦ pre_of hA hi hs he) fun _ _ _ _ hs he hi hq ↦ out_of hA hi hs he hq

end

/-- **Every chunk below `chunks`** on the join. -/
theorem rows {m m' : MachineData} (hA : At m) (hj : Joined fam m m') : ∀ i, i < nOf m → RowAt m m'.dmem i := by
  refine hj.each (Res := fun i d ↦ RowAt m d i)
    (fun _ _ _ _ _ he hi ho i h1 h2 ↦ rowAt_of hA hi he h2 (ho.1 i h1 h2))
    fun s e i d d' h1 h2 he hag hr t ht ↦ ?_
  obtain ⟨r1, r2⟩ := hr t ht
  have hw : ∀ o, o + 8 ≤ 128 → word d' (rowA m i + BitVec.ofNat 64 o) = word d (rowA m i + BitVec.ofNat 64 o) :=
    fun o ho ↦ by
      obtain ⟨onw, -⟩ := out_part hA (s := s) (e := e) (by omega) he
      have hra := rowA_add m h1
      rw [← hra, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact word_of_agree onw (by omega) hag
  exact ⟨(hw _ (by omega)).trans r1, (hw _ (by omega)).trans r2⟩

end

end X86.Pilot.TransposeDispatch
