module

public import X86.Auto.PRoundDefs
public import X86.Auto.KeepFr
public import X86.Auto.ViewFn
public import X86.Auto.ViewLoop
public import X86.Auto.CalleesV

/-!
# `position_round`: the frame kit and `mul_add`'s contract from the views

`Wr`: only the frame below the return slot written (`PostV`'s first cell). `lmaPre`: `LMA.Pre` at a call from three
frame pieces (`acc`, `a`, `b`, apart, inside the frame above `mul_add`'s window) and `mul`'s table. `lmaPostFr`:
`LMA.Post` as frame pieces (`FrP`), `accPost`: the `acc` words as the model's. `accAfter_eq`: `LayerMulAdd.accAfter`
against a pure product model. Meant for `X86/Auto` (a views bridge of `mul_add`).
-/

namespace X86.Auto.PRound

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot X86.Auto.V
open X86.Pilot.LayerMulAdd (mulP pxor aW bW cW accAfter AOf nAOf BOf nBOf COf nCOf term)

@[expose] public section

section
variable [XHostV] [AllocModel] {m : MachineData}

/-- Only the frame below the return slot written. -/
def Wr (m : MachineData) (d : DataMem) : Prop := SameOutside m.dmem d fun a => ∃ c ∈ [(W m, 368)], In c a

theorem nwW (hpre : PreV m) : NoWrap (W m) 376 := hpre.sep.nw (W m, 376) (by simp [own])

omit [XHostV] [AllocModel] in
theorem nwP {b : BitVec 64} {o l : Nat} (hnw : NoWrap b 376) (h : o + l ≤ 376) (hl : 0 < l) :
    NoWrap (b + BitVec.ofNat 64 o) l := by
  unfold NoWrap at hnw ⊢
  rw [toNat_add_ofNat _ _ (by omega)]
  omega

omit [XHostV] [AllocModel] in
theorem apOff {b : BitVec 64} {o1 l1 o2 l2 : Nat} (hnw : NoWrap b 376) (h : o1 + l1 ≤ o2 ∨ o2 + l2 ≤ o1)
    (h1 : o1 + l1 ≤ 376) (h2 : o2 + l2 ≤ 376) (hl1 : 0 < l1) (hl2 : 0 < l2) :
    Apart (b + BitVec.ofNat 64 o1) l1 (b + BitVec.ofNat 64 o2) l2 := by
  unfold NoWrap at hnw
  unfold Apart
  rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]
  omega

theorem mapP (hpre : PreV m) {d : DataMem} (hk : Kept m.dmem d) {o l : Nat} (h : o + l ≤ 376) :
    Mapped d (W m + BitVec.ofNat 64 o) l :=
  ((hpre.sep.kept hk).map (W m, 376) (by simp [own])).shift h

/-- A cell of the views but the frame, kept. -/
theorem keep (hpre : PreV m) {d : DataMem} (hw : Wr m d) {j : Nat} {c : Rng} (hc : (own m ++ ro m)[j]? = some c)
    (hj : j ≠ 0) : SameOn m.dmem d c :=
  hpre.sep.keepOut (I := [0]) (F := [(W m, 368)])
    (.cons ⟨_, rfl, ⟨Nat.le_refl _, by dsimp only; omega⟩⟩ .nil) hw j c hc (by simpa using hj)

omit [XHostV] [AllocModel] in
theorem Wr.step {d d' : DataMem} (hw : Wr m d) (h : SameOutside d d' fun a => ∃ c ∈ [(fb m 368, 368)], In c a) :
    Wr m d' := fun a ha => (h a ha).trans (hw a ha)

/-- Effects inside frame pieces `L` keep `Wr`. -/
theorem Wr.fr (hpre : PreV m) {d d' : DataMem} (hw : Wr m d) {L : List (Nat × Nat)}
    (hL : ∀ p ∈ L, 0 < p.2 ∧ p.1 + p.2 ≤ 368) (h : SameOutside d d' (FrP (W m) L)) : Wr m d' := by
  have hn := nwW hpre
  refine fun a ha => (h a fun ⟨p, hp, hin⟩ => ha ⟨(W m, 368), List.mem_singleton_self _, ?_⟩).trans (hw a ha)
  obtain ⟨h1, h2⟩ := hL p hp
  rw [frP_iff hn (by omega) h1] at hin
  show InRange (W m) 368 a
  unfold NoWrap at hn
  rw [inRange_iff (by omega)]
  omega

omit [XHostV] [AllocModel] in
/-- A word inside a frame piece the memories agree on. -/
theorem word_fr {b : BitVec 64} {o oc l : Nat} (hnw : NoWrap b 376) (h1 : oc ≤ o) (h2 : o + 8 ≤ oc + l)
    (h3 : oc + l ≤ 376) {d d' : DataMem} (h : ∀ a, FrP b [(oc, l)] a → d'.get? a = d.get? a) :
    word d' (b + BitVec.ofNat 64 o) = word d (b + BitVec.ofNat 64 o) := by
  refine word_congr fun i hi => h _ ⟨(oc, l), List.mem_singleton_self _, ?_⟩
  show InRange (b + BitVec.ofNat 64 oc) l _
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, frP_iff hnw h3 (by omega)]
  unfold NoWrap at hnw
  rw [toNat_add_ofNat _ _ (by omega)]
  omega

/-- The `n` elements at frame offset `oc`, as a model's. -/
def AccAt (d : DataMem) (m : MachineData) (oc : Nat) (f : Nat → P) (n : Nat) : Prop :=
  ∀ j < n, word d (W m + BitVec.ofNat 64 (oc + 16 * j)) = (f j).1 ∧
    word d (W m + BitVec.ofNat 64 (oc + 16 * j + 8)) = (f j).2

omit [XHostV] [AllocModel] in
theorem AccAt.fr (hnw : NoWrap (W m) 376) {oc n : Nat} (f : Nat → P) (hb : oc + 16 * n ≤ 376) :
    FrLocal (W m) [(oc, 16 * n)] fun d => AccAt d m oc f n := fun d d' h hacc j hj => by
  obtain ⟨h1, h2⟩ := hacc j hj
  exact ⟨(word_fr hnw (by omega) (by omega) hb h).trans h1, (word_fr hnw (by omega) (by omega) hb h).trans h2⟩

/-! ## `mul_add` -/

theorem lmaPre (hpre : PreV m) {d : MachineData} (hk : Kept m.dmem d.dmem) (hw : Wr m d.dmem)
    (hsp : rspOf d = W m + BitVec.ofNat 64 96) {oa ob oc nA nB nC : Nat}
    (hA : AOf d = W m + BitVec.ofNat 64 oa) (hnA : nAOf d = nA) (hB : BOf d = W m + BitVec.ofNat 64 ob)
    (hnB : nBOf d = nB) (hC : COf d = W m + BitVec.ofNat 64 oc) (hnC : nCOf d = nC)
    (hl : 104 ≤ oa ∧ oa + 16 * nA ≤ 368 ∧ 104 ≤ ob ∧ ob + 16 * nB ≤ 368 ∧ 104 ≤ oc ∧
      oc + 16 * nC ≤ 368 ∧
      (oa + 16 * nA ≤ ob ∨ ob + 16 * nB ≤ oa) ∧ (oa + 16 * nA ≤ oc ∨ oc + 16 * nC ≤ oa) ∧
      (ob + 16 * nB ≤ oc ∨ oc + 16 * nC ≤ ob))
    (h1 : 1 ≤ nA) (h2 : 1 ≤ nB) (h3 : nA ≤ nC) : LMA.Pre d := by
  obtain ⟨la, la', lb, lb', lc, lc', hab, hac, hbc⟩ := hl
  have hn := nwW hpre
  have hS := hpre.sep.kept hk
  have hsp' := hpre.sp
  have eF : LMA.F d = W m + BitVec.ofNat 64 0 := by
    unfold LMA.F; rw [hsp, BitVec.add_sub_cancel]; simp
  have hT : ∀ {o l : Nat}, o + l ≤ 376 → 0 < l → Apart (W m + BitVec.ofNat 64 o) l LMA.T 16 := fun {o l} h hl =>
    apart_wi (X := (W m, 376)) (wi_off hn h hl) ((hpre.sep.ro (W m, 376) (by simp [own]) (LMA.T, 16)
      (by simp [ro, T])).apart (by omega) (by omega))
  have hK0 : Mapped d.dmem (LMA.F d) 104 := by rw [eF]; exact mapP hpre hk (by omega)
  have hnk : NoWrap (LMA.F d) 104 := by rw [eF]; exact nwP hn (by omega) (by omega)
  have hAp : ∀ {o l : Nat}, 104 ≤ o → o + l ≤ 368 → 0 < l →
      Apart (W m + BitVec.ofNat 64 o) l (LMA.F d) 104 :=
    fun {o l} ho h hl => by
      rw [eF]; exact apOff hn (by omega) (by omega) (by omega) hl (by omega)
  have hT' : word128 d.dmem LMA.T = EqTableSerial.gSpill := by
    rw [word128_congr (d := m.dmem) (fun j hj => ?_)]
    · exact hpre.tV
    · exact (keep hpre hw (j := 3) (c := (LMA.T, 16)) rfl (by decide)) _ (in_off _ hj)
  have hn' := hn
  unfold NoWrap at hn'
  refine ⟨by omega_only [hnA, h1], by omega_only [hnB, h2], by omega_only [hnA, hnC, h3], by omega_only [hnA, la'],
    by omega_only [hnB, lb'], by omega_only [hnC, lc'], ?_, hK0, hnk, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, hpre.tAl, hT', ?_, ?_⟩
  · rw [hsp, toNat_add_ofNat _ _ (by omega)]; omega
  · rw [hA, hnA]; exact mapP hpre hk (by omega)
  · rw [hA, hnA]; exact nwP hn (by omega) (by omega)
  · rw [hB, hnB]; exact mapP hpre hk (by omega)
  · rw [hB, hnB]; exact nwP hn (by omega) (by omega)
  · rw [hC, hnC]; exact mapP hpre hk (by omega)
  · rw [hC, hnC]; exact nwP hn (by omega) (by omega)
  · rw [hA, hnA]; exact hAp la la' (by omega)
  · rw [hB, hnB]; exact hAp lb lb' (by omega)
  · rw [hC, hnC]; exact hAp lc lc' (by omega)
  · rw [hA, hnA, hB, hnB]; exact apOff hn hab (by omega) (by omega) (by omega) (by omega)
  · rw [hA, hnA, hC, hnC]; exact apOff hn hac (by omega) (by omega) (by omega) (by omega)
  · rw [hB, hnB, hC, hnC]; exact apOff hn hbc (by omega) (by omega) (by omega) (by omega)
  · exact (hpre.sep.kept hk).map (LMA.T, 16) (by simp [ro, T])
  · exact hpre.sep.nw (LMA.T, 16) (by simp [ro, T])
  · rw [eF]; exact Or.symm (hT (o := 0) (l := 104) (by omega) (by omega))
  · rw [hC, hnC]; exact Or.symm (hT (o := oc) (l := 16 * nC) (by omega) (by omega))

omit [XHostV] [AllocModel] in
/-- `mul_add`'s effect as frame pieces (RSP at `b + o`): `acc` and the window. -/
theorem lmaPostFr {d d' : MachineData} {b : BitVec 64} {o oc nC : Nat} (hq : LMA.Post d d')
    (hsp : rspOf d = b + BitVec.ofNat 64 o) (ho : 96 ≤ o) (hC : COf d = b + BitVec.ofNat 64 oc) (hnC : nCOf d = nC) :
    SameOutside d.dmem d'.dmem (FrP b [(oc, 16 * nC), (o - 96, 96)]) ∧ Saved d d' := by
  obtain ⟨-, hs, hv⟩ := hq
  have hF : LMA.F d = b + BitVec.ofNat 64 (o - 96) := by unfold LMA.F; rw [hsp, sub_off _ ho]
  refine ⟨hs.mono fun a h => h.elim (fun h => ⟨_, List.mem_cons_self, by rw [hC, hnC] at h; exact h⟩)
    fun h => ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, by rw [hF] at h; exact h⟩, hv⟩

omit [XHostV] [AllocModel] in
/-- `accAfter` against a pure product model: `acc`, `a`, `b` as the model's. -/
theorem accAfter_eq (d : MachineData) (acc a b : Nat → P)
    (hc : ∀ j < nCOf d, (cW d.dmem d j 0, cW d.dmem d j 1) = acc j)
    (ha : ∀ i < nAOf d, (aW d i 0, aW d i 1) = a i) (hb : ∀ t < nBOf d, (bW d t 0, bW d t 1) = b t) :
    ∀ n, n ≤ nAOf d → ∀ j < nCOf d, accAfter d n j = mAddR acc a b (nBOf d) n j
  | 0, _, j, hj => by simp only [accAfter, mAddR]; exact hc j hj
  | n + 1, hn, j, hj => by
    simp only [accAfter, mAddR]
    rw [accAfter_eq d acc a b hc ha hb n (by omega) j hj]
    congr 1
    unfold term
    by_cases h : n ≤ j ∧ j - n < nBOf d
    · simp only [h, and_self, ↓reduceIte]
      rw [← ha n (by omega), ← hb (j - n) h.2]
    · simp only [h, ↓reduceIte]

omit [XHostV] [AllocModel] in
/-- The `acc` words after `mul_add`, as a model's `f` (`accAfter d n j = f j`). -/
theorem accPost {d d' : MachineData} (hq : LMA.Post d d') {b : BitVec 64} {oc nC : Nat}
    (hC : COf d = b + BitVec.ofNat 64 oc) (hnC : nCOf d = nC) {f : Nat → P}
    (hf : ∀ j < nC, accAfter d (nAOf d) j = f j) : ∀ j < nC,
      word d'.dmem (b + BitVec.ofNat 64 (oc + 16 * j)) = (f j).1 ∧
        word d'.dmem (b + BitVec.ofNat 64 (oc + 16 * j + 8)) = (f j).2 := fun j hj => by
  have h := hq.1 j (by omega)
  have h0 := h.1
  have h1 := h.2
  unfold cW at h0 h1
  rw [hC, ← add_ofNat_add, show oc + (16 * j + 8 * 0) = oc + 16 * j by omega] at h0
  rw [hC, ← add_ofNat_add, show oc + (16 * j + 8 * 1) = oc + 16 * j + 8 by omega] at h1
  rw [hf j hj] at h0 h1
  exact ⟨h0, h1⟩

end

end

end X86.Auto.PRound
