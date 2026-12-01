module

public import X86.Auto.ApMDefs
public import X86.Auto.KeepFr
public import X86.Auto.ViewFn
public import X86.Auto.ViewLoop
public import X86.Auto.CalleesV

/-!
# `apply_map`: the frame kit

`Wr`: only the frame below the return slot written (`PostV`'s cell). Frame pieces: `mapP`, `nwP`, `apOff`.
`Sep.roHead`: the first read-only cell made owned. Meant for `X86/Auto` (a generic frame kit over `fb m fsz`).
-/

namespace X86.Auto.ApM

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot X86.Auto.V
open X86.Pilot.LayerMulAdd (mulP pxor)

@[expose] public section

section
variable [XHostV] [AllocModel] {m : MachineData}

omit [XHostV] in
/-- **The first read-only cell made owned**, apart from the other read-only cells. -/
theorem Sep.roHead {d : DataMem} {own : List Rng} {c : Rng} {rs : List Rng} (h : Sep d own (c :: rs))
    (ha : ∀ y ∈ rs, Ap c y) : Sep d (own ++ [c]) rs := by
  have key : ∀ x, x ∈ (own ++ [c]) ++ rs → x ∈ own ++ (c :: rs) := fun x hx => by
    rcases List.mem_append.mp hx with h1 | h1
    · rcases List.mem_append.mp h1 with h2 | h2
      · exact List.mem_append_left _ h2
      · rw [List.mem_singleton] at h2
        exact List.mem_append_right _ (h2 ▸ List.mem_cons_self)
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ h1)
  refine ⟨fun x hx => h.map x (key x hx), fun x hx => h.nw x (key x hx), fun x hx => h.reg x (key x hx),
    List.pairwise_append.mpr ⟨h.pw, List.pairwise_singleton _ _, fun x hx y hy => by
      rw [List.mem_singleton] at hy
      exact hy ▸ h.ro x hx c List.mem_cons_self⟩,
    fun x hx y hy => ?_⟩
  rcases List.mem_append.mp hx with hx | hx
  · exact h.ro x hx y (List.mem_cons_of_mem _ hy)
  · rw [List.mem_singleton] at hx
    exact hx ▸ ha y hy

/-- Only the frame below the return slot written. -/
def Wr (m : MachineData) (d : DataMem) : Prop := SameOutside m.dmem d fun a => ∃ c ∈ [(W m, 280)], In c a

theorem nwW (hpre : PreV m) : NoWrap (W m) 288 := hpre.sep.nw (W m, 288) (by simp [ownC])

omit [XHostV] [AllocModel] in
theorem nwP {b : BitVec 64} {o l : Nat} (hnw : NoWrap b 288) (h : o + l ≤ 288) (hl : 0 < l) :
    NoWrap (b + BitVec.ofNat 64 o) l := by
  unfold NoWrap at hnw ⊢
  rw [toNat_add_ofNat _ _ (by omega)]
  omega

omit [XHostV] [AllocModel] in
theorem apOff {b : BitVec 64} {o1 l1 o2 l2 : Nat} (hnw : NoWrap b 288) (h : o1 + l1 ≤ o2 ∨ o2 + l2 ≤ o1)
    (h1 : o1 + l1 ≤ 288) (h2 : o2 + l2 ≤ 288) (hl1 : 0 < l1) (hl2 : 0 < l2) :
    Apart (b + BitVec.ofNat 64 o1) l1 (b + BitVec.ofNat 64 o2) l2 := by
  unfold NoWrap at hnw
  unfold Apart
  rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]
  omega

theorem mapP (hpre : PreV m) {d : DataMem} (hk : Kept m.dmem d) {o l : Nat} (h : o + l ≤ 288) :
    Mapped d (W m + BitVec.ofNat 64 o) l :=
  ((hpre.sep.kept hk).map (W m, 288) (by simp [ownC])).shift h

/-- A cell of the views but the frame, kept. -/
theorem keep (hpre : PreV m) {d : DataMem} (hw : Wr m d) {j : Nat} {c : Rng} (hc : (ownC m ++ roC m)[j]? = some c)
    (hj : j ≠ 0) : SameOn m.dmem d c :=
  hpre.sep.keepOut (I := [0]) (F := [(W m, 280)])
    (.cons ⟨_, rfl, ⟨Nat.le_refl _, by dsimp only; omega⟩⟩ .nil) hw j c hc (by simpa using hj)

omit [XHostV] [AllocModel] in
theorem Wr.step {d d' : DataMem} (hw : Wr m d) (h : SameOutside d d' fun a => ∃ c ∈ [(fb m 280, 280)], In c a) :
    Wr m d' := fun a ha => (h a ha).trans (hw a ha)

omit [XHostV] [AllocModel] in
/-- A word inside a frame piece the memories agree on. -/
theorem word_fr {b : BitVec 64} {o oc l : Nat} (hnw : NoWrap b 288) (h1 : oc ≤ o) (h2 : o + 8 ≤ oc + l)
    (h3 : oc + l ≤ 288) {d d' : DataMem} (h : ∀ a, FrP b [(oc, l)] a → d'.get? a = d.get? a) :
    word d' (b + BitVec.ofNat 64 o) = word d (b + BitVec.ofNat 64 o) := by
  refine word_congr fun i hi => h _ ⟨(oc, l), List.mem_singleton_self _, ?_⟩
  show InRange (b + BitVec.ofNat 64 oc) l _
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, frP_iff hnw h3 (by omega)]
  unfold NoWrap at hnw
  rw [toNat_add_ofNat _ _ (by omega)]
  omega

/-- Effects inside frame pieces `L` keep `Wr`. -/
theorem Wr.fr (hpre : PreV m) {d d' : DataMem} (hw : Wr m d) {L : List (Nat × Nat)}
    (hL : ∀ p ∈ L, 0 < p.2 ∧ p.1 + p.2 ≤ 280) (h : SameOutside d d' (FrP (W m) L)) : Wr m d' := by
  have hn := nwW hpre
  refine fun a ha => (h a fun ⟨p, hp, hin⟩ => ha ⟨(W m, 280), List.mem_singleton_self _, ?_⟩).trans (hw a ha)
  obtain ⟨h1, h2⟩ := hL p hp
  rw [frP_iff hn (by omega) h1] at hin
  show InRange (W m) 280 a
  unfold NoWrap at hn
  rw [inRange_iff (by omega)]
  omega

end

end

end X86.Auto.ApM
