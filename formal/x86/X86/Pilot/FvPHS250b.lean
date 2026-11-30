module

public import X86.Pilot.FvPHS250a

/-!
# `leanvm_fv_prove`'s guest: the store's writes

`XS`: what `w250` writes (the last group's length word, the slot). `xs_of`: from its leaf. `xs_fresh`: those bytes
not data memory at the entry; `xs_out`: off any range apart from the groups' block and the last group's buffer;
`xs_fr`: off the frame.
-/

namespace X86.Pilot.FvPH

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.PushKit
open X86.Pilot.DropCoord (bufB szOf capOf ptrOf lenOf mem_buf)
open X86.Pilot.Drop4 (eAt vv rAt)
open X86.Pilot.NodeAggModel X86.Pilot.FvPModel X86.Pilot.FvPDefs X86.Pilot.FvPCuts X86.Pilot.FvPOwn
open X86.Pilot.FvPHSWalks

@[expose] public section

/-- The last group's length word. -/
def lwH (m : MachineData) (d : DataMem) (n' : Nat) : BitVec 64 := vv (eAt (ptrAt d (fa m 6384)) n') + BitVec.ofNat 64 16

/-- **The store's writes.** -/
def XS (m : MachineData) (d : DataMem) (n' : Nat) (q : BitVec 64) : Prop :=
  InRange (lwH m d n') 8 q ∨ InRange (slotH m d n') 40 q

theorem lw_eq (m : MachineData) (d : DataMem) (n' : Nat) :
    lwH m d n' = ptrAt d (fa m 6384) + BitVec.ofNat 64 (32 * n' + 24) := by
  unfold lwH vv eAt
  rw [← add_ofNat_add, ← add_ofNat_add]

section
variable [AllocModel] {m : MachineData}

/-- The store's bytes: not data memory at the entry. -/
theorem xs_fresh {d : DataMem} {F : List (BitVec 64 × Nat)} {hs : List (Nat × List HintV)} {n' : Nat}
    (hS : HS m d F) (hh : HintsAt d (fa m 6384) hs) (hn : hs.length = n' + 1)
    (hroom : lenAt d (lastV m d n') < capAt d (lastV m d n')) {q : BitVec 64} (hq : XS m d n' q) :
    m.dmem.get? q = none := by
  obtain ⟨hE, hle, -⟩ := last_g hS hh hn
  obtain ⟨-, -, sfr, -⟩ := slot_okH hS hh hn hroom
  rcases hq with hq | hq
  · rw [lw_eq] at hq
    obtain ⟨i, hi, rfl⟩ := ByteVecKit.of_inRange hq
    rw [← add_ofNat_add]
    exact hE.2.2.2.2.2.2 _ (by dsimp only; omega)
  · obtain ⟨i, hi, rfl⟩ := ByteVecKit.of_inRange hq
    exact sfr i hi

/-- **A range apart from the groups' block and the last group's buffer** misses the store. -/
theorem xs_out {d : DataMem} {F : List (BitVec 64 × Nat)} {hs : List (Nat × List HintV)} {n' : Nat}
    (hS : HS m d F) (hh : HintsAt d (fa m 6384) hs) (hn : hs.length = n' + 1)
    (hroom : lenAt d (lastV m d n') < capAt d (lastV m d n')) {a : BitVec 64} {w : Nat} (ha : NoWrap a w)
    (hP : Apart a w (ptrAt d (fa m 6384)) (capAt d (fa m 6384) * 32))
    (hQ : Apart a w (ptrAt d (lastV m d n')) (capAt d (lastV m d n') * 40)) :
    ∀ i < w, ¬XS m d n' (a + BitVec.ofNat 64 i) := by
  obtain ⟨hE, hle, hQo⟩ := last_g hS hh hn
  obtain ⟨hQo, -⟩ := hQo (by omega)
  intro i hi hq
  rcases hq with hq | hq
  · rw [lw_eq] at hq
    have h1 := (ap_sub hP.symm hE.2.2.2.1 (o := 32 * n' + 24) (w := 8) (by omega) (by decide)).symm
    exact not_inRange_of_apart h1 ha (hE.2.2.2.1.shift (o := 32 * n' + 24) (n' := 8) (by omega)
      (by decide)) hi hq
  · have h1 := (ap_sub hQ.symm hQo.2.2.2.1 (o := 40 * lenAt d (lastV m d n')) (w := 40)
      (by omega) (by decide)).symm
    exact not_inRange_of_apart h1 ha (hQo.2.2.2.1.shift (o := 40 * lenAt d (lastV m d n')) (n' := 40)
      (by omega) (by decide)) hi hq

/-- The registry misses the store. -/
theorem xs_reg {d : DataMem} {F : List (BitVec 64 × Nat)} {hs : List (Nat × List HintV)} {n' : Nat}
    (hS : HS m d F) (hh : HintsAt d (fa m 6384) hs) (hn : hs.length = n' + 1)
    (hroom : lenAt d (lastV m d n') < capAt d (lastV m d n')) :
    ∀ i < size, ¬XS m d n' (base + BitVec.ofNat 64 i) := by
  obtain ⟨hE, hle, hQo⟩ := last_g hS hh hn
  obtain ⟨hQo, -⟩ := hQo (by omega)
  exact xs_out hS hh hn hroom base_nw hE.2.2.2.2.1.symm hQo.2.2.2.2.1.symm

/-- The instructions' block misses the store. -/
theorem xs_ops {d : DataMem} {F : List (BitVec 64 × Nat)} {hs : List (Nat × List HintV)} {n' : Nat}
    {ops : List (List Nat)} (hS : HS m d F) (hh : HintsAt d (fa m 6384) hs) (ho : OpsAt d (fa m 480) ops)
    (hn : hs.length = n' + 1) (hroom : lenAt d (lastV m d n') < capAt d (lastV m d n'))
    (hc : capAt d (fa m 480) ≠ 0) :
    ∀ i < capAt d (fa m 480) * 40, ¬XS m d n' (ptrAt d (fa m 480) + BitVec.ofNat 64 i) := by
  obtain ⟨hO, hD1, hD2⟩ := ops_apart hS hh ho hn hc
  exact xs_out hS hh hn hroom hO.2.2.2.1 hD1.2.symm (hD2 (by omega)).2.symm

variable [XHost] {K Kn : Nat} {M : Ms}

/-- The frame misses the store. -/
theorem xs_fr (hpre : Pre K Kn M m) {d : DataMem} {F : List (BitVec 64 × Nat)} {hs : List (Nat × List HintV)}
    {n' : Nat} (hS : HS m d F) (hh : HintsAt d (fa m 6384) hs) (hn : hs.length = n' + 1)
    (hroom : lenAt d (lastV m d n') < capAt d (lastV m d n')) {o j : Nat} (h : o + j < 19608) :
    ¬XS m d n' (G m + BitVec.ofNat 64 o + BitVec.ofNat 64 j) := fun hq => by
  have h0 := xs_fresh hS hh hn hroom hq
  rw [FvPG.fa_eq] at h0
  have h1 := frD hpre (o := o + j) h
  rw [h0] at h1
  cases h1

/-- **`w250`'s writes.** -/
theorem xs_of (hpre : Pre K Kn M m) {k : Nat} {j : Nat} {hd : List Nat} {ops : List (List Nat)} {l : Nat}
    {hs : List (Nat × List HintV)} {rest : List UInt8} {pc : Nat} {h : HintV} {rest2 : List UInt8} {n' : Nat}
    {st : MachineState} (hA : A250 k K m j hd ops l hs rest pc h rest2 n' st) {F : List (BitVec 64 × Nat)}
    (hS : HS m st.data.dmem F) {st1 : MachineState} (hm1 : Match (E250 m st.data n' 0) w250.S0 st1.data) :
    SameOutside st.data.dmem st1.data.dmem (XS m st.data.dmem n') := by
  have hwf := E250_wf hpre hA.bd.kept hS hA.hl.hints hA.hn hA.room 0
  obtain ⟨-, enw, -⟩ := el_ok hS hA.hl.hints hA.hn
  obtain ⟨-, snw, -⟩ := slot_okH hS hA.hl.hints hA.hn hA.room
  have hww : writesWithin w250.S0 [(1, 24, 32), (2, 0, 40)] = true := by
    have := f250; simp only [Bool.and_eq_true] at this; exact this.1.1.1.1.1.1.1.1.1.1.1.1.2
  refine (hm1.sameOutside_within hwf hww).mono fun q ⟨p, hp, b, sz, hb', h1, h2⟩ => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  have enw' := enw
  unfold NoWrap at enw'
  rcases hp with rfl | rfl
  · have e : (E250 m st.data n' 0).regions[1]? = some (eAt (ptrAt st.data.dmem (fa m 6384)) n', 32) := rfl
    rw [e, Option.some.injEq, Prod.mk.injEq] at hb'
    obtain ⟨rfl, -⟩ := hb'
    dsimp only at h1 h2
    refine .inl ?_
    have e2 : lwH m st.data.dmem n' = eAt (ptrAt st.data.dmem (fa m 6384)) n' + BitVec.ofNat 64 24 := by
      unfold lwH vv; rw [← add_ofNat_add]
    rw [e2, inRange_iff (enw.shift (o := 24) (n' := 8) (by decide) (by decide)), toNat_add_ofNat _ _ (by omega)]
    omega
  · have e : (E250 m st.data n' 0).regions[2]? = some (slotH m st.data.dmem n', 40) := rfl
    rw [e, Option.some.injEq, Prod.mk.injEq] at hb'
    obtain ⟨rfl, -⟩ := hb'
    dsimp only at h1 h2
    exact .inr (by rw [inRange_iff snw]; omega)

end

end

end X86.Pilot.FvPH
