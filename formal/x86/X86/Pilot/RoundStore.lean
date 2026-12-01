module

public import X86.Pilot.RoundF
public import X86.Pilot.AddScalarStore
public meta import X86.Code.F.Round_2cec2052
public meta import X86.Sym

/-!
# `Sumcheck::round`: the store

The challenge at the slot after `point`'s elements and the length incremented (`wG`): the store's geometry
(`stNums`, `stWf`), what it writes (`stFrame`) and `point` after it (`stHdr`, `stElems`).
-/

namespace X86.Pilot.Round

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.ProverTr
  X86.Pilot.RoundWalks X86.Code.F.Round_2cec2052
open X86.Pilot.AddScalar (elem2 shl4 keepM)

@[expose] public section

variable [AllocModel] [XHostV]

/-- The slot after `point`'s elements. -/
def sl (d : DataMem) (m : MachineData) : BitVec 64 := ptrAt d (selfOf m) + BitVec.ofNat 64 (16 * lenP m)

/-- The store's environment: the frame, the `Sumcheck`, the slot. -/
abbrev Es (st : MachineState) (m : MachineData) : Env :=
  Env.ofMachine st.data [(B m, 144), (selfOf m, 40), (sl st.data.dmem m, 16)] (fun _ => 0) 0

/-- The frame's bytes are in neither of the entry's blocks. -/
theorem frame_notBlk {m : MachineData} (hpre : Pre m) {j : Nat} (hj : j < 144) :
    ¬Blk0 m (B m + BitVec.ofNat 64 j) := fun h => by
  obtain ⟨-, hBn, hBs⟩ := frameS hpre
  exact h.elim (sOut hpre hBn hBs j hj) (pOut hpre hBn (frameP hpre) j hj)

/-- `point`'s block at the store apart from a range of data memory outside the entry's blocks. -/
theorem pApart {m : MachineData} {st : MachineState} (hS : St m st) (hc : capAt st.data.dmem (selfOf m) ≠ 0)
    {a : BitVec 64} {n : Nat} (hn : 0 < n) (hM : Mapped m.dmem a n) (hb : ∀ i < n, ¬Blk0 m (a + BitVec.ofNat 64 i)) :
    Apart (ptrAt st.data.dmem (selfOf m)) (capAt st.data.dmem (selfOf m) * 16) a n :=
  apart_of_out (hS.vecP.own hc).2.2.2.1 (by omega) hn fun i hi => curOutV hS.oldP (hM i hi) (hb i hi)

/-- The store's geometry as numbers. -/
theorem stNums {m : MachineData} (hpre : Pre m) {st : MachineState} (hS : St m st)
    (hlt : lenP m < capAt st.data.dmem (selfOf m)) :
    (ptrAt st.data.dmem (selfOf m)).toNat + capAt st.data.dmem (selfOf m) * 16 ≤ 2 ^ 64 ∧
      16 * lenP m + 16 ≤ capAt st.data.dmem (selfOf m) * 16 ∧
      (sl st.data.dmem m).toNat = (ptrAt st.data.dmem (selfOf m)).toNat + 16 * lenP m ∧
      ((ptrAt st.data.dmem (selfOf m)).toNat + capAt st.data.dmem (selfOf m) * 16 ≤ (B m).toNat ∨
        (B m).toNat + 144 ≤ (ptrAt st.data.dmem (selfOf m)).toNat) ∧
      ((ptrAt st.data.dmem (selfOf m)).toNat + capAt st.data.dmem (selfOf m) * 16 ≤ (selfOf m).toNat ∨
        (selfOf m).toNat + 40 ≤ (ptrAt st.data.dmem (selfOf m)).toNat) ∧
      ((ptrAt st.data.dmem (selfOf m)).toNat + capAt st.data.dmem (selfOf m) * 16 ≤ (psOf m).toNat ∨
        (psOf m).toNat + 256 ≤ (ptrAt st.data.dmem (selfOf m)).toNat) := by
  have hc : capAt st.data.dmem (selfOf m) ≠ 0 := by omega
  obtain ⟨-, -, -, o4, -, -⟩ := hS.vecP.own hc
  have aB := pApart hS hc (by decide) (frameS hpre).1 fun j hj => frame_notBlk hpre hj
  have aQ := pApart hS hc (by decide) hpre.qM fun j hj => q_notBlk hpre hj
  have aP := pApart hS hc (by decide) hpre.pM fun j hj => ps_notBlk hpre hj
  unfold NoWrap at o4
  unfold Apart at aB aQ aP
  refine ⟨o4, by omega, ?_, aB, aQ, aP⟩
  unfold sl
  rw [toNat_add_ofNat _ _ (by omega)]

/-- The store's environment is well formed. -/
theorem stWf {m : MachineData} (hpre : Pre m) {st : MachineState} (hS : St m st)
    (hlt : lenP m < capAt st.data.dmem (selfOf m)) : (Es st m).WF := by
  obtain ⟨hB, hW, h0, w0, -, -, -, -, -, q0, qW, -, -, -⟩ := geo hpre
  obtain ⟨hBm0, hBn, -⟩ := frameS hpre
  obtain ⟨n1, n2, n3, n4, n5, -⟩ := stNums hpre hS hlt
  have hc : capAt st.data.dmem (selfOf m) ≠ 0 := by omega
  obtain ⟨-, -, o3, o4, -, -⟩ := hS.vecP.own hc
  have hBm : Mapped st.data.dmem (B m) 144 := keepM hS.ko hBm0 fun j hj => frame_notBlk hpre hj
  have hqM : Mapped st.data.dmem (selfOf m) 40 := keepM hS.ko hpre.qM fun j hj => q_notBlk hpre hj
  have hsM : Mapped st.data.dmem (sl st.data.dmem m) 16 := mapped_sub o3 o4 (by omega) (by omega)
  have hsN : NoWrap (sl st.data.dmem m) 16 := by unfold NoWrap; omega_only [n1, n2, n3]
  have hqN := hpre.qN
  have vB : (B m).toNat + 144 ≤ (selfOf m).toNat ∨ (selfOf m).toNat + 40 ≤ (B m).toNat := by
    omega_only [hB, hW, h0, w0, qW]
  have sB : (B m).toNat + 144 ≤ (sl st.data.dmem m).toNat ∨ (sl st.data.dmem m).toNat + 16 ≤ (B m).toNat := by
    omega_only [n1, n2, n3, n4]
  have sq : (selfOf m).toNat + 40 ≤ (sl st.data.dmem m).toNat ∨ (sl st.data.dmem m).toNat + 16 ≤ (selfOf m).toNat := by
    omega_only [n1, n2, n3, n5]
  have hBn' := hBn
  have hqN' := hqN
  have hsN' := hsN
  unfold NoWrap at hBn' hqN' hsN'
  unfold Es
  env_with [⟨hBm, hBn⟩, ⟨hqM, hqN⟩, ⟨hsM, hsN⟩] [vB, sB, sq, hBn', hqN', hsN']

/-- The walk's writes: the length and the slot. -/
theorem stFrame {m : MachineData} (hpre : Pre m) {st st' : MachineState} (hS : St m st)
    (hlt : lenP m < capAt st.data.dmem (selfOf m)) (hm' : Match (Es st m) wG.S0 st'.data) :
    SameOutside st.data.dmem st'.data.dmem
      (fun q => InRange (selfOf m + BitVec.ofNat 64 16) 8 q ∨ InRange (sl st.data.dmem m) 16 q) := by
  obtain ⟨n1, n2, n3, -, -, -⟩ := stNums hpre hS hlt
  have q0 := hpre.qN
  unfold NoWrap at q0
  ok_split wG_ok with hax hdx hsp hpop hw16 hw0 hw8 hww hr
  refine ((hm'.sameOutside_within (stWf hpre hS hlt) hww).mono fun q ⟨p, hp, b, sz, hb, h1, h2⟩ => ?_)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · simp only [Es, Env.ofMachine_regions, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
      Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    dsimp only at h1 h2
    left
    rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega_only [q0])]; omega_only [q0]),
      toNat_add_ofNat _ _ (by omega_only [q0])]
    omega_only [h1, h2]
  · simp only [Es, Env.ofMachine_regions, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
      Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    dsimp only at h1 h2
    right
    rw [inRange_iff (by omega_only [n1, n2, n3])]
    omega_only [h1, h2]

/-- A byte of `point`'s block at the store misses `value` and the length's word. -/
theorem blk_notSelf {m : MachineData} (hpre : Pre m) {st : MachineState} (hS : St m st)
    (hlt : lenP m < capAt st.data.dmem (selfOf m)) {i : Nat} (hi : i < capAt st.data.dmem (selfOf m) * 16) :
    ¬InRange (selfOf m + BitVec.ofNat 64 16) 8 (ptrAt st.data.dmem (selfOf m) + BitVec.ofNat 64 i) := by
  obtain ⟨n1, -, -, -, n5, -⟩ := stNums hpre hS hlt
  have q0 := hpre.qN
  unfold NoWrap at q0
  rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega_only [q0])]; omega_only [q0]),
    toNat_add_ofNat _ _ (by omega_only [q0]), toNat_add_ofNat _ _ (by omega_only [n1, hi])]
  omega_only [n5, hi]

/-- A byte of `value` misses the store's writes. -/
theorem self_notSt {m : MachineData} (hpre : Pre m) {st : MachineState} (hS : St m st)
    (hlt : lenP m < capAt st.data.dmem (selfOf m)) {o i : Nat} (ho : 24 ≤ o) (hi : o + i < 40) :
    ¬(InRange (selfOf m + BitVec.ofNat 64 16) 8 (selfOf m + BitVec.ofNat 64 o + BitVec.ofNat 64 i) ∨
      InRange (sl st.data.dmem m) 16 (selfOf m + BitVec.ofNat 64 o + BitVec.ofNat 64 i)) := by
  obtain ⟨n1, n2, n3, -, n5, -⟩ := stNums hpre hS hlt
  have q0 := hpre.qN
  unfold NoWrap at q0
  have e : (selfOf m + BitVec.ofNat 64 o + BitVec.ofNat 64 i).toNat = (selfOf m).toNat + (o + i) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega_only [q0, hi])]
  rintro (h | h)
  · rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega_only [q0])]; omega_only [q0]), e,
      toNat_add_ofNat _ _ (by omega_only [q0])] at h
    omega_only [h, ho]
  · rw [inRange_iff (by omega_only [n1, n2, n3]), e] at h
    omega_only [h, n1, n2, n3, n5, hi]

/-- A byte of the prover state misses the store's writes. -/
theorem ps_notSt {m : MachineData} (hpre : Pre m) {st : MachineState} (hS : St m st)
    (hlt : lenP m < capAt st.data.dmem (selfOf m)) {i : Nat} (hi : i < 256) :
    ¬(InRange (selfOf m + BitVec.ofNat 64 16) 8 (psOf m + BitVec.ofNat 64 i) ∨
      InRange (sl st.data.dmem m) 16 (psOf m + BitVec.ofNat 64 i)) := by
  obtain ⟨n1, n2, n3, -, -, n6⟩ := stNums hpre hS hlt
  obtain ⟨-, -, -, -, -, -, p0, -, -, q0, -, -, qP, -⟩ := geo hpre
  have e : (psOf m + BitVec.ofNat 64 i).toNat = (psOf m).toNat + i := toNat_add_ofNat _ _ (by omega_only [p0, hi])
  rintro (h | h)
  · rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega_only [q0])]; omega_only [q0]), e,
      toNat_add_ofNat _ _ (by omega_only [q0])] at h
    omega_only [h, qP, hi]
  · rw [inRange_iff (by omega_only [n1, n2, n3]), e] at h
    omega_only [h, n1, n2, n3, n6, hi]

/-- A byte of the stream's block misses `point`'s and the `Sumcheck`'s. -/
theorem stream_notSelf {m : MachineData} (hpre : Pre m) {st : MachineState} (hS : St m st) {q : BitVec 64}
    (hq : InRange (ptrAt st.data.dmem (vS m)) (capAt st.data.dmem (vS m) * 16) q) : ¬InRange (selfOf m) 40 q := by
  obtain ⟨i, hi, rfl⟩ := in_off hq
  intro h
  rcases hS.oldS i hi with h1 | h1
  · exact outA (blk_in h1) (hpre.qS (blk_ne h1)).symm (hpre.vecS.own (blk_ne h1)).2.2.2.1 hpre.qN h
  · obtain ⟨j, hj, he⟩ := in_off h
    have := hpre.qM j hj
    rw [← he, h1] at this
    cases this

/-- The store misses the registry. -/
theorem base_notSt {m : MachineData} (hpre : Pre m) {st : MachineState} (hS : St m st)
    (hlt : lenP m < capAt st.data.dmem (selfOf m)) :
    ∀ i < size, ¬(InRange (selfOf m + BitVec.ofNat 64 16) 8 (base + BitVec.ofNat 64 i) ∨
      InRange (sl st.data.dmem m) 16 (base + BitVec.ofNat 64 i)) := by
  obtain ⟨n1, n2, n3, -, -, -⟩ := stNums hpre hS hlt
  obtain ⟨-, -, -, -, -, b0, -, -, -, q0, -, qG, -, -⟩ := geo hpre
  have hc : capAt st.data.dmem (selfOf m) ≠ 0 := by omega
  obtain ⟨-, -, -, -, o5, -⟩ := hS.vecP.own hc
  unfold Apart at o5
  intro i hi
  have e : (base + BitVec.ofNat 64 i).toNat = base.toNat + i := toNat_add_ofNat _ _ (by omega_only [b0, hi])
  rintro (h | h)
  · rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega_only [q0])]; omega_only [q0]), e,
      toNat_add_ofNat _ _ (by omega_only [q0])] at h
    omega_only [h, qG, hi]
  · rw [inRange_iff (by omega_only [n1, n2, n3]), e] at h
    omega_only [h, n1, n2, n3, o5, hi]

end

end X86.Pilot.Round
