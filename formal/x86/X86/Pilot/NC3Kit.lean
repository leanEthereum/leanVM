module

public import X86.Pilot.NC3Model
public import X86.Cfg.Tac

/-!
# `product::polynomial`'s pool task (`New_call_3`): geometry and what steps keep

The frame's and the stack's places (`gp`), a frame walk's writes (`frW`), and what a step writing below the aligned
area, the registry or bytes not data memory keeps: `Fx` (`fx_keep`, its constants missed: `Cs`), the item (`it_keep`),
an item's output (`oo_keep`).
-/

namespace X86.Pilot.NC3Kit

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_b312df2e X86.Pilot.NC3Walks X86.Pilot.NC3Model

@[expose] public section

variable [AllocModel]

/-! ## Geometry -/

theorem geo {m : MachineData} (h : KN ≤ (rspOf m).toNat) :
    (SA m).toNat = (rspOf m).toNat - 48 ∧ (F m).toNat = 32 * (((rspOf m).toNat - 48) / 32) - 35584 ∧
      (T0 m).toNat = (rspOf m).toNat - KN := by
  unfold KN at h
  have hsa : (SA m).toNat = (rspOf m).toNat - 48 := by
    unfold SA; rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hr := (rspOf m).isLt
  refine ⟨hsa, ?_, by unfold T0 KN; rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega⟩
  unfold F
  have ha := and_m32 (SA m)
  rw [hsa] at ha
  rw [BitVec.toNat_sub, ha, BitVec.toNat_ofNat]
  omega

omit [AllocModel] in
theorem sa48 (m : MachineData) : SA m + BitVec.ofNat 64 48 = rspOf m := BitVec.sub_add_cancel _ _

section
variable [XHostV]

/-- The places of the frame, the saves and the stack: the callees' frames (`stack + 8192` bytes below the frame)
inside it. -/
theorem gp {m : MachineData} (hpre : Pre m) :
    (F m).toNat % 32 = 0 ∧ (T0 m).toNat + stack + 8192 ≤ (F m).toNat ∧ (F m).toNat + 35584 ≤ (SA m).toNat ∧
      (SA m).toNat + 48 = (rspOf m).toNat ∧ (T0 m).toNat + stack + 43856 = (rspOf m).toNat ∧
      (T0 m).toNat + stack + 43864 ≤ 2 ^ 64 := by
  obtain ⟨hsa, hg, ht⟩ := geo hpre.kLo
  have k0 := hpre.kNw
  have hl := hpre.kLo
  unfold NoWrap at k0
  unfold KN at k0 hl ht
  omega

theorem f_add {m : MachineData} (hpre : Pre m) {o : Nat} (ho : o ≤ 35584) :
    (F m + BitVec.ofNat 64 o).toNat = (F m).toNat + o := by
  obtain ⟨-, -, h2, h3, -, h5⟩ := gp hpre
  rw [toNat_add_ofNat _ _ (by omega)]

theorem mapF {m : MachineData} (hpre : Pre m) {d : DataMem} (hk : Kept m.dmem d) :
    Mapped d (F m) 35584 ∧ NoWrap (F m) 35584 := by
  obtain ⟨_, h1, h2, h3, h4, h5⟩ := gp hpre
  exact ⟨(mapped_sub hpre.kMap hpre.kNw (by omega) (by unfold KN; omega)).of_kept hk, by unfold NoWrap; omega⟩

theorem mapSA {m : MachineData} (hpre : Pre m) {d : DataMem} (hk : Kept m.dmem d) :
    Mapped d (SA m) 56 ∧ NoWrap (SA m) 56 := by
  obtain ⟨_, h1, h2, h3, h4, h5⟩ := gp hpre
  exact ⟨(mapped_sub hpre.kMap hpre.kNw (by omega) (by unfold KN; omega)).of_kept hk, by unfold NoWrap; omega⟩

/-! ## A frame walk's writes -/

/-- Below the aligned area: the frame and the callees' frames. -/
def Lo (m : MachineData) (p : BitVec 64) : Prop := (T0 m).toNat ≤ p.toNat ∧ p.toNat < (F m).toNat + 35584

/-- Apart from `Fx`'s constants: 88, `[112, 144)`, `[448, 480)`. -/
def Cs (m : MachineData) (p : BitVec 64) : Prop :=
  p.toNat < (F m).toNat + 88 ∨ ((F m).toNat + 96 ≤ p.toNat ∧ p.toNat < (F m).toNat + 112) ∨
    ((F m).toNat + 144 ≤ p.toNat ∧ p.toNat < (F m).toNat + 448) ∨ (F m).toNat + 480 ≤ p.toNat

/-- A walk's ranges of `lim` in region 0. -/
def limF (m : MachineData) (lim : List (Nat × Nat × Nat)) (p : BitVec 64) : Prop :=
  ∃ q ∈ lim, (F m).toNat + q.2.1 ≤ p.toNat ∧ p.toNat < (F m).toNat + q.2.2

/-- The ranges of `lim` are in region 0, within `[lo, hi)`. -/
def limIn (lim : List (Nat × Nat × Nat)) (lo hi : Nat) : Bool :=
  lim.all fun q => q.1 == 0 && decide (lo ≤ q.2.1) && decide (q.2.2 ≤ hi)

/-- The ranges of `lim` miss `[lo, hi)`. -/
def limAv (lim : List (Nat × Nat × Nat)) (lo hi : Nat) : Bool :=
  lim.all fun q => decide (q.2.2 ≤ lo) || decide (hi ≤ q.2.1)

omit [AllocModel] in
/-- A frame walk's writes. -/
theorem frW {m d : MachineData} {R : List (BitVec 64 × Nat)} {ret : BitVec 64} {S : SState}
    {st' : MachineState} (hm : Match (Env.ofMachine d R (fun _ => 0) ret) S st'.data)
    (hwf : (Env.ofMachine d R (fun _ => 0) ret).WF) {lim : List (Nat × Nat × Nat)} (hw : writesWithin S lim = true)
    {sz : Nat} (hr : R[0]? = some (F m, sz)) (hl : limIn lim 0 35584 = true) :
    SameOutside d.dmem st'.data.dmem (limF m lim) :=
  frR hm hwf hw hr (List.all_eq_true.mpr fun q hq => by
    have := List.all_eq_true.mp hl q hq
    simp only [Bool.and_eq_true] at this
    exact this.1.1)

omit [XHostV] in
theorem limF_lo {m : MachineData} (g : (T0 m).toNat + stack + 8192 ≤ (F m).toNat) {lim : List (Nat × Nat × Nat)}
    (hl : limIn lim 0 35584 = true) : ∀ p, limF m lim p → Lo m p := by
  rintro p ⟨q, hq, h1, h2⟩
  have := List.all_eq_true.mp hl q hq
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at this
  exact ⟨by omega, by omega⟩

omit [AllocModel] [XHostV] in
theorem limF_in {m : MachineData} {lim : List (Nat × Nat × Nat)} {lo hi : Nat} (hl : limIn lim lo hi = true) :
    ∀ p, limF m lim p → (F m).toNat + lo ≤ p.toNat ∧ p.toNat < (F m).toNat + hi := by
  rintro p ⟨q, hq, h1, h2⟩
  have := List.all_eq_true.mp hl q hq
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at this
  exact ⟨by omega, by omega⟩

omit [AllocModel] [XHostV] in
theorem limF_av {m : MachineData} {lim : List (Nat × Nat × Nat)} {lo hi : Nat} (hl : limAv lim lo hi = true) :
    ∀ p, limF m lim p → p.toNat < (F m).toNat + lo ∨ (F m).toNat + hi ≤ p.toNat := by
  rintro p ⟨q, hq, a, b⟩
  have c := List.all_eq_true.mp hl q hq
  simp only [Bool.or_eq_true, decide_eq_true_eq] at c
  omega

omit [AllocModel] [XHostV] in
theorem limF_cs {m : MachineData} {lim : List (Nat × Nat × Nat)} (h1 : limAv lim 88 96 = true)
    (h2 : limAv lim 112 144 = true) (h3 : limAv lim 448 480 = true) : ∀ p, limF m lim p → Cs m p := by
  intro p hp
  have c1 := limF_av h1 p hp
  have c2 := limF_av h2 p hp
  have c3 := limF_av h3 p hp
  unfold Cs
  omega

/-! ## What steps keep -/

/-- What a step may write: below the aligned area missing `Fx`'s constants, the registry, bytes not data memory. -/
def Z (m : MachineData) (d : DataMem) (p : BitVec 64) : Prop :=
  (Lo m p ∧ Cs m p) ∨ InRange base size p ∨ d.get? p = none

/-- A frame word kept through writes missing it. -/
theorem fw_keep {m : MachineData} (hpre : Pre m) {d d' : DataMem} {X : BitVec 64 → Prop} (hf : SameOutside d d' X)
    {o : Nat} (ho : o + 8 ≤ 35584)
    (hX : ∀ p, X p → p.toNat < (F m).toNat + o ∨ (F m).toNat + o + 8 ≤ p.toNat) : fw m d' o = fw m d o := by
  have hg := f_add hpre (o := o) (by omega)
  obtain ⟨-, -, h2, h3, -, h5⟩ := gp hpre
  refine hf.word fun j hj h => ?_
  have := hX _ h
  rw [toNat_add_ofNat _ _ (by omega), hg] at this
  omega

/-- A byte of the stack region is no registry byte and data memory. -/
theorem stk_out {m : MachineData} (hpre : Pre m) {d : DataMem} (hk : Kept m.dmem d) {p : BitVec 64}
    (hp : (T0 m).toNat ≤ p.toNat ∧ p.toNat < (T0 m).toNat + stack + 43864) :
    ¬InRange base size p ∧ d.get? p ≠ none := by
  obtain ⟨-, -, -, -, -, h5⟩ := gp hpre
  have gK := hpre.gK
  have bw := base_nw (self := ‹AllocModel›)
  unfold Apart KN at gK
  unfold NoWrap at bw
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [inRange_iff bw] at h
    omega
  · have e : T0 m + BitVec.ofNat 64 (p.toNat - (T0 m).toNat) = p := by
      apply BitVec.eq_of_toNat_eq
      rw [toNat_add_ofNat _ _ (by omega)]
      omega
    have := hk _ (hpre.kMap (p.toNat - (T0 m).toNat) (by unfold KN; omega))
    rw [e, h] at this
    exact absurd this (by decide)

/-- **What every point keeps**, through writes in `Z` (relative to a memory that keeps the entry's). -/
theorem fx_keep {m : MachineData} (hpre : Pre m) {st st' : MachineState} (hF : Fx m st) {X : BitVec 64 → Prop}
    {d : DataMem} (hkd : Kept m.dmem d) (hf : SameOutside st.data.dmem st'.data.dmem X) (hX : ∀ p, X p → Z m d p)
    (hrbp : st'.data.regs.get64 .rbp = st.data.regs.get64 .rbp)
    (hrbx : st'.data.regs.get64 .rbx = st.data.regs.get64 .rbx)
    (hr13 : st'.data.regs.get64 .r13 = st.data.regs.get64 .r13)
    (hr14 : st'.data.regs.get64 .r14 = st.data.regs.get64 .r14) (hdf : st'.data.df = st.data.df)
    (hk : Kept st.data.dmem st'.data.dmem) : Fx m st' := by
  obtain ⟨-, h1, h2, h3, h4, h5⟩ := gp hpre
  have hz : ∀ p, (T0 m).toNat ≤ p.toNat → p.toNat < (T0 m).toNat + stack + 43864 → Z m d p →
      Lo m p ∧ Cs m p := fun p a b h => by
    have := stk_out hpre hkd ⟨a, b⟩
    rcases h with h | h | h
    · exact h
    · exact absurd h this.1
    · exact absurd h this.2
  have hc : ∀ o, (o = 88 ∨ (112 ≤ o ∧ o + 8 ≤ 144) ∨ (448 ≤ o ∧ o + 8 ≤ 480)) →
      fw m st'.data.dmem o = fw m st.data.dmem o := fun o ho => by
    refine fw_keep hpre hf (by omega) fun p hp => ?_
    have hzp := hX p hp
    by_cases hin : (T0 m).toNat ≤ p.toNat ∧ p.toNat < (T0 m).toNat + stack + 43864
    · have := (hz p hin.1 hin.2 hzp).2
      unfold Cs at this
      omega
    · omega
  refine ⟨hrbp.trans hF.rbp, hrbx.trans hF.rbx, hr13.trans hF.r13, hr14.trans hF.r14,
    hF.cf.keep hf (fun p hp i hi h => ?_) hdf hk, (hc 88 (by omega)).trans hF.c88,
    (hc 112 (by omega)).trans hF.c112, (hc 120 (by omega)).trans hF.c120, (hc 128 (by omega)).trans hF.c128,
    (hc 136 (by omega)).trans hF.c136, fun t ht => (hc (448 + 8 * t) (by omega)).trans (hF.c448 t ht)⟩
  have hp8 : p.1 + 8 ≤ 56 := by
    simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact Nat.le_of_ble_eq_true rfl
  have ha : (SA m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 i).toNat = (SA m).toNat + p.1 + i := by
    rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)]
  have := (hz _ (by omega) (by omega) (hX _ h)).1
  unfold Lo at this
  omega

end

end

end X86.Pilot.NC3Kit
