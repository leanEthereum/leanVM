module

public import X86.Pilot.NC28Model
public import X86.Spec.EnvKit

/-!
# `Dense::table`'s pool task (`New_call_28`): shared step lemmas

Frame words a step keeps (`fwL`, `fwC`), `Fx` and `Dn` through a walk or a callee writing inside the frame, the
environments' well-formedness, reads of the task's data.
-/

namespace X86.Pilot.NC28Kit

open X86.Sym X86.Code.F.New_call_256db43a X86.Pilot.NC28Walks X86.Pilot.NC28Model

@[expose] public section

/-- The ranges of `lim` miss the frame bytes `[lo, hi)`. -/
def limAv (lim : List (Nat × Nat × Nat)) (lo hi : Nat) : Bool :=
  lim.all fun p => decide (p.2.2 ≤ lo) || decide (hi ≤ p.2.1)

/-- The ranges of `lim` are in region `r`, below `n`. -/
def limIn (lim : List (Nat × Nat × Nat)) (r n : Nat) : Bool := lim.all fun p => p.1 == r && decide (p.2.2 ≤ n)

/-- Frame bytes `[lo, hi)`. -/
def inF (m : MachineData) (lo hi : Nat) (p : BitVec 64) : Prop :=
  (G m).toNat + lo ≤ p.toNat ∧ p.toNat < (G m).toNat + hi

/-- A walk's ranges of `lim`, in the frame. -/
def limF (m : MachineData) (lim : List (Nat × Nat × Nat)) (p : BitVec 64) : Prop := ∃ q ∈ lim, inF m q.2.1 q.2.2 p

theorem frR [Labels] {d : MachineData} {R : List (BitVec 64 × Nat)} {ret : BitVec 64} {S : SState} {st' : MachineState}
    (hm : Match (Env.ofMachine d R (fun _ => 0) ret) S st'.data) (hwf : (Env.ofMachine d R (fun _ => 0) ret).WF)
    {lim : List (Nat × Nat × Nat)} (hw : writesWithin S lim = true) {r : Nat} {b : BitVec 64} {sz : Nat}
    (hr : R[r]? = some (b, sz)) (hl : ∀ p ∈ lim, p.1 = r) :
    SameOutside d.dmem st'.data.dmem
      (fun q => ∃ p ∈ lim, b.toNat + p.2.1 ≤ q.toNat ∧ q.toNat < b.toNat + p.2.2) :=
  (hm.sameOutside_within hwf hw).mono fun q ⟨p, hp, b', sz', hbq, h1, h2⟩ => ⟨p, hp, by
    simp only [Env.ofMachine_regions] at hbq
    rw [hl p hp, hr] at hbq
    cases hbq
    exact ⟨h1, h2⟩⟩

/-- A frame walk's writes. -/
theorem frW [Labels] {m d : MachineData} {R : List (BitVec 64 × Nat)} {ret : BitVec 64} {S : SState}
    {st' : MachineState} (hm : Match (Env.ofMachine d R (fun _ => 0) ret) S st'.data)
    (hwf : (Env.ofMachine d R (fun _ => 0) ret).WF) {lim : List (Nat × Nat × Nat)} (hw : writesWithin S lim = true)
    {sz : Nat} (hr : R[0]? = some (G m, sz)) (hl : limIn lim 0 3712 = true) :
    SameOutside d.dmem st'.data.dmem (limF m lim) :=
  frR hm hwf hw hr (fun p hp => by
    have := List.all_eq_true.mp hl p hp
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at this
    exact this.1)

section
variable [XHostV]

theorem fw_keep {m : MachineData} (hpre : Pre m) {d d' : DataMem} {X : BitVec 64 → Prop} (hf : SameOutside d d' X)
    {o : Nat} (ho : o + 8 ≤ 3712)
    (hX : ∀ p, X p → p.toNat < (G m).toNat + o ∨ (G m).toNat + o + 8 ≤ p.toNat) :
    fw m d' o = fw m d o := by
  obtain ⟨-, -, h2, h3, -, h5⟩ := gp hpre
  have hg := g_add hpre (o := o) (by omega)
  refine hf.word fun j hj h => ?_
  have := hX _ h
  rw [toNat_add_ofNat _ _ (by omega), hg] at this
  omega

/-- **A frame word a walk keeps.** -/
theorem fwL {m : MachineData} (hpre : Pre m) {d d' : DataMem} {lim : List (Nat × Nat × Nat)}
    (hf : SameOutside d d' (limF m lim)) {lo hi : Nat} (hav : limAv lim lo hi = true) {o : Nat} (h1 : lo ≤ o)
    (h2 : o + 8 ≤ hi) (ho : o + 8 ≤ 3712) : fw m d' o = fw m d o :=
  fw_keep hpre hf ho fun p ⟨q, hq, hq1, hq2⟩ => by
    have := List.all_eq_true.mp hav q hq
    simp only [Bool.or_eq_true, decide_eq_true_eq] at this
    omega

/-- **A frame word a callee keeps**: its frame the bytes `[a, a + n)`. -/
theorem fwC {m : MachineData} (hpre : Pre m) {d d' : DataMem} {a n : Nat}
    (hf : SameOutside d d' (InRange (G m + BitVec.ofNat 64 a) n)) (han : a + n ≤ 3712) {o : Nat} (ho : o + 8 ≤ 3712)
    (hav : a + n ≤ o ∨ o + 8 ≤ a) : fw m d' o = fw m d o := by
  obtain ⟨-, -, h2, h3, -, h5⟩ := gp hpre
  have hg := g_add hpre (o := a) (by omega)
  refine fw_keep hpre hf ho fun p hp => ?_
  rw [inRange_iff (by rw [hg]; omega), hg] at hp
  omega

/-- The constants and the pushes avoid the frame bytes `X` writes. -/
theorem fx_keep {m : MachineData} (hpre : Pre m) {st st' : MachineState} (hF : Fx m st) {X : BitVec 64 → Prop}
    (hf : SameOutside st.data.dmem st'.data.dmem X)
    (hX : ∀ p, X p → inF m 0 3712 p ∧ (p.toNat < (G m).toNat + 168 ∨ (G m).toNat + 208 ≤ p.toNat))
    (hrbp : st'.data.regs.get64 .rbp = st.data.regs.get64 .rbp) (hdf : st'.data.df = st.data.df)
    (hk : Kept st.data.dmem st'.data.dmem) : Fx m st' := by
  obtain ⟨-, h1, h2, h3, h4, h5⟩ := gp hpre
  have hc : ∀ o, 168 ≤ o → o + 8 ≤ 208 → fw m st'.data.dmem o = fw m st.data.dmem o := fun o h1 h2 =>
    fw_keep hpre hf (by omega) fun p hp => by
      have := hX p hp
      unfold inF at this
      omega
  refine ⟨hrbp.trans hF.rbp, hF.cf.keep hf (fun p hp i hi h => ?_) hdf hk, (hc 168 (by decide) (by decide)).trans
    hF.c168, (hc 176 (by decide) (by decide)).trans hF.c176, (hc 184 (by decide) (by decide)).trans hF.c184,
    (hc 192 (by decide) (by decide)).trans hF.c192, (hc 200 (by decide) (by decide)).trans hF.c200⟩
  have hx := (hX _ h).1
  unfold inF at hx
  have hp8 : p.1 + 8 ≤ 56 := by
    simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact Nat.le_of_ble_eq_true rfl
  rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at hx
  omega

omit [XHostV] in
theorem slot_eq {m : MachineData} {b : Nat} (h : sOf m ≤ b) :
    slotA m b = outS m + BitVec.ofNat 64 (64 * (b - sOf m)) := by
  unfold outS slotA
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 64 * sOf m + 64 * (b - sOf m) = 64 * b by omega]

/-- Slot `b`'s word `o` as a number. -/
theorem slot_nat {m : MachineData} (hpre : Pre m) {b o : Nat} (h1 : sOf m ≤ b) (h2 : b < eOf m) (ho : o < 64) :
    (slotA m b + BitVec.ofNat 64 o).toNat = (outS m).toNat + 64 * (b - sOf m) + o := by
  have o0 := hpre.oNw
  unfold NoWrap oN at o0
  have : 64 * (b - sOf m) + 64 ≤ 64 * (eOf m - sOf m) := by omega
  rw [slot_eq h1, BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega)]
  omega

/-- The frame inside the stack. -/
theorem f_stack {m : MachineData} (hpre : Pre m) {p : BitVec 64} (h : inF m 0 3712 p) : InRange (T0 m) 3792 p := by
  obtain ⟨-, h1, h2, h3, h4, h5⟩ := gp hpre
  unfold inF at h
  rw [inRange_iff (by omega)]
  omega

/-- What a step writing inside the frame keeps of the blocks done. -/
theorem dn_keep {m : MachineData} (hpre : Pre m) {b : Nat} (hb : b ≤ eOf m) {d d' : DataMem} (hD : Dn m b d)
    {X : BitVec 64 → Prop} (hf : SameOutside d d' X) (hX : ∀ p, X p → inF m 0 3712 p) : Dn m b d' := by
  obtain ⟨-, h1, h2, h3, h4, h5⟩ := gp hpre
  have o0 := hpre.oNw
  have oK := hpre.oK
  unfold NoWrap at o0
  unfold Apart at oK
  unfold oN at o0 oK
  refine ⟨fun b' h1' h2' i hi cc hc => ?_, hD.frame.trans hf |>.mono fun p h => h.elim id fun h => .inr ?_⟩
  · rw [← hD.done b' h1' h2' i hi cc hc]
    refine hf.word fun j hj h => ?_
    have hx := hX _ h
    unfold inF at hx
    have hs := slot_nat hpre (o := 16 * i + 8 * cc) h1' (by omega) (by omega)
    rw [toNat_add_ofNat _ _ (by omega), hs] at hx
    have : 64 * (b' - sOf m) + 64 ≤ 64 * (eOf m - sOf m) := by omega
    omega
  · exact f_stack hpre (hX p h)

end

end

end X86.Pilot.NC28Kit
