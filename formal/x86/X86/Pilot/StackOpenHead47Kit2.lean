module

public import X86.Pilot.StackOpenHead47Kit

/-!
# `stack_open::open`'s head, 47 to 142: frame byte ranges

`SR m a b`: the frame's bytes `a` to `b` above the body's RSP, as numbers. A walk's region-0 writes are such ranges
(`inR_sr`); they are stack bytes (`sr_stk`) and miss the frame words outside them (`sr_off`), the caller's words among
them (`sr_sv`).
-/

namespace X86.Pilot.StackOpenHead

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
  X86.Pilot.StackOpenModel X86.Pilot.StackOpenDefs X86.Pilot.StackOpenCuts X86.Pilot.StackOpenPs

@[expose] public section

section
variable [XHostV] [AllocModel]

/-- The frame's bytes `a` to `b`. -/
def SR (m : MachineData) (a b : Nat) (q : BitVec 64) : Prop :=
  (B m).toNat + a ≤ q.toNat ∧ q.toNat < (B m).toNat + b

theorem sr_stk {C : Callees} {K : Nat} {m : MachineData} (hpre : Pre C K m) {a b : Nat} (hb : b ≤ 5424)
    {q : BitVec 64} (h : SR m a b q) : InStk K m q := by
  obtain ⟨hB, -, -, -, h0, h8⟩ := geo hpre
  obtain ⟨h1, h2⟩ := h
  exact ⟨by omega, by omega⟩

theorem sr_off {C : Callees} {K : Nat} {m : MachineData} (hpre : Pre C K m) {a b o i : Nat} (ho : o + 8 ≤ 5424)
    (hi : i < 8) (hd : o + 8 ≤ a ∨ b ≤ o) : ¬SR m a b (at' (B m) o + BitVec.ofNat 64 i) := by
  obtain ⟨hB, -, -, -, h0, h8⟩ := geo hpre
  unfold SR at'
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega), hB]
  omega

theorem sr_sv {C : Callees} {K : Nat} {m : MachineData} (hpre : Pre C K m) {a b : Nat} (hb : b ≤ 5368) :
    ∀ pr ∈ svWs m, ∀ j < 8, ¬SR m a b (B m + BitVec.ofNat 64 pr.1 + BitVec.ofNat 64 j) := fun pr hp j hj => by
  simp only [svWs, List.mem_cons, List.not_mem_nil, or_false] at hp
  obtain ⟨o1, o2⟩ : 5368 ≤ pr.1 ∧ pr.1 ≤ 5416 := by
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  exact sr_off hpre (o := pr.1) (by omega) hj (.inr (by omega))

omit [XHostV] [AllocModel] in
theorem sr_arith {x r lo n : Nat} (h : r - 5448 + lo ≤ x ∧ x < r - 5448 + lo + n) (hr : 5448 ≤ r) (hlo : 32 ≤ lo) :
    r - 5416 + (lo - 32) ≤ x ∧ x < r - 5416 + (lo - 32 + n) := by
  rw [show r - 5416 = r - 5448 + 32 by omega]
  generalize r - 5448 = s at h ⊢
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hlo
  rw [Nat.add_sub_cancel_left]
  omega

theorem inR_sr {C : Callees} {K : Nat} {m : MachineData} (hpre : Pre C K m) {lo n : Nat} {q : BitVec 64}
    (h : InRange (G m + BitVec.ofNat 64 lo) n q) (hlo : 32 ≤ lo) (hn : lo + n ≤ 5456) (hn0 : 0 < n) :
    SR m (lo - 32) (lo - 32 + n) q := by
  obtain ⟨hB, hG, -, -, h0, h8⟩ := geo hpre
  have e : (G m + BitVec.ofNat 64 lo).toNat = (rspOf m).toNat - 5448 + lo :=
    by rw [toNat_add_ofNat _ _ (by omega_only [hG, h0, h8, hn, hn0]), hG]
  rw [inRange_iff (by rw [e]; omega_only [h0, h8, hn]), e] at h
  have hr : 5448 ≤ (rspOf m).toNat := by omega_only [h0]
  unfold SR
  rw [hB]
  exact sr_arith h hr hlo

/-- A frame word outside a step's frame writes `SR m a b` and its other writes `Z`, which miss the stack. -/
theorem word_sr {C : Callees} {K : Nat} {m : MachineData} (hpre : Pre C K m) {d d' : DataMem}
    {X Z : BitVec 64 → Prop} {a b : Nat} (hf : SameOutside d d' X) (hX : ∀ q, X q → SR m a b q ∨ Z q)
    (hZ : ∀ q, Z q → ¬InStk K m q) {o : Nat} (ho : o + 8 ≤ 5424) (hd : o + 8 ≤ a ∨ b ≤ o) :
    word d' (at' (B m) o) = word d (at' (B m) o) := by
  obtain ⟨hB, -, -, -, h0, h8⟩ := geo hpre
  refine hf.word fun i hi hx => ?_
  rcases hX _ hx with h | h
  · exact sr_off hpre ho hi hd h
  · refine hZ _ h ?_
    unfold InStk at'
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega), hB]
    omega

omit [XHostV] [AllocModel] in
/-- Two nonempty ranges with no common byte are apart. -/
theorem apart_nb {a b : BitVec 64} {n k : Nat} (hn0 : 0 < n) (hk0 : 0 < k)
    (h : ∀ p, InRange a n p → ¬InRange b k p) : Apart a n b k := by
  unfold Apart
  refine Classical.byContradiction fun hc => ?_
  have hc1 : b.toNat < a.toNat + n := by omega
  have hc2 : a.toNat < b.toNat + k := by omega
  rcases Nat.le_total a.toNat b.toNat with hab | hab
  · refine h b ?_ ?_
    · unfold InRange
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr hab)]
      omega
    · unfold InRange
      simp only [BitVec.sub_self, BitVec.toNat_zero]
      omega
  · refine h a ?_ ?_
    · unfold InRange
      simp only [BitVec.sub_self, BitVec.toNat_zero]
      omega
    · unfold InRange
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr hab)]
      omega

theorem stack_nw' {C : Callees} {K : Nat} {m : MachineData} (hpre : Pre C K m) :
    NoWrap (Stack K m).1 (Stack K m).2 := by
  obtain ⟨-, -, hS1, hS2, h0, h8⟩ := geo hpre
  unfold NoWrap
  rw [hS1, hS2]
  omega

/-- A frame word's byte is a stack byte. -/
theorem inStk_frame {C : Callees} {K : Nat} {m : MachineData} (hpre : Pre C K m) {o i : Nat} (ho : o + 8 ≤ 5424)
    (hi : i < 8) : InStk K m (at' (B m) o + BitVec.ofNat 64 i) := by
  obtain ⟨hB, -, -, -, h0, h8⟩ := geo hpre
  unfold InStk at'
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega), hB]
  omega

/-- A block fresh since the entry misses the stack. -/
theorem blk_stk {C : Callees} {K : Nat} {m : MachineData} (hpre : Pre C K m) {d : DataMem} {p q : BitVec 64}
    {c : Nat} (hb : WdcModel.Blk m d p c) (h : InRange p (c * 8) q) : ¬InStk K m q := fun hs => by
  have := inStk_some hpre hs
  rw [blk_none hb h] at this
  exact absurd this (by decide)

/-- **A kept object's word** as at the entry. -/
theorem ro_word {C : Callees} {K : Nat} {m : MachineData} (hpre : Pre C K m) {st : MachineState} (h : Body K m st)
    {o : Ob} (ho : Ob.ok m o) (hk : Ob.kept o) {off : Nat} (hoff : off + 8 ≤ (oAt m o).2) :
    word st.data.dmem ((oAt m o).1 + BitVec.ofNat 64 off) = word m.dmem ((oAt m o).1 + BitVec.ofNat 64 off) := by
  obtain ⟨hM, hN, hS, hG, hP⟩ := hpre.ro o ho
  refine h.fr.word fun i hi hw => ?_
  have hi' : off + i < (oAt m o).2 := by omega
  rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hw
  rcases hw with hw | hw | hw | hw | hw | hw
  · exact not_inRange_of_apart hP hN hpre.psN hi' hw
  · exact not_inRange_of_apart hS hN (stack_nw' hpre) hi' hw
  · exact not_inRange_of_apart hG hN base_nw hi' hw
  · have := hM _ hi'; rw [hw] at this; exact absurd this (by decide)
  · exact (hpre.roX o ho hk _ (inRange_add hN hi')).1 hw
  · exact (hpre.roX o ho hk _ (inRange_add hN hi')).2 hw

/-- A kept object's bytes are data memory. -/
theorem ro_map {C : Callees} {K : Nat} {m : MachineData} (hpre : Pre C K m) {st : MachineState} (h : Body K m st)
    {o : Ob} (ho : Ob.ok m o) (hk : Ob.kept o) : Mapped st.data.dmem (oAt m o).1 (oAt m o).2 := fun i hi => by
  obtain ⟨hM, hN, -, -, -⟩ := hpre.ro o ho
  have := hpre.roX o ho hk _ (inRange_add hN hi)
  exact h.ko _ (fun hx => hx.elim this.1 this.2) (hM i hi)

omit [XHostV] [AllocModel] in
theorem sr_arith2 {x g lo hi : Nat} (h1 : g + lo ≤ x) (h2 : x < g + hi) (hlo : 32 ≤ lo) :
    g + 32 + (lo - 32) ≤ x ∧ x < g + 32 + (hi - 32) := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hlo
  rw [Nat.add_sub_cancel_left]
  omega

/-- A region-0 byte range as frame bytes. -/
theorem sr_of_G {C : Callees} {K : Nat} {m : MachineData} (hpre : Pre C K m) {lo hi : Nat} {q : BitVec 64}
    (h1 : (G m).toNat + lo ≤ q.toNat) (h2 : q.toNat < (G m).toNat + hi) (hlo : 32 ≤ lo) :
    SR m (lo - 32) (hi - 32) q := by
  obtain ⟨hB, hG, -, -, h0, -⟩ := geo hpre
  have e : (B m).toNat = (G m).toNat + 32 := by rw [hB, hG]; omega_only [h0]
  unfold SR
  rw [e]
  exact sr_arith2 h1 h2 hlo

end

end

end X86.Pilot.StackOpenHead
