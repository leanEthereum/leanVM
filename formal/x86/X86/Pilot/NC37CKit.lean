module

public import X86.Pilot.NC37WKit

/-!
# `induce_basis`' tables task: calls from the frame's base

Every call of the query is made with RSP at `B + 8`: the callee's window is `Wn` (`callW`), its stack (`callStk`).
Writes in a range of the frame as `Wr` (`wr_range`); the frame's table through a callee that writes bytes that were
no data memory, the registry, its window and a part of the frame the table misses (`tw_call`); query blocks and
windows apart (`blk_win`).
-/

namespace X86.Pilot.NC37Model

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.TensorModel

@[expose] public section

section
variable [XHostV] [AllocModel]

/-- The callee's window, from the frame's base. -/
theorem callW {m c : MachineData} (hpre : Pre m) (hsp : rspOf c = B m + BitVec.ofNat 64 8) :
    W 296 c = Wn m ∧ (rspOf c).toNat = (rspOf m).toNat - 368 := by
  obtain ⟨g0, g1, g2, g3⟩ := geo hpre
  have e8 := b8 hpre
  rw [← hsp] at e8
  refine ⟨BitVec.eq_of_toNat_eq ?_, e8⟩
  unfold W
  rw [toNat_below (by omega_only [e8, g0]), e8, g1]
  omega_only [g0]

/-- The callee's stack, from the frame's base. -/
theorem callStk {m c : MachineData} (hpre : Pre m) (hk : Kept m.dmem c.dmem)
    (hsp : rspOf c = B m + BitVec.ofNat 64 8) (hdf : c.df = false) : Stk 296 c := by
  obtain ⟨g0, g1, g2, g3⟩ := geo hpre
  obtain ⟨hw, e⟩ := callW hpre hsp
  obtain ⟨wm, wn⟩ := win_part hpre hk (b := W 296 c) (n := stack + 304) (by rw [hw, g1]; exact Nat.le_refl _) (by
    rw [hw, g1]; omega_only [g0])
  have wG := hpre.stk.wG
  rw [show W 664 m = Wn m from rfl] at wG
  refine ⟨by omega_only [e, g0], wm, wn, ?_, hdf⟩
  unfold Apart at wG ⊢
  rw [hw]
  omega_only [wG]

theorem call_al {m c : MachineData} (hpre : Pre m) (hsp : rspOf c = B m + BitVec.ofNat 64 8) :
    (rspOf c).toNat % 16 = 8 := by
  obtain ⟨g0, g1, g2, g3⟩ := geo hpre
  have e := (callW hpre hsp).2
  have := hpre.al
  omega_only [e, this, g0]

/-- A part of the frame as numbers. -/
theorem fr_nat {m : MachineData} (hpre : Pre m) {o : Nat} (ho : o < 384) :
    (B m + BitVec.ofNat 64 o).toNat = (B m).toNat + o := by
  obtain ⟨g0, g1, g2, g3⟩ := geo hpre
  exact toNat_add_ofNat _ _ (by omega_only [g0, g2, g3, ho])

/-- **Writes in a range of the frame** below the return address that misses the closure's fields. -/
theorem wr_range {m : MachineData} (hpre : Pre m) {d : DataMem} {b o n : Nat} (hl : frOk [(0, o, o + n)] = true)
    {a : BitVec 64} (h : InRange (B m + BitVec.ofNat 64 o) n a) : Wr m d b a ∧ ¬InRange base size a := by
  have hq := List.all_eq_true.mp hl _ (List.mem_singleton_self _)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hq
  obtain ⟨⟨-, hn⟩, hoffs⟩ := hq
  obtain ⟨g0, g1, g2, g3⟩ := geo hpre
  have e := fr_nat hpre (o := o) (by omega)
  rw [inRange_iff (by rw [e]; omega_only [g0, g2, g3, hn]), e] at h
  obtain ⟨h1, h2⟩ := wr_nat hpre hn hoffs (lo := o) (by omega_only [h.1]) (by omega_only [h.2])
  exact ⟨.inr (.inr (.inl h1)), h2⟩

/-- **The frame's table through a callee** writing bytes that were no data memory, the registry, its window and a
part `Y` of the frame the table misses. -/
theorem tw_call {m : MachineData} (hpre : Pre m) {d d' : DataMem} (hk : Kept m.dmem d) {tb : List (Nat × BitVec 64)}
    (h : WordsAt d (B m) tb) (htb : ∀ p ∈ tb, 8 ≤ p.1 ∧ p.1 + 8 ≤ 384) {X Y : BitVec 64 → Prop}
    (hf : SameOutside d d' X)
    (hX : ∀ a, X a → d.get? a = none ∨ InRange base size a ∨ InRange (Wn m) (stack + 296) a ∨ Y a)
    (hY : ∀ p ∈ tb, ∀ j < 8, ¬Y (B m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j)) : WordsAt d' (B m) tb := by
  refine h.keep hf fun p hp j hj hx => ?_
  have hpl := htb p hp
  obtain ⟨-, h2, h3⟩ := frame_byte hpre hk (o := p.1) (j := j) (by omega)
  rcases hX _ hx with h | h | h | h
  · rw [h] at h2
    exact absurd h2 (by decide)
  · exact h3 h
  · obtain ⟨g0, g1, g2, g3⟩ := geo hpre
    have hw := hpre.stk.wNw
    rw [show W 664 m = Wn m from rfl] at hw
    unfold NoWrap at hw
    have e2 : (B m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j).toNat = (B m).toNat + (p.1 + j) := by
      rw [← add_ofNat_add, toNat_add_ofNat _ _ (by omega_only [g0, g2, g3, hpl.2, hj])]
    rw [inRange_iff (show (Wn m).toNat + (stack + 296) ≤ 2 ^ 64 by omega_only [hw]), e2, g1, g2] at h
    omega_only [h, g0, hpl.1]
  · exact hY p hp j hj h

omit [XHostV] in
/-- A query block and a range mapped at the entry are apart. -/
theorem blk_apart {m : MachineData} {d : DataMem} {p : BitVec 64} {n : Nat} (hb : Blk m d p n) (hn : 0 < n)
    {a : BitVec 64} {k : Nat} (hm : Mapped m.dmem a k) (ha : NoWrap a k) (hk : 0 < k) : Apart p n a k :=
  (apart_none hm ha hk hn hb.fresh).symm

/-- A query block and the window are apart. -/
theorem blk_win {m : MachineData} (hpre : Pre m) {d : DataMem} {p : BitVec 64} {n : Nat} (hb : Blk m d p n)
    (hn : 0 < n) : Apart p n (Wn m) (stack + 672) :=
  blk_apart hb hn hpre.stk.wMap hpre.stk.wNw (by omega)

omit [XHostV] [AllocModel] in
theorem apart_sub {a b : BitVec 64} {n n' k k' : Nat} (h : Apart a n b k) (h1 : n' ≤ n) (h2 : k' ≤ k) :
    Apart a n' b k' := by
  unfold Apart at h ⊢
  omega

end

end

end X86.Pilot.NC37Model
