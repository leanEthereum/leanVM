module

public import X86.Pilot.LiftSteps2d
public import X86.Pilot.LiftWalksO

/-!
# `stack_open::basis::Terms::lift`'s pool task (`New_call_31`): the `out` update

`out[c0 + j] ^= weight` at directive 297 (`oStep`: `wO c0`, one walk of the family `o_ok` decides, `c0` the run's
slice in `out` and `j` the walk's variable 0): `out` one absolute index further in ring `i` (`out_upd`, from the
walk's writes by `oW_eval`); then the run's next element, the next run, the next ring or the copy-out.
-/

namespace X86.Pilot.LiftSteps2e

open X86.Sym X86.Model X86.Code.F.New_call_95ffed1d X86.Pilot.LiftWalks X86.Pilot.LiftModel X86.Pilot.LiftGeo
  X86.Pilot.LiftLemmas X86.Pilot.LiftSteps1 X86.Pilot.LiftSteps1b X86.Pilot.LiftSteps1c X86.Pilot.LiftSteps1e
  X86.Pilot.LiftSteps2 X86.Pilot.LiftSteps2b

@[expose] public section

/-- `x > y` as numbers. -/
theorem gtE [Labels] {E : Env} {x y : Sym} {a b : Nat} (hx : x.eval E = BitVec.ofNat 64 a)
    (hy : y.eval E = BitVec.ofNat 64 b) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (SBool.and (.not (.cmp .ult .W64 x y)) (.not (.cmp .eq .W64 x y))).eval E = decide (b < a) := by
  simp only [SBool.eval, hx, hy, ultN ha hb, eqN ha hb]
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
  omega

theorem itT {α : Sort _} {c : Prop} [Decidable c] (h : c) (a b : α) : (if c then a else b) = a := by simp [h]

theorem itF {α : Sort _} {c : Prop} [Decidable c] (h : ¬c) (a b : α) : (if c then a else b) = b := by simp [h]

section
variable [XHostV]

/-- `out` one absolute index `t` further in ring `i`: the element at `t` gets ring `i`'s weight. -/
theorem out_upd {m : MachineData} {h i t c0 j : Nat} {d d' : DataMem} (hO : OutW m d (ringTo m h i t))
    (ht : 64 * h + (c0 + j) = t) (hlo : loN m h i ≤ t) (hhi : t < hiN m h i)
    (hupd : ∀ x < 64, ∀ w < 2, fwd m d' (736 + 16 * x + 8 * w) = if x = c0 + j then
      fwd m d (736 + 16 * x + 8 * w) ^^^ ringT m i (t - rOff m i) w else fwd m d (736 + 16 * x + 8 * w)) :
    OutW m d' (ringTo m h i (t + 1)) := by
  intro x hx w hw
  rw [hupd x hx w hw, ringTo_step, hO x hx w hw]
  by_cases hxe : x = c0 + j
  · subst hxe
    rw [itT rfl, itT ht, ringC_in hlo hhi]
  · rw [itF hxe, itF (show ¬(64 * h + x = t) by omega), xz]

omit [XHostV] in
/-- The update's writes, element by element. -/
theorem upd_of [Labels] {m : MachineData} {st st' : MachineState} {S : SState} {c0 j : Nat} {f : Nat → BitVec 64}
    (hm' : Match (Env.ofMachine st.data [(G m, 2816)] (fun _ => BitVec.ofNat 64 j) 0) S st'.data)
    (hwf : (Env.ofMachine st.data [(G m, 2816)] (fun _ => BitVec.ofNat 64 j) 0).WF)
    (hww : writesWithin S [(0, 736 + 16 * c0, 1760)] = true) (hrg : S.regions = [2816])
    (hall : (List.range (64 - c0)).all (fun i => loadSym S.mem 0 (736 + 16 * (c0 + i)) 8 == oW c0 i 0 &&
      loadSym S.mem 0 (744 + 16 * (c0 + i)) 8 == oW c0 i 1) = true) (hj : j < 64 - c0)
    (hmG : Mapped st.data.dmem (G m) 2816)
    (hreg : ∀ w < 2, (Env.ofMachine st.data [(G m, 2816)] (fun _ => BitVec.ofNat 64 j) 0).regs
      (if w = 0 then .rax else .rcx) = f w) :
    ∀ x < 64, ∀ w < 2, fwd m st'.data.dmem (736 + 16 * x + 8 * w) = if x = c0 + j then
      fwd m st.data.dmem (736 + 16 * x + 8 * w) ^^^ f w else fwd m st.data.dmem (736 + 16 * x + 8 * w) := by
  intro x hx w hw
  rcases Nat.lt_or_ge x c0 with hxc | hxc
  · rw [walk_one hm' hwf hww rfl (o := 736 + 16 * x + 8 * w) (by omega) (by decide) (.inl (by omega)) (by omega),
      itF (show ¬x = c0 + j by omega)]
  · obtain ⟨i, rfl⟩ : ∃ i, x = c0 + i := ⟨x - c0, by omega⟩
    have hv : (Env.ofMachine st.data [(G m, 2816)] (fun _ => BitVec.ofNat 64 j) 0).vars 0 = BitVec.ofNat 64 j := rfl
    have hl := beq_iff_eq.mp ((Bool.and_eq_true _ _).mp (List.all_eq_true.mp hall i (List.mem_range.mpr
      (by omega)))).1
    have hl1 := beq_iff_eq.mp ((Bool.and_eq_true _ _).mp (List.all_eq_true.mp hall i (List.mem_range.mpr
      (by omega)))).2
    have ew : fwd m st'.data.dmem (736 + 16 * (c0 + i) + 8 * w) = (oW c0 i w).eval
        (Env.ofMachine st.data [(G m, 2816)] (fun _ => BitVec.ofNat 64 j) 0) := by
      unfold fwd
      rw [hm'.word hwf (r := 0) (sz := 2816) (by rw [hrg]; rfl) rfl (o := 736 + 16 * (c0 + i) + 8 * w)
        (by omega)]
      rcases (show w = 0 ∨ w = 1 by omega) with rfl | rfl
      · rw [Nat.mul_zero, Nat.add_zero, hl]
      · rw [show 736 + 16 * (c0 + i) + 8 * 1 = 744 + 16 * (c0 + i) by omega, hl1]
    rw [ew, oW_eval hv hj (show i < 64 by omega)]
    have eL : ∀ i' o, i' < 64 - c0 → o < 2 → (oL c0 i' o).eval
        (Env.ofMachine st.data [(G m, 2816)] (fun _ => BitVec.ofNat 64 j) 0) =
        fwd m st.data.dmem (736 + 16 * (c0 + i') + 8 * o) := fun i' o h1 h2 => ldG rfl hmG (by omega)
    by_cases hij : i = j
    · subst hij
      rw [itT rfl, itT rfl, eL i w (by omega) hw, hreg w hw]
    · rw [itF hij, itF (show ¬c0 + i = c0 + j by omega), eL i w (by omega) hw]

end

end

end X86.Pilot.LiftSteps2e
