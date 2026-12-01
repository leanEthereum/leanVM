module

public import X86.Pilot.NC18Lane

/-!
# `build_leaves`' pool task: the lanes' row out

`outLeaf`: a walk that writes the frame's scratch and row `r` from the lanes, the frame and row `r + 1`'s rows and
changes. `sepL`: the lane head's regions apart. `oneE`: `ONE`'s words.
-/

namespace X86.Pilot.NC18RowOut

open X86.Sym X86.Code.F.New_call_d408634f X86.Pilot.NC18Model X86.Pilot.NC18Walks X86.Pilot.NC18Kit X86.Pilot.NC18Entry
open X86.Pilot.NC18Row X86.Pilot.NC18Search X86.Pilot.NC18Turn X86.Pilot.NC18Call X86.Pilot.NC18Disp
open X86.Pilot.NC18Out X86.Pilot.NC18After X86.Pilot.NC18Lane X86.Cfg

@[expose] public section

variable [XHostV]

omit [XHostV] in
theorem avoidRow (m : MachineData) {rr : Nat} (h : rr ≠ 0) :
    wordsAvoid (ws m) 0 360 [(0, 40, 168), (0, 288, 304), (rr, 0, 128)] = true := by
  simp only [wordsAvoid, ws, List.all_cons, List.all_nil, Bool.and_true, bne_self_eq_false, Bool.false_or,
    Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq]
  omega

/-- **The row out from the lanes**: a walk writing the frame's scratch and row `r` (region `rr`) keeps the frame;
the rows `lo..r + 1` and the changes of row `r + 1`. -/
theorem outLeaf {m : MachineData} (hpre : Pre m) {r : Nat} {d : MachineData} (hfx : Fix m r d)
    {R : List (BitVec 64 × Nat)} {S : SState} {st' : MachineState}
    (hm : Match (Env.ofMachine d R (fun _ => 0) 0) S st'.data) (hwf : (Env.ofMachine d R (fun _ => 0) 0).WF)
    (hR0 : R[0]? = some (B m, 360)) {rr : Nat} (hrr : rr ≠ 0) (hRr : R[rr]? = some (rowP m r, 128))
    (hww : writesWithin S [(0, 40, 168), (0, 288, 304), (rr, 0, 128)] = true)
    (hrow : ∀ e < 8, ∀ c < 2, word st'.data.dmem (rowA m r e c) = rowW m r e c) :
    CallFrame m (B m) (ws m) st'.data ∧
      (∀ k', loN m ≤ k' → k' < r + 1 → ∀ e < 8, ∀ c < 2, word st'.data.dmem (rowA m k' e c) = rowW m k' e c) ∧
      SameOutside m.dmem st'.data.dmem (Xk m (r + 1)) := by
  have hb := (mapB hpre hfx.cf.kept).2
  have rN := (mapRow hpre hfx.cf.kept hfx.ge hfx.lt).2.1
  unfold NoWrap at hb rN
  have hcf := hfx.cf.walk hm hwf hww hR0 (avoidRow m hrr) fun q hq hne b sz' hbq => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact absurd rfl hne
    · exact absurd rfl hne
    · simp only at hbq
      rw [hRr] at hbq
      obtain ⟨rfl, rfl⟩ := Option.some.inj hbq |> Prod.mk.inj
      exact (apRow hpre hfx.ge hfx.lt).symm
  have hf : SameOutside d.dmem st'.data.dmem (fun q => InRange (K m) 1456 q ∨ InRange (rowP m r) 128 q) :=
    (hm.sameOutside_within hwf hww).mono fun q hq => by
      obtain ⟨p, hp, b, sz, hbq, h1, h2⟩ := hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      · simp only [Env.ofMachine_regions] at hbq h1 h2
        rw [hR0] at hbq
        obtain ⟨rfl, rfl⟩ := Option.some.inj hbq |> Prod.mk.inj
        refine .inl (inK hpre (lo := 0) (n := 352) ?_ (by decide))
        rw [BitVec.add_zero, inRange_iff (by omega)]
        omega
      · simp only [Env.ofMachine_regions] at hbq h1 h2
        rw [hR0] at hbq
        obtain ⟨rfl, rfl⟩ := Option.some.inj hbq |> Prod.mk.inj
        refine .inl (inK hpre (lo := 0) (n := 352) ?_ (by decide))
        rw [BitVec.add_zero, inRange_iff (by omega)]
        omega
      · simp only [Env.ofMachine_regions] at hbq h1 h2
        rw [hRr] at hbq
        obtain ⟨rfl, rfl⟩ := Option.some.inj hbq |> Prod.mk.inj
        refine .inr ?_
        rw [inRange_iff (by omega)]
        omega
  exact ⟨hcf, fixNext hpre hfx hf hrow⟩

/-- The lane head's regions apart: the frame, `at`'s word, the header, `len`, the row. -/
theorem sepL {m : MachineData} (hpre : Pre m) {r : Nat} (h1 : loN m ≤ r) (h2 : r < hiN m) :
    [(B m, 360), (atP m, 8), (hdrP m, 24), (lenP m, 8), (rowP m r, 128)].Pairwise fun e e' =>
      Apart e.1 e.2 e'.1 e'.2 := by
  obtain ⟨g1, -, -, -⟩ := geo hpre
  obtain ⟨-, -, rK, rE⟩ := mapRow hpre (Kept.refl _) h1 h2
  have o1 := hpre.oNw
  have aK : Apart (atP m) 8 (K m) 1464 := (rdOf hpre (a := atP m) (by simp)).1
  have hK : Apart (hdrP m) 24 (K m) 1464 := (rdOf hpre (a := hdrP m) (by simp)).1
  have lK : Apart (lenP m) 8 (K m) 1464 := (rdOf hpre (a := lenP m) (by simp)).1
  have aO : Apart (atP m) 8 (outR m) (outN m) := (rdOf hpre (a := atP m) (by simp)).2
  have hO : Apart (hdrP m) 24 (outR m) (outN m) := (rdOf hpre (a := hdrP m) (by simp)).2
  have lO : Apart (lenP m) 8 (outR m) (outN m) := (rdOf hpre (a := lenP m) (by simp)).2
  have s := hpre.sep
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    List.Pairwise.nil, and_true] at s
  obtain ⟨⟨s1, s2⟩, s3⟩ := s
  unfold NoWrap at o1
  unfold outN at o1 aO hO lO
  have p1 : Apart (B m) 360 (atP m) 8 := by unfold Apart at aK ⊢; omega
  have p2 : Apart (B m) 360 (hdrP m) 24 := by unfold Apart at hK ⊢; omega
  have p3 : Apart (B m) 360 (lenP m) 8 := by unfold Apart at lK ⊢; omega
  have p7 : Apart (atP m) 8 (rowP m r) 128 := by unfold Apart at aO ⊢; omega
  have p9 : Apart (hdrP m) 24 (rowP m r) 128 := by unfold Apart at hO ⊢; omega
  have p10 : Apart (lenP m) 8 (rowP m r) 128 := by unfold Apart at lO ⊢; omega
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    List.Pairwise.nil, and_true]
  exact ⟨⟨p1, p2, p3, apRow hpre h1 h2⟩, ⟨s1, s2, p7⟩, ⟨s3.1, p9⟩, p10, fun _ h => h.elim⟩

omit [XHostV] in
/-- `ONE`'s words as a walk stores them. -/
theorem oneE [Labels] (E : Env) {c : Nat} (hc : c < 2) : (oneS c).eval E = LeavesModel.oneW c := by
  rcases (by omega : c = 0 ∨ c = 1) with rfl | rfl <;> rfl

/-- Past `len`, a lane of a row of small blocks is `ONE`. -/
theorem row_one {m : MachineData} {r j : Nat} (hs : size m (fi m (8 * r)) < 8) (hp : lenN m ≤ 8 * r + j) (c : Nat) :
    rowW m r j c = LeavesModel.oneW c := by
  unfold rowW
  simp only [show ¬8 ≤ size m (fi m (8 * r)) by omega, show ¬8 * r + j < lenN m by omega, ↓reduceIte]

end

end X86.Pilot.NC18RowOut
