module

public import X86.Pilot.NC7Model

/-!
# `New_call_7`'s model reads its inputs' first 25 lanes only

The state's words below 12800 after any round, and every output word, depend on the inputs only at lanes below 25
(`stateAt_agree`, `outWord_congr`): a task's output over inputs that agree there is the same.
-/

namespace X86.Pilot.NC7Rg

open X86.Pilot.NC7Model

@[expose] public section

/-- Two buffers equal at the state's words. -/
def Agree (a b : Buf) : Prop := ∀ k < 12800, a k = b k

theorem piInv_lt (t : Nat) : piInv t < 25 := by
  unfold piInv
  cases h : (List.range 25).find? (fun i => X86.Model.Keccak.keccakPi i == t) with
  | none => decide
  | some x => exact List.mem_range.mp (List.mem_of_find?_eq_some h)

theorem cOf_congr {a b : Buf} (h : Agree a b) {x z w : Nat} (hx : x < 5) (hz : z < 64) (hw : w < 8) :
    cOf a x z w = cOf b x z w := by
  unfold cOf
  simp only [show List.range 4 = [0, 1, 2, 3] from rfl, List.foldl_cons, List.foldl_nil]
  rw [h _ (by omega), h _ (by omega), h _ (by omega), h _ (by omega), h _ (by omega)]

theorem dOf_congr {a b : Buf} (h : Agree a b) (x : Nat) {z w : Nat} (hz : z < 64) (hw : w < 8) :
    dOf a x z w = dOf b x z w := by
  unfold dOf
  rw [cOf_congr h (by omega) hz hw, cOf_congr h (by omega) (by omega) hw]

/-- `linear` reads the state's words only. -/
theorem linear_congr {a b : Buf} (h : Agree a b) : linear a = linear b := by
  funext k
  unfold linear
  have hl := piInv_lt (k / 8 / 64)
  simp only
  rw [h _ (by omega), dOf_congr h _ (by omega) (by omega)]

theorem round_congr {a b : Buf} (h : Agree a b) (r : Nat) : round r a = round r b := by
  unfold round
  rw [linear_congr h]

theorem tr_congr {f f' : Nat → BitVec 64} (h : ∀ z < 64, f z = f' z) (z : Nat) : tr f z = tr f' z := by
  unfold tr
  rw [List.map_congr_left fun x hx => h x (List.mem_range.mp hx)]

theorem load_agree {inp inp' : Lanes} (h : ∀ i l, l < 25 → inp i l = inp' i l) (g : Nat) :
    Agree (load inp g) (load inp' g) := fun k hk => by
  unfold load
  exact tr_congr (fun z _ => h _ _ (by omega)) _

theorem stateAt_agree {inp inp' : Lanes} (h : ∀ i l, l < 25 → inp i l = inp' i l) (g : Nat) :
    ∀ r, Agree (stateAt inp g r) (stateAt inp' g r)
  | 0 => load_agree h g
  | r + 1 => fun k _ => by
    show round (r + 1) (stateAt inp g r) k = round (r + 1) (stateAt inp' g r) k
    rw [round_congr (stateAt_agree h g r)]

/-- **Every output word** depends on the inputs' first 25 lanes only. -/
theorem outWord_congr {inp inp' : Lanes} (h : ∀ i l, l < 25 → inp i l = inp' i l) (depth g : Nat) (keep : Bool)
    (j : Nat) : outWord depth inp g keep j = outWord depth inp' g keep j := by
  unfold outWord
  cases keep
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact tr_congr (fun z hz => stateAt_agree h g _ _ (by omega)) _
  · simp only [↓reduceIte]
    rw [linear_congr (stateAt_agree h g _)]

end

end X86.Pilot.NC7Rg
