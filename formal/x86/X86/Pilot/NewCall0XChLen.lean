module

public import X86.Pilot.NewCall0XChCuts2

/-!
# `__aggregate_with`'s witness task (`New_call`): `chain_ends`' loop, the model's lengths

A chain's value is 16 bytes (`chAt_length`), a hash input 64 (`inpB_length`), the batch's first `k` inputs `64 k`
(`datB_length`); `datB_succ` appends input `k`.
-/

namespace X86.Pilot.NewCall0XChLen

open X86 X86.Model X86.Pilot.NewCall0XModel X86.Pilot.NewCall0XChModel X86.Pilot.NewCall0XChCuts

@[expose] public section

theorem thB_length (inp : List UInt8) : (thB inp).length = 16 := by
  simp [thB, lo8]

theorem chAt_length (m : MachineData) (i c f : Nat) : (chAt m i c f).length = 16 := by
  unfold chAt
  have : ∀ (L : List Nat) (v : List UInt8), v.length = 16 →
      (L.foldl (fun v g => chStep m.dmem (xT m i) 0 (eN m i) c g v) v).length = 16 := by
    intro L
    induction L with
    | nil => exact fun v hv => hv
    | cons a L ih => exact fun v _ => ih _ (thB_length _)
  exact this _ _ (by simp [bytesOf])

theorem inpB_length (m : MachineData) (i f c : Nat) : (inpB m i f c).length = 64 := by
  simp only [inpB, List.length_append, chAt_length, ppB, addrT, u128B, lo8, bytesOf, List.length_map,
    List.length_range, List.length_cons, List.length_nil]

theorem datB_length (m : MachineData) (i f k : Nat) (hk : k ≤ nR m i f) : (datB m i f k).length = 64 * k := by
  unfold datB
  have : ∀ L : List Nat, (L.flatMap (inpB m i f)).length = 64 * L.length := by
    intro L
    induction L with
    | nil => rfl
    | cons a L ih =>
      rw [List.flatMap_cons, List.length_append, ih, inpB_length, List.length_cons]
      omega
  rw [this, List.length_take]
  have : nR m i f = (run m i f).length := rfl
  omega

theorem datB_succ (m : MachineData) (i f k : Nat) (hk : k < nR m i f) :
    datB m i f (k + 1) = datB m i f k ++ inpB m i f (rc m i f k) := by
  unfold datB
  rw [List.take_add_one, List.flatMap_append, List.getElem?_eq_getElem hk]
  simp [rc, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]

end

end X86.Pilot.NewCall0XChLen
