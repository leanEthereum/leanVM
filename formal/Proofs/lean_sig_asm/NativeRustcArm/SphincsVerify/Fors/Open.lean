module

public import NativeRustcArm.SphincsVerify.Fors.Idx
public import NativeRustcArm.SphincsVerify.Fors.Glue

/-!
# A tree's opening in the frame

`Run.secret_mem`: tree `c`'s secret at `732 + 220 c + 200`; `Run.pathNode_mem`: its path's node `z`
at `732 + 220 c + 20 z`, both read from `Inputs`.
-/

namespace NativeRustcArm.SphincsVerifyProof

open NativeRustc NativeRustc.Keccak NativeRustc.Sphincs LeanVM.Protocol.KeccakHash Native.Keccak

@[expose] public section

namespace Run

variable (r : Run)

theorem length_openingMem_of_lt {c : Nat} (hc : c < 17) :
    (openingMem (r.openingOf c)).length = 220 := by
  unfold openingMem
  rw [List.length_append, length_flatten_uniform' (n := 20) _ (by
    intro x hx
    unfold openingOf sig at hx
    simp only [Signature.fromBytes, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range hc, Option.map_some, Option.getD_some, List.mem_map,
      List.mem_range] at hx
    obtain ⟨z, hz, rfl⟩ := hx
    exact r.slice_length (by omega)), r.length_path hc, r.length_secret hc]

theorem forsMem_getElem {c : Nat} (hc : c < 17) :
    (r.sig.fors.map openingMem)[c]'(by rw [List.length_map, r.fors_length]; exact hc) =
      openingMem (r.openingOf c) := by
  unfold openingOf
  rw [List.getElem_map, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by
    rw [r.fors_length]; exact hc), Option.getD_some]

theorem forsMem_uniform : ∀ x ∈ r.sig.fors.map openingMem, x.length = 220 := by
  intro x hx
  rw [List.mem_map] at hx
  obtain ⟨o, ho, rfl⟩ := hx
  obtain ⟨c, hc, rfl⟩ := List.getElem_of_mem ho
  have hc17 : c < 17 := by rw [← r.fors_length]; exact hc
  have := r.length_openingMem_of_lt hc17
  unfold openingOf at this
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc, Option.getD_some] at this
  exact this

/-- **Tree `c`'s secret in the frame.** -/
theorem secret_mem {m : MachineData} (h : r.Inputs m) {c : Nat} (hc : c < 17) :
    BytesAt m.dmem (r.off (732 + 220 * c + 200)) (r.openingOf c).secret := by
  have h1 := bytesAt_slice' h.2.1 (220 * c + 200) 20
  have hi : c < (r.sig.fors.map openingMem).length := by
    rw [List.length_map, r.fors_length]; exact hc
  have hd := drop_take_flatten' (r.sig.fors.map openingMem) r.forsMem_uniform hi (k := 200) (m := 20)
    (by omega)
  rw [r.forsMem_getElem hc] at hd
  have e : r.forsMem = (r.sig.fors.map openingMem).flatten := rfl
  rw [e, hd] at h1
  have hl : (r.openingOf c).path.flatten.length = 200 := by
    rw [length_flatten_uniform' (n := 20) _ (by
      intro x hx
      obtain ⟨z, hz, rfl⟩ := List.getElem_of_mem hx
      have hz' : z < 10 := by rw [← r.length_path hc]; exact hz
      have := r.length_pathNode hc hz'
      unfold pathNode at this
      rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hz, Option.getD_some] at this),
      r.length_path hc]
  unfold openingMem at h1
  rw [List.drop_left' hl, List.take_of_length_le (by rw [r.length_secret hc])] at h1
  rw [show 732 + 220 * c + 200 = 732 + (220 * c + 200) by omega]
  exact h1

/-- **Tree `c`'s path node `z` in the frame.** -/
theorem pathNode_mem {m : MachineData} (h : r.Inputs m) {c z : Nat} (hc : c < 17) (hz : z < 10) :
    BytesAt m.dmem (r.off (732 + 220 * c + 20 * z)) (r.pathNode c z) := by
  have h1 := bytesAt_slice' h.2.1 (220 * c + 20 * z) 20
  have hi : c < (r.sig.fors.map openingMem).length := by
    rw [List.length_map, r.fors_length]; exact hc
  have hd := drop_take_flatten' (r.sig.fors.map openingMem) r.forsMem_uniform hi (k := 20 * z)
    (m := 20) (by omega)
  rw [r.forsMem_getElem hc] at hd
  have e : r.forsMem = (r.sig.fors.map openingMem).flatten := rfl
  rw [e, hd] at h1
  have hu : ∀ x ∈ (r.openingOf c).path, x.length = 20 := by
    intro x hx
    obtain ⟨z', hz', rfl⟩ := List.getElem_of_mem hx
    have hz'' : z' < 10 := by rw [← r.length_path hc]; exact hz'
    have := r.length_pathNode hc hz''
    unfold pathNode at this
    rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hz', Option.getD_some] at this
  have hlen : (r.openingOf c).path.length = 10 := r.length_path hc
  unfold openingMem at h1
  rw [drop_take_append_left' _ _ (by
    rw [length_flatten_uniform' (n := 20) _ hu, hlen]; omega)] at h1
  have hd2 := drop_take_flatten' (r.openingOf c).path hu (by rw [hlen]; exact hz) (k := 0) (m := 20)
    (by omega)
  rw [Nat.add_zero, List.drop_zero] at hd2
  have h2 : ((r.openingOf c).path.flatten.drop (20 * z)).take 20 = r.pathNode c z := by
    rw [hd2]
    unfold pathNode
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hlen]; exact hz),
      Option.getD_some]
    exact List.take_of_length_le (by rw [hu _ (List.getElem_mem _)])
  rw [h2] at h1
  rw [show 732 + 220 * c + 20 * z = 732 + (220 * c + 20 * z) by omega]
  exact h1

end Run

end

end NativeRustcArm.SphincsVerifyProof
