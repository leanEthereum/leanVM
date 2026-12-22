module

public import Bridge.Elf.Arm.Spec.Mem
public import NativeRustcVm.Transcript.Frame
public import NativeRustcVm.Transcript.Merkle
public import NativeRustcVm.Tables.Same

/-!
# A `Rows` moved

`final_level` and `next_level` copy the `Rows` `query_openings` returned (six words) before
handing it to `each_row`: the copy represents the same rows where the proof area and the
positions' bytes stayed the same (`rowsAt_move`).
-/

namespace NativeRustcVmArm.Whir.Levels

open NativeVm.Model NativeRustcVm NativeRustcVm.Layout NativeRustcVm.Transcript

public section

/-- Bytes copied: what `memcpy` leaves at `dst` holds what was at `src`. -/
theorem copy_bytes {d d' : Mem 64} {src dst : BitVec 64} {n o : Nat} {bs : List UInt8}
    (hc : NativeRustcVm.BytesAt d' dst (NativeRustcArm.bytesOf d src n))
    (hb : NativeRustcVm.BytesAt d (src + BitVec.ofNat 64 o) bs) (hl : o + bs.length ≤ n) :
    NativeRustcVm.BytesAt d' (dst + BitVec.ofNat 64 o) bs := by
  intro i hi
  have := hc (o + i) (by simp [NativeRustcArm.bytesOf]; omega)
  rw [NativeRustcVm.addr_add_add, this]
  simp only [NativeRustcArm.bytesOf, List.getElem_map, List.getElem_range]
  rw [← NativeRustcVm.addr_add_add, hb i hi]
  rfl

/-- The bytes of a slice in the area `a` stay where the area's bytes do. -/
theorem bytesAt_area {d d' : Mem 64} {a : Region} {p : BitVec 64} {bs : List UInt8}
    (h : BytesAt d p bs) (hin : InArea a p bs.length) (ha : Same d d' a.addr a.size) :
    BytesAt d' p bs := by
  intro i hi
  have ⟨h1, h2⟩ := hin (by omega)
  have e : p + BitVec.ofNat 64 i = a.addr + BitVec.ofNat 64 (p.toNat - a.addr.toNat + i) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    have := p.isLt; have := a.addr.isLt
    rw [Nat.add_mod_mod, Nat.add_mod_mod]
    congr 1
    omega
  rw [e, ha _ (by omega), ← e]
  exact h i hi

/-- **The rows moved**: their six words copied to `r'`, the proof area and the positions' bytes
the same. -/
theorem rowsAt_move {d d' : Mem 64} {r r' m : BitVec 64} {a : Region} {rows : RowsW}
    (h : RowsAt d r a m rows)
    (hw : ∀ i < 6, ∀ u : UInt64, WordAt d (off r (8 * i)) u → WordAt d' (off r' (8 * i)) u)
    (ha : Same d d' a.addr a.size) (hm : Same d d' m (8 * queryCap)) : RowsAt d' r' a m rows := by
  obtain ⟨⟨p, hp0, hp, hl, hb, hin⟩, h16, h24, ⟨hle, hps⟩, h32, h40, hwl, hbl⟩ := h
  have w0 : ∀ u : UInt64, WordAt d r u → WordAt d' r' u := fun u hu ↦ by
    have := hw 0 (by omega) u (by rw [show 8 * 0 = 0 from rfl, off_zero]; exact hu)
    rwa [show 8 * 0 = 0 from rfl, off_zero] at this
  exact ⟨⟨p, hp0, w0 _ hp, hw 1 (by omega) _ hl, bytesAt_area hb hin ha, hin⟩,
    hw 2 (by omega) _ h16, hw 3 (by omega) _ h24,
    ⟨hle, Tables.WordsAt.of_same hps hm (by omega)⟩, hw 4 (by omega) _ h32,
    hw 5 (by omega) _ h40, hwl, hbl⟩

end

end NativeRustcVmArm.Whir.Levels
