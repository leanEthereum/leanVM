module

public import Kraken.Mem

/-!
# Concrete data memories for the linked-ELF witnesses

`storeBytes d base bs` writes the bytes `bs` from `base` into the data memory `d`. `HoldsAt d a bs`
says that the bytes from `a` are `bs`; it unfolds to the `BytesAt` of both architectures. The
witnesses in `SphincsAsm.Witness.X64` and `SphincsAsm.Witness.Arm` build their entry memories with
`storeBytes` and read them back with `holdsAt_storeBytes` and `holdsAt_storeBytes_other`.
-/

@[expose] public section

namespace SphincsAsm.Witness

/-- Write the bytes `bs` from `base` into `d`. -/
def storeBytes (d : _root_.Mem 64) (base : BitVec 64) (bs : List UInt8) : _root_.Mem 64 :=
  (bs.zipIdx).foldl (fun m (b, i) => m.insert (base + BitVec.ofNat 64 i) b) d

/-- The bytes of `d` from `a` are `bs` (the `BytesAt` of both architectures). -/
def HoldsAt (d : _root_.Mem 64) (a : BitVec 64) (bs : List UInt8) : Prop :=
  ∀ i (h : i < bs.length), d.get? (a + BitVec.ofNat 64 i) = some bs[i]

end SphincsAsm.Witness

end

namespace SphincsAsm.Witness

/-- A fold of inserts at addresses other than `p` leaves `p` unchanged. -/
private theorem get?_foldl_insert_ne (base p : BitVec 64) :
    ∀ (l : List (UInt8 × Nat)) (m : _root_.Mem 64), (∀ x ∈ l, base + BitVec.ofNat 64 x.2 ≠ p) →
      (l.foldl (fun acc (b', i') => acc.insert (base + BitVec.ofNat 64 i') b') m).get? p = m.get? p := by
  intro l
  induction l with
  | nil => intro _ _; rfl
  | cons y ys ih =>
    intro m hy
    simp only [List.foldl_cons]
    rw [ih _ (fun x hx => hy x (List.mem_cons_of_mem _ hx))]
    simp only [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert]
    have hbf : (base + BitVec.ofNat 64 y.2 == p) = false := beq_false_of_ne (hy y List.mem_cons_self)
    simp [hbf]

private theorem get?_storeBytes_inside (d : _root_.Mem 64) (base : BitVec 64) (bs : List UInt8)
    (hno : bs.length ≤ 2 ^ 64) {i : Nat} (hi : i < bs.length) :
    (storeBytes d base bs).get? (base + BitVec.ofNat 64 i) = some bs[i] := by
  -- Each index of `bs` is below `2 ^ 64`, so distinct indices give distinct addresses.
  have hgen : ∀ (l : List (UInt8 × Nat)) (m : _root_.Mem 64),
      (∀ x ∈ l, x.2 < 2 ^ 64) → (l.map Prod.snd).Nodup →
      ∀ (b : UInt8) (k : Nat), (b, k) ∈ l →
        (l.foldl (fun acc (b', i') => acc.insert (base + BitVec.ofNat 64 i') b') m).get?
          (base + BitVec.ofNat 64 k) = some b := by
    intro l
    induction l with
    | nil => intro _ _ _ _ _ hmem; cases hmem
    | cons hd tl ih =>
      intro m hlt hnd b k hmem
      simp only [List.map_cons, List.nodup_cons] at hnd
      rcases List.mem_cons.mp hmem with hEq | htl
      · cases hEq
        have hnot : ∀ x ∈ tl, base + BitVec.ofNat 64 x.2 ≠ base + BitVec.ofNat 64 k := by
          intro x hx heq
          have hbv : BitVec.ofNat 64 x.2 = BitVec.ofNat 64 k := by
            simpa using congrArg (fun z => z - base) heq
          have hxlt := hlt x (List.mem_cons_of_mem _ hx)
          have hklt := hlt (b, k) List.mem_cons_self
          have hnat : x.2 = k := by
            have := congrArg BitVec.toNat hbv
            rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt hxlt, Nat.mod_eq_of_lt hklt] at this
            exact this
          exact hnd.1 (hnat ▸ List.mem_map.mpr ⟨x, hx, rfl⟩)
        simp only [List.foldl_cons]
        rw [get?_foldl_insert_ne base _ tl _ hnot]
        simp [Std.ExtHashMap.get?_eq_getElem?]
      · simp only [List.foldl_cons]
        exact ih _ (fun x hx => hlt x (List.mem_cons_of_mem _ hx)) hnd.2 b k htl
  have hzip_mem : (bs[i], i) ∈ bs.zipIdx := by
    rw [List.mem_iff_getElem]
    exact ⟨i, by simp [hi], by simp⟩
  exact hgen bs.zipIdx d
    (fun x hx => by
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
      simp only [List.length_zipIdx] at hj
      simp only [List.getElem_zipIdx, Nat.zero_add]
      omega)
    (by
      rw [show bs.zipIdx.map Prod.snd = List.range bs.length by
        apply List.ext_getElem (by simp)
        intro j h1 h2; simp]
      exact List.nodup_range)
    bs[i] i hzip_mem

private theorem get?_storeBytes_outside (d : _root_.Mem 64) (base : BitVec 64) (bs : List UInt8)
    (hno : base.toNat + bs.length ≤ 2 ^ 64) {p : BitVec 64}
    (hout : p.toNat < base.toNat ∨ base.toNat + bs.length ≤ p.toNat) :
    (storeBytes d base bs).get? p = d.get? p := by
  refine get?_foldl_insert_ne base p bs.zipIdx d fun x hx heq => ?_
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
  simp only [List.length_zipIdx] at hj
  simp only [List.getElem_zipIdx, Nat.zero_add] at heq
  have hnat := congrArg BitVec.toNat heq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : base.toNat + j < 2 ^ 64)] at hnat
  omega

/-- The bytes just written are there. -/
public theorem holdsAt_storeBytes (d : _root_.Mem 64) (base : BitVec 64) (bs : List UInt8)
    (hno : bs.length ≤ 2 ^ 64) : HoldsAt (storeBytes d base bs) base bs :=
  fun _ hi => get?_storeBytes_inside d base bs hno hi

/-- Writing a range that does not overlap `[a, a + bs.length)` keeps the bytes there. -/
public theorem holdsAt_storeBytes_other {d : _root_.Mem 64} {a base : BitVec 64} {bs bs' : List UInt8}
    (h : HoldsAt d a bs) (hnoA : a.toNat + bs.length ≤ 2 ^ 64)
    (hnoB : base.toNat + bs'.length ≤ 2 ^ 64)
    (hdisj : a.toNat + bs.length ≤ base.toNat ∨ base.toNat + bs'.length ≤ a.toNat) :
    HoldsAt (storeBytes d base bs') a bs := by
  intro i hi
  rw [get?_storeBytes_outside d base bs' hnoB (by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : a.toNat + i < 2 ^ 64)]
    omega)]
  exact h i hi

end SphincsAsm.Witness
