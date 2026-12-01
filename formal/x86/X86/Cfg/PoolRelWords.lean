module

public import X86.Cfg.PoolRelSiteKit
public import X86.Sym.Lemmas
public import X86.Sym.Bytes

/-!
# The pool's words across a store

A store to a pool word: read back (`loadInt_store32`, `loadInt_store64`), the other words kept (`wordIs_store`, the
words' bytes apart, `poolA_apart`), the domain kept (`dom_store`), the bytes changed the pool's (`poolB_store`).
`countP_set_on`, `countP_set_off`: a worker entering or leaving a count (`sleeping`).
-/

namespace X86.Conc.Rel

open Std X86.End X86.Conc.Pool X86.Conc.SitesW X86.Sym

@[expose] public section

/-- The 4 bytes a store of `y` writes, read back. -/
theorem loadInt_store32 (d : DataMem) (a : BitVec 64) (y : BitVec 32) :
    Mem.loadInt (Mem.storeInt d a 4 y.toInt) a 4 = some (y.toNat : Int) := by
  have hx : (y.setWidth 64).setWidth (8 * 4) = y := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth]
    have := y.isLt
    omega
  have h : ∀ i < 4, (Mem.storeInt d a 4 y.toInt).get? (a + BitVec.ofNat 64 i) =
      some (byteOf (y.setWidth 64) (0 + i)) := by
    intro i hi
    rw [get?_storeInt _ _ _ _ _ (by decide), BitVec.add_comm a, BitVec.add_sub_cancel,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.zero_add]
    simp only [hi, ↓reduceIte]
    have := toBytes_setWidth (y.setWidth 64) 4 i hi
    rwa [hx] at this
  rw [loadInt_of_get? _ _ 4 _ h, ofBytes_byteOf]
  congr 2
  simp only [Nat.mul_zero, Nat.pow_zero, Nat.div_one, BitVec.toNat_setWidth]
  have := y.isLt
  omega

/-- The 8 bytes a store of `x` writes, read back. -/
theorem loadInt_store64 (d : DataMem) (a x : BitVec 64) :
    Mem.loadInt (Mem.storeInt d a 8 x.toInt) a 8 = some (x.toNat : Int) := by
  have h : ∀ i < 8, (Mem.storeInt d a 8 x.toInt).get? (a + BitVec.ofNat 64 i) = some (byteOf x (0 + i)) := by
    intro i hi
    rw [get?_storeInt _ _ _ _ _ (by decide), BitVec.add_comm a, BitVec.add_sub_cancel,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.zero_add]
    simp only [hi, ↓reduceIte]
    have := toBytes_setWidth x 8 i hi
    rwa [show x.setWidth (8 * 8) = x from BitVec.setWidth_eq x] at this
  rw [loadInt_of_get? _ _ 8 _ h, ofBytes_byteOf]
  congr 2
  simp only [Nat.mul_zero, Nat.pow_zero, Nat.div_one]
  exact Nat.mod_eq_of_lt x.isLt

theorem inRange_apart {P q : BitVec 64} {o1 n1 o2 n2 : Nat} (h : o1 + n1 ≤ o2 ∨ o2 + n2 ≤ o1) (h1 : o1 + n1 ≤ 65)
    (h2 : o2 + n2 ≤ 65) (hq : InRange (P + BitVec.ofNat 64 o2) n2 q) : ¬ InRange (P + BitVec.ofNat 64 o1) n1 q := by
  unfold InRange at *
  intro hq1
  have e : q - (P + BitVec.ofNat 64 o1) = (q - (P + BitVec.ofNat 64 o2)) + BitVec.ofNat 64 o2 - BitVec.ofNat 64 o1 := by
    bv_omega
  rw [e] at hq1
  have ho1 : (BitVec.ofNat 64 o1).toNat = o1 := by rw [BitVec.toNat_ofNat]; omega
  have ho2 : (BitVec.ofNat 64 o2).toNat = o2 := by rw [BitVec.toNat_ofNat]; omega
  rw [BitVec.toNat_sub, BitVec.toNat_add, ho1, ho2, Nat.mod_eq_of_lt (a := _ + o2) (by omega)] at hq1
  omega

variable [Host]

theorem poolA_eq (off : Int64) : poolA off = (Labels.label poolL).toBitVec + BitVec.ofNat 64 off.toBitVec.toNat := by
  unfold poolA
  rw [Int64.toBitVec_add, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- Two pool words' bytes are apart. -/
theorem poolA_apart {o1 o2 : Int64} {n1 n2 : Nat}
    (h : o1.toBitVec.toNat + n1 ≤ o2.toBitVec.toNat ∨ o2.toBitVec.toNat + n2 ≤ o1.toBitVec.toNat)
    (h1 : o1.toBitVec.toNat + n1 ≤ 65) (h2 : o2.toBitVec.toNat + n2 ≤ 65) {q : BitVec 64}
    (hq : InRange (poolA o2) n2 q) : ¬ InRange (poolA o1) n1 q := by
  rw [poolA_eq] at hq ⊢
  exact inRange_apart h h1 h2 hq

/-- **A store to a pool word keeps another.** -/
theorem wordIs_store {m : DataMem} {o1 o2 : Int64} {n1 n2 v : Nat} {x : Int} (hn1 : n1 ≤ 8) (hn2 : n2 ≤ 8)
    (h : o1.toBitVec.toNat + n1 ≤ o2.toBitVec.toNat ∨ o2.toBitVec.toNat + n2 ≤ o1.toBitVec.toNat)
    (h1 : o1.toBitVec.toNat + n1 ≤ 65) (h2 : o2.toBitVec.toNat + n2 ≤ 65) (hw : wordIs m o1 n1 v) :
    wordIs (Mem.storeInt m (poolA o2) n2 x) o1 n1 v :=
  wordIs_congr hn1 (fun _ hq ↦ Classical.byContradiction fun hne ↦
    poolA_apart h h1 h2 (storeInt_ne hn2 hne) hq) hw

/-- `NUM_THREADS` is kept by a store to a pool word (its bytes `ro`, the pool's `shared`). -/
theorem num_store {m : DataMem} {o : Int64} {n v : Nat} {x : Int} {g : Ghost} (hn : n ≤ 8)
    (hpool : ∀ p, poolB p → g.own p = .shared) (hnum : ∀ p, InRange numThreadsAddr 8 p → g.own p = .ro)
    (ho : o.toBitVec.toNat + n ≤ 65) (hw : Mem.loadInt m numThreadsAddr 8 = some v) :
    Mem.loadInt (Mem.storeInt m (poolA o) n x) numThreadsAddr 8 = some v := by
  rw [loadInt_agree (by decide) fun q hq ↦ Classical.byContradiction fun hne ↦ by
    have := hpool q (poolB_of (storeInt_ne hn hne) ho)
    rw [hnum q hq] at this
    cases this]
  exact hw

/-- The bytes a store to a pool word changes are the pool's. -/
theorem poolB_store {m : DataMem} {o : Int64} {n : Nat} {x : Int} (hn : n ≤ 8) (ho : o.toBitVec.toNat + n ≤ 65)
    {p : BitVec 64} (h : (Mem.storeInt m (poolA o) n x)[p]? ≠ m[p]?) : poolB p :=
  poolB_of (storeInt_ne hn h) ho

omit [Host] in
/-- A store over mapped bytes keeps the domain. -/
theorem dom_store {m : DataMem} {a : BitVec 64} {n : Nat} {x i : Int} (hl : Mem.loadInt m a n = some i)
    (p : BitVec 64) : ((Mem.storeInt m a n x).get? p).isSome = (m.get? p).isSome := by
  have := mem_storeInt_iff x hl p
  rw [ExtHashMap.get?_eq_getElem?, ExtHashMap.get?_eq_getElem?]
  rw [ExtHashMap.mem_iff_isSome_getElem?, ExtHashMap.mem_iff_isSome_getElem?] at this
  exact Bool.eq_iff_iff.mpr this

omit [Host] in
/-- A worker entering a count. -/
theorem countP_set_on {l : List Wk} {k : Nat} {w w' : Wk} (hw : l[k]? = some w) {p : Wk → Bool}
    (h0 : p w = false) (h1 : p w' = true) : (l.set k w').countP p = l.countP p + 1 := by
  obtain ⟨e1, e2, -⟩ := set_decomp hw w'
  rw [e2]
  conv => rhs; rw [e1]
  simp [List.countP_append, h0, h1]
  omega

omit [Host] in
/-- A worker leaving a count. -/
theorem countP_set_off {l : List Wk} {k : Nat} {w w' : Wk} (hw : l[k]? = some w) {p : Wk → Bool}
    (h0 : p w = true) (h1 : p w' = false) : (l.set k w').countP p + 1 = l.countP p := by
  obtain ⟨e1, e2, -⟩ := set_decomp hw w'
  rw [e2]
  conv => rhs; rw [e1]
  simp [List.countP_append, h0, h1]
  omega

omit [Host] in
theorem moveG_none_own (g : Ghost) (i : Nat) (o : Owner) : (moveG g i (fun _ ↦ False) o).own = g.own := by
  funext p
  exact moveG_own_not (fun h ↦ h)

end

end X86.Conc.Rel
