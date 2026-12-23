module

public import ProverAsm.Bus.X64.Products.Slots.Contract
public import ProverAsm.Bus.X64.Products.Slots.Tramp.Frame

/-!
# Tasks that write their outputs

`fold_and_message_scalar`'s and `vertical::fold`'s tasks write bytes that do not depend on memory:
`putAll a bs l` writes `bs j` at `a j` for the `j` of `l`, in order. Such a task's effect is local to
its regions (`outLocal_putAll`); where the regions are apart, a byte of region `j` is `bs j`'s
(`putAll_get`), so memory holding those bytes is the task's effect there (`putAll_post`).
`inRange_of_off`: a region at an offset of a larger one, not wrapping around, is inside it.
-/

namespace ProverAsm.Bus.X64.Products

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64

@[expose] public section

/-- `bs j` written at `a j`, for the `j` of `l` in order. -/
def putAll {ι : Type} (a : ι → BitVec 64) (bs : ι → List UInt8) (l : List ι) (d : DataMem) : DataMem :=
  l.foldl (fun d j ↦ putBytes d (a j) (bs j)) d

/-- The regions `putAll` writes. -/
def putRegs {ι : Type} (a : ι → BitVec 64) (bs : ι → List UInt8) (l : List ι) : List (BitVec 64 × Nat) :=
  l.map fun j ↦ (a j, (bs j).length)

end

public section

section
variable {ι : Type} {a : ι → BitVec 64} {bs : ι → List UInt8}

theorem putAll_cons (j : ι) (l : List ι) (d : DataMem) :
    putAll a bs (j :: l) d = putAll a bs l (putBytes d (a j) (bs j)) := rfl

theorem mem_putRegs {l : List ι} {p : BitVec 64} :
    InRegions (putRegs a bs l) p ↔ ∃ j ∈ l, InRange (a j) (bs j).length p := by
  simp [InRegions, putRegs]

theorem putBytes_same {d : DataMem} {x p : BitVec 64} {b : List UInt8} (hb : b.length ≤ 2 ^ 64)
    (hp : ¬ InRange x b.length p) : (putBytes d x b).get? p = d.get? p := by
  rw [get?_putBytes _ _ _ _ hb]
  split
  · exact absurd ‹_› hp
  · rfl

theorem putBytes_in {d : DataMem} {x p : BitVec 64} {b : List UInt8} (hb : b.length ≤ 2 ^ 64)
    (hp : InRange x b.length p) : (putBytes d x b).get? p = some (b.getD (p - x).toNat 0) := by
  rw [get?_putBytes _ _ _ _ hb]
  split
  · rfl
  · exact absurd hp ‹_›

theorem putAll_same (hb : ∀ j, (bs j).length ≤ 2 ^ 64) {p : BitVec 64} :
    ∀ (l : List ι) (d : DataMem), (∀ j ∈ l, ¬ InRange (a j) (bs j).length p) →
      (putAll a bs l d).get? p = d.get? p
  | [], _, _ => rfl
  | j :: l, d, h => by
    rw [putAll_cons, putAll_same hb l _ fun j' hj' ↦ h j' (List.mem_cons_of_mem _ hj'),
      putBytes_same (hb j) (h j List.mem_cons_self)]

theorem putAll_agree (hb : ∀ j, (bs j).length ≤ 2 ^ 64) {p : BitVec 64} :
    ∀ (l : List ι) (d d' : DataMem), (d.get? p = d'.get? p ∨ ∃ j ∈ l, InRange (a j) (bs j).length p) →
      (putAll a bs l d).get? p = (putAll a bs l d').get? p
  | [], _, _, h => h.elim id fun ⟨_, hj, _⟩ ↦ absurd hj List.not_mem_nil
  | j :: l, d, d', h => by
    rw [putAll_cons, putAll_cons]
    refine putAll_agree hb l _ _ ?_
    by_cases hj : InRange (a j) (bs j).length p
    · exact .inl (by rw [putBytes_in (hb j) hj, putBytes_in (hb j) hj])
    · rcases h with h | ⟨j', hj', hin⟩
      · exact .inl (by rw [putBytes_same (hb j) hj, putBytes_same (hb j) hj, h])
      · rcases List.mem_cons.mp hj' with rfl | hj'
        · exact absurd hin hj
        · exact .inr ⟨j', hj', hin⟩

theorem putAll_kept : ∀ (l : List ι) (d : DataMem), Kept d (putAll a bs l d)
  | [], _ => fun _ h ↦ h
  | j :: l, d => fun p h ↦ putAll_kept l _ p (kept_putBytes d (a j) (bs j) p h)

/-- **A byte of region `j`** of writes whose regions are apart is `bs j`'s. -/
theorem putAll_get (hb : ∀ j, (bs j).length ≤ 2 ^ 64) {p : BitVec 64} :
    ∀ (l : List ι) (d : DataMem),
      l.Pairwise (fun j j' ↦ ∀ q, InRange (a j) (bs j).length q → ¬ InRange (a j') (bs j').length q) →
      ∀ j ∈ l, InRange (a j) (bs j).length p →
        (putAll a bs l d).get? p = some ((bs j).getD (p - a j).toNat 0)
  | [], _, _, _, hj, _ => absurd hj List.not_mem_nil
  | j0 :: l, d, hpw, j, hj, hin => by
    rw [putAll_cons]
    rcases List.mem_cons.mp hj with rfl | hj'
    · rw [putAll_same hb l _ fun j' hj' ↦ (List.pairwise_cons.mp hpw).1 j' hj' p hin, putBytes_in (hb _) hin]
    · exact putAll_get hb l _ (List.pairwise_cons.mp hpw).2 j hj' hin

/-- **The tasks' writes are local** to their regions. -/
theorem outLocal_putAll (hb : ∀ j, (bs j).length ≤ 2 ^ 64) (L : Nat → List ι) :
    OutLocal (fun i ↦ putAll a bs (L i)) fun i p ↦ InRegions (putRegs a bs (L i)) p where
  same _ d _ hp := putAll_same hb _ d fun j hj hin ↦ hp (mem_putRegs.mpr ⟨j, hj, hin⟩)
  fixed _ d d' _ hp := putAll_agree hb _ d d' (.inr (mem_putRegs.mp hp))
  kept _ d := putAll_kept _ d

/-- **Memory holding the bytes is the writes' effect there**, the regions apart. -/
theorem putAll_post (hb : ∀ j, (bs j).length ≤ 2 ^ 64) {l : List ι}
    (hpw : l.Pairwise (fun j j' ↦ ∀ q, InRange (a j) (bs j).length q → ¬ InRange (a j') (bs j').length q))
    {d d' : DataMem} (hd' : ∀ j ∈ l, BytesAt d' (a j) (bs j)) {p : BitVec 64}
    (hp : InRegions (putRegs a bs l) p) : d'.get? p = (putAll a bs l d).get? p := by
  obtain ⟨j, hj, hin⟩ := mem_putRegs.mp hp
  rw [putAll_get hb l d hpw j hj hin]
  have ht : (p - a j).toNat < (bs j).length := hin
  have := hd' j hj _ ht
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at this
  rw [this, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht, Option.getD_some]

end

/-- `OutLocal` of the same writes, their bytes described otherwise. -/
theorem OutLocal.congr {out : Nat → DataMem → DataMem} {W W' : Nat → BitVec 64 → Prop}
    (h : OutLocal out W) (he : ∀ i p, W i p ↔ W' i p) : OutLocal out W' where
  same i d p hp := h.same i d p fun h' ↦ hp ((he i p).mp h')
  fixed i d d' p hp := h.fixed i d d' p ((he i p).mpr hp)
  kept := h.kept

/-- The regions of `putAll`, their sizes `n`. -/
theorem putRegs_eq {ι : Type} {a : ι → BitVec 64} {bs : ι → List UInt8} {n : ι → Nat}
    (hn : ∀ j, (bs j).length = n j) (l : List ι) :
    putRegs a bs l = l.map fun j ↦ (a j, n j) := by
  simp only [putRegs, hn]

/-- A region at offset `o` of a larger one, not wrapping around, is inside it. -/
theorem inRange_of_off {a p : BitVec 64} {o n N : Nat} (hnw : a.toNat + N ≤ 2 ^ 64) (h : o + n ≤ N)
    (hp : InRange (off a o) n p) : InRange a N p := by
  have hn : 0 < n := by unfold InRange at hp; omega
  have ho : (off a o).toNat = a.toNat + o := Sym.toNat_add_ofNat _ _ (by omega)
  rw [Sym.inRange_iff (by omega)]
  rw [Sym.inRange_iff (by omega), ho] at hp
  omega

/-- Two regions at offsets of one, not wrapping around, apart as numbers, are `Apart`. -/
theorem apart_off_num {a : BitVec 64} {o o' n n' N : Nat} (hnw : a.toNat + N ≤ 2 ^ 64) (h : o + n ≤ N)
    (h' : o' + n' ≤ N) (hn : 0 < n) (hn' : 0 < n') (hap : o + n ≤ o' ∨ o' + n' ≤ o) :
    Apart (off a o) n (off a o') n' := by
  have ho : (off a o).toNat = a.toNat + o := Sym.toNat_add_ofNat _ _ (by omega)
  have ho' : (off a o').toNat = a.toNat + o' := Sym.toNat_add_ofNat _ _ (by omega)
  unfold Apart
  omega

/-- Two regions at offsets of one, not wrapping around, apart as numbers, are apart. -/
theorem apart_off {a : BitVec 64} {o o' n n' N : Nat} (hnw : a.toNat + N ≤ 2 ^ 64) (h : o + n ≤ N)
    (h' : o' + n' ≤ N) (hap : o + n ≤ o' ∨ o' + n' ≤ o) {q : BitVec 64} (hq : InRange (off a o) n q) :
    ¬ InRange (off a o') n' q := fun hq' ↦ by
  have hn : 0 < n := by unfold InRange at hq; omega
  have hn' : 0 < n' := by unfold InRange at hq'; omega
  have ho : (off a o).toNat = a.toNat + o := Sym.toNat_add_ofNat _ _ (by omega)
  have ho' : (off a o').toNat = a.toNat + o' := Sym.toNat_add_ofNat _ _ (by omega)
  rw [Sym.inRange_iff (by omega), ho] at hq
  rw [Sym.inRange_iff (by omega), ho'] at hq'
  omega

end

end ProverAsm.Bus.X64.Products
