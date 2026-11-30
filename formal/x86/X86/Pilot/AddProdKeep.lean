module

public import X86.Pilot.AddProdAt

/-!
# `constraints::Form::add_product`: what `add_term` keeps

`AT`: `add_term`'s postcondition over the tail's memory (`at_of`). `keepQ`: a byte that was data memory outside the
terms' header and old block, the registry and the stack keeps its value; `blkKeep`, `gvKeep`: the groups' block but the
acted-on terms' header, and the groups' header.
-/

namespace X86.Pilot.AddProd

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit

@[expose] public section

theorem addTerm_pos {c lo hi : BitVec 64} : ∀ xs : List (List (BitVec 64)), 0 < (AddTerm.addTerm c lo hi xs).length
  | [] => by simp [AddTerm.addTerm]
  | x :: xs => by unfold AddTerm.addTerm; split <;> simp

theorem inRange_zero {p q : BitVec 64} : ¬InRange p 0 q := by
  unfold InRange; omega

theorem addrIn' {b : BitVec 64} {n i : Nat} (hnw : NoWrap b n) (hi : i < n) : InRange b n (b + BitVec.ofNat 64 i) := by
  unfold NoWrap at hnw
  rw [inRange_iff hnw, toNat_add_ofNat _ _ (by omega)]
  omega

variable [AllocModel]

/-- A byte that was data memory outside the old block is not in the new one. -/
theorem rel_not_new {d d' : DataMem} {p0 p : BitVec 64} {n0 n : Nat} (h : Realloc d d' p0 n0 p n) {q : BitVec 64}
    (hq : (d.get? q).isSome) (hq0 : ¬InRange p0 n0 q) : ¬InRange p n q := by
  intro hin
  have e : p + BitVec.ofNat 64 (q - p).toNat = q := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
  have := h.1 _ hin (by rw [e]; exact hq0)
  rw [e] at this
  rw [this] at hq
  exact absurd hq (by decide)

/-- `add_term`'s postcondition over the tail's memory. -/
structure AT (m : MachineData) (d0 : DataMem) (d1 m' : MachineData) : Prop where
  vec : VecAt m'.dmem (linV d0 m) 24
  xs : elems m'.dmem (ptrAt m'.dmem (linV d0 m)) 3 (lenAt m'.dmem (linV d0 m)) =
    AddTerm.addTerm (mxOf m) (loOf m) (hiOf m) (elems d0 (ptrAt d0 (linV d0 m)) 3 (lenAt d0 (linV d0 m)))
  rel : Realloc d0 m'.dmem (ptrAt d0 (linV d0 m)) (blkAt d0 (linV d0 m) 24) (ptrAt m'.dmem (linV d0 m))
    (capAt m'.dmem (linV d0 m) * 24)
  fr : SameOutside d0 m'.dmem (fun q => InRange (linV d0 m) 24 q ∨
    InRange (ptrAt d0 (linV d0 m)) (blkAt d0 (linV d0 m) 24) q ∨
    InRange (ptrAt m'.dmem (linV d0 m)) (capAt m'.dmem (linV d0 m) * 24) q ∨ InRange base size q ∨
    InRange (W 296 m + BitVec.ofNat 64 32) (stack + 264) q)
  so : SavedOut d1 m' (InRange (ptrAt d0 (linV d0 m)) (blkAt d0 (linV d0 m) 24))

theorem at_of {m : MachineData} (hpre : Pre m) {d0 : DataMem} {d1 m' : MachineData} (hT : TailAt m d0 d1)
    (hq : AddTerm.Post d1 m') : AT m d0 d1 m' := by
  obtain ⟨A1, A2, A3, A4, A5⟩ := hq
  have hv : AddTerm.vOf d1 = linV d0 m := hT.rdi
  unfold AddTerm.xsOf AddTerm.ptrM AddTerm.lenM AddTerm.cOf AddTerm.loOf AddTerm.hiOf at A2
  unfold AddTerm.ptrM AddTerm.blkM at A3 A5
  unfold AddTerm.Fr AddTerm.ptrM AddTerm.blkM at A4
  rw [hv] at A1 A2 A3 A4 A5
  rw [hT.dmem, hT.rsi, hT.rdx, hT.rcx] at A2
  rw [hT.dmem] at A3 A4 A5
  rw [w264 hpre hT.rsp] at A4
  exact ⟨A1, A2, A3, A4, A5⟩

/-- **A byte `add_term` keeps**: data memory, outside the terms' header and old block, the registry, the stack. -/
theorem keepQ {m : MachineData} {d0 : DataMem} {d1 m' : MachineData} (hA : AT m d0 d1 m') {q : BitVec 64}
    (hq : (d0.get? q).isSome) (h1 : ¬InRange (linV d0 m) 24 q)
    (h2 : ¬InRange (ptrAt d0 (linV d0 m)) (blkAt d0 (linV d0 m) 24) q) (h3 : ¬InRange base size q)
    (h4 : ¬InRange (W 296 m + BitVec.ofNat 64 32) (stack + 264) q) : m'.dmem.get? q = d0.get? q :=
  hA.fr q fun h => by
    rcases h with h | h | h | h | h
    · exact h1 h
    · exact h2 h
    · exact rel_not_new hA.rel hq h2 h
    · exact h3 h
    · exact h4 h

/-- The terms' old block misses a range apart from it. -/
theorem lold_out {m : MachineData} {d0 : DataMem} (hM : Mid m d0) {a : BitVec 64} {n : Nat}
    (h : capAt d0 (linV d0 m) ≠ 0 → Apart (ptrAt d0 (linV d0 m)) (capAt d0 (linV d0 m) * 24) a n) {q : BitVec 64}
    (hq : InRange a n q) (hn : NoWrap a n) : ¬InRange (ptrAt d0 (linV d0 m)) (blkAt d0 (linV d0 m) 24) q := by
  unfold blkAt
  split
  · exact inRange_zero
  · next hc =>
    obtain ⟨-, -, -, o4, -, -⟩ := hM.lvec.own hc
    have hA := h hc
    unfold InRange at *
    unfold Apart at hA
    unfold NoWrap at hn o4
    rw [BitVec.toNat_sub] at hq ⊢
    have := q.isLt
    omega

/-- **The groups' block** but the acted-on terms' header, kept. -/
theorem blkKeep {m : MachineData} (hpre : Pre m) {d0 : DataMem} {d1 m' : MachineData} (hM : Mid m d0)
    (hA : AT m d0 d1 m') {j : Nat} (hj : j < capAt d0 (gv m) * 32)
    (hout : j < 32 * gOf m + 8 ∨ 32 * gOf m + 32 ≤ j) :
    m'.dmem.get? (ptrAt d0 (gv m) + BitVec.ofNat 64 j) = d0.get? (ptrAt d0 (gv m) + BitVec.ofNat 64 j) := by
  obtain ⟨hc, hgc, hgl, pn, ln, pM, -, -, pG, pV, pW⟩ := tg hM
  obtain ⟨hB, hW, h0, w0⟩ := nats hpre.stk
  have e : (ptrAt d0 (gv m) + BitVec.ofNat 64 j).toNat = (ptrAt d0 (gv m)).toNat + j := toNat_add_ofNat _ _ (by omega)
  have hnw : NoWrap (ptrAt d0 (gv m)) (capAt d0 (gv m) * 32) := by unfold NoWrap; omega_only [pn]
  refine keepQ hA (pM j hj) ?_ (lold_out hM hM.lbB (addrIn' hnw hj) hnw)
    ?_ ?_
  · rw [inRange_iff (by omega_only [ln, hgc, pn]), e, ln]; omega_only [hout]
  · rw [inRange_iff base_nw, e]; omega_only [pG, hj]
  · rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega_only [w0])]; omega_only [w0]), e,
      toNat_add_ofNat _ _ (by omega_only [w0])]
    omega_only [pW, hj]

/-- **The groups' header**, kept. -/
theorem gvKeep {m : MachineData} (hpre : Pre m) {d0 : DataMem} {d1 m' : MachineData} (hM : Mid m d0)
    (hA : AT m d0 d1 m') {j : Nat} (hj : j < 24) :
    m'.dmem.get? (gv m + BitVec.ofNat 64 j) = d0.get? (gv m + BitVec.ofNat 64 j) := by
  obtain ⟨hc, hgc, hgl, pn, ln, pM, -, -, pG, pV, pW⟩ := tg hM
  obtain ⟨hB, hW, h0, w0⟩ := nats hpre.stk
  have vN := hpre.vN
  have vG := hpre.vG
  have vW := hpre.vW
  unfold NoWrap at vN
  unfold Apart at vG vW
  have e : (gv m + BitVec.ofNat 64 j).toNat = (gv m).toNat + j := toNat_add_ofNat _ _ (by omega)
  have hvM : Mapped d0 (gv m) 24 := AddTerm.keepM hM.ko hpre.vM (oldV hpre)
  refine keepQ hA (hvM j hj) ?_ (lold_out hM hM.lbV (addrIn' hpre.vN hj) hpre.vN) ?_ ?_
  · rw [inRange_iff (by omega_only [ln, hgc, pn]), e, ln]; omega_only [pV, hj, hgc]
  · rw [inRange_iff base_nw, e]; omega_only [vG, hj]
  · rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega_only [w0])]; omega_only [w0]), e,
      toNat_add_ofNat _ _ (by omega_only [w0])]
    omega_only [vW, hj]

end

end X86.Pilot.AddProd
