module

public import X86.Auto.FRTask4

/-!
# `fold_reduce` for `find_first`: the tasks' returns in the family

`GrindTask.Post` at a range's return gives each slot its block's first hit (`res2`), the family's item `RdP`
(`rdp_eq`); so `Tasks (FF m) d` from the task's contract (`tasks2`).
-/

namespace X86.Auto.FR

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.DispatchKit X86.Pilot.FoldReduce
open X86.Pilot.KeccakF (rcL rcBytes rcBytes_length tbl lanesAt)

@[expose] public section

section
variable [XHostV] [AllocModel] {D : Nat} {m0 m d m1 : MachineData} {G : BitVec 64} {s e : Nat}

omit [AllocModel] in
theorem pred_eq2 {d : MachineData} {s e : Nat} (hS : Same2 m0 G d s e m1) (i : Nat) :
    GrindTask.predOf m1 i ↔ predE m0 i := by
  rw [predOf_eq, hS.tpl, hS.lanes, hS.lane, hS.w, hS.frm, hS.bits]
  rfl

omit [XHostV] in
theorem lo_toNat2 (h : Nums D m0) (hS : Same2 m0 G d s e m1) {b : Nat} (hb : b < nb m0) :
    (GrindTask.loOf m1 b).toNat = blockAt (nE m0) (nb m0) b := by
  have hn := h.n64
  have hw := h.nw
  have h1 := h.nb128
  have e1 : nE m0 * b < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega)) hw
  unfold GrindTask.loOf
  rw [hS.n, hS.nb]
  exact lo_eq hn (by omega) (by omega) e1

omit [XHostV] in
theorem hi_toNat2 (h : Nums D m0) (hS : Same2 m0 G d s e m1) {b : Nat} (hb : b < nb m0) :
    (GrindTask.hiOf m1 b).toNat = blockAt (nE m0) (nb m0) (b + 1) := by
  have hn := h.n64
  have hw := h.nw
  have h1 := h.nb128
  have e2 : nE m0 * (b + 1) < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega)) hw
  unfold GrindTask.hiOf
  rw [hS.n, hS.nb, one_eq]
  exact lo_eq hn (by omega) (by omega) e2

theorem hit_iff2 (h : Nums D m0) (hS : Same2 m0 G d s e m1) {b i : Nat} (hb : b < nb m0) :
    GrindTask.hitOf m1 b i ↔
      blockAt (nE m0) (nb m0) b ≤ i ∧ i < blockAt (nE m0) (nb m0) (b + 1) ∧ predE m0 i := by
  unfold GrindTask.hitOf
  rw [lo_toNat2 h hS hb, hi_toNat2 h hS hb, pred_eq2 hS]

/-- **A slot from the task's facts.** -/
theorem res2 (h : Nums D m0) (hS : Same2 m0 G d s e m1) {b : Nat} (hb : b < nb m0) {dm : DataMem}
    (h1 : (∃ i, GrindTask.hitOf m1 b i) → word dm (GrindTask.outAt m1 b) = 1)
    (h0 : (¬∃ i, GrindTask.hitOf m1 b i) → word dm (GrindTask.outAt m1 b) = 0)
    (hx : ∀ i, GrindTask.firstOf m1 b i → word dm (GrindTask.outAt m1 b + BitVec.ofNat 64 8) = BitVec.ofNat 64 i) :
    Res m0 G b dm := by
  have ho : GrindTask.outAt m1 b = G + BitVec.ofNat 64 (16 * b) := by
    unfold GrindTask.outAt
    rw [hS.out]
  rw [ho] at h1 h0 hx
  have hit : ∀ i, GrindTask.hitOf m1 b i ↔
      blockAt (nE m0) (nb m0) b ≤ i ∧ i < blockAt (nE m0) (nb m0) (b + 1) ∧ predE m0 i :=
    fun i ↦ hit_iff2 h hS hb
  exact @enc_of (predE m0) (fun _ ↦ Classical.propDecidable _) _ _ _ _
    (fun ⟨j, hj⟩ ↦ h1 ⟨j, (hit j).2 hj⟩) (fun hn ↦ h0 fun ⟨j, hj⟩ ↦ hn ⟨j, (hit j).1 hj⟩)
    fun j ⟨hj, hf⟩ ↦ hx j ⟨(hit j).2 hj, fun j' a b' ↦ by
      rw [pred_eq2 hS]
      exact hf j' (lo_toNat2 h hS hb ▸ a) b'⟩

/-- The family's item is `Res` at the entry. -/
theorem rdp_eq (a : AtD D m0 m d G) (t : Nat) (dd : DataMem) :
    RdP d t dd (G + BitVec.ofNat 64 (16 * t)) = Res m0 G t dd := by
  have hV := a.v
  have hN := nums a.h
  have hc : Chain m0 d.dmem := chain_of a.h fun x hx => a.agE hx
  have e1 : word d.dmem (word d.dmem (dataOf d + BitVec.ofNat 64 24)) = pE m0 := hV.p1
  have e2 : (word d.dmem (word d.dmem (dataOf d + BitVec.ofNat 64 8))).toNat = nE m0 := by
    show (word d.dmem (nPQ d)).toNat = _
    rw [hV.nP, hV.w16, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hN.n64]
  have e3 : (word d.dmem (word d.dmem (dataOf d + BitVec.ofNat 64 16))).toNat = nb m0 := by
    show (word d.dmem (bPQ d)).toNat = _
    rw [hV.bP, hV.w32, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hN.nb128; omega)]
  unfold RdP ItP Res predB
  rw [e1, e2, e3, hc.pred]

theorem out2 (a : AtD D m0 m d G) (hi : TaskIn (FF m) d s e m1) (hs : s < e) (he : e ≤ nb m0) {m1' : MachineData}
    (hq : GrindTask.Post m1 m1') : TaskOut (FF m) d s e m1 m1' := by
  have hS := same2 a hi hs he
  have hN := nums a.h
  have hO := outR2 a hi hs he
  have hb : word d.dmem (dataOf d + BitVec.ofNat 64 32) = G := a.hS.buf
  refine ⟨?_, hq.2.1.mono fun q hq' ↦ ?_, hq.2.2⟩
  · intro t h1 h2
    show RdP d t m1'.dmem (word d.dmem (dataOf d + BitVec.ofNat 64 32) + BitVec.ofNat 64 (16 * t))
    rw [hb, rdp_eq a]
    have ht : GrindTask.sOf m1 ≤ t := by rw [hS.s]; exact h1
    have ht2 : t < GrindTask.eOf m1 := by rw [hS.e]; exact h2
    obtain ⟨p1, p0, px⟩ := hq.1 t ht ht2
    exact res2 hN hS (by omega) p1 p0 px
  · rcases hq' with hq' | hq'
    · rw [hO, hS.e, hS.s] at hq'
      exact .inl (oIn a he hq')
    · exact .inr hq'

/-- **The tasks' contracts** from the grind task's. -/
theorem tasks2 (a : AtD D m0 m d G) (hG : Spec (callOf d) GrindTask.Pre GrindTask.Post) : Tasks (FF m) d := by
  have hn : nOf d = nb m0 := a.v.n
  exact tasks_of hG (fun _ _ _ hs he hi ↦ pre2 a hi hs (hn ▸ he))
    fun _ _ _ _ hs he hi hq ↦ out2 a hi hs (hn ▸ he) hq

end

end

end X86.Auto.FR
