module

public import X86.Pilot.ADGrind13

/-!
# `aggregate_deferred_claims`'s grind: the kit for the exit to the low weights or the low rounds

A frame write after `powers` keeps what `A252` holds of memory (`m252_keep`); a zero-size extra block dropped from
`Heap` (`heap_drop0`); `sums` as at the entry (`sums_vec`); the low weights at claim `0` (`lowWTo_zero`).
-/

namespace X86.Pilot.ADGrind

open X86 X86.Model X86.Model.Keccak X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit
open X86.Pilot.MallocKit X86.Pilot.ADModel X86.Pilot.ADCallees X86.Pilot.ADDefs X86.Pilot.ADCuts X86.Pilot.ADKit
open X86.Pilot.ADKit2 X86.Pilot.ADCallPre X86.Pilot.ADEntry X86.Pilot.ADChild X86.Pilot.SampleVecModel

@[expose] public section

theorem lowWTo_zero (g : V) (I : In) (lam : V) : lowWTo g I lam 0 = List.replicate I.sums.length 0 := by
  unfold lowWTo
  apply List.ext_getElem (by simp)
  intro j h1 h2
  simp

theorem lowW_nil (g : V) (I : In) (lam : V) (h : I.sums.length = 0) : lowW g I lam = [] := by
  unfold lowW; rw [h]; rfl

/-- The test of a count against zero. -/
theorem and_cond [Labels] (E : Env) {c : Nat} (hc : c < 2 ^ 64) (hx : E.regs .rbx = BitVec.ofNat 64 c) {b : Bool}
    (h : (SBool.cmp .eq .W64 (.bin .and .W64 (.reg .rbx) (.reg .rbx)) (.lit 0)).eval E = b) : b = decide (c = 0) := by
  simp only [SBool.eval, Sym.eval, BinOp.apply, low_W64, ext_W64, BitVec.and_self, hx] at h
  rw [eqN] at h
  rw [← h]
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc, Nat.zero_mod]

/-- The test of a loaded word against zero. -/
theorem ld_cond [Labels] (E : Env) {o c : Nat} (hc : c < 2 ^ 64) (hx : E.load 0 o 8 = BitVec.ofNat 64 c) {b : Bool}
    (h : (SBool.cmp .eq .W64 (.load 0 o 8) (.lit 0)).eval E = b) : b = decide (c = 0) := by
  simp only [SBool.eval, Sym.eval, hx] at h
  rw [eqN] at h
  rw [← h]
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc, Nat.zero_mod]

section
variable [XHostV] [AllocModel] {K Kc D : Nat} {m : MachineData}

omit [XHostV] in
/-- A zero-size extra block dropped. -/
theorem heap_drop0 {d : DataMem} {hs : List (BitVec 64)} {p : BitVec 64} (hH : Heap K m d hs [(p, 0)]) :
    Heap K m d hs [] := by
  refine ⟨hH.vec, ?_, fun r hr => hH.new r (by
    simp only [List.append_nil] at hr; exact List.mem_append_left _ hr), fun r hr => by simp at hr⟩
  have := hH.sep
  unfold ADCallees.Sep at this ⊢
  refine this.sublist ?_
  simp only [List.append_nil]
  exact (List.sublist_append_left _ _).append (List.Sublist.refl _)

omit [AllocModel] in
theorem inOf_sums (m : MachineData) : (inOf m).sums = vecV m.dmem (sv m) := by simp only [inOf]

omit [XHostV] [AllocModel] in
theorem vecV_len (d : DataMem) (v : BitVec 64) : (vecV d v).length = lenAt d v := by simp [vecV, elV]

/-- **`sums` as at the entry.** -/
theorem sums_vec (hpre : Pre K Kc m) {d : DataMem} (h : SumsAt m d) : vecV d (sv m) = vecV m.dmem (sv m) := by
  have hvn := hpre.sNw
  have hsn := wr_nw hpre (sBlk m) (by simp [wrL])
  unfold NoWrap at hvn hsn
  refine vecV_keep (X := fun q => ¬(InRange (sv m) 24 q ∨ InRange (sBlk m).1 (sBlk m).2 q))
    (fun q hq => h q (Classical.byContradiction hq)) (fun i hi hx => hx (.inl ?_)) fun i hi hx => hx (.inr ?_)
  · rw [inRange_iff hvn, toNat_add_ofNat _ _ (by omega)]; omega
  · have hV := hpre.sVec
    have hc : capAt m.dmem (sv m) ≠ 0 := by have := hV.le; omega
    obtain ⟨-, -, -, hN, -, -⟩ := hV.own hc
    unfold NoWrap at hN
    have eb : sBlk m = (ptrAt m.dmem (sv m), capAt m.dmem (sv m) * 16) := by
      unfold sBlk blkR blkAt; rw [ite_eq_right hc]
    rw [eb]
    have := hV.le
    have e : (ptrAt m.dmem (sv m) + BitVec.ofNat 64 i).toNat = (ptrAt m.dmem (sv m)).toNat + i :=
      toNat_add_ofNat _ _ (by omega)
    dsimp only
    rw [inRange_iff (by omega), e]
    omega

end

end

end X86.Pilot.ADGrind
