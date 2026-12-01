module

public import X86.Pilot.ADGrind10
import all X86.Pilot.ADWalks
public meta import X86.Code.F.Deferred_aggregate_deferred_claims_4926358f
public meta import X86.Sym

/-!
# `aggregate_deferred_claims`'s grind: `powers`

`powers(lam, nc)` into the frame at 256 (`pw_pre`); a vector through writes that miss its header and elements
(`vecV_keep`); the point after `powers` (`A252`, `pw_after`, `step245`).
-/

namespace X86.Pilot.ADGrind

open X86 X86.Model X86.Model.Keccak X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit
open X86.Pilot.MallocKit X86.Pilot.ADModel X86.Pilot.ADCallees X86.Pilot.ADDefs X86.Pilot.ADCuts X86.Pilot.ADKit
open X86.Pilot.ADKit2 X86.Pilot.ADCallPre X86.Pilot.ADEntry X86.Pilot.ADChild X86.Pilot.SampleVecModel
open X86.Pilot.ADWalks X86.Code.F.Deferred_aggregate_deferred_claims_4926358f

@[expose] public section

/-- **A vector through writes** that miss its header and its elements. -/
theorem vecV_keep {d d' : DataMem} {X : BitVec 64 → Prop} (hf : SameOutside d d' X) {v : BitVec 64}
    (hh : ∀ i < 24, ¬X (v + BitVec.ofNat 64 i)) (hb : ∀ i < 16 * lenAt d v, ¬X (ptrAt d v + BitVec.ofNat 64 i)) :
    vecV d' v = vecV d v := by
  have hw : ∀ o, o ≤ 16 → word d' (v + BitVec.ofNat 64 o) = word d (v + BitVec.ofNat 64 o) :=
    fun o ho => hf.word fun i hi => by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hh _ (by omega)
  have hp : ptrAt d' v = ptrAt d v := hw 8 (by decide)
  have hl : lenAt d' v = lenAt d v := by unfold lenAt; rw [hw 16 (by decide)]
  unfold vecV elV
  rw [hp, hl]
  refine List.map_congr_left fun t ht => ?_
  rw [List.mem_range] at ht
  unfold word128
  have hw8 : ∀ o, o + 8 ≤ 16 → word d' (ptrAt d v + BitVec.ofNat 64 (16 * t) + BitVec.ofNat 64 o) =
      word d (ptrAt d v + BitVec.ofNat 64 (16 * t) + BitVec.ofNat 64 o) := fun o ho =>
    hf.word fun i hi => by
      rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
      exact hb _ (by omega)
  have h0 := hw8 0 (by decide)
  rw [BitVec.add_zero] at h0
  rw [hw8 8 (by decide), h0]

section
variable [XHostV] [AllocModel] {K Kc D : Nat} {m : MachineData}

omit [XHostV] [AllocModel] in
/-- A vector of zeros. -/
theorem vecV_zero {d : DataMem} {v : BitVec 64} {n : Nat} (hl : lenAt d v = n)
    (hz : ∀ t < n, word128 d (ptrAt d v + BitVec.ofNat 64 (16 * t)) = 0) : vecV d v = List.replicate n 0 := by
  unfold vecV elV
  rw [hl]
  apply List.ext_getElem (by simp)
  intro t h1 h2
  simp only [List.getElem_map, List.getElem_range, List.getElem_replicate]
  exact hz t (by simpa using h1)

/-- **An element's byte of a vector `Heap` holds**: data memory, not the registry's, outside the window and the stack
arguments. -/
theorem elem_ok (hpre : Pre K Kc m) {d : DataMem} {hs : List (BitVec 64)} {ex : List (BitVec 64 × Nat)}
    (hH : Heap K m d hs ex) {v : BitVec 64} (hv : v ∈ hs) {i : Nat} (hi : i < 16 * lenAt d v) :
    (d.get? (ptrAt d v + BitVec.ofNat 64 i)).isSome ∧ ¬InRange base size (ptrAt d v + BitVec.ofNat 64 i) ∧
      ((ptrAt d v + BitVec.ofNat 64 i).toNat < (W K m).toNat ∨
        (rspOf m).toNat + 24 ≤ (ptrAt d v + BitVec.ofNat 64 i).toNat) := by
  obtain ⟨h1, h2, h3, hw, -, -, -, h8⟩ := geo hpre
  have hV := hH.vec v hv
  have hle := hV.le
  have hc : capAt d v ≠ 0 := by omega
  obtain ⟨-, -, hM, hN, hB, -⟩ := hV.own hc
  have eb : blkR d v 16 = (ptrAt d v, capAt d v * 16) := by unfold blkR blkAt; rw [ite_eq_right hc]
  have aW := heap_fix hH hv (r := (W K m, stack + K + 8)) (by simp [fixL])
  have aA := heap_fix hH hv (r := (rspOf m + 8#64, 16)) (by simp [fixL])
  rw [eb] at aW aA
  have aW' := aW (by simp; omega) (by show stack + K + 8 ≠ 0; omega)
  have aA' := aA (by simp; omega) (by simp)
  dsimp only at aW' aA'
  unfold Apart at aW' aA' hB
  unfold NoWrap at hN
  have bn := AllocModel.base_nw
  unfold NoWrap at bn
  have e : (ptrAt d v + BitVec.ofNat 64 i).toNat = (ptrAt d v).toNat + i := toNat_add_ofNat _ _ (by omega)
  refine ⟨hM i (by omega), fun hb => ?_, ?_⟩
  · rw [inRange_iff bn, e] at hb; omega
  · rw [e]; omega

/-- **`powers` into the frame at `o`.** -/
theorem pw_pre (hpre : Pre K Kc m) {d : MachineData} (h : Env0 K m d) (hsp : rspOf d = R0 m) {o : Nat}
    (ho : o + 24 ≤ 1000) (hdi : reg d .rdi = fa m o) (hn : 16 * (reg d .rcx).toNat ≤ 9223372036854775800) :
    FieldPowers.Pre d := by
  obtain ⟨hr0, h4, hal, hw4⟩ := r0_nat hpre
  obtain ⟨h1, h2, h3, hw, -, -, hr, -⟩ := geo hpre
  obtain ⟨f0, f1, f2⟩ := fa_win hpre (o := o) (n := 24) ho
  have hW : (MallocKit.W 96 d).toNat = (R0 m).toNat - (stack + 96) := by
    unfold MallocKit.W; rw [hsp, toNat_below (by omega_only [h4, hr0, h1, h2])]
  have hO : FieldPowers.outOf d = fa m o := hdi
  have g := hpre.stk.wG
  unfold Apart at g
  have mT : (FieldMul.tableAddr, 16) ∈ roL m := by simp [roL]
  have hWp := win_part hpre h.win (b := MallocKit.W 96 d) (n := stack + 104)
    (by omega_only [hW, hw4, hw, h1, h2, hr0, h4]) (by omega_only [hW, hr0, h1, h2, h3, h4])
  have e1 : (W K m).toNat ≤ (MallocKit.W 96 d).toNat := by omega_only [hW, hw4, hw, h1, h2, hr0, h4]
  have e2 : (MallocKit.W 96 d).toNat + (stack + 104) ≤ (rspOf m).toNat + 8 := by
    omega_only [hW, hr0, h1, h2, h3, h4]
  refine ⟨⟨by rw [hsp]; omega_only [hr0, h1, h2, h4], hWp.1, hWp.2, by unfold Apart; omega_only [hW, hw4, hw, h1,
    h2, h4, hr0, g], h.df⟩, hn, ?_, ?_, ?_, ?_, h.map hpre mT, ro_nw hpre mT, by simpa using hpre.tAl,
    ro_apart hpre mT (by simp) e1 e2, ?_, ?_⟩
  · rw [hO]; exact (win_part hpre h.win f1 f2).1
  · rw [hO]; exact (win_part hpre h.win f1 f2).2
  · rw [hO]; unfold Apart; omega_only [hW, hr0, h4, f0, h1, h2]
  · rw [hO]; unfold Apart; omega_only [f0, f1, f2, g, hw, hw4, h1, h2, hr0]
  · rw [hO]; exact ro_apart hpre mT (by simp) f1 f2
  · exact hpre.roSep _ mT (base, size) (by simp [wrL]) (by simp) (by have := hpre.szPos; omega)

end

end

end X86.Pilot.ADGrind
