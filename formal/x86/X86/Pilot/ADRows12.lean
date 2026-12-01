module

public import X86.Pilot.ADRows11
public import X86.Pilot.ADFam3

/-!
# `aggregate_deferred_claims`'s rows: the dot products' family at `dispatch`'s entry

`adr`: the family's addresses (closure at 256, `width` at 80, the low `eq` slice's header at 184, its elements, the
live rows `table[3 P 1024..]`, the buffer `P`). `dat_of`: `ADFam.DAt` at the call, and the window's apartness.
-/

namespace X86.Pilot.ADRows

open X86 X86.Model X86.Model.Keccak X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit
open X86.Pilot.MallocKit X86.Pilot.ADModel X86.Pilot.ADCallees X86.Pilot.ADDefs X86.Pilot.ADCuts X86.Pilot.ADKit
open X86.Pilot.ADKit2 X86.Pilot.ADCallPre X86.Pilot.ADEntry X86.Pilot.ADChild X86.Pilot.ADGrind X86.Pilot.ADLow
open X86.Pilot.ADHigh X86.Pilot.ADLR X86.Pilot.ADWt X86.Pilot.SampleVecModel

@[expose] public section

/-- The family's addresses. -/
def adr (m : MachineData) (d : DataMem) (P : BitVec 64) : ADFam.Addr :=
  ⟨fa m 256, fa m 80, fa m 184, ptrAt d (fa m 208), tbP m + BitVec.ofNat 64 (24576 * per m), P, 13 * per m⟩

section
variable [XHostV] [AllocModel] {K Kc D : Nat} {m : MachineData}

omit [XHostV] in
/-- A vector's block and an extra block are apart. -/
theorem hs_ex {d : DataMem} {hs : List (BitVec 64)} {ex : List (BitVec 64 × Nat)} (hH : Heap K m d hs ex)
    {v : BitVec 64} (hv : v ∈ hs) {x : BitVec 64 × Nat} (hx : x ∈ ex) :
    (blkR d v 16).2 ≠ 0 → x.2 ≠ 0 → Apart (blkR d v 16).1 (blkR d v 16).2 x.1 x.2 := by
  have h := (List.pairwise_append.mp hH.sep).1
  exact (List.pairwise_append.mp h).2.2 _ (List.mem_map_of_mem hv) x hx

omit [XHostV] in
/-- An extra block's bytes are `sums`' entry block's or not data memory at the entry. -/
theorem ex_new {d : DataMem} {hs : List (BitVec 64)} {ex : List (BitVec 64 × Nat)} (hH : Heap K m d hs ex)
    {x : BitVec 64 × Nat} (hx : x ∈ ex) :
    ∀ j < x.2, InAny [sBlk m] (x.1 + BitVec.ofNat 64 j) ∨ m.dmem.get? (x.1 + BitVec.ofNat 64 j) = none := by
  intro j hj
  by_cases hs : InRange (sBlk m).1 (sBlk m).2 (x.1 + BitVec.ofNat 64 j)
  · exact .inl ⟨sBlk m, List.mem_singleton_self _, hs⟩
  · exact .inr (hH.new x (List.mem_append_right _ hx) j hj hs)

/-- The live rows within the table. -/
theorem rows_in (hpre : Pre K Kc m) : (tbP m + BitVec.ofNat 64 (24576 * per m)).toNat = (tbP m).toNat + 24576 * per m ∧
    (tbP m).toNat + 8 * nW m ≤ 2 ^ 64 ∧ 24576 * per m + 8192 * (13 * per m) = 8 * nW m := by
  obtain ⟨eN, p8, p26, -⟩ := per_facts hpre
  have hn := (hpre.roMap (tbP m, 8 * nW m) (by simp [roL])).2
  unfold NoWrap at hn
  dsimp only at hn
  exact ⟨toNat_add_ofNat _ _ (by omega), hn, by omega⟩

/-- **At `dispatch`'s entry**: the family's facts, from `B403` and the walk's writes (the return slot, frame offset
32, the closure). -/
theorem dat_of (hpre : Pre K Kc m) {k n : Nat} {P : BitVec 64} {st : MachineState} (hA : B403 k K m n P st)
    {d1 : MachineData} (hf1 : SameOutside st.data.dmem d1.dmem (InLim m [(0, 0, 8), (0, 40, 48), (0, 264, 304)]))
    (hk1 : Kept st.data.dmem d1.dmem)
    (hc : WordsAt d1.dmem (fa m 256) [(0, tbP m + BitVec.ofNat 64 (24576 * per m)),
      (8, BitVec.ofNat 64 (1024 * (13 * per m))), (16, fa m 80), (24, fa m 184), (32, P)])
    (hrd : reg d1 .rdx = fa m 256) (hrdi : reg d1 .rdi = BitVec.ofNat 64 (13 * per m)) :
    ADFam.DAt (adr m st.data.dmem P) d1 := by
  obtain ⟨hr0, h4, hal, hw4⟩ := r0_nat hpre
  obtain ⟨h1, h2, h3, hw, -, -, hr, -⟩ := geo hpre
  obtain ⟨eN, p8, p26, -⟩ := per_facts hpre
  obtain ⟨eR, tN, eT⟩ := rows_in hpre
  have hlim : ∀ q, InLim m [(0, 0, 8), (0, 40, 48), (0, 264, 304)] q → (R0 m).toNat ≤ q.toNat ∧
      q.toNat < (R0 m).toNat + 304 ∧ ¬((R0 m).toNat + 48 ≤ q.toNat ∧ q.toNat < (R0 m).toNat + 264) :=
    fun q ⟨p, hp, x, y⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl <;> dsimp only at x y <;> omega
  have hwd : ∀ o, 40 ≤ o → o + 8 ≤ 256 → word d1.dmem (fa m o) = word st.data.dmem (fa m o) := fun o ho ho' =>
    hf1.word fun i hi hx => by have := hlim _ hx; rw [faI_nat hpre (by omega)] at this; omega
  have hko1 : KeptOut m.dmem d1.dmem (InRange (sBlk m).1 (sBlk m).2) := hA.rc.bd.ko.trans hk1
  have hwin1 := win_map hpre hko1
  have fw : ∀ o n, o + n ≤ 1000 → Mapped d1.dmem (fa m o) n ∧ NoWrap (fa m o) n := fun o n h => by
    obtain ⟨-, a1, a2⟩ := fa_win hpre (o := o) (n := n) h
    exact win_part hpre hwin1 a1 a2
  have fn : ∀ o, o ≤ 1000 → (fa m o).toNat = (R0 m).toNat + 8 + o := fun o h =>
    (fa_win hpre (o := o) (n := 0) (by omega)).1
  have hll := le_len hA.le
  obtain ⟨lM, lN, lE, lW, lB⟩ := el_part hpre hA.hp (v := fa m 208)
    (List.mem_append_right _ (List.mem_singleton_self _)) (o := 0) (n := 16384) (by decide) (by omega)
  rw [BitVec.add_zero] at lM lN lE lB
  have hPx : (P, 208 * per m) ∈ [(P, 208 * per m)] := List.mem_singleton_self _
  have aPW := ex_fix hA.hp hPx (r := (W K m, stack + K + 8)) (by simp [fixL]) (by dsimp only; omega)
    (by show stack + K + 8 ≠ 0; omega)
  dsimp only at aPW
  unfold Apart at aPW
  have hpn := hA.pn
  unfold NoWrap at hpn lN
  have hTr : (tbP m, 8 * nW m) ∈ roL m := by simp [roL]
  have hV := hA.hp.vec (fa m 208) (List.mem_append_right _ (List.mem_singleton_self _))
  have hcap := hV.le
  have hc0 : capAt st.data.dmem (fa m 208) ≠ 0 := by omega
  have eb : blkR st.data.dmem (fa m 208) 16 = (ptrAt st.data.dmem (fa m 208), capAt st.data.dmem (fa m 208) * 16) := by
    unfold blkR blkAt; rw [ite_eq_right hc0]
  have aLP := hs_ex hA.hp (v := fa m 208) (List.mem_append_right _ (List.mem_singleton_self _)) hPx
  rw [eb] at aLP
  have aLP' := aLP (by dsimp only; omega) (by dsimp only; omega)
  dsimp only at aLP'
  unfold Apart at aLP'
  have rM : Mapped st.data.dmem (tbP m + BitVec.ofNat 64 (24576 * per m)) (8192 * (13 * per m)) := fun i hi => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact ro_map hpre hA.rc.bd hTr (24576 * per m + i) (by dsimp only; omega)
  have aLR := nb_ro hpre lB (by unfold NoWrap; omega) hTr (b := tbP m + BitVec.ofNat 64 (24576 * per m))
    (c := 8192 * (13 * per m)) (by dsimp only; omega) (by dsimp only; omega) (by decide) (by omega)
  have aPR := nb_ro hpre (ex_new hA.hp hPx) hA.pn hTr (b := tbP m + BitVec.ofNat 64 (24576 * per m))
    (c := 8192 * (13 * per m)) (by dsimp only; omega) (by dsimp only; omega) (by omega) (by omega)
  have w80 := hA.ws (80, BitVec.ofNat 64 1024) (by simp)
  have w184 := hA.ws (184, ptrAt st.data.dmem (fa m 208)) (by simp)
  have w192 := hA.ws (192, BitVec.ofNat 64 1024) (by simp)
  have f80 := fn 80 (by decide)
  have f184 := fn 184 (by decide)
  have f256 := fn 256 (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by show 1024 * (13 * per m) < 2 ^ 63; omega, (fw 256 40 (by decide)).1,
    (fw 256 40 (by decide)).2, (fw 80 8 (by decide)).1, (fw 80 8 (by decide)).2, (fw 184 16 (by decide)).1,
    (fw 184 16 (by decide)).2, lM.of_kept hk1, by unfold NoWrap; dsimp only [adr]; omega, rM.of_kept hk1,
    by unfold NoWrap; dsimp only [adr]; omega, fun i hi => hA.pm.of_kept hk1 i (by dsimp only [adr] at hi; omega),
    by unfold NoWrap; dsimp only [adr]; omega, ?_, aLR, ?_, ?_, ?_, ?_,
    by have := aPR; unfold Apart at this ⊢; dsimp only [adr] at this ⊢; omega, hrd, hrdi⟩
  · show word d1.dmem (fa m 256) = _
    have := hc (0, tbP m + BitVec.ofNat 64 (24576 * per m)) (List.mem_cons_self ..)
    rw [BitVec.add_zero] at this; exact this
  · show word d1.dmem (fa m 256 + BitVec.ofNat 64 8) = BitVec.ofNat 64 (1024 * (13 * per m))
    exact hc (8, BitVec.ofNat 64 (1024 * (13 * per m))) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  · show word d1.dmem (fa m 256 + BitVec.ofNat 64 16) = fa m 80
    exact hc (16, fa m 80) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  · show word d1.dmem (fa m 256 + BitVec.ofNat 64 24) = fa m 184
    exact hc (24, fa m 184) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_self ..))))
  · show word d1.dmem (fa m 256 + BitVec.ofNat 64 32) = P
    exact hc (32, P) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_self ..)))))
  · show word d1.dmem (fa m 80) = _
    exact (hwd 80 (by decide) (by decide)).trans w80
  · show word d1.dmem (fa m 184) = _
    exact (hwd 184 (by decide) (by decide)).trans w184
  · show word d1.dmem (fa m 184 + BitVec.ofNat 64 8) = _
    rw [fa_off]; exact (hwd 192 (by decide) (by decide)).trans w192
  · unfold Apart; dsimp only [adr]; omega
  · unfold Apart; dsimp only [adr]; omega
  · unfold Apart; dsimp only [adr]; omega
  · unfold Apart; dsimp only [adr]; omega
  · unfold Apart; dsimp only [adr]; omega

end

end

end X86.Pilot.ADRows
