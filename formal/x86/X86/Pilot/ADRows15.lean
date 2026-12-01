module

public import X86.Pilot.ADRows14

/-!
# `aggregate_deferred_claims`'s rows: memory after the closure's walk and `dispatch` (`disp_mem`)

From `B403` through the walk (the return slot, frame offset 32, the closure) and a callee writing the buffer and the
window below the return slot (`disp_w`): `Body`, `Heap`, the vectors and the frame's bytes above the return slot
outside the walk's writes kept.
-/

namespace X86.Pilot.ADRows

open X86 X86.Model X86.Model.Keccak X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit
open X86.Pilot.MallocKit X86.Pilot.ADModel X86.Pilot.ADCallees X86.Pilot.ADDefs X86.Pilot.ADCuts X86.Pilot.ADKit
open X86.Pilot.ADKit2 X86.Pilot.ADCallPre X86.Pilot.ADEntry X86.Pilot.ADChild X86.Pilot.ADGrind X86.Pilot.ADLow
open X86.Pilot.ADHigh X86.Pilot.ADLR X86.Pilot.ADWt X86.Pilot.SampleVecModel

@[expose] public section

/-- The closure's walk's writes. -/
def limD : List (Nat × Nat × Nat) := [(0, 0, 8), (0, 40, 48), (0, 264, 304)]

section
variable [XHostV] [AllocModel] {K Kc D : Nat} {m : MachineData}

/-- **Memory after the walk and `dispatch`.** -/
theorem disp_mem (hpre : Pre K Kc m) {k n : Nat} {P : BitVec 64} {st : MachineState} (hA : B403 k K m n P st)
    {st2 : MachineState} {X : BitVec 64 → Prop}
    (hf : SameOutside st.data.dmem st2.data.dmem (fun q => InLim m limD q ∨ X q))
    (hX : ∀ q, X q → InRange P (208 * per m) q ∨ ((W K m).toNat ≤ q.toNat ∧ q.toNat < (R0 m).toNat))
    (hk : Kept st.data.dmem st2.data.dmem) (hdf : st2.data.df = st.data.df) (hsp : rspOf st2.data = G m) :
    Body K m st2 ∧ Heap K m st2.data.dmem (hs6 m) [(P, 208 * per m)] ∧
      (∀ v ∈ hs6 m, vecV st2.data.dmem v = vecV st.data.dmem v) ∧
      (∀ q, (R0 m).toNat + 8 ≤ q.toNat → q.toNat < (rspOf m).toNat + 8 → ¬InLim m limD q →
        st2.data.dmem.get? q = st.data.dmem.get? q) ∧
      (∀ j < 208 * per m, (st2.data.dmem.get? (P + BitVec.ofNat 64 j)).isSome) := by
  obtain ⟨hr0, h4, hal, hw4⟩ := r0_nat hpre
  obtain ⟨h1, h2, h3, hw, -, hs', hr, h8⟩ := geo hpre
  obtain ⟨eN, p8, p26, -⟩ := per_facts hpre
  have hlim : ∀ q, InLim m limD q → (R0 m).toNat ≤ q.toNat ∧ q.toNat < (R0 m).toNat + 304 ∧
      ¬((R0 m).toNat + 8 ≤ q.toNat ∧ q.toNat < (R0 m).toNat + 16) ∧
      ¬((R0 m).toNat + 48 ≤ q.toNat ∧ q.toNat < (R0 m).toNat + 264) :=
    fun q ⟨p, hp, x, y⟩ => by
      simp only [limD, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl <;> dsimp only at x y <;> omega
  have hPx : (P, 208 * per m) ∈ [(P, 208 * per m)] := List.mem_singleton_self _
  have hpn := hA.pn
  unfold NoWrap at hpn
  have aPW := ex_fix hA.hp hPx (r := (W K m, stack + K + 8)) (by simp [fixL]) (by dsimp only; omega)
    (by show stack + K + 8 ≠ 0; omega)
  have aPB := ex_fix hA.hp hPx (r := (base, size)) (by simp [fixL]) (by dsimp only; omega)
    (by have := hpre.szPos; dsimp only; omega)
  have aPS := ex_fix hA.hp hPx (r := (sv m, 24)) (by simp [fixL]) (by dsimp only; omega) (by dsimp only; omega)
  dsimp only at aPW aPB aPS
  unfold Apart at aPW aPB aPS
  have bn := AllocModel.base_nw
  unfold NoWrap at bn
  have hvn := hpre.sNw
  unfold NoWrap at hvn
  have aSW : Apart (W K m) (stack + K + 8) (sv m) 24 := Sep.ap hpre.wSep (i := 1) (j := 3) (by decide)
    (by simp [wrL]) (by show stack + K + 8 ≠ 0; omega) (by simp [wrL])
  unfold Apart at aSW
  -- The writes, as numbers.
  have hY : ∀ q, (InLim m limD q ∨ X q) → ((R0 m).toNat ≤ q.toNat ∧ q.toNat < (R0 m).toNat + 304 ∧
      ¬((R0 m).toNat + 8 ≤ q.toNat ∧ q.toNat < (R0 m).toNat + 16) ∧
      ¬((R0 m).toNat + 48 ≤ q.toNat ∧ q.toNat < (R0 m).toNat + 264)) ∨
      (P.toNat ≤ q.toNat ∧ q.toNat < P.toNat + 208 * per m) ∨ ((W K m).toNat ≤ q.toNat ∧ q.toNat < (R0 m).toNat) :=
    fun q h => by
    rcases h with h | h
    · exact .inl (hlim q h)
    · rcases hX q h with h | h
      · rw [inRange_iff hA.pn] at h; exact .inr (.inl h)
      · exact .inr (.inr h)
  have hlv : ∀ q, live st2.data.dmem q = live st.data.dmem q := live_eq hf fun i hi hx => by
    have e : (base + BitVec.ofNat 64 i).toNat = base.toNat + i := toNat_add_ofNat _ _ (by omega)
    rcases hY _ hx with h | h | h
    · exact win_reg hpre (q := base + BitVec.ofNat 64 i) (by omega) (by omega) i hi rfl
    · rw [e] at h; omega
    · exact win_reg hpre (q := base + BitVec.ofNat 64 i) (by omega) (by omega) i hi rfl
  have hko := hA.rc.bd.ko
  have hB2 : Body K m st2 := body_rd (pc := st2.pc) hpre hA.rc.bd hf (fun q h => by
      rcases h with h | h
      · have := hlim q h; exact .inl (lo_nat hpre (by omega) (by omega))
      · rcases hX q h with h | h
        · have h' := h
          rw [inRange_iff hA.pn] at h'
          have e : q = P + BitVec.ofNat 64 (q.toNat - P.toNat) :=
            BitVec.eq_of_toNat_eq (by rw [toNat_add_ofNat _ _ (by omega)]; omega)
          rcases ex_new hA.hp hPx (q.toNat - P.toNat) (by dsimp only; omega) with h | h
          · obtain ⟨r, hr', hq⟩ := h
            rw [List.mem_singleton] at hr'
            subst hr'
            rw [← e] at hq
            exact .inr (.inr (.inr (.inr hq)))
          · rw [← e] at h; exact .inr (.inr (.inr (.inl h)))
        · exact .inl ⟨h.1, by omega⟩)
    (R := fun _ => False) (fun q _ h => hk q h) (fun _ h => h.elim) hdf hsp fun q _ _ => hlv q
  -- Bytes kept.
  have hkeep : ∀ q, ¬InLim m limD q → ¬(P.toNat ≤ q.toNat ∧ q.toNat < P.toNat + 208 * per m) →
      ¬((W K m).toNat ≤ q.toNat ∧ q.toNat < (R0 m).toNat) → st2.data.dmem.get? q = st.data.dmem.get? q :=
    fun q a b c => hf q fun h => by
      rcases h with h | h
      · exact a h
      · rcases hX q h with h | h
        · rw [inRange_iff hA.pn] at h; exact b h
        · exact c h
  have hhd : ∀ v ∈ hs6 m, ∀ i < 24, st2.data.dmem.get? (v + BitVec.ofNat 64 i) =
      st.data.dmem.get? (v + BitVec.ofNat 64 i) := fun v hv i hi => by
    rcases hs6_cases v hv with rfl | rfl | rfl | rfl | rfl | rfl
    · have e : (sv m + BitVec.ofNat 64 i).toNat = (sv m).toNat + i := toNat_add_ofNat _ _ (by omega)
      refine hkeep _ (fun hx => ?_) (by rw [e]; omega) (by rw [e]; omega)
      have := hlim _ hx
      exact sv_win hpre (q := sv m + BitVec.ofNat 64 i) ⟨by omega, by omega⟩ i hi rfl
    all_goals
      refine hkeep _ (fun hx => ?_) ?_ ?_
      · have := hlim _ hx; rw [faI_nat hpre (by omega)] at this; omega
      · rw [faI_nat hpre (by omega)]; omega
      · rw [faI_nat hpre (by omega)]; omega
  have hel : ∀ v ∈ hs6 m, ∀ i < 16 * lenAt st.data.dmem v, st2.data.dmem.get? (ptrAt st.data.dmem v +
      BitVec.ofNat 64 i) = st.data.dmem.get? (ptrAt st.data.dmem v + BitVec.ofNat 64 i) := fun v hv i hi => by
    obtain ⟨-, -, hout⟩ := elem_ok hpre hA.hp hv hi
    have hV := hA.hp.vec v hv
    have hle := hV.le
    have hc0 : capAt st.data.dmem v ≠ 0 := by omega
    obtain ⟨-, -, -, hbN, -, -⟩ := hV.own hc0
    unfold NoWrap at hbN
    have eb : blkR st.data.dmem v 16 = (ptrAt st.data.dmem v, capAt st.data.dmem v * 16) := by
      unfold blkR blkAt; rw [ite_eq_right hc0]
    have aVP := hs_ex hA.hp hv hPx
    rw [eb] at aVP
    have aVP' := aVP (by dsimp only; omega) (by dsimp only; omega)
    dsimp only at aVP'
    unfold Apart at aVP'
    have e : (ptrAt st.data.dmem v + BitVec.ofNat 64 i).toNat = (ptrAt st.data.dmem v).toNat + i :=
      toNat_add_ofNat _ _ (by omega)
    refine hkeep _ (fun hx => ?_) (by rw [e]; omega) (by omega)
    have := hlim _ hx; omega
  have hvk : ∀ v ∈ hs6 m, vecV st2.data.dmem v = vecV st.data.dmem v := fun v hv => by
    unfold vecV elV
    have h8 : ptrAt st2.data.dmem v = ptrAt st.data.dmem v := word_congr fun i hi => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hhd v hv _ (by omega)
    have h16w : word st2.data.dmem (v + 16#64) = word st.data.dmem (v + 16#64) := word_congr fun i hi => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hhd v hv (16 + i) (by omega)
    have h16 : lenAt st2.data.dmem v = lenAt st.data.dmem v := by unfold lenAt; rw [h16w]
    rw [h8, h16]
    refine List.map_congr_left fun t ht => ADFam.word128_agree fun j hj => ?_
    rw [List.mem_range] at ht
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hel v hv _ (by omega)
  have hH2 : Heap K m st2.data.dmem (hs6 m) [(P, 208 * per m)] := heap_walk hA.hp hk hlv fun v hv => by
    have e0 : word st2.data.dmem v = word st.data.dmem v := word_congr fun i hi => hhd v hv i (by omega)
    have h8 : ptrAt st2.data.dmem v = ptrAt st.data.dmem v := word_congr fun i hi => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hhd v hv _ (by omega)
    have h16w : word st2.data.dmem (v + 16#64) = word st.data.dmem (v + 16#64) := word_congr fun i hi => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hhd v hv (16 + i) (by omega)
    have h16 : lenAt st2.data.dmem v = lenAt st.data.dmem v := by unfold lenAt; rw [h16w]
    exact ⟨e0, h8, by rw [h16]; exact (hA.hp.vec v hv).le⟩
  refine ⟨hB2, hH2, hvk, fun q a b c => hkeep q c (by omega) (by omega), fun j hj => hk _ (hA.pm j hj)⟩

end

end

end X86.Pilot.ADRows
