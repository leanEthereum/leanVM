module

public import X86.Auto.FRecPf10

/-!
# `fors_recover`: the tree's end, the root stored in its slot

The turn's last leaf stores the 16 bytes of the root in slot `c` of the roots array through 24 conditional word writes
(an indexed store, `Skel.bounds`): the word at slot `i` is the root's if `c = i`, else what it was.
-/

namespace X86.Auto.FRec

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Auto.V X86.Pilot
open X86.Pilot.ADCallees (Strm)
open X86.Pilot.MallocKit (W)
open X86.Auto.Pfx (Dg dgAt dgB)
open X86.Auto.FRecC (cE cH cS cC cL cP cK vC vL vP vK)

@[expose] public section

/-- Slot `i`'s two words as the tail's stores (`S`'s) leave them. -/
def slotP (S : SState) (i : Nat) : Prop :=
  loadSym S.mem 0 (128 + 16 * i) 8 = .ite (.cmp .eq .W64 (.var 18) (.lit i)) (.var 30) (.load 0 (128 + 16 * i) 8) ∧
    loadSym S.mem 0 (136 + 16 * i) 8 = .ite (.cmp .eq .W64 (.var 18) (.lit i)) (.var 31) (.load 0 (136 + 16 * i) 8)

noncomputable def slotB (S : SState) (i : Nat) : Bool :=
  (loadSym S.mem 0 (128 + 16 * i) 8 == .ite (.cmp .eq .W64 (.var 18) (.lit i)) (.var 30) (.load 0 (128 + 16 * i) 8)) &&
    (loadSym S.mem 0 (136 + 16 * i) 8 == .ite (.cmp .eq .W64 (.var 18) (.lit i)) (.var 31) (.load 0 (136 + 16 * i) 8))

theorem slotB_P {S : SState} {i : Nat} (h : slotB S i = true) : slotP S i := by
  simpa [slotB, slotP] using h

theorem slotP_0 {i : Nat} (hi : i < 24) : slotP vP.S0 i :=
  slotB_P (List.all_eq_true.mp (by decide +kernel : (List.range 24).all (slotB vP.S0) = true) i
    (List.mem_range.mpr hi))

theorem slotP_1 {i : Nat} (hi : i < 24) : slotP vP.S1 i :=
  slotB_P (List.all_eq_true.mp (by decide +kernel : (List.range 24).all (slotB vP.S1) = true) i
    (List.mem_range.mpr hi))

section
variable [XHostV] [AllocModel] {k : Nat} {hs : List Strm} {m : MachineData}

/-- **The slot words after the tail's stores**: each word of the roots array is the root's or what it was. -/
theorem slotWords {J : List (BitVec 64 × Nat)} {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2H k (E0 hs m) 560 (allocO m 560 cW ++ J) cP (IP hs m) g st)
    {S : SState} (hm : Match (cP.envAt k g st.data) S st'.data) {i : Nat} (hi : i < 24) (hS : slotP S i) :
    word st'.data.dmem (g 17 + BitVec.ofNat 64 (128 + 16 * i)) =
        (if g 18 = BitVec.ofNat 64 i then g 30 else word st.data.dmem (g 17 + BitVec.ofNat 64 (128 + 16 * i))) ∧
      word st'.data.dmem (g 17 + BitVec.ofNat 64 (136 + 16 * i)) =
        (if g 18 = BitVec.ofNat 64 i then g 31 else word st.data.dmem (g 17 + BitVec.ofNat 64 (136 + 16 * i))) := by
  obtain ⟨h1, h2⟩ := hS
  have hb : (cP.regions g)[0]? = some (g 17, 568) := by rw [Cut.regions_get]; rfl
  have hmap : Mapped st.data.dmem (g 17) 568 := hA.wf.mapped 0 (g 17) 568 hb
  have l1 := ev_load (k := k) (c := cP.toCut) (g := g) (d := st.data) hb hmap (o := 128 + 16 * i) (by omega)
  have l2 := ev_load (k := k) (c := cP.toCut) (g := g) (d := st.data) hb hmap (o := 136 + 16 * i) (by omega)
  refine ⟨?_, ?_⟩
  · rw [At2H.leafWord hA hm (r := 0) (j := 17) (sz := 568) rfl (o := 128 + 16 * i) (by omega) (t := _) h1]
    simp only [Sym.eval, SBool.eval, vars_envAt, cmp_eq, beq_iff_eq] at l1 ⊢
    rw [l1]
  · rw [At2H.leafWord hA hm (r := 0) (j := 17) (sz := 568) rfl (o := 136 + 16 * i) (by omega) (t := _) h2]
    simp only [Sym.eval, SBool.eval, vars_envAt, cmp_eq, beq_iff_eq] at l2 ⊢
    rw [l2]

/-- **The tail's leaf**: the next head's invariant. -/
theorem tailInv (hpre : PreV hs m) {J : List (BitVec 64 × Nat)} {g g' : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2H k (E0 hs m) 560 (allocO m 560 cW ++ J) cP (IP hs m) g st)
    (hm : Match (cP.envAt k g st.data) vP.S0 st'.data) (hlt : (g 18).toNat + 1 < 24)
    (hg : g' 18 = g 18 + 1#64) : InvH hs m g' st'.data := by
  obtain ⟨hz, hV, hM, hr, h14, hK, hroot⟩ := id hA.p
  have hfr := At2H.leafFr hA rfl hm (by decide +kernel)
  obtain ⟨hV', hM', ho, hro⟩ := viewsFr hpre hV hM hfr (hm.kept hA.wf)
  have hg1 : (g' 18).toNat = (g 18).toNat + 1 := by
    rw [hg]
    have := (g 18).isLt
    exact toNat_add_ofNat _ _ (by omega)
  have hf17 : g 17 = rspOf m - BitVec.ofNat 64 560 := Fixed.frame (m0 := E0 hs m) hA.fixed
  have hra : g 17 + BitVec.ofNat 64 128 = rootA m := rootA_eq hA.fixed.base (rfl : rspOf (E0 hs m) = rspOf m)
  have hR14 : st'.data.regs.get64 .r14 = BitVec.ofNat 64 (1024 * (g' 18).toNat) := by
    have h := hm.regs .r14 (.bin .add .W32 (.lit 1024) (.reg .r14)) (by decide +kernel)
    show st'.data.regs.get64 .r14 = _
    rw [h, hg1]
    simp only [Sym.eval]
    have h14' : (cP.envAt k g st.data).regs .r14 = BitVec.ofNat 64 (1024 * (g 18).toNat) := h14
    rw [h14']
    apply BitVec.eq_of_toNat_eq
    rw [PfF.ap_add32]
    simp only [BitVec.toNat_ofNat]
    omega
  refine ⟨by omega, ?_, ?_, ?_, hR14, Kp.step hK (fun i c hc hi => ho i c hc (by omega)) hro⟩
  · rw [hg1]; exact hV'
  · rw [hg1]; exact hM'
  · rw [hg1]
    intro j hj
    have hj' : j < 24 := by omega
    have e1 : rootA m + BitVec.ofNat 64 (16 * j) = g 17 + BitVec.ofNat 64 (128 + 16 * j) := by
      rw [← hra, BitVec.add_assoc, ← BitVec.ofNat_add]
    have e2 : g 17 + BitVec.ofNat 64 (128 + 16 * j) + BitVec.ofNat 64 8 = g 17 + BitVec.ofNat 64 (136 + 16 * j) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 128 + 16 * j + 8 = 136 + 16 * j by omega]
    obtain ⟨w1, w2⟩ := slotWords hA hm hj' (slotP_0 hj')
    rw [e1]
    unfold dgAt
    rw [e2, w1, w2]
    by_cases hjc : j = (g 18).toNat
    · have hgj : g 18 = BitVec.ofNat 64 j := by rw [hjc]; simp
      simp only [hgj, ↓reduceIte]
      rw [hjc]
      exact hroot
    · have hgj : g 18 ≠ BitVec.ofNat 64 j := fun h => hjc (by
        have := congrArg BitVec.toNat h
        simp only [BitVec.toNat_ofNat] at this
        have := (g 18).isLt
        omega)
      simp only [hgj, ↓reduceIte]
      have := hr j (by omega)
      rw [e1] at this
      unfold dgAt at this
      rw [e2] at this
      exact this

end

end

end X86.Auto.FRec
