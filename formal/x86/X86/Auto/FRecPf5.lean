module

public import X86.Auto.FRecPf4
public import X86.Auto.HintsFoot
public import X86.Auto.HintsVMov
public import X86.Auto.HintsVFresh

/-!
# `fors_recover`: the hints are outer at the `path_fold` call

The header's and the hints' bytes are in none of the ranges the call's leaf may have written or kept (the frame's, the
output's, the heap ranges), so in the outer ranges `J` (`inJ_of_frame` over the erased entry).
-/

namespace X86.Auto.FRec

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Auto.V X86.Pilot
open X86.Pilot.ADCallees (Strm)
open X86.Pilot.MallocKit (W)
open X86.Auto.Pfx (Dg dgAt dgB)
open X86.Auto.FRecC (cE cH cS cC cL cP cK vC vL vP vK)

@[expose] public section

section
variable [XHostV] [AllocModel] {k : Nat} {hs : List Strm} {m : MachineData}

omit [AllocModel] in
theorem heapL {g : Nat → BitVec 64} {d : MachineData} : cL.H k g d = [(g 2, 192), (g 8, 4224), (g 4, 16)] := by
  show [((Sym.var 2).eval _, ((Sym.lit 192).eval _).toNat), ((Sym.var 8).eval _, ((Sym.lit 4224).eval _).toNat),
    ((Sym.var 4).eval _, ((Sym.lit 16).eval _).toNat)] = _
  simp only [ev_var, ev_lit, vars_envAt]
  rfl

/-- The frame's bytes (with the return slot) are in the stack cell. -/
theorem fr_in_stack (hp : PreV hs m) {a : BitVec 64} (h1 : (rspOf m - BitVec.ofNat 64 560).toNat ≤ a.toNat)
    (h2 : a.toNat < (rspOf m - BitVec.ofNat 64 560).toNat + 568) : In (W FRF m, stack + FRF + 8) a := by
  have h' : stack + 1872 ≤ (rspOf m).toNat := hp.sp
  have hn := hp.hv.sep.nw (W FRF m, stack + FRF + 8) (by simp [own])
  have e1 : (W FRF m).toNat = (rspOf m).toNat - (stack + 1872) := toNat_below h'
  have e2 := toNat_below (x := rspOf m) (c := 560) (by omega_only [h'])
  show InRange (W FRF m) (stack + FRF + 8) a
  rw [inRange_iff hn]
  show (W FRF m).toNat ≤ a.toNat ∧ a.toNat < (W FRF m).toNat + (stack + 1872 + 8)
  omega_only [e1, e2, h1, h2, h']

/-- **The header's and the hints' bytes are in none of the ranges the call's leaf may have written** besides the
outer ones: the dirty and written ranges, the heap ranges. -/
theorem pfNotR {J : List (BitVec 64 × Nat)} {g : Nat → BitVec 64} {st st1 : MachineState} (hpre : PreV hs m)
    (hA : At2H k (E0 hs m) 560 (allocO m 560 cW ++ J) cL (IL hs m) g st)
    {hsC : List Strm} (hV1 : HintsV st1.data.dmem (own m) (ro m) (hF m) hsC) {a : BitVec 64}
    (ha : In (hF m, 24) a ∨ InHints st1.data.dmem (hF m) hsC a) :
    ¬ (InLim (cL.envAt k g st.data) (cL.dirty ++ limOf vL.S0) a ∨ InOuter (cL.H k g st.data) a) := by
  refine At2H.notFoot hA hV1 (iH := 1) rfl (C := [(0, 17, 568), (1, 5, 16)]) (by decide +kernel) ?_ ?_ ha
  · intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · intro a h
      have hnw := hA.wf.noWrap 0 (g 17) 568 (by show (cL.regions g)[0]? = _; rw [Cut.regions_get]; rfl)
      rw [inRange_iff hnw, Fixed.frame (m0 := E0 hs m) hA.fixed] at h
      exact ⟨0, _, rfl, by decide, fr_in_stack hpre h.1 h.2⟩
    · exact cellIn (i := 2) rfl (by decide) (Fixed.rdi (m0 := E0 hs m) hA.fixed) (Nat.le_refl _)
  · rw [heapL, Fixed.rcx (m0 := E0 hs m) hA.fixed, Fixed.r8 (m0 := E0 hs m) hA.fixed,
      Fixed.rsi (m0 := E0 hs m) hA.fixed]
    intro o ho
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl
    · exact ⟨4, rfl, by decide⟩
    · exact ⟨5, rfl, by decide⟩
    · exact ⟨3, rfl, by decide⟩

/-- **The header's and the hints' bytes are in the outer ranges `J`** at the call leaf. -/
theorem pfHdrJ {J : List (BitVec 64 × Nat)} {g : Nat → BitVec 64} {st st1 : MachineState} (hpre : PreV hs m)
    (hA : At2H k (E0 hs m) 560 (allocO m 560 cW ++ J) cL (IL hs m) g st)
    (hm : Match (cL.envAt k g st.data) vL.S0 st1.data) {hsC : List Strm}
    (hV1 : HintsV st1.data.dmem (own m) (ro m) (hF m) hsC)
    (hM1 : HintsMov m.dmem st1.data.dmem (hF m) hs (base, 0) (Fw m) hsC) {a : BitVec 64}
    (ha : In (hF m, 24) a ∨ InHints st1.data.dmem (hF m) hsC a) : InOuter J a := by
  have hH : (own m)[1]? = some (hF m, 24) := rfl
  have hf : SameOutside (E0 hs m).dmem st1.data.dmem (fun a =>
      (InLim (cL.envAt k g st.data) (cL.dirty ++ limOf vL.S0) a ∨ InOuter (cL.H k g st.data) a) ∨
        InOuter (allocO m 560 cW ++ J) a) := (At2H.leafFoot hA hm).mono fun a h => by
    rcases h with h | h | h
    · exact .inl (.inl h)
    · exact .inr h
    · exact .inl (.inr h)
  have hd : (st1.data.dmem.get? a).isSome := by
    rcases ha with h | h
    · obtain ⟨j, hj, e⟩ := in_off_eq h
      rw [e]
      exact hV1.sep.map (hF m, 24) (by simp [own]) j hj
    · obtain ⟨c, hc, hin⟩ := inHints_cells h
      obtain ⟨j, hj, e⟩ := in_off_eq hin
      rw [e]
      exact hV1.sep.map c (by simp [hc]) j hj
  have he : XH hs m a ∨ m.dmem.get? a = none := by
    rcases ha with h | h
    · exact .inl (.inl h)
    · exact HintsMov.erased hM1 (fun a h => .inr h) h
  refine inJ_of_frame (m0 := m) (X := XH hs m) hf he hd (pfNotR hpre hA hV1 ha) fun ⟨o, ho, hin⟩ => ?_
  simp only [allocO, List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with rfl | rfl
  · have hn := hpre.hv.sep.nw (W FRF m, stack + FRF + 8) (by simp [own])
    refine hV1.outX hH (.inl ⟨0, rfl, by decide⟩) (a := a)
      (in_wi (c' := (winBase m 560 cW, stack + cW)) ?_ hn hin) ha
    rw [winBase_eq]
    exact ⟨Nat.le_refl _, by show (W FRF m).toNat + (stack + 1312) ≤ (W FRF m).toNat + (stack + 1872 + 8); omega⟩
  · rcases ha with h | h
    · exact not_in_apart (hV1.sep.nw (hF m, 24) (by simp [own])) base_nw
        (hV1.sep.reg (hF m, 24) (by simp [own])) h hin
    · obtain ⟨c, hc, hin'⟩ := inHints_cells h
      exact not_in_apart (hV1.sep.nw c (by simp [hc])) base_nw (hV1.sep.reg c (by simp [hc])) hin' hin

end

end

end X86.Auto.FRec
