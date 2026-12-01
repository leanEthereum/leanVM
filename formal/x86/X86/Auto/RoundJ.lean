module

public import X86.Auto.RoundStep2
public import X86.Auto.RoundPSV
public import X86.Auto.HintsVMov
public import X86.Auto.ARPDefs

/-!
# `Sumcheck::round`: bytes the calls may change, as outer ranges

A byte of `ps`'s last 232 bytes or of the stream's block at a call is not data memory there or in the outer ranges `J`
(`PSV.inJ`, over the cut's footprint): `ps` and the blocks are erased at the entry, the other owned cells and the
read-only ones hold none of them.
-/

namespace X86.Auto.Rnd

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.MallocKit X86.Pilot.PushKit
  X86.Pilot.ProverTr X86.Auto.V X86.Code.F.Round_2cec2052
open X86.Pilot.Round (selfOf psOf oneP t0 t1 t2 ch0 ch1 nv sent gF someOf z0 z1 o0 o1 i0 i1 v0 v1 invR prodN c1lo c1hi)
open X86.Pilot.KeccakF (rcL rcBytes tbl)

@[expose] public section

section
variable [XHostV] [AllocModel] {k : Nat} {m : MachineData}

/-- The leaf's frame writes as the cells the views split the stack into. -/
theorem frameG (hv : PreV m) {d d' : DataMem} (hf : SameOutside d d' fun a => ∃ c ∈ [(R 112 m, 112)], In c a) :
    SameOutside d d' fun a => ∃ c ∈ [(R 112 m, 8), (R 104 m, 104)], In c a := by
  have g := geo hv
  have h0 := g.h0
  have hw0 := g.w0
  have e1 : (R 112 m).toNat = (rspOf m).toNat - 112 := toNat_below (by omega_only [h0])
  have e2 : (R 104 m).toNat = (rspOf m).toNat - 104 := toNat_below (by omega_only [h0])
  refine hf.mono fun a ⟨c, hc, h'⟩ => ?_
  rw [List.mem_singleton] at hc
  subst hc
  have n1 : (R 112 m).toNat + 112 ≤ 2 ^ 64 := by omega_only [e1, hw0, h0]
  have n2 : (R 112 m).toNat + 8 ≤ 2 ^ 64 := by omega_only [e1, hw0, h0]
  have n3 : (R 104 m).toNat + 104 ≤ 2 ^ 64 := by omega_only [e2, hw0, h0]
  simp only [In] at h'
  rw [inRange_iff n1] at h'
  simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left, In]
  rw [inRange_iff n2, inRange_iff n3]
  omega_only [h', e1, e2, h0]

/-- **A byte the call may change is not data memory or in `J`**: of `ps`'s last 232 bytes or the stream's block at
the call. -/
theorem jOrR (hv : PreV m) {J : List (BitVec 64 × Nat)} {A : Cut2H} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2H k (E0 m) 112 (OA m ++ J) A P g st)
    (hr0 : A.rs[0]? = some (17, 120)) (hr1 : A.rs[1]? = some (5, 40)) (hd : A.dirty = [(0, 0, 112), (1, 0, 40)])
    (hH : A.H k g st.data = [])
    {c0 : Rng} (hc0 : Wi c0 (psOf m, 256))
    {t : T} {ds : List (List (BitVec 64))} {d : DataMem} (hf : SameOutside st.data.dmem d fun a =>
      ∃ c ∈ [(R 112 m, 112)], In c a) (hps : Ps m t ds d) {a : BitVec 64}
    (ha : InBlk d (vS (psOf m)) 16 a ∨ ∃ c ∈ [c0], In c a) :
    d.get? a = none ∨ InOuter J a := by
  have gg := geo hv
  have h0 := gg.h0
  have hW := gg.hW
  have hpw := gg.pW
  have e1 : (R 112 m).toNat = (rspOf m).toNat - 112 := toNat_below (by omega_only [h0])
  have e2 : (R 104 m).toNat = (rspOf m).toNat - 104 := toNat_below (by omega_only [h0])
  have ⟨w1, w2⟩ := fWi hv
  have hnwP : NoWrap (psOf m) 256 := hv.toClassic.pN
  refine hps.1.inJc (c0 := c0) hc0 (iS := 3) rfl hps.2 (X := XB m) (fun a h => ?_) (R := fun a => InLim
      (A.envAt k g st.data) A.dirty a ∨
    InOuter (A.H k g st.data) a) (O := OA m) (hA.frame.mono fun a h => by
      rcases h with h | h | h
      · exact .inl (.inl h)
      · exact .inr h
      · exact .inl (.inr h)) (frameG hv hf) (I := [0, 1])
    (.cons ⟨_, rfl, ?_⟩ (.cons ⟨_, rfl, wi_refl _⟩ .nil)) (by decide) (fun a h => ?_) ha
  · rcases h with h | h
    · exact .inl (in_wi hc0 hnwP h)
    · exact .inr (.inl h)
  · show Within _ _ _ _
    unfold Within
    omega_only [e1, hW, h0]
  · have hW' : ∀ {a}, In (W 760 m, stack + 656) a →
        (∃ c, ((∃ i, (ownI m)[i]? = some c ∧ i ≠ 3) ∨ c ∈ ro m) ∧ In c a) ∨ InRange base size a :=
      fun h => .inl ⟨_, .inl ⟨0, rfl, by decide⟩, h⟩
    rcases h with (h | ⟨o, ho, h⟩) | ⟨o, ho, h⟩
    · rw [hd] at h
      obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · have hb' : (A.regions g)[0]? = some (b, sz) := hb
        rw [Cut.regions_get, hr0] at hb'
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb'
        obtain ⟨rfl, rfl⟩ := hb'
        have e17 : g 17 = rspOf m - BitVec.ofNat 64 112 := Fixed.frame (m0 := E0 m) hA.fixed
        have e17' : (g 17).toNat = (rspOf m).toNat - 112 := by rw [e17]; exact toNat_below (by omega_only [h0])
        dsimp only at h1 h2
        by_cases hlt : a.toNat < (rspOf m).toNat - 104
        · refine .inl ⟨(W 760 m, stack + 656), .inl ⟨0, rfl, by decide⟩, ?_⟩
          show InRange _ _ _
          rw [inRange_iff (by omega_only [gg.w0, hW, h0])]
          omega_only [h1, h2, e17', hW, h0, hlt]
        · refine .inl ⟨(R 104 m, 104), .inl ⟨1, rfl, by decide⟩, ?_⟩
          show InRange _ _ _
          rw [inRange_iff (by omega_only [e2, gg.w0, h0])]
          omega_only [h1, h2, e17', e2, h0, hlt]
      · have hb' : (A.regions g)[1]? = some (b, sz) := hb
        rw [Cut.regions_get, hr1] at hb'
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb'
        obtain ⟨rfl, rfl⟩ := hb'
        have hg5 : g 5 = selfOf m := Fixed.rdi (m0 := E0 m) hA.fixed
        refine .inl ⟨(selfOf m, 40), .inl ⟨4, rfl, by decide⟩, ?_⟩
        show InRange _ _ _
        rw [hg5] at h1 h2
        have hq0 := gg.q0
        rw [inRange_iff (by omega_only [hq0])]
        dsimp only at h1 h2
        omega_only [h1, h2]
    · rw [hH] at ho
      cases ho
    · simp only [OA, allocO, winBase_eq, List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl
      · refine hW' ?_
        show InRange _ _ _
        have w0 := gg.w0
        rw [inRange_iff (by omega_only [w0, hW, h0])] at h ⊢
        omega_only [h, hW, h0]
      · exact .inr h

end

end

end X86.Auto.Rnd
