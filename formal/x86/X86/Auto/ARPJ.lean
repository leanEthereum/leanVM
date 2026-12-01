module

public import X86.Auto.ARPLoop
public import X86.Auto.HintsVMov

/-!
# `add_round_poly`: bytes the calls may change, as outer ranges

A byte of `self`'s last 232 or of the stream's block at a call is not data memory there or in the outer ranges `J`
(`inJ_of_frame` over the cut's footprint): erased or not data memory at the entry (the stream's move), outside the
window, the registry and the coefficients (the views).
-/

namespace X86.Auto.ARP

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.MallocKit X86.Pilot.PushKit
  X86.Pilot.ProverTr X86.Auto.V X86.Code.F.Add_round_poly_7884dce4
open X86.Pilot.RoundPoly (selfOf xsP nOf vOf eqOf t0 doneL fixOf)

@[expose] public section

section
variable [XHostV] [AllocModel] {k : Nat} {m : MachineData}

/-- A byte of region 0's dirty bytes (the frame below the return slot) is in the window. -/
theorem inLimWin (hv : PreV m) {J : List (BitVec 64 × Nat)} {A : Cut2H}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2H k (E0 m) 48 (OA m ++ J) A P g st) (hr : A.rs[0]? = some (17, 56)) {a : BitVec 64}
    (h : InLim (A.envAt k g st.data) [(0, 0, 48)] a) : In (W 648 m, stack + 656) a := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  obtain rfl := List.mem_singleton.mp hq
  have hb' : (A.regions g)[0]? = some (b, sz) := hb
  rw [Cut.regions_get, hr] at hb'
  simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb'
  obtain ⟨rfl, rfl⟩ := hb'
  have e := Fixed.frame hA.fixed
  obtain ⟨hW, h0, w0, -⟩ := geoV hv
  have hF : (rspOf m - BitVec.ofNat 64 48).toNat = (rspOf m).toNat - 48 := toNat_below (by omega_only [h0])
  have e' : (g 17).toNat = (rspOf m).toNat - 48 := by
    rw [show g 17 = rspOf m - BitVec.ofNat 64 48 from e, hF]
  show InRange _ _ _
  rw [inRange_iff (by omega_only [w0])]
  dsimp only at h1 h2
  omega_only [h1, h2, e', hW, h0]

/-- **A byte the call may change is not data memory or in `J`**: of `self`'s last 232 bytes or the stream's block
at the call (the cut's state but the frame). -/
theorem jOr (hv : PreV m) {J : List (BitVec 64 × Nat)} {A : Cut2H}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2H k (E0 m) 48 (OA m ++ J) A P g st) (hr : A.rs[0]? = some (17, 56)) (hd : A.dirty = [(0, 0, 48)])
    (hH : A.H k g st.data = [(xsP m, 16 * nOf m)]) {d : DataMem} {ds : List (List (BitVec 64))}
    (hf : SameOutside st.data.dmem d fun a => ∃ c ∈ [(fb (E0 m) 48, 48)], In c a) (hps : Ps m ds d)
    {a : BitVec 64} (ha : InBlk d (vOf m) 16 a ∨ ∃ c ∈ [(selfOf m + BitVec.ofNat 64 24, 232)], In c a) :
    d.get? a = none ∨ InOuter J a := by
  have hw := frWi hv
  have hw2 := hw.2
  dsimp only at hw2
  refine hps.1.inJ (iS := 1) rfl hps.2 (fun _ h => h) (R := fun a => InLim (A.envAt k g st.data) A.dirty a ∨
    InOuter (A.H k g st.data) a) (O := OA m) (hA.frame.mono fun a h => by
      rcases h with h | h | h
      · exact .inl (.inl h)
      · exact .inr h
      · exact .inl (.inr h)) hf (I := [0])
    (.cons ⟨_, rfl, ⟨hw.1, by dsimp only; omega_only [hw2]⟩⟩ .nil) (by decide) (fun a h => ?_) ha
  have hW : ∀ {a}, In (W 648 m, stack + 656) a →
      (∃ c, ((∃ i, (own m)[i]? = some c ∧ i ≠ 1) ∨ c ∈ ro m) ∧ In c a) ∨ InRange base size a :=
    fun h => .inl ⟨_, .inl ⟨0, rfl, by decide⟩, h⟩
  rcases h with (h | ⟨o, ho, h⟩) | ⟨o, ho, h⟩
  · rw [hd] at h
    exact hW (inLimWin hv hA hr h)
  · rw [hH, List.mem_singleton] at ho
    subst ho
    exact .inl ⟨_, .inr (by simp [ro]), h⟩
  · simp only [OA, allocO, winBase_eq, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl
    · refine hW ?_
      have w0 := (geoV hv).w0
      show InRange _ _ _
      rw [inRange_iff (by omega_only [w0])] at h ⊢
      omega_only [h]
    · exact .inr h

end

end

end X86.Auto.ARP
