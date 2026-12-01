module

public import X86.Auto.LinkS0j
public import X86.Auto.ViewSlots
public meta import X86.Auto.LinkTWalks

/-!
# `Mem::link` by autoproof: the last edge's next
The chain has a last edge: its slot (`lsS`) becomes a heap range beside the other two and is carved; the walk
writes the new edge's index into its `next`; at the join the slot is given back (`Ef.vec`).
-/

namespace X86.Auto.Link

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.ExecPages X86.Pilot.PushKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsCuts
open X86.Pilot.ExecScalarsMemSpec X86.Pilot.ExecScalarsLink X86.Pilot.PBits X86.Pilot.ExecScalarsRead
open X86.Pilot.ExecScalarsCongr X86.Code.F.Link_365d34c1 X86.Auto.LinkT

@[expose] public section

variable [AllocModel]

omit [AllocModel] in
theorem sepH_symm {a b : BitVec 64} {n m : Nat} (h : SepH a n b m) : SepH b m a n := by
  unfold SepH at *
  rcases h with h | h | h
  · exact .inr (.inl h)
  · exact .inl h
  · exact .inr (.inr (apart_symm h))

/-- The last edge's slot carved (31). -/
def IZ (t : Nat) (m : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  IL t m g d ∧ g (gv t 31) = ptrAt d.dmem (at' (MOf m) 80) + BitVec.ofNat 64 (8 * ((mD m t).chains (iOf m t)).2)

attribute [local irreducible] mOf

per_turn [0, 1] shift 20 in
omit [AllocModel] in
theorem yEqₜ : cYₜ = { cLₜ with heap := cLₜ.heap ++ [(lsS tₜ, .lit 8)], hregs := [] } := rfl

per_turn [0, 1] shift 20 in
omit [AllocModel] in
theorem mEqₜ : cMₜ = { cNₜ with heap := [(edS tₜ, .lit 8), (ciS tₜ, .lit 8)], hregs := [] } := rfl

variable [XHostV] {k : Nat} {m : MachineData}

per_turn [0, 1] shift 20 in
omit [AllocModel] in
theorem hLₜ {g : Nat → BitVec 64} {d : MachineData} :
    cLₜ.H k g d = [((edS tₜ).eval (cLₜ.envAt k g d), 8), ((ciS tₜ).eval (cLₜ.envAt k g d), 8)] := rfl

per_turn [0, 1] shift 20 in
/-- A leaf at the join after the last edge's slot: the slot given back to the outer ranges. -/
theorem leafNₜ {J : List (BitVec 64 × Nat)} {g : Nat → BitVec 64} {st : MachineState} (hJ : J1 (E0 m) J)
    (hC : At2H k (E0 m) 96 (OA m ++ J) cZₜ (IZ tₜ m) g st)
    (hE : ∀ i < 8, (E0 m).dmem.get? (g gₜ(31) + BitVec.ofNat 64 i) = none) {cs : List (SBool × Bool)} {S S0 : SState}
    (hok : nextOkH [] cZₜ cNₜ S0 = true) (hS : S = S0)
    (hx : ∀ st' : MachineState, (lsS tₜ).eval (cNₜ.envAt k (edgeG [] cZₜ cNₜ S (cZₜ.envAt k g st.data)) st'.data) =
      g gₜ(31))
    (hP : ∀ st' : MachineState, Match (cZₜ.envAt k g st.data) S st'.data → CondsOk (cZₜ.envAt k g st.data) cs →
      IM tₜ m (edgeG [] cZₜ cNₜ S (cZₜ.envAt k g st.data)) st'.data) :
    ∀ st', Leaf.Holds (cZₜ.envAt k g st.data) k ⟨cs, S, .at cNₜ.i⟩ st' →
      Eventually (stepX) (fun st => ∃ J, J1 (E0 m) J ∧ ∃ g, At2H k (E0 m) 96 (OA m ++ J) cMₜ (IM tₜ m) g st)
        st' := by
  subst hS
  refine leafToH hC hok fun st' hm hc => ⟨fun q hq => ?_, hP st' hm hc, fun hB => ?_⟩
  · rw [show cNₜ.hregs = [] from rfl] at hq
    cases hq
  have hD := At2H.heapToOut hB rfl (T := [(edS tₜ, .lit 8), (ciS tₜ, .lit 8)]) (e := (lsS tₜ, .lit 8))
    (x := g gₜ(31)) (l := 8) rfl (by rw [hx st']; rfl) (by decide +kernel)
  rw [← mEqₜ, List.append_assoc] at hD
  refine ⟨_, hJ.append (J1.bytes fun i hi => ?_), _, hD⟩
  exact hE i hi

per_turn [0, 1] shift 20 in
/-- **The last edge's slot**: a heap range, carved. -/
theorem carveLₜ (hpre : Pre m) {J : List (BitVec 64 × Nat)} {g : Nat → BitVec 64}
    {st : MachineState} (hJ : J1 (E0 m) J) (hA : At2H k (E0 m) 96 (OA m ++ J) cLₜ (IL tₜ m) g st) :
    ∃ J, J1 (E0 m) J ∧ ∃ g, At2H k (E0 m) 96 (OA m ++ J) cZₜ (IZ tₜ m) g st := by
  have hM := hpre.1.memAt
  obtain ⟨⟨he, h23, h27, h32, h34⟩, hne, h30⟩ := id hA.p
  replace h23 : (g gₜ(23)).toNat = iOf m tₜ := h23
  replace h27 : (g gₜ(27)).toNat = (mC m tₜ).ned := h27
  replace h32 : g gₜ(32) = ptrAt st.data.dmem (at' (MOf m) 80) := h32
  replace h34 : g gₜ(34) = ptrAt st.data.dmem (at' (MOf m) 56) := h34
  replace h30 : (g gₜ(30)).toNat = ((mD m tₜ).chains (iOf m tₜ)).2 := h30
  have hok := okT hpre (t := tₜ) (by decide)
  have hed32 := ok_ned hok
  have hned := mC_ned m tₜ
  have hile := iOf_le hok
  have hn32 := ok_nch hok
  have hiC : iOf m tₜ < (mC m tₜ).nch := by
    have h := ok_iC hok
    rw [← lkI_A] at h
    exact h
  have hlastlt : ((mD m tₜ).chains (iOf m tₜ)).2 = noEdge ∨ ((mD m tₜ).chains (iOf m tₜ)).2 < (mC m tₜ).ned := by
    have h := ok_last hok (y := yOf m tₜ)
    rw [← lkI_A (mOf m tₜ) (xOf m tₜ)] at h
    exact h
  have hlt : ((mD m tₜ).chains (iOf m tₜ)).2 < (mC m tₜ).ned := by
    rcases hlastlt with h | h
    · exact absurd h hne
    · exact h
  have hlenC : lenAt st.data.dmem (at' (MOf m) 56) = (mC m tₜ).nch := by
    show _ = (mD m tₜ).nch
    rw [← he.dec]
    rfl
  have hlenE : lenAt st.data.dmem (at' (MOf m) 80) = (mC m tₜ).ned + 1 := by
    show _ = (mD m tₜ).ned
    rw [← he.dec]
    rfl
  have hic : iOf m tₜ < capAt st.data.dmem (at' (MOf m) 56) := by
    have := he.inv.chains.le
    omega
  have hjc : (mC m tₜ).ned < capAt st.data.dmem (at' (MOf m) 80) := by
    have := he.inv.edges.le
    omega
  have hlc : ((mD m tₜ).chains (iOf m tₜ)).2 < capAt st.data.dmem (at' (MOf m) 80) := by omega
  obtain ⟨hbe, hwe⟩ := slotIn2 he.inv (o := 80) (i := ((mD m tₜ).chains (iOf m tₜ)).2) (kb := 3)
    (.inr ⟨rfl, rfl⟩) hlc
  have hg27 : g gₜ(27) = BitVec.ofNat 64 (mC m tₜ).ned :=
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat]; omega)
  have hg30 : g gₜ(30) = BitVec.ofNat 64 ((mD m tₜ).chains (iOf m tₜ)).2 :=
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat]; omega)
  have hxe : (edS tₜ).eval (cLₜ.envAt k g st.data) =
      ptrAt st.data.dmem (at' (MOf m) 80) + BitVec.ofNat 64 (8 * (mC m tₜ).ned) := by
    simp only [edS, Sym.eval, BinOp.apply, vars_envAt, low_W64, ext_W64]
    rw [show g (gv tₜ 32) = ptrAt st.data.dmem (at' (MOf m) 80) from h32,
      show g (gv tₜ 27) = BitVec.ofNat 64 (mC m tₜ).ned from hg27]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, Width.bits]
    omega
  have hxc : (ciS tₜ).eval (cLₜ.envAt k g st.data) =
      ptrAt st.data.dmem (at' (MOf m) 56) + BitVec.ofNat 64 (8 * iOf m tₜ) := by
    simp only [ciS, Sym.eval, BinOp.apply, UnOp.apply, vars_envAt, low_W64, ext_W64]
    rw [show g (gv tₜ 34) = ptrAt st.data.dmem (at' (MOf m) 56) from h34]
    congr 1
    apply BitVec.eq_of_toNat_eq
    have ht := trunc_toNat (g (gv tₜ 23))
    have h23' : (g (gv tₜ 23)).toNat = iOf m tₜ := h23
    simp only [UnOp.apply] at ht
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, Width.bits]
    omega
  have hxl : ptrAt st.data.dmem (at' (MOf m) 80) + BitVec.ofNat 64 (8 * ((mD m tₜ).chains (iOf m tₜ)).2) =
      g gₜ(32) + g gₜ(30) * 8 := by
    rw [hg30, show g gₜ(32) = ptrAt st.data.dmem (at' (MOf m) 80) from h32]
    congr 1
    bv_omega
  obtain ⟨cn, cm, cO, cF, cH, cE⟩ := slotOK hpre he (List.mem_of_getElem? hbe) hwe (by decide)
  obtain ⟨hbc, hwc⟩ := slotIn2 he.inv (o := 56) (i := iOf m tₜ) (kb := 2) (.inl ⟨rfl, rfl⟩) hic
  have hbE := slotIn2 he.inv (o := 80) (i := (mC m tₜ).ned) (kb := 3) (.inr ⟨rfl, rfl⟩) hjc
  obtain ⟨-, -, -, vNe, -, -⟩ := he.inv.edges.own (show capAt st.data.dmem (at' (MOf m) 80) ≠ 0 by omega)
  have hO := At2H.outToHeap hA rfl hJ.2 (e := (lsS tₜ, .lit 8))
    (x := ptrAt st.data.dmem (at' (MOf m) 80) + BitVec.ofNat 64 (8 * ((mD m tₜ).chains (iOf m tₜ)).2)) (l := 8)
    (by rw [hxl]; rfl) cn cm (fun _ o ho => cO o ho)
    (fun y hy => by
      rw [hLₜ, List.mem_cons, List.mem_singleton] at hy
      rcases hy with rfl | rfl
      · rw [hxe]
        exact V.slots_ap vNe vNe hjc hlc (.inl ⟨rfl, by omega⟩)
      · rw [hxc]
        exact sepH_symm (slotAp he.inv hic hlc))
    (fun r b n hb => by
      have hb' : [(g 17, 104), (g 5, 144)][r]? = some (b, n) := hb
      rcases r with _ | _ | r <;> simp at hb' <;> obtain ⟨rfl, rfl⟩ := hb'
      · rw [hA.fixed.base_eq]; exact .inr (.inr (apart_symm cF))
      · rw [show g 5 = MOf m from hA.fixed.regs .rdi]; exact .inr (.inr (apart_symm cH))) hA.p
  rw [← yEqₜ] at hO
  have hC := At2H.carveH hO gₜ(31) 8 2 (lsS tₜ) (B := cZₜ) (P' := IZ tₜ m) lsOkₜ
    (y := (ptrAt st.data.dmem (at' (MOf m) 80) + BitVec.ofNat 64 (8 * ((mD m tₜ).chains (iOf m tₜ)).2), 8))
    (by rw [hxl]; rfl) (by
      auto_ghosts
      rw [hxl]
      exact ⟨Nat.le_refl _, Nat.le_refl _⟩) (by
      refine ⟨?_, ?_⟩
      · auto_ghosts
        exact hA.p
      · auto_ghosts
        exact hxl.symm)
  exact ⟨_, hJ.filter _, _, hC⟩

end

end X86.Auto.Link
