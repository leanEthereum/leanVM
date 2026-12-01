module

public import X86.Auto.LinkS0j
public meta import X86.Auto.LinkTWalks

/-!
# `Mem::link` by autoproof, turn 0: the last edge's next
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
theorem slotAp2 {P : BitVec 64} {cap i j : Nat} (hN : NoWrap P (cap * 8)) (hi : i < cap) (hj : j < cap)
    (hne : i ≠ j) : Apart (P + BitVec.ofNat 64 (8 * i)) 8 (P + BitVec.ofNat 64 (8 * j)) 8 := by
  unfold Apart
  unfold NoWrap at hN
  rw [X86.Sym.toNat_add_ofNat _ _ (by omega), X86.Sym.toNat_add_ofNat _ _ (by omega)]
  omega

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

omit [AllocModel] in
theorem yEq0 : cY0 = { cL0 with heap := cL0.heap ++ [(lsS 0, .lit 8)], hregs := [] } := rfl

omit [AllocModel] in
theorem mEq0 : cM0 = { cN0 with heap := [(edS 0, .lit 8), (ciS 0, .lit 8)], hregs := [] } := rfl

variable [XHost] {k : Nat} {m : MachineData}

omit [AllocModel] in
theorem hL0 {g : Nat → BitVec 64} {d : MachineData} :
    cL0.H k g d = [((edS 0).eval (cL0.envAt k g d), 8), ((ciS 0).eval (cL0.envAt k g d), 8)] := rfl

/-- A leaf at the join after the last edge's slot: the slot given back to the outer ranges. -/
theorem leafN0 {J : List (BitVec 64 × Nat)} {g : Nat → BitVec 64} {st : MachineState} (hJ : J1 (E0 m) J)
    (hC : At2H k (E0 m) 96 (OA m ++ J) cZ0 (IZ 0 m) g st)
    (hE : ∀ i < 8, (E0 m).dmem.get? (g 31 + BitVec.ofNat 64 i) = none) {cs : List (SBool × Bool)} {S S0 : SState}
    (hok : nextOkH [] cZ0 cN0 S0 = true) (hS : S = S0)
    (hx : ∀ st' : MachineState, (lsS 0).eval (cN0.envAt k (edgeG [] cZ0 cN0 S (cZ0.envAt k g st.data)) st'.data) =
      g 31)
    (hP : ∀ st' : MachineState, Match (cZ0.envAt k g st.data) S st'.data → CondsOk (cZ0.envAt k g st.data) cs →
      IM 0 m (edgeG [] cZ0 cN0 S (cZ0.envAt k g st.data)) st'.data) :
    ∀ st', Leaf.Holds (cZ0.envAt k g st.data) k ⟨cs, S, .at cN0.i⟩ st' →
      Eventually (stepX) (fun st => ∃ J, J1 (E0 m) J ∧ ∃ g, At2H k (E0 m) 96 (OA m ++ J) cM0 (IM 0 m) g st)
        st' := by
  subst hS
  refine leafToH hC hok fun st' hm hc => ⟨fun q hq => ?_, hP st' hm hc, fun hB => ?_⟩
  · rw [show cN0.hregs = [] from rfl] at hq
    cases hq
  have hD := At2H.heapToOut hB rfl (T := [(edS 0, .lit 8), (ciS 0, .lit 8)]) (e := (lsS 0, .lit 8))
    (x := g 31) (l := 8) rfl (by rw [hx st']; rfl) (by decide +kernel)
  rw [← mEq0, List.append_assoc] at hD
  refine ⟨_, hJ.append (J1.bytes fun i hi => ?_), _, hD⟩
  exact hE i hi

/-- **The last edge's slot**: a heap range, carved. -/
theorem carveL0 (hpre : Pre m) {J : List (BitVec 64 × Nat)} {g : Nat → BitVec 64}
    {st : MachineState} (hJ : J1 (E0 m) J) (hA : At2H k (E0 m) 96 (OA m ++ J) cL0 (IL 0 m) g st) :
    ∃ J, J1 (E0 m) J ∧ ∃ g, At2H k (E0 m) 96 (OA m ++ J) cZ0 (IZ 0 m) g st := by
  have hM := hpre.1.memAt
  obtain ⟨⟨he, h23, h27, h32, h34⟩, hne, h30⟩ := id hA.p
  replace h23 : (g 23).toNat = iOf m 0 := h23
  replace h27 : (g 27).toNat = (mC m 0).ned := h27
  replace h32 : g 32 = ptrAt st.data.dmem (at' (MOf m) 80) := h32
  replace h34 : g 34 = ptrAt st.data.dmem (at' (MOf m) 56) := h34
  replace h30 : (g 30).toNat = ((mD m 0).chains (iOf m 0)).2 := h30
  have hok := okT hpre (t := 0) (by decide)
  have hed32 := ok_ned hok
  have hned := mC_ned m 0
  have hile := iOf_le hok
  have hn32 := ok_nch hok
  have hiC : iOf m 0 < (mC m 0).nch := by
    have h := ok_iC hok
    rw [← lkI_A] at h
    exact h
  have hlastlt : ((mD m 0).chains (iOf m 0)).2 = noEdge ∨ ((mD m 0).chains (iOf m 0)).2 < (mC m 0).ned := by
    have h := ok_last hok (y := yOf m 0)
    rw [← lkI_A (mOf m 0) (xOf m 0)] at h
    exact h
  have hlt : ((mD m 0).chains (iOf m 0)).2 < (mC m 0).ned := by
    rcases hlastlt with h | h
    · exact absurd h hne
    · exact h
  have hlenC : lenAt st.data.dmem (at' (MOf m) 56) = (mC m 0).nch := by
    show _ = (mD m 0).nch
    rw [← he.dec]
    rfl
  have hlenE : lenAt st.data.dmem (at' (MOf m) 80) = (mC m 0).ned + 1 := by
    show _ = (mD m 0).ned
    rw [← he.dec]
    rfl
  have hic : iOf m 0 < capAt st.data.dmem (at' (MOf m) 56) := by
    have := he.inv.chains.le
    omega
  have hjc : (mC m 0).ned < capAt st.data.dmem (at' (MOf m) 80) := by
    have := he.inv.edges.le
    omega
  have hlc : ((mD m 0).chains (iOf m 0)).2 < capAt st.data.dmem (at' (MOf m) 80) := by omega
  obtain ⟨hbe, hwe⟩ := slotIn2 he.inv (o := 80) (i := ((mD m 0).chains (iOf m 0)).2) (kb := 3)
    (.inr ⟨rfl, rfl⟩) hlc
  have hg27 : g 27 = BitVec.ofNat 64 (mC m 0).ned :=
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat]; omega)
  have hg30 : g 30 = BitVec.ofNat 64 ((mD m 0).chains (iOf m 0)).2 :=
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat]; omega)
  have hxe : (edS 0).eval (cL0.envAt k g st.data) =
      ptrAt st.data.dmem (at' (MOf m) 80) + BitVec.ofNat 64 (8 * (mC m 0).ned) := by
    simp only [edS, Sym.eval, BinOp.apply, vars_envAt, low_W64, ext_W64]
    rw [show g (gv 0 32) = ptrAt st.data.dmem (at' (MOf m) 80) from h32,
      show g (gv 0 27) = BitVec.ofNat 64 (mC m 0).ned from hg27]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, Width.bits]
    omega
  have hxc : (ciS 0).eval (cL0.envAt k g st.data) =
      ptrAt st.data.dmem (at' (MOf m) 56) + BitVec.ofNat 64 (8 * iOf m 0) := by
    simp only [ciS, Sym.eval, BinOp.apply, UnOp.apply, vars_envAt, low_W64, ext_W64]
    rw [show g (gv 0 34) = ptrAt st.data.dmem (at' (MOf m) 56) from h34]
    congr 1
    apply BitVec.eq_of_toNat_eq
    have ht := trunc_toNat (g (gv 0 23))
    have h23' : (g (gv 0 23)).toNat = iOf m 0 := h23
    simp only [UnOp.apply] at ht
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, Width.bits]
    omega
  have hxl : ptrAt st.data.dmem (at' (MOf m) 80) + BitVec.ofNat 64 (8 * ((mD m 0).chains (iOf m 0)).2) =
      g 32 + g 30 * 8 := by
    rw [hg30, show g 32 = ptrAt st.data.dmem (at' (MOf m) 80) from h32]
    congr 1
    bv_omega
  obtain ⟨cn, cm, cO, cF, cH, cE⟩ := slotOK hpre he (List.mem_of_getElem? hbe) hwe (by decide)
  obtain ⟨hbc, hwc⟩ := slotIn2 he.inv (o := 56) (i := iOf m 0) (kb := 2) (.inl ⟨rfl, rfl⟩) hic
  have hbE := slotIn2 he.inv (o := 80) (i := (mC m 0).ned) (kb := 3) (.inr ⟨rfl, rfl⟩) hjc
  obtain ⟨-, -, -, vNe, -, -⟩ := he.inv.edges.own (show capAt st.data.dmem (at' (MOf m) 80) ≠ 0 by omega)
  have hO := At2H.outToHeap hA rfl hJ.2 (e := (lsS 0, .lit 8))
    (x := ptrAt st.data.dmem (at' (MOf m) 80) + BitVec.ofNat 64 (8 * ((mD m 0).chains (iOf m 0)).2)) (l := 8)
    (by rw [hxl]; rfl) cn cm (fun _ o ho => cO o ho)
    (fun y hy => by
      rw [hL0, List.mem_cons, List.mem_singleton] at hy
      rcases hy with rfl | rfl
      · rw [hxe]
        exact .inr (.inr (slotAp2 vNe hjc hlc (by omega)))
      · rw [hxc]
        exact sepH_symm (slotAp he.inv hic hlc))
    (fun r b n hb => by
      have hb' : [(g 17, 104), (g 5, 144)][r]? = some (b, n) := hb
      rcases r with _ | _ | r <;> simp at hb' <;> obtain ⟨rfl, rfl⟩ := hb'
      · rw [hA.fixed.base_eq]; exact .inr (.inr (apart_symm cF))
      · rw [show g 5 = MOf m from hA.fixed.regs .rdi]; exact .inr (.inr (apart_symm cH))) hA.p
  rw [← yEq0] at hO
  have hC := At2H.carveH hO 31 8 2 (lsS 0) (B := cZ0) (P' := IZ 0 m) lsOk0
    (y := (ptrAt st.data.dmem (at' (MOf m) 80) + BitVec.ofNat 64 (8 * ((mD m 0).chains (iOf m 0)).2), 8))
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
