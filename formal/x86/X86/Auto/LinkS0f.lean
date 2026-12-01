module

public import X86.Auto.LinkS0e
public meta import X86.Auto.LinkTWalks

/-!
# `Mem::link` by autoproof, turn 0: the new chain's slot
Back at the chains' block (`IS`): the slot after the last chain (`chS`) becomes a heap range, is carved, and the walk
writes `(NO_EDGE, NO_EDGE)` into it and the chains' length; at the join the slot is given back (`Ef.vec`).
-/

namespace X86.Auto.Link

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.ExecPages X86.Pilot.PushKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsCuts
open X86.Pilot.ExecScalarsMemSpec X86.Pilot.ExecScalarsLink X86.Pilot.PBits X86.Pilot.ExecScalarsRead
open X86.Pilot.ExecScalarsCongr X86.Code.F.Link_365d34c1 X86.Auto.LinkT

@[expose] public section

variable [AllocModel]

/-- The new chain's slot carved (26). -/
def IQ (t : Nat) (m : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  IS t m g d ∧ g (gv t 26) = ptrAt d.dmem (at' (MOf m) 56) + BitVec.ofNat 64 (8 * (mOf m t).nch)

omit [AllocModel] in
theorem pEq0 : cP0 = { cS0 with heap := cS0.heap ++ [(chS 0, .lit 8)], hregs := [] } := rfl

omit [AllocModel] in
theorem fEq0 : cT0 = { cF0 with heap := [], hregs := [] } := rfl

/-- **Slot `i` of the chains or edges** (below the capacity) lies in the vector's block. -/
theorem slotIn {d : DataMem} {M : BitVec 64} (hI : MemInv d M) {o i : Nat} (ho : o = 56 ∨ o = 80)
    (hic : i < capAt d (at' M o)) :
    ∃ b ∈ memBlocks d M, Within (ptrAt d (at' M o) + BitVec.ofNat 64 (8 * i)) 8 b.1 b.2 := by
  have hvec : VecAt d (at' M o) 8 := by
    rcases ho with rfl | rfl
    · exact hI.chains
    · exact hI.edges
  have hc0 : capAt d (at' M o) ≠ 0 := by omega
  obtain ⟨-, -, -, vN, -, -⟩ := hvec.own hc0
  have hv : vblk d (at' M o) 8 = (ptrAt d (at' M o), capAt d (at' M o) * 8) := by
    unfold vblk blkAt
    simp only [hc0, ↓reduceIte]
  have hmem : vblk d (at' M o) 8 ∈ memBlocks d M := by
    rcases ho with rfl | rfl
    · exact List.mem_of_getElem? (mb_ch d M)
    · exact List.mem_of_getElem? (mb_ed d M)
  refine ⟨_, hmem, ?_⟩
  rw [hv]
  unfold Within
  unfold NoWrap at vN
  have hsN : (ptrAt d (at' M o) + BitVec.ofNat 64 (8 * i)).toNat = (ptrAt d (at' M o)).toNat + 8 * i :=
    X86.Sym.toNat_add_ofNat _ _ (by omega)
  rw [hsN]
  dsimp only
  omega

omit [AllocModel] in
/-- A leaf's writes in two ranges of two regions. -/
theorem inLim_two {env : Env} {r1 lo1 hi1 r2 lo2 hi2 : Nat} {b1 b2 : BitVec 64} {s1 s2 : Nat}
    (h1 : env.regions[r1]? = some (b1, s1)) (h2 : env.regions[r2]? = some (b2, s2)) {a : BitVec 64}
    (h : InLim env [(r1, lo1, hi1), (r2, lo2, hi2)] a) :
    (b1.toNat + lo1 ≤ a.toNat ∧ a.toNat < b1.toNat + hi1) ∨
      (b2.toNat + lo2 ≤ a.toNat ∧ a.toNat < b2.toNat + hi2) := by
  obtain ⟨q, hq, b', sz', hb', e1, e2⟩ := h
  rcases List.mem_cons.mp hq with rfl | hq
  · rw [h1, Option.some.injEq, Prod.mk.injEq] at hb'
    obtain ⟨rfl, rfl⟩ := hb'
    exact .inl ⟨e1, e2⟩
  · rw [List.mem_singleton] at hq
    subst hq
    rw [h2, Option.some.injEq, Prod.mk.injEq] at hb'
    obtain ⟨rfl, rfl⟩ := hb'
    exact .inr ⟨e1, e2⟩

variable [XHost] {k : Nat} {m : MachineData}

/-- A leaf at the join after the chain's slot: the slot given back to the outer ranges. -/
theorem leafF0 {J : List (BitVec 64 × Nat)} {g : Nat → BitVec 64} {st : MachineState} (hJ : J1 (E0 m) J)
    (hC : At2H k (E0 m) 96 (OA m ++ J) cQ0 (IQ 0 m) g st)
    (hE : ∀ i < 8, (E0 m).dmem.get? (g 26 + BitVec.ofNat 64 i) = none) {cs : List (SBool × Bool)} {S S0 : SState}
    (hok : nextOkH [] cQ0 cF0 S0 = true) (hS : S = S0)
    (hx : ∀ st' : MachineState,
      (chS 0).eval (cF0.envAt k (edgeG [] cQ0 cF0 S (cQ0.envAt k g st.data)) st'.data) = g 26)
    (hP : ∀ st' : MachineState, Match (cQ0.envAt k g st.data) S st'.data → CondsOk (cQ0.envAt k g st.data) cs →
      IF 0 m (edgeG [] cQ0 cF0 S (cQ0.envAt k g st.data)) st'.data) :
    ∀ st', Leaf.Holds (cQ0.envAt k g st.data) k ⟨cs, S, .at cF0.i⟩ st' →
      Eventually (stepX) (fun st => ∃ J, J1 (E0 m) J ∧ ∃ g, At2H k (E0 m) 96 (OA m ++ J) cT0 (IF 0 m) g st)
        st' := by
  subst hS
  refine leafToH hC hok fun st' hm hc => ⟨fun q hq => ?_, hP st' hm hc, fun hB => ?_⟩
  · rw [show cF0.hregs = [] from rfl] at hq
    cases hq
  have hD := At2H.heapToOut hB rfl (T := []) (e := (chS 0, .lit 8))
    (x := g 26) (l := 8) rfl (by rw [hx st']; rfl) (by decide +kernel)
  rw [← fEq0, List.append_assoc] at hD
  refine ⟨_, hJ.append (J1.bytes fun i hi => ?_), _, hD⟩
  exact hE i hi

/-- **The chain's new slot**: from the chains' block loaded to the join, the slot given back. -/
theorem stepS0 (hp : Placed code k) (hpre : Pre m) {J : List (BitVec 64 × Nat)} {g : Nat → BitVec 64}
    {st : MachineState} (hJ : J1 (E0 m) J) (hA : At2H k (E0 m) 96 (OA m ++ J) cS0 (IS 0 m) g st) :
    Eventually (stepX) (fun st => ∃ J, J1 (E0 m) J ∧ ∃ g, At2H k (E0 m) 96 (OA m ++ J) cT0 (IF 0 m) g st) st := by
  have hM := hpre.1.memAt
  obtain ⟨⟨he, h23, hi, h25, hroom⟩, h33⟩ := id hA.p
  replace h25 : (g 25).toNat = (mOf m 0).nch := h25
  have hn32 := ok_nch (okT hpre (t := 0) (by decide))
  have hlen : lenAt st.data.dmem (at' (MOf m) 56) = (mOf m 0).nch := by rw [← mB_nch, ← he.dec]; rfl
  have hic : (mOf m 0).nch < capAt st.data.dmem (at' (MOf m) 56) := by rw [← hlen]; exact hroom
  obtain ⟨b, hb, hw⟩ := slotIn he.inv (o := 56) (.inl rfl) hic
  have hg25 : g 25 = BitVec.ofNat 64 (mOf m 0).nch :=
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat]; omega)
  have hxe : ptrAt st.data.dmem (at' (MOf m) 56) + BitVec.ofNat 64 (8 * (mOf m 0).nch) = g 33 + g 25 * 8 := by
    rw [hg25, show g 33 = ptrAt st.data.dmem (at' (MOf m) 56) from h33]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, show (8 : BitVec 64).toNat = 8 from rfl]
    omega
  obtain ⟨cn, cm, cO, cF, cH, cE⟩ := slotOK hpre he hb hw (by decide)
  have hO := At2H.outToHeap hA rfl hJ.2 (e := (chS 0, .lit 8))
    (x := ptrAt st.data.dmem (at' (MOf m) 56) + BitVec.ofNat 64 (8 * (mOf m 0).nch)) (l := 8)
    (by rw [hxe]; rfl) cn cm (fun _ o ho => cO o ho) (fun y hy => by cases hy)
    (fun r b n hb => by
      have hb' : [(g 17, 104), (g 5, 144)][r]? = some (b, n) := hb
      rcases r with _ | _ | r <;> simp at hb' <;> obtain ⟨rfl, rfl⟩ := hb'
      · rw [hA.fixed.base_eq]; exact .inr (.inr (apart_symm cF))
      · rw [show g 5 = MOf m from hA.fixed.regs .rdi]; exact .inr (.inr (apart_symm cH))) hA.p
  rw [← pEq0] at hO
  have hC := At2H.carveH hO 26 8 0 (chS 0) (B := cQ0) (P' := IQ 0 m) chOk0
    (y := (ptrAt st.data.dmem (at' (MOf m) 56) + BitVec.ofNat 64 (8 * (mOf m 0).nch), 8)) (by rw [hxe]; rfl) (by
      auto_ghosts
      rw [hxe]
      exact ⟨Nat.le_refl _, Nat.le_refl _⟩) (by
      refine ⟨?_, ?_⟩
      · auto_ghosts
        exact hA.p
      · auto_ghosts
        exact hxe.symm)
  obtain ⟨⟨⟨he1, h231, hi1, h251, hroom1⟩, h331⟩, h261⟩ := id hC.p
  replace h251 : (carveG cP0 cQ0 26 (chS 0) (cP0.envAt k g st.data) 25).toNat = (mOf m 0).nch := h251
  replace h261 : carveG cP0 cQ0 26 (chS 0) (cP0.envAt k g st.data) 26 =
      ptrAt st.data.dmem (at' (MOf m) 56) + BitVec.ofNat 64 (8 * (mOf m 0).nch) := h261
  have hMn : (MOf m).toNat + 144 ≤ 2 ^ 64 := hM.hNw
  have e72 : (at' (MOf m) 72).toNat = (MOf m).toNat + 72 := by
    unfold at'
    exact X86.Sym.toNat_add_ofNat _ _ (by omega)
  have hb1 : (cQ0.regions (carveG cP0 cQ0 26 (chS 0) (cP0.envAt k g st.data)))[1]? = some (MOf m, 144) := by
    rw [Cut.regions_get]
    show some (_, 144) = _
    rw [show carveG cP0 cQ0 26 (chS 0) (cP0.envAt k g st.data) 5 = MOf m from hC.fixed.regs .rdi]
  have hb2 : (cQ0.regions (carveG cP0 cQ0 26 (chS 0) (cP0.envAt k g st.data)))[2]? =
      some (ptrAt st.data.dmem (at' (MOf m) 56) + BitVec.ofNat 64 (8 * (mOf m 0).nch), 8) := by
    rw [Cut.regions_get]
    show some (_, 8) = _
    rw [h261]
  have hE : ∀ i < 8, (E0 m).dmem.get? (carveG cP0 cQ0 26 (chS 0) (cP0.envAt k g st.data) 26 + BitVec.ofNat 64 i) =
      none := fun i hi => by rw [h261]; exact cE i hi
  have hx : ∀ st' : MachineState, (chS 0).eval (cF0.envAt k (edgeG [] cQ0 cF0 wQ0.S0
      (cQ0.envAt k (carveG cP0 cQ0 26 (chS 0) (cP0.envAt k g st.data)) st.data)) st'.data) =
      carveG cP0 cQ0 26 (chS 0) (cP0.envAt k g st.data) 26 := fun st' => by
    simp only [chS, Sym.eval, BinOp.apply, vars_envAt, low_W64, ext_W64]
    auto_ghosts
  refine hC.walk hp wQ0 (by walk_ret) ?_
  auto_leaves (fail "no return")
    (refine leafF0 (hJ.filter _) hC hE qfOk0 rfl hx fun st' hm hcd => ?_
     have hsame := hm.sameOutside_within hC.wf (writesWithin_limOf _)
     have hnwS : NoWrap (ptrAt st.data.dmem (at' (MOf m) 56) + BitVec.ofNat 64 (8 * (mOf m 0).nch)) 8 := cn
     have hf : SameOutside st.data.dmem st'.data.dmem fun q => Link.Win m q \/
         InRange (ptrAt st.data.dmem (at' (MOf m) 56) + BitVec.ofNat 64 (8 * (mOf m 0).nch)) 8 q \/
         InRange (at' (MOf m) 72) 8 q := fun q hq => hsame q fun h => hq (by
       rw [show limOf wQ0.S0 = [(1, 72, 80), (2, 0, 8)] by decide +kernel] at h
       rcases inLim_two hb1 hb2 h with h | h
       · refine .inr (.inr ((X86.Sym.inRange_iff (by omega)).mpr ?_))
         omega
       · refine .inr (.inl ((X86.Sym.inRange_iff hnwS).mpr ?_))
         omega)
     have hw72 := wordN_leaf hm hC.wf hb1 (o := 72) (n := 8) (by decide) (by decide)
     rw [show loadSym wQ0.S0.mem 1 72 8 = .bin .add .W64 (.var 25) (.lit 1) by decide +kernel] at hw72
     have hln : lenAt st'.data.dmem (at' (MOf m) 56) = (mOf m 0).nch + 1 := by
       rw [len_w]
       show (word st'.data.dmem (at' (MOf m) 72)).toNat = _
       rw [show word st'.data.dmem (at' (MOf m) 72) = wordN st'.data.dmem (MOf m + BitVec.ofNat 64 72) 8 from rfl, hw72]
       simp only [ev_bin, ev_var, ev_lit, vars_envAt, BinOp.apply, low_W64, ext_W64]
       auto_ghosts
       have e1 : (1#64).toNat = 1 := rfl
       simp only [BitVec.toNat_add]
       omega
     have hk := hm.kept hC.wf
     have hv := Ef.vec hM he (o := 56) (i := (mOf m 0).nch) (.inl rfl) (Nat.le_of_eq hlen.symm) hic hf hk
       (by show lenAt st'.data.dmem (at' (MOf m) 56) = max (lenAt st.data.dmem (at' (MOf m) 56)) _
           rw [hln, hlen]; omega)
     have hu0 : u32 st'.data.dmem (at' (ptrAt st.data.dmem (at' (MOf m) 56)) (8 * (mOf m 0).nch)) = noEdge := by
       unfold u32
       have h := wordN_leaf hm hC.wf hb2 (o := 0) (n := 4) (by decide) (by decide)
       rw [show loadSym wQ0.S0.mem 2 0 4 = .lit 4294967295 by decide +kernel] at h
       rw [show at' (ptrAt st.data.dmem (at' (MOf m) 56)) (8 * (mOf m 0).nch) =
         ptrAt st.data.dmem (at' (MOf m) 56) + BitVec.ofNat 64 (8 * (mOf m 0).nch) + BitVec.ofNat 64 0 from by
         rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; rfl, h]
       simp only [ev_lit, BitVec.toNat_ofNat, noEdge]
     have hu1 : u32 st'.data.dmem (at' (ptrAt st.data.dmem (at' (MOf m) 56)) (8 * (mOf m 0).nch + 4)) = noEdge := by
       unfold u32
       have h := wordN_leaf hm hC.wf hb2 (o := 4) (n := 4) (by decide) (by decide)
       rw [show loadSym wQ0.S0.mem 2 4 4 = .lit 4294967295 by decide +kernel] at h
       rw [show at' (ptrAt st.data.dmem (at' (MOf m) 56)) (8 * (mOf m 0).nch + 4) =
         ptrAt st.data.dmem (at' (MOf m) 56) + BitVec.ofNat 64 (8 * (mOf m 0).nch) + BitVec.ofNat 64 4 from by
         unfold at'; rw [BitVec.add_assoc, ← BitVec.ofNat_add], h]
       simp only [ev_lit, BitVec.toNat_ofNat, noEdge]
     rw [hu0, hu1, hln] at hv
     refine ⟨?_, ?_⟩
     · have hmc : mC m 0 = setV 56 (mB m 0) (upd (vecOf 56 (mB m 0)) (mOf m 0).nch (noEdge, noEdge))
           ((mOf m 0).nch + 1) := by
         unfold mC lkC setV vecOf
         rw [hi, ← mB_nch]
         simp only [↓reduceIte]
       rw [hmc]
       exact hv
     · show (edgeG [] cQ0 cF0 wQ0.S0 _ 23).toNat = _
       auto_ghosts
       exact h231)
    (fail "no call")

end

end X86.Auto.Link
