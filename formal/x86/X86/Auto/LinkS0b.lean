module

public import X86.Auto.LinkS0
public import X86.Auto.LinkHeapK
public meta import X86.Auto.LinkTWalks

/-!
# `Mem::link` by autoproof, turn 0: the cell's state byte

Back from `Mem::at`, the cell (24 bytes of its page) becomes a heap range and is carved; the walk writes its state
byte `Linked` if it is `Unwritten` (`lkA`); at the join the cell is given back to the outer ranges.
-/

namespace X86.Auto.Link

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.ExecPages X86.Pilot.PushKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsCuts
open X86.Pilot.ExecScalarsMemSpec X86.Pilot.ExecScalarsLink X86.Pilot.PBits X86.Pilot.ExecScalarsRead
open X86.Code.F.Link_365d34c1 X86.Auto.LinkT

@[expose] public section

variable [AllocModel] [XHost] {k : Nat} {m : MachineData}

omit [AllocModel] [XHost] in
/-- A leaf's write in one range of one region. -/
theorem inLim_one {env : Env} {r lo hi : Nat} {b : BitVec 64} {sz : Nat} (hb : env.regions[r]? = some (b, sz))
    {a : BitVec 64} (h : InLim env [(r, lo, hi)] a) : b.toNat + lo ≤ a.toNat ∧ a.toNat < b.toNat + hi := by
  obtain ⟨q, hq, b', sz', hb', h1, h2⟩ := h
  rw [List.mem_singleton] at hq
  subst hq
  rw [hb, Option.some.injEq, Prod.mk.injEq] at hb'
  obtain ⟨rfl, rfl⟩ := hb'
  exact ⟨h1, h2⟩

omit [XHost] in
/-- The cell: 24 bytes of its page. -/
theorem cellIn {d : MachineData} {mw : MemW} (he : Ef m (MOf m) d mw) {x : Nat}
    (hx : x / 65536 < lenAt d.dmem (MOf m)) :
    (pptr d.dmem (MOf m) (x / 65536), 1572864) ∈ memBlocks d.dmem (MOf m) ∧
      Within (cellAddr d.dmem (MOf m) x) 24 (pptr d.dmem (MOf m) (x / 65536)) 1572864 := by
  obtain ⟨-, -, -, pn, -, -, -⟩ := he.inv.pages.own _ hx
  have := Nat.mod_lt x (show 65536 > 0 by decide)
  unfold NoWrap at pn
  refine ⟨List.mem_of_getElem? (mb_pg hx), ?_⟩
  unfold Within cellAddr
  rw [X86.Sym.toNat_add_ofNat _ _ (by omega)]
  omega

omit [AllocModel] [XHost] in
theorem cmp8_zero (x : BitVec 64) : CmpOp.apply .eq .W8 x (BitVec.ofNat 64 0) = decide (x.toNat % 256 = 0) := by
  by_cases h : x.toNat % 256 = 0 <;> simp [CmpOp.apply, low, Width.bits, BitVec.toNat_eq, h]

omit [AllocModel] [XHost] in
/-- The cell's state as the decoded `Mem` reads it. -/
theorem cellSt {d : DataMem} {x : Nat} (hx : x / 65536 < lenAt d (MOf m)) :
    ((memOf d (MOf m)).cell x).st = (wordN d (cellAddr d (MOf m) x + BitVec.ofNat 64 20) 1).toNat := by
  show (if x / 65536 < lenAt d (MOf m) then cellOf d (cellAddr d (MOf m) x) else CellW.unw).st = _
  simp only [hx, ↓reduceIte]
  rfl

omit [AllocModel] [XHost] in
theorem oEq0 : cO0 = { cA0 with heap := cA0.heap ++ [(.var 21, .lit 24)], hregs := [] } := rfl

omit [AllocModel] [XHost] in
theorem dEq0 : cD0 = { cJ0 with heap := [], hregs := [] } := rfl

/-- A leaf at the join after the state byte: the cell given back to the outer ranges. -/
theorem leafJ0 {J : List (BitVec 64 × Nat)} {g : Nat → BitVec 64} {st : MachineState} (hJ : J1 (E0 m) J)
    (hC : At2H k (E0 m) 96 (OA m ++ J) cC0 (IC 0 m) g st)
    (hE : ∀ i < 24, (E0 m).dmem.get? (g 21 + BitVec.ofNat 64 i) = none) {cs : List (SBool × Bool)} {S S0 : SState}
    (hok : nextOkH [] cC0 cJ0 S0 = true) (hS : S = S0) (he21 : edgeG [] cC0 cJ0 S (cC0.envAt k g st.data) 21 = g 21)
    (hP : ∀ st' : MachineState, Match (cC0.envAt k g st.data) S st'.data → CondsOk (cC0.envAt k g st.data) cs →
      IJ 0 m (edgeG [] cC0 cJ0 S (cC0.envAt k g st.data)) st'.data) :
    ∀ st', Leaf.Holds (cC0.envAt k g st.data) k ⟨cs, S, .at cJ0.i⟩ st' →
      Eventually (stepX) (fun st => ∃ J, J1 (E0 m) J ∧ ∃ g, At2H k (E0 m) 96 (OA m ++ J) cD0 (IJ 0 m) g st)
        st' := by
  subst hS
  refine leafToH hC hok fun st' hm hc => ⟨fun q hq => ?_, hP st' hm hc, fun hB => ?_⟩
  · rw [show cJ0.hregs = [] from rfl] at hq
    cases hq
  have hD := At2H.heapToOut hB rfl (T := []) (e := (.var 21, .lit 24)) rfl
    (x := edgeG [] cC0 cJ0 S (cC0.envAt k g st.data) 21) (l := 24) rfl (by decide +kernel)
  rw [← dEq0, List.append_assoc] at hD
  refine ⟨_, hJ.append (J1.bytes fun i hi => ?_), _, hD⟩
  rw [he21]
  exact hE i hi

/-- **The cell's state byte**: from back at `Mem::at` to the join, the cell given back. -/
theorem stepA0 (hp : Placed code k) (hpre : Pre m) {J : List (BitVec 64 × Nat)} {g : Nat → BitVec 64}
    {st : MachineState} (hJ : J1 (E0 m) J) (hA : At2H k (E0 m) 96 (OA m ++ J) cA0 (IA 0 m) g st) :
    Eventually (stepX) (fun st => ∃ J, J1 (E0 m) J ∧ ∃ g, At2H k (E0 m) 96 (OA m ++ J) cD0 (IJ 0 m) g st) st := by
  have hM := hpre.1.memAt
  obtain ⟨he, hc, hx⟩ := id hA.p
  replace hc : g 21 = cellAddr st.data.dmem (MOf m) (xOf m 0) := hc
  obtain ⟨hpg, hw⟩ := cellIn he hx
  obtain ⟨cn, cm, cO, cF, cH, cE⟩ := slotOK hpre he hpg hw (by decide)
  have hO := At2H.outToHeap hA rfl hJ.2 (e := (.var 21, .lit 24)) (x := cellAddr st.data.dmem (MOf m) (xOf m 0))
    (l := 24) (by rw [← hc]; rfl) cn cm (fun _ o ho => cO o ho) (fun y hy => by cases hy)
    (fun r b n hb => by
      have hb' : [(g 17, 104), (g 5, 144)][r]? = some (b, n) := hb
      rcases r with _ | _ | r <;> simp at hb' <;> obtain ⟨rfl, rfl⟩ := hb'
      · rw [hA.fixed.base_eq]; exact .inr (.inr (apart_symm cF))
      · rw [show g 5 = MOf m from hA.fixed.regs .rdi]; exact .inr (.inr (apart_symm cH))) hA.p
  rw [← oEq0] at hO
  have hC := At2H.carveH hO 22 24 0 (.var 21) (B := cC0) (P' := IC 0 m) cellOk0
    (y := (cellAddr st.data.dmem (MOf m) (xOf m 0), 24)) (by rw [← hc]; rfl) (by
      auto_ghosts
      rw [hc]
      exact ⟨Nat.le_refl _, Nat.le_refl _⟩) (by
      refine ⟨?_, ?_⟩
      · auto_ghosts
        exact hA.p
      · auto_ghosts)
  have h21 : carveG cO0 cC0 22 (.var 21) (cO0.envAt k g st.data) 21 = g 21 := by auto_ghosts
  have h22 : carveG cO0 cC0 22 (.var 21) (cO0.envAt k g st.data) 22 = g 21 := by auto_ghosts
  have hE : ∀ i < 24, (E0 m).dmem.get? (carveG cO0 cC0 22 (.var 21) (cO0.envAt k g st.data) 21 +
      BitVec.ofNat 64 i) = none := fun i hi => by rw [h21, hc]; exact cE i hi
  have hb2 : (cC0.regions (carveG cO0 cC0 22 (.var 21) (cO0.envAt k g st.data)))[2]? =
      some (cellAddr st.data.dmem (MOf m) (xOf m 0), 24) := by
    rw [Cut.regions_get]
    show some (_, 24) = _
    rw [h22, hc]
  have hst : (((mOf m 0).ensure (xOf m 0)).cell (xOf m 0)).st = ((Sym.load 2 20 1).eval
      (cC0.envAt k (carveG cO0 cC0 22 (.var 21) (cO0.envAt k g st.data)) st.data)).toNat := by
    rw [ev_loadN hb2 cm (by decide), ← he.dec, cellSt hx]
  have h8 := (hC.m.loadSym hC.wf hb2 (o := 20) (n := 1) (by decide) (by decide)).2
  rw [show loadSym cC0.toCut2.S.mem 2 20 1 = .load 2 20 1 from rfl] at h8
  have hcw : Within (cellAddr st.data.dmem (MOf m) (xOf m 0)) 24 (cellAddr st.data.dmem (MOf m) (xOf m 0)) 24 :=
    ⟨Nat.le_refl _, Nat.le_refl _⟩
  refine hC.walk hp wC0 (by walk_ret) ?_
  auto_leaves (fail "no return")
    (first
      | refine leafJ0 (hJ.filter _) hC hE joinOk0a rfl (by auto_ghosts) fun st' hm hcd => ?_
        have hcd' := hcd.1
        simp only [SBool.eval, ev_lit, cmp8_zero, Bool.not_eq_true', decide_eq_false_iff_not] at hcd'
        show Ef m (MOf m) st'.data (lkA (mOf m 0) (xOf m 0))
        rw [lkA_ne (by rw [hst]; omega)]
        exact Ef.walk hM he (hm.sameOutside_within hC.wf (writesWithin_limOf _))
          (fun q h => by obtain ⟨_, hq, _⟩ := h; cases hq) (hm.kept hC.wf)
      | refine leafJ0 (hJ.filter _) hC hE joinOk0b rfl (by auto_ghosts) fun st' hm hcd => ?_
        have hcd' := hcd.1
        simp only [SBool.eval, ev_lit, cmp8_zero, Bool.not_eq_false', decide_eq_true_eq] at hcd'
        show Ef m (MOf m) st'.data (lkA (mOf m 0) (xOf m 0))
        rw [lkA_eq (by rw [hst]; omega)]
        refine Ef.st hM he hx (fun q hq => (hm.sameOutside_within hC.wf (writesWithin_limOf _)) q fun h => hq ?_)
          (hm.kept hC.wf) ?_
        · refine .inr ?_
          rw [show limOf wC0.S1 = [(2, 20, 21)] by decide +kernel] at h
          have hq := inLim_one hb2 h
          have cn' : (cellAddr st.data.dmem (reg m .rdi) (xOf m 0)).toNat + 24 ≤ 2 ^ 64 := cn
          change (cellAddr st.data.dmem (reg m .rdi) (xOf m 0)).toNat + 20 ≤ q.toNat ∧
            q.toNat < (cellAddr st.data.dmem (reg m .rdi) (xOf m 0)).toNat + 21 at hq
          have e20 : (cellAddr st.data.dmem (reg m .rdi) (xOf m 0) + BitVec.ofNat 64 20).toNat =
              (cellAddr st.data.dmem (reg m .rdi) (xOf m 0)).toNat + 20 := X86.Sym.toNat_add_ofNat _ _ (by omega)
          show InRange (cellAddr st.data.dmem (reg m .rdi) (xOf m 0) + BitVec.ofNat 64 20) 1 q
          rw [X86.Sym.inRange_iff (by rw [e20]; omega), e20]
          omega
        · rw [show at' (cellAddr st.data.dmem (MOf m) (xOf m 0)) 20 =
            cellAddr st.data.dmem (MOf m) (xOf m 0) + BitVec.ofNat 64 20 from rfl,
            wordN_leaf hm hC.wf hb2 (by decide) (by decide)]
          rw [show loadSym wC0.S1.mem 2 20 1 = .lit 1 by decide +kernel]
          rfl)
    (fail "no call")

end

end X86.Auto.Link
