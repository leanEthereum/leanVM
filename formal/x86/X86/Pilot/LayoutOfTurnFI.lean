module

public import X86.Pilot.LayoutOfTurnKit2
public import X86.Pilot.FI3Spec
public import X86.Pilot.CoordAlloc

/-!
# `cpu::layout::layout_of`: `from_iter` called from a flush

The call (RSP 8 below the frame, `out` the frame's 80, the iterator at 144: the slice `[q, q + 24 n)`, `&base` the
frame's 136): `from_iter`'s precondition (`fiPre`), its slice's `C`s the given ones (`csOf_eq`). Its result as a
`Vec<Coord>` of the turn (`fiVC`). `from_iter`'s contract with the registry kept at every data byte (`FI3PostS`;
`FI3.Post` leaves the registry unsaid).
-/

namespace X86.Pilot.LayoutOf

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.CoordModel X86.Pilot.PushKit

@[expose] public section

/-- A `Coord` whose sums' bytes are data memory. -/
theorem _root_.X86.Pilot.CoordModel.CoordAt.withMapped' {d : DataMem} {Y : BitVec 64 → Prop} {p : BitVec 64}
    {c : Coord} (h : CoordAt d Y p c) :
    CoordAt d (fun a => Y a ∧ (d.get? a).isSome) p c := by
  induction h with
  | const ht hm hv => exact .const ht hm hv
  | col ht hm hv => exact .col ht hm hv
  | gcol ht hm hv hk => exact .gcol ht hm hv hk
  | prod ht hm hv hj hk => exact .prod ht hm hv hj hk
  | index ht hm => exact .index ht hm
  | pub ht hm hv => exact .pub ht hm hv
  | @sum p q cs ht hm hq hl hlt hnw hy hc ih =>
    refine .sum ht hm hq hl hlt hnw (fun i hi => ⟨hy i hi, ?_⟩) ih
    have e : i = 32 * (i / 32) + i % 32 := by omega
    rw [e, ← off2]
    exact (hc (i / 32) (by omega)).mapped _ (by omega)

/-- The slice's `C`s, by uniqueness of the decoding. -/
theorem csOf_eq {m : MachineData} {Z : BitVec 64 → Prop} {cs : List C} (hl : cs.length = FI3.nOf m)
    (hc : ∀ i (h : i < cs.length), CAt m.dmem Z (FI3.qOf m + BitVec.ofNat 64 (24 * i)) cs[i]) : FI3.csOf m = cs := by
  have hex : ∃ cs : List C, cs.length = FI3.nOf m ∧
      ∀ i (h : i < cs.length), CAt m.dmem (fun _ => True) (FI3.qOf m + BitVec.ofNat 64 (24 * i)) cs[i] :=
    ⟨cs, hl, fun i h => (hc i h).mono fun _ _ => trivial⟩
  unfold FI3.csOf
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  obtain ⟨h1, h2⟩ := Classical.choose_spec hex
  refine List.ext_getElem (h1.trans hl.symm) fun i hi1 hi2 => ?_
  exact (h2 i hi1).unique (hc i hi2)

section
variable [AllocModel]

/-- `from_iter`'s result with every registry entry at a data byte kept. -/
noncomputable def FI3PostS (m m' : MachineData) : Prop :=
  FI3.Post m m' ∧ ∀ q, (m.dmem.get? q).isSome → live m'.dmem q = live m.dmem q

variable [XHostV]

/-- **`from_iter`'s precondition** at its entry `d1`, the slice's `C`s `cs` (at most 16, depth at most 8). -/
theorem fiPre {m : MachineData} (hpre : Pre m) {d1 : MachineData} (hk : Kept m.dmem d1.dmem)
    (hfr : SameOutside m.dmem d1.dmem (Wr m)) (hdf : d1.df = false) (hsp : rspOf d1 = F m - 8#64)
    (hdi : reg d1 .rdi = F m + 80#64) (hsi : reg d1 .rsi = F m + 144#64) {q : BitVec 64} {cs : List C}
    (hq : word d1.dmem (F m + 144#64) = q) (he : word d1.dmem (F m + 152#64) = q + BitVec.ofNat 64 (24 * cs.length))
    (hcp : word d1.dmem (F m + 160#64) = F m + 136#64) (hn : cs.length ≤ 16) (hqn : NoWrap q (24 * cs.length))
    {Z : BitVec 64 → Prop} (hcs : ∀ i (h : i < cs.length), CAt d1.dmem Z (q + BitVec.ofNat 64 (24 * i)) cs[i])
    (hdep : C.depthL cs ≤ 8)
    (hZ : ∀ a, Z a → ¬InRange (W m) (wN + 8) a ∧ ¬InRange base size a ∧ ¬InRange Coord.jtT 40 a) :
    FI3.Pre d1 ∧ FI3.csOf d1 = cs ∧ FI3.nOf d1 = cs.length := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  have hwG := hpre.wG
  have hbw := AllocModel.base_nw
  have hwn : NoWrap (W m) (wN + 8) := hpre.wNw
  unfold Apart at hwG
  unfold NoWrap at hbw hwn
  have hs : (rspOf d1).toNat = (F m).toNat - 8 := by
    rw [hsp, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, toNat_below (by omega)]
  have hit : FI3.itOf d1 = F m + 144#64 := hsi
  have hqo : FI3.qOf d1 = q := by unfold FI3.qOf; rw [hit]; exact hq
  have heo : FI3.eOf d1 = q + BitVec.ofNat 64 (24 * cs.length) := by unfold FI3.eOf; rw [hit, off2]; exact he
  have hcpo : FI3.cpOf d1 = F m + 136#64 := by unfold FI3.cpOf; rw [hit, off2]; exact hcp
  have hd : (FI3.eOf d1 - FI3.qOf d1).toNat = 24 * cs.length := by
    rw [heo, hqo, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]; omega
  have hno : FI3.nOf d1 = cs.length := by unfold FI3.nOf; rw [hd]; omega
  have hcs' : ∀ i (h : i < cs.length), CAt d1.dmem Z (FI3.qOf d1 + BitVec.ofNat 64 (24 * i)) cs[i] := by
    rw [hqo]; exact hcs
  have hcsO := csOf_eq hno.symm hcs'
  have hdM : FI3.dM d1 ≤ 8 := by unfold FI3.dM; rw [hcsO]; exact hdep
  have hnF : FI3.nF d1 ≤ stack + 1168 := by unfold FI3.nF; omega
  have hnF1 : stack + 272 ≤ FI3.nF d1 := by unfold FI3.nF; omega
  have hFF : (FI3.F d1).toNat = (F m).toNat - 8 - FI3.nF d1 := by
    unfold FI3.F; rw [toNat_below (by omega), hs]
  have fr : ∀ o n, o + n ≤ 944 → Mapped d1.dmem (F m + BitVec.ofNat 64 o) n := fun o n hon => by
    have := (frameM hpre hk).1.shift (o := o + 16) (n' := n) (by omega)
    rwa [Fb_add] at this
  have tF : ∀ o, o + 8 ≤ 944 → (F m + BitVec.ofNat 64 o).toNat = (F m).toNat + o := fun o ho =>
    toNat_add_ofNat _ _ (by omega)
  have hdo : FI3.outOf d1 = F m + 80#64 := hdi
  have hjm : Mapped m.dmem Coord.jtT 40 := hpre.obMap .cJt trivial
  have hjn : NoWrap Coord.jtT 40 := hpre.obNw .cJt trivial
  have hjw : Apart Coord.jtT 40 (W m) (wN + 8) := hpre.obW .cJt trivial
  have hjg : Apart Coord.jtT 40 base size := hpre.obG .cJt trivial
  have hjo : Apart Coord.jtT 40 (outOf m) 208 := hpre.obO .cJt trivial
  unfold Apart at hjw
  refine ⟨{ d24 := by rw [hd]; omega
            n32 := by rw [hno]; omega
            qNw := by rw [hqo, hno]; exact hqn
            len := by rw [hcsO, hno]
            dec := fun i h => by
              have h' : i < cs.length := by rw [← hcsO]; exact h
              rw [List.getElem_of_eq hcsO h]
              refine (hcs' i h').mono fun a ha => ?_
              obtain ⟨z1, z2, z3⟩ := hZ a ha
              refine ⟨fun hin => z1 ?_, z2, z3⟩
              rw [inRange_iff (by omega)] at hin
              rw [inRange_iff (by omega)]
              omega
            iMap := by rw [hit]; exact fr 144 24 (by omega)
            iNw := by rw [hit]; unfold NoWrap; rw [tF 144 (by omega)]; omega
            iF := by rw [hit]; unfold Apart; rw [tF 144 (by omega), hFF]; omega
            iG := by rw [hit]; unfold Apart; rw [tF 144 (by omega)]; omega
            io := by rw [hit]; unfold Apart; rw [hdo, tF 144 (by omega), tF 80 (by omega)]; omega
            cMap := by rw [hcpo]; exact fr 136 8 (by omega)
            cNw := by rw [hcpo]; unfold NoWrap; rw [tF 136 (by omega)]; omega
            cF := by rw [hcpo]; unfold Apart; rw [tF 136 (by omega), hFF]; omega
            cG := by rw [hcpo]; unfold Apart; rw [tF 136 (by omega)]; omega
            oMap := by rw [hdo]; exact fr 80 24 (by omega)
            oNw := by unfold NoWrap; rw [hdo, tF 80 (by omega)]; omega
            oF := by unfold Apart; rw [hdo, tF 80 (by omega), hFF]; omega
            oG := by unfold Apart; rw [hdo, tF 80 (by omega)]; omega
            kLo := by omega
            kMap := by
              have e : FI3.F d1 = W m + BitVec.ofNat 64 ((FI3.F d1).toNat - (W m).toNat) :=
                BitVec.eq_of_toNat_eq (by rw [toNat_add_ofNat _ _ (by omega)]; omega)
              rw [e]
              exact (hpre.wMap.shift (by omega)).of_kept hk
            kNw := by unfold NoWrap; omega
            kG := by unfold Apart; omega
            df := hdf
            jMap := hjm.of_kept hk
            jNw := hjn
            jt := fun t ht => by
              rw [← hpre.cJt t ht]
              unfold NoWrap at hjn
              exact hfr.word fun j hj hx => by
                rcases hx with hx | hx | hx | hx
                · exact not_inRange_of_apart hjo hjn hpre.oNw (i := 8 * t + j) (by omega)
                    (by rwa [off2] at hx)
                · rw [off2, inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)] at hx; omega
                · exact not_inRange_of_apart hjg hjn hbw (i := 8 * t + j) (by omega) (by rwa [off2] at hx)
                · have := hjm (8 * t + j) (by omega); rw [← off2, hx] at this; exact absurd this (by decide)
            jk := by unfold Apart; unfold NoWrap at hjn; omega
            jG := hjg }, hcsO, hno⟩

/-- **`from_iter`'s result as a turn's `Vec<Coord>`**, every new byte data memory after it in `Yn`. -/
theorem fiVC {m d1 d2 : MachineData} {d0 : DataMem} {hs : List (BitVec 64)} {cs : List C} {bs : BitVec 64}
    (hdi : reg d1 .rdi = F m + 80#64) (hP : FI3.Pre d1) (hcs : FI3.csOf d1 = cs) (hno : FI3.nOf d1 = cs.length)
    (hb : FI3.baseOf d1 = bs) (hq : FI3PostS d1 d2)
    (hY : ∀ a, d1.dmem.get? a = none → ¬InRange base size a → (d2.dmem.get? a).isSome → Yn m d0 d2.dmem hs a) :
    VCAt m d0 d2.dmem hs (F m + 80#64) (C.coordL bs cs) := by
  have hdo : FI3.outOf d1 = F m + 80#64 := hdi
  obtain ⟨⟨c1, c2, ⟨v1, v2, v3, v4, v5⟩, -, -⟩, -⟩ := hq
  rw [hdo] at c1 c2 v1 v2 v3 v4 v5
  rw [hno] at c1 c2 v1 v2 v3 v4
  have hl := C.coordL_length bs cs
  have n32 := hP.n32
  rw [hno] at n32
  refine ⟨by rw [hl]; exact c1, by rw [hl]; exact c2, fun h0 => v1 (by rw [← hl]; exact h0), by rw [hl]; omega,
    by rw [hl]; exact v2, fun j hj => ?_, fun j hj => ?_⟩
  · rw [hl] at hj
    exact hY _ (v3 j hj).1 (v3 j hj).2 (v4 j hj)
  · have hj' : j < cs.length := by rw [← hl]; exact hj
    have hj2 : j < (FI3.csOf d1).length := by rw [hcs]; exact hj'
    have := v5 j hj2
    rw [List.getElem_of_eq hcs hj2, hb, ← C.coordL_get bs cs j hj'] at this
    refine this.withMapped'.mono fun a ⟨⟨yf, _⟩, hs'⟩ => hY a yf.1 yf.2 hs'

end

end

end X86.Pilot.LayoutOf
