module

public import X86.Pilot.LayoutOfTurnFI
public import X86.Pilot.LayoutOfTurnDefs3

/-!
# `cpu::layout::layout_of`: the pulled side's slice

A `C` read at a copy of its 24 bytes (`CAt.moveR`); the flush's `C`s after `j` pull entries (`pulledJ`), each the `C`
at `srcP` (`pulled_at`); `from_iter`'s precondition for a slice in the frame above the call (`fiPre2`: the slice's
bytes off the window or at the frame's base and above).
-/

namespace X86.Pilot.LayoutOf

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.CoordModel X86.Pilot.PushKit

@[expose] public section

/-- **A `C` read at a copy of its 24 bytes** in the same memory. -/
theorem _root_.X86.Pilot.CoordModel.CAt.moveR {d : DataMem} {Z : BitVec 64 → Prop} {p p' : BitVec 64} {c : C}
    (h : CAt d Z p c) (hb : ∀ i < 24, d.get? (p' + BitVec.ofNat 64 i) = d.get? (p + BitVec.ofNat 64 i)) :
    CAt d (fun a => Z a ∨ ∃ i < 24, a = p' + BitVec.ofNat 64 i) p' c := by
  have ht : ∀ {t}, TagAt d p t → TagAt d p' t := fun h i hi => (hb i (by omega)).trans (h i hi)
  have hm : Mapped d p 24 → Mapped d p' 24 := fun h i hi => by rw [hb i hi]; exact h i hi
  have hz : ∀ i < 24, Z (p' + BitVec.ofNat 64 i) ∨ ∃ j < 24, p' + BitVec.ofNat 64 i = p' + BitVec.ofNat 64 j :=
    fun i hi => .inr ⟨i, hi, rfl⟩
  have hw : ∀ o, o + 8 ≤ 24 → word d (p' + BitVec.ofNat 64 o) = word d (p + BitVec.ofNat 64 o) :=
    fun o ho => X86.Pilot.Coord.word_move hb ho
  have hw4 : wordN d (p' + BitVec.ofNat 64 4) 4 = wordN d (p + BitVec.ofNat 64 4) 4 :=
    X86.Pilot.Coord.wordN_move hb (by omega)
  have hZ : ∀ a, Z a → Z a ∨ ∃ i < 24, a = p' + BitVec.ofNat 64 i := fun a ha => .inl ha
  cases h with
  | K t m _ v => exact .K (ht t) (hm m) hz ((hw 8 (by omega)).trans v)
  | Col t m _ v => exact .Col (ht t) (hm m) hz ((hw 8 (by omega)).trans v)
  | G t m _ v k => exact .G (ht t) (hm m) hz ((hw 8 (by omega)).trans v) (hw4.trans k)
  | P t m _ v j k =>
    exact .P (ht t) (hm m) hz ((hw 8 (by omega)).trans v) ((hw 16 (by omega)).trans j) (hw4.trans k)
  | S t m _ q l hlt hnw hc =>
    exact .S (ht t) (hm m) hz ((hw 8 (by omega)).trans q) ((hw 16 (by omega)).trans l) hlt hnw
      fun i hi => (hc i hi).mono hZ

theorem depthL_le_of : ∀ (cs : List C) (n : Nat), (∀ i (h : i < cs.length), cs[i].depth ≤ n) → C.depthL cs ≤ n
  | [], _, _ => by simp [C.depthL]
  | c :: cs, n, h => by
    simp only [C.depthL]
    have h0 : c.depth ≤ n := h 0 (by simp)
    exact Nat.max_le.mpr ⟨h0, depthL_le_of cs n fun i hi => by
      have := h (i + 1) (by simp; omega)
      simpa using this⟩

/-- The flush's `C`s after its first `j` pull entries. -/
def pulledJ (f : FlushM) (j : Nat) : List C := (f.pull.take j).foldl (fun p ac => p.set ac.1 ac.2) f.push

theorem pulledJ_succ (f : FlushM) {j : Nat} (hj : j < f.pull.length) :
    pulledJ f (j + 1) = (pulledJ f j).set f.pull[j].1 f.pull[j].2 := by
  unfold pulledJ
  rw [List.take_add_one, List.foldl_append, List.getElem?_eq_getElem hj]
  rfl

section
variable [AllocModel] [XHostV]

/-- **The flush's `C`s after `j` pull entries**: sixteen, slot `s` the `C` at `srcP`, of depth at most 8. -/
theorem pulled_at {m : MachineData} (hpre : Pre m) {t i : Nat} (ht : t < 6) (hi : i < nFl t) :
    ∀ j, j ≤ 2 → (pulledJ (flOf m t i) j).length = 16 ∧ ∀ s (hs : s < (pulledJ (flOf m t i) j).length),
      CAt m.dmem (Zr m) (srcP m t i j s) (pulledJ (flOf m t i) j)[s] ∧ (pulledJ (flOf m t i) j)[s].depth ≤ 8
  | 0, _ => by
    obtain ⟨hpl, hpush, -, -, -, -⟩ := hpre.fl t ht i hi
    have hd := (hpre.dep t ht i hi).1
    have e : pulledJ (flOf m t i) 0 = (flOf m t i).push := by simp [pulledJ]
    rw [e]
    exact ⟨hpl, fun s hs => ⟨hpush s hs, Nat.le_trans (FI3.depth_le _ s hs) hd⟩⟩
  | j + 1, hj => by
    obtain ⟨-, -, -, -, hl2, hp⟩ := hpre.fl t ht i hi
    have hd := (hpre.dep t ht i hi).2
    have hj' : j < (flOf m t i).pull.length := by rw [hl2]; omega
    obtain ⟨ih1, ih2⟩ := pulled_at hpre ht hi j (by omega)
    rw [pulledJ_succ _ hj']
    refine ⟨by rw [List.length_set, ih1], fun s hs => ?_⟩
    rw [List.length_set] at hs
    have hsrc : srcP m t i (j + 1) s = if (flOf m t i).pull[j].1 = s then flA t i + BitVec.ofNat 64 (392 + 32 * j)
        else srcP m t i j s := by
      show (if ((flOf m t i).pull.getD j (0, .K 0)).1 = s then _ else _) = _
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj', Option.getD_some]
    rw [List.getElem_set, hsrc]
    by_cases ha : (flOf m t i).pull[j].1 = s
    · simp only [ha, ↓reduceIte]
      refine ⟨(hp j hj').2.2, Nat.le_trans ?_ hd⟩
      have := FI3.depth_le ((flOf m t i).pull.map Prod.snd) j (by simp; omega)
      simpa using this
    · simp only [ha, ↓reduceIte]
      exact ih2 s hs

omit [AllocModel] [XHostV] in
theorem pulled_eq (f : FlushM) (h : f.pull.length = 2) : f.pulled = pulledJ f 2 := by
  unfold FlushM.pulled pulledJ
  rw [List.take_of_length_le (by omega)]

theorem fiPre2 {m : MachineData} (hpre : Pre m) {d1 : MachineData} (hk : Kept m.dmem d1.dmem)
    (hfr : SameOutside m.dmem d1.dmem (Wr m)) (hdf : d1.df = false) (hsp : rspOf d1 = F m - 8#64)
    (hdi : reg d1 .rdi = F m + 80#64) (hsi : reg d1 .rsi = F m + 144#64) {q : BitVec 64} {cs : List C}
    (hq : word d1.dmem (F m + 144#64) = q) (he : word d1.dmem (F m + 152#64) = q + BitVec.ofNat 64 (24 * cs.length))
    (hcp : word d1.dmem (F m + 160#64) = F m + 136#64) (hn : cs.length ≤ 16) (hqn : NoWrap q (24 * cs.length))
    {Z : BitVec 64 → Prop} (hcs : ∀ i (h : i < cs.length), CAt d1.dmem Z (q + BitVec.ofNat 64 (24 * i)) cs[i])
    (hdep : C.depthL cs ≤ 8)
    (hZ : ∀ a, Z a → ((F m).toNat ≤ a.toNat ∨ ¬InRange (W m) (wN + 8) a) ∧ ¬InRange base size a ∧
      ¬InRange Coord.jtT 40 a) :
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
              refine ⟨fun hin => ?_, z2, z3⟩
              rw [inRange_iff (by omega)] at hin
              rcases z1 with z1 | z1
              · omega
              · apply z1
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


end

end

end X86.Pilot.LayoutOf
