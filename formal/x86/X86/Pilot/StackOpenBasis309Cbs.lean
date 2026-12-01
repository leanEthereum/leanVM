module

public import X86.Pilot.StackOpenBasis309Dat2
public import X86.Pilot.StackOpenBasisVal

/-!
# `stack_open::open`'s basis: the claims' blocks after `dispatch` (`cbs309`)

From the join of the claim blocks' task over its family: slot `i` of the block holds `claimBlocks` of claim `i` (its
`gamma` the task's `resA` over the point, equal to `eqPart` of the claim's point at the entry by `eqPart_resA`; its
range
by `firstNz_map`, `endNz_map`), `gamma` owned (its block new bytes of the run, so no data byte of the entry).
-/

namespace X86.Pilot.StackOpenBasis309

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Cfg
  X86.Pilot.StackOpenModel X86.Pilot.StackOpenDefs X86.Pilot.StackOpenCuts X86.Pilot.StackOpenPs
  X86.Pilot.StackOpenSpec X86.Pilot.StackOpenHead X86.Pilot.StackOpenBasis X86.Pilot.DispatchKit
  X86.Pilot.DispatchAlloc
open X86.Pilot.EqTableSerial (El toV)

@[expose] public section

theorem firstNZ_le (f : Nat → El) : ∀ n, NC36Model.firstNZ f n ≤ n
  | 0 => Nat.le_refl _
  | n + 1 => by
    have := firstNZ_le f n
    unfold NC36Model.firstNZ
    split
    · split <;> omega
    · omega

theorem lastE_le (f : Nat → El) : ∀ n, NC36Model.lastE f n ≤ n
  | 0 => Nat.le_refl _
  | n + 1 => by
    have := lastE_le f n
    unfold NC36Model.lastE
    split <;> omega

section
variable [XHostV] [AllocModel] {m : MachineData}

omit [AllocModel] in
theorem ptO_fst (i : Nat) : (ptO m i).1 = ptrAt m.dmem (clE m i) := by
  unfold ptO clE; split <;> rfl

omit [AllocModel] in
theorem ptO_snd (i : Nat) : (ptO m i).2 = 16 * lenAt m.dmem (clE m i) := by
  unfold ptO clE; split <;> rfl

omit [XHostV] [AllocModel] in
theorem claimsOf_getD {i : Nat} (hi : i < clN m + 1) : (claimsOf m).getD i ⟨0, []⟩ = claimAt m.dmem (clE m i) := by
  unfold claimsOf clE
  by_cases h : i < clN m
  · simp only [h, ite_true]
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [h])]
    simp [h]
  · simp only [h, ite_false]
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp; omega)]
    simp [show i - clN m = 0 by omega]

/-- Slot `i`'s claim blocks in `d'`. -/
def CbOk (m : MachineData) (d' : DataMem) (blk : BitVec 64) (i : Nat) : Prop :=
  let e := at' blk (40 * i)
  let cb := claimBlocks (lvOf m) ((claimsOf m).getD i ⟨0, []⟩)
  vecE d' e = cb.gamma ∧ (word d' (at' e 24)).toNat = cb.rs ∧ (word d' (at' e 32)).toNat = cb.re ∧ OwnV m d' e 16

/-- **Every slot's claim blocks** from the join. -/
theorem cbs309 {cv blk : BitVec 64} {d d' : MachineData} (hD : DAt m cv blk d)
    (hj : AJoined (fam m cv blk) d d') (hk : Kept (mE m).dmem d.dmem)
    (hp1 : ∀ i < clN m + 1, ptD m d i = ptrAt m.dmem (clE m i))
    (hp2 : ∀ i < clN m + 1, plD m d i = lenAt m.dmem (clE m i))
    (hoff : ∀ i < clN m + 1, word d.dmem (clA m i + BitVec.ofNat 64 24) = word m.dmem (clE m i + BitVec.ofNat 64 24))
    (hpt : ∀ i < clN m + 1, ∀ q, InRange (ptrAt m.dmem (clE m i)) (16 * lenAt m.dmem (clE m i)) q →
      d.dmem.get? q = m.dmem.get? q) :
    ∀ i < clN m + 1, CbOk m d'.dmem blk i := by
  intro i0 hi0
  rw [← hD.n] at hi0
  refine hj.each (Res := fun i => CbOk m d'.dmem blk i) (fun t r hs he h i h1 h2 => ?_) i0 hi0
  have hn := hD.n
  have hiN : i < clN m + 1 := by omega
  have hin := h.entry
  have hq : NC36Model.Post r.1 r.2 := h.ret.1
  have sl := hq.1.slot i (by rw [sOf_eq hin hs he]; exact h1) (by rw [eOf_eq hin he]; exact h2)
  have hO := outE_eq hD hin i
  have hO' : NC36Model.outE r.1 i = at' blk (40 * i) := hO
  have onw := hD.oNw
  unfold NoWrap at onw
  -- the slot's words in the join
  have wO : ∀ o, o + 8 ≤ 40 → word d'.dmem (at' blk (40 * i) + BitVec.ofNat 64 o) =
      word r.2.dmem (at' blk (40 * i) + BitVec.ofNat 64 o) := fun o ho => word_congr fun j hj => by
    rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
    refine h.out _ ?_
    show InRange (blk + BitVec.ofNat 64 (40 * t.1)) (40 * (t.2 - t.1)) _
    rw [hn] at he
    rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega),
      toNat_add_ofNat _ _ (by omega)]
    omega
  have w0 : word d'.dmem (at' blk (40 * i)) = word r.2.dmem (at' blk (40 * i)) := by
    have := wO 0 (by decide); simpa using this
  have hcap : NC36Model.capS r.1 r.2.dmem i = capAt d'.dmem (at' blk (40 * i)) := by
    unfold NC36Model.capS capAt; rw [hO, w0]
  have hptr : NC36Model.ptrS r.1 r.2.dmem i = ptrAt d'.dmem (at' blk (40 * i)) := by
    unfold NC36Model.ptrS ptrAt; rw [hO, wO 8 (by decide)]
  have B := sl.blk
  rw [hptr, hcap] at B
  have hG := sl.cap
  rw [hcap] at hG
  have h63 := sl.c63
  rw [hcap] at h63
  have hlv := lv_eq hD hin
  have hGv : NC36Model.G r.1 = 2 ^ (lvOf m - 6) := by unfold NC36Model.G; rw [hlv]; rfl
  have hGp : 0 < NC36Model.G r.1 := by rw [hGv]; exact Nat.two_pow_pos _
  have hN : ∀ j < capAt d'.dmem (at' blk (40 * i)) * 16,
      NewIn r.1 r.2 (ptrAt d'.dmem (at' blk (40 * i)) + BitVec.ofNat 64 j) :=
    newIn_of_block B.nw B.rg B.fresh B.map
  -- `gamma`'s entries
  have hel : ∀ j < NC36Model.G r.1, NC36Model.ptA d'.dmem (ptrAt d'.dmem (at' blk (40 * i))) j =
      NC36Model.gam r.1 i j := fun j hj => by
    have tb := sl.tbl j hj
    rw [hptr] at tb
    unfold NC36Model.ptA
    refine Prod.ext ?_ ?_
    · refine (word_congr fun b hb => ?_).trans tb.1
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact h.new _ (hN _ (by omega))
    · refine (word_congr fun b hb => ?_).trans tb.2
      rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
      exact h.new _ (hN _ (by omega))
  have hlen : lenAt d'.dmem (at' blk (40 * i)) = NC36Model.G r.1 := by
    unfold lenAt
    have sll := sl.len
    rw [hO'] at sll
    rw [wO 16 (by decide), sll, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  have hvec : vecE d'.dmem (at' blk (40 * i)) = (List.range (NC36Model.G r.1)).map (toV ∘ NC36Model.gam r.1 i) := by
    unfold vecE
    rw [hlen, esAt_toV]
    exact List.map_congr_left fun j hj => by
      simp only [Function.comp]; rw [hel j (List.mem_range.mp hj)]
  -- `gamma` as the model's
  have hgam : NC36Model.gam r.1 i = NC36Model.resA m.dmem (ptrAt m.dmem (clE m i)) (lenAt m.dmem (clE m i))
      (word m.dmem (at' (clE m i) 24)).toNat 6 (lvOf m) := by
    funext j
    have e1 : NC36Model.ptP r.1 i = ptrAt m.dmem (clE m i) := (ptP_eq hD hin hiN).trans (hp1 i hiN)
    have e2 : NC36Model.plen r.1 i = lenAt m.dmem (clE m i) := (plen_eq hD hin hiN).trans (hp2 i hiN)
    have e3 : NC36Model.offC r.1 i = (word m.dmem (at' (clE m i) 24)).toNat := by
      rw [offC_eq hD hin hiN, hoff i hiN]
    unfold NC36Model.gam
    rw [e1, e2, e3, hlv]
    refine NC36Model.resA_congr (fun k hk => ?_) j
    have hR := hD.pt i hiN
    rw [hp1 i hiN, hp2 i hiN] at hR
    have hkn : 16 * 6 + 16 * k + 16 ≤ 16 * lenAt m.dmem (clE m i) := by
      unfold BasisEq.midN at hk
      by_cases c1 : lenAt m.dmem (clE m i) < 6
      · simp only [c1, ite_true] at hk; omega
      · by_cases c2 : lenAt m.dmem (clE m i) < logN m - 6
        · simp only [c1, c2, ite_true, ite_false] at hk; omega
        · simp only [c1, c2, ite_false] at hk; omega
    have hb : ∀ o, o + 8 ≤ 16 → ∀ b < 8,
        r.1.dmem.get? (ptrAt m.dmem (clE m i) + BitVec.ofNat 64 (16 * 6) + BitVec.ofNat 64 (16 * k) +
          BitVec.ofNat 64 o + BitVec.ofNat 64 b) =
        m.dmem.get? (ptrAt m.dmem (clE m i) + BitVec.ofNat 64 (16 * 6) + BitVec.ofNat 64 (16 * k) +
          BitVec.ofNat 64 o + BitVec.ofNat 64 b) := fun o ho b hb => by
      rw [BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add,
        ← BitVec.ofNat_add]
      have hq := inRange_add hR.nw (i := 16 * 6 + (16 * k + (o + b))) (by omega)
      exact (hin.toIn.shared _ (.inl (hR.ro _ hq))).trans (hpt i hiN _ hq)
    unfold NC36Model.ptA
    refine Prod.ext (word_congr fun b hb' => ?_) (word_congr fun b hb' => ?_)
    · have := hb 0 (by decide) b hb'
      simpa using this
    · exact hb 8 (by decide) b hb'
  have hcl := claimsOf_getD (m := m) hiN
  have hgm : (List.range (NC36Model.G r.1)).map (toV ∘ NC36Model.gam r.1 i) =
      eqPart (claimAt m.dmem (clE m i)).point (claimAt m.dmem (clE m i)).offset 6 (lvOf m) := by
    unfold claimAt vecE
    rw [eqPart_resA _ _ _ _ _ (by have := hD.lvb; unfold lvOf; omega), hGv, hgam]
  refine ⟨?_, ?_, ?_, ⟨⟨by rw [hlen]; exact hG, h63, fun _ => ⟨B.ne, ?_, ?_, B.nw, B.rg, ?_⟩⟩, fun _ q hq => ?_⟩⟩
  · rw [hvec, hcl, hgm]; rfl
  · show (word d'.dmem (at' (at' blk (40 * i)) 24)).toNat = (claimBlocks (lvOf m) _).rs
    rw [hcl]
    show _ = firstNz (eqPart _ _ 6 (lvOf m))
    rw [← hgm, firstNz_map, show at' (at' blk (40 * i)) 24 = at' blk (40 * i) + BitVec.ofNat 64 24 from rfl,
      wO 24 (by decide), show at' blk (40 * i) + BitVec.ofNat 64 24 = NC36Model.outE r.1 i + BitVec.ofNat 64 24 by
        rw [hO'], sl.fst, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by have := firstNZ_le (NC36Model.gam r.1 i) (NC36Model.G r.1); omega)
  · show (word d'.dmem (at' (at' blk (40 * i)) 32)).toNat = (claimBlocks (lvOf m) _).re
    rw [hcl]
    show _ = endNz (eqPart _ _ 6 (lvOf m))
    rw [← hgm, endNz_map, show at' (at' blk (40 * i)) 32 = at' blk (40 * i) + BitVec.ofNat 64 32 from rfl,
      wO 32 (by decide), show at' blk (40 * i) + BitVec.ofNat 64 32 = NC36Model.outE r.1 i + BitVec.ofNat 64 32 by
        rw [hO'], sl.lst, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by have := lastE_le (NC36Model.gam r.1 i) (NC36Model.G r.1); omega)
  · have h0 := hN 0 (by omega)
    rw [BitVec.add_zero] at h0
    rw [h.reg _ h0]
    exact B.lv
  · intro j hj
    rw [h.new _ (hN j hj)]
    exact B.map j hj
  · refine apart_nb (by omega) (by decide) fun q h1 h2 => ?_
    obtain ⟨j, hj, rfl⟩ := inRange_rep h1
    have hnw := (hN j hj).1
    have hs : (r.1.dmem.get? (ptrAt d'.dmem (at' blk (40 * i)) + BitVec.ofNat 64 j)).isSome := by
      rw [hin.toIn.shared _ (.inr ?_)]
      · exact mapped_get hD.oMap (by
          rw [inRange_iff hD.oNw]
          rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega),
            toNat_add_ofNat _ _ (by omega)] at h2
          omega)
      · show InRange (blk + BitVec.ofNat 64 (40 * t.1)) (40 * (t.2 - t.1)) _
        rw [hn] at he
        rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega),
          toNat_add_ofNat _ _ (by omega)]
        rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega),
          toNat_add_ofNat _ _ (by omega)] at h2
        omega
    rw [hnw] at hs
    exact absurd hs (by decide)
  · obtain ⟨j, hj, rfl⟩ := inRange_rep hq
    have hf := h.fresh _ (hN j hj)
    cases hx : (mE m).dmem.get? (ptrAt d'.dmem (at' blk (40 * i)) + BitVec.ofNat 64 j) with
    | none => rfl
    | some v =>
      have := hk _ (by rw [hx]; rfl)
      rw [hf] at this
      exact absurd this (by decide)

end

end

end X86.Pilot.StackOpenBasis309
