module

public import X86.Pilot.LeafBalanceR872Pre
public import X86.Pilot.LeafBalanceEqTab

/-!
# `prove_balance`: through an `eq_table` call in a round

`etAfter`: from a point of a round (`RC`, its blocks owned), a walk in the frame and `eq_table` into a frame vector
(1816 or 1840): `RC` kept, the new vector holding the model's `eqTable` in a fresh block, which joins the owned ones.
`post_vec'`: `EqTab.Post`'s vector, up to 48 coordinates.
-/

namespace X86.Pilot.LeafBalanceRound

open X86 X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.StackOpenModel
open X86.Pilot.LeafBalanceModel X86.Pilot.LeafBalanceDefs X86.Pilot.LeafBalanceCuts
open X86.Pilot.LeafBalanceCongr X86.Pilot.LeafBalanceLayer
open X86.Pilot.StackOpenDefs (at' psOf PsBytes esAt eAt vecE)
open X86.Pilot.EqTableSerial (nOf rP rV toV lenOf szOf)

@[expose] public section

section
variable [XHost] [AllocModel]

omit [XHost] [AllocModel] in
theorem pow48 {n : Nat} (hn : n ≤ 48) : 2 ^ n * 16 < 2 ^ 63 :=
  calc 2 ^ n * 16 ≤ 2 ^ 48 * 16 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hn)
    _ < 2 ^ 63 := by decide

/-- **`eq_table`'s output**: a vector of `2^n` elements in its fresh block, holding the model's `eqTable`. -/
theorem post_vec' {D : Nat} {m m' : MachineData} (hpre : EqTab.Pre D m) (h : EqTab.Post D m m') (hn : nOf m ≤ 48) :
    capAt m'.dmem (EqTableSerial.outOf m) = 2 ^ nOf m ∧ lenAt m'.dmem (EqTableSerial.outOf m) = 2 ^ nOf m ∧
      ptrAt m'.dmem (EqTableSerial.outOf m) = EqTableSerial.blk m m' ∧
      VecAt m'.dmem (EqTableSerial.outOf m) 16 ∧
      vecE m'.dmem (EqTableSerial.outOf m) = eqTable (esAt m.dmem (rP m) (nOf m)) := by
  obtain ⟨hc, hl, hnz, -, hF, hlive, -, hT, -⟩ := h
  have hlt : 2 ^ nOf m < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by omega)
  have hc' : capAt m'.dmem (EqTableSerial.outOf m) = 2 ^ nOf m := by
    unfold capAt; rw [hc, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hlt
  have hl' : lenAt m'.dmem (EqTableSerial.outOf m) = 2 ^ nOf m := by
    unfold lenAt; rw [hl, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hlt
  have hp : ptrAt m'.dmem (EqTableSerial.outOf m) = EqTableSerial.blk m m' := rfl
  have hsz : capAt m'.dmem (EqTableSerial.outOf m) * 16 = szOf m := by rw [hc', szOf, lenOf, Nat.mul_comm]
  refine ⟨hc', hl', hp, ⟨by rw [hc', hl']; exact Nat.le_refl _,
    by rw [hc']; exact pow48 hn, fun _ => ?_⟩, ?_⟩
  · rw [hp, hsz]
    obtain ⟨hnw, hnone, hmap, hg⟩ := hF
    refine ⟨hnz, hlive, hmap, hnw, hg, ?_⟩
    refine apart_of_out hnw (by unfold szOf lenOf; exact Nat.mul_pos (by decide) (Nat.two_pow_pos _)) (by decide)
      fun i hi hin => ?_
    have e := hnone _ hin
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at e
    have := hpre.oMap i hi
    rw [e] at this
    exact absurd this (by decide)
  · rw [vecE, esAt, hl', hp, LeafBalanceEqTab.esAt_rV, LeafBalanceEqTab.eqTable_eqTab_all]
    refine List.map_congr_left fun j hj => ?_
    obtain ⟨h1, h2⟩ := hT j (List.mem_range.mp hj)
    simp only [eAt, Function.comp, toV, ← h1, ← h2, BitVec.add_assoc, BitVec.ofNat_add]

variable {C : LeafBalanceModel.Callees} {I : In} {K D : Nat} {m : MachineData}

/-- High frame bytes are no save. -/
theorem hi_sv (hpre : Pre C I K m) {X : BitVec 64 → Prop}
    (hX : ∀ q, X q → (B m).toNat + 640 ≤ q.toNat ∧ q.toNat < (B m).toNat + 2368) :
    ∀ p ∈ svWs m, ∀ i < 8, ¬X (SA m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 i) := by
  intro p hp i hi hx
  obtain ⟨g1, g2, g3, -⟩ := geo hpre
  have ho : p.1 ≤ 48 := by
    simp only [svWs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  have h := hX _ hx
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, sa_toNat hpre (by omega)] at h
  omega

/-- High frame bytes are no fixed word. -/
theorem hi_fix (hpre : Pre C I K m) {X : BitVec 64 → Prop}
    (hX : ∀ q, X q → (B m).toNat + 640 ≤ q.toNat ∧ q.toNat < (B m).toNat + 2368) :
    ∀ p ∈ fixW m, ∀ i < 8, ¬X (B m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 i) := by
  intro p hp i hi hx
  have ho : p.1 ≤ 624 := by
    simp only [fixW, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> simp
  have h := hX _ hx
  rw [b_add, fa_toNat hpre (by omega)] at h
  omega

/-- A byte outside the stack is in none of the frame ranges `RC` reads. -/
theorem rc_out (hpre : Pre C I K m) {q : BitVec 64} (h : ¬InRange (Stack K m).1 (Stack K m).2 q) :
    ¬InRange (fa m 8) 8 q ∧ ¬InRange (fa m 24) 16 q ∧ ¬InRange (fa m 64) 8 q ∧
      ¬InRange (fa m 80) 40 q ∧ ¬InRange (fa m 128) 16 q ∧ ¬InRange (fa m 376) 168 q ∧ ¬InRange (fa m 1728) 72 q ∧
      ¬InRange (fa m 2080) 264 q := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := geo hpre
  rw [inStack_iff hpre, g4, g5] at h
  rw [inF_iff hpre (by decide), inF_iff hpre (by decide), inF_iff hpre (by decide), inF_iff hpre (by decide),
    inF_iff hpre (by decide), inF_iff hpre (by decide), inF_iff hpre (by decide), inF_iff hpre (by decide)]
  omega

omit [XHost] [AllocModel] in
/-- A byte of data memory is no byte of a block fresh since. -/
theorem fresh_apart {d : DataMem} {p a : BitVec 64} {n k : Nat} (hfr : ∀ i < n, d.get? (p + BitVec.ofNat 64 i) = none)
    (ha : NoWrap a k) (hk : 0 < k) (hn : 0 < n) (hm : ∀ q, InRange a k q → (d.get? q).isSome) : Apart p n a k :=
  (apart_of_out ha hk hn fun i hi hin => by have := hm _ hin; rw [hfr i hi] at this; exact absurd this (by decide)).symm

/-- **Through `eq_table`** into frame vector `o` from a point of a round, after a walk in the frame. -/
theorem etAfter (hpre : Pre C I K m) (hKe : D + 640 ≤ K) {al : List V} {be : V} {point : List V}
    {ls : List (List (List V × Ones))} {lam : V} {j : Nat} {r : Option V} {L : LSt} {chi : List V}
    {st st1 st2 : MachineState} (hrc : RC C I K m al be point ls lam j r L chi st) {Z : List (BitVec 64 × Nat)}
    (hown : Own K m st.data.dmem (rcBlks st.data.dmem m ++ Z)) {lim : List (Nat × Nat × Nat)}
    (hlim : limOk lim = true) (hlR : limR lim = true) (hf1 : SameOutside st.data.dmem st1.data.dmem (FW m lim))
    (hk1 : Kept st.data.dmem st1.data.dmem) (hs1 : (rspOf st1.data).toNat = (B m).toNat - 8)
    (hrbp1 : reg st1.data .rbp = reg st.data .rbp) (hdf1 : st1.data.df = st.data.df) {o : Nat}
    (ho : o = 1816 ∨ o = 1840) (hdi : EqTableSerial.outOf st1.data = fa m o) (hpre1 : EqTab.Pre D st1.data)
    (hn : nOf st1.data ≤ 48) (hq : EqTab.Post D st1.data st2.data) (hsp2 : rspOf st2.data = rspOf st1.data + 8#64) :
    RC C I K m al be point ls lam j r L chi st2 ∧ rcBlks st2.data.dmem m = rcBlks st.data.dmem m ∧
      Own K m st2.data.dmem (blkR st2.data.dmem (fa m o) 16 :: (rcBlks st.data.dmem m ++ Z)) ∧
      (∀ r ∈ rcBlks st.data.dmem m ++ Z, Ag st.data.dmem st2.data.dmem r.1 r.2 ∧
        (r.2 ≠ 0 → live st2.data.dmem r.1 = live st.data.dmem r.1)) ∧
      VecAt st2.data.dmem (fa m o) 16 ∧
      vecE st2.data.dmem (fa m o) = eqTable (esAt st1.data.dmem (rP st1.data) (nOf st1.data)) ∧
      capAt st2.data.dmem (fa m o) = 2 ^ nOf st1.data ∧
      SameOutside st1.data.dmem st2.data.dmem (fun q => InRange (fa m o) 24 q ∨ q.toNat < (B m).toNat ∨
        InRange base size q ∨ st1.data.dmem.get? q = none) ∧
      psOf st2.data.dmem (psR m) = psOf st.data.dmem (psR m) := by
  have hbd := hrc.bd
  obtain ⟨g1, g2, g3, g4, g5⟩ := geo hpre
  obtain ⟨e0, eB⟩ := b0_toNat hpre (by omega)
  have hfo := fa_toNat hpre (m := m) (o := o) (by omega)
  have hZ : EqTab.Z D (nOf st1.data) ≤ stack + D + 624 := by unfold EqTab.Z; omega
  have hKn : (EqTab.K D st1.data).toNat = (B m).toNat - 8 - EqTab.Z D (nOf st1.data) := by
    unfold EqTab.K; rw [toNat_below (by unfold EqTab.Z; omega), hs1]
  have hwN := hpre1.wNw
  have hWS : ∀ q, InRange (EqTab.K D st1.data) (EqTab.Z D (nOf st1.data)) q →
      InRange (Stack K m).1 (Stack K m).2 q ∧ q.toNat < (B m).toNat := fun q hq => by
    rw [X86.Sym.inRange_iff (hwN.mono (by omega)), hKn] at hq
    rw [inStack_iff hpre, g4, g5]
    omega
  have hpv := post_vec' hpre1 hq hn
  rw [hdi] at hpv
  obtain ⟨hc, hl, hnz, -, hF, hlive, hlo, -, hfr2, hsv2⟩ := hq
  have hfr2' : SameOutside st1.data.dmem st2.data.dmem (fun q => InRange (fa m o) 24 q ∨ q.toNat < (B m).toNat ∨
      InRange base size q ∨ st1.data.dmem.get? q = none) := hfr2.mono fun q hq => by
    rcases hq with hq | hq | hq | hq
    · rw [hdi] at hq; exact .inl hq
    · exact .inr (.inl (hWS q hq).2)
    · exact .inr (.inr (.inl hq))
    · exact .inr (.inr (.inr hq))
  have hk2 : Kept st1.data.dmem st2.data.dmem := hsv2.2.1
  have hfoS : ∀ q, InRange (fa m o) 24 q → InRange (Stack K m).1 (Stack K m).2 q ∧
      (B m).toNat + 640 ≤ q.toNat ∧ q.toNat < (B m).toNat + 2368 := fun q hq => by
    rw [inF_iff hpre (by omega)] at hq
    rw [inStack_iff hpre, g4, g5]
    omega
  -- the whole step's writes
  let Y : BitVec 64 → Prop := fun q => FW m lim q ∨ InRange (fa m o) 24 q ∨ q.toNat < (B m).toNat ∧
    InRange (Stack K m).1 (Stack K m).2 q ∨ InRange base size q ∨ st.data.dmem.get? q = none
  have hnone : ∀ q, st1.data.dmem.get? q = none → st.data.dmem.get? q = none := fun q h1 => by
    cases hs : st.data.dmem.get? q with
    | none => rfl
    | some v =>
      have := hk1 q (by rw [hs]; rfl)
      rw [h1] at this
      exact absurd this (by decide)
  have hf : SameOutside st.data.dmem st2.data.dmem Y := fun q hq => by
    simp only [Y, not_or] at hq
    obtain ⟨n1, n2, n3, n4, n5⟩ := hq
    rw [hfr2 q fun hx => ?_, hf1 q n1]
    rcases hx with hx | hx | hx | hx
    · rw [hdi] at hx; exact n2 hx
    · exact n3 ⟨(hWS q hx).2, (hWS q hx).1⟩
    · exact n4 hx
    · exact n5 (hnone q hx)
  have hk : Kept st.data.dmem st2.data.dmem := hk1.trans hk2
  have hYc : ∀ q, Y q → InRange (Stack K m).1 (Stack K m).2 q ∨ InRange base size q ∨
      st.data.dmem.get? q = none := fun q hq => by
    rcases hq with h | h | h | h | h
    · exact .inl (fw_stack hpre (by omega) hlim h)
    · exact .inl (hfoS q h).1
    · exact .inl h.2
    · exact .inr (.inl h)
    · exact .inr (.inr h)
  -- the registry
  have hl1 : ∀ q, live st1.data.dmem q = live st.data.dmem q := live_eq hf1 fun i hi hx =>
    LeafBalanceStepKit.stack_notBase hpre (fw_stack hpre (by omega) hlim hx) (inRange_add base_nw hi)
  have hl' : ∀ q, (st.data.dmem.get? q).isSome → live st2.data.dmem q = live st.data.dmem q := fun q hs => by
    rw [hlo q (fun he => ?_) (hk1 q hs), hl1]
    have h1 := hk1 q hs
    have := hF.2.1 0 (by unfold szOf lenOf; exact Nat.mul_pos (by decide) (Nat.two_pow_pos _))
    rw [BitVec.add_zero, ← he] at this
    rw [this] at h1
    exact absurd h1 (by decide)
  have hsM := stack_mapped hpre hbd
  have hSm : ∀ q, InRange (Stack K m).1 (Stack K m).2 q → (st.data.dmem.get? q).isSome := fun q hq => by
    have e : (Stack K m).1 + BitVec.ofNat 64 (q - (Stack K m).1).toNat = q := by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
    have := hsM _ hq
    rwa [e] at this
  have hsvY : ∀ p ∈ svWs m, ∀ i < 8, ¬Y (SA m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 i) := by
    intro p hp i hi hy
    have hS := sv_stack hpre p hp i hi
    rcases hy with h | h | h | h | h
    · exact fw_sv hpre (by omega) hlim p hp i hi h
    · exact hi_sv hpre (X := fun q => InRange (fa m o) 24 q) (fun q hq => (hfoS q hq).2) p hp i hi h
    · exact bw_sv hpre (X := fun q => q.toNat < (B m).toNat ∧ InRange (Stack K m).1 (Stack K m).2 q)
        (fun q hq => hq.1) p hp i hi h
    · exact LeafBalanceStepKit.stack_notBase hpre hS h
    · have := hSm _ hS; rw [h] at this; exact absurd this (by decide)
  have hwsY : ∀ p ∈ fixW m, ∀ i < 8, ¬Y (B m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 i) := by
    intro p hp i hi hy
    have hS := fix_stack hpre (by omega) p hp i hi
    rcases hy with h | h | h | h | h
    · exact fw_fix hpre (by omega) hlim p hp i hi h
    · exact hi_fix hpre (X := fun q => InRange (fa m o) 24 q) (fun q hq => (hfoS q hq).2) p hp i hi h
    · exact bw_fix hpre (X := fun q => q.toNat < (B m).toNat ∧ InRange (Stack K m).1 (Stack K m).2 q)
        (fun q hq => hq.1) p hp i hi h
    · exact LeafBalanceStepKit.stack_notBase hpre hS h
    · have := hSm _ hS; rw [h] at this; exact absurd this (by decide)
  have hrsp2 : rspOf st2.data = B m := by
    apply BitVec.eq_of_toNat_eq
    rw [hsp2, X86.Sym.toNat_add_ofNat _ _ (by omega), hs1]
    omega
  obtain ⟨hb2, hps2, hpb2, hpc2⟩ := Body.fresh hpre hbd hYc hf hk hl' hsvY hwsY hrsp2
    ((hsv2.1 .rbp rfl).trans hrbp1) (hsv2.2.2.trans hdf1)
  -- `RC`
  obtain ⟨hrc2, hrcE, hagL⟩ := RC.keep hpre hrc hb2 hown hf (fun q hq => (hYc q hq).elim .inl fun h =>
      .inr (.inr h)) (fun q hq => by
      rcases hq with h | h | h | h | h
      · exact fw_rc hpre (by omega) hlim hlR h
      · rw [inF_iff hpre (by omega)] at h
        rw [inF_iff hpre (by decide), inF_iff hpre (by decide), inF_iff hpre (by decide), inF_iff hpre (by decide),
          inF_iff hpre (by decide), inF_iff hpre (by decide), inF_iff hpre (by decide), inF_iff hpre (by decide)]
        omega
      · have := h.1
        rw [inF_iff hpre (by decide), inF_iff hpre (by decide), inF_iff hpre (by decide), inF_iff hpre (by decide),
          inF_iff hpre (by decide), inF_iff hpre (by decide), inF_iff hpre (by decide), inF_iff hpre (by decide)]
        omega
      · exact rc_out hpre fun hs => LeafBalanceStepKit.stack_notBase hpre hs h
      · exact rc_out hpre fun hs => by have := hSm _ hs; rw [h] at this; exact absurd this (by decide))
    (fun q hs _ _ => hl' q hs) hps2
  -- the new block
  obtain ⟨pc, pl, pp, pV, pE⟩ := hpv
  have hn0 : 0 < szOf st1.data := by unfold szOf lenOf; exact Nat.mul_pos (by decide) (Nat.two_pow_pos _)
  have hblk : blkR st2.data.dmem (fa m o) 16 = (EqTableSerial.blk st1.data st2.data, szOf st1.data) := by
    simp only [blkR, blkAt_eq, pc, pp, szOf, lenOf, Nat.mul_comm]
  have hfr1 : ∀ i < szOf st1.data, st.data.dmem.get? (EqTableSerial.blk st1.data st2.data + BitVec.ofNat 64 i) =
      none := fun i hi => hnone _ (hF.2.1 i hi)
  have hm0 : ∀ q, st.data.dmem.get? q = none → m.dmem.get? q = none ∨ PsBlk m q := fun q hq => by
    by_cases hb : PsBlk m q
    · exact .inr hb
    · refine .inl ?_
      cases hm0 : m.dmem.get? q with
      | none => rfl
      | some v =>
        have := hbd.ko q hb (by rw [hm0]; rfl)
        rw [hq] at this
        exact absurd this (by decide)
  have hown2 := Own.keep hown (fun r hr => (hagL r hr).2) (fun r hr => (hagL r hr).1) hpb2 hpc2
  have hpsM : ∀ q, InRange (psR m) 280 q → (st.data.dmem.get? q).isSome := fun q hq =>
    (hbd.psS q ((LeafBalancePsKit.psBytes_split _ _ _).mpr (.inl hq))).1
  have houtM : ∀ q, InRange (outOf m) 312 q → (st.data.dmem.get? q).isSome := fun q hq => by
    have e : outOf m + BitVec.ofNat 64 (q - outOf m).toNat = q := by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
    have hq' := hpre.oMap (q - outOf m).toNat (by unfold InRange at hq; exact hq)
    rw [e] at hq'
    exact hbd.ko q (fun hb => (hpre.pbX q hb).1 hq) hq'
  refine ⟨hrc2, hrcE, ?_, hagL, pV, pE, pc, hfr2', hps2⟩
  rw [hblk]
  refine Own.cons hown2 (fun _ => ⟨hlive, hF.2.2.1, hF.1⟩) (fun i hi => hm0 _ (hfr1 i hi)) (fun r hr _ h0 => ?_)
    (fun i hi hps => ?_) (fun i hi hpc => ?_)
  · rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨-, o2, o3⟩ := hown.live r hr h0
      exact fresh_apart hfr1 o3 (Nat.pos_of_ne_zero h0) hn0 fun q hq => by
        have e : r.1 + BitVec.ofNat 64 (q - r.1).toNat = q := by
          rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
        have := o2 (q - r.1).toNat (by unfold InRange at hq; exact hq)
        rwa [e] at this
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · exact fresh_apart hfr1 hpre.oNw (by show (0 : Nat) < 312; decide) hn0 houtM
      · exact fresh_apart hfr1 (LeafBalanceStepKit.stack_ok hpre).1 (Nat.pos_of_ne_zero h0) hn0 hSm
      · exact hF.2.2.2
      · exact fresh_apart hfr1 hpre.psN (by show (0 : Nat) < 280; decide) hn0 hpsM
  · have := (hbd.psS _ (hpb2 _ hps)).1
    rw [hfr1 i hi] at this
    exact absurd this (by decide)
  · have := LeafBalanceStepKit.psCap_mapped hbd.psOk (hpc2 _ hpc)
    rw [hfr1 i hi] at this
    exact absurd this (by decide)

end

end

end X86.Pilot.LeafBalanceRound
