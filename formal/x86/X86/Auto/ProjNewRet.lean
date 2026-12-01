module

public import X86.Auto.ProjNewTurn
public meta import X86.Auto.ProjNewTurn
public meta import X86.Sym

/-!
# `Projection::new`: the return, `PostV` from the final state

`postOf` assembles `PostV` from what the two returns (the empty rings' and the loop's exit) share: the state `d1` after
`from_elem` (`Inv1`), the changes since (`Eff d1 d' (Wc m rp)`), the runs' block and the words the return stores.
-/

namespace X86.Auto.ProjNew

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Auto.V X86.Pilot X86.Code.F.New_354f5ef1

@[expose] public section

section
variable [AllocModel]

/-- Two changes in turn: inside `F`, then inside `G`. Meant for X86/Auto. -/
theorem Eff.trans' {a b c : DataMem} {F G : List Rng} (h1 : Eff a b F) (h2 : Eff b c G) : Eff a c (F ++ G) := by
  refine ⟨fun p hp => ?_, h1.kept.trans h2.kept⟩
  have hF : ¬ ((∃ c ∈ F, In c p) ∨ InRange base size p ∨ a.get? p = none) := fun h => hp (by
    rcases h with ⟨c, hc, hin⟩ | h | h
    · exact .inl ⟨c, List.mem_append_left _ hc, hin⟩
    · exact .inr (.inl h)
    · exact .inr (.inr h))
  have hG : ¬ ((∃ c ∈ G, In c p) ∨ InRange base size p ∨ b.get? p = none) := fun h => by
    have e1 := h1.same p hF
    refine hp ?_
    rcases h with ⟨c, hc, hin⟩ | h | h
    · exact .inl ⟨c, List.mem_append_right _ hc, hin⟩
    · exact .inr (.inl h)
    · exact absurd (by rw [e1] at h; exact h) (fun h' => hp (.inr (.inr h')) |>.elim)
  rw [h2.same p hG, h1.same p hF]

/-- A change inside `L` is one inside `F` when each cell of `L` lies in `F` or was not data memory. Meant for
X86/Auto. -/
theorem Eff.mono' {a b : DataMem} {L F : List Rng} (h : Eff a b L)
    (hs : ∀ x ∈ L, ∀ p, In x p → (∃ y ∈ F, In y p) ∨ a.get? p = none) : Eff a b F := by
  refine ⟨fun p hp => h.same p fun hc => hp ?_, h.kept⟩
  rcases hc with ⟨x, hx, hin⟩ | hc | hc
  · rcases hs x hx p hin with h' | h'
    · exact .inl h'
    · exact .inr (.inr h')
  · exact .inr (.inl hc)
  · exact .inr (.inr hc)

end

section
variable [XHostV] [AllocModel] {m : MachineData}

omit [XHostV] in
/-- **`PostV` from the final state** `d'`. -/
theorem postOf (hp : PreV m) {g : Nat → BitVec 64} {d1 d' : MachineData} (hI1 : Inv1 m g d1) (rp : BitVec 64)
    (hEff : Eff d1.dmem d'.dmem (Wc m rp)) (hsav : Saved m d')
    (hRing : rn m ≠ 0 → rp ≠ 0 ∧ Fresh m.dmem d'.dmem rp (3136 * rn m) ∧
      Fresh d1.dmem d'.dmem rp (3136 * rn m) ∧
      live d'.dmem rp = some (3136 * rn m) ∧ rp.toNat % 32 = 0 ∧ Done d' rp (rn m))
    (hRing0 : rn m = 0 → rp = 32) (hlive : ∀ q, (rn m ≠ 0 → q ≠ rp) → live d'.dmem q = live d1.dmem q)
    (w0 : word d'.dmem (outP m) = 0) (w1 : (word d'.dmem (outP m + BitVec.ofNat 64 544)).toNat = rn m)
    (w2 : word d'.dmem (outP m + BitVec.ofNat 64 552) = rp) (w3 : (word d'.dmem (outP m + BitVec.ofNat 64 560)).toNat
        = rn m)
    (w4 : word d'.dmem (outP m + BitVec.ofNat 64 568) = termsP m)
    (w5 : word d'.dmem (outP m + BitVec.ofNat 64 576) = startW m) (w6 : word d'.dmem (outP m + BitVec.ofNat 64 584)
        = endW m) :
    PostV m d' := by
  obtain ⟨qp, qc, hqn, hq63, hqc, hqp, hql, hqf, hqz, hqreg, hterm, hEffM, h20, h21⟩ := hI1
  have hwc := hp.sep.cell (c := (W m, stack + 400)) (by simp [own])
  have hoc := hp.sep.cell (c := (outP m, 592)) (by simp [own])
  have hap := hp.sep.ap_own (i := 1) (j := 0) rfl rfl (by decide)
  have hoN : NoWrap (outP m) 592 := hoc.2.1
  have hwN : NoWrap (W m) (stack + 400) := hwc.2.1
  have hwo : ∀ (o n : Nat), 0 < n → o + n ≤ 592 → Wi (outP m + BitVec.ofNat 64 o, n) (outP m, 592) := by
    intro o n hn0 hon
    show (outP m).toNat ≤ (outP m + BitVec.ofNat 64 o).toNat ∧
      (outP m + BitVec.ofNat 64 o).toNat + n ≤ (outP m).toNat + 592
    rw [toNat_add_ofNat _ _ (by unfold NoWrap at hoN; omega_only [hoN, hon, hn0])]
    omega_only [hon]
  -- every cell of the change lies in the contract's cells or was not data memory
  have hEffF : Eff m.dmem d'.dmem [(W m, stack + 400), (outP m, 592)] := by
    refine Eff.mono' (Eff.trans' hEffM hEff) ?_
    intro x hx p hin
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, Wc] at hx
    rcases hx with (rfl | rfl) | rfl | rfl | rfl | rfl
    · exact .inl ⟨(W m, stack + 400), by simp, hin⟩
    · exact .inl ⟨(outP m, 592), by simp, in_wi (hwo 520 24 (by omega) (by omega)) hoN hin⟩
    · exact .inl ⟨(W m, stack + 400), by simp, hin⟩
    · have := hwo 0 8 (by omega) (by omega)
      rw [BitVec.add_zero] at this
      exact .inl ⟨(outP m, 592), by simp, in_wi this hoN hin⟩
    · exact .inl ⟨(outP m, 592), by simp, in_wi (hwo 544 48 (by omega) (by omega)) hoN hin⟩
    · by_cases hn : rn m = 0
      · rw [hn] at hin
        exact absurd hin (by unfold In InRange; omega)
      · exact .inr (fresh_none (hRing hn).2.1.1 (hRing hn).2.1.2.1 hin)
  have hmapW : ∀ a, In (W m, stack + 400) a → (m.dmem.get? a).isSome := fun a h => mapped_at hwc.1 hwN h
  have hmapO : ∀ a, In (outP m, 592) a → (m.dmem.get? a).isSome := fun a h => mapped_at hoc.1 hoN h
  have hqN : qc ≠ 0 → NoWrap qp (qc * 16) := fun h => (hqf h).2.1.1
  have hoN' : (outP m).toNat + 592 ≤ 2 ^ 64 := hoN
  have e64 : (2 : Nat) ^ 64 = 18446744073709551616 := by decide +kernel
  rw [e64] at hoN'
  have ho520 : (outP m + BitVec.ofNat 64 520).toNat = (outP m).toNat + 520 := toNat_add_ofNat _ _ (by omega_only [hoN'])
  have ho544 : (outP m + BitVec.ofNat 64 544).toNat = (outP m).toNat + 544 := toNat_add_ofNat _ _ (by omega_only [hoN'])
  have hn520 : NoWrap (outP m + BitVec.ofNat 64 520) 24 := by unfold NoWrap; omega_only [ho520, hoN']
  have hn544 : NoWrap (outP m + BitVec.ofNat 64 544) 48 := by unfold NoWrap; omega_only [ho544, hoN']
  have hnO8 : NoWrap (outP m) 8 := by unfold NoWrap; omega_only [hoN']
  have hq_unch : ∀ a, (In (outP m + BitVec.ofNat 64 520, 24) a ∨ (qc ≠ 0 ∧ In (qp, qc * 16) a)) →
      d'.dmem.get? a = d1.dmem.get? a := by
    intro a ha
    refine hEff.same a ?_
    have hmq : ∀ h0 : qc ≠ 0, In (qp, qc * 16) a → m.dmem.get? a = none := fun h0 h =>
      fresh_none (hqf h0).2.1.1 (hqf h0).2.1.2.1 h
    rintro (⟨c, hc, hin⟩ | hr | hnone)
    · simp only [Wc, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl
      · rcases ha with h | ⟨h0, h⟩
        · exact not_in_ap hap hoN hwN (in_wi (hwo 520 24 (by omega) (by omega)) hoN h) hin
        · have := hmapW a hin
          rw [hmq h0 h] at this
          cases this
      · rcases ha with h | ⟨h0, h⟩
        · have h1 := (inRange_iff hn520).mp h
          have h2 := (inRange_iff hnO8).mp hin
          omega_only [h1, h2, ho520]
        · have := hmapO a (in_wi (by
            show (outP m).toNat ≤ (outP m).toNat ∧ (outP m).toNat + 8 ≤ (outP m).toNat + 592
            omega) hoN hin)
          rw [hmq h0 h] at this
          cases this
      · rcases ha with h | ⟨h0, h⟩
        · have h1 := (inRange_iff hn520).mp h
          have h2 := (inRange_iff hn544).mp hin
          omega_only [h1, h2, ho520, ho544]
        · have := hmapO a (in_wi (hwo 544 48 (by omega) (by omega)) hoN hin)
          rw [hmq h0 h] at this
          cases this
      · by_cases hn : rn m = 0
        · rw [hn] at hin
          exact absurd hin (by unfold In InRange; omega)
        · rcases ha with h | ⟨h0, h⟩
          · have := hmapO a (in_wi (hwo 520 24 (by omega) (by omega)) hoN h)
            rw [fresh_none (hRing hn).2.1.1 (hRing hn).2.1.2.1 hin] at this
            cases this
          · have hm1 := (hqf h0).2.1.2.2.1
            have := mapped_at hm1 (hqN h0) h
            rw [fresh_none (hRing hn).2.2.1.1 (hRing hn).2.2.1.2.1 hin] at this
            cases this
    · rcases ha with h | ⟨h0, h⟩
      · have hoReg : Apart (outP m) 592 base size := hoc.2.2
        have hA2 : Apart (outP m + BitVec.ofNat 64 520) 24 base size := by
          unfold Apart at hoReg ⊢
          omega_only [hoReg, ho520, hoN']
        exact (not_in_apart hn520 base_nw hA2 h hr).elim
      · exact not_in_apart (hqN h0) base_nw (hqf h0).2.1.2.2.2 h hr
    · rcases ha with h | ⟨h0, h⟩
      · have := hEffM.kept a (hmapO a (in_wi (hwo 520 24 (by omega) (by omega)) hoN h))
        rw [hnone] at this
        cases this
      · have := mapped_at (hqf h0).2.1.2.2.1 (hqN h0) h
        rw [hnone] at this
        cases this
  have hqmap : ∀ h0 : qc ≠ 0, Mapped d1.dmem qp (qc * 16) := fun h0 => (hqf h0).2.1.2.2.1
  have hqne : ∀ h0 : qc ≠ 0, rn m ≠ 0 → qp ≠ rp := by
    intro h0 hn hq
    have h1 := mapped_at (hqmap h0) (hqN h0) (in_off qp (show 0 < qc * 16 by omega) : In (qp, qc * 16) (qp
        + BitVec.ofNat 64 0))
    rw [BitVec.add_zero] at h1
    have h2 := (hRing hn).2.2.1.2.1 0 (by omega)
    rw [BitVec.add_zero, ← hq] at h2
    rw [h2] at h1
    cases h1
  -- the result's `q` header and block are as after `from_elem`
  have hmemh : ∀ c i : Nat, 520 ≤ c → c + i < 544 →
      In (outP m + BitVec.ofNat 64 520, 24) (outP m + BitVec.ofNat 64 c + BitVec.ofNat 64 i) := by
    intro c i h1 h2
    have hc : (outP m + BitVec.ofNat 64 c).toNat = (outP m).toNat + c := toNat_add_ofNat _ _ (by omega_only [hoN', h2])
    have hci : (outP m + BitVec.ofNat 64 c + BitVec.ofNat 64 i).toNat = (outP m).toNat + c + i := by
      rw [toNat_add_ofNat _ _ (by omega_only [hc, hoN', h2]), hc]
    refine (inRange_iff hn520).mpr ?_
    rw [hci, ho520]
    omega_only [h1, h2]
  have hcapw : word d'.dmem (outP m + BitVec.ofNat 64 520) = word d1.dmem (outP m + BitVec.ofNat 64 520) :=
    word_congr fun i hi => hq_unch _ (.inl (hmemh 520 i (by omega) (by omega)))
  have hptrw : word d'.dmem (outP m + BitVec.ofNat 64 528) = word d1.dmem (outP m + BitVec.ofNat 64 528) :=
    word_congr fun i hi => hq_unch _ (.inl (hmemh 528 i (by omega) (by omega)))
  have hlenw : word d'.dmem (outP m + BitVec.ofNat 64 536) = word d1.dmem (outP m + BitVec.ofNat 64 536) :=
    word_congr fun i hi => hq_unch _ (.inl (hmemh 536 i (by omega) (by omega)))
  have hmemb : ∀ h0 : qc ≠ 0, ∀ c i : Nat, c + i < qc * 16 →
      In (qp, qc * 16) (qp + BitVec.ofNat 64 c + BitVec.ofNat 64 i) := by
    intro h0 c i h2
    have hn := hqN h0
    unfold NoWrap at hn
    have hc : (qp + BitVec.ofNat 64 c).toNat = qp.toNat + c := toNat_add_ofNat _ _ (by omega_only [hn, h2])
    have hci : (qp + BitVec.ofNat 64 c + BitVec.ofNat 64 i).toNat = qp.toNat + c + i := by
      rw [toNat_add_ofNat _ _ (by omega_only [hc, hn, h2]), hc]
    refine (inRange_iff (hqN h0)).mpr ?_
    rw [hci]
    omega_only [h2]
  refine ⟨qp, rp, qc, hqn, hq63, hEffF, hsav, ?_, ?_, ?_, hRing0, w0, ?_, ?_, ?_, ?_, ?_, w4, w5, w6⟩
  · intro h0
    obtain ⟨hne, hFr, hlv⟩ := hqf h0
    refine ⟨hne, ⟨hFr.1, hFr.2.1, hFr.2.2.1.of_kept hEff.kept, hFr.2.2.2⟩, ?_⟩
    by_cases hn : rn m = 0
    · rw [hlive qp (fun h => absurd hn h)]; exact hlv
    · rw [hlive qp (fun _ => hqne h0 hn)]; exact hlv
  · intro hn
    obtain ⟨hne, hFm, hFd, hlv, hal, -⟩ := hRing hn
    refine ⟨hne, hFm, hlv, hal, fun h0 => ?_⟩
    have := sep_fresh (hqmap h0) hFd.2.1
    rwa [show 16 * qc = qc * 16 from Nat.mul_comm _ _]
  · intro q hq1 hq2 hdata
    rw [hlive q hq2]
    exact hqreg q hq1 hdata
  · rw [hcapw]; exact hqc
  · rw [hptrw]; exact hqp
  · rw [hlenw]; exact hql
  · intro t ht
    have h0 : qc ≠ 0 := by omega_only [hqn, ht]
    have hw : ∀ c : Nat, c + 8 ≤ qc * 16 → word d'.dmem (qp + BitVec.ofNat 64 c) = word d1.dmem (qp
        + BitVec.ofNat 64 c) :=
      fun c hc => word_congr fun i hi => hq_unch _ (.inr ⟨h0, hmemb h0 c i (by omega_only [hc, hi])⟩)
    have hz := hqz t ht
    rw [hw (16 * t) (by omega_only [hqn, ht]), hw (16 * t + 8) (by omega_only [hqn, ht])]
    exact hz
  · refine ⟨?_, ?_, ?_, ?_, Nat.le_refl _, ?_⟩
    · by_cases hn : rn m = 0
      · rw [hRing0 hn]; decide
      · exact (hRing hn).1
    · show (word d'.dmem (outP m + BitVec.ofNat 64 544)).toNat = rn m
      exact w1
    · show word d'.dmem (outP m + BitVec.ofNat 64 544 + BitVec.ofNat 64 8) = rp
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact w2
    · show (word d'.dmem (outP m + BitVec.ofNat 64 544 + BitVec.ofNat 64 16)).toNat = rn m
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact w3
    · intro i hi
      have hn : rn m ≠ 0 := by omega
      exact propext ⟨fun _ => trivial, fun _ => (hRing hn).2.2.2.2.2 i hi⟩
end

end

end X86.Auto.ProjNew
