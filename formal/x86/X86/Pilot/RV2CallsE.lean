module

public import X86.Pilot.RV2CallsD

/-!
# `whir::replay_whir`: back from `merkle_paths`

`mpStep`: the result's tag and error word as the model's `merk` at the level's shape (`block_length = 2 ^ k`, the leaf
words in R9, the queries in their block), the opening offset advanced on `Ok`, the sponge and the ground word kept.
-/

namespace X86.Pilot.RV2

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit
open X86.Model.Sponge
open X86.Pilot.SpongeModel (spongeOf spongeOf_congr len_pending)
open X86.Pilot.ReplaySc (nin0 nin_sub apart_in)
open X86.Pilot.PushLoopKit (in_split)

@[expose] public section

variable [AllocModel] [XHostV]

theorem mpStep {m d1 d2 : MachineData} (hpre : Pre m) {s : Sponge} {o oo : Nat} (hM : Mem m s o oo d1.dmem)
    (hdi : reg d1 .rdi = B m + BitVec.ofNat 64 64) (hsi : reg d1 .rsi = selfOf m) (hsp : rspOf d1 = B m)
    {l : Nat} (hk : (wpOf m).k l < 64) (hdx : reg d1 .rdx = BitVec.ofNat 64 ((wpOf m).bl l))
    (hr9 : reg d1 .r9 = BitVec.ofNat 64 (lw l)) {q : BitVec 64} {qs : List (BitVec 64)} (hcx : reg d1 .rcx = q)
    (hr8 : reg d1 .r8 = BitVec.ofNat 64 qs.length) (hq : QB m q qs d1.dmem) (hpost : MerklePaths.Post d1 d2) :
    (∀ x, merk (wpOf m) l qs (s, o, oo) = .ok x → X86.word d2.dmem (B m + BitVec.ofNat 64 64) = 0 ∧
      Mem m x.1 x.2.1 x.2.2 d2.dmem) ∧
    (∀ e, merk (wpOf m) l qs (s, o, oo) = .error e → X86.word d2.dmem (B m + BitVec.ofNat 64 64) = 1 ∧
      X86.word d2.dmem (B m + BitVec.ofNat 64 72) = e) ∧
    X86.word d2.dmem (selfOf m) = X86.word d1.dmem (selfOf m) ∧ SameOutside d1.dmem d2.dmem (XT m) ∧
    Saved d1 d2 := by
  have hs : MerklePaths.selfOf d1 = selfOf m := hsi
  have ho : MerklePaths.outOf d1 = B m + BitVec.ofNat 64 64 := hdi
  obtain ⟨hpr, hoff, hoc, hv⟩ := mp_vec hpre hM hsi
  obtain ⟨hw0, hw8, -, -, hwoff, hfr, hsv⟩ := hpost
  have hpw : MerklePaths.pow2 d1 = true := by
    unfold MerklePaths.pow2 MerklePaths.blkOf
    rw [show d1.regs.get64 .rdx = _ from hdx]
    exact pow2_all ⟨_, hk⟩
  have hh : MerklePaths.hOf d1 = BitVec.ofNat 64 ((wpOf m).k l) := by
    unfold MerklePaths.hOf MerklePaths.blkOf
    rw [show d1.regs.get64 .rdx = _ from hdx]
    exact (WsqModel.pow_facts ⟨_, hk⟩).1
  have hinr : MerklePaths.inr d1 = decide (oo < (wpOf m).oc) := by unfold MerklePaths.inr; rw [hoff, hoc]
  have hw := hq.nw
  unfold NoWrap at hw
  have hql : MerklePaths.qlOf d1 = qs.length := by
    unfold MerklePaths.qlOf; rw [show d1.regs.get64 .r8 = _ from hr8, lt64 (n := qs.length) (by omega)]
  have hsh : oo < (wpOf m).oc → MerklePaths.shapeOk d1 = (List.range ((wpOf m).pl oo)).all
      ((wpOf m).shapeAt oo (BitVec.ofNat 64 (lw l)) (BitVec.ofNat 64 ((wpOf m).k l))) := fun ho' => by
    obtain ⟨-, hp, hpl⟩ := hv ho'
    unfold MerklePaths.shapeOk
    rw [hpl]
    refine all_range_congr fun j hj => ?_
    have hpp := hpre.pp oo ho'
    unfold MerklePaths.shapeAt WP.shapeAt
    rw [hp, hh, show MerklePaths.lwOf d1 = _ from hr9, hpp.word hpre hM.fr (o := 56 * j + 16) (by omega),
      hpp.word hpre hM.fr (o := 56 * j + 40) (by omega)]
    rfl
  have hps : oo < (wpOf m).oc → MerklePaths.posOk d1 =
      ((wpOf m).pl oo == qs.length && (List.range ((wpOf m).pl oo)).all ((wpOf m).posAt oo qs)) := fun ho' => by
    obtain ⟨-, hp, hpl⟩ := hv ho'
    unfold MerklePaths.posOk
    rw [hpl, hql]
    by_cases he : (wpOf m).pl oo = qs.length
    · rw [show ((wpOf m).pl oo == qs.length) = true from beq_iff_eq.mpr he, Bool.true_and, Bool.true_and]
      refine all_range_congr fun j hj => ?_
      unfold MerklePaths.posAt WP.posAt
      rw [hp, show MerklePaths.qOf d1 = q from hcx, hq.vals j (by omega),
        (hpre.pp oo ho').word hpre hM.fr (o := 56 * j + 48) (by omega)]
      rfl
    · rw [show ((wpOf m).pl oo == qs.length) = false from beq_eq_false_iff_ne.mpr he, Bool.false_and,
        Bool.false_and]
  have sN := hpre.sN
  unfold NoWrap at sN
  have hX : ∀ a, (InRange (MerklePaths.outOf d1) 24 a ∨
      InRange (MerklePaths.selfOf d1 + BitVec.ofNat 64 344) 8 a ∨
      InRange (MerklePaths.F d1) 24 a) → XT m a := fun a h => by
    rw [ho, hs] at h
    rcases h with h | h | h
    · exact out_xt (by decide) h
    · refine .inr (.inl ?_)
      rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at h
      rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)]
      omega
    · exact win_xt hpre hsp (k := 24) (n := 24) (by omega) (by omega) h
  have hb : ∀ i < 344, d2.dmem.get? (selfOf m + BitVec.ofNat 64 i) = d1.dmem.get? (selfOf m + BitVec.ofNat 64 i) :=
    fun i hi => hfr _ fun h => by
      rw [ho, hs] at h
      rcases h with h | h | h
      · exact st_self hpre (i := i) (by omega) (xt_st hpre (.inr (by unfold InRange at *; omega)))
      · rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega),
          toNat_add_ofNat _ _ (by omega)] at h
        omega
      · exact st_self hpre (i := i) (by omega)
          (.inl (by have := win_in hpre hsp (k := 24) (n := 24) (by omega) (by omega) h; unfold InRange at *; omega))
  have hwk : ∀ j, j + 8 ≤ 344 → X86.word d2.dmem (selfOf m + BitVec.ofNat 64 j) =
      X86.word d1.dmem (selfOf m + BitVec.ofNat 64 j) := fun j hj => word_congr fun i hi => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hb _ (by omega)
  have hn4 : (X86.word d1.dmem (selfOf m + BitVec.ofNat 64 320)).toNat ≤ 4 := by
    rw [← len_pending, hM.sp]; exact hM.pend
  have hsp2 : spongeOf d2.dmem (selfOf m) = s := by
    rw [spongeOf_congr hn4 fun i hi => hb i (by omega)]; exact hM.sp
  have h64 : X86.word d2.dmem (B m + BitVec.ofNat 64 64) = if MerklePaths.errOf d1 = none then 0 else 1 := by
    rw [← ho]; exact hw0
  have h72 : X86.word d2.dmem (B m + BitVec.ofNat 64 72) = (MerklePaths.errOf d1).elim (MerklePaths.pOf d1)
      (BitVec.ofNat 64) := by
    rw [show B m + BitVec.ofNat 64 72 = MerklePaths.outOf d1 + BitVec.ofNat 64 8 by
      rw [ho, BitVec.add_assoc, ← BitVec.ofNat_add]]
    exact hw8
  have h344 : X86.word d2.dmem (selfOf m + BitVec.ofNat 64 344) =
      if MerklePaths.pow2 d1 && MerklePaths.inr d1 then MerklePaths.offOf d1 + 1 else MerklePaths.offOf d1 := by
    rw [← hs]; exact hwoff
  have hgnd : X86.word d2.dmem (selfOf m) = X86.word d1.dmem (selfOf m) := by
    have := hwk 0 (by decide)
    rwa [add_ofNat_zero] at this
  refine ⟨fun x hx => ?_, fun e he => ?_, hgnd, hfr.mono hX, hsv⟩
  · unfold merk at hx
    by_cases h1 : oo < (wpOf m).oc
    · by_cases h2 : (List.range ((wpOf m).pl oo)).all
          ((wpOf m).shapeAt oo (BitVec.ofNat 64 (lw l)) (BitVec.ofNat 64 ((wpOf m).k l))) = true
      · by_cases h3 : ((wpOf m).pl oo == qs.length && (List.range ((wpOf m).pl oo)).all ((wpOf m).posAt oo qs)) = true
        · simp only [h1, h2, h3, not_true_eq_false, ite_false, Bool.not_true, Bool.false_eq_true,
            Except.ok.injEq] at hx
          subst hx
          have he : MerklePaths.errOf d1 = none := by
            unfold MerklePaths.errOf
            rw [hpw, hinr, hsh h1, hps h1, h2, h3]
            simp [h1]
          rw [he] at h64
          rw [hpw, hinr, decide_eq_true h1] at h344
          have hoc' := (MerklePaths.ocOf d1).isLt
          rw [hoc] at hoc'
          refine ⟨h64, hM.through hpre hfr hX hsv.2.1 hsp2 hM.pend (by rw [hwk 336 (by decide)]; exact hM.off) hM.olt
            ?_ (by show oo + 1 < 2 ^ 64; omega)⟩
          rw [h344]
          simp only [Bool.and_self, ite_true]
          unfold MerklePaths.offOf
          rw [hs, hM.oow]
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
          rw [show BitVec.toNat (1 : BitVec 64) = 1 from rfl]
          omega
        · simp only [h1, h2, h3, not_true_eq_false, ite_false, Bool.not_true, Bool.false_eq_true, Bool.not_false,
            ite_true] at hx
          cases hx
      · simp only [h1, h2, not_true_eq_false, ite_false, Bool.not_false, ite_true] at hx
        cases hx
    · simp only [h1, not_false_eq_true, ite_true] at hx
      cases hx
  · have hcase : MerklePaths.errOf d1 = some e.toNat := by
      unfold merk at he
      unfold MerklePaths.errOf
      rw [hpw, hinr]
      by_cases h1 : oo < (wpOf m).oc
      · rw [hsh h1, hps h1]
        by_cases h2 : (List.range ((wpOf m).pl oo)).all
            ((wpOf m).shapeAt oo (BitVec.ofNat 64 (lw l)) (BitVec.ofNat 64 ((wpOf m).k l))) = true
        · by_cases h3 : ((wpOf m).pl oo == qs.length &&
              (List.range ((wpOf m).pl oo)).all ((wpOf m).posAt oo qs)) = true
          · simp only [h1, h2, h3, not_true_eq_false, ite_false, Bool.not_true, Bool.false_eq_true] at he
            cases he
          · simp only [h1, h2, h3, not_true_eq_false, ite_false, Bool.not_true, Bool.false_eq_true, Bool.not_false,
              ite_true, Except.error.injEq] at he
            subst he
            simp [h1, h2, h3]
        · simp only [h1, h2, not_true_eq_false, ite_false, Bool.not_false, ite_true, Except.error.injEq] at he
          subst he
          simp [h1, h2]
      · simp only [h1, not_false_eq_true, ite_true, Except.error.injEq] at he
        subst he
        simp [h1]
    rw [hcase] at h64 h72
    refine ⟨by rw [h64]; rfl, ?_⟩
    rw [h72]
    exact (word_ofNat_toNat e).symm

end

end X86.Pilot.RV2
