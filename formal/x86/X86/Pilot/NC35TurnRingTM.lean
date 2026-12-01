module

public import X86.Pilot.NC35TurnKit2

/-!
# `Terms::project`'s pool task (`New_call_35`): the rings' turn's model

`pr` after ring `b` (`pr_succ`), the state with ring `b`'s mass updated (`prm`), and the model's state in memory
through a change of the stack and of ring `b`'s run (`ps_run`).
-/

namespace X86.Pilot.NC35TurnRingTM

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.NC35Model X86.Pilot.NC35Body X86.Pilot.NC35BodyPre3
open X86.Pilot.NC35BodyPre7 X86.Pilot.NC35Steps2 X86.Pilot.NC35TurnDefs

@[expose] public section

section
variable [XHostV]

/-- The run with the mass of `e_hi[h]` added. -/
def Run.addMass (m : MachineData) (b h : Nat) (R : Run) : Run :=
  { R with mass := fun c => R.mass c ^^^ ehW m b h c }

/-- The state after `b` rings with ring `b`'s mass updated. -/
def prm (m : MachineData) (t h b : Nat) : PSt :=
  { pr m t h b with run := fun r => if r = b then Run.addMass m b h ((pr m t h b).run b) else (pr m t h b).run r }

theorem prm_run {m : MachineData} {t h b r : Nat} :
    (prm m t h b).run r = if r = b then Run.addMass m b h ((pr m t h b).run b) else (pr m t h b).run r := rfl

/-- **Ring `b`'s turn.** -/
theorem pr_succ {m : MachineData} {t h b : Nat} (hb : b < rgN m) (r : Nat) :
    (pr m t h (b + 1)).run r = if r = b then rStep m h (blk m t h) b ((pr m t h b).run b) else (pr m t h b).run r := by
  by_cases hr : r = b
  · subst hr
    simp only [pr, Nat.lt_irrefl, false_and, ↓reduceIte, Nat.lt_succ_self, hb, and_self]
  · have e : (r < b + 1 ∧ r < rgN m) = (r < b ∧ r < rgN m) := propext (by omega)
    simp only [pr, hr, ↓reduceIte, e]

/-- No `e_hi[h]`: the run as it was. -/
theorem pr_succ_zero {m : MachineData} {t h b : Nat} (hb : b < rgN m) (h0 : ehW m b h 0 = 0)
    (h1 : ehW m b h 1 = 0) (r : Nat) : (pr m t h (b + 1)).run r = (pr m t h b).run r := by
  rw [pr_succ hb]
  by_cases hr : r = b
  · subst hr; simp only [↓reduceIte, rStep, h0, h1, and_self]
  · simp only [hr, ↓reduceIte]

/-- A tagged run with `e_hi[h]`: the mass updated. -/
theorem pr_succ_tag {m : MachineData} {t h b : Nat} (hb : b < rgN m) (hz : ¬(ehW m b h 0 = 0 ∧ ehW m b h 1 = 0))
    (ht : ((pr m t h b).run b).tag = true) (r : Nat) : (pr m t h (b + 1)).run r = (prm m t h b).run r := by
  rw [pr_succ hb, prm_run]
  by_cases hr : r = b
  · subst hr; simp only [↓reduceIte, rStep, hz, ht, Run.addMass]
  · simp only [hr, ↓reduceIte]

/-- An untagged run with `e_hi[h]`: the fold of `words` set. -/
theorem pr_succ_fold {m : MachineData} {t h b : Nat} (hb : b < rgN m)
    (hz : ¬(ehW m b h 0 = 0 ∧ ehW m b h 1 = 0)) (ht : ((pr m t h b).run b).tag = false) (r : Nat) :
    (pr m t h (b + 1)).run r = if r = b then
      { (prm m t h b).run b with tag := true, fold := foldW m.dmem (tbP m b) (blk m t h) }
    else (prm m t h b).run r := by
  rw [pr_succ hb, prm_run]
  by_cases hr : r = b
  · subst hr; simp only [↓reduceIte, rStep, hz, ht, Run.addMass, Bool.false_eq_true]
  · simp only [hr, ↓reduceIte, prm_run]

end

/-! ## The model's state through a change of ring `b`'s run -/

section
variable [AllocModel]

omit [AllocModel] in
/-- Run `r`'s byte `o` as an offset in the runs' block. -/
theorem runA_off (A : Alc) (r o : Nat) : runA A r + BitVec.ofNat 64 o = A.rp + BitVec.ofNat 64 (3136 * r + o) := by
  unfold runA; rw [add_off]

/-- Bytes of two runs of the block are apart. -/
theorem run_out {m : MachineData} {d0 d : DataMem} {A : Alc} (hb : NB d0 d A.rp (3136 * rgN m)) {r b o : Nat}
    (hr : r < rgN m) (hbl : b < rgN m) (hne : r ≠ b) (ho : o < 3136) :
    ¬InRange (runA A b) 3136 (runA A r + BitVec.ofNat 64 o) := by
  have nw := hb.nw
  unfold NoWrap at nw
  have e1 : (runA A b).toNat = A.rp.toNat + 3136 * b := by
    unfold runA; rw [toNat_add_ofNat _ _ (by omega_only [nw, hbl])]
  rw [runA_off, inRange_iff (by omega_only [e1, nw, hbl]), e1, toNat_add_ofNat _ _ (by omega_only [nw, hr, ho])]
  omega_only [hne, ho]

omit [AllocModel] in
/-- The model's state in memory depends on `q` and the runs. -/
theorem ps_congr {m : MachineData} {t : Nat} {d : DataMem} {A : Alc} {s s' : PSt} (hs : PsMem m t d A s)
    (hq : s'.q = s.q) (hr : ∀ r, s'.run r = s.run r) : PsMem m t d A s' :=
  ⟨fun i hi => by rw [hq]; exact hs.q i hi, fun r h => by rw [hr]; exact hs.tag r h,
    fun r h ht i hi => by rw [hr] at ht ⊢; exact hs.fold r h ht i hi,
    fun r h i hi => by rw [hr]; exact hs.mass r h i hi,
    fun r h i hi => by rw [hr]; exact hs.sig r h i hi⟩

/-- **The model's state through a change** of the stack below the saves and of ring `b`'s run, given what run `b`
holds afterwards. -/
theorem ps_run {m : MachineData} (hpre : Pre m) {t : Nat} {d0 d d' : DataMem} {A : Alc} (hk0 : Kept m.dmem d0)
    (hH : Heap m t d0 d A) {b : Nat} (hb : b < rgN m) {X : BitVec 64 → Prop} (hf : SameOutside d d' X)
    (hX : ∀ q, X q → ((Z m).toNat ≤ q.toNat ∧ q.toNat < (SA m).toNat) ∨ InRange (runA A b) 3136 q)
    {s s' : PSt} (hs : PsMem m t d A s) (hq : s'.q = s.q) (hr : ∀ r, r ≠ b → s'.run r = s.run r)
    (htag : d'.get? (runA A b) = some (if (s'.run b).tag then 1 else 0))
    (hfold : (s'.run b).tag = true → ∀ i < 128,
      word d' (runA A b + BitVec.ofNat 64 (32 + 8 * i)) = (s'.run b).fold i)
    (hmass : ∀ i < 2, word d' (runA A b + BitVec.ofNat 64 (3104 + 8 * i)) = (s'.run b).mass i)
    (hsig : ∀ i < 256, word d' (runA A b + BitVec.ofNat 64 (1056 + 8 * i)) = (s'.run b).sig i) :
    PsMem m t d' A s' := by
  have hrb := hH.rb (by omega_only [hb])
  have rx : ∀ r < rgN m, r ≠ b → ∀ o < 3136, ¬X (runA A r + BitVec.ofNat 64 o) := fun r hr' hne o ho h => by
    rcases hX _ h with h | h
    · refine nb_out hpre hk0 hrb (.inl (stk_z hpre (X := fun q => (Z m).toNat ≤ q.toNat ∧ q.toNat < (SA m).toNat)
        (fun q h => h) h)) ?_
      rw [runA_off]
      exact in_at hrb.nw (by omega_only [hr', ho])
    · exact run_out hrb hr' hb hne ho h
  have rw8 : ∀ r < rgN m, r ≠ b → ∀ o, o + 8 ≤ 3136 → word d' (runA A r + BitVec.ofNat 64 o) =
      word d (runA A r + BitVec.ofNat 64 o) := fun r hr' hne o ho =>
    hf.word fun i hi => by rw [add_off]; exact rx r hr' hne (o + i) (by omega_only [ho, hi])
  refine ⟨fun i hi => ?_, fun r hr' => ?_, fun r hr' ht i hi => ?_, fun r hr' i hi => ?_, fun r hr' i hi => ?_⟩
  · have hcap := hH.qcap
    have h0 : A.qc ≠ 0 := fun h => by
      have : A.qc.toNat = 0 := by rw [h]; rfl
      omega_only [hcap, this, hi]
    rw [hq, nb_word (hH.qb h0) hf (fun q h => ?_) (by omega_only [hcap, hi])]
    · exact hs.q i hi
    rcases hX q h with h | h
    · exact nb_out hpre hk0 (hH.qb h0) (.inl (stk_z hpre (X := fun q => (Z m).toNat ≤ q.toNat ∧
        q.toNat < (SA m).toNat) (fun q h => h) h))
    · intro hin
      have ap := hH.qr h0 (by omega_only [hb])
      have qn := (hH.qb h0).nw
      have rn := hrb.nw
      unfold Apart at ap
      unfold NoWrap at qn rn
      have e1 : (runA A b).toNat = A.rp.toNat + 3136 * b := by
        unfold runA; rw [toNat_add_ofNat _ _ (by omega_only [rn, hb])]
      rw [inRange_iff qn] at hin
      rw [inRange_iff (by omega_only [e1, rn, hb]), e1] at h
      omega_only [hin, h, ap, hb]
  · by_cases hne : r = b
    · subst hne; exact htag
    · rw [hr r hne, hf _ (by have := rx r hr' hne 0 (by decide); rwa [BitVec.add_zero] at this)]
      exact hs.tag r hr'
  · by_cases hne : r = b
    · subst hne; exact hfold ht i hi
    · rw [hr r hne] at ht ⊢; rw [rw8 r hr' hne _ (by omega_only [hi])]; exact hs.fold r hr' ht i hi
  · by_cases hne : r = b
    · subst hne; exact hmass i hi
    · rw [hr r hne, rw8 r hr' hne _ (by omega_only [hi])]; exact hs.mass r hr' i hi
  · by_cases hne : r = b
    · subst hne; exact hsig i hi
    · rw [hr r hne, rw8 r hr' hne _ (by omega_only [hi])]; exact hs.sig r hr' i hi

end

end

end X86.Pilot.NC35TurnRingTM
