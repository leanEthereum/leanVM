module

public import X86.Pilot.FmAddSum

/-!
# `leaf::Formula::add`: the recursive call's bookkeeping

`fA_len`: a coordinate pushes at most `cnt` terms. `cOf_of`: the decoded `Coord`. For the recursive call from `Sum`'s
loop (its frame 208 bytes below the caller's return address, `nK` 208 smaller): bytes the caller only reads, the callee
only reads (`ro_trans`), and `Mid` against the caller's entry through the callee's (`mid_trans`).
-/

namespace X86.Pilot.FmAdd

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.CoordModel X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Cfg
open X86.Pilot.LeafBalanceModel (Tm pushT)

@[expose] public section

theorem pushT_len (t : Tm) (v : V) (ts : List (Tm × V)) : (pushT t v ts).length ≤ ts.length + 1 := by
  unfold pushT
  split
  · split
    · simp only [List.length_append, List.length_dropLast, List.length_singleton]; omega
    · simp
  · simp

mutual
theorem fA_len (g : Nat → BitVec 64) (pub : Nat) (w : V) :
    ∀ (c : Coord) (acc : List (Tm × V) × V), (fA g pub w c acc).1.length ≤ acc.1.length + cnt c
  | .const _, (_, _) => by simp [fA, cnt]
  | .col _, (ts, _) => pushT_len _ _ ts
  | .gcol _ _, (ts, _) => pushT_len _ _ ts
  | .prod _ _ _, (ts, _) => pushT_len _ _ ts
  | .index, (ts, _) => pushT_len _ _ ts
  | .pub _, (ts, _) => pushT_len _ _ ts
  | .sum cs, acc => by rw [fA]; exact fAL_len g pub w cs acc
theorem fAL_len (g : Nat → BitVec 64) (pub : Nat) (w : V) :
    ∀ (cs : List Coord) (acc : List (Tm × V) × V), (fAL g pub w cs acc).1.length ≤ acc.1.length + cntL cs
  | [], _ => by simp [fAL, cntL]
  | c :: cs, acc => by
    rw [fAL, cntL]
    have h1 := fA_len g pub w c acc
    have h2 := fAL_len g pub w cs (fA g pub w c acc)
    omega
end

theorem cntL_drop : ∀ (cs : List Coord) (j : Nat) (h : j < cs.length),
    cntL (cs.drop j) = cnt cs[j] + cntL (cs.drop (j + 1))
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | c :: cs, 0, _ => by simp [cntL]
  | c :: cs, j + 1, h => by
    simp only [List.drop_succ_cons, List.getElem_cons_succ]
    exact cntL_drop cs j (by simp at h; omega)

/-- The decoded `Coord`. -/
theorem cOf_of {m : MachineData} {Y : BitVec 64 → Prop} {c : Coord} (h : CoordAt m.dmem Y (cP m) c) : cOf m = c := by
  have hex : ∃ c, CoordAt m.dmem (fun _ => True) (cP m) c := ⟨c, h.mono fun _ _ => trivial⟩
  unfold cOf
  simp only [hex, ↓reduceDIte]
  exact (Classical.choose_spec hex).unique h

variable [XHostV] [AllocModel]

/-- The callee's places against the caller's: its frame 208 bytes down, its stack inside the caller's. -/
structure Sub (m m1 : MachineData) : Prop where
  v : vOf m1 = vOf m
  k : kP m1 = kP m
  sp : rspOf m1 = B m + BitVec.ofNat 64 8
  nk : nK m1 + 208 ≤ nK m

theorem sub_geo {m m1 : MachineData} (hpre : Pre m) (hs : Sub m m1) :
    (W (nK m1) m1).toNat + (stack + nK m1) = (B m).toNat + 8 ∧ (W (nK m) m).toNat ≤ (W (nK m1) m1).toNat ∧
      (B m + BitVec.ofNat 64 8).toNat = (B m).toNat + 8 := by
  obtain ⟨g1, g2, g3, g4⟩ := geo hpre
  have hnk := hs.nk
  have hb8 : (B m + BitVec.ofNat 64 8).toNat = (B m).toNat + 8 := toNat_add_ofNat _ _ (by omega)
  have hw : (W (nK m1) m1).toNat = (B m).toNat + 8 - (stack + nK m1) := by
    unfold W; rw [hs.sp, toNat_below (by omega), hb8]
  refine ⟨by omega, by omega, hb8⟩

/-- **A byte the caller only reads**, the callee only reads. -/
theorem ro_trans {m m1 : MachineData} (hpre : Pre m) (hs : Sub m m1) {n : Nat} {ts : List (Tm × V)} {kv : V}
    (hM : Mid m m1.dmem n ts kv) {a : BitVec 64} (h : Ro m a) : Ro m1 a := by
  obtain ⟨g1, g2, g3, g4⟩ := geo hpre
  obtain ⟨s1, s2, s3⟩ := sub_geo hpre hs
  obtain ⟨hs0, hw, hr⟩ := h
  have hWin : ∀ x : BitVec 64, (W (nK m) m).toNat ≤ x.toNat → x.toNat < (rspOf m).toNat → Wr m x := fun x h1 h2 =>
    .inr (.inr (.inr (.inr (by rw [inRange_iff (by omega)]; omega))))
  have hsome : (m1.dmem.get? a).isSome := by
    rw [hM.fr a fun h => h.elim hw fun h' => by rw [h'] at hs0; exact absurd hs0 (by decide)]
    exact hs0
  refine ⟨hsome, fun h1 => ?_, fun h1 => ?_⟩
  · unfold Wr at h1
    rw [hs.v, hs.k] at h1
    rcases h1 with h1 | h1 | h1 | h1 | h1
    · exact hw (.inl h1)
    · exact hw (.inr (.inl h1))
    · rcases wr_of_grown hM.grown (by unfold ptrM blkM at h1; rw [hs.v] at h1; exact h1) with h2 | h2
      · exact hw h2
      · rw [h2] at hs0; exact absurd hs0 (by decide)
    · exact hw (.inr (.inr (.inr (.inl h1))))
    · rw [inRange_iff (by omega)] at h1
      exact hw (hWin a (by omega) (by omega))
  · rw [hs.sp, inRange_iff (by omega), s3] at h1
    exact hw (hWin a (by omega) (by omega))

/-- **`Mid` through the recursive call**: the callee's `Mid` against its entry, the caller's against its own. -/
theorem mid_trans {m m1 : MachineData} (hpre : Pre m) (hs : Sub m m1) {d2 : DataMem} {n n' : Nat}
    {ts ts' : List (Tm × V)} {kv kv' : V} (hM : Mid m m1.dmem n ts kv) (hM1 : Mid m1 d2 0 ts' kv')
    (hfit : lenAt d2 (vOf m) + n' ≤ 2 ^ 56) : Mid m d2 n' ts' kv' := by
  obtain ⟨g1, g2, g3, g4⟩ := geo hpre
  obtain ⟨s1, s2, s3⟩ := sub_geo hpre hs
  have hv := hs.v
  have hk := hs.k
  have v1 := hM1.vec
  have k1 := hM1.kinds
  have e1 := hM1.ents
  have kk1 := hM1.k
  have gr1 := hM1.grown
  have b1 := hM1.cap0
  have hb1 := hM1.bW
  rw [hv] at v1 k1 e1 gr1 b1 hb1
  rw [hk] at kk1
  unfold ptrM blkM at gr1
  unfold capM at b1
  rw [hv] at gr1 b1
  have hblk : ∀ d, blkAt d (vOf m) 40 ≠ 0 ↔ capAt d (vOf m) ≠ 0 := fun d => by
    unfold blkAt; split <;> (constructor <;> intro h <;> omega)
  have hg : Grown m.dmem d2 (ptrM m) (blkM m) (ptrAt d2 (vOf m)) (blkAt d2 (vOf m) 40) :=
    Grown.trans hM.grown gr1 hM.ko (fun h => (hblk _).mpr (hM.cap0 (by unfold blkM at h; exact (hblk _).mp h)))
      (fun h => (hblk _).mpr (b1 ((hblk _).mp h)))
  have hown : capAt d2 (vOf m) ≠ 0 → NoWrap (ptrAt d2 (vOf m)) (blkAt d2 (vOf m) 40) ∧
      blkAt d2 (vOf m) 40 = capAt d2 (vOf m) * 40 := fun h0 => by
    have := (v1.own h0).2.2.2.1
    unfold blkAt; simp only [h0, ↓reduceIte]; exact ⟨this, trivial⟩
  refine ⟨v1, k1, e1, kk1, hg, (hM.fr.trans hM1.fr).mono fun q h => ?_, fun q hq hs0 => ?_, fun h0 => ?_,
    fun h0 => ?_, hfit, fun h0 => b1 (hM.cap0 h0)⟩
  · rcases h with h | h | h
    · exact h
    · unfold Wr at h
      rw [hv, hk] at h
      rcases h with h | h | h | h | h
      · exact .inl (.inl h)
      · exact .inl (.inr (.inl h))
      · unfold ptrM blkM at h; rw [hv] at h; exact wr_of_grown hM.grown h
      · exact .inl (.inr (.inr (.inr (.inl h))))
      · left; right; right; right; right
        rw [inRange_iff (by omega)] at h ⊢
        omega
    · exact wr_of_none hM.fr h
  · have hs1 := hM.ko q hq hs0
    by_cases hb : InRange (ptrAt m1.dmem (vOf m)) (blkAt m1.dmem (vOf m) 40) q
    · have := hM.grown.1 _ hb (by rw [self_add_sub]; exact hq)
      rw [self_add_sub] at this
      rw [this] at hs0
      exact absurd hs0 (by decide)
    · have := hM1.ko q (by unfold ptrM blkM; rw [hv]; exact hb) hs1
      exact this
  · obtain ⟨hn, he⟩ := hown h0
    rw [← he]
    exact apart_of_grown hpre hg hn (by rw [he]; have := b1; omega) (by omega) hpre.stk.wMap hpre.stk.wNw hpre.bW
  · obtain ⟨hn, he⟩ := hown h0
    rw [← he]
    exact apart_of_grown hpre hg hn (by rw [he]; omega) (by decide) hpre.kM hpre.kN hpre.bk

end

end X86.Pilot.FmAdd
