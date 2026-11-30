module

public import X86.Pilot.StackOpenBasis400Terms

/-!
# `stack_open::open`'s basis: `c` pushed on pattern `j`'s claims, in memory

`pat_push`: with room in pattern `j`'s claims' block, the slot at its length and the length written (no other byte):
the terms with `c` pushed (`pushCl`), still owned, the patterns' blocks still fresh. The written bytes are in the
patterns' block and pattern `j`'s claims' block, which `PatsFresh` and `ClOld` keep apart from everything else.
-/

namespace X86.Pilot.StackOpenBasis

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.StackOpenModel
  X86.Pilot.StackOpenDefs X86.Pilot.StackOpenCuts X86.Pilot.StackOpenSpec X86.Pilot.StackOpenHead
  X86.Pilot.StackOpenPs

@[expose] public section

section
variable [AllocModel]

/-- **`c` pushed on pattern `j`'s claims.** -/
theorem pat_push {m : MachineData} {d0 d d' : DataMem} {a : BitVec 64} {t : Terms} {j c : Nat}
    (ht : TermsAt d a t) (ho : TermsOwn m d a) (hpf : PatsFresh d0 d a) (hold : ClOld d0 d a) (hr0 : t.rings = [])
    (hj : j < t.patterns.length) (hroom : lenAt d (patV d a j) < capAt d (patV d a j)) (hc : c < 2 ^ 64)
    (hA : ∀ q, InRange a 80 q → ((mE m).dmem.get? q).isSome)
    (hY : SameOutside d d' fun q => InRange (at' (patV d a j) 16) 8 q ∨
      InRange (at' (ptrAt d (patV d a j)) (8 * lenAt d (patV d a j))) 8 q)
    (hk : Kept d d') (hl : ∀ q, live d' q = live d q)
    (hw16 : word d' (at' (patV d a j) 16) = BitVec.ofNat 64 (lenAt d (patV d a j) + 1))
    (hws : word d' (at' (ptrAt d (patV d a j)) (8 * lenAt d (patV d a j))) = BitVec.ofNat 64 c) :
    TermsAt d' a (pushCl t j c) ∧ TermsOwn m d' a ∧ PatsFresh d0 d' a := by
  have hnP : lenAt d (at' a 24) = t.patterns.length := ht.np
  have hjP : j < lenAt d (at' a 24) := by omega
  have hpl := ho.pats.vec.le
  have hcP : capAt d (at' a 24) ≠ 0 := by omega
  obtain ⟨-, -, -, pN, -, -⟩ := ho.pats.vec.own hcP
  unfold NoWrap at pN
  have oJ : OwnV m d (patV d a j) 8 := ho.patCl j hjP
  have hjl := oJ.vec.le
  have hcJ : capAt d (patV d a j) ≠ 0 := by omega
  obtain ⟨-, -, -, jN, -, -⟩ := oJ.vec.own hcJ
  unfold NoWrap at jN
  have hpb : ∀ p < lenAt d (at' a 24), 1048 * p + 1048 ≤ capAt d (at' a 24) * 1048 := fun p hp => by
    have := Nat.mul_le_mul_left 1048 (show p + 1 ≤ capAt d (at' a 24) by omega); omega
  -- the written bytes: in the patterns' block, or in pattern `j`'s claims' block
  have hY1 : ∀ q, InRange (at' (patV d a j) 16) 8 q → InBlk d (at' a 24) 1048 q := fun q hq =>
    inR_shift (o := 1048 * j + 16) (by unfold patV at hq; rwa [at2] at hq) (by have := hpb j hjP; omega)
  have hY2 : ∀ q, InRange (at' (ptrAt d (patV d a j)) (8 * lenAt d (patV d a j))) 8 q → InBlk d (patV d a j) 8 q :=
    fun q hq => inR_shift (o := 8 * lenAt d (patV d a j)) hq (by omega)
  have hYn : ∀ q, (d0.get? q).isSome ∨ ((mE m).dmem.get? q).isSome → d'.get? q = d.get? q :=
      fun q h => hY q fun hy => by
    have hn : d0.get? q = none ∧ (mE m).dmem.get? q = none := by
      rcases hy with hy | hy
      · exact ⟨hpf.pats q (hY1 q hy), (ho.pats.blk (hY1 q hy)).2.1⟩
      · exact ⟨hpf.cl j hjP q (hY2 q hy), (oJ.blk (hY2 q hy)).2.1⟩
    rcases h with h | h
    · rw [hn.1] at h; exact absurd h (by decide)
    · rw [hn.2] at h; exact absurd h (by decide)
  have h80 : ∀ q, InRange a 80 q → d'.get? q = d.get? q := fun q hq => hYn q (.inr (hA q hq))
  have hIn : ∀ p < lenAt d (at' a 24), ∀ o w, 0 < w → o + w ≤ 1048 → ∀ q, InRange (at' (patV d a p) o) w q →
      InBlk d (at' a 24) 1048 q ∧ (capAt d (at' a 24) * 1048 ≤ 2 ^ 64 - (ptrAt d (at' a 24)).toNat →
        (ptrAt d (at' a 24)).toNat + (1048 * p + o) ≤ q.toNat ∧
          q.toNat < (ptrAt d (at' a 24)).toNat + (1048 * p + o) + w) :=
    fun p hp o w hw hw' q hq => by
      unfold patV at hq
      rw [at2] at hq
      refine ⟨inR_shift (o := 1048 * p + o) hq (by have := hpb p hp; omega), fun _ => ?_⟩
      exact (inR_at (N := capAt d (at' a 24) * 1048) (by omega) hw (by have := hpb p hp; omega)).mp hq
  -- pattern `p`'s bytes but `j`'s length
  have kP : ∀ p < lenAt d (at' a 24), ∀ o w, 0 < w → o + w ≤ 1048 → (p ≠ j ∨ o + w ≤ 16 ∨ 24 ≤ o) →
      ∀ q, InRange (at' (patV d a p) o) w q → d'.get? q = d.get? q := fun p hp o w hw hw' hne q hq => hY q fun hy => by
    obtain ⟨hb, hn⟩ := hIn p hp o w hw hw' q hq
    rcases hy with hy | hy
    · obtain ⟨-, hn'⟩ := hIn j hjP 16 8 (by decide) (by decide) q hy
      have h1 := hn (by omega)
      have h2 := hn' (by omega)
      rcases hne with hne | hne | hne
      · rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
        · have := Nat.mul_le_mul_left 1048 (show p + 1 ≤ j by omega); omega
        · have := Nat.mul_le_mul_left 1048 (show j + 1 ≤ p by omega); omega
      · have := Nat.mul_le_mul_left 1048 (show p ≤ j by omega); omega
      · have := Nat.mul_le_mul_left 1048 (show p ≤ j by omega); omega
    · exact hpf.clP j hjP q (hY2 q hy) hb
  -- pattern `p`'s claims' bytes but `j`'s slot
  have kC : ∀ p < lenAt d (at' a 24), ∀ q, InBlk d (patV d a p) 8 q →
      (p ≠ j ∨ ¬InRange (at' (ptrAt d (patV d a j)) (8 * lenAt d (patV d a j))) 8 q) → d'.get? q = d.get? q :=
    fun p hp q hq hne => hY q fun hy => by
      rcases hy with hy | hy
      · exact hpf.clP p hp q hq (hY1 q hy)
      · rcases hne with hne | hne
        · exact hpf.clQ p hp j hjP hne q hq (hY2 q hy)
        · exact hne hy
  -- the patterns' header and each pattern's capacity and pointer kept
  have h24 : ∀ q, InRange (at' a 24) 24 q → d'.get? q = d.get? q :=
    fun q hq => h80 q (inR_shift (o := 24) hq (by decide))
  obtain ⟨-, hpP, hlP⟩ := hdr3 h24
  have hpv : ∀ p, patV d' a p = patV d a p := fun p => by unfold patV; rw [hpP]
  have z0 : ∀ x : BitVec 64, at' x 0 = x := fun x => BitVec.add_zero _
  have hcp : ∀ p < lenAt d (at' a 24), word d' (patV d a p) = word d (patV d a p) ∧
      ptrAt d' (patV d a p) = ptrAt d (patV d a p) := fun p hp => by
    have h16 : ∀ q, InRange (patV d a p) 16 q → d'.get? q = d.get? q := fun q hq =>
      kP p hp 0 16 (by decide) (by decide) (.inr (.inl (by decide))) q (by rwa [z0])
    have hw := word_in (a := patV d a p) (o := 0) (by decide) h16
    rw [z0] at hw
    exact ⟨hw, word_in (a := patV d a p) (o := 8) (by decide) h16⟩
  have hL1 : lenAt d' (patV d a j) = lenAt d (patV d a j) + 1 := by
    unfold lenAt
    rw [show patV d a j + BitVec.ofNat 64 16 = at' (patV d a j) 16 from rfl, hw16, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by have := oJ.vec.capOk; omega)
  have hlen' : (pushCl t j c).patterns.length = t.patterns.length := by simp [pushCl]
  have np : lenAt d' (at' a 24) = (pushCl t j c).patterns.length := by rw [hlP, hnP, hlen']
  have patCl : ∀ p < lenAt d' (at' a 24), OwnV m d' (patV d' a p) 8 := fun p hp => by
    rw [hlP] at hp
    rw [hpv]
    by_cases hpj : p = j
    · subst hpj
      exact oJ.keepL (hcp p hp).1 (hcp p hp).2 (by rw [hL1]; omega) (fun _ => hl _) fun _ q hq => hk q (oJ.blk hq).1
    · exact (ho.patCl p hp).keepK (fun q hq => kP p hp 0 24 (by decide) (by decide) (.inl hpj) q (by rwa [z0])) hl hk
  have pat : ∀ p < (pushCl t j c).patterns.length,
      (vecW d' (patV d' a p)).map BitVec.toNat = ((pushCl t j c).patterns.getD p ⟨[], []⟩).claims ∧
        esAt d' (at' (patV d' a p) 24) 64 = ((pushCl t j c).patterns.getD p ⟨[], []⟩).pi := fun p hp => by
    rw [hlen'] at hp
    have hp' : p < lenAt d (at' a 24) := by omega
    rw [hpv]
    unfold pushCl
    rw [getD_mapIdx_lt hp]
    obtain ⟨q1, q2⟩ := ht.pat p hp
    by_cases hpj : p = j
    · subst hpj
      rw [ite_eq_left_of_eq_true _ _ (eq_self p)]
      have hnw : (ptrAt d (patV d a p)).toNat + capAt d (patV d a p) * 8 ≤ 2 ^ 64 := jN
      refine ⟨?_, ?_⟩
      · change (wsAt d' (ptrAt d' (patV d a p)) (lenAt d' (patV d a p))).map BitVec.toNat = _
        rw [(hcp p hp').2, hL1]
        simp only [wsAt, List.range_succ, List.map_append, List.map_cons, List.map_nil]
        have hw' : word d' (ptrAt d (patV d a p) + BitVec.ofNat 64 (8 * lenAt d (patV d a p))) =
            BitVec.ofNat 64 c := hws
        rw [hw', BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc]
        have e := wsAt_congr (d := d) (d' := d') (p := ptrAt d (patV d a p)) (n := lenAt d (patV d a p))
          fun q hq => kC p hp' q (inR_mono hq (by omega)) (.inr fun hs => by
            rw [inRange_iff (by omega)] at hq
            rw [inR_at (N := capAt d (patV d a p) * 8) hnw (by decide) (by omega)] at hs
            omega)
        unfold wsAt at e
        rw [e]
        exact congrArg (· ++ [c]) q1
      · rw [← q2]
        refine esAt_congr fun o ho => ?_
        rw [atAdd]
        exact word_congr fun i hi =>
          kP p hp' (24 + o) 8 (by decide) (by omega) (.inr (.inr (by omega))) _ (inR hi)
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hpj)]
      refine pat_keep ⟨q1, q2⟩ (fun q hq => kP p hp' 0 1048 (by decide) (by decide) (.inl hpj) q (by rwa [z0]))
        fun q hq => kC p hp' q (inR_mono hq (by
          have hO' : OwnV m d (patV d a p) 8 := ho.patCl p hp'
          have := hO'.vec.le; omega)) (.inl hpj)
  obtain ⟨hT, hO⟩ := terms_mk (t' := pushCl t j c) ht ho hold hr0 rfl rfl hr0
    (fun q hq => h80 q (inR_mono hq (by decide))) (fun q hq => h80 q (inR_shift (o := 48) hq (by decide)))
    (fun q hq => hYn q (.inl (hold.cl q hq))) (fun c' hc' q hq => hYn q (.inl (hold.gam c' hc' q hq)))
    (fun q _ => hl q) (fun q _ h => hk q h) np (ho.pats.keepK h24 hl hk) pat patCl
  exact ⟨hT, hO, hpf.keepH h24 fun p hp => ⟨by unfold capAt; rw [(hcp p hp).1], (hcp p hp).2⟩⟩

end

end

end X86.Pilot.StackOpenBasis
