module

public import X86.Pilot.LeafBalanceLayerPs
public import X86.Pilot.LeafBalanceRowsM

/-!
# `prove_balance`: the round's cut from a layer's start

`toCS`: `CS` at round 0 from `LC`, the words `chi`'s vector and `λ` leave in the frame, the spare buffers and `Own`
with `chi`'s block. `Own.cons`: a block apart from every owned one joins them.
-/

namespace X86.Pilot.LeafBalanceLayer

open X86 X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.StackOpenModel
open X86.Pilot.LeafBalanceModel X86.Pilot.LeafBalanceDefs X86.Pilot.LeafBalanceCuts X86.Pilot.LeafBalanceCongr
open X86.Pilot.StackOpenDefs (at' psOf PsBytes esAt vecE)

@[expose] public section

theorem nz_cons (a : BitVec 64 × Nat) (l : List (BitVec 64 × Nat)) : nz (a :: l) = nz [a] ++ nz l := by
  simp only [nz, List.filter_cons, List.filter_nil]
  split <;> simp

theorem nz_append (l l' : List (BitVec 64 × Nat)) : nz (l ++ l') = nz l ++ nz l' := List.filter_append ..

theorem nz_flatMap {α : Type} (l : List α) (f : α → List (BitVec 64 × Nat)) :
    nz (l.flatMap f) = l.flatMap fun a => nz (f a) := List.filter_flatMap

theorem nz_perm_mid (X P : BitVec 64 × Nat) (T F F' : List (BitVec 64 × Nat)) (h : nz F' = nz F) :
    (nz (X :: (T ++ P :: F))).Perm (nz (T ++ P :: X :: F')) := by
  rw [nz_cons X, nz_append T, nz_cons P F, nz_append T, nz_cons P (X :: F'), nz_cons X F', h]
  exact List.perm_iff_count.mpr fun a => by simp only [List.count_append]; omega

theorem nz_zero {a : BitVec 64 × Nat} (h : a.2 = 0) : nz [a] = [] := by simp [nz, h]

section
variable [XHost] [AllocModel] {C : LeafBalanceModel.Callees} {I : In} {k K : Nat} {m : MachineData}

omit [XHost] in
/-- **A block joins the owned ones**: live, data memory, new since the entry, apart from them and from the slot, the
stack, the registry and the prover state's 280 bytes, none of the transcript's bytes nor of the prover state's vectors'
blocks. -/
theorem Own.cons {d : DataMem} {rs : List (BitVec 64 × Nat)} (h : Own K m d rs) {p : BitVec 64} {n : Nat}
    (hl : n ≠ 0 → live d p = some n ∧ Mapped d p n ∧ NoWrap p n)
    (hnew : ∀ i < n, m.dmem.get? (at' p i) = none ∨ PsBlk m (at' p i))
    (hsep : ∀ r ∈ rs ++ [(outOf m, 312), Stack K m, (base, size), (psR m, 280)], n ≠ 0 → r.2 ≠ 0 →
      Apart p n r.1 r.2)
    (hps : ∀ i < n, ¬PsBytes d (psR m) (at' p i)) (hpc : ∀ i < n, ¬PsCap d (psR m) (at' p i)) :
    Own K m d ((p, n) :: rs) := by
  refine ⟨fun r hr h0 => ?_, fun r hr => ?_, ?_, fun r hr => ?_, fun r hr => ?_⟩
  · rcases List.mem_cons.mp hr with rfl | hr
    · exact hl h0
    · exact h.live r hr h0
  · rcases List.mem_cons.mp hr with rfl | hr
    · exact hnew
    · exact h.new r hr
  · rw [List.cons_append, List.pairwise_cons]
    exact ⟨fun r hr ha hb => hsep r hr ha hb, h.sep⟩
  · rcases List.mem_cons.mp hr with rfl | hr
    · exact hps
    · exact h.ps r hr
  · rcases List.mem_cons.mp hr with rfl | hr
    · exact hpc
    · exact h.pc r hr

omit [XHost] [AllocModel] in
/-- A range inside another, apart from a third. -/
theorem apart_in {a b b' : BitVec 64} {n k k' : Nat} (h : Apart a n b k) (h1 : b.toNat ≤ b'.toNat)
    (h2 : b'.toNat + k' ≤ b.toNat + k) : Apart a n b' k' := by
  unfold Apart at *; omega

/-- **The round's cut at round 0.** -/
theorem toCS (hpre : Pre C I K m) (hK : 32 ≤ K) {al : List V} {be : V} {point : List V}
    {ls : List (List (List V × Ones))} {lam : V} {st : MachineState} (hlc : LC I K m al be point ls st)
    (hpc : st.pc = Host.addrOf (k + 872)) (hrcx : reg st.data .rcx = BitVec.ofNat 64 0)
    (hw : WordsAt st.data.dmem (B m) [(8, 0#64), (24, FieldPowers.lo lam), (112, FieldPowers.hi lam),
      (32, BitVec.ofNat 64 point.length), (376, BitVec.ofNat 64 point.length), (384, reg st.data .r15),
      (392, 0#64)])
    (hsp : SpareAt st.data.dmem m)
    (hown : Own K m st.data.dmem (blkR st.data.dmem (fa m 376) 16 :: lcBlks st.data.dmem m))
    (hnz : point.length ≠ 0 → reg st.data .r15 ≠ 0 ∧ Apart (reg st.data .r15) (point.length * 16) base size)
    (hcont : ∃ n, CT0 C I m (((roundsM point lam (point.length + 1 - 0) 0 none (popL ls) []).bind
      (layerFin (stepOf (muP I al be) point))).bind fun p =>
        (gkrM (muP I al be) n p (ls.map List.dropLast)).bind (bdryM C I al be)) st.data.dmem) :
    CS C I k K m al be point ls lam 0 none (popL ls) [] st := by
  have hbd := hlc.bd
  obtain ⟨p1, p2, p3⟩ := hlc.pt
  have hW : ∀ o v, (o, v) ∈ [(8, 0#64), (24, FieldPowers.lo lam), (112, FieldPowers.hi lam),
      (32, BitVec.ofNat 64 point.length), (376, BitVec.ofNat 64 point.length), (384, reg st.data .r15),
      (392, 0#64)] → word st.data.dmem (fa m o) = v := fun o v h => hw (o, v) h
  have hlt : point.length < 2 ^ 64 := by omega
  have hcap : capAt st.data.dmem (fa m 376) = point.length := by
    unfold capAt; rw [hW 376 (BitVec.ofNat 64 point.length) (by simp), BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hlt
  have hptr : ptrAt st.data.dmem (fa m 376) = reg st.data .r15 := by
    unfold ptrAt; rw [fa_add]; exact hW 384 (reg st.data .r15) (by simp)
  have hlen : lenAt st.data.dmem (fa m 376) = 0 := by
    unfold lenAt; rw [fa_add, hW 392 0#64 (by simp)]; rfl
  have hblk : blkR st.data.dmem (fa m 376) 16 = (reg st.data .r15, point.length * 16) := by
    simp only [blkR, blkAt_eq, hcap, hptr]
  have hown' := hown
  rw [hblk] at hown'
  obtain ⟨g1, g2, g3, g4, g5⟩ := geo hpre
  have h376 : (fa m 376).toNat = (B m).toNat + 376 := fa_toNat hpre (by decide)
  refine ⟨hpc, hbd, Nat.zero_le _,
    ⟨hlc.n3.1, by simp [popL, hlc.n3.1], by simp [popL, hlc.n3.1], rowsM_pop hlc.n3.2, hlc.n3.2⟩, hrcx, hlc.r12,
    hptr.symm, fun p hp => ?_, ⟨by rw [hW 8 0#64 (by simp)]; rfl, fun x h => nomatch h⟩, ⟨p1, p2, p3⟩,
    ⟨⟨by rw [hlen]; exact Nat.zero_le _, by rw [hcap]; omega, fun h0 => ?_⟩, by unfold vecE; rw [hlen]; rfl, rfl,
      by rw [hcap]; exact Nat.le_refl _⟩, hlc.rows, fun t ht => ?_, hlc.tr, hlc.lvs, ?_, hcont,
      hlc.r14, ⟨hlc.ne, hlc.pb⟩, hlc.pg⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hW 24 (FieldPowers.lo lam) (by simp)
    · exact hW 112 (FieldPowers.hi lam) (by simp)
    · exact hW 32 (BitVec.ofNat 64 point.length) (by simp)
    · exact hlc.ws _ (by simp)
    · exact hlc.ws _ (by simp)
    · exact hlc.ws _ (by simp)
  · rw [hcap] at h0 ⊢
    rw [hptr]
    obtain ⟨n1, n2⟩ := hnz h0
    have h0' : point.length * 16 ≠ 0 := Nat.mul_ne_zero h0 (by decide)
    obtain ⟨o1, o2, o3⟩ := hown'.live _ (List.mem_cons_self ..) h0'
    have hS := Own.apart hown' (List.mem_cons_self ..) h0' (b := Stack K m) (by simp)
      (by simp only [Stack]; omega)
    exact ⟨n1, o1, o2, o3, n2, apart_in hS (by rw [h376, g4]; omega) (by rw [h376, g4, g5]; omega)⟩
  · obtain ⟨s0, s8, s16⟩ := hsp t ht
    have hc : capAt st.data.dmem (fa m (544 + 24 * t)) = 0 := by unfold capAt; rw [s0]; rfl
    have hl : lenAt st.data.dmem (fa m (544 + 24 * t)) = 0 := by
      unfold lenAt; rw [fa_add, show 544 + 24 * t + 16 = 560 + 24 * t by omega, s16]; rfl
    exact ⟨by rw [hc, hl]; exact Nat.le_refl _, by rw [hc]; decide, fun h => absurd hc h⟩
  · refine Own.perm hown ?_
    have hsp0 : ∀ t < 3, nz [blkR st.data.dmem (fa m (544 + 24 * t)) 16] = [] := fun t ht => nz_zero (by
      obtain ⟨s0, -, -⟩ := hsp t ht
      simp only [blkR, blkAt_eq, capAt, s0]; rfl)
    have hF : nz ((List.range 3).flatMap fun t => lvBlks st.data.dmem (fa m (400 + 48 * t)) ++
        [blkR st.data.dmem (fa m (544 + 24 * t)) 16] ++ levBlks st.data.dmem (fa m (1728 + 24 * t))) =
        nz ((List.range 3).flatMap fun t => lvBlks st.data.dmem (fa m (400 + 48 * t)) ++
          levBlks st.data.dmem (fa m (1728 + 24 * t))) := by
      rw [nz_flatMap, nz_flatMap]
      exact flatMap_congr' fun t ht => by
        rw [nz_append, nz_append, nz_append, hsp0 t (List.mem_range.mp ht), List.append_nil]
    unfold lcBlks
    exact nz_perm_mid _ _ _ _ _ hF

end

end

end X86.Pilot.LeafBalanceLayer
