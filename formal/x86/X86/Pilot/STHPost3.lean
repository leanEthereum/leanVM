module

public import X86.Pilot.STHPost2

/-!
# `Hints::push`'s postcondition: a hit

`P3`: `HPush.Post`'s hints, separation and new blocks; `hitCase`: they hold after a hit (`Hints::stream` found the
name at `i`), and data memory outside the old blocks stays data memory.
-/

namespace X86.Pilot.STHPush

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.ADCallees X86.Model

@[expose] public section

variable [AllocModel]

/-- `HPush.Post`'s first three conjuncts. -/
def P3 (hs : List Strm) (m m' : MachineData) : Prop :=
  HintsAt m'.dmem (HPush.hOf m) (hPush hs (HPush.nameOf m) (vecV m.dmem (HPush.eOf m))) ∧
    Sep ((HPush.hOf m, 24) :: hBlksOf m'.dmem (HPush.hOf m) (hPush hs (HPush.nameOf m) (vecV m.dmem (HPush.eOf m)))) ∧
    (∀ r ∈ hBlksOf m'.dmem (HPush.hOf m) (hPush hs (HPush.nameOf m) (vecV m.dmem (HPush.eOf m))),
      ∀ i < r.2, InAny (blkR m.dmem (HPush.eOf m) 16 :: hBlksOf m.dmem (HPush.hOf m) hs) (r.1 + BitVec.ofNat 64 i) ∨
        m.dmem.get? (r.1 + BitVec.ofNat 64 i) = none)

/-- Data memory outside the old blocks stays data memory. -/
def KO (hs : List Strm) (m m' : MachineData) : Prop :=
  ∀ q, ¬InAny (hBlksOf m.dmem (HPush.hOf m) hs) q → (m.dmem.get? q).isSome → (m'.dmem.get? q).isSome

section
variable {K : Nat} {hs : List Strm} {m m1 mS m' : MachineData}

theorem lenM1 (hsz : 0 < size) (hK : 328 ≤ K) (h : HPush.Pre K hs m) (hA : STPush.AtCall m m1) :
    STStream.lenM m1 = hs.length := by
  unfold STStream.lenM STStream.vOf
  rw [hA.rdi]
  exact (hdr hK h (far_of hsz h) hA).2.2.trans (hintsAt_iff.mp h.hints).2.1

/-- **A hit.** -/
theorem hitCase (hsz : 0 < size) (hK : 328 ≤ K) (h : HPush.Pre K hs m) (hA : STPush.AtCall m m1) {i : Nat}
    (hidx : STStream.idxOf m1 = some i) (hrax : reg mS .rax = STStream.ptrM m1 + BitVec.ofNat 64 (48 * i + 24))
    (hfr : SameOutside m1.dmem mS.dmem (InRange (STStream.W m1) (stack + 280))) (hk : Kept m1.dmem mS.dmem)
    (hl : ∀ a, live mS.dmem a = live m1.dmem a)
    (hvp : STPush.VPush (reg mS .rax) (STPush.ewords m) mS.dmem m'.dmem (InRange (STPush.W m) (stack + 328)))
    (hko : KeptOut mS.dmem m'.dmem (InRange (ptrAt mS.dmem (reg mS .rax)) (blkAt mS.dmem (reg mS .rax) 24))) :
    P3 hs m m' ∧ KO hs m m' := by
  have F := far_of hsz h
  have kS : ∀ {a : BitVec 64} {n : Nat}, NoWrap a n → Apart a n (W K m) (stack + K + 8) →
      KB m.dmem mS.dmem a n := fun hN hW t ht => by
    rw [hfr _ (notWin hK h hA hN hW ht).2]
    exact kb1 hK h hA hN hW t ht
  have lS : ∀ a, live mS.dmem a = live m.dmem a := fun a => (hl a).trans (STHPush.at_live hK h.stk hA a)
  have kept : Kept m.dmem mS.dmem := fun p hp => hk p (hA.kept p hp)
  have bS : ∀ r ∈ blkR m.dmem (HPush.eOf m) 16 :: hBlksOf m.dmem (HPush.hOf m) hs, BK m.dmem mS.dmem r :=
    fun r hr h0 => ⟨kS (blkFar hsz h hr h0).1 (blkFar hsz h hr h0).2, lS r.1⟩
  obtain ⟨-, hS⟩ := sep_cons.mp (sepE h)
  obtain ⟨-, hS⟩ := sep_cons.mp hS
  obtain ⟨HS, BS⟩ := hints_keep h.hints hS (kS h.hMap.2 F.hW) fun r hr => bS r (List.mem_cons_of_mem _ hr)
  have kE := kS h.eMap.2 F.eW
  have bE := bS _ List.mem_cons_self
  obtain ⟨ce, pe, le⟩ := hdr_at (x := HPush.eOf m) (x' := HPush.eOf m) kE (Nat.le_refl _)
  have eB : blkR mS.dmem (HPush.eOf m) 16 = blkR m.dmem (HPush.eOf m) 16 := blkR_eq ce pe 16
  have eV : vecV mS.dmem (HPush.eOf m) = vecV m.dmem (HPush.eOf m) := vecV_move h.evec pe le bE
  have eW : hw3 mS.dmem (HPush.eOf m) = STPush.ewords m := by
    unfold hw3
    rw [ce, word_at kE (o := 8) (by decide), word_at kE (o := 16) (by decide)]
    rfl
  have hi : i < hs.length := by
    have := List.mem_range.mp (List.mem_of_find?_eq_some hidx)
    rwa [lenM1 hsz hK h hA] at this
  have pS : ptrAt mS.dmem (HPush.hOf m) = STStream.ptrM m1 := by
    rw [(hdr_at (x := HPush.hOf m) (x' := HPush.hOf m) (kS h.hMap.2 F.hW) (Nat.le_refl _)).2.1]
    unfold STStream.ptrM STStream.vOf
    rw [hA.rdi]
    exact ((hdr hK h F hA).2.1).symm
  have hr : reg mS .rax = sA mS.dmem (HPush.hOf m) i := by
    rw [hrax]
    unfold sA hEnt
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, pS]
  rw [hr] at hvp hko
  rw [← eW] at hvp
  have c : Ctx mS.dmem m'.dmem (HPush.hOf m) (HPush.eOf m) hs i (InRange (STPush.W m) (stack + 328)) :=
    ⟨HS, hi, by rw [BS, eB]; exact sepE h, h.hMap.1.of_kept kept, h.hMap.2, F.hG,
      vec_keep h.evec (by decide) kE bE, hvp, fun r hr t ht => by
        rw [BS, eB] at hr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact (notWin hK h hA h.hMap.2 F.hW ht).1
        · exact (notWin hK h hA (blkFar hsz h hr (by omega)).1 (blkFar hsz h hr (by omega)).2 ht).1, hko⟩
  obtain ⟨p1, p2, p3⟩ := c.post
  have hp : hsI hs i (vecV mS.dmem (HPush.eOf m)) = hPush hs (HPush.nameOf m) (vecV m.dmem (HPush.eOf m)) := by
    rw [eV, hPush_hit (by rw [← idx_eq hsz hK h hA]; exact hidx)]
  rw [hp] at p1 p2 p3
  refine ⟨⟨p1, p2, fun r hr t ht => ?_⟩, fun q hq hq1 => ?_⟩
  · rcases p3 r hr t ht with h1 | h1
    · rw [eB, BS] at h1
      exact .inl h1
    · exact .inr (STPush.none_of_kept kept h1)
  · refine hko q (fun hin => hq ⟨blkR mS.dmem (sA mS.dmem (HPush.hOf m) i) 24, ?_, hin⟩) (kept q hq1)
    have := mem_O (d := mS.dmem) (v := HPush.hOf m) hi
    rw [BS] at this
    exact this

end

end

end X86.Pilot.STHPush
