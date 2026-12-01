module

public import X86.Pilot.PSumArp

/-!
# `sumcheck::product_sumcheck`: back from `add_round_poly`

The transcript after the call is the one before with `c0` and `c2` sent (`arpPs`); the cut's facts through the call
(`arpAfter`, by `afterNew`).
-/

namespace X86.Pilot.PSumArp

open X86 X86.Sym X86.Cfg X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
  X86.Pilot.StackOpenModel X86.Pilot.ProverTr X86.Pilot.PSum X86.Pilot.PSumDefs X86.Pilot.PSumCuts X86.Pilot.PSumKit
  X86.Pilot.PSumKeep X86.Pilot.PSumStep X86.Pilot.PSumSmp X86.Pilot.PSumFreeKit X86.Pilot.PSumNewKit
  X86.Pilot.PSumFoldKit
open X86.Pilot.StackOpenDefs (psOf PSOk at')
open X86.Pilot.ADCallees (InAny blkR)

@[expose] public section

/-- Lanes past the 25th zero, kept by an absorb. -/
theorem absorb_z {t : T} (hz : ∀ j, 25 ≤ j → t.ln j = 0) (hn : t.n ≤ 4) (c0 c1 tag : BitVec 64) :
    ∀ j, 25 ≤ j → (absorb t c0 c1 tag).ln j = 0 := by
  intro j hj
  unfold absorb
  dsimp only
  split
  · simp only [show ¬j < 4 by omega, show ¬j < 16 by omega, ite_false, StackOpenHead.lane_big hj]; rfl
  · simp only [show ¬(4 * t.n ≤ j ∧ j < 4 * t.n + 4) by omega, ite_false]
    exact hz j hj

theorem observeAll_z : ∀ (xs : List (List (BitVec 64))) {t : T}, (∀ j, 25 ≤ j → t.ln j = 0) → t.n ≤ 4 →
    ∀ j, 25 ≤ j → (observeAll t xs).ln j = 0
  | [], _, hz, _ => hz
  | _ :: xs, _, hz, hn => observeAll_z xs (absorb_z hz hn _ _ _) (absorb_n hn)

section
variable [AllocModel] [XHostV]

omit [XHostV] in
/-- **The two sends** `add_round_poly` makes, as moves. -/
theorem arpPs {d2 d3 : MachineData} {p : BitVec 64} {x y : P} (hself : RoundPoly.selfOf d2 = p)
    (hn3 : RoundPoly.nOf d2 = 3) (heq : RoundPoly.eqOf d2 = 0) (he0 : RoundPoly.elemAt d2 0 = [x.1, x.2])
    (he2 : RoundPoly.elemAt d2 2 = [y.1, y.2]) (hq : RoundPoly.Post d2 d3) (hn : (tOf d2.dmem p).n ≤ 4)
    (h24 : ∀ q, InRange p 24 q → d3.dmem.get? q = d2.dmem.get? q)
    (hmk : (psOf d3.dmem p).merkle = (psOf d2.dmem p).merkle) :
    psOf d3.dmem p = ((psOf d2.dmem p).send (toV x)).send (toV y) := by
  subst hself
  obtain ⟨hT, -, hlen3, hel3, -, -, -, -⟩ := hq
  rw [hn3, doneL3 heq, he0, he2] at hT hlen3 hel3
  unfold RoundPoly.t0 at hT
  have htd : Round.TEq (tOf d2.dmem (RoundPoly.selfOf d2)) (GrindN.tCut d2.dmem (RoundPoly.selfOf d2)) :=
    ⟨fun j hj => by simp [GrindN.tCut, tOf, hj], rfl⟩
  have hn' : (GrindN.tCut d2.dmem (RoundPoly.selfOf d2)).n ≤ 4 := hn
  have hz : ∀ j, 25 ≤ j → (GrindN.tCut d2.dmem (RoundPoly.selfOf d2)).ln j = 0 := fun j hj => by
    simp [GrindN.tCut, show ¬j < 25 by omega]
  have ht : GrindN.tCut d3.dmem (RoundPoly.selfOf d2) =
      observeAll (GrindN.tCut d2.dmem (RoundPoly.selfOf d2)) [[x.1, x.2], [y.1, y.2]] :=
    StackOpenHead.tCut_of ((htd.observeAll _).tAt hT) (observeAll_z _ hz hn')
      (Nat.lt_of_le_of_lt (observeAll_n hn' _) (by decide))
  have hb : d3.dmem.get? (RoundPoly.selfOf d2) = d2.dmem.get? (RoundPoly.selfOf d2) := by
    have := h24 ((RoundPoly.selfOf d2) + BitVec.ofNat 64 0) (StackOpenPs.inR (by decide))
    rwa [BitVec.add_zero] at this
  have hgr : (psOf d3.dmem (RoundPoly.selfOf d2)).ground = (psOf d2.dmem (RoundPoly.selfOf d2)).ground := by
    show (if _ then _ else _) = (if _ then _ else _)
    rw [hb, StackOpenPs.word_in (o := 8) (by decide) h24, StackOpenPs.word_in (o := 16) (by decide) h24]
  have hst : (psOf d3.dmem (RoundPoly.selfOf d2)).stream =
      (psOf d2.dmem (RoundPoly.selfOf d2)).stream ++ [[x.1, x.2]] ++ [[y.1, y.2]] := by
    show elems d3.dmem (ptrAt d3.dmem (RoundPoly.vOf d2)) 2 (lenAt d3.dmem (RoundPoly.vOf d2)) = _
    rw [hlen3, hel3, List.append_assoc]
    rfl
  show PS.mk _ _ _ _ = PS.mk _ _ _ _
  simp only [PS.send, lo_toV, hi_toV]
  congr 1
  all_goals first | exact ht | exact hgr | exact hst | exact hmk

end

end

end X86.Pilot.PSumArp
