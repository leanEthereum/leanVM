module

public import X86.Pilot.StackOpenHeadPs
public import X86.Pilot.AddScalarsDefs

/-!
# `stack_open::open`: `add_scalars` as moves of the prover state

`add_scalars(xs)` (`AddScalars.Post`) is `PS.send` of each scalar in turn (`addScalars_ps`), so a run of
`Mv.sendAll` (`addScalars_runs`). `observeAll` reads only the 25 lanes and keeps the lanes past them zero
(`observeAll_cong`, `observeAll_big`).
-/

namespace X86.Pilot.StackOpenHead

open X86 X86.Model X86.Model.Keccak X86.Pilot.PushKit X86.Pilot.StackOpenModel X86.Pilot.StackOpenDefs
  X86.Pilot.StackOpenPs X86.Pilot.ProverTr X86.Pilot.StackOpenSpec

@[expose] public section

/-- Two states agreeing on the 25 lanes and the count. -/
def TEq (t t' : T) : Prop := (∀ j < 25, t.ln j = t'.ln j) ∧ t.n = t'.n

theorem stT_cong {t t' : T} (h : TEq t t') : stT t = stT t' := by
  unfold stT
  congr 1
  funext j
  rw [h.1 j.val j.isLt]

theorem absorb_cong {t t' : T} (h : TEq t t') (c0 c1 tag : BitVec 64) :
    TEq (absorb t c0 c1 tag) (absorb t' c0 c1 tag) := by
  refine ⟨fun j hj => ?_, by simp only [absorb, h.2]⟩
  simp only [absorb, h.2, stT_cong h, h.1 j hj]

theorem observeAll_cong : ∀ (xs : List (List (BitVec 64))) {t t' : T}, TEq t t' →
    TEq (observeAll t xs) (observeAll t' xs)
  | [], _, _, h => h
  | _ :: xs, _, _, h => observeAll_cong xs (absorb_cong h _ _ _)

theorem absorb_big {t : T} (hn : t.n ≤ 4) (hz : ∀ j, 25 ≤ j → t.ln j = 0) (c0 c1 tag : BitVec 64) :
    ∀ j, 25 ≤ j → (absorb t c0 c1 tag).ln j = 0 := by
  intro j hj
  unfold absorb
  dsimp only
  split
  · simp only [show ¬j < 4 by omega, show ¬j < 16 by omega, ite_false, lane_big hj]; rfl
  · simp only [show ¬(4 * t.n ≤ j ∧ j < 4 * t.n + 4) by omega, ite_false]
    exact hz j hj

theorem observeAll_big : ∀ (xs : List (List (BitVec 64))) {t : T}, t.n ≤ 4 → (∀ j, 25 ≤ j → t.ln j = 0) →
    (observeAll t xs).n ≤ 4 ∧ ∀ j, 25 ≤ j → (observeAll t xs).ln j = 0
  | [], _, hn, hz => ⟨hn, hz⟩
  | _ :: xs, _, hn, hz => observeAll_big xs (absorb_n hn) (absorb_big hn hz _ _ _)

/-- A scalar's two limbs. -/
def limbs (x : V) : List (BitVec 64) := [FieldPowers.lo x, FieldPowers.hi x]

/-- **Sends in turn**: the lanes `observeAll` of the limbs, the stream the limbs pushed. -/
theorem foldl_send : ∀ (vs : List V) (s : PS),
    vs.foldl PS.send s = { s with t := observeAll s.t (vs.map limbs), stream := s.stream ++ vs.map limbs }
  | [], s => by simp only [List.foldl_nil, List.map_nil, List.append_nil]; rfl
  | x :: vs, s => by
    rw [List.foldl_cons, foldl_send vs]
    simp only [PS.send, List.map_cons, observeAll, limbs, List.getD_cons_zero, List.getD_cons_succ,
      List.append_assoc, List.singleton_append]

section
variable [AllocModel]

/-- **`add_scalars(xs)` as sends**: the state after is the scalars sent in turn, the hints' bytes and the held
challenge's kept. -/
theorem addScalars_ps {m m' : MachineData} {p : BitVec 64} (hp : AddScalars.selfOf m = p)
    (hn : (psOf m.dmem p).t.n ≤ 4) (hq : AddScalars.Post m m')
    (h24 : ∀ q, InRange p 24 q → m'.dmem.get? q = m.dmem.get? q)
    (hmk : ∀ q, MkBytes m.dmem p q → m'.dmem.get? q = m.dmem.get? q) {vs : List V}
    (hvs : vs.map limbs = AddScalars.xsOf m) : psOf m'.dmem p = vs.foldl PS.send (psOf m.dmem p) := by
  subst hp
  obtain ⟨hT, -, hlen, hel, -, -, -, -⟩ := hq
  have hz0 : ∀ j, 25 ≤ j → (GrindN.tCut m.dmem (AddScalars.selfOf m)).ln j = 0 := fun j hj => by
    simp only [GrindN.tCut, show ¬j < 25 by omega, ite_false]
  obtain ⟨hn', hz⟩ := observeAll_big (AddScalars.xsOf m) hn hz0
  have hE : TEq (AddScalars.t0 m) (GrindN.tCut m.dmem (AddScalars.selfOf m)) :=
    ⟨fun j hj => by simp [AddScalars.t0, tOf, GrindN.tCut, hj], rfl⟩
  have hE' := observeAll_cong (AddScalars.xsOf m) hE
  have hT' : TAt m'.dmem (AddScalars.selfOf m) (observeAll (GrindN.tCut m.dmem (AddScalars.selfOf m))
      (AddScalars.xsOf m)) := ⟨fun j hj => (hT.1 j hj).trans (hE'.1 j hj), hT.2.trans (by rw [hE'.2])⟩
  have ht := tCut_of hT' hz (Nat.lt_of_le_of_lt hn' (by decide))
  have hb : m'.dmem.get? (AddScalars.selfOf m) = m.dmem.get? (AddScalars.selfOf m) := by
    have := h24 (AddScalars.selfOf m + BitVec.ofNat 64 0) (inR (by decide))
    rwa [BitVec.add_zero] at this
  have hgr : (psOf m'.dmem (AddScalars.selfOf m)).ground = (psOf m.dmem (AddScalars.selfOf m)).ground := by
    show (if _ then _ else _) = (if _ then _ else _)
    rw [hb, word_in (o := 8) (by decide) h24, word_in (o := 16) (by decide) h24]
  have hm' := merkle_congr hmk
  have hst : (psOf m'.dmem (AddScalars.selfOf m)).stream =
      (psOf m.dmem (AddScalars.selfOf m)).stream ++ AddScalars.xsOf m := by
    show elems m'.dmem (ptrAt m'.dmem (AddScalars.vOf m)) 2 (lenAt m'.dmem (AddScalars.vOf m)) =
      elems m.dmem (ptrAt m.dmem (AddScalars.vOf m)) 2 (lenAt m.dmem (AddScalars.vOf m)) ++ AddScalars.xsOf m
    rw [hlen, hel]
    rfl
  rw [foldl_send]
  show PS.mk _ _ _ _ = PS.mk _ _ _ _
  rw [hvs]
  congr 1
  all_goals first | exact ht | exact hgr | exact hst | exact hm'

/-- **`add_scalars(xs)` as a run of `sendAll`**, nothing held. -/
theorem addScalars_runs {m m' : MachineData} {p : BitVec 64} (hp : AddScalars.selfOf m = p)
    (hn : (psOf m.dmem p).t.n ≤ 4) (hg : (psOf m.dmem p).ground = none) (hq : AddScalars.Post m m')
    (h24 : ∀ q, InRange p 24 q → m'.dmem.get? q = m.dmem.get? q)
    (hmk : ∀ q, MkBytes m.dmem p q → m'.dmem.get? q = m.dmem.get? q) {vs : List V}
    (hvs : vs.map limbs = AddScalars.xsOf m) : Runs (Mv.sendAll vs) (psOf m.dmem p) () (psOf m'.dmem p) := by
  rw [addScalars_ps hp hn hq h24 hmk hvs]
  exact runs_sendAll vs hg

end

end

end X86.Pilot.StackOpenHead
