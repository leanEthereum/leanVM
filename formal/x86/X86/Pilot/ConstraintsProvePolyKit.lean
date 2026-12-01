module

public import X86.Pilot.ConstraintsProveAccumDefs
public import X86.Pilot.StackOpenHeadPs2
public import X86.Pilot.RoundTr
public import X86.Pilot.ConstraintsProveLen

/-!
# `constraints::prove`: the round polynomial and the challenge, the model's kit

The round from the messages' end: `hOf` (the round polynomial), `nxt` (the next state, `nextOf`), the rest after
`add_round_poly`'s three sends and the sample (`cont_round`), nothing held before them (`cont_ground`); the messages'
fold over every table is `msgs` (`acc_msgs`); `add_round_poly`'s sends as moves (`arp_ps`).
-/

namespace X86.Pilot.ConstraintsProvePolyKit

open X86 X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.ADCallees
open X86.Pilot.StackOpenModel X86.Pilot.ConstraintsProveModel X86.Pilot.ConstraintsProveDefs
open X86.Pilot.ConstraintsProveCuts X86.Pilot.ConstraintsProveKit X86.Pilot.ConstraintsProveAccumDefs
open X86.Pilot.ProverTr X86.Pilot.ConstraintsProveLen
open X86.Pilot.StackOpenDefs (psOf at')

@[expose] public section

/-! ## The model's round -/

/-- **`Cont` through a prefix**, any result. -/
theorem cont_bind {α β : Type} {whole : Mv β} {s0 : PS} {P : Mv α} {f : α → Mv β} {σ σ' : PS} {a : α}
    (hc : Cont whole s0 (P.bind f) σ) (hp : Runs P σ a σ') : Cont whole s0 (f a) σ' := by
  obtain ⟨⟨b, s', hs'⟩, hall⟩ := hc
  obtain ⟨a1, s1, h1, h2⟩ := StackOpenSpec.Runs.bind hs'
  obtain ⟨rfl, rfl⟩ := StackOpenSpec.Runs.det hp h1
  exact ⟨⟨b, s', h2⟩, fun b s'' h => hall b s'' (StackOpenSpec.Runs.bind_of hp h)⟩

/-- **The rest after a round's three sends and its sample.** -/
theorem cont_round {whole : Mv (List V × List V)} {s0 σ σ1 σ2 : PS} {zeta : List V} {k : Nat} {s : RS} {r : V}
    (hc : Cont whole s0 (restR zeta (k + 1) s) σ)
    (h1 : Runs (Mv.sendAll [(hOf zeta k s).getD 0 0, (hOf zeta k s).getD 2 0, (hOf zeta k s).getD 3 0]) σ () σ1)
    (h2 : Runs Mv.sampleE σ1 r σ2) : Cont whole s0 (restR zeta k (nxt zeta k s r)) σ2 := by
  have hr : Runs (roundM zeta k s) σ (nxt zeta k s r) σ2 := by
    rw [roundM_eq]
    exact StackOpenSpec.Runs.bind_of h1 (StackOpenSpec.Runs.bind_of StackOpenSpec.runs_grind0
      (StackOpenSpec.Runs.bind_of h2 .ret))
  have e : restR zeta (k + 1) s = (roundM zeta k s).bind fun a => (roundsM zeta k a).bind fin := by
    show ((roundM zeta k s).bind (roundsM zeta k)).bind fin = _
    exact StackOpenHead.Mv.bind_assoc' _ _ _
  rw [e] at hc
  exact cont_bind hc hr

/-- Nothing held before a round's sends. -/
theorem cont_ground {whole : Mv (List V × List V)} {s0 σ : PS} {zeta : List V} {k : Nat} {s : RS}
    (hc : Cont whole s0 (restR zeta (k + 1) s) σ) : σ.ground = none := by
  obtain ⟨⟨a, s', h⟩, -⟩ := hc
  have e : restR zeta (k + 1) s = (roundM zeta k s).bind fun a => (roundsM zeta k a).bind fin := by
    show ((roundM zeta k s).bind (roundsM zeta k)).bind fin = _
    exact StackOpenHead.Mv.bind_assoc' _ _ _
  rw [e] at h
  obtain ⟨_, _, h1, _⟩ := StackOpenSpec.Runs.bind h
  rw [roundM_eq] at h1
  obtain ⟨_, _, h2, _⟩ := StackOpenSpec.Runs.bind h1
  simp only [Mv.sendAll] at h2
  cases h2 with
  | send hg _ => exact hg

/-- The stream's length in memory. -/
theorem stream_len (d : DataMem) (p : BitVec 64) : (psOf d p).stream.length = lenAt d (at' p 232) := by
  simp [psOf, elems]

/-- **The stream before a round's sends** is short enough for them. -/
theorem cont_fit {zeta : List V} {k : Nat} {s : RS} {σ : PS} {airs : List Air} {s0 : PS}
    (hc : Cont (proveM airs zeta) s0 (restR zeta (k + 1) s) σ) :
    σ.stream.length + 3 ≤ s0.stream.length + sendsB airs := by
  obtain ⟨⟨a, s', hr⟩, hall⟩ := hc
  have e : restR zeta (k + 1) s = (Mv.sendAll [(hOf zeta k s).getD 0 0, (hOf zeta k s).getD 2 0,
      (hOf zeta k s).getD 3 0]).bind fun x => ((fun _ => (Mv.grindE 0).bind fun _ => Mv.sampleE.bind fun r =>
        Mv.ret (nxt zeta k s r)) x).bind fun a => (roundsM zeta k a).bind fin := by
    show ((roundM zeta k s).bind (roundsM zeta k)).bind fin = _
    rw [StackOpenHead.Mv.bind_assoc', roundM_eq, StackOpenHead.Mv.bind_assoc']
  have h1 := hr
  rw [e] at h1
  have := sendAll_bind_len _ h1
  rw [← prove_len (hall a s' hr)]
  simp only [List.length_cons, List.length_nil] at this
  omega

theorem nextOf_eq (m : MachineData) (j : Nat) (s : RS) (r : V) :
    nextOf m j s r = nxt (zetaOf m) (mOf m j) s r := rfl

/-! ## The messages over every table -/

/-- **The fold over every table is the round's messages.** -/
theorem acc_msgs (m : MachineData) (j : Nat) (s : RS) (h : s.tabs.length = nA m) :
    accOf m j s (nA m) = pOf (zetaOf m) (mOf m j) s := by
  unfold accOf pOf msgs
  rw [List.take_of_length_le (by omega)]

/-! ## `add_round_poly`'s sends -/

theorem doneL4 {d : MachineData} (h : RoundPoly.eqOf d = 0) :
    RoundPoly.doneL d 4 = [RoundPoly.elemAt d 0, RoundPoly.elemAt d 2, RoundPoly.elemAt d 3] := by
  simp [RoundPoly.doneL, RoundPoly.fixOf, h, List.range_succ]

section
variable [AllocModel] [XHostV]

omit [XHostV] in
/-- The tables number `nA` at a round's end. -/
theorem tabs_len {K : Nat} {m : MachineData} {d : DataMem} {tp : BitVec 64} {j : Nat} {s : RS} {kj rows : Nat → Nat}
    {eqr chi : List V}
    (h : InRounds K m tp d (tabsAt m j s (nA m)) kj rows eqr chi) : s.tabs.length = nA m := by
  have hl := h.tabs.len
  unfold tabsAt accOf at hl
  rw [List.length_append, foldl_len, List.length_take, List.length_drop] at hl
  simp only [List.length_nil] at hl
  omega


omit [AllocModel] [XHostV] in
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

omit [AllocModel] [XHostV] in
theorem observeAll_z : ∀ (xs : List (List (BitVec 64))) {t : T}, (∀ j, 25 ≤ j → t.ln j = 0) → t.n ≤ 4 →
    ∀ j, 25 ≤ j → (observeAll t xs).ln j = 0
  | [], _, hz, _ => hz
  | _ :: xs, _, hz, hn => observeAll_z xs (absorb_z hz hn _ _ _) (absorb_n hn)

omit [XHostV] in
/-- **The three sends** `add_round_poly` makes of four coefficients, `eq` false, as moves. -/
theorem arp_ps {d2 d3 : MachineData} {p : BitVec 64} {x y z : V} (hself : RoundPoly.selfOf d2 = p)
    (hn4 : RoundPoly.nOf d2 = 4) (heq : RoundPoly.eqOf d2 = 0)
    (he0 : RoundPoly.elemAt d2 0 = [FieldPowers.lo x, FieldPowers.hi x])
    (he2 : RoundPoly.elemAt d2 2 = [FieldPowers.lo y, FieldPowers.hi y])
    (he3 : RoundPoly.elemAt d2 3 = [FieldPowers.lo z, FieldPowers.hi z]) (hq : RoundPoly.Post d2 d3)
    (hn : (tOf d2.dmem p).n ≤ 4) (h24 : ∀ q, InRange p 24 q → d3.dmem.get? q = d2.dmem.get? q)
    (hmk : (psOf d3.dmem p).merkle = (psOf d2.dmem p).merkle) :
    psOf d3.dmem p = [x, y, z].foldl PS.send (psOf d2.dmem p) := by
  subst hself
  obtain ⟨hT, -, hlen3, hel3, -, -, -, -⟩ := hq
  rw [hn4, doneL4 heq, he0, he2, he3] at hT hlen3 hel3
  unfold RoundPoly.t0 at hT
  have htd : Round.TEq (tOf d2.dmem (RoundPoly.selfOf d2)) (GrindN.tCut d2.dmem (RoundPoly.selfOf d2)) :=
    ⟨fun j hj => by simp [GrindN.tCut, tOf, hj], rfl⟩
  have hn' : (GrindN.tCut d2.dmem (RoundPoly.selfOf d2)).n ≤ 4 := hn
  have hz : ∀ j, 25 ≤ j → (GrindN.tCut d2.dmem (RoundPoly.selfOf d2)).ln j = 0 := fun j hj => by
    simp [GrindN.tCut, show ¬j < 25 by omega]
  have ht : GrindN.tCut d3.dmem (RoundPoly.selfOf d2) =
      observeAll (GrindN.tCut d2.dmem (RoundPoly.selfOf d2))
        [[FieldPowers.lo x, FieldPowers.hi x], [FieldPowers.lo y, FieldPowers.hi y],
          [FieldPowers.lo z, FieldPowers.hi z]] :=
    StackOpenHead.tCut_of ((htd.observeAll _).tAt hT) (observeAll_z _ hz hn')
      (Nat.lt_of_le_of_lt (observeAll_n hn' _) (by decide))
  have hb : d3.dmem.get? (RoundPoly.selfOf d2) = d2.dmem.get? (RoundPoly.selfOf d2) := by
    have := h24 ((RoundPoly.selfOf d2) + BitVec.ofNat 64 0) (StackOpenPs.inR (by decide))
    rwa [BitVec.add_zero] at this
  have hgr : (psOf d3.dmem (RoundPoly.selfOf d2)).ground = (psOf d2.dmem (RoundPoly.selfOf d2)).ground := by
    show (if _ then _ else _) = (if _ then _ else _)
    rw [hb, StackOpenPs.word_in (o := 8) (by decide) h24, StackOpenPs.word_in (o := 16) (by decide) h24]
  have hst : (psOf d3.dmem (RoundPoly.selfOf d2)).stream =
      (psOf d2.dmem (RoundPoly.selfOf d2)).stream ++ [[FieldPowers.lo x, FieldPowers.hi x]] ++
        [[FieldPowers.lo y, FieldPowers.hi y]] ++ [[FieldPowers.lo z, FieldPowers.hi z]] := by
    show elems d3.dmem (ptrAt d3.dmem (RoundPoly.vOf d2)) 2 (lenAt d3.dmem (RoundPoly.vOf d2)) = _
    rw [hlen3, hel3, List.append_assoc, List.append_assoc]
    rfl
  show PS.mk _ _ _ _ = PS.mk _ _ _ _
  simp only [PS.send]
  congr 1
  all_goals first | exact ht | exact hgr | exact hst | exact hmk

end

end

end X86.Pilot.ConstraintsProvePolyKit
