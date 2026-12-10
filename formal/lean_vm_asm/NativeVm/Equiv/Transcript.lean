module

public import NativeVm.Equiv.Basic
public import NativeVm.Equiv.Field
public import NativeVm.Equiv.Bytes

/-!
# The model's transcript is the statement's

The sponge first: `SpongeW.Rel` is kept by `absorb`, `duplex`, `squeeze` and `absorbNonce` over
Keccak-f[1600] (`duplexInput_eq`: the waiting scalars' lanes are the statement's `pendingLanes`).
Then each operation of the model simulates its constructor of the verifier language (`Sim`):
`readScalar(s)`, `sampleChallenge(s)`, `grind` (`powOkW` is `powOk`), `readCommitment`,
`queryOpenings` (the model's `openPhase` is the statement's: the leaf hash and the Merkle climb are
Keccak-256 of the same bytes), and the sumcheck rounds.
-/

@[expose] public section

namespace NativeVm.Equiv

open NativeVm.Model LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash

/-! ## The sponge -/

/-- Lane `i` of the waiting scalars, as the model reads it. -/
def pendingLane (pending : List (EW × UInt64)) (i : ℕ) : UInt64 :=
  match pending[i / 4]? with
  | some (x, tag) =>
    if i % 4 = 0 then x.c0 else if i % 4 = 1 then x.c1 else if i % 4 = 2 then 0 else tag
  | none => 0

/-! Keccak-f is never unfolded here: every fact holds of the permutation as a black box. -/

attribute [local irreducible] keccakF1600

theorem pendingLanes_getD : ∀ (pending : List (EW × UInt64)) (i : ℕ),
    (pendingLanes (pending.map fun p ↦ (p.1.toE, p.2.toNat))).getD i 0 = pendingLane pending i
  | [], i => by simp [pendingLanes, pendingLane]
  | p :: pending, i => by
    rw [List.map_cons, pendingLanes, List.flatMap_cons, ← pendingLanes, List.getD_eq_getElem?_getD]
    by_cases hi : i < 4
    · rw [List.getElem?_append_left (by simpa using hi)]
      interval_cases i <;> simp [pendingLane]
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 4 := ⟨i - 4, by omega⟩
      rw [List.getElem?_append_right (by simp), ← List.getD_eq_getElem?_getD]
      simp only [List.length_cons, List.length_nil, Nat.add_sub_cancel]
      rw [pendingLanes_getD pending]
      simp [pendingLane, Nat.add_div_right, Nat.add_mod_right]

theorem lane_eq (v : KeccakState) {i : ℕ} (hi : i < 25) : Keccak.lane v i = v[i] := by
  simp only [Keccak.lane, Array.getD_eq_getD_getElem?, Vector.getElem?_toArray,
    Vector.getElem?_eq_getElem hi, Option.getD_some]

theorem _root_.NativeVm.Model.SpongeW.Rel.duplexInput_eq {w : SpongeW} {s : Sponge}
    (h : w.Rel s) : w.duplexInput = duplexInput s := by
  apply Vector.ext
  intro i hi
  simp only [SpongeW.duplexInput, duplexInput, Vector.getElem_ofFn]
  split
  · rw [← h.pending, pendingE, pendingLanes_getD]
    simp only [pendingLane, Array.getElem?_toList]
    rfl
  · exact (congrArg (fun v : KeccakState ↦ v[i]) h.state).trans (lane_eq _ hi).symm

/-! The statement's sponge steps over any permutation, by their definitions. -/

section Steps

variable (π : KeccakState → KeccakState)

theorem duplex_id (s : Sponge) :
    Id.run (Compile.duplex (m := Id) π s) = ⟨π (duplexInput s), [], s.ground⟩ := rfl

theorem absorb_id (s : Sponge) (x : E) (tag : ℕ) :
    Id.run (Compile.absorb (m := Id) π s x tag) =
      let sp := if s.pending.length = rateScalars then Id.run (Compile.duplex (m := Id) π s) else s
      { sp with pending := sp.pending ++ [(x, tag)] } := by
  simp only [Compile.absorb]
  split <;> rfl

theorem squeeze_id_some (s : Sponge) {c : E} (h : s.ground = some c) :
    Id.run (Compile.squeeze (m := Id) π s) = (c, { s with ground := none }) := by
  simp only [Compile.squeeze, h]
  rfl

theorem squeeze_id_none (s : Sponge) (h : s.ground = none) :
    Id.run (Compile.squeeze (m := Id) π s) =
      (challengeOf (π (duplexInput s)), ⟨π (duplexInput s), [], none⟩) := by
  obtain ⟨st, p, g⟩ := s
  obtain rfl : g = none := h
  rfl

theorem absorbNonce_id (s : Sponge) (n : E) :
    Id.run (Compile.absorbNonce (m := Id) π s n) =
      let sp := Id.run (Compile.duplex (m := Id) π (Id.run (Compile.absorb (m := Id) π s n dsPowNonce)))
      (Keccak.lane sp.state 2, { sp with ground := some (challengeOf sp.state) }) := rfl

end Steps

theorem _root_.NativeVm.Model.SpongeW.Rel.duplex {w : SpongeW} {s : Sponge} (h : w.Rel s) :
    w.duplex.Rel ⟨keccakF1600 (duplexInput s), [], s.ground⟩ :=
  ⟨congrArg keccakF1600 h.duplexInput_eq, rfl, h.ground⟩

theorem _root_.NativeVm.Model.SpongeW.Rel.absorb {w : SpongeW} {s : Sponge} (h : w.Rel s)
    (x : EW) (tag : UInt64) :
    (w.absorb x tag).Rel (Id.run (Compile.absorb (m := Id) keccakF1600 s x.toE tag.toNat)) := by
  have hlen : w.pending.size = s.pending.length := by rw [← h.pending, pendingE]; simp
  rw [absorb_id, duplex_id]
  by_cases hc : s.pending.length = rateScalars
  · simp only [SpongeW.absorb, hlen, hc, ↓reduceIte]
    have hd := h.duplex
    exact ⟨hd.state, by simp [pendingE, SpongeW.duplex], hd.ground⟩
  · simp only [SpongeW.absorb, hlen, hc, ↓reduceIte]
    exact ⟨h.state, by simp [pendingE, ← h.pending], h.ground⟩

theorem toE_challengeOf (state : KeccakState) :
    (SpongeW.challengeOf state).toE = challengeOf state := by
  simp [SpongeW.challengeOf, challengeOf, EW.toE, lane_eq]

theorem _root_.NativeVm.Model.SpongeW.Rel.squeeze {w : SpongeW} {s : Sponge} (h : w.Rel s) :
    w.squeeze.1.toE = (Id.run (Compile.squeeze (m := Id) keccakF1600 s)).1 ∧
      w.squeeze.2.Rel (Id.run (Compile.squeeze (m := Id) keccakF1600 s)).2 := by
  have hg := h.ground
  rcases hw : w.ground with _ | c
  · rw [hw] at hg
    have hs : s.ground = none := hg.symm
    rw [squeeze_id_none _ _ hs]
    simp only [SpongeW.squeeze, hw]
    have hd := h.duplex
    rw [hs] at hd
    exact ⟨by rw [toE_challengeOf, hd.state], hd⟩
  · rw [hw] at hg
    rw [squeeze_id_some _ _ hg.symm]
    simp only [SpongeW.squeeze, hw]
    exact ⟨by simp, h.state, h.pending, rfl⟩

theorem _root_.NativeVm.Model.SpongeW.Rel.absorbNonce {w : SpongeW} {s : Sponge} (h : w.Rel s)
    (nonce : EW) :
    (w.absorbNonce nonce).1 = (Id.run (Compile.absorbNonce (m := Id) keccakF1600 s nonce.toE)).1 ∧
      (w.absorbNonce nonce).2.Rel
        (Id.run (Compile.absorbNonce (m := Id) keccakF1600 s nonce.toE)).2 := by
  have ha := h.absorb nonce dsPowNonce.toUInt64
  rw [show dsPowNonce.toUInt64.toNat = dsPowNonce from rfl] at ha
  have hd := ha.duplex
  rw [absorbNonce_id, duplex_id]
  constructor
  · show (w.absorb nonce dsPowNonce.toUInt64).duplex.state[2] =
      Keccak.lane (keccakF1600 (duplexInput
        (Id.run (Compile.absorb (m := Id) keccakF1600 s nonce.toE dsPowNonce)))) 2
    rw [hd.state, lane_eq _ (by decide : 2 < 25)]
  · refine ⟨hd.state, hd.pending, ?_⟩
    show some (SpongeW.challengeOf (w.absorb nonce dsPowNonce.toUInt64).duplex.state).toE = _
    rw [toE_challengeOf, hd.state]

/-! ## The states -/

theorem powOkW_eq (bits : ℕ) (pow : UInt64) : powOkW bits pow = powOk bits pow := by
  unfold powOkW powOk
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  split
  · rename_i hb
    rw [beq_iff_eq, ← UInt64.toNat_inj, Nat.mod_eq_of_lt (lt_of_lt_of_le pow.toNat_lt
      (Nat.pow_le_pow_right (by decide) hb))]
    rfl
  · rename_i hb
    have h1 : ((1 : UInt64) <<< bits.toUInt64).toNat = 2 ^ bits := by
      have hb64 : bits < 64 := by omega
      rw [UInt64.toNat_shiftLeft, Nat.toUInt64_eq, UInt64.toNat_ofNat',
        Nat.mod_eq_of_lt (lt_trans hb64 (by decide) : bits < 2 ^ 64), Nat.mod_eq_of_lt hb64,
        UInt64.toNat_one, Nat.one_shiftLeft]
      exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide : 1 < 2) hb64)
    have h2 : (((1 : UInt64) <<< bits.toUInt64) - 1).toNat = 2 ^ bits - 1 := by
      rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, h1]; exact Nat.one_le_two_pow),
        h1]
      rfl
    rw [beq_iff_eq, ← UInt64.toNat_inj, UInt64.toNat_and, h2, Nat.and_two_pow_sub_one_eq_mod]
    rfl

/-- The scalar at the front of the bytes, as the model reads it. -/
def frontScalar (l : List UInt8) : EW := ⟨wordAt l 0, wordAt l 8⟩

/-- A read with a new sponge keeps the states related. -/
theorem _root_.NativeVm.Model.TState.Rel.next {t : TState} {s : VerifierProgramState}
    (h : t.Rel s) {sp : SpongeW} {sp' : Sponge} (hsp : sp.Rel sp') (b : List UInt8) (rd : Read) :
    TState.Rel { t with sponge := sp, proof := b }
      { s with sponge := sp', proof := b, read := rd } :=
  ⟨hsp, rfl, h.roots, h.rowLe⟩

theorem _root_.NativeVm.Model.TState.Rel.withSponge {t : TState} {s : VerifierProgramState}
    (h : t.Rel s) {sp : SpongeW} {sp' : Sponge} (hsp : sp.Rel sp') :
    TState.Rel { t with sponge := sp } { s with sponge := sp' } :=
  ⟨hsp, h.proof, h.roots, h.rowLe⟩

/-! ## The statement's steps -/

section Steps

variable {β : Type}

theorem runSpec_read_some (k : E → VerifierProgram β) {s : VerifierProgramState}
    (hg : s.sponge.ground = none) (hl : 16 ≤ s.proof.length) :
    ∃ rd, runSpec (.read k) s =
      runSpec (k (frontScalar s.proof).toE)
        { s with
          sponge := Id.run (absorb (m := Id) keccakF1600 s.sponge (frontScalar s.proof).toE
            dsObserve)
          proof := s.proof.drop 16, read := rd } := by
  obtain ⟨⟨st, p, g⟩, proof, rs, rd⟩ := s
  obtain rfl : g = none := hg
  refine ⟨{ rd with scalars := rd.scalars ++ [(frontScalar proof).toE] }, ?_⟩
  simp only at hl
  simp only [runSpec, Compile.run, takeScalar_eq, hl, ↓reduceIte]
  rfl

theorem runSpec_read_none (k : E → VerifierProgram β) {s : VerifierProgramState}
    (h : s.sponge.ground.isSome ∨ s.proof.length < 16) : runSpec (.read k) s = none := by
  obtain ⟨⟨st, p, g⟩, proof, rs, rd⟩ := s
  simp only at h
  rcases g with _ | c
  · have hl : ¬ 16 ≤ proof.length := by simpa using h
    simp only [runSpec, Compile.run, takeScalar_eq, hl, ↓reduceIte]
    rfl
  · simp only [runSpec, Compile.run]
    split <;> simp_all

theorem runSpec_sample (k : E → VerifierProgram β) (s : VerifierProgramState) :
    runSpec (.sample k) s =
      runSpec (k (Id.run (squeeze (m := Id) keccakF1600 s.sponge)).1)
        { s with sponge := (Id.run (squeeze (m := Id) keccakF1600 s.sponge)).2 } := rfl

theorem runSpec_grind_some (bits : ℕ) (k : VerifierProgram β) {s : VerifierProgramState}
    (hg : s.sponge.ground = none) (hl : 16 ≤ s.proof.length) :
    ∃ rd, runSpec (.grind bits k) s =
      if powOk bits (Id.run (absorbNonce (m := Id) keccakF1600 s.sponge
          (frontScalar s.proof).toE)).1 then
        runSpec k
          { s with
            sponge := (Id.run (absorbNonce (m := Id) keccakF1600 s.sponge
              (frontScalar s.proof).toE)).2
            proof := s.proof.drop 16, read := rd }
      else none := by
  obtain ⟨⟨st, p, g⟩, proof, rs, rd⟩ := s
  obtain rfl : g = none := hg
  refine ⟨{ rd with scalars := rd.scalars ++ [(frontScalar proof).toE] }, ?_⟩
  simp only at hl
  simp only [runSpec, Compile.run, takeScalar_eq, hl, ↓reduceIte]
  rfl

theorem runSpec_grind_none (bits : ℕ) (k : VerifierProgram β) {s : VerifierProgramState}
    (h : s.sponge.ground.isSome ∨ s.proof.length < 16) : runSpec (.grind bits k) s = none := by
  obtain ⟨⟨st, p, g⟩, proof, rs, rd⟩ := s
  simp only at h
  rcases g with _ | c
  · have hl : ¬ 16 ≤ proof.length := by simpa using h
    simp only [runSpec, Compile.run, takeScalar_eq, hl, ↓reduceIte]
    rfl
  · simp only [runSpec, Compile.run]
    split <;> simp_all

end Steps

/-! ## The model's steps -/

theorem nextScalar_run (t : TState) :
    nextScalar.run t =
      if t.sponge.ground.isSome then none
      else if 16 ≤ t.proof.length then
        some (frontScalar t.proof, { t with proof := t.proof.drop 16 })
      else none := by
  unfold nextScalar
  show (if t.sponge.ground.isSome then reject else _) t = _
  split
  · rfl
  · split <;> rfl

theorem readScalar_run (t : TState) :
    readScalar.run t = (nextScalar.run t).map fun p ↦
      (p.1, { p.2 with sponge := p.2.sponge.absorb p.1 dsObserve.toUInt64 }) := by
  rw [Model.readScalar, StateT.run_bind]
  rcases nextScalar.run t with _ | ⟨x, t'⟩ <;> rfl

theorem sampleChallenge_run (t : TState) :
    sampleChallenge.run t = some (t.sponge.squeeze.1, { t with sponge := t.sponge.squeeze.2 }) :=
  rfl

theorem grind_run {bits : ℕ} (hb : bits ≠ 0) (t : TState) :
    (grind bits).run t = (nextScalar.run t).bind fun p ↦
      if powOkW bits (p.2.sponge.absorbNonce p.1).1 then
        some ((), { p.2 with sponge := (p.2.sponge.absorbNonce p.1).2 })
      else none := by
  simp only [Model.grind, hb, ↓reduceIte]
  rw [StateT.run_bind]
  rcases nextScalar.run t with _ | ⟨x, t'⟩
  · rfl
  · show (Model.require _).run _ = _
    unfold Model.require
    by_cases hc : powOkW bits (t'.sponge.absorbNonce x).1 = true <;>
      simp only [hc, ↓reduceIte, Option.bind_some] <;> rfl

/-! ## Reads and samples -/

namespace Sim

theorem readScalar : Sim Model.readScalar VerifierProgram.readScalar fun a b ↦ a.toE = b := by
  intro t s h
  rw [readScalar_run, nextScalar_run]
  have hg := h.sponge.ground
  have hp := h.proof
  rcases hw : t.sponge.ground with _ | c
  · rw [hw] at hg
    by_cases hl : 16 ≤ t.proof.length
    · simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, hl, Option.map_some]
      obtain ⟨rd, hr⟩ := runSpec_read_some VerifierProgram.ret hg.symm (hp ▸ hl)
      rw [VerifierProgram.readScalar, hr, runSpec_ret, ← hp]
      exact .some ⟨rfl, h.next (h.sponge.absorb _ dsObserve.toUInt64) _ rd⟩
    · simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, hl, Option.map_none]
      rw [VerifierProgram.readScalar, runSpec_read_none _ (.inr (by rw [← hp]; omega))]
      exact .none
  · rw [hw] at hg
    simp only [Option.isSome_some, ↓reduceIte, Option.map_none]
    rw [VerifierProgram.readScalar, runSpec_read_none _ (.inl (by rw [← hg]; rfl))]
    exact .none

theorem sampleChallenge :
    Sim Model.sampleChallenge VerifierProgram.sampleChallenge fun a b ↦ a.toE = b := by
  intro t s h
  rw [sampleChallenge_run, VerifierProgram.sampleChallenge, runSpec_sample, runSpec_ret]
  have hs := h.sponge.squeeze
  exact .some ⟨hs.1, h.withSponge hs.2⟩

/-- A loop pushing what `m` returns, against a program reading a list by `p` one at a time. -/
theorem pushLoop {m : VM EW} {p : VerifierProgram E} {X : ℕ → VerifierProgram (List E)}
    (hm : Sim m p fun a b ↦ a.toE = b) (h0 : X 0 = Pure.pure [])
    (hs : ∀ n, X (n + 1) = do let x ← p; let xs ← X n; Pure.pure (x :: xs)) :
    ∀ (l : List ℕ) (acc : Array EW) (pre : List E), acc.toList.map EW.toE = pre →
      Sim (l.foldlM (fun acc _ ↦ do Pure.pure (acc.push (← m))) acc)
        (do let xs ← X l.length; Pure.pure (pre ++ xs))
        fun a b ↦ a.toList.map EW.toE = b ∧ b.length = pre.length + l.length
  | [], acc, pre, hacc => by
    rw [List.foldlM_nil, List.length_nil, h0, pure_bind, List.append_nil]
    exact Sim.pure ⟨hacc, rfl⟩
  | _ :: l, acc, pre, hacc => by
    simp only [List.foldlM_cons, bind_assoc, pure_bind, List.length_cons, hs]
    refine Sim.bind hm fun y x hyx ↦ ?_
    have := pushLoop hm h0 hs l (acc.push y) (pre ++ [x]) (by simp [hacc, hyx])
    simp only [List.append_assoc, List.cons_append, List.nil_append, List.length_append,
      List.length_cons, List.length_nil] at this
    exact this.mono fun _ _ hab ↦ ⟨hab.1, by omega⟩

theorem readScalars (n : ℕ) :
    Sim (Model.readScalars n) (VerifierProgram.readScalars n)
      fun a b ↦ a.toList.map EW.toE = b ∧ b.length = n := by
  have := pushLoop (X := VerifierProgram.readScalars) readScalar rfl (fun _ ↦ rfl) (List.range n)
    #[] [] rfl
  simp only [List.length_range, List.nil_append, bind_pure, List.length_nil, Nat.zero_add]
    at this
  exact this

theorem sampleChallenges (n : ℕ) :
    Sim (Model.sampleChallenges n) (VerifierProgram.sampleChallenges n)
      fun a b ↦ a.toList.map EW.toE = b ∧ b.length = n := by
  have := pushLoop (X := VerifierProgram.sampleChallenges) sampleChallenge rfl (fun _ ↦ rfl)
    (List.range n) #[] [] rfl
  simp only [List.length_range, List.nil_append, bind_pure, List.length_nil, Nat.zero_add]
    at this
  exact this

theorem grind (bits : ℕ) :
    Sim (Model.grind bits) (VerifierProgram.grindProofOfWork bits) fun _ _ ↦ True := by
  by_cases hb : bits = 0
  · subst hb
    exact Sim.ret trivial
  intro t s h
  simp only [VerifierProgram.grindProofOfWork, hb, ↓reduceIte]
  rw [grind_run hb, nextScalar_run]
  have hg := h.sponge.ground
  have hp := h.proof
  rcases hw : t.sponge.ground with _ | c
  · rw [hw] at hg
    by_cases hl : 16 ≤ t.proof.length
    · simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, hl, Option.bind_some]
      obtain ⟨rd, hr⟩ := runSpec_grind_some bits (.ret ()) hg.symm (hp ▸ hl)
      rw [hr, ← hp]
      have ha := h.sponge.absorbNonce (frontScalar t.proof)
      rw [powOkW_eq, ha.1]
      split
      · rw [runSpec_ret]
        exact .some ⟨trivial, h.next ha.2 _ rd⟩
      · exact .none
    · simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, hl, Option.bind_none]
      rw [runSpec_grind_none _ _ (.inr (by rw [← hp]; omega))]
      exact .none
  · rw [hw] at hg
    simp only [Option.isSome_some, ↓reduceIte, Option.bind_none]
    rw [runSpec_grind_none _ _ (.inl (by rw [← hg]; rfl))]
    exact .none

/-! ## Sumcheck rounds -/

theorem sumcheckRoundPoly (count : ℕ) {c : EW} {c' : E} (hc : c.toE = c') {e : Option EW}
    {e' : Option E} (he : e.map EW.toE = e') :
    Sim (Model.sumcheckRoundPoly count c e) (Verifier.sumcheckRoundPoly count c' e')
      fun a b ↦ a.toList.map EW.toE = b := by
  subst hc he
  cases e with
  | none =>
    simp only [Model.sumcheckRoundPoly, Verifier.sumcheckRoundPoly, Option.map_none]
    refine Sim.bind readScalar fun x x' hx ↦ Sim.bind (readScalars _) fun xs xs' hxs ↦
      Sim.bind (grind _) fun _ _ _ ↦ Sim.pure ?_
    simp [← hx, ← hxs.1, toE_sumE]
  | some f =>
    simp only [Model.sumcheckRoundPoly, Verifier.sumcheckRoundPoly, Option.map_some]
    refine Sim.bind (readScalars _) fun xs xs' hxs ↦ Sim.bind (grind _) fun _ _ _ ↦ Sim.pure ?_
    simp [← hxs.1, toE_sumE]

/-- The rounds from an accumulator: the challenges after `pre`, and the claim. -/
theorem sumcheck_loop (count : ℕ) : ∀ (l : List (Option EW)) (l' : List (Option E)),
    l.map (Option.map EW.toE) = l' → ∀ (acc : Array EW × EW) (pre : List E),
      acc.1.toList.map EW.toE = pre →
      Sim (l.foldlM (fun (acc : Array EW × EW) equality ↦ do
          let message ← Model.sumcheckRoundPoly count acc.2 equality
          let challenge ← Model.sampleChallenge
          Pure.pure (acc.1.push challenge, polyEval message challenge)) acc)
        (Verifier.sumcheck acc.2.toE count l')
        fun a b ↦ (a.1.toList.map EW.toE = pre ++ b.1 ∧ a.2.toE = b.2) ∧
          a.1.size = acc.1.size + l.length
  | [], _, rfl, acc, pre, hacc => Sim.pure ⟨⟨by simp [hacc], rfl⟩, rfl⟩
  | e :: l, _, rfl, acc, pre, hacc => by
    simp only [List.foldlM_cons, List.map_cons, Verifier.sumcheck, bind_assoc, pure_bind]
    refine Sim.bind (sumcheckRoundPoly count rfl rfl) fun msg msg' hmsg ↦
      Sim.bind sampleChallenge fun ch ch' hch ↦ ?_
    rw [← bind_pure (List.foldlM _ _ l),
      show Verifier.polyEval msg' ch' = (polyEval msg ch).toE by rw [toE_polyEval, hmsg, hch]]
    refine Sim.bind (sumcheck_loop count l _ rfl (acc.1.push ch, polyEval msg ch) (pre ++ [ch'])
      (by simp [hacc, hch])) fun a b hab ↦
        Sim.pure ⟨⟨by simpa using hab.1.1, hab.1.2⟩, by simp [hab.2]; omega⟩

theorem sumcheck {c : EW} {c' : E} (hc : c.toE = c') (count : ℕ) {eqs : Array (Option EW)}
    {eqs' : List (Option E)} (heqs : eqs.toList.map (Option.map EW.toE) = eqs') :
    Sim (Model.sumcheck c count eqs) (Verifier.sumcheck c' count eqs')
      fun a b ↦ a.1.toList.map EW.toE = b.1 ∧ a.2.toE = b.2 := by
  subst hc
  rw [Model.sumcheck, ← Array.foldlM_toList]
  exact (sumcheck_loop count _ _ heqs (#[], c) [] rfl).mono fun _ _ h ↦ by simpa using h.1

/-- `sumcheck`, with one challenge a round. -/
theorem sumcheckSized {c : EW} {c' : E} (hc : c.toE = c') (count : ℕ) {eqs : Array (Option EW)}
    {eqs' : List (Option E)} (heqs : eqs.toList.map (Option.map EW.toE) = eqs') :
    Sim (Model.sumcheck c count eqs) (Verifier.sumcheck c' count eqs')
      fun a b ↦ (a.1.toList.map EW.toE = b.1 ∧ a.2.toE = b.2) ∧ a.1.size = eqs.size := by
  subst hc
  rw [Model.sumcheck, ← Array.foldlM_toList]
  exact (sumcheck_loop count _ _ heqs (#[], c) [] rfl).mono fun _ _ h ↦
    ⟨by simpa using h.1, by simpa using h.2⟩

theorem sumcheckPlain {c : EW} {c' : E} (hc : c.toE = c') (count rounds : ℕ) :
    Sim (Model.sumcheckPlain c count rounds) (Verifier.sumcheck c' count (List.replicate rounds none))
      fun a b ↦ a.1.toList.map EW.toE = b.1 ∧ a.2.toE = b.2 :=
  sumcheck hc count (by simp)

end Sim

/-! ## Commitments -/

theorem _root_.NativeVm.Model.TState.Rel.pushRoot {t : TState} {s : VerifierProgramState}
    (h : t.Rel s) (r : RootW) (hr : r.row ≤ r.width) :
    TState.Rel { t with roots := t.roots.push r } { s with roots := s.roots ++ [r.toRoot] } :=
  ⟨h.sponge, h.proof, by simp [← h.roots], by
    intro r' hr'
    simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hr'
    rcases hr' with hr' | rfl
    · exact h.rowLe r' hr'
    · exact hr⟩

theorem _root_.NativeVm.Model.TState.Rel.roots_getElem? {t : TState} {s : VerifierProgramState}
    (h : t.Rel s) (i : ℕ) : s.roots[i]? = t.roots[i]?.map RootW.toRoot := by
  simp [← h.roots]

theorem SpongeW.absorb_ground (sp : SpongeW) (x : EW) (tag : UInt64) :
    (sp.absorb x tag).ground = sp.ground := by
  unfold SpongeW.absorb
  split <;> rfl

section Steps

variable {β : Type}

theorem runSpec_commit_some (height width row : ℕ) (k : VerifierProgram β)
    {s : VerifierProgramState} (hg : s.sponge.ground = none) (hl : 32 ≤ s.proof.length) :
    ∃ rd, runSpec (.commit height width row k) s =
      runSpec k
        { s with
          sponge := Id.run (absorb (m := Id) keccakF1600
            (Id.run (absorb (m := Id) keccakF1600 s.sponge (frontScalar s.proof).toE dsObserve))
            (frontScalar (s.proof.drop 16)).toE dsObserve)
          proof := (s.proof.drop 16).drop 16
          roots := s.roots ++ [(digestFromHalves ((frontScalar s.proof).toE,
            (frontScalar (s.proof.drop 16)).toE), height, width, row)]
          read := rd } := by
  obtain ⟨⟨st, p, g⟩, proof, rs, rd⟩ := s
  obtain rfl : g = none := hg
  refine ⟨{ rd with scalars := rd.scalars ++
    [(frontScalar proof).toE, (frontScalar (proof.drop 16)).toE] }, ?_⟩
  simp only at hl
  have hl' : 16 ≤ (proof.drop 16).length := by simp; omega
  simp only [runSpec, Compile.run, takeScalar_eq, hl', show 16 ≤ proof.length by omega,
    ↓reduceIte]
  rfl

theorem runSpec_commit_none (height width row : ℕ) (k : VerifierProgram β)
    {s : VerifierProgramState} (h : s.sponge.ground.isSome ∨ s.proof.length < 32) :
    runSpec (.commit height width row k) s = none := by
  obtain ⟨⟨st, p, g⟩, proof, rs, rd⟩ := s
  simp only at h
  rcases g with _ | c
  · have hl : proof.length < 32 := by simpa using h
    simp only [runSpec, Compile.run, takeScalar_eq]
    by_cases h16 : 16 ≤ proof.length
    · have hl' : ¬ 16 ≤ (proof.drop 16).length := by simp; omega
      simp only [h16, hl', ↓reduceIte]
      rfl
    · simp only [h16, ↓reduceIte]
      rfl
  · simp only [runSpec, Compile.run]
    split <;> simp_all

end Steps

theorem readCommitment_run (height width row : ℕ) (t : TState) :
    (readCommitment height width row).run t = (readScalar.run t).bind fun p ↦
      (readScalar.run p.2).bind fun q ↦
        some ((), { q.2 with
          roots := q.2.roots.push ⟨#v[p.1.c0, p.1.c1, q.1.c0, q.1.c1], height, width, row⟩ }) := by
  simp only [Model.readCommitment, StateT.run_bind, StateT.run_modify, Option.bind_eq_bind]
  rfl

namespace Sim

theorem readCommitment (height width row : ℕ) (hrow : row ≤ width) :
    Sim (Model.readCommitment height width row) (VerifierProgram.readCommitment height width row)
      fun _ _ ↦ True := by
  intro t s h
  rw [readCommitment_run, readScalar_run, nextScalar_run, VerifierProgram.readCommitment]
  have hg := h.sponge.ground
  have hp := h.proof
  rcases hw : t.sponge.ground with _ | c
  · rw [hw] at hg
    by_cases hl : 32 ≤ t.proof.length
    · simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
        show 16 ≤ t.proof.length by omega, Option.map_some, Option.bind_some, readScalar_run,
        nextScalar_run, SpongeW.absorb_ground, hw,
        show 16 ≤ (t.proof.drop 16).length by simp; omega]
      obtain ⟨rd, hr⟩ := runSpec_commit_some height width row (.ret ()) hg.symm (hp ▸ hl)
      rw [hr, runSpec_ret, ← hp]
      have ha0 := h.sponge.absorb (frontScalar t.proof) dsObserve.toUInt64
      have ha1 := ha0.absorb (frontScalar (t.proof.drop 16)) dsObserve.toUInt64
      have hd : digestFromHalves ((frontScalar t.proof).toE, (frontScalar (t.proof.drop 16)).toE) =
          #v[(frontScalar t.proof).c0, (frontScalar t.proof).c1,
            (frontScalar (t.proof.drop 16)).c0, (frontScalar (t.proof.drop 16)).c1] := by
        simp [digestFromHalves]
      refine .some ⟨trivial, ?_⟩
      rw [hd]
      exact (h.next ha1 _ rd).pushRoot ⟨_, height, width, row⟩ hrow
    · rw [runSpec_commit_none _ _ _ _ (.inr (by rw [← hp]; omega))]
      by_cases h16 : 16 ≤ t.proof.length
      · simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, h16, Option.map_some,
          Option.bind_some, readScalar_run, nextScalar_run, SpongeW.absorb_ground, hw,
          show ¬ 16 ≤ (t.proof.drop 16).length by simp; omega, Option.map_none, Option.bind_none]
        exact .none
      · simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, h16, Option.map_none,
          Option.bind_none]
        exact .none
  · rw [hw] at hg
    simp only [Option.isSome_some, ↓reduceIte, Option.map_none, Option.bind_none]
    rw [runSpec_commit_none _ _ _ _ (.inl (by rw [← hg]; rfl))]
    exact .none

end Sim

end NativeVm.Equiv
