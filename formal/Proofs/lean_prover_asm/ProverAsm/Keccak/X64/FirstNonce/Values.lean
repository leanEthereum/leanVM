module

public import ProverAsm.Keccak.X64.FirstNonce.Checks
public import ProverAsm.Keccak.X64.Layout
public import ProverAsm.Keccak.X64.ScalarCut
public import ProverAsm.Model.Keccak.Sponge.Nonce

/-!
# What `first_nonce`'s checked edges say of values

A cut's lanes and parities of state `l` from its ghosts (`lanes4`, `pars4`). When an edge's normal
forms check (`NfOk`), the target's lanes are the values the normal forms stand for: a batch's states
(`inS`: the template with the nonce XORed into lane `at`), a round of a state (`roundLanes`), and
the tested lanes lane 3 of `keccakF1600` of each state (`test_lane`).
-/

namespace ProverAsm.Keccak.X64.FirstNonce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Model.Keccak
open ProverAsm.Keccak.X64.Scalar (afterRounds afterRounds_succ afterRounds_24)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Fast.Keccak

@[expose] public section

/-- State `l`'s lanes at a cut, from its ghosts. -/
def lanes4 (g : Nat → BitVec 64) (l : Nat) : KeccakState :=
  Vector.ofFn fun i => UInt64.ofBitVec (g (laneG i.val l))

/-- State `l`'s parities at a head, from its ghosts. -/
def pars4 (g : Nat → BitVec 64) (l : Nat) : Vector UInt64 5 :=
  Vector.ofFn fun x => UInt64.ofBitVec (g (parG x.val l))

/-- A batch's state `l`: the template with nonce `first + l` XORed into lane `pos`. -/
def inS (tpl : KeccakState) (pos : Nat) (first : UInt64) (l : Nat) : KeccakState :=
  tpl.setIfInBounds pos (Keccak.lane tpl pos ^^^ (first.toNat + l).toUInt64)

end

public section

variable [Kraken.Labels] {E : Env}

theorem rel_rcNF (j : Nat) : Rel E (rcNF j) (keccakRC.getD j 0) := by
  simp only [Rel, rcNF, NF.eval, Sym.eval]
  apply BitVec.eq_of_toNat_eq
  simp

/-- **Checked lanes are the values their normal forms stand for**, and the parities theirs. -/
theorem lanes_of_nfOk {σ : List (Nat × Sym)} {L : Nat → Vector NF 25} {par : Bool}
    (hnf : NfOk σ L par) {l : Nat} (hl : l < 4) {A : KeccakState}
    (hA : ∀ i (h : i < 25), Rel E (L l)[i] A[i]) :
    lanes4 (gOf σ E) l = A ∧ (par = true → pars4 (gOf σ E) l = parities u64Ops A) := by
  have hval : ∀ i (h : i < 25), gOf σ E (laneG i l) = A[i].toBitVec := fun i h => by
    rw [gOf, ← svK_eq, ← eval_toNF, NF.eq_of_beq ((hnf l hl).1 i h)]
    exact hA i h
  refine ⟨?_, fun hp => ?_⟩
  · apply Vector.ext
    intro i h
    simp only [lanes4, Vector.getElem_ofFn, hval i h, UInt64.ofBitVec_toBitVec]
  · apply Vector.ext
    intro x h
    simp only [pars4, Vector.getElem_ofFn]
    rw [gOf, ← svK_eq, ← eval_toNF, NF.eq_of_beq ((hnf l hl).2 hp x h)]
    have := rel_parities E hA .zero x h
    rw [Rel] at this
    rw [this, UInt64.ofBitVec_toBitVec]

theorem rel_lanesNF {l : Nat} : ∀ i (h : i < 25), Rel E (lanesNF l)[i] (lanes4 E.vars l)[i] := by
  intro i h
  simp [Rel, lanesNF, lanes4, NF.eval, Sym.eval]

theorem rel_parNF {l : Nat} : ∀ x (h : x < 5), Rel E (parNF l)[x] (pars4 E.vars l)[x] := by
  intro x h
  simp [Rel, parNF, pars4, NF.eval, Sym.eval]

/-- A round from a head, its parities the lanes'. -/
theorem rel_roundH {j l : Nat} (hp : pars4 E.vars l = parities u64Ops (lanes4 E.vars l)) :
    ∀ i (h : i < 25), Rel E (roundH j l)[i] (roundLanes (lanes4 E.vars l) (keccakRC.getD j 0))[i] := by
  intro i h
  rw [roundH, ← round_nfOps_rc _ _ _ _ (keccakRC.getD j 0), ← round_u64_fst _ (lanes4 E.vars l), ← hp]
  exact round_rel (rel_rcNF j) rel_lanesNF rel_parNF i h

/-- A round from a mid. -/
theorem rel_roundM {j l : Nat} :
    ∀ i (h : i < 25), Rel E (roundM j l)[i] (roundLanes (lanes4 E.vars l) (keccakRC.getD j 0))[i] := by
  intro i h
  rw [roundM, ← round_nfOps_rc _ _ _ _ (keccakRC.getD j 0), ← round_u64_fst _ (lanes4 E.vars l)]
  exact round_rel (rel_rcNF j) rel_lanesNF (rel_parities E rel_lanesNF .zero) i h

/-- The tested lane: rounds 22 and 23 from the rounds' end. -/
theorem rel_testNF {l : Nat} (hp : pars4 E.vars l = parities u64Ops (lanes4 E.vars l)) :
    Rel E (testNF l) (roundLanes (roundLanes (lanes4 E.vars l) (keccakRC.getD 22 0))
      (keccakRC.getD 23 0))[3] := by
  have h22 := rel_roundH (j := 22) hp
  rw [testNF, ← round_nfOps_rc _ _ _ _ (keccakRC.getD 23 0), ← round_u64_fst _ (roundLanes (lanes4 E.vars l) (keccakRC.getD 22 0))]
  exact round_rel (rel_rcNF 23) h22 (rel_parities E h22 .zero) 3 (by decide)

/-- A batch's state in the normal form has the batch's state's value. -/
theorem rel_inNF {tpl : KeccakState} {p : Nat} (hp : p < 25) {f : UInt64}
    (ht : ∀ i (h : i < 25), E.vars (tG i) = tpl[i].toBitVec) (hf : E.vars firstG = f.toBitVec)
    {l : Nat} (hl : l < 4) : ∀ i (h : i < 25), Rel E (inNF p l)[i] (inS tpl p f l)[i] := by
  intro i h
  simp only [inNF, inS, Vector.getElem_ofFn, Vector.getElem_setIfInBounds]
  by_cases hi : i = p
  · subst hi
    rw [ite_eq_left_iff.mpr (fun h' => absurd rfl h'), ite_eq_left_iff.mpr (fun h' => absurd rfl h'), UInt64.xor_comm, lane_eq _ _ h]
    refine rel_xor E ?_ (by simp [Rel, NF.eval, Sym.eval, ht i h])
    simp only [Rel, NF.eval, nonceS]
    split
    · subst_vars
      simp [Sym.eval, hf]
    · simp only [Sym.eval, BinOp.apply, hf]
      apply BitVec.eq_of_toNat_eq
      simp [low, ext, Width.bits]
      omega
  · rw [ite_eq_right_iff.mpr (fun h' => absurd h' hi), ite_eq_right_iff.mpr (fun h' => absurd h'.symm hi)]
    simp [Rel, NF.eval, Sym.eval, ht i h]

end

end ProverAsm.Keccak.X64.FirstNonce
