/-
  Rv64mcFaithful.ProofF.Auto.Loop

  **Loop scaffolding** (batch A0). A loop proof by `Total.loop` carries, besides its functional invariant, a measure
  (the passes left, `k`, beside the passes done, `j`, with `j + k + 1 = n` in the invariant), and the parts every
  loop of a machine proof has: the frame since the loop's entry (`FrameW W Me M`), the static data (`env.Static M`),
  the code map (`M.code = Me.code`). Each proof restates them in its invariant, takes them apart at the head, and puts
  them back at the back edge and at the exit, with the measure's arithmetic (`k ≠ 0` from the branch, `k = k' + 1`).
  The combinators here state those parts once:

  * `loopUp`: a loop counted up, `j` from its value at the head to `n`, with the functional invariant `Inv j` only;
    the back edge is `ih R' M' (j + 1 < n) (Inv (j + 1) R' M')`, the measure is internal. It fits bottom-tested
    loops with a unit counter, whose head is reached only with `j < n`; a head-tested loop (reached with `j = n`)
    or a pointer-stepped one needs its invariant re-indexed first.
  * `loopUpF`: `loopUp` with the frame, the static data and the code map as separate premises of the body and of the
    back edge, so that the invariant states none of them and the executor's closers (`rv_frameTH`, `rv_staticTH`,
    the code walk) discharge them at the back edge: a write set given as a region (`fun a => lo ≤ a.toNat ∧ …`, or
    `blkW`, which unfolds to it) reduces to numbers there.
  * `loopUpA`: `loopUpF` with the allocator in memory (`AllocAtS`) carried too, for loops that call the allocator
    or store into the heap.
  * Counter arithmetic at the branch (`next_lt`, `last_eq`, `ofNat_succ`): an up-counter `j` in a register compared
    with `n`, as the executor leaves the branch's condition.

  ## Main results

  * `loopUp`, `loopUpF`, `loopUpA`
  * `ofNat_succ`, `ofNat_inj`, `next_lt`, `next_lt'`, `last_eq`, `last_eq'`
-/

import Rv64mcFaithful.ProofF.Auto.Site

namespace Rv64mc.ProofF.Auto

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff

variable {p : Lprog (Op Reg) Reg} {Q : State rvIsa → Prop} {fn pc : Nat} {rv top : Word} {rest : List Frame}

/-- **A loop counted up to `n`**: from the head with `j < n` passes done and `Inv j`, the body either leaves (its own
continuation) or comes back to the head with `j + 1 < n` and `Inv (j + 1)`. -/
theorem loopUp {n : Nat} (Inv : Nat → (Reg → Word) → MachineState → Prop)
    (hbody : ∀ j R M, j < n → Inv j R M →
      (∀ R' M', j + 1 < n → Inv (j + 1) R' M' →
        rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨fn, pc, rv, top⟩ :: rest, R', M'⟩) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨fn, pc, rv, top⟩ :: rest, R, M⟩) :
    ∀ j R M, j < n → Inv j R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨fn, pc, rv, top⟩ :: rest, R, M⟩ := by
  have h := Total.loop (I := rvIsa) (p := p) (c := stmtCtx) (G := WinOk p) (Q := Q) (rest := rest) (fn := fn)
    (pc := pc) (rv := rv) (top := top) (fun k R M => k < n ∧ Inv (n - 1 - k) R M) fun k R M ⟨hk, hI⟩ ih =>
      hbody (n - 1 - k) R M (by omega) hI fun R' M' hlt hI' =>
        ih (k - 1) R' M' (by omega) ⟨by omega, by rw [show n - 1 - (k - 1) = n - 1 - k + 1 by omega]; exact hI'⟩
  intro j R M hj hI
  exact h (n - 1 - j) R M ⟨by omega, by rw [show n - 1 - (n - 1 - j) = j by omega]; exact hI⟩

/-- **A loop counted up to `n`, the frame, the static data and the code map carried**: the invariant `Inv j` is the
functional part only; the body is given the three parts at the head and asked for them at the back edge. -/
theorem loopUpF {env : EnvH} {W : Word → Prop} {Me : MachineState} {n : Nat}
    (Inv : Nat → (Reg → Word) → MachineState → Prop)
    (hbody : ∀ j R M, j < n → Inv j R M → FrameW W Me M → env.Static M → M.code = Me.code →
      (∀ R' M', j + 1 < n → Inv (j + 1) R' M' → FrameW W Me M' → env.Static M' → M'.code = Me.code →
        rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨fn, pc, rv, top⟩ :: rest, R', M'⟩) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨fn, pc, rv, top⟩ :: rest, R, M⟩) :
    ∀ j R M, j < n → Inv j R M → FrameW W Me M → env.Static M → M.code = Me.code →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨fn, pc, rv, top⟩ :: rest, R, M⟩ := by
  intro j R M hj hI hF hS hc
  exact loopUp (n := n) (fun j R M => Inv j R M ∧ FrameW W Me M ∧ env.Static M ∧ M.code = Me.code)
    (fun j R M hj ⟨hI, hF, hS, hc⟩ ih => hbody j R M hj hI hF hS hc fun R' M' hlt hI' hF' hS' hc' =>
      ih R' M' hlt ⟨hI', hF', hS', hc'⟩) j R M hj ⟨hI, hF, hS, hc⟩

/-- **`loopUpF` with the allocator in memory carried** (`AllocAtS env M g lv`, the same allocator throughout: a loop
that allocates states its allocator in `Inv` instead). -/
theorem loopUpA {env : EnvH} {W : Word → Prop} {Me : MachineState} {g : LHeap} {lv : List Hole} {n : Nat}
    (Inv : Nat → (Reg → Word) → MachineState → Prop)
    (hbody : ∀ j R M, j < n → Inv j R M → FrameW W Me M → env.Static M → M.code = Me.code → AllocAtS env M g lv →
      (∀ R' M', j + 1 < n → Inv (j + 1) R' M' → FrameW W Me M' → env.Static M' → M'.code = Me.code →
        AllocAtS env M' g lv → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨fn, pc, rv, top⟩ :: rest, R', M'⟩) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨fn, pc, rv, top⟩ :: rest, R, M⟩) :
    ∀ j R M, j < n → Inv j R M → FrameW W Me M → env.Static M → M.code = Me.code → AllocAtS env M g lv →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨fn, pc, rv, top⟩ :: rest, R, M⟩ := by
  intro j R M hj hI hF hS hc hA
  exact loopUpF (env := env) (W := W) (Me := Me) (n := n) (fun j R M => Inv j R M ∧ AllocAtS env M g lv)
    (fun j R M hj ⟨hI, hA⟩ hF hS hc ih => hbody j R M hj hI hF hS hc hA fun R' M' hlt hI' hF' hS' hc' hA' =>
      ih R' M' hlt ⟨hI', hA'⟩ hF' hS' hc') j R M hj ⟨hI, hA⟩ hF hS hc

/-! ## Counters -/

theorem ofNat_succ (j : Nat) : BitVec.ofNat 64 j + 1#64 = BitVec.ofNat 64 (j + 1) := (BitVec.ofNat_add j 1).symm

theorem ofNat_inj {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : BitVec.ofNat 64 a = BitVec.ofNat 64 b) :
    a = b := by
  have := congrArg BitVec.toNat h
  rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this

/-- **The back edge of an up-counter**, the branch's condition as the executor leaves it (`n` on the left): the
incremented counter is not `n`, so another pass is left. -/
theorem next_lt {j n : Nat} (hj : j < n) (hc : ¬ BitVec.ofNat 64 n = BitVec.ofNat 64 j + 1#64) : j + 1 < n := by
  rcases Nat.lt_or_ge (j + 1) n with h | h
  · exact h
  · exact absurd (by rw [ofNat_succ, show j + 1 = n by omega]) hc

/-- `next_lt` with the counter on the left. -/
theorem next_lt' {j n : Nat} (hj : j < n) (hc : ¬ BitVec.ofNat 64 j + 1#64 = BitVec.ofNat 64 n) : j + 1 < n :=
  next_lt hj fun h => hc h.symm

/-- **The exit of an up-counter** (`n` on the left): the incremented counter is `n`. -/
theorem last_eq {j n : Nat} (hj : j < n) (hn : n < 2 ^ 64) (hc : BitVec.ofNat 64 n = BitVec.ofNat 64 j + 1#64) :
    j + 1 = n :=
  (ofNat_inj hn (by omega) (by rw [hc, ofNat_succ])).symm

/-- `last_eq` with the counter on the left. -/
theorem last_eq' {j n : Nat} (hj : j < n) (hn : n < 2 ^ 64) (hc : BitVec.ofNat 64 j + 1#64 = BitVec.ofNat 64 n) :
    j + 1 = n :=
  last_eq hj hn hc.symm

end Rv64mc.ProofF.Auto

/-! ## Axioms -/

/-- info: 'Rv64mc.ProofF.Auto.loopUp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Auto.loopUp

/-- info: 'Rv64mc.ProofF.Auto.loopUpF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Auto.loopUpF

/-- info: 'Rv64mc.ProofF.Auto.loopUpA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Auto.loopUpA

/-- info: 'Rv64mc.ProofF.Auto.ofNat_succ' depends on axioms: [propext] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Auto.ofNat_succ

/-- info: 'Rv64mc.ProofF.Auto.ofNat_inj' depends on axioms: [propext] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Auto.ofNat_inj

/-- info: 'Rv64mc.ProofF.Auto.next_lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Auto.next_lt

/-- info: 'Rv64mc.ProofF.Auto.next_lt'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Auto.next_lt'

/-- info: 'Rv64mc.ProofF.Auto.last_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Auto.last_eq

/-- info: 'Rv64mc.ProofF.Auto.last_eq'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Auto.last_eq'
