module

public import X86Bridge.PinOod
public import LeanVM.Protocol.Whir.Complete.Opening

/-!
# P6c: the stack's root absorbed

`pcs::stack_open::commit`'s first move: `ps.add_root(&whir::commit(stack, log_n, log_inv_rate).root())`, the root's
words `(w0, w1)`, `(w2, w3)` as two scalars (`hashToScalars`), beside `formal/`'s `commitStack` (the verifier reads
commitment `0` at level 0's height `μ - 6 + R`) and `Script.commitS` of the stack's level-0 word.

`commitMOf root` is that move for a model `root` of `whir::commit`'s root (the planned `Callees.root`). `commit_match`
proves `ProvePhases.commit` for it from the root's pin (`RootOk`: its words are the lanes of `formal/`'s tree root,
P6a and P6b) and the announced bound on the stack (`annRet_stackLog`); the rate and the lower bound are the node's.
-/

@[expose] public section

namespace X86Bridge.Pin

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier
open LeanVM.Prover LeanVM.Semantics
open X86.Pilot.NodeAggModel (Guest)
open X86.Pilot.StackOpenModel (Mv Hash hashToScalars)
open X86.Pilot.Prove2Model (Callees)
open X86.Model.LeanVmCore.Prover (Deps)
open X86Bridge.BatchAD (vE)
open X86Bridge.Hash (kf)

/-- **A model root is `formal/`'s digest**: its four words are the digest's lanes. -/
def RootOk (h : Hash) (d : Digest) : Prop := ∀ j (hj : j < 4), h.getD j 0 = (d[j]'hj).toBitVec

/-- Level 0's tree height: the stack's variables, less the lane fold's six, plus the rate. -/
def stackHeight (mu rate : Nat) : Nat := mu - 6 + rate

/-- **`formal/`'s stack root**: the root of the tree over the stack's level-0 word. -/
def stackRoot (mu rate : Nat) (stack : Array K) : Digest :=
  (Id.run (buildTreeM kf (stackHeight mu rate) (stackWordFast mu rate stack))).root

/-- **`add_root` of `whir::commit`'s root**, `root` its model: `ProvePhases.commitM` once `Callees` holds `root`. -/
def commitMOf {C : Callees} (root : C.Wt → Nat → Nat → Hash) (w : C.Wt) (mu r : Nat) : Mv Unit :=
  Mv.sendAll (hashToScalars (root w mu r))

theorem commitMOf_eq {C : Callees} (root : C.Wt → Nat → Nat → Hash) (w : C.Wt) (mu r : Nat) :
    commitMOf root w mu r = .send (X86.Model.pair ((root w mu r).getD 1 0) ((root w mu r).getD 0 0))
      (.send (X86.Model.pair ((root w mu r).getD 3 0) ((root w mu r).getD 2 0)) (.ret ())) := rfl

/-- At an admissible size and rate the verifier reads commitment `0` at level 0's height. -/
theorem commitStack_eq {mu rate : Nat} (h : Whir.Admissible mu rate) :
    ∃ wd, commitStack mu rate = .commit (stackHeight mu rate) wd (.ret ()) := by
  obtain ⟨q0, rest, hl, -⟩ := LeanVM.Protocol.Whir.Complete.exists_ladder h
  unfold commitStack
  rw [hl]
  exact ⟨_, rfl⟩

theorem vE_root0 {h : Hash} {d : Digest} (hr : RootOk h d) :
    vE (X86.Model.pair (h.getD 1 0) (h.getD 0 0)) = (digestHalves d).1 := by
  rw [BatchAD.vE_pair, X86Bridge.Hash.eOf, hr 0 (by decide), hr 1 (by decide)]
  rfl

theorem vE_root1 {h : Hash} {d : Digest} (hr : RootOk h d) :
    vE (X86.Model.pair (h.getD 3 0) (h.getD 2 0)) = (digestHalves d).2 := by
  rw [BatchAD.vE_pair, X86Bridge.Hash.eOf, hr 2 (by decide), hr 3 (by decide)]
  rfl

/-- **P6c** (`ProvePhases.commit` at `commitM := commitMOf root`): the root's two scalars beside the commitment,
given the root's pin and `stackLog ≤ maxLogStack` (`annRet_stackLog (P.annRet E)`). -/
theorem commit_match {D : Deps} {G : Guest} (root : D.C.Wt → Nat → Nat → Hash) (En : Env D G)
    (small : En.W.layout.stackLog ≤ Whir.maxLogStack)
    (hroot : RootOk (root En.wt (D.C.mu En.la) En.rate) (stackRoot En.W.layout.stackLog En.rate En.W.stack)) :
    Match (fun _ _ _ nt => 1 ≤ nt) 0 false (commitMOf root En.wt (D.C.mu En.la) En.rate)
      (commitStack En.W.layout.stackLog En.rate)
      (Script.commitS (stackWordFast En.W.layout.stackLog En.rate En.W.stack)) := by
  obtain ⟨wd, hc⟩ := commitStack_eq ⟨witness_stackLog En.wit, small, En.rateOk.1, En.rateOk.2⟩
  rw [hc, commitMOf_eq]
  exact Match.commit (vE_root0 hroot) (vE_root1 hroot) (Match.ret (Nat.le_refl 1))

end X86Bridge.Pin

end
