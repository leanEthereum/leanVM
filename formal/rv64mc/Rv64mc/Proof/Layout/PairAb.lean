/-
  Rv64mc.Proof.Layout.PairAb

  `Flushes::pair` keeps a lower bound on its value's regions: `PairW`'s functional contract with every region at or
  above `N` (`FlushesAbove.FlushesAb`, `HeldAb`) in its precondition, for `self`, `push` and `pull`, and in its
  postcondition, for `self`. No new run: `pair` moves the vectors and their regions with them (`PairW`'s
  `keepsIn`, `bufOff_after`), from `PairT`'s total contract as `PairW.SpecF.of_pairT` does.

  ## Main definitions

  * `PreN`, `PostN`, `SpecN`, `PPreN`, `PPostN`

  ## Main results

  * `HeldAb.move`, `elems_afterN`, `keepN`, `SpecN.of_pairT`, `pairN_of`, `pPostN_post`, `pPostN_flushes`
-/

import Rv64mc.Proof.Layout.FlushesAbove

namespace Rv64mc.Proof.Layout.PairAb

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Layout.FormInKeep (coordsIn_move)
open Rv64mc.Proof.Layout.PairT (PushedT KeptOrFresh OutT PostM)
open Rv64mc.Proof.Layout.PairW (keepsIn bufOff_after)
open Rv64mc.Proof.Layout.FlushesAbove (HeldAb FlushesAb)
open LeanVM.Protocol.Verifier (Form Flushes)

variable {env : Env}

/-- **The precondition at a bound**: `PairT.PreT`, `self` holding `fl`, `push` and `pull` holding `ps` and `qs`, all
    regions at or above `N`. -/
def PreN (env : Env) (N : Nat) (fl : Flushes) (ps qs : List Form) (regs : Reg → Word) (m : MachineState) : Prop :=
  PairT.PreT env regs m ∧ FlushesAb env N m (regs .x10) fl ∧ HeldAb env N m (regs .x10) (regs .x11) ps ∧
    HeldAb env N m (regs .x10) (regs .x12) qs

/-- **The postcondition at a bound**: `PairT.PostT`, `self` holding `pair fl ps qs` at `N`. -/
def PostN (env : Env) (N : Nat) (fl : Flushes) (ps qs : List Form) (regs : Reg → Word) (m : MachineState)
    (r' : Reg → Word) (m' : MachineState) : Prop :=
  PairT.PostT env regs m r' m' ∧ FlushesAb env N m' (regs .x10) (Model.FlushesRust.pair fl ps qs)

/-- **`Flushes::pair`'s functional total contract at a bound.** -/
def SpecN (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ N fl ps qs, HoldsT env p i need (PreN env N fl ps qs) (PostN env N fl ps qs) OutT AbortStop

/-- **A held vector whose header's words were copied**, at a bound. -/
theorem HeldAb.move {N : Nat} {m m' : MachineState} {top : Word} {regs : Reg → Word} {s d : Word} {fs : List Form}
    (hpre : PairT.PreT env regs m) (h2 : regs .x2 = top) (hlim : env.stackLimit.toNat ≤ top.toNat)
    (hnx : (env.next m).toNat ≤ env.heapEnd.toNat) (hfr : env.Frame top (OutT regs m) m m')
    (hK1 : KeptOrFresh env m m' (regs .x10)) (hK2 : KeptOrFresh env m m' (regs .x10 + 24#64))
    (h : HeldAb env N m (regs .x10) s fs)
    (hw : ∀ j, j < 3 → m'.getMem (d + BitVec.ofNat 64 (8 * j)) = m.getMem (s + BitVec.ofNat 64 (8 * j))) :
    HeldAb env N m' (regs .x10) d fs := by
  obtain ⟨lo, hi, hl, hc, hh, hA, hB⟩ := h
  exact ⟨lo, hi, hl, coordsIn_move hc hw (keepsIn hpre h2 hlim hnx hfr hh hA hB), by have := hfr.1; omega,
    bufOff_after hh hK1 hA, bufOff_after hh hK2 hB⟩

/-- **One vector after `pair`**, at a bound. -/
theorem elems_afterN {N : Nat} {m m' : MachineState} {top : Word} {regs : Reg → Word} {v src : Word}
    {xs : List (List Form)} {fs : List Form} (hpre : PairT.PreT env regs m) (h2 : regs .x2 = top)
    (hlim : env.stackLimit.toNat ≤ top.toNat) (hnx : (env.next m).toNat ≤ env.heapEnd.toNat)
    (hfr : env.Frame top (OutT regs m) m m') (hK1 : KeptOrFresh env m m' (regs .x10))
    (hK2 : KeptOrFresh env m m' (regs .x10 + 24#64)) (hlen : (vecLen m v).toNat = xs.length)
    (hP : PushedT m m' v src)
    (hE : ∀ i (h : i < xs.length), HeldAb env N m (regs .x10) (vecPtr m v + BitVec.ofNat 64 (24 * i)) xs[i])
    (hsrc : HeldAb env N m (regs .x10) src fs) :
    ∀ i (h : i < (xs ++ [fs]).length),
      HeldAb env N m' (regs .x10) (vecPtr m' v + BitVec.ofNat 64 (24 * i)) (xs ++ [fs])[i] := by
  intro i hi
  simp only [List.length_append, List.length_singleton] at hi
  by_cases hil : i < xs.length
  · rw [List.getElem_append_left hil]
    refine HeldAb.move hpre h2 hlim hnx hfr hK1 hK2 (hE i hil) fun j hj => ?_
    rw [← PairFormT.add_split, ← PairFormT.add_split]
    have h := hP.1 (3 * i + j) (by omega)
    rw [show 8 * (3 * i + j) = 24 * i + 8 * j by omega] at h
    exact h
  · have hie : i = xs.length := by omega
    subst hie
    rw [List.getElem_append_right (by omega)]
    simp only [Nat.sub_self, List.getElem_cons_zero]
    refine HeldAb.move hpre h2 hlim hnx hfr hK1 hK2 hsrc fun j hj => ?_
    rw [← PairFormT.add_split, ← hlen]
    exact hP.2 j hj

/-- **`pair` gives `pair fl ps qs`**, at a bound. -/
theorem keepN {N : Nat} {m m' : MachineState} {top sp : Word} {regs : Reg → Word} {fl : Flushes}
    {ps qs : List Form} (hpre : PairT.PreT env regs m) (h2 : regs .x2 = top) (hlim : env.stackLimit.toNat ≤ top.toNat)
    (hnx : (env.next m).toNat ≤ env.heapEnd.toNat) (hfr : env.Frame top (OutT regs m) m m')
    (hF : FlushesAb env N m (regs .x10) fl) (hpush : HeldAb env N m (regs .x10) (regs .x11) ps)
    (hpull : HeldAb env N m (regs .x10) (regs .x12) qs) (hpost : PostM env regs m sp m') :
    FlushesAb env N m' (regs .x10) (Model.FlushesRust.pair fl ps qs) := by
  obtain ⟨-, hl1, hl2, hP1, hP2, hK1, hK2⟩ := hpost
  obtain ⟨f1, f2, f3, f4⟩ := hF
  refine ⟨by simp only [Model.FlushesRust.pair, List.length_append, List.length_singleton]; omega,
    by simp only [Model.FlushesRust.pair, List.length_append, List.length_singleton]; omega, ?_, ?_⟩
  · exact elems_afterN hpre h2 hlim hnx hfr hK1 hK2 f1 hP1 f3 hpush
  · exact elems_afterN hpre h2 hlim hnx hfr hK1 hK2 f2 hP2 f4 hpull

/-- **`pair`'s total contract gives the one at a bound.** -/
theorem SpecN.of_pairT {p : Lprog (Op Reg) Reg} {i need : Nat} (h : PairT.SpecT env p i need) :
    SpecN env p i need := fun _ _ _ _ =>
  Isa.TContract.mono h (fun _ _ _ _ ⟨⟨he, hs, hst, hn, hP, hal⟩, hw⟩ => ⟨⟨he, hs, hst, hn, hP.1, hal⟩, hw⟩)
    (fun _ top regs m _ _ ⟨⟨he, hs, _, hn, hP, _⟩, _⟩ ⟨⟨ha, hfr, hst, hpost⟩, hc⟩ =>
      ⟨⟨ha, hfr, hst, hpost, keepN hP.1 he.2 (by omega) hn hfr hP.2.1 hP.2.2.1 hP.2.2.2 hpost⟩, hc⟩)
    fun _ _ _ _ _ _ _ h => h

/-- `pair`'s precondition with the values at a bound, sealed, for its callers' runs. -/
@[irreducible] def PPreN (env : Env) (N : Nat) (fl : Flushes) (ps qs : List Form) (regs : Reg → Word)
    (m : MachineState) : Prop :=
  PairFormT.PreT env regs m ∧ FlushesAb env N m (regs .x10) fl ∧ HeldAb env N m (regs .x10) (regs .x11) ps ∧
    HeldAb env N m (regs .x10) (regs .x12) qs

/-- `pair`'s postcondition with the values at a bound, sealed. -/
@[irreducible] def PPostN (env : Env) (N : Nat) (fl : Flushes) (ps qs : List Form) (regs : Reg → Word)
    (m : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  PairFormT.PostT env regs m r' m' ∧ FlushesAb env N m' (regs .x10) (Model.FlushesRust.pair fl ps qs)

/-- **`pair`'s two contracts as one**, at a bound. -/
theorem pairN_of {p : Lprog (Op Reg) Reg} {i need : Nat} (h : PairFormT.SpecT env p i need)
    (h' : SpecN env p i need) (N : Nat) (fl : Flushes) (ps qs : List Form) :
    HoldsT env p i need (PPreN env N fl ps qs) (PPostN env N fl ps qs) PairT.OutT AbortStop := by
  unfold PPreN PPostN
  exact Isa.TContract.mono (h.and_both (h' N fl ps qs))
    (fun _ _ _ _ ⟨⟨he, hs, hst, hn, ⟨hP, hF, hA, hB⟩, hal⟩, hw⟩ => ⟨⟨he, hs, hst, hn, ⟨hP, hP.1, hF, hA, hB⟩, hal⟩, hw⟩)
    (fun _ _ _ _ _ _ _ ⟨⟨ha, hf, hs, ⟨h1, h2⟩⟩, hc⟩ => ⟨⟨ha, hf, hs, ⟨h1, h2.2⟩⟩, hc⟩)
    fun _ _ _ _ _ _ _ h => h

theorem pPostN_post {N : Nat} {fl : Flushes} {ps qs : List Form} {regs r' : Reg → Word} {m m' : MachineState}
    (h : PPostN env N fl ps qs regs m r' m') : StateDerivedT.PPost env regs m r' m' := by
  unfold PPostN at h; unfold StateDerivedT.PPost; exact h.1

theorem pPostN_flushes {N : Nat} {fl : Flushes} {ps qs : List Form} {regs r' : Reg → Word} {m m' : MachineState}
    {a : Word} (h : PPostN env N fl ps qs regs m r' m') (ha : regs .x10 = a) :
    FlushesAb env N m' a (Model.FlushesRust.pair fl ps qs) := by
  unfold PPostN at h; rw [← ha]; exact h.2

end Rv64mc.Proof.Layout.PairAb
