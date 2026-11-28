/-
  Rv64mc.Proof.Layout.PairW

  `Flushes::pair(&mut self, push, pull)` returns `Model.FlushesRust.pair`: a `Flushes` holding the Model's
  `Flushes` value `fl` (`FlushesIn`: each coordinate vector a `Vec<Form>` of its values, `FormInKeep.CoordsIn` in a
  region of its own apart from both of `self`'s buffers, `HeldIn`) holds `pair fl ps qs` after the call, `push`
  and `pull` holding `ps` and `qs` at entry. No new run of the code: from `PairT`'s total contract (`SpecF.of_pairT`)
  as `PairFormT` does for its footprints. The earlier coordinate vectors move with a buffer that grew and the new
  ones are `push`'s and `pull`'s words (`PairT.PushedT`); their regions lie below `NEXT` at entry, apart from the
  slots `pair` writes (`PairT.OutT`), so the frame keeps them (`keepsIn`), and apart from a buffer that is the
  entry's (by the precondition) or allocated since (`PairT.KeptOrFresh`).

  ## Main definitions

  * `BufOff`, `HeldIn`, `FlushesIn`, `PreF`, `PostF`, `SpecF`, `specW`

  ## Main results

  * `keepsIn`, `HeldIn.move`, `keepF`, `SpecF.of_pairT`, `ofT`
-/

import Rv64mc.Proof.Layout.PairFormT
import Rv64mc.Proof.Layout.FormInKeep
import Rv64mc.Core.HoldsOfHoldsTStop
import Rv64mc.Model.Layout

namespace Rv64mc.Proof.Layout.PairW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.VecReprT (VecT)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)
open Rv64mc.Proof.Layout.FormInKeep (KeepsIn CoordsIn coordsIn_move)
open Rv64mc.Proof.Layout.PairT (PushedT KeptOrFresh OutT SlotOut PostM)
open LeanVM.Protocol.Verifier (Form Flushes)

variable {env : Env}

/-- The buffer of the vector of 24-byte elements at `v` holds no bytes, or lies apart from `[lo, hi)`. -/
def BufOff (m : MachineState) (v lo hi : Word) : Prop :=
  (vecCap m v).toNat = 0 ∨ hi.toNat ≤ (vecPtr m v).toNat ∨ (vecPtr m v).toNat + 24 * (vecCap m v).toNat ≤ lo.toNat

/-- **The `Vec<Form>` `fs` at `s`, held by the `Flushes` at `a`**: in a region below `NEXT` apart from both of the
    `Flushes`' buffers. -/
def HeldIn (env : Env) (m : MachineState) (a s : Word) (fs : List Form) : Prop :=
  ∃ lo hi : Word, CoordsIn lo hi m s fs ∧ hi.toNat ≤ (env.next m).toNat ∧ BufOff m a lo hi ∧
    BufOff m (a + 24#64) lo hi

/-- **The `Flushes` at `a` holds `fl`**: each vector as long as its list, each element held with its value. -/
def FlushesIn (env : Env) (m : MachineState) (a : Word) (fl : Flushes) : Prop :=
  (vecLen m a).toNat = fl.push.length ∧ (vecLen m (a + 24#64)).toNat = fl.pull.length ∧
    (∀ i (h : i < fl.push.length), HeldIn env m a (vecPtr m a + BitVec.ofNat 64 (24 * i)) fl.push[i]) ∧
    (∀ i (h : i < fl.pull.length), HeldIn env m a (vecPtr m (a + 24#64) + BitVec.ofNat 64 (24 * i)) fl.pull[i])

/-- **The functional precondition**: `PairT.PreT`, `self` holding `fl`, `push` and `pull` holding `ps` and `qs`
    held by it. -/
def PreF (env : Env) (fl : Flushes) (ps qs : List Form) (regs : Reg → Word) (m : MachineState) : Prop :=
  PairT.PreT env regs m ∧ FlushesIn env m (regs .x10) fl ∧ HeldIn env m (regs .x10) (regs .x11) ps ∧
    HeldIn env m (regs .x10) (regs .x12) qs

/-- **The functional postcondition**: `PairT.PostT`, `self` holding `pair fl ps qs`. -/
def PostF (env : Env) (fl : Flushes) (ps qs : List Form) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word)
    (m' : MachineState) : Prop :=
  PairT.PostT env regs m r' m' ∧ FlushesIn env m' (regs .x10) (Model.FlushesRust.pair fl ps qs)

/-- **The functional total contract of `Flushes::pair`.** -/
def SpecF (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ fl ps qs, HoldsT env p i need (PreF env fl ps qs) (PostF env fl ps qs) OutT AbortStop

/-- **The windowed partial contract.** -/
def specW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ fl ps qs, HoldsW env p i need (PreF env fl ps qs) (PostF env fl ps qs) OutT

theorem ofT {p : Lprog (Op Reg) Reg} {i need : Nat} (h : SpecF env p i need) : specW env p i need :=
  fun fl ps qs => (h fl ps qs).holds_abort_code

/-- **`pair`'s frame keeps a held region.** -/
theorem keepsIn {m m' : MachineState} {top : Word} {regs : Reg → Word} {lo hi : Word}
    (hpre : PairT.PreT env regs m) (h2 : regs .x2 = top) (hlim : env.stackLimit.toNat ≤ top.toNat)
    (hnx : (env.next m).toNat ≤ env.heapEnd.toNat) (hfr : env.Frame top (OutT regs m) m m')
    (hh : hi.toNat ≤ (env.next m).toNat) (hA : BufOff m (regs .x10) lo hi) (hB : BufOff m (regs .x10 + 24#64) lo hi) :
    KeepsIn m m' lo hi := by
  intro x hx1 hx2
  have hlay := env.layout
  have hso := hpre.1.2.2.1
  rw [h2] at hso
  unfold PlacementNextT.StackObj at hso
  refine hfr.2.2 x fun hw => ?_
  rcases hw with hw | hw | hw | hw
  · omega
  · omega
  · rw [hw] at hx2; omega
  · rcases hw with hw | hw | hw
    · unfold InRange at hw; omega
    · unfold SlotOut at hw; unfold BufOff at hA; rw [vecPtr_eq, vecCap_eq] at hA; omega
    · unfold SlotOut at hw; unfold BufOff at hB; rw [vecPtr_eq, vecCap_eq] at hB; omega

/-- A buffer apart from `[lo, hi)` at entry stays so: kept, or allocated since, past `hi`. -/
theorem bufOff_after {m m' : MachineState} {v lo hi : Word} (hh : hi.toNat ≤ (env.next m).toNat)
    (hK : KeptOrFresh env m m' v) (hB : BufOff m v lo hi) : BufOff m' v lo hi := by
  rcases hK with ⟨e1, e2⟩ | hK
  · unfold BufOff; rw [e1, e2]; exact hB
  · exact .inr (.inl (by omega))

/-- **A held `Vec<Form>` whose header's words were copied** from `s` to `d`, its region kept: held at `d` after the
    call. -/
theorem HeldIn.move {m m' : MachineState} {top : Word} {regs : Reg → Word} {s d : Word} {fs : List Form}
    (hpre : PairT.PreT env regs m) (h2 : regs .x2 = top) (hlim : env.stackLimit.toNat ≤ top.toNat)
    (hnx : (env.next m).toNat ≤ env.heapEnd.toNat) (hfr : env.Frame top (OutT regs m) m m')
    (hK1 : KeptOrFresh env m m' (regs .x10)) (hK2 : KeptOrFresh env m m' (regs .x10 + 24#64))
    (h : HeldIn env m (regs .x10) s fs)
    (hw : ∀ j, j < 3 → m'.getMem (d + BitVec.ofNat 64 (8 * j)) = m.getMem (s + BitVec.ofNat 64 (8 * j))) :
    HeldIn env m' (regs .x10) d fs := by
  obtain ⟨lo, hi, hc, hh, hA, hB⟩ := h
  exact ⟨lo, hi, coordsIn_move hc hw (keepsIn hpre h2 hlim hnx hfr hh hA hB), by have := hfr.1; omega,
    bufOff_after hh hK1 hA, bufOff_after hh hK2 hB⟩

/-- **One vector after `pair`**: its earlier elements moved and the pushed one, all held with their values. -/
theorem elems_after {m m' : MachineState} {top : Word} {regs : Reg → Word} {v src : Word} {xs : List (List Form)}
    {fs : List Form} (hpre : PairT.PreT env regs m) (h2 : regs .x2 = top) (hlim : env.stackLimit.toNat ≤ top.toNat)
    (hnx : (env.next m).toNat ≤ env.heapEnd.toNat) (hfr : env.Frame top (OutT regs m) m m')
    (hK1 : KeptOrFresh env m m' (regs .x10)) (hK2 : KeptOrFresh env m m' (regs .x10 + 24#64))
    (hlen : (vecLen m v).toNat = xs.length) (hP : PushedT m m' v src)
    (hE : ∀ i (h : i < xs.length), HeldIn env m (regs .x10) (vecPtr m v + BitVec.ofNat 64 (24 * i)) xs[i])
    (hsrc : HeldIn env m (regs .x10) src fs) :
    ∀ i (h : i < (xs ++ [fs]).length),
      HeldIn env m' (regs .x10) (vecPtr m' v + BitVec.ofNat 64 (24 * i)) (xs ++ [fs])[i] := by
  intro i hi
  simp only [List.length_append, List.length_singleton] at hi
  by_cases hil : i < xs.length
  · rw [List.getElem_append_left hil]
    refine (hE i hil).move hpre h2 hlim hnx hfr hK1 hK2 fun j hj => ?_
    rw [← PairFormT.add_split, ← PairFormT.add_split]
    have h := hP.1 (3 * i + j) (by omega)
    rw [show 8 * (3 * i + j) = 24 * i + 8 * j by omega] at h
    exact h
  · have hie : i = xs.length := by omega
    subst hie
    rw [List.getElem_append_right (by omega)]
    simp only [Nat.sub_self, List.getElem_cons_zero]
    refine hsrc.move hpre h2 hlim hnx hfr hK1 hK2 fun j hj => ?_
    rw [← PairFormT.add_split, ← hlen]
    exact hP.2 j hj

/-- **`pair` gives `pair fl ps qs`.** -/
theorem keepF {m m' : MachineState} {top sp : Word} {regs : Reg → Word} {fl : Flushes} {ps qs : List Form}
    (hpre : PairT.PreT env regs m) (h2 : regs .x2 = top) (hlim : env.stackLimit.toNat ≤ top.toNat)
    (hnx : (env.next m).toNat ≤ env.heapEnd.toNat) (hfr : env.Frame top (OutT regs m) m m')
    (hF : FlushesIn env m (regs .x10) fl) (hpush : HeldIn env m (regs .x10) (regs .x11) ps)
    (hpull : HeldIn env m (regs .x10) (regs .x12) qs) (hpost : PostM env regs m sp m') :
    FlushesIn env m' (regs .x10) (Model.FlushesRust.pair fl ps qs) := by
  obtain ⟨-, hl1, hl2, hP1, hP2, hK1, hK2⟩ := hpost
  obtain ⟨f1, f2, f3, f4⟩ := hF
  refine ⟨by simp only [Model.FlushesRust.pair, List.length_append, List.length_singleton]; omega,
    by simp only [Model.FlushesRust.pair, List.length_append, List.length_singleton]; omega, ?_, ?_⟩
  · exact elems_after hpre h2 hlim hnx hfr hK1 hK2 f1 hP1 f3 hpush
  · exact elems_after hpre h2 hlim hnx hfr hK1 hK2 f2 hP2 f4 hpull

/-- **`pair`'s total contract gives the functional one.** -/
theorem SpecF.of_pairT {p : Lprog (Op Reg) Reg} {i need : Nat} (h : PairT.SpecT env p i need) :
    SpecF env p i need := fun _ _ _ =>
  Isa.TContract.mono h (fun _ _ _ _ ⟨⟨he, hs, hst, hn, hP, hal⟩, hw⟩ => ⟨⟨he, hs, hst, hn, hP.1, hal⟩, hw⟩)
    (fun _ top regs m _ _ ⟨⟨he, hs, _, hn, hP, _⟩, _⟩ ⟨⟨ha, hfr, hst, hpost⟩, hc⟩ =>
      ⟨⟨ha, hfr, hst, hpost, keepF hP.1 he.2 (by omega) hn hfr hP.2.1 hP.2.2.1 hP.2.2.2 hpost⟩, hc⟩)
    fun _ _ _ _ _ _ _ h => h

end Rv64mc.Proof.Layout.PairW
