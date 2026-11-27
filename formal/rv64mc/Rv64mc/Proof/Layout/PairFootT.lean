/-
  Rv64mc.Proof.Layout.PairFootT

  Where a `Flushes` builder's result lies. `tables` allocates its `Vec<Table>`'s buffer between two builder calls and
  copies every `Flushes` into it (`FlushesMoveT.move`), so it needs each builder's result's footprint
  (`FlushesMoveT.FFoot`: its two buffers to their capacity and its elements' `Vec<Form>`s) to lie in memory the call
  allocated. A call `Grows` the `Flushes` at `a` when every word of its footprint after the call was in its footprint
  before or was allocated during the call (at or above `NEXT` at entry). Calls grow it one after another
  (`Grows.trans`), and a memory agreeing below `NEXT` and on its 48 bytes does not change it (`FFoot.keep`,
  `Grows.of_keep`).

  `Flushes::pair` grows it by its two pushed `Vec<Form>`s (`PairGrows`): a word of the footprint after the call is in
  the footprint before, in `push`'s or `pull`'s footprint at entry, or allocated during the call. It follows from
  `PairT.PostT` and the frame (`grows`: each buffer the entry's or fresh, the earlier elements moved with it, the new
  ones `push`'s and `pull`'s words), so `pair`'s second contract (`SpecF`) is `PairFormT.SpecT`'s, weakened
  (`SpecF.of_pairFormT`).

  ## Main definitions

  * `Grows`, `PairGrows`, `PostF`, `SpecF`

  ## Main results

  * `FFoot.keep`, `Grows.of_keep`, `Grows.trans`, `elems_sub`, `grows`, `SpecF.of_pairFormT`
-/

import Rv64mc.Proof.Layout.FlushesMoveT

namespace Rv64mc.Proof.Layout.PairFootT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)
open Rv64mc.Proof.Layout.FromElemVecFormT (VecFormT)
open Rv64mc.Proof.Layout.ExtendTrustedT (InFoot VecFormT.foot_lt VecFormT.move')
open Rv64mc.Proof.Layout.PairT (PushedT KeptOrFresh OutT PostM)
open Rv64mc.Proof.Layout.PairFormT (lo hi HeldT ElemsHeldT FlushesFormT vecT_bufCap add_split foot_kept)
open Rv64mc.Proof.Layout.FlushesMoveT (FFoot)

variable {env : Env}

/-- **The `Flushes` at `a` grew from `m` to `m'` only by memory allocated since `m`**: every word of its footprint in
    `m'` was in its footprint in `m`, or lies at or above `NEXT` in `m`. -/
def Grows (env : Env) (m m' : MachineState) (a : Word) : Prop :=
  ∀ x : Word, FFoot m' a x → FFoot m a x ∨ (env.next m).toNat ≤ x.toNat

/-- **A `Flushes`' footprint is no larger** in a memory agreeing below `NEXT` and on its 48 bytes. -/
theorem FFoot.keep {m M : MachineState} {a : Word} (h : FlushesFormT env m a)
    (hn : (env.next m).toNat ≤ (env.next M).toNat)
    (hk : ∀ b : Word, b.toNat < (env.next m).toNat → M.getMem b = m.getMem b)
    (hs : ∀ b : Word, a.toNat ≤ b.toNat → b.toNat < a.toNat + 48 → M.getMem b = m.getMem b) :
    ∀ x, FFoot M a x → FFoot m a x := by
  obtain ⟨hV1, hV2, -, hE1, hE2⟩ := h
  have hlt := FormReprT.vecT_lt hV1
  have hlt2 := FormReprT.vecT_lt hV2
  have e24 : (a + 24#64).toNat = a.toNat + 24 := toNat_add_ofNat (by omega)
  obtain ⟨-, w8, w16, -, w32, w40⟩ := StateDerivedT.kept48 (by omega) hs
  have a8 : a + 24#64 + 8#64 = a + 32#64 := by rw [BitVec.add_assoc]; rfl
  have a16 : a + 24#64 + 16#64 = a + 40#64 := by rw [BitVec.add_assoc]; rfl
  have hlo := StateDerivedT.lohi_eq (by omega) hs
  have p1 : vecPtr M a = vecPtr m a := by rw [vecPtr_eq, vecPtr_eq, w8]
  have n1 : vecLen M a = vecLen m a := by rw [vecLen_eq, vecLen_eq, w16]
  have p2 : vecPtr M (a + 24#64) = vecPtr m (a + 24#64) := by rw [vecPtr_eq, vecPtr_eq, a8, w32]
  have n2 : vecLen M (a + 24#64) = vecLen m (a + 24#64) := by rw [vecLen_eq, vecLen_eq, a16, w40]
  obtain ⟨-, s1⟩ := FlushesMoveT.elems_move hV1 hE1 hn p1 n1
    (fun x h1 h2 => hk x (FlushesMoveT.buf_lt hV1 h1 h2)) (fun i hi x hx => hk x (VecFormT.foot_lt (hE1 i hi).1 hx))
    hlo
  obtain ⟨-, s2⟩ := FlushesMoveT.elems_move hV2 hE2 hn p2 n2
    (fun x h1 h2 => hk x (FlushesMoveT.buf_lt hV2 h1 h2)) (fun i hi x hx => hk x (VecFormT.foot_lt (hE2 i hi).1 hx))
    hlo
  obtain ⟨l1, i1, l2, i2⟩ := hlo
  intro x hx
  rcases hx with hx | hx | ⟨i, hi, hx⟩ | ⟨i, hi, hx⟩
  · rw [l1, i1] at hx; exact .inl hx
  · rw [l2, i2] at hx; exact .inr (.inl hx)
  · rw [n1] at hi; rw [p1] at hx; exact .inr (.inr (.inl ⟨i, hi, s1 i hi x hx⟩))
  · rw [n2] at hi; rw [p2] at hx; exact .inr (.inr (.inr ⟨i, hi, s2 i hi x hx⟩))

/-- **Growth is unchanged by a memory agreeing below `NEXT` and on the `Flushes`' 48 bytes** before it. -/
theorem Grows.of_keep {m M m' : MachineState} {a : Word} (h : FlushesFormT env m a)
    (hn : (env.next m).toNat ≤ (env.next M).toNat)
    (hk : ∀ b : Word, b.toNat < (env.next m).toNat → M.getMem b = m.getMem b)
    (hs : ∀ b : Word, a.toNat ≤ b.toNat → b.toNat < a.toNat + 48 → M.getMem b = m.getMem b)
    (hg : Grows env M m' a) : Grows env m m' a := fun x hx =>
  (hg x hx).elim (fun h' => .inl (FFoot.keep h hn hk hs x h')) fun h' => .inr (by omega)

/-- **Growth composes.** -/
theorem Grows.trans {m1 m2 m3 : MachineState} {a : Word} (h1 : Grows env m1 m2 a) (h2 : Grows env m2 m3 a)
    (hn : (env.next m1).toNat ≤ (env.next m2).toNat) : Grows env m1 m3 a := fun x hx =>
  (h2 x hx).elim (fun h' => h1 x h') fun h' => .inr (by omega)

/-- **`pair` grew the `Flushes` at `a` by `s` and `t`**: every word of its footprint in `m'` was in its footprint in
    `m`, in `s`'s or `t`'s footprint in `m`, or lies at or above `NEXT` in `m`. -/
def PairGrows (env : Env) (m m' : MachineState) (a s t : Word) : Prop :=
  ∀ x : Word, FFoot m' a x → FFoot m a x ∨ InFoot m s x ∨ InFoot m t x ∨ (env.next m).toNat ≤ x.toNat

/-- **One vector of the `Flushes` after `pair`, its footprint**: an element's footprint is the footprint the element
    had at entry, or the pushed one's. -/
theorem elems_sub {m m' : MachineState} {a v src : Word}
    (hV : VecT env m' v 24) (hnx' : (env.next m').toNat ≤ env.heapEnd.toNat)
    (hn : (env.next m).toNat ≤ (env.next m').toNat) (hlen : (vecLen m' v).toNat = (vecLen m v).toNat + 1)
    (hP : PushedT m m' v src) (hold : ElemsHeldT env m a v)
    (hsrc : HeldT env m a src) (hf : ∀ s, HeldT env m a s → ∀ x, InFoot m s x → m'.getMem x = m.getMem x) :
    ∀ i, i < (vecLen m' v).toNat → ∀ x, InFoot m' (vecPtr m' v + BitVec.ofNat 64 (24 * i)) x →
      (i < (vecLen m v).toNat ∧ InFoot m (vecPtr m v + BitVec.ofNat 64 (24 * i)) x) ∨ InFoot m src x := by
  intro i hi x hx
  rw [hlen] at hi
  have hb := vecT_bufCap hV
  have hlc := (FormReprT.vecT_buf hV).2.1
  have hP' : 0x10000000 ≤ (vecPtr m' v).toNat ∧ (vecPtr m' v).toNat + (vecCap m' v).toNat * 24 ≤
      (env.next m').toNat ∧ (vecPtr m' v).toNat % 8 = 0 := by
    rcases hb with h0 | ⟨h1, h2, h3⟩
    · omega
    · exact ⟨h1, h2, h3⟩
  have he : (vecPtr m' v + BitVec.ofNat 64 (24 * i)).toNat = (vecPtr m' v).toNat + 24 * i :=
    toNat_add_ofNat (by have := (env.next m').isLt; omega)
  have hw : InWin env (vecPtr m' v + BitVec.ofNat 64 (24 * i)) 24 := .inl ⟨by omega, by rw [he]; omega⟩
  have hal : (vecPtr m' v + BitVec.ofNat 64 (24 * i)).toNat % 8 = 0 := by rw [he]; omega
  by_cases hil : i < (vecLen m v).toNat
  · have hs := hold i hil
    have hE := hP.1
    have w : ∀ c, c < 3 → m'.getMem (vecPtr m' v + BitVec.ofNat 64 (24 * i) + BitVec.ofNat 64 (8 * c)) =
        m.getMem (vecPtr m v + BitVec.ofNat 64 (24 * i) + BitVec.ofNat 64 (8 * c)) := fun c hc => by
      rw [← add_split, ← add_split, show 24 * i + 8 * c = 8 * (3 * i + c) by omega]
      exact hE _ (by omega)
    obtain ⟨-, hsub⟩ := VecFormT.move' hs.1 hn hw hal (by simpa using w 0 (by omega)) (w 1 (by omega))
      (w 2 (by omega)) (hf _ hs)
    exact .inl ⟨hil, hsub x hx⟩
  · have hi' : i = (vecLen m v).toNat := by omega
    subst hi'
    have w : ∀ c, c < 3 → m'.getMem (vecPtr m' v + BitVec.ofNat 64 (24 * (vecLen m v).toNat) +
        BitVec.ofNat 64 (8 * c)) = m.getMem (src + BitVec.ofNat 64 (8 * c)) := fun c hc => by
      rw [← add_split]; exact hP.2 c hc
    obtain ⟨-, hsub⟩ := VecFormT.move' hsrc.1 hn hw hal (by simpa using w 0 (by omega))
      (by simpa using w 1 (by omega)) (by simpa using w 2 (by omega)) (hf _ hsrc)
    exact .inr (hsub x hx)

/-- **`pair` grows a `Flushes` of `Form`s by its two pushed `Vec<Form>`s**, held at entry. -/
theorem grows {m m' : MachineState} {top sp : Word} {regs : Reg → Word} (hpre : PairT.PreT env regs m)
    (h2 : regs .x2 = top) (hlim : env.stackLimit.toNat ≤ top.toNat) (hnx : (env.next m).toNat ≤ env.heapEnd.toNat)
    (hfr : env.Frame top (OutT regs m) m m') (hF : FlushesFormT env m (regs .x10))
    (hpush : HeldT env m (regs .x10) (regs .x11)) (hpull : HeldT env m (regs .x10) (regs .x12))
    (hpost : PostM env regs m sp m') : PairGrows env m m' (regs .x10) (regs .x11) (regs .x12) := by
  obtain ⟨⟨hV1, hV2, -, -⟩, hl1, hl2, hP1, hP2, hK1, hK2⟩ := hpost
  have hf := fun s (hs : HeldT env m (regs .x10) s) => foot_kept hpre h2 hlim hnx hfr hs
  have S1 := elems_sub hV1 hfr.2.1 hfr.1 hl1 hP1 hF.2.2.2.1 hpush hf
  have S2 := elems_sub hV2 hfr.2.1 hfr.1 hl2 hP2 hF.2.2.2.2 hpull hf
  intro x hx
  rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨i, hi, hx⟩ | ⟨i, hi, hx⟩
  · rcases hK1 with ⟨hp, hc⟩ | hk
    · unfold lo at h1; unfold hi at h2; rw [hp] at h1; rw [hp, hc] at h2; exact .inl (.inl ⟨h1, h2⟩)
    · exact .inr (.inr (.inr (Nat.le_trans hk h1)))
  · rcases hK2 with ⟨hp, hc⟩ | hk
    · unfold lo at h1; unfold hi at h2; rw [hp] at h1; rw [hp, hc] at h2; exact .inl (.inr (.inl ⟨h1, h2⟩))
    · exact .inr (.inr (.inr (Nat.le_trans hk h1)))
  · rcases S1 i hi x hx with ⟨hi', hx'⟩ | hx'
    · exact .inl (.inr (.inr (.inl ⟨i, hi', hx'⟩)))
    · exact .inr (.inl hx')
  · rcases S2 i hi x hx with ⟨hi', hx'⟩ | hx'
    · exact .inl (.inr (.inr (.inr ⟨i, hi', hx'⟩)))
    · exact .inr (.inr (.inl hx'))

/-- The postcondition: `PairFormT.PostT`, and `self` grown by `push` and `pull`. -/
def PostF (env : Env) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  PairFormT.PostT env regs m r' m' ∧ PairGrows env m m' (regs .x10) (regs .x11) (regs .x12)

/-- **`Flushes::pair` over a `Flushes` of `Form`s, with where its result lies**, or the guest's abort. -/
def SpecF (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (PairFormT.PreT env) (PostF env) OutT AbortStop

/-- **`pair`'s contract over a `Flushes` of `Form`s gives it.** -/
theorem SpecF.of_pairFormT {p : Lprog (Op Reg) Reg} {i need : Nat} (h : PairFormT.SpecT env p i need) :
    SpecF env p i need :=
  Isa.TContract.mono h (fun _ _ _ _ h => h)
    (fun _ top regs m _ _ ⟨⟨he, hs, _, hn, hP, _⟩, _⟩ ⟨⟨ha, hfr, hst, hpost, hF⟩, hc⟩ =>
      ⟨⟨ha, hfr, hst, ⟨hpost, hF⟩, grows hP.1 he.2 (by omega) hn hfr hP.2.1 hP.2.2.1 hP.2.2.2 hpost⟩, hc⟩)
    fun _ _ _ _ _ _ _ h => h

end Rv64mc.Proof.Layout.PairFootT

/-- info: 'Rv64mc.Proof.Layout.PairFootT.SpecF.of_pairFormT' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Rv64mc.Proof.Layout.PairFootT.SpecF.of_pairFormT
