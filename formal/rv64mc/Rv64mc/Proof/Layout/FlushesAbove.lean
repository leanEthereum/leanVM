/-
  Rv64mc.Proof.Layout.FlushesAbove

  A `Flushes`' value whose every region starts at or above a bound `N` (`FlushesAb`, `HeldAb`; `PairW.FlushesIn`
  and `PairW.HeldIn` with `N ≤ lo`), and the same for one `Form` (`FormAb`). A builder that allocates everything it
  returns after its entry gives its value at `N` = `NEXT` at the entry; with its outer buffers fresh too (the T
  post's `FFoot`), that value is robust on `[NEXT at entry, NEXT at exit)` (`FR.ofAb`), which is the builders'
  `FlushesRobust.SpecR` (`SpecR.of`).

  ## Main definitions

  * `HeldAb`, `FlushesAb`, `FormAb`, `FlAb`

  ## Main results

  * `HeldAb.toIn`, `FlushesAb.toIn`, `FlushesAb.mono`, `FlushesAb.transport`, `flushesAb_keep`, `flushesAb_move`,
    `flushesAb_default`, `FlAb.of`, `FlAb.keep`, `FlAb.get`, `FR.ofAb`, `SpecR.of`
-/

import Rv64mc.Proof.Layout.FlushesRobust
import Rv64mc.Proof.Layout.FlushesMoveT

namespace Rv64mc.Proof.Layout.FlushesAbove

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Spec.Layout
open Rv64mc.Proof.Runtime.VecReprT (VecT)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)
open Rv64mc.Proof.Layout.FormReprT (vecT_lt)
open Rv64mc.Proof.Layout.PairFormT (FlushesFormT lo hi)
open Rv64mc.Proof.Layout.FlushesMoveT (FFoot buf_lt)
open Rv64mc.Proof.Layout.FormInKeep (CoordsIn coordsIn_move)
open Rv64mc.Proof.Layout.PairW (BufOff HeldIn FlushesIn)
open Rv64mc.Proof.Layout.StateDerivedT (kept48 add_add)
open Rv64mc.Proof.Layout.FlushesInBuild (bufOff_move)
open Rv64mc.Proof.Layout.FlushesRobust (Words6 FR SpecR)
open LeanVM.Protocol.Verifier (Form Flushes)

variable {env : Env}

/-- **`PairW.HeldIn` with its region at or above `N`.** -/
def HeldAb (env : Env) (N : Nat) (m : MachineState) (a s : Word) (fs : List Form) : Prop :=
  ∃ lo hi : Word, N ≤ lo.toNat ∧ CoordsIn lo hi m s fs ∧ hi.toNat ≤ (env.next m).toNat ∧ BufOff m a lo hi ∧
    BufOff m (a + 24#64) lo hi

/-- **`PairW.FlushesIn` with every region at or above `N`.** -/
def FlushesAb (env : Env) (N : Nat) (m : MachineState) (a : Word) (fl : Flushes) : Prop :=
  (vecLen m a).toNat = fl.push.length ∧ (vecLen m (a + 24#64)).toNat = fl.pull.length ∧
    (∀ i (h : i < fl.push.length), HeldAb env N m a (vecPtr m a + BitVec.ofNat 64 (24 * i)) fl.push[i]) ∧
    (∀ i (h : i < fl.pull.length), HeldAb env N m a (vecPtr m (a + 24#64) + BitVec.ofNat 64 (24 * i)) fl.pull[i])

/-- **The `Form` at `b` holds `f`** in a region from at or above `N` up to `NEXT`. -/
def FormAb (env : Env) (N : Nat) (m : MachineState) (b : Word) (f : Form) : Prop :=
  ∃ lo : Word, N ≤ lo.toNat ∧ FormIn lo (env.next m) m b f

theorem HeldAb.toIn {N : Nat} {m : MachineState} {a s : Word} {fs : List Form} (h : HeldAb env N m a s fs) :
    HeldIn env m a s fs := by
  obtain ⟨lo, hi, -, h⟩ := h
  exact ⟨lo, hi, h⟩

theorem FlushesAb.toIn {N : Nat} {m : MachineState} {a : Word} {fl : Flushes} (h : FlushesAb env N m a fl) :
    FlushesIn env m a fl :=
  ⟨h.1, h.2.1, fun i hi => (h.2.2.1 i hi).toIn, fun i hi => (h.2.2.2 i hi).toIn⟩

theorem HeldAb.mono {N N' : Nat} {m : MachineState} {a s : Word} {fs : List Form} (h : HeldAb env N m a s fs)
    (hN : N' ≤ N) : HeldAb env N' m a s fs := by
  obtain ⟨lo, hi, hl, h⟩ := h
  exact ⟨lo, hi, by omega, h⟩

theorem FlushesAb.mono {N N' : Nat} {m : MachineState} {a : Word} {fl : Flushes} (h : FlushesAb env N m a fl)
    (hN : N' ≤ N) : FlushesAb env N' m a fl :=
  ⟨h.1, h.2.1, fun i hi => (h.2.2.1 i hi).mono hN, fun i hi => (h.2.2.2 i hi).mono hN⟩

/-- **A held vector carried**: a `HeldIn` region and its two `BufOff`s at `(lo, hi)` carried keep the bound. -/
theorem HeldAb.of {N : Nat} {m : MachineState} {a s lo hi : Word} {fs : List Form} (hl : N ≤ lo.toNat)
    (hc : CoordsIn lo hi m s fs) (hh : hi.toNat ≤ (env.next m).toNat) (hA : BufOff m a lo hi)
    (hB : BufOff m (a + 24#64) lo hi) : HeldAb env N m a s fs :=
  ⟨lo, hi, hl, hc, hh, hA, hB⟩

/-- **A `Flushes`' value carried** to `d` of `M`: its six words copied, `M` agreeing with `m` on `[N, NEXT m)` and
    on both of its buffers, `NEXT` no lower. -/
theorem FlushesAb.transport {N : Nat} {m M : MachineState} {a d : Word} {fl : Flushes} (hV1 : VecT env m a 24)
    (hV2 : VecT env m (a + 24#64) 24) (h : FlushesAb env N m a fl) (hn : (env.next m).toNat ≤ (env.next M).toNat)
    (hk : ∀ x : Word, N ≤ x.toNat → x.toNat < (env.next m).toNat → M.getMem x = m.getMem x)
    (hb : ∀ x : Word, (lo m a ≤ x.toNat ∧ x.toNat < hi m a) ∨ (lo m (a + 24#64) ≤ x.toNat ∧
      x.toNat < hi m (a + 24#64)) → M.getMem x = m.getMem x)
    (hw : Words6 M d m a) : FlushesAb env N M d fl := by
  obtain ⟨w0, w8, w16, w24, w32, w40⟩ := hw
  have a8 : ∀ v : Word, v + 24#64 + 8#64 = v + 32#64 := fun v => add_add rfl
  have a16 : ∀ v : Word, v + 24#64 + 16#64 = v + 40#64 := fun v => add_add rfl
  have ep1 : vecPtr M d = vecPtr m a := by rw [vecPtr_eq, vecPtr_eq, w8]
  have el1 : vecLen M d = vecLen m a := by rw [vecLen_eq, vecLen_eq, w16]
  have ep2 : vecPtr M (d + 24#64) = vecPtr m (a + 24#64) := by rw [vecPtr_eq, vecPtr_eq, a8, a8, w32]
  have el2 : vecLen M (d + 24#64) = vecLen m (a + 24#64) := by rw [vecLen_eq, vecLen_eq, a16, a16, w40]
  have held : ∀ (v : Word) (i : Nat) (fs : List Form), VecT env m v 24 → i < (vecLen m v).toNat →
      (∀ x : Word, lo m v ≤ x.toNat → x.toNat < hi m v → M.getMem x = m.getMem x) →
      HeldAb env N m a (vecPtr m v + BitVec.ofNat 64 (24 * i)) fs →
      HeldAb env N M d (vecPtr m v + BitVec.ofNat 64 (24 * i)) fs := by
    intro v i fs hV hix hbv hH
    obtain ⟨lo', hi', hl, hc, hh, hA, hB⟩ := hH
    obtain ⟨eb, hb'⟩ := FromElemVecFormT.buf_word hV hix
    have hlc : (vecLen m v).toNat ≤ (vecCap m v).toNat := hV.2.2
    refine ⟨lo', hi', hl, coordsIn_move hc (fun j hj => hbv _ ?_ ?_) fun x l1 l2 => hk x (by omega) (by omega),
      by omega, bufOff_move hA w0 w8, bufOff_move hB w24 (by rw [a8, a8]; exact w32)⟩
    · have : 24 * i + 24 ≤ 24 * (vecLen m v).toNat := by omega
      unfold PairFormT.lo; rw [toNat_add_ofNat (by omega), eb]; omega
    · have : 24 * i + 24 ≤ 24 * (vecLen m v).toNat := by omega
      have : 24 * (vecLen m v).toNat ≤ 24 * (vecCap m v).toNat := Nat.mul_le_mul_left 24 hlc
      unfold PairFormT.hi; rw [toNat_add_ofNat (by omega), eb]; omega
  obtain ⟨f1, f2, f3, f4⟩ := h
  refine ⟨by rw [el1]; exact f1, by rw [el2]; exact f2, fun i hi => ?_, fun i hi => ?_⟩
  · rw [ep1]; exact held a i _ hV1 (by omega) (fun x l1 l2 => hb x (.inl ⟨l1, l2⟩)) (f3 i hi)
  · rw [ep2]; exact held (a + 24#64) i _ hV2 (by omega) (fun x l1 l2 => hb x (.inr ⟨l1, l2⟩)) (f4 i hi)

/-- **A `Flushes`' value kept** by a memory agreeing below `NEXT` and on its 48 bytes, `NEXT` no lower. -/
theorem flushesAb_keep {N : Nat} {m M : MachineState} {a : Word} {fl : Flushes} (hV1 : VecT env m a 24)
    (hV2 : VecT env m (a + 24#64) 24) (h : FlushesAb env N m a fl) (hn : (env.next m).toNat ≤ (env.next M).toNat)
    (hk : ∀ x : Word, x.toNat < (env.next m).toNat → M.getMem x = m.getMem x)
    (hs : ∀ b : Word, a.toNat ≤ b.toNat → b.toNat < a.toNat + 48 → M.getMem b = m.getMem b) :
    FlushesAb env N M a fl :=
  h.transport hV1 hV2 hn (fun x _ hx => hk x hx)
    (fun x hx => hk x (by rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [exact buf_lt hV1 h1 h2; exact buf_lt hV2 h1 h2]))
    (kept48 (by
      have := vecT_lt hV2; have := vecT_lt hV1
      have e : (a + 24#64).toNat = a.toNat + 24 := toNat_add_ofNat (by omega)
      omega) hs)

/-- **A `Flushes`' value moved**: its 48 bytes copied from `a` in `m` to `d` in `M`, the memory below `NEXT` in `m`
    kept, `NEXT` no lower. -/
theorem flushesAb_move {N : Nat} {m M : MachineState} {a d : Word} {fl : Flushes} (hV1 : VecT env m a 24)
    (hV2 : VecT env m (a + 24#64) 24) (h : FlushesAb env N m a fl) (hn : (env.next m).toNat ≤ (env.next M).toNat)
    (hk : ∀ x : Word, x.toNat < (env.next m).toNat → M.getMem x = m.getMem x) (hw : Words6 M d m a) :
    FlushesAb env N M d fl :=
  h.transport hV1 hV2 hn (fun x _ hx => hk x hx)
    (fun x hx => hk x (by rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [exact buf_lt hV1 h1 h2; exact buf_lt hV2 h1 h2]))
    hw

/-- **`Flushes::default()` holds `{}`** at any bound: both lengths `0`. -/
theorem flushesAb_default {N : Nat} {M : MachineState} {a : Word} (h16 : M.getMem (a + 16#64) = 0#64)
    (h40 : M.getMem (a + 40#64) = 0#64) : FlushesAb env N M a {} := by
  have a16 : a + 24#64 + 16#64 = a + 40#64 := add_add rfl
  refine ⟨by rw [vecLen_eq, h16]; rfl, by rw [vecLen_eq, a16, h40]; rfl, fun i hi => ?_, fun i hi => ?_⟩ <;>
    simp at hi

/-- **`FlushesInBuild.FlIn` at a bound**: the `Flushes` at `a` held `fl` at `N0` in a memory whose `NEXT` was `N`,
    with which `M` agrees below `N` and on the 48 bytes. -/
def FlAb (env : Env) (N0 N : Nat) (M : MachineState) (a : Word) (fl : Flushes) : Prop :=
  ∃ M0 : MachineState, FlushesAb env N0 M0 a fl ∧ VecT env M0 a 24 ∧ VecT env M0 (a + 24#64) 24 ∧
    (env.next M0).toNat = N ∧ (∀ x : Word, x.toNat < N → M.getMem x = M0.getMem x) ∧
    ∀ b : Word, a.toNat ≤ b.toNat → b.toNat < a.toNat + 48 → M.getMem b = M0.getMem b

theorem FlAb.of {N0 : Nat} {M : MachineState} {a : Word} {fl : Flushes} (h : FlushesAb env N0 M a fl)
    (hV1 : VecT env M a 24) (hV2 : VecT env M (a + 24#64) 24) : FlAb env N0 (env.next M).toNat M a fl :=
  ⟨M, h, hV1, hV2, rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem FlAb.keep {M M' : MachineState} {a : Word} {N0 N : Nat} {fl : Flushes} (h : FlAb env N0 N M a fl)
    (hk : ∀ x : Word, x.toNat < N → M'.getMem x = M.getMem x)
    (hs : ∀ b : Word, a.toNat ≤ b.toNat → b.toNat < a.toNat + 48 → M'.getMem b = M.getMem b) :
    FlAb env N0 N M' a fl := by
  obtain ⟨M0, h0, v1, v2, hN, k1, k2⟩ := h
  exact ⟨M0, h0, v1, v2, hN, fun x hx => (hk x hx).trans (k1 x hx),
    fun b l1 l2 => (hs b l1 l2).trans (k2 b l1 l2)⟩

theorem FlAb.get {M : MachineState} {a : Word} {N0 N : Nat} {fl : Flushes} (h : FlAb env N0 N M a fl)
    (hN : N ≤ (env.next M).toNat) : FlushesAb env N0 M a fl := by
  obtain ⟨M0, h0, v1, v2, rfl, k1, k2⟩ := h
  exact flushesAb_keep v1 v2 h0 hN k1 k2

/-- **`FlAb` forgets its bound.** -/
theorem FlAb.toIn {M : MachineState} {a : Word} {N0 N : Nat} {fl : Flushes} (h : FlAb env N0 N M a fl) :
    FlushesInBuild.FlIn env N M a fl := by
  obtain ⟨M0, h0, h⟩ := h
  exact ⟨M0, h0.toIn, h⟩

/-- **A value at `N` whose outer buffers lie at or above `N` is robust on `[N, NEXT)`.** -/
theorem FR.ofAb {N : Nat} {m : MachineState} {a : Word} {fl : Flushes} (h : FlushesAb env N m a fl)
    (hT : FlushesFormT env m a) (hI : ∀ x, FFoot m a x → N ≤ x.toNat) :
    FR env (fun x => N ≤ x.toNat) (env.next m).toNat m a fl := by
  intro M2 d hS hw hN
  have hV1 := hT.1
  have hV2 := hT.2.1
  refine (h.transport hV1 hV2 hN (fun x l1 l2 => hS x l1 l2) (fun x hx => hS x (hI x ?_) ?_) hw).toIn
  · rcases hx with hx | hx
    · exact .inl hx
    · exact .inr (.inl hx)
  · rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact buf_lt hV1 h1 h2
    · exact buf_lt hV2 h1 h2

/-- **A builder's robust contract** from its functional one with its value at `NEXT` at the entry, its post giving
    the T post's `Flushes` of `Form`s at `sret` with its footprint at or above `NEXT` at the entry. -/
theorem SpecR.of {Pre : (Reg → Word) → MachineState → Prop}
    {PostF : (Reg → Word) → MachineState → (Reg → Word) → MachineState → Prop}
    {Out : (Reg → Word) → MachineState → Word → Prop} {fl : (Reg → Word) → Flushes} {p : Lprog (Op Reg) Reg}
    {i need : Nat}
    (hT : ∀ regs m r' m', PostF regs m r' m' →
      FlushesFormT env m' (regs .x10) ∧ ∀ x, FFoot m' (regs .x10) x → (env.next m).toNat ≤ x.toNat)
    (h : HoldsT env p i need Pre
      (fun regs m r' m' => PostF regs m r' m' ∧ FlushesAb env (env.next m).toNat m' (regs .x10) (fl regs)) Out
      AbortStop) :
    SpecR env Pre PostF Out fl p i need :=
  Isa.TContract.mono h (fun _ _ _ _ h => h)
    (fun _ _ regs m r' m' _ ⟨⟨ha, hfr, hst, hP, hA⟩, hc⟩ =>
      ⟨⟨ha, hfr, hst, hP, FR.ofAb hA (hT regs m r' m' hP).1 (hT regs m r' m' hP).2⟩, hc⟩)
    fun _ _ _ _ _ _ _ h => h

end Rv64mc.Proof.Layout.FlushesAbove
