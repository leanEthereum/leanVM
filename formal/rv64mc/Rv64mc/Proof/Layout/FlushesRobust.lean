/-
  Rv64mc.Proof.Layout.FlushesRobust

  A `Flushes`' value that survives writes below `NEXT` (`FR`). `PairW.FlushesIn` states the value through regions
  `[lo, hi)` below `NEXT` with no lower bound, so a later write below `NEXT` (as `tables`' copies into the buffer it
  allocated before its builders ran) may break it, and no lemma over `FlushesIn` alone keeps it there. `FR env S N M a
  fl` says instead: the 48 bytes at `a` copied to any `d` of any memory agreeing with `M` on `S` below `N`, with
  `NEXT` at least `N`, hold `fl`. It is kept and moved by agreement on `S` below `N` alone (`FR.move`, `FR.keep`) and
  gives `FlushesIn` back (`FR.get`). A value held as `FlushesInBuild.FlIn env N` is `FR` on `[0, N)` (`FR.ofFlIn`).

  The builders' functional contracts end in `FlushesIn`; the robust form a caller like `tables` needs is their
  postcondition with `FR` on `[NEXT at entry, NEXT at exit)` (`PostR`, `SpecR`).

  ## Main definitions

  * `Words6`, `FR`, `Above`, `PostR`, `SpecR`

  ## Main results

  * `Words6.refl`, `Words6.trans`, `Words6.of_kept`, `FR.move`, `FR.keep`, `FR.get`, `FR.mono`, `FR.ofFlIn`
-/

import Rv64mc.Proof.Layout.FlushesInBuild

namespace Rv64mc.Proof.Layout.FlushesRobust

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.VecReprT (VecT)
open Rv64mc.Proof.Layout.FormReprT (vecT_lt)
open Rv64mc.Proof.Layout.PairW (FlushesIn)
open Rv64mc.Proof.Layout.StateDerivedT (kept48)
open Rv64mc.Proof.Layout.FlushesInBuild (FlIn flushesIn_move)
open LeanVM.Protocol.Verifier (Flushes)

variable {env : Env}

/-- The six words of `M2` from `d` are those of `M` from `a`. -/
def Words6 (M2 : MachineState) (d : Word) (M : MachineState) (a : Word) : Prop :=
  M2.getMem d = M.getMem a ∧ M2.getMem (d + 8#64) = M.getMem (a + 8#64) ∧
    M2.getMem (d + 16#64) = M.getMem (a + 16#64) ∧ M2.getMem (d + 24#64) = M.getMem (a + 24#64) ∧
    M2.getMem (d + 32#64) = M.getMem (a + 32#64) ∧ M2.getMem (d + 40#64) = M.getMem (a + 40#64)

theorem Words6.refl (M : MachineState) (a : Word) : Words6 M a M a :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem Words6.trans {M1 M2 M3 : MachineState} {a b c : Word} (h1 : Words6 M1 a M2 b) (h2 : Words6 M2 b M3 c) :
    Words6 M1 a M3 c :=
  ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.1.trans h2.2.2.1, h1.2.2.2.1.trans h2.2.2.2.1,
    h1.2.2.2.2.1.trans h2.2.2.2.2.1, h1.2.2.2.2.2.trans h2.2.2.2.2.2⟩

/-- The six words of a memory agreeing on the 48 bytes. -/
theorem Words6.of_kept {M M' : MachineState} {a : Word} (hlt : a.toNat + 48 < 2 ^ 64)
    (hs : ∀ b : Word, a.toNat ≤ b.toNat → b.toNat < a.toNat + 48 → M'.getMem b = M.getMem b) : Words6 M' a M a :=
  kept48 hlt hs

/-- **The `Flushes` at `a` holds `fl`, robustly on `S` below `N`**: its 48 bytes copied to any `d` of a memory
    agreeing with `M` on `S` below `N`, whose `NEXT` is at least `N`, hold `fl`. -/
def FR (env : Env) (S : Word → Prop) (N : Nat) (M : MachineState) (a : Word) (fl : Flushes) : Prop :=
  ∀ (M2 : MachineState) (d : Word), (∀ x : Word, S x → x.toNat < N → M2.getMem x = M.getMem x) →
    Words6 M2 d M a → N ≤ (env.next M2).toNat → FlushesIn env M2 d fl

/-- **Moved** to `d` of `M'`: agreeing with `M` on `S` below `N`, its six words from `d` those of `M` from `a`. -/
theorem FR.move {S : Word → Prop} {N : Nat} {M M' : MachineState} {a d : Word} {fl : Flushes}
    (h : FR env S N M a fl) (hk : ∀ x : Word, S x → x.toNat < N → M'.getMem x = M.getMem x)
    (hw : Words6 M' d M a) : FR env S N M' d fl := fun M2 d' hS hw' hN =>
  h M2 d' (fun x hs hx => (hS x hs hx).trans (hk x hs hx)) (hw'.trans hw) hN

/-- **Kept** by a memory agreeing on `S` below `N` and on the 48 bytes. -/
theorem FR.keep {S : Word → Prop} {N : Nat} {M M' : MachineState} {a : Word} {fl : Flushes}
    (h : FR env S N M a fl) (hk : ∀ x : Word, S x → x.toNat < N → M'.getMem x = M.getMem x)
    (hlt : a.toNat + 48 < 2 ^ 64)
    (hs : ∀ b : Word, a.toNat ≤ b.toNat → b.toNat < a.toNat + 48 → M'.getMem b = M.getMem b) :
    FR env S N M' a fl :=
  h.move hk (Words6.of_kept hlt hs)

/-- **The value**, where `NEXT` is at least `N`. -/
theorem FR.get {S : Word → Prop} {N : Nat} {M : MachineState} {a : Word} {fl : Flushes} (h : FR env S N M a fl)
    (hN : N ≤ (env.next M).toNat) : FlushesIn env M a fl :=
  h M a (fun _ _ _ => rfl) (Words6.refl M a) hN

/-- **A smaller set**: robust on `S'` where `S'` covers `S` below `N`. -/
theorem FR.mono {S S' : Word → Prop} {N : Nat} {M : MachineState} {a : Word} {fl : Flushes} (h : FR env S N M a fl)
    (hS : ∀ x : Word, S x → x.toNat < N → S' x) : FR env S' N M a fl := fun M2 d hk hw hN =>
  h M2 d (fun x hs hx => hk x (hS x hs hx) hx) hw hN

/-- **A value held as of `NEXT = N`** (`FlIn`) is robust on `[0, N)`. -/
theorem FR.ofFlIn {N : Nat} {M : MachineState} {a : Word} {fl : Flushes} (h : FlIn env N M a fl) :
    FR env (fun x => x.toNat < N) N M a fl := by
  obtain ⟨M0, h0, v1, v2, hN0, k1, k2⟩ := h
  intro M2 d hS hw hN
  have hlt1 := vecT_lt v1
  have hlt2 := vecT_lt v2
  have e24 : (a + 24#64).toNat = a.toNat + 24 := toNat_add_ofNat (by omega)
  obtain ⟨w0, w8, w16, w24, w32, w40⟩ := Words6.of_kept (M := M0) (M' := M) (a := a) (by omega) k2
  exact flushesIn_move v1 v2 h0 (by omega) (fun x hx => (hS x (by omega) (by omega)).trans (k1 x (by omega)))
    (hw.1.trans w0) (hw.2.1.trans w8) (hw.2.2.1.trans w16) (hw.2.2.2.1.trans w24) (hw.2.2.2.2.1.trans w32)
    (hw.2.2.2.2.2.trans w40)

/-- The words at or above `NEXT` in `m`. -/
def Above (env : Env) (m : MachineState) (x : Word) : Prop := (env.next m).toNat ≤ x.toNat

/-- **A builder's robust postcondition**: `sret` holds `fl regs` robustly on `[NEXT at entry, NEXT at exit)`. -/
def PostR (env : Env) (fl : (Reg → Word) → Flushes) (regs : Reg → Word) (m : MachineState) (_r' : Reg → Word)
    (m' : MachineState) : Prop :=
  FR env (Above env m) (env.next m').toNat m' (regs .x10) (fl regs)

/-- **A builder's robust functional contract**: its functional postcondition `PostF` and `PostR`. -/
def SpecR (env : Env) (Pre : (Reg → Word) → MachineState → Prop)
    (PostF : (Reg → Word) → MachineState → (Reg → Word) → MachineState → Prop)
    (Out : (Reg → Word) → MachineState → Word → Prop) (fl : (Reg → Word) → Flushes) (p : Lprog (Op Reg) Reg)
    (i need : Nat) : Prop :=
  HoldsT env p i need Pre (fun regs m r' m' => PostF regs m r' m' ∧ PostR env fl regs m r' m') Out AbortStop

end Rv64mc.Proof.Layout.FlushesRobust
