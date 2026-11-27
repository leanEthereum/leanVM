/-
  Rv64mc.Proof.Layout.FlushesBuildT

  What a `flushes_*` builder keeps of the `Flushes` it builds in its frame, across its parts. `FInv env m a N M`: the
  `Flushes` at `a` is a `Flushes` of `Form`s in `M` whose whole footprint lies in `[NEXT at entry, N)`, with `N` at most
  `NEXT` in `M`. It holds from `Flushes::default()` (`FInv.init`); a `Flushes` step that grows it only by fresh memory
  (`PairFootT.Grows`) moves `N` up to `NEXT` after the step (`FInv.step`), as does one grown only by memory allocated
  since the builder's entry (`FInv.step'`, which `grows_entry` derives from `Grows`); any other call or store that keeps
  the `Flushes`' 48 bytes and writes nothing in `[NEXT at entry, N)` keeps it (`FInv.keep`). A step's writes into the
  vectors' spare slots lie in that range (`FInv.slot`), so they are fresh for the builder; the final copy to `sret`
  gives the builder's postcondition (`FInv.move_out`), what `tables` needs.

  ## Main definitions

  * `FInv`

  ## Main results

  * `FInv.init`, `FInv.keep`, `FInv.step`, `FInv.step'`, `grows_entry`, `FInv.slot`, `FInv.flushesT`,
    `FInv.move_out`, `form_keep`,
    `memOk_of_agree`
-/

import Rv64mc.Proof.Layout.FlushesDefaultT
import Rv64mc.Proof.Runtime.SavedT

namespace Rv64mc.Proof.Layout.FlushesBuildT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)
open Rv64mc.Proof.Layout.FormReprT (FormT)
open Rv64mc.Proof.Layout.PlacementNextT (StackObj)
open Rv64mc.Proof.Layout.PairFormT (lo hi FlushesFormT)
open Rv64mc.Proof.Layout.FlushesMoveT (FFoot)
open Rv64mc.Proof.Layout.StateDerivedT (fkeep)

variable {env : Env}

/-- **The `Flushes` at `a` while a builder runs**: a `Flushes` of `Form`s whose footprint lies at or above `NEXT` at
    the entry `m` and below `N`, `N` at most `NEXT` in `M`. -/
def FInv (env : Env) (m : MachineState) (a : Word) (N : Nat) (M : MachineState) : Prop :=
  FlushesFormT env M a ∧ (∀ x : Word, FFoot M a x → (env.next m).toNat ≤ x.toNat ∧ x.toNat < N) ∧
    (env.next m).toNat ≤ N ∧ N ≤ (env.next M).toNat

/-- **`Flushes::default()`**: the header's capacities and lengths `0`. -/
theorem FInv.init {m M : MachineState} {a : Word} (hw : InWin env a 48) (h8 : a.toNat % 8 = 0)
    (h0 : M.getMem a = 0#64) (h16 : M.getMem (a + 16#64) = 0#64) (h24 : M.getMem (a + 24#64) = 0#64)
    (h40 : M.getMem (a + 40#64) = 0#64) (hn : (env.next m).toNat ≤ (env.next M).toNat) :
    FInv env m a (env.next M).toNat M := by
  obtain ⟨hF, h0'⟩ := FlushesDefaultT.default hw h8 h0 h16 h24 h40
  exact ⟨hF, fun x hx => absurd hx (h0' x), hn, Nat.le_refl _⟩

/-- **Kept** by a memory agreeing on the 48 bytes and on `[NEXT at entry, N)`, `NEXT` no lower. -/
theorem FInv.keep {m M M' : MachineState} {a : Word} {N : Nat} (h : FInv env m a N M) (hw : InWin env a 48)
    (hal : a.toNat % 8 = 0) (hn : (env.next M).toNat ≤ (env.next M').toNat)
    (hs : ∀ b : Word, a.toNat ≤ b.toNat → b.toNat < a.toNat + 48 → M'.getMem b = M.getMem b)
    (hk : ∀ x : Word, (env.next m).toNat ≤ x.toNat → x.toNat < N → M'.getMem x = M.getMem x) :
    FInv env m a N M' := by
  obtain ⟨hF, hb, h1, h2⟩ := h
  have hlt : a.toNat + 48 < 2 ^ 64 := by have := env.heapEnd.isLt; unfold InWin at hw; omega
  obtain ⟨w0, w8, w16, w24, w32, w40⟩ := StateDerivedT.kept48 hlt hs
  obtain ⟨hF', hsub, -⟩ := FlushesMoveT.move hF hn hw hal w0 w8 w16 w24 w32 w40
    fun x hx => (hk x (hb x hx).1 (hb x hx).2)
  exact ⟨hF', fun x hx => hb x (hsub x hx), h1, by omega⟩

/-- **A `Flushes` step**: grown only by fresh memory, the bound moves up to `NEXT` after it. -/
theorem FInv.step {m M M' : MachineState} {a : Word} {N : Nat} (h : FInv env m a N M) (hF : FlushesFormT env M' a)
    (hg : PairFootT.Grows env M M' a) (hn : (env.next M).toNat ≤ (env.next M').toNat) :
    FInv env m a (env.next M').toNat M' := by
  obtain ⟨-, hb, h1, h2⟩ := h
  refine ⟨hF, fun x hx => ⟨?_, FlushesMoveT.FFoot.lt hF hx⟩, by omega, Nat.le_refl _⟩
  rcases hg x hx with h | h
  · exact (hb x h).1
  · omega

/-- **A `Flushes` step grown only by memory allocated since the builder's entry `m`**: the bound moves up to `NEXT`
    after it. Weaker than `FInv.step`'s `Grows`, which is relative to the step's own entry. -/
theorem FInv.step' {m M M' : MachineState} {a : Word} {N : Nat} (h : FInv env m a N M) (hF : FlushesFormT env M' a)
    (hg : ∀ x, FFoot M' a x → FFoot M a x ∨ (env.next m).toNat ≤ x.toNat)
    (hn : (env.next M).toNat ≤ (env.next M').toNat) :
    FInv env m a (env.next M').toNat M' := by
  obtain ⟨-, hb, h1, h2⟩ := h
  refine ⟨hF, fun x hx => ⟨?_, FlushesMoveT.FFoot.lt hF hx⟩, by omega, Nat.le_refl _⟩
  rcases hg x hx with h | h
  · exact (hb x h).1
  · exact h

/-- `Grows` relative to a step's entry gives `FInv.step'`'s hypothesis relative to the builder's. -/
theorem grows_entry {m M M' : MachineState} {a : Word} {N : Nat} (h : FInv env m a N M)
    (hg : PairFootT.Grows env M M' a) : ∀ x, FFoot M' a x → FFoot M a x ∨ (env.next m).toNat ≤ x.toNat :=
  fun x hx => (hg x hx).imp id fun h' => by have := h.2.2.1; have := h.2.2.2; omega

/-- **A spare slot of either vector** lies in `[NEXT at entry, N)`. -/
theorem FInv.slot {m M : MachineState} {a b : Word} {N : Nat} (h : FInv env m a N M)
    (hb : PairT.SlotOut M a b ∨ PairT.SlotOut M (a + 24#64) b) :
    (env.next m).toNat ≤ b.toNat ∧ b.toNat < N := by
  refine h.2.1 b ?_
  rcases hb with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact .inl ⟨by unfold lo; rw [vecPtr_eq]; omega, by unfold hi; rw [vecPtr_eq, vecCap_eq]; omega⟩
  · exact .inr (.inl ⟨by unfold lo; rw [vecPtr_eq]; omega, by unfold hi; rw [vecPtr_eq, vecCap_eq]; omega⟩)

/-- **A `Flushes` step's precondition** on `self`. -/
theorem FInv.flushesT {m M : MachineState} {a sp : Word} {N : Nat} (h : FInv env m a N M) (hs : StackObj sp a 48) :
    PairT.FlushesT env M sp a :=
  ⟨h.1.1, h.1.2.1, hs, h.1.2.2.1⟩

/-- **The builder's result**: the 48 bytes copied to `d`, a `Flushes` of `Form`s whose footprint lies at or above
    `NEXT` at the entry. -/
theorem FInv.move_out {m M M' : MachineState} {a d : Word} {N : Nat} (h : FInv env m a N M)
    (hn : (env.next M).toNat ≤ (env.next M').toNat) (hw : InWin env d 48) (hal : d.toNat % 8 = 0)
    (h0 : M'.getMem d = M.getMem a) (h8 : M'.getMem (d + 8#64) = M.getMem (a + 8#64))
    (h16 : M'.getMem (d + 16#64) = M.getMem (a + 16#64)) (h24 : M'.getMem (d + 24#64) = M.getMem (a + 24#64))
    (h32 : M'.getMem (d + 32#64) = M.getMem (a + 32#64)) (h40 : M'.getMem (d + 40#64) = M.getMem (a + 40#64))
    (hk : ∀ x : Word, (env.next m).toNat ≤ x.toNat → x.toNat < N → M'.getMem x = M.getMem x) :
    FlushesFormT env M' d ∧ ∀ x, FFoot M' d x → (env.next m).toNat ≤ x.toNat := by
  obtain ⟨hF, hb, -, -⟩ := h
  obtain ⟨hF', hsub, -⟩ := FlushesMoveT.move hF hn hw hal h0 h8 h16 h24 h32 h40
    fun x hx => (hk x (hb x hx).1 (hb x hx).2)
  exact ⟨hF', fun x hx => (hb x (hsub x hx)).1⟩

/-- **A `Form` kept by a call** that writes only at or above the stack limit and keeps the `Form`'s header. -/
theorem form_keep {M M' : MachineState} {t a : Word} {out : Word → Prop} (hF : env.Frame t out M M')
    (hf : FormT env M a) (hh : ∀ x : Word, a.toNat ≤ x.toNat → x.toNat < a.toNat + 24 → M'.getMem x = M.getMem x)
    (ho : ∀ x : Word, out x → env.stackLimit.toNat ≤ x.toNat) : FormT env M' a := by
  have hlay := env.layout
  have hx := hF.2.1
  have hn := hF.1
  have hb := hf.foot
  refine FormReprT.FormT.keep hf hF.1 hh fun x l1 l2 => ?_
  have hxn : x.toNat < (env.next M).toNat := by rcases hb with h | ⟨-, h, -⟩ <;> omega
  exact fkeep (x := x) hF (.inl (by omega)) (.inl hxn) (fun e => by rw [e] at hxn; omega)
    fun h => by have := ho x h; omega

/-- **`MemOk` across stores** that change only words allocated since the entry, below `NEXT`, and words of the frame
    below the slots (`[top - F, top - K)`), `NEXT` and the code kept. -/
theorem memOk_of_agree {top : Word} {cs vs : List Word} {m M M' : MachineState} {F K : Nat}
    (hM : Runtime.SavedT.MemOk env top Tactic.F cs vs m M) (hs : Runtime.SavedT.SlotsIn K cs)
    (hlim : env.stackLimit.toNat + F ≤ top.toNat) (hKF : K ≤ F) (hn : env.next M' = env.next M)
    (hc : M'.code = M.code)
    (hk : ∀ x : Word, ¬ (((env.next m).toNat ≤ x.toNat ∧ x.toNat < (env.next M).toNat) ∨
      (top.toNat - F ≤ x.toNat ∧ x.toNat < top.toNat - K)) → M'.getMem x = M.getMem x) :
    Runtime.SavedT.MemOk env top Tactic.F cs vs m M' := by
  have hlay := env.layout
  obtain ⟨hF, hc0, hst, hsv⟩ := hM
  have hx := hF.2.1
  have hn0 := hF.1
  refine ⟨⟨by rw [hn]; exact hn0, by rw [hn]; exact hx, fun a ha => ?_⟩, hc.trans hc0, ?_, ?_⟩
  · rw [hk a fun h => ha (by
      rcases h with h | h
      · exact .inr (.inl (by rw [hn]; exact h))
      · exact .inl ⟨by omega, by omega⟩)]
    exact hF.2.2 a fun hw => ha (by
      rcases hw with hw | hw | hw | hw
      · exact .inl hw
      · exact .inr (.inl (by rw [hn]; exact hw))
      · exact .inr (.inr (.inl hw))
      · exact hw.elim)
  · exact env.static_frame M M' (fun a h1 h2 => hk a fun h => by rcases h with h | h <;> omega) hst
  · exact hsv.keep (by omega) (fun a h1 h2 => hk a fun h => by rcases h with h | h <;> omega) hs

end Rv64mc.Proof.Layout.FlushesBuildT
