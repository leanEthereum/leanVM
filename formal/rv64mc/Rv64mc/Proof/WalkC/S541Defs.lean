/-
  Rv64mc.Proof.WalkC.S541Defs

  The join at label 541 (pc 1082) between `walk`'s combined parts `S6E` and `S7E`, with the separation `S7` needs
  of the column claims' spare capacity `[q + 48 l, q + 48 c)` (capacity `c` at `sp + 0x3c8`, pointer `q` at
  `sp + 0x3d0`, length `l` at `sp + 0x3d8`), into which `S7` stores the outputs' claim when the buffer has room.

  **What is kept.** `Keep7`: a memory agreeing with the state below `NEXT` outside a range, at and above `top`, and on
  the frame words `FrF` reads (`FrW`), `NEXT` no lower. Unlike `S5`'s `Keep5` it does not ask the transcript's words,
  which `verify_keccak` writes, so `Rob7` (`FrF` and the claims kept by every memory `Keep7` to the state outside the
  spare capacity) crosses `verify_keccak` (`Rob7.keep`). `I524E`'s `Keep5` form gives it (`rob7_of_keep5`: a memory
  `Keep7` to the state is `Keep5` to it once its `PW` words are reset, which the claims and `FrF` do not read).
  The transcript is kept by worker F's `trAt_keepE` (the buffer is at or above the walk entry's `NEXT`, `H5`).

  **The openings.** `OpApart`: each buffer of the openings at `slot` (the inputs' point, the slices, the outputs'
  point) empty or apart from a range; from F4's freshness (`verify_keccak`'s openings at or above `NEXT` at its
  call, above the claims' live buffer).

  ## Main definitions

  * `Keep7`, `Rob7`, `BufApart`, `OpApart`, `F541S`, `I541E`

  ## Main results

  * `Keep7.refl`, `Keep7.trans`, `Rob7.keep`, `rob7_of_keep5`, `i541D_of_E`
-/

import Rv64mc.Proof.WalkC.S524Defs
import Rv64mc.Proof.WalkC.S7A
import Rv64mc.Proof.WalkC.HypF4
import Rv64mc.Proof.WalkC.TrKeep

namespace Rv64mc.Proof.WalkC

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.WalkW (InvW Gh GhOk Rest FrF CCs F541 kRing slot lay)
open Rv64mc.Proof.WalkW.S5P (PW)
open Rv64mc.Proof.WalkB (I541X)
open Rv64mc.Spec.Keccak.VerifyKeccak (OpeningsAt)

variable {env : Env}

/-! ## Memories agreeing outside a range -/

/-- **`X` agrees with `M` where `S7`'s robust facts read, but on `[lo, hi)`**: below `NEXT M` outside it, at and
    above `top`, on the frame words `FrW`; `NEXT` no lower and within the heap. -/
def Keep7 (env : Env) (top : Word) (M X : MachineState) (lo hi : Nat) : Prop :=
  (env.next M).toNat ≤ (env.next X).toNat ∧
    (env.next X).toNat ≤ env.heapEnd.toNat ∧
    (∀ b : Word, b.toNat < (env.next M).toNat → (b.toNat < lo ∨ hi ≤ b.toNat) → X.getMem b = M.getMem b) ∧
    (∀ b : Word, top.toNat ≤ b.toNat → X.getMem b = M.getMem b) ∧ ∀ b, FrW top b → X.getMem b = M.getMem b

theorem Keep7.refl {top : Word} {M : MachineState} {lo hi : Nat} (h : (env.next M).toNat ≤ env.heapEnd.toNat) :
    Keep7 env top M M lo hi :=
  ⟨Nat.le_refl _, h, fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

theorem Keep7.trans {top : Word} {M X Y : MachineState} {lo hi : Nat} (h1 : Keep7 env top M X lo hi)
    (h2 : Keep7 env top X Y lo hi) : Keep7 env top M Y lo hi :=
  ⟨h1.1.trans h2.1, h2.2.1, fun b hb ho => (h2.2.2.1 b (by have := h1.1; omega) ho).trans (h1.2.2.1 b hb ho),
    fun b hb => (h2.2.2.2.1 b hb).trans (h1.2.2.2.1 b hb), fun b hb => (h2.2.2.2.2 b hb).trans (h1.2.2.2.2 b hb)⟩

/-- **`FrF` and the claims (pointer `q`, length `l`) kept** by every memory `Keep7` to `M` outside the spare
    capacity `[q + 48 l, q + 48 c)`. -/
def Rob7 (env : Env) (bc : Model.BytecodeRust) (top : Word) (M : MachineState) (g : Gh) (cs : List ColumnClaim)
    (c q l : Word) : Prop :=
  ∀ X, Keep7 env top M X (q.toNat + 48 * l.toNat) (q.toNat + 48 * c.toNat) → FrF env bc top X g ∧ CCs env X q l cs

/-- **`Rob7` kept** by a memory `Keep7` to the state outside the spare capacity. -/
theorem Rob7.keep {bc : Model.BytecodeRust} {top : Word} {M X : MachineState} {g : Gh} {cs : List ColumnClaim}
    {c q l : Word} (h : Rob7 env bc top M g cs c q l)
    (hk : Keep7 env top M X (q.toNat + 48 * l.toNat) (q.toNat + 48 * c.toNat)) : Rob7 env bc top X g cs c q l :=
  fun Y hY => h Y (hk.trans hY)

/-- **The vector at `a` (`n` elements of `16` bytes) is empty or its buffer apart from `[lo, hi)`.** -/
def BufApart (M : MachineState) (a : Word) (n lo hi : Nat) : Prop :=
  n = 0 ∨ (vecPtr M a).toNat + Layouts.E.byteSize * n ≤ lo ∨ hi ≤ (vecPtr M a).toNat

/-- **The buffers of the openings `o` at `a` apart from `[lo, hi)`**: the inputs' point, the slices, the outputs'
    point. -/
def OpApart (M : MachineState) (a : Word) (o : Model.KeccakOpenings) (lo hi : Nat) : Prop :=
  BufApart M (a + BitVec.ofNat 64 Layouts.KeccakOpenings.inputs) o.inputs.1.length lo hi ∧
    BufApart M (a + BitVec.ofNat 64 (Layouts.KeccakOpenings.inputs + 24)) o.inputs.2.length lo hi ∧
    match o.outputs with
    | some (pt, _) => BufApart M (a + BitVec.ofNat 64 Layouts.KeccakOpenings.outputs) pt.length lo hi
    | none => True

/-! ## The join at label 541 -/

section Facts

variable (env : Env) (bc : Model.BytecodeRust) (pi : List (BitVec 8)) (pf : Proof) (top : Word) (M : MachineState)

/-- **`F541` with the separation `S7` needs**: `FrF` and the claims `Rob7` of the header at `sp + 0x3c8`, the
    openings' buffers apart from the claims' buffer `[q, q + 48 c)`. -/
def F541S : Prop :=
  ∃ (g : Gh) (bus : Model.BusResultRust) (claims : List ColumnClaim) (openings : Model.KeccakOpenings) (ks : ℕ)
    (tk : Model.TState),
    Rest env bc pi pf top M (Model.TM.streamPosition >>= fun ke =>
      kRing g.layout g.rows g.rate g.root g.oodPoint g.oodValue bus claims openings ks ke) tk ∧
      GhOk bc g ∧ FrF env bc top M g ∧
      CCs env M (M.getMem (top + 18446744073709551328#64)) (M.getMem (top + 18446744073709551336#64)) claims ∧
      OpeningsAt env M (slot top) openings ∧
      Rob7 env bc top M g claims (M.getMem (top + 18446744073709551320#64))
        (M.getMem (top + 18446744073709551328#64)) (M.getMem (top + 18446744073709551336#64)) ∧
      OpApart M (slot top) openings (M.getMem (top + 18446744073709551328#64)).toNat
        ((M.getMem (top + 18446744073709551328#64)).toNat + 48 * (M.getMem (top + 18446744073709551320#64)).toNat)

end Facts

/-- **Step 1082**: `I541X` with `F541S` (`Ok`) or `F541E` (`Err`). -/
def I541E : InvW := fun bc pi pf env ret top regs m R M =>
  I541X env ret top regs m R M ∧ (F541S env bc pi pf top M ∨ F541E bc pi pf top M)

theorem f541_of_S {bc : Model.BytecodeRust} {pi : List (BitVec 8)} {pf : Proof} {top : Word} {M : MachineState}
    (h : F541S env bc pi pf top M) : F541 env bc pi pf top M := by
  obtain ⟨g, bus, claims, o, ks, tk, h1, h2, h3, h4, h5, -⟩ := h
  exact ⟨g, bus, claims, o, ks, tk, h1, h2, h3, h4, h5⟩

/-- `I541E` gives `I541D`. -/
theorem i541D_of_E {bc : Model.BytecodeRust} {pi : List (BitVec 8)} {pf : Proof} {ret top : Word}
    {regs R : Reg → Word} {m M : MachineState} (h : I541E bc pi pf env ret top regs m R M) :
    I541D bc pi pf env ret top regs m R M :=
  ⟨h.1, h.2.imp_left f541_of_S⟩

/-! ## From `I524E`'s `Keep5` form -/

open Classical in
/-- `X` with the frame words `PW` reset to `M`'s. -/
noncomputable def resetPW (top : Word) (M X : MachineState) : MachineState :=
  { X with mem := fun a => if PW top a then M.mem a else X.mem a }

open Classical in
theorem resetPW_get {top : Word} {M X : MachineState} (b : Word) :
    (resetPW top M X).getMem b = if PW top b then M.getMem b else X.getMem b := rfl

/-- A word below `top - 1200`, or at or above `top - 336`, is not a `PW` word. -/
theorem not_pw {top b : Word} (h : b.toNat + 1200 < top.toNat ∨ top.toNat ≤ b.toNat + 336) : ¬ PW top b := by
  unfold PW; omega

theorem frW_pw {top b : Word} (h : FrW top b) : PW top b := by
  unfold FrW at h
  rcases h with h | h | h
  · exact .inr (.inr (.inl ⟨by omega, h.2⟩))
  · exact .inl h
  · exact .inr (.inr (.inr h))

theorem resetPW_next {top : Word} {M X : MachineState} (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat) :
    env.next (resetPW top M X) = env.next X := by
  have := env.layout
  unfold Env.next
  rw [resetPW_get, ite_eq_right (not_pw (.inl (by omega)))]

/-- **`Rob7` from `I524E`'s `Keep5` forms** (`CCsS`, and `FrF` kept by every `Keep5` memory): a memory `Keep7` to
    the state, its `PW` words reset to the state's, is `Keep5` to it, and agrees with it on the heap and above
    `top`. -/
theorem rob7_of_keep5 {bc : Model.BytecodeRust} {top q0 : Word} {M : MachineState} {g : Gh}
    {cs : List ColumnClaim} {c q l : Word} (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat)
    (hal : top.toNat % 8 = 0) (hS : CCsS env top M c q l cs)
    (hF : ∀ X, Keep5 env top M X (q.toNat + 48 * l.toNat) (q.toNat + 48 * c.toNat) → FrF env bc top X g)
    (hq : M.getMem (lay top + 144#64) = q0) (hqa : q0.toNat % 8 = 0)
    (hqo : env.Owned M top q0 Layouts.Bytecode.byteSize) : Rob7 env bc top M g cs c q l := by
  have hlay := env.layout
  intro X ⟨hn, hX, hb, ht, hw⟩
  have hnY := resetPW_next (M := M) (X := X) hlim
  have e144 : (lay top + 144#64).toNat = top.toNat - 608 := by
    simp only [lay, BitVec.add_assoc, BitVec.reduceAdd]; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hK5 : Keep5 env top M (resetPW top M X) (q.toNat + 48 * l.toNat) (q.toNat + 48 * c.toNat) := by
    refine ⟨by rw [hnY]; exact hn, fun b h1 h2 => ?_, fun b h1 => ?_, fun b h1 => ?_⟩ <;> rw [resetPW_get]
    · split_ifs
      · rfl
      · exact hb b h1 h2
    · rw [ite_eq_right (not_pw (.inr (by omega)))]; exact ht b h1
    · rw [ite_eq_left h1]
  have hA : WalkT.Agree env top (resetPW top M X) X :=
    ⟨by rw [hnY], fun b h1 => by rw [hnY] at h1; rw [resetPW_get, ite_eq_right (not_pw (.inl (by omega)))],
      fun b h1 => by rw [resetPW_get, ite_eq_right (not_pw (.inr (by omega)))]⟩
  refine ⟨frF_keep (hF _ hK5) hA (fun b h1 => by rw [resetPW_get, ite_eq_left (frW_pw h1)]; exact hw b h1)
    (by omega) hal (by rw [resetPW_get, ite_eq_left (by unfold PW; rw [e144]; omega)]; exact hq) hqa
    ⟨hqo.1.imp_left fun h => by rw [hnY]; omega, hqo.2⟩, WalkW.cCs_keep ⟨hA.next, hA.below⟩ (hS _ hK5)⟩

end Rv64mc.Proof.WalkC
