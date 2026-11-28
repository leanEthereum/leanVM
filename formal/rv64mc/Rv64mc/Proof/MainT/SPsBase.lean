/-
  Rv64mc.Proof.MainT.SPsBase

  What the parts `SSb`, `SPs` and `SFin` of `main`'s total proof share: `Fr` and `PL` kept by a memory that keeps the
  frame words they read and every word below `M0`'s `NEXT` (`Fr.keepS`, `PL.keepS`), `Grow` kept the same way
  (`Grow.ofKeepS`), and a path's header, seven word stores from `a` (`st7`), with what it keeps and what it reads.

  ## Main definitions

  * `st7`

  ## Main results

  * `MCtx.numsS`, `Grow.ofKeepS`, `Fr.keepS`, `PL.keepS`, `st7_keep`, `st7_next`, `st7_get`, `MemOk.st7`, `addr56`
-/

import Rv64mc.Proof.MainT.Cuts

namespace Rv64mc.Proof.MainT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.WalkT (BcT offs slots)

variable {env : Env}

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- The entry's `NEXT` and the heap's end. -/
theorem MCtx.numsS {regs : Reg → Word} {m : MachineState} (h : MCtx env regs m) :
    (env.next m).toNat = 0x20000000 ∧ env.heapEnd.toNat = 0x78000000 := by
  obtain ⟨_, ⟨-, -, -, hnx⟩, hend⟩ := h
  exact ⟨by rw [hnx]; rfl, by rw [hend]; rfl⟩

/-- `Grow` kept by a memory with `NEXT` not lower, keeping the words below the base's `NEXT`. -/
theorem Grow.ofKeepS {M0 M X : MachineState} (h : Grow env M0 M) (hn : (env.next M).toNat ≤ (env.next X).toNat)
    (hk : ∀ b : Word, b.toNat < (env.next M0).toNat → X.getMem b = M.getMem b) : Grow env M0 X :=
  ⟨h.1.trans hn, fun b hb => (hk b hb).trans (h.2 b hb)⟩

/-- **`Fr` kept** by a memory with the saved slots, `NEXT` not lower, keeping the words below `M0`'s `NEXT` and the
    frame's words from the reader to the bytecode's end (`[sp + 0x48, sp + 0x98)`). -/
theorem Fr.keepS {ret top : Word} {regs R R' : Reg → Word} {m M0 M X : MachineState}
    (h : Fr env ret top regs m M0 R M) (h2 : R' .x2 = sp top) (hM : Mem env ret top regs m X)
    (hn : (env.next M).toNat ≤ (env.next X).toNat) (htop : 416 ≤ top.toNat)
    (hk : ∀ b : Word, b.toNat < (env.next M0).toNat ∨
        (top.toNat ≤ b.toNat + 344 ∧ b.toNat + 264 < top.toNat) →
      X.getMem b = M.getMem b) :
    Fr env ret top regs m M0 R' X := by
  obtain ⟨-, -, hRB, hBc, hG, hBy, hN⟩ := h
  have e272 : (top + 18446744073709551272#64).toNat = top.toNat - 344 := by tn
  have e280 : (top + 18446744073709551280#64).toNat = top.toNat - 336 := by tn
  have e288 : (top + 18446744073709551288#64).toNat = top.toNat - 328 := by tn
  have e1 : inputPtrAt (top + 18446744073709551272#64) = top + 18446744073709551272#64 := by simp [inputPtrAt]
  have e2 : inputLenAt (top + 18446744073709551272#64) = top + 18446744073709551280#64 := by
    simp only [inputLenAt, Layouts.Input.f0, Layouts.SliceE.len]; rw [BitVec.add_assoc]; rfl
  refine ⟨h2, hM, hRB.of_eq (by rw [e1]; exact hk _ (.inr (by omega))) (by rw [e2]; exact hk _ (.inr (by omega))),
    hBc, hG.ofKeepS hn fun b hb => hk b (.inl hb), fun b h1 h2 => ?_, hN⟩
  rw [hk b (.inr (by omega))]
  exact hBy b h1 h2

/-- **`PL` kept** by a memory with `NEXT` not lower, keeping the frame words `sp + 0x10` to `sp + 0x30`. -/
theorem PL.keepS {top : Word} {M0 M X : MachineState} (h : PL env top M0 M)
    (hn : (env.next M).toNat ≤ (env.next X).toNat) (htop : 416 ≤ top.toNat)
    (hk : ∀ b : Word, top.toNat ≤ b.toNat + 400 → b.toNat + 360 < top.toNat → X.getMem b = M.getMem b) :
    PL env top M0 X := by
  have e216 : (top + 18446744073709551216#64).toNat = top.toNat - 400 := by tn
  have e232 : (top + 18446744073709551232#64).toNat = top.toNat - 384 := by tn
  have e240 : (top + 18446744073709551240#64).toNat = top.toNat - 376 := by tn
  have e248 : (top + 18446744073709551248#64).toNat = top.toNat - 368 := by tn
  unfold PL at *
  rw [hk _ (by omega) (by omega), hk (top + 18446744073709551232#64) (by omega) (by omega),
    hk (top + 18446744073709551240#64) (by omega) (by omega), hk (top + 18446744073709551248#64) (by omega) (by omega)]
  exact ⟨h.1.grow hn, h.2.grow hn⟩

/-! ## A path's header -/

/-- Seven word stores from `a`, as the executor writes a path's header. -/
abbrev st7 (M : MachineState) (a v0 v1 v2 v3 v4 v5 v6 : Word) : MachineState :=
  ((((((M.setMem a v0).setMem (a + 8#64) v1).setMem (a + 16#64) v2).setMem (a + 24#64) v3).setMem (a + 32#64)
    v4).setMem (a + 40#64) v5).setMem (a + 48#64) v6

section St7

variable {M : MachineState} {a v0 v1 v2 v3 v4 v5 v6 : Word}

theorem st7_ne {b : Word} {c : Nat} (ha : a.toNat + 56 < 2 ^ 64) (hc : c < 56)
    (hb : b.toNat < a.toNat + c ∨ a.toNat + c < b.toNat) : b ≠ a + BitVec.ofNat 64 c :=
  Tactic.ne_of_toNat (by rw [toNat_add_ofNat (by omega)]; omega)

/-- What a path's header keeps: every word apart from its `56` bytes. -/
theorem st7_keep {b : Word} (ha : a.toNat + 56 < 2 ^ 64) (hb : b.toNat < a.toNat ∨ a.toNat + 56 ≤ b.toNat) :
    (st7 M a v0 v1 v2 v3 v4 v5 v6).getMem b = M.getMem b := by
  have hb0 : b ≠ a := Tactic.ne_of_toNat (by omega)
  rw [MachineState.getMem_setMem_ne (st7_ne (c := 48) ha (by omega) (by omega)),
    MachineState.getMem_setMem_ne (st7_ne (c := 40) ha (by omega) (by omega)),
    MachineState.getMem_setMem_ne (st7_ne (c := 32) ha (by omega) (by omega)),
    MachineState.getMem_setMem_ne (st7_ne (c := 24) ha (by omega) (by omega)),
    MachineState.getMem_setMem_ne (st7_ne (c := 16) ha (by omega) (by omega)),
    MachineState.getMem_setMem_ne (st7_ne (c := 8) ha (by omega) (by omega)), MachineState.getMem_setMem_ne hb0]

/-- A path's header in the heap keeps `NEXT`. -/
theorem st7_next (ha : a.toNat + 56 ≤ env.heapEnd.toNat) : env.next (st7 M a v0 v1 v2 v3 v4 v5 v6) = env.next M := by
  have := env.layout
  exact st7_keep (by omega) (.inr (by omega))

/-- The words a path's header writes that `PathT` reads. -/
theorem st7_get (ha : a.toNat + 56 < 2 ^ 64) :
    (st7 M a v0 v1 v2 v3 v4 v5 v6).getMem (a + 8#64) = v1 ∧
      (st7 M a v0 v1 v2 v3 v4 v5 v6).getMem (a + 16#64) = v2 ∧
      (st7 M a v0 v1 v2 v3 v4 v5 v6).getMem (a + 32#64) = v4 ∧
      (st7 M a v0 v1 v2 v3 v4 v5 v6).getMem (a + 40#64) = v5 := by
  have t : ∀ c : Nat, c < 56 → (a + BitVec.ofNat 64 c).toNat = a.toNat + c := fun c hc => toNat_add_ofNat (by omega)
  have n : ∀ c d : Nat, c < 56 → d < 56 → c ≠ d → a + BitVec.ofNat 64 c ≠ a + BitVec.ofNat 64 d :=
    fun c d hc hd h =>
    Tactic.ne_of_toNat (by rw [t c hc, t d hd]; omega)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [MachineState.getMem_setMem_ne (n 8 48 (by omega) (by omega) (by omega)),
      MachineState.getMem_setMem_ne (n 8 40 (by omega) (by omega) (by omega)),
      MachineState.getMem_setMem_ne (n 8 32 (by omega) (by omega) (by omega)),
      MachineState.getMem_setMem_ne (n 8 24 (by omega) (by omega) (by omega)),
      MachineState.getMem_setMem_ne (n 8 16 (by omega) (by omega) (by omega))]
    exact MachineState.getMem_setMem_eq
  · rw [MachineState.getMem_setMem_ne (n 16 48 (by omega) (by omega) (by omega)),
      MachineState.getMem_setMem_ne (n 16 40 (by omega) (by omega) (by omega)),
      MachineState.getMem_setMem_ne (n 16 32 (by omega) (by omega) (by omega)),
      MachineState.getMem_setMem_ne (n 16 24 (by omega) (by omega) (by omega))]
    exact MachineState.getMem_setMem_eq
  · rw [MachineState.getMem_setMem_ne (n 32 48 (by omega) (by omega) (by omega)),
      MachineState.getMem_setMem_ne (n 32 40 (by omega) (by omega) (by omega))]
    exact MachineState.getMem_setMem_eq
  · rw [MachineState.getMem_setMem_ne (n 40 48 (by omega) (by omega) (by omega))]
    exact MachineState.getMem_setMem_eq

/-- **`MemOk` across a path's header** in what the function allocated. -/
theorem MemOk.st7 {top : Word} {out : Word → Prop} {cs vs : List Word} {m : MachineState}
    (h : Runtime.SavedT.MemOk env top out cs vs m M) (hs : Runtime.SavedT.SlotsIn 104 cs)
    (hlim : env.stackLimit.toNat + 104 ≤ top.toNat) (hlo : (env.next m).toNat ≤ a.toNat)
    (hhi : a.toNat + 56 ≤ (env.next M).toNat) :
    Runtime.SavedT.MemOk env top out cs vs m (st7 M a v0 v1 v2 v3 v4 v5 v6) := by
  have hB := (env.next M).isLt
  have t : ∀ c : Nat, c < 56 → (a + BitVec.ofNat 64 c).toNat = a.toNat + c := fun c hc => toNat_add_ofNat (by omega)
  have t8 := t 8 (by omega)
  have t16 := t 16 (by omega)
  have t24 := t 24 (by omega)
  have t32 := t 32 (by omega)
  have t40 := t 40 (by omega)
  have t48 := t 48 (by omega)
  obtain ⟨h1, n1⟩ := h.fresh (a := a) (v := v0) hs hlim hlo (by omega)
  obtain ⟨h2, n2⟩ := h1.fresh (a := a + 8#64) (v := v1) hs hlim (by rw [t8]; omega) (by rw [n1, t8]; omega)
  obtain ⟨h3, n3⟩ := h2.fresh (a := a + 16#64) (v := v2) hs hlim (by rw [t16]; omega) (by rw [n2, n1, t16]; omega)
  obtain ⟨h4, n4⟩ := h3.fresh (a := a + 24#64) (v := v3) hs hlim (by rw [t24]; omega)
    (by rw [n3, n2, n1, t24]; omega)
  obtain ⟨h5, n5⟩ := h4.fresh (a := a + 32#64) (v := v4) hs hlim (by rw [t32]; omega)
    (by rw [n4, n3, n2, n1, t32]; omega)
  obtain ⟨h6, n6⟩ := h5.fresh (a := a + 40#64) (v := v5) hs hlim (by rw [t40]; omega)
    (by rw [n5, n4, n3, n2, n1, t40]; omega)
  exact (h6.fresh (a := a + 48#64) (v := v6) hs hlim (by rw [t48]; omega)
    (by rw [n6, n5, n4, n3, n2, n1, t48]; omega)).1

end St7

/-- Path `i`'s header's address as the template computes it, `q + (i <<< 6 - i <<< 3)`, is `q + 56 i`. -/
theorem addr56 {q x : Word} {i : Nat} (hx : x.toNat = i) (h : q.toNat + 64 * i < 2 ^ 64) :
    (q + (x <<< 6 - x <<< 3)).toNat = q.toNat + 56 * i := by
  have e6 : (x <<< 6).toNat = 64 * i := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, hx, show (2 : Nat) ^ 6 = 64 from rfl]; omega
  have e3 : (x <<< 3).toNat = 8 * i := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, hx, show (2 : Nat) ^ 3 = 8 from rfl]; omega
  rw [BitVec.toNat_add, BitVec.toNat_sub, e6, e3]
  omega

end Rv64mc.Proof.MainT
