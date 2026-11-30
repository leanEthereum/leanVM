/-
  Rv64mc.Proof.Bus.TryMapW.Fin

  `TryMapT.fin` re-run to the raw postcondition `PostR` of `try_map`'s functional contract (`Proof/Bus/TryMapW`):
  `PostT` and, for each claim, `ClaimR` (its index within the values' length, its point's pointer below `NEXT`
  when the point is empty, its point's bytes the closure's point's, and its value words the values' element),
  against the entry memory. Each clone made is carried as `CloneW` (`TryMapT.CloneBufT` with its bytes);
  `claims_of_stores` reads both claims through the twelve stores into the result.

  ## Main definitions

  * `ClaimR`, `PostR`, `CloneW`

  ## Main results

  * `claims_of_stores`, `fin`
-/

import Rv64mc.Proof.Bus.TryMapT
import Rv64mc.Proof.Runtime.TryAllocateInZT

namespace Rv64mc.Proof.Bus.TryMapW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Proof.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (BufT VecT)
open Rv64mc.Proof.Bus.TryMapT
open Rv64mc.Gen.Core.Array.ArrUsizeN2.TryMapNeverShortCircuitCH2be087e3 (Link tmpl)

/-- Claim `j`'s point bytes and value, against the entry memory `m`: the closure at `f`, the claim at `a`. -/
@[irreducible] def ClaimR (env : Env) (m m' : MachineState) (f a : Word) (j : Nat) : Prop :=
  j < (m.getMem (m.getMem (f + 24#64) + 16#64)).toNat ∧
  ((m.getMem (f + 16#64)).toNat = 0 → (m'.getMem (a + 8#64)).toNat ≤ (env.next m').toNat) ∧
  (∀ k, k < (m.getMem (f + 16#64)).toNat * 16 →
    m'.getByte (m'.getMem (a + 8#64) + BitVec.ofNat 64 k) = m.getByte (m.getMem (f + 8#64) + BitVec.ofNat 64 k)) ∧
  m'.getMem (a + 32#64) = m.getMem (m.getMem (m.getMem (f + 24#64) + 8#64) + BitVec.ofNat 64 (16 * j)) ∧
  m'.getMem (a + 40#64) = m.getMem (m.getMem (m.getMem (f + 24#64) + 8#64) + BitVec.ofNat 64 (16 * j + 8))

/-- What the steps give: `PostT` and both claims' `ClaimR`. -/
def PostR (env : Env) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  PostT env regs m r' m' ∧ ClaimR env m m' (regs .x11) (regs .x10) 0 ∧
    ClaimR env m m' (regs .x11) (regs .x10 + 48#64) 1

/-- A clone made: `CloneBufT`, its pointer below `NEXT` when empty, and its bytes the point's. -/
def CloneW (env : Env) (m M : MachineState) (S n c q : Word) : Prop :=
  CloneBufT env m M n c q ∧ (n.toNat = 0 → q.toNat ≤ (env.next m).toNat) ∧
    ∀ k, k < n.toNat * 16 → M.getByte (q + BitVec.ofNat 64 k) = m.getByte (S + BitVec.ofNat 64 k)


/-- A store into the result's 96 bytes keeps a byte outside them. -/
theorem getByte_setMem_off {M : MachineState} {a x v : Word} (c : Nat) (hc : c + 8 ≤ 96)
    (ha : a.toNat + 96 < 2 ^ 64) (h : a.toNat + 96 ≤ x.toNat ∨ x.toNat < a.toNat) :
    (M.setMem (a + BitVec.ofNat 64 c) v).getByte x = M.getByte x :=
  TryAllocateInZT.getByte_setMem_apart (by rw [toNat_add_ofNat (by omega)]; omega)

/-- A store into the result keeps its other words. -/
theorem getMem_setMem_off' {M : MachineState} {a v : Word} {c d : Nat} (h : c ≠ d) (hc : c < 96) (hd : d < 96) :
    (M.setMem (a + BitVec.ofNat 64 d) v).getMem (a + BitVec.ofNat 64 c) = M.getMem (a + BitVec.ofNat 64 c) :=
  MachineState.getMem_setMem_ne fun he => h (by
    have := congrArg BitVec.toNat ((BitVec.add_right_inj a).1 he)
    simp only [BitVec.toNat_ofNat] at this
    omega)

/-- A byte below `NEXT` is kept by a call that writes nothing outside its stack and what it allocates. -/
theorem getByte_below {env : Env} {m m' : MachineState} {top b : Word} {out : Word → Prop}
    (hf : env.Frame top out m m') (hnx : (env.next m).toNat ≤ env.heapEnd.toNat)
    (hb : b.toNat < (env.next m).toNat) (hout : ∀ a, ¬ out a) : m'.getByte b = m.getByte b :=
  getByte_congr (hf.getMem_below_next hnx (by have := toNat_alignToDword b; omega) (hout _))

/-- **The two claims' `ClaimR`** after the twelve stores into the result, from the clones and the values. -/
theorem claims_of_stores {env : Env} {m M : MachineState} {top a f n c1 q1 c2 q2 S P w0 w1 w2 w3 : Word}
    (hown : env.Owned m top a 96) (hwin : InWin env a 96) (hlim : env.stackLimit.toNat ≤ top.toNat)
    (hF : env.Frame top Tactic.F m M) (hnm : m.getMem (f + 16#64) = n)
    (hX : m.getMem (f + 8#64) = S ∧ m.getMem (m.getMem (f + 24#64) + 8#64) = P ∧
      w0 = m.getMem (P + BitVec.ofNat 64 (16 * 0)) ∧ w1 = m.getMem (P + BitVec.ofNat 64 (16 * 0 + 8)) ∧
      w2 = m.getMem (P + BitVec.ofNat 64 (16 * 1)) ∧ w3 = m.getMem (P + BitVec.ofNat 64 (16 * 1 + 8)) ∧
      2 ≤ (m.getMem (m.getMem (f + 24#64) + 16#64)).toNat)
    (h1 : CloneW env m M S n c1 q1) (h2 : CloneW env m M S n c2 q2) :
    ClaimR env m ((((((((((((M.setMem a c1).setMem (a + 8#64) q1).setMem (a + 16#64) n).setMem (a + 24#64) 0#64).setMem
      (a + 32#64) w0).setMem (a + 40#64) w1).setMem (a + 48#64) c2).setMem (a + 56#64) q2).setMem (a + 64#64) n).setMem
      (a + 72#64) 1#64).setMem (a + 80#64) w2).setMem (a + 88#64) w3) f a 0 ∧
    ClaimR env m ((((((((((((M.setMem a c1).setMem (a + 8#64) q1).setMem (a + 16#64) n).setMem (a + 24#64) 0#64).setMem
      (a + 32#64) w0).setMem (a + 40#64) w1).setMem (a + 48#64) c2).setMem (a + 56#64) q2).setMem (a + 64#64) n).setMem
      (a + 72#64) 1#64).setMem (a + 80#64) w2).setMem (a + 88#64) w3) f (a + 48#64) 1 := by
  obtain ⟨hS, hP, e0, e1, e2, e3, h2l⟩ := hX
  have hl := env.layout
  have ha := hown.2
  have hFn := hF.1
  have hFe := hF.2.1
  have hnext : env.next ((((((((((((M.setMem a c1).setMem (a + 8#64) q1).setMem (a + 16#64) n).setMem
      (a + 24#64) 0#64).setMem (a + 32#64) w0).setMem (a + 40#64) w1).setMem (a + 48#64) c2).setMem
      (a + 56#64) q2).setMem (a + 64#64) n).setMem (a + 72#64) 1#64).setMem (a + 80#64) w2).setMem
      (a + 88#64) w3) = env.next M := by
    rw [CloneT.next_setMem_win hwin (o := 88) (by decide), CloneT.next_setMem_win hwin (o := 80) (by decide),
      CloneT.next_setMem_win hwin (o := 72) (by decide), CloneT.next_setMem_win hwin (o := 64) (by decide),
      CloneT.next_setMem_win hwin (o := 56) (by decide), CloneT.next_setMem_win hwin (o := 48) (by decide),
      CloneT.next_setMem_win hwin (o := 40) (by decide), CloneT.next_setMem_win hwin (o := 32) (by decide),
      CloneT.next_setMem_win hwin (o := 24) (by decide), CloneT.next_setMem_win hwin (o := 16) (by decide),
      CloneT.next_setMem_win hwin (o := 8) (by decide), CloneT.next_setMem_win0 hwin (by decide)]
  -- a clone's bytes are apart from the result
  have hap : ∀ (c q : Word), CloneW env m M S n c q → n.toNat ≠ 0 → ∀ k, k < n.toNat * 16 →
      a.toNat + 96 ≤ (q + BitVec.ofNat 64 k).toNat ∨ (q + BitVec.ofNat 64 k).toNat < a.toNat := by
    intro c q hc hn0 k hk
    rcases hc.1 with h | ⟨-, -, ⟨hq1, hq2⟩, -⟩
    · omega
    · rw [toNat_add_ofNat (by omega)]
      rcases hown.1 with h | h <;> omega
  have hbytes : ∀ (c q : Word), CloneW env m M S n c q → ∀ k, k < n.toNat * 16 →
      ((((((((((((M.setMem a c1).setMem (a + 8#64) q1).setMem (a + 16#64) n).setMem (a + 24#64) 0#64).setMem
        (a + 32#64) w0).setMem (a + 40#64) w1).setMem (a + 48#64) c2).setMem (a + 56#64) q2).setMem
        (a + 64#64) n).setMem (a + 72#64) 1#64).setMem (a + 80#64) w2).setMem (a + 88#64) w3).getByte
        (q + BitVec.ofNat 64 k) = m.getByte (S + BitVec.ofNat 64 k) := by
    intro c q hc k hk
    have hx := hap c q hc (by omega) k hk
    rw [getByte_setMem_off 88 (by omega) ha hx, getByte_setMem_off 80 (by omega) ha hx,
      getByte_setMem_off 72 (by omega) ha hx, getByte_setMem_off 64 (by omega) ha hx,
      getByte_setMem_off 56 (by omega) ha hx, getByte_setMem_off 48 (by omega) ha hx,
      getByte_setMem_off 40 (by omega) ha hx, getByte_setMem_off 32 (by omega) ha hx,
      getByte_setMem_off 24 (by omega) ha hx, getByte_setMem_off 16 (by omega) ha hx,
      getByte_setMem_off 8 (by omega) ha hx,
      TryAllocateInZT.getByte_setMem_apart (by omega)]
    exact hc.2.2 k hk
  have hq : ∀ (c q : Word), CloneW env m M S n c q → n.toNat = 0 → q.toNat ≤ (env.next M).toNat :=
    fun c q hc h0 => by have := hc.2.1 h0; omega
  unfold ClaimR
  simp only [BitVec.add_assoc, BitVec.reduceAdd, hnm, hS, hP, hnext]
  simp (disch := decide) only [getMem_setMem_off', MachineState.getMem_setMem_eq]
  refine ⟨⟨by omega, fun h0 => hq c1 q1 h1 h0, hbytes c1 q1 h1, e0, e1⟩,
    ⟨by omega, fun h0 => hq c2 q2 h2 h0, hbytes c2 q2 h2, e2, e3⟩⟩

-- the executor's run through the twelve stores and the return with `PostR`'s goals exceeds the default
set_option maxHeartbeats 520000 in
set_option rv_sym.heap true in
/-- **The end**, from the clones made: `TryMapT.fin`'s steps to `PostR`. -/
theorem fin {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    {need : Nat} (hn : 112 ≤ need) {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame}
    {regs : Reg → Word} {m : MachineState} {n c1 q1 c2 q2 S P w0 w1 w2 w3 : Word}
    (hk : ∀ r' m', HoldsT.post env (PostR env) (fun regs _ => InRange (regs .x10) 96) ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hnx : (env.next m).toNat ≤ env.heapEnd.toNat)
    (hown : env.Owned m top (regs .x10) 96) (hwin : InWin env (regs .x10) 96) (hal : (regs .x10).toNat % 8 = 0)
    (hW : Windows env top m) (h16 : top.toNat % 16 = 0) (hn63 : 16 * n.toNat < 2 ^ 63)
    (hnm : m.getMem (regs .x11 + 16#64) = n)
    (hX : True → m.getMem (regs .x11 + 8#64) = S ∧ m.getMem (m.getMem (regs .x11 + 24#64) + 8#64) = P ∧
      w0 = m.getMem (P + BitVec.ofNat 64 (16 * 0)) ∧ w1 = m.getMem (P + BitVec.ofNat 64 (16 * 0 + 8)) ∧
      w2 = m.getMem (P + BitVec.ofNat 64 (16 * 1)) ∧ w3 = m.getMem (P + BitVec.ofNat 64 (16 * 1 + 8)) ∧
      2 ≤ (m.getMem (m.getMem (regs .x11 + 24#64) + 16#64)).toNat)
    (R : Reg → Word) (M : MachineState)
    (hR : R .x2 = top + 18446744073709551504#64 ∧ R .x8 = regs .x10 ∧ R .x19 = q1 ∧ R .x24 = c1 ∧ R .x20 = q2 ∧
      R .x27 = c2 ∧ R .x21 = n ∧ R .x22 = w0 ∧ R .x23 = w1 ∧ R .x25 = w2 ∧ R .x26 = w3)
    (hK : ∀ a, top + 18446744073709551504#64 ≤ a → M.getMem a = (saved m top ret regs).getMem a)
    (hF : env.Frame top Tactic.F m M) (hS : env.Static M) (hcode : M.code = m.code)
    (h1 : True → CloneW env m M S n c1 q1) (h2 : True → CloneW env m M S n c2 q2) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 134, ret, top⟩ :: rest, R, M⟩ := by
  have h1' := (h1 trivial).1
  have h2' := (h2 trivial).1
  have hFn := hF.2.1
  simp only [saved] at hK
  rv_introT hR
  rv_symT hp
  all_goals try simp only [rvCapAt, rvPtrAt, Layouts.RawVecInner.cap, Layouts.RawVecInner.ptr, BitVec.add_zero]
  all_goals try rv_closeT
  all_goals
    have hc := claims_of_stores hown hwin (by omega) hF hnm (hX trivial) (h1 trivial) (h2 trivial)
  · exact hc.1
  · exact hc.2

end Rv64mc.Proof.Bus.TryMapW
