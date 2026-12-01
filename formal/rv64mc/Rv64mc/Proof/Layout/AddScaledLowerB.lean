/-
  Rv64mc.Proof.Layout.AddScaledLowerB

  `add_scaled`'s vocabulary at a lower heap end (`Env.lowerHeap`), for its no-abort proof (`AddScaledB`): that proof
  runs `AddScaledF`'s parts that do not allocate at `env.lowerHeap H`, `H` the heap the iteration may have used so
  far, so the frame each part returns (`MemOk`) bounds `NEXT` by `H` with nothing re-proved.

  * **Raise** (`*_raise`): a fact at `env.lowerHeap H` holds at `env`, the heap's end only higher: `InWin`, the
    frame, `VecT`, `FormT`, `MemOk`, `OInvF`, the return's `HoldsT.post`.
  * **Lower** (`*_lower`): a fact at `env` holds at `env.lowerHeap H` where `NEXT ≤ H`: every object `add_scaled`
    reads is a caller's (below `NEXT` or on the stack, `Owned`) or lies in a buffer below `NEXT` (`BufT`), so
    `Placed`: `TermsT`, `FormT`, `MemOk`, `PreT`, `Args`, `OInvF`.

  Every other predicate of the parts (`KeptOrFresh`, `SelfV`, `GapV`, `CloneV`, `OthV`, `Owned`, `BufT`) reads
  `NEXT`, not the heap's end, so is the same at both (`Env.lowerHeap` keeps `nextAddr`).

  ## Main results

  * `heapEnd_ge`, `frame_raise`, `vecT_raise`, `formT_raise`, `memOk_raise`, `oInvF_raise`, `post_raise`
  * `termsT_lower`, `formT_lower`, `memOk_lower`, `self_placed`, `preT_lower`, `args_lower`, `oInvF_lower`
-/

import Rv64mc.Proof.Layout.AddScaledF
import Rv64mc.Proof.Runtime.RaiseB
import Rv64mc.Proof.Runtime.WinB

namespace Rv64mc.Proof.Layout.AddScaledLowerB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (BufT RawVecT VecT)
open Rv64mc.Proof.Runtime.WinB (Placed)
open Rv64mc.Proof.Layout.FormReprT
open Rv64mc.Proof.Layout.AddScaledT (MemOk Args OutT PreT PostT)
open Rv64mc.Proof.Layout.AddScaledF (OInvF PostF)
open LeanVM.Protocol.Verifier (Form)
open LeanVM.Parameters (E)

variable {env : Env} {H : Word}

/-- `NEXT` below the lower end, where it is below both `H` and the heap's end. -/
theorem heapEnd_ge {M : MachineState} (hn : (env.next M).toNat ≤ env.heapEnd.toNat)
    (hle : (env.next M).toNat ≤ H.toNat) : (env.next M).toNat ≤ (env.lowerHeap H).heapEnd.toNat := by
  show _ ≤ (if H.toNat ≤ env.heapEnd.toNat then H else env.heapEnd).toNat
  split <;> omega

/-! ## Raise -/

theorem frame_raise {top : Word} {out : Word → Prop} {m M : MachineState}
    (h : (env.lowerHeap H).Frame top out m M) : env.Frame top out m M :=
  ⟨h.1, le_trans h.2.1 (env.lowerHeap_heapEnd_le H), h.2.2⟩

theorem vecT_raise {m : MachineState} {a : Word} {s : Nat} (h : VecT (env.lowerHeap H) m a s) : VecT env m a s :=
  ⟨h.1.raise, ⟨h.2.1.1.raise, h.2.1.2.1, h.2.1.2.2.1, h.2.1.2.2.2⟩, h.2.2⟩

theorem formT_raise {m : MachineState} {a : Word} (h : FormT (env.lowerHeap H) m a) : FormT env m a :=
  ⟨vecT_raise h.1, fun t ht => vecT_raise (h.2 t ht)⟩

theorem memOk_raise {m M : MachineState} {top ret : Word} {regs : Reg → Word}
    (h : MemOk (env.lowerHeap H) m top ret regs M) : MemOk env m top ret regs M :=
  ⟨h.1, frame_raise h.2.1, h.2.2.1, h.2.2.2⟩

theorem oInvF_raise {m M : MachineState} {top ret lo : Word} {regs R : Reg → Word} {f : Form}
    {os : List (List Nat × E)} {w : E} {k : Nat} (h : OInvF (env.lowerHeap H) m top ret regs f os w lo k R M) :
    OInvF env m top ret regs f os w lo k R M := by
  obtain ⟨h2, h18, h23, h24, h22, t, htk, h19, hM, hF, hkf, hSV, hwt⟩ := h
  exact ⟨h2, h18, h23, h24, h22, t, htk, h19, memOk_raise hM, formT_raise hF, hkf, hSV, hwt⟩

theorem post_raise {m m' : MachineState} {ret top lo : Word} {regs r' : Reg → Word} {f : Form}
    {os : List (List Nat × E)} {w : E}
    (h : HoldsT.post (env.lowerHeap H) (PostF (env.lowerHeap H) f os w lo) OutT ret top regs m r' m') :
    HoldsT.post env (PostF env f os w lo) OutT ret top regs m r' m' := by
  obtain ⟨⟨ha, hf, hs, ⟨hF, hkf⟩, hSV⟩, hc⟩ := h
  exact ⟨⟨ha, frame_raise hf, hs, ⟨formT_raise hF, hkf⟩, hSV⟩, hc⟩

/-! ## Lower -/

theorem termsT_lower {M : MachineState} {q : Word} {n : Nat} (h : TermsT env M q n)
    (hq : n = 0 ∨ q.toNat + 40 * n ≤ (env.next M).toNat) (hn : (env.next M).toNat ≤ env.heapEnd.toNat)
    (hle : (env.next M).toNat ≤ H.toNat) : TermsT (env.lowerHeap H) M q n := by
  intro t ht
  have hq' := hq.resolve_left (by omega)
  have hlay := env.layout
  have := env.heapEnd.isLt
  have et : (q + BitVec.ofNat 64 (40 * t)).toNat = q.toNat + 40 * t := toNat_add_ofNat (by omega)
  refine Runtime.WinB.VecT.lower (h t ht) (.inl ?_) hn hle
  rw [et]; simp only [Layouts.Vec.byteSize]; omega

theorem formT_lower {M : MachineState} {a : Word} (h : FormT env M a) (hp : Placed env M a 24)
    (hn : (env.next M).toNat ≤ env.heapEnd.toNat) (hle : (env.next M).toNat ≤ H.toNat) :
    FormT (env.lowerHeap H) M a :=
  ⟨Runtime.WinB.VecT.lower h.1 hp hn hle, termsT_lower h.2 (by
    rcases h.foot with h0 | ⟨-, h2, -⟩
    · exact .inl h0
    · exact .inr h2) hn hle⟩

theorem memOk_lower {m M : MachineState} {top ret : Word} {regs : Reg → Word} (h : MemOk env m top ret regs M)
    (hle : (env.next M).toNat ≤ H.toNat) : MemOk (env.lowerHeap H) m top ret regs M :=
  ⟨h.1, ⟨h.2.1.1, heapEnd_ge h.2.1.2.1 hle, h.2.1.2.2⟩, h.2.2.1, h.2.2.2⟩

/-- `self`'s header `Placed` in any memory past the entry: the caller's (`Owned`), below `NEXT` or on the stack. -/
theorem self_placed {m M : MachineState} {top : Word} {regs : Reg → Word} (hA : Args env m top regs)
    (hnm : (env.next m).toNat ≤ (env.next M).toNat) : Placed env M (regs .x10) 24 := by
  obtain ⟨hstk, -, -, hx2, ⟨-, hown, -⟩⟩ := hA
  rw [hx2] at hown
  rcases hown.1 with h | h
  · exact .inl (by omega)
  · exact .inr (by omega)

/-- `PreT` at a lower end: `self`'s header the caller's, `other`'s terms in a buffer below `NEXT`. -/
theorem preT_lower {m : MachineState} {regs : Reg → Word} (h : PreT env regs m)
    (hsp : env.stackLimit.toNat ≤ (regs .x2).toNat) (hn : (env.next m).toNat ≤ env.heapEnd.toNat)
    (hle : (env.next m).toNat ≤ H.toNat) : PreT (env.lowerHeap H) regs m := by
  obtain ⟨hF, hown, hbuf, hterms, ha1, ha2⟩ := h
  have hp : Placed env m (regs .x10) 24 := by
    rcases hown.1 with h | h
    · exact .inl h
    · exact .inr (by omega)
  refine ⟨formT_lower hF hp hn hle, hown, hbuf, termsT_lower hterms ?_ hn hle, ha1, ha2⟩
  rcases hbuf with h0 | ⟨-, h2, -⟩
  · exact .inl h0
  · unfold Env.Live at h2; exact .inr (by omega)

theorem args_lower {m : MachineState} {top : Word} {regs : Reg → Word} (h : Args env m top regs)
    (hn : (env.next m).toNat ≤ env.heapEnd.toNat) (hle : (env.next m).toNat ≤ H.toNat) :
    Args (env.lowerHeap H) m top regs := by
  obtain ⟨hstk, hW, h16, hx2, hpre⟩ := h
  exact ⟨hstk, hW.lowerHeap H, h16, hx2, preT_lower (regs := regs) hpre (by rw [hx2]; omega) hn hle⟩

theorem oInvF_lower {m M : MachineState} {top ret lo : Word} {regs R : Reg → Word} {f : Form}
    {os : List (List Nat × E)} {w : E} {k : Nat} (hA : Args env m top regs)
    (h : OInvF env m top ret regs f os w lo k R M) (hle : (env.next M).toNat ≤ H.toNat) :
    OInvF (env.lowerHeap H) m top ret regs f os w lo k R M := by
  obtain ⟨h2, h18, h23, h24, h22, t, htk, h19, hM, hF, hkf, hSV, hwt⟩ := h
  exact ⟨h2, h18, h23, h24, h22, t, htk, h19, memOk_lower hM hle,
    formT_lower hF (self_placed hA hM.2.1.1) hM.2.1.2.1 hle, hkf, hSV, hwt⟩

end Rv64mc.Proof.Layout.AddScaledLowerB
