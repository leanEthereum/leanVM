/-
  Rv64mc.Proof.Bus.BusBalT.SideE1

  What the side loop's tail (template labels 794 to 842) needs of memory: `grow_one` on the totals sealed (`ge_sealed`),
  the forms and the totals (`Pieces`) after it (`pieces_grow`: the new buffer is fresh, above every piece) and after
  the push (`pieces_push`: the pushed words lie in the totals' buffer, apart from every piece), and the first two
  tables as `E::sum`'s iterators (`iter_tab`).

  `XOk` names three facts the tail needs at its join (label 794) that `LInv` does not carry, so that `TlInv` does not
  give them either: the totals' buffer the function's own (none, or at or above `NEXT` at the entry: the push writes
  it), the claims at a snapshot whose heap is kept whole (`OInv` states them at the current memory; `LInv` keeps
  `M0`'s heap only above `NEXT` at the entry), and `k` at most the values' length at the iteration's start (the bounds check at label
  812 tests `k = len` only). The tail's theorems take `XOk` as a hypothesis.

  ## Main definitions

  * `XOk`, `GePre`, `GePost`

  ## Main results

  * `ge_sealed`, `pieces_grow`, `pieces_push`, `iter_tab`
-/

import Rv64mc.Proof.Bus.BusBalT.SideD
import Rv64mc.Proof.Bus.BusBalT.SideESum
import Rv64mc.Proof.Bus.BusBalT.Keep

namespace Rv64mc.Proof.Bus.BusBalT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Bus.GkrT (HKeep VecOk)
open Rv64mc.Proof.Layout.FormReprT (vecT_lt vecT_keep)
open Rv64mc.Proof.Runtime.GrowOne (rvCapAt_eq rvPtrAt_eq)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| ((repeat rw [BitVec.toNat_add, BitVec.toNat_ofNat]); omega))

/-- **What the tail needs that `LInv` does not carry**, at the join's memory `M` (side `k`, the iteration's start
    `M1`): the totals' buffer none or at or above `NEXT` at the entry; the claims `ClaimsT` at a snapshot `M0` whose
    heap below its `NEXT` is kept since, their header too, the totals' buffer none or above it; `k` at most the
    values' length. -/
def XOk (env : Env) (top : Word) (m : MachineState) (k : Nat) (M1 M : MachineState) : Prop :=
  ((vecCap M (top + 18446744073709551104#64)).toNat = 0 ∨
      (env.next m).toNat ≤ (vecPtr M (top + 18446744073709551104#64)).toNat) ∧
    (∃ M0, (env.next M0).toNat ≤ (env.next M).toNat ∧
      (∀ a : Word, a.toNat < (env.next M0).toNat → M.getMem a = M0.getMem a) ∧
      ClaimsT env M0 (top + 18446744073709550968#64) ∧ FR (top.toNat - 648) (top.toNat - 624) M0 M ∧
      ((vecCap M (top + 18446744073709551104#64)).toNat = 0 ∨
        (env.next M0).toNat ≤ (vecPtr M (top + 18446744073709551104#64)).toNat)) ∧
    k ≤ (M1.getMem (top + 18446744073709550624#64)).toNat

variable {env : Env} {ret top : Word} {regs : Reg → Word} {m : MachineState}

/-- `grow_one`'s arguments on the totals, sealed: the stack pointer, the totals' header (`sp + 0x280`) in `a0`, a
    vector of `E`s, `BaseM`. -/
@[irreducible] def GePre (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (r : Reg → Word)
    (M' : MachineState) : Prop :=
  r .x2 = top + 18446744073709550464#64 ∧ r .x10 = top + 18446744073709551104#64 ∧
    VecT env M' (top + 18446744073709551104#64) 16 ∧ BaseM env ret top regs m M'

/-- After `grow_one` on the totals, sealed: `BaseM`, `NEXT` no lower, every word below `NEXT` or in the frame but the
    header's capacity and pointer kept, the buffer grown, the header `RawVecT`. -/
@[irreducible] def GePost (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (_r : Reg → Word)
    (M' : MachineState) (_r' : Reg → Word) (m' : MachineState) : Prop :=
  BaseM env ret top regs m m' ∧ (env.next M').toNat ≤ (env.next m').toNat ∧
    (∀ a : Word, (a.toNat < (env.next M').toNat ∨ top.toNat - 1152 ≤ a.toNat) →
      a ≠ top + 18446744073709551104#64 → a ≠ top + 18446744073709551112#64 → m'.getMem a = M'.getMem a) ∧
    Grown env M' m' (top + 18446744073709551104#64) ((M'.getMem (top + 18446744073709551104#64)).toNat + 1) 16 ∧
    RawVecT env m' (top + 18446744073709551104#64) 16

/-- **`grow_one`'s contract on the totals**, from `GePre` to `GePost`. -/
theorem ge_sealed {p : Lprog (Op Reg) Reg} {j needG : Nat}
    (hgo : Runtime.GrowOneT.GrowOneSpecT env 8 16 p j needG)
    (hO : OwnedT env m top (regs .x12)) (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat)
    (htop : top.toNat ≤ 0xc0000000) :
    HoldsT env p j needG (GePre env ret top regs m) (GePost env ret top regs m) GrowOut (Stop := AbortStop) := by
  have hlay := env.layout
  have eT : (top + 18446744073709551104#64).toNat = top.toNat - 512 := by tn
  refine Isa.TContract.mono hgo (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP⟩, hc⟩ => ?_)
    (fun _ _ _ _ _ _ _ h => h)
  · unfold GePre at hcp
    obtain ⟨e2, e10, hV, hB⟩ := hcp
    obtain ⟨-, hoS, -, -⟩ := frs hO hB hlim htop (a := r .x10) (n := 16) (by rw [e10]; omega)
      (by rw [e10]; omega)
    obtain ⟨-, hR, -⟩ := hV
    rw [← e10] at hR
    unfold Runtime.GrowAmortizedT.GrowPreT GrowPre
    rw [e2]
    exact ⟨⟨hoS, by decide, by decide, by decide, hR.2.2.1.live, hR.2.2.2⟩, hR⟩
  · have he := hpre.1.1
    have hcp := hpre.1.2.2.2.2.1
    unfold GePre at hcp
    obtain ⟨e2, e10, -, hB⟩ := hcp
    have e2' : top' = top + 18446744073709550464#64 := he.2.symm.trans e2
    subst e2'
    have hsp : (top + 18446744073709550464#64).toNat = top.toNat - 1152 := by tn
    have hout : ∀ a, GrowOut r M' a → (top.toNat - 1152 ≤ a.toNat ∧ a.toNat + 104 < top.toNat) := by
      intro a h
      unfold GrowOut at h
      rw [rvCapAt_eq, rvPtrAt_eq, e10] at h
      rcases h with rfl | rfl
      · omega
      · rw [toNat_add_ofNat (by omega)]; omega
    have hk : ∀ a : Word, top + 18446744073709550464#64 ≤ a → ¬ GrowOut r M' a → m'.getMem a = M'.getMem a :=
      fun a ha ho => hf.getMem_above (by omega) (BitVec.le_def.1 ha) ho
    obtain ⟨hB', kk⟩ := base_frame hO hB hlim hf hc hst (fun a h => .inl (hout a h)) hk
    refine ⟨⟨ha, hf, hst, ?_⟩, hc⟩
    unfold GePost
    obtain ⟨hG, hR⟩ := hP
    unfold GrowOnePost at hG
    rw [e10, rvCapAt_eq] at hG
    rw [e10] at hR
    refine ⟨hB', hf.1, fun a h1 h2 h3 => kk a h1 fun h => ?_, hG, hR⟩
    unfold GrowOut at h
    rw [rvCapAt_eq, rvPtrAt_eq, e10] at h
    rcases h with h | h
    · exact h2 h
    · exact h3 (h.trans (by rw [BitVec.add_assoc]; rfl))

/-- **The forms and the totals after `grow_one`** on a full buffer: the pieces kept (below `NEXT` before), the
    totals' new buffer at or above `NEXT` before, so above every piece, of room for one more. -/
theorem pieces_grow {W P : Word} {n k : Nat} {M Y : MachineState} (h : Pieces env top W M P n k)
    (hW : W.toNat ≤ (env.next M).toNat) (hN : (env.next M).toNat ≤ (env.next Y).toNat)
    (hlow : ∀ c : Word, c.toNat < (env.next M).toNat → Y.getMem c = M.getMem c)
    (hl : Y.getMem (top + 18446744073709551104#64 + 16#64) = M.getMem (top + 18446744073709551104#64 + 16#64))
    (hR : RawVecT env Y (top + 18446744073709551104#64) 16)
    (hcap : k + 1 ≤ (vecCap Y (top + 18446744073709551104#64)).toNat)
    (hp : (env.next M).toNat ≤ (vecPtr Y (top + 18446744073709551104#64)).toNat)
    (h68 : Y.getMem (top + 18446744073709550568#64) = vecPtr Y (top + 18446744073709551104#64)) :
    Pieces env top W Y P n k := by
  obtain ⟨hF, hBF, hT⟩ := h
  obtain ⟨hF', hBF', hp'⟩ := fsep_congr hF hBF hN (fun c hc => hlow c (hF.1 c hc).2)
  have eL : vecLen Y (top + 18446744073709551104#64) = vecLen M (top + 18446744073709551104#64) := by
    rw [vecLen_eq, vecLen_eq]; exact hl
  refine ⟨hF', hBF', ⟨hT.1.1, hR, ?_⟩, by rw [eL]; exact hT.2.1, h68, .inr ⟨by omega, fun b hin hP => ?_⟩⟩
  · rw [eL, hT.2.1]; omega
  · have := (hF.1 b ((hp' b).1 hP)).2
    unfold InRange at hin
    omega

/-- A word of the totals' buffer, when it has any, is no piece of the forms. -/
theorem tot_np {W P : Word} {n k : Nat} {M : MachineState} (h : TotOk env top W M P n k)
    (hc : (vecCap M (top + 18446744073709551104#64)).toNat ≠ 0) {b : Word}
    (hb : InRange (vecPtr M (top + 18446744073709551104#64)) (16 * (vecCap M (top + 18446744073709551104#64)).toNat)
      b) : ¬ FPiece M P n b :=
  (h.2.2.2.resolve_left hc).2 b hb

/-- **The forms and the totals after the push** of a `k`-th value into room for it: the pieces kept, the header's
    capacity and pointer kept, its length `k + 1`. -/
theorem pieces_push {W P : Word} {n k : Nat} {M Y : MachineState} (h : Pieces env top W M P n k)
    (hk : k < (vecCap M (top + 18446744073709551104#64)).toNat) (hN : (env.next M).toNat ≤ (env.next Y).toNat)
    (hkeep : ∀ c : Word, FPiece M P n c → Y.getMem c = M.getMem c)
    (h0 : Y.getMem (top + 18446744073709551104#64) = M.getMem (top + 18446744073709551104#64))
    (h8 : Y.getMem (top + 18446744073709551104#64 + 8#64) = M.getMem (top + 18446744073709551104#64 + 8#64))
    (hl : Y.getMem (top + 18446744073709551104#64 + 16#64) = BitVec.ofNat 64 (k + 1))
    (h68 : Y.getMem (top + 18446744073709550568#64) = M.getMem (top + 18446744073709550568#64)) :
    Pieces env top W Y P n (k + 1) := by
  obtain ⟨hF, hBF, hT⟩ := h
  obtain ⟨hF', hBF', hp'⟩ := fsep_congr hF hBF hN hkeep
  have hcl := (vecCap M (top + 18446744073709551104#64)).isLt
  have eK : (BitVec.ofNat 64 (k + 1)).toNat = k + 1 := by rw [BitVec.toNat_ofNat]; omega
  have eC : vecCap Y (top + 18446744073709551104#64) = vecCap M (top + 18446744073709551104#64) := by
    rw [vecCap_eq, vecCap_eq]; exact h0
  have eP : vecPtr Y (top + 18446744073709551104#64) = vecPtr M (top + 18446744073709551104#64) := by
    rw [vecPtr_eq, vecPtr_eq]; exact h8
  refine ⟨hF', hBF', vecT_len hT.1 h0 h8 ?_ hN, ?_, ?_, ?_⟩
  · rw [hl, eK, ← vecCap_eq]; omega
  · rw [vecLen_eq, hl, eK]
  · rw [h68, eP]; exact hT.2.2.1
  · rw [eC, eP]
    rcases hT.2.2.2 with h | ⟨hW, hb⟩
    · exact .inl h
    · exact .inr ⟨hW, fun b hin hP => hb b hin ((hp' b).1 hP)⟩

/-- **A table by place as `E::sum`'s iterator**: its pointer, its end `16 n` bytes on, empty or `IterOk`. -/
theorem iter_tab {M1 M : MachineState} {t w : Word} (h : TabOk env M1 M t w.toNat)
    (h1 : 0x10000000 ≤ (env.next M1).toNat) (h2 : (env.next M).toNat ≤ 0x78000000) :
    IterAny t t (t + w <<< 4) := by
  rcases h with h | ⟨a, b, c⟩
  · left
    have : w = 0#64 := BitVec.eq_of_toNat_eq (by rw [h]; rfl)
    subst this
    simp
  · right
    right
    have hs : (w <<< 4).toNat = 16 * w.toNat := by
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
    have he : (t + w <<< 4).toNat = t.toNat + 16 * w.toNat := by rw [BitVec.toNat_add, hs]; omega
    rw [he]
    refine ⟨by omega, by omega, c, ?_⟩
    rcases Nat.eq_zero_or_pos w.toNat with h0 | h0
    · left; omega
    · right; left; omega

/-- **`XOk` kept** by a memory agreeing below `NEXT`, on the claims' header and on the totals' capacity and pointer,
    or with the totals' pointer at or above `NEXT` before (a fresh buffer), `NEXT` no lower. -/
theorem xok_keep {k : Nat} {M1 M X : MachineState} (h : XOk env top m k M1 M)
    (hN : (env.next M).toNat ≤ (env.next X).toNat)
    (hlow : ∀ a : Word, a.toNat < (env.next M).toNat → X.getMem a = M.getMem a)
    (hfr : FR (top.toNat - 648) (top.toNat - 624) M X) (hm : (env.next m).toNat ≤ (env.next M).toNat)
    (hT : (X.getMem (top + 18446744073709551104#64) = M.getMem (top + 18446744073709551104#64) ∧
        X.getMem (top + 18446744073709551104#64 + 8#64) = M.getMem (top + 18446744073709551104#64 + 8#64)) ∨
      (env.next M).toNat ≤ (vecPtr X (top + 18446744073709551104#64)).toNat) :
    XOk env top m k M1 X := by
  obtain ⟨h1, ⟨M0, n0, k0, c0, f0, p0⟩, h3⟩ := h
  rcases hT with ⟨e0, e8⟩ | hp
  · have eC : vecCap X (top + 18446744073709551104#64) = vecCap M (top + 18446744073709551104#64) := by
      rw [vecCap_eq, vecCap_eq]; exact e0
    have eP : vecPtr X (top + 18446744073709551104#64) = vecPtr M (top + 18446744073709551104#64) := by
      rw [vecPtr_eq, vecPtr_eq]; exact e8
    unfold XOk
    rw [eC, eP]
    exact ⟨h1, ⟨M0, by omega, fun a ha => (hlow a (by omega)).trans (k0 a ha), c0, f0.trans hfr, p0⟩, h3⟩
  · exact ⟨.inr (by omega), ⟨M0, by omega, fun a ha => (hlow a (by omega)).trans (k0 a ha), c0, f0.trans hfr,
      .inr (by omega)⟩, h3⟩

end Rv64mc.Proof.Bus.BusBalT

/-- info: 'Rv64mc.Proof.Bus.BusBalT.ge_sealed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.BusBalT.ge_sealed
