/-
  Rv64mcFaithful.ProofF.Whir.FoldRow.Spread

  **The combiner's mask planes** (labels 114 to 281, no call): from the combiner's limbs in `a0` (`s1` holding the
  high limb), each limb, its bit reversal, their sum and its reversal masked by the four class masks and spilled
  (`affL`), the inner loop's end `P + 16 + 32 half` at `sp + 0x40`, the cursors loaded: the inner loop's head at
  pair `0`. The reversals are named by their Model values where the executor computes them (`reverse_net`).

  ## Main results

  * `spread`
-/

import Rv64mcFaithful.ProofF.Whir.FoldRow.Defs

namespace Rv64mc.ProofF.Whir.FoldRow

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.ProofF.Shared
open LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.Proof.Whir.FoldRowW (part)
open Rv64mc.GenF.Verifier.Whir.FoldRow (Link tmpl)

/-- The inner loop's end as the code computes it. -/
theorem lend_eq (P : Word) (h : Nat) :
    P + 16#64 + BitVec.ofNat 64 h <<< 5 = P + BitVec.ofNat 64 (16 + 32 * h) := by
  have e : BitVec.ofNat 64 h <<< 5 = BitVec.ofNat 64 (32 * h) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    omega
  rw [e, BitVec.add_assoc, ← BitVec.ofNat_add]

-- one executor run of 170 instructions with three namings, and the frame's 54 slots read back
set_option maxHeartbeats 420000 in
set_option rv_sym.heap true in
theorem spread {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top rend P rc : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} {n0 : Nat} {xs : List E} {aff : E} (hlim : env.stackLimit.toNat + 0x200 ≤ top.toNat)
    (hal : top.toNat % 16 = 0) (hW : WindowsH env top m)
    (hn0 : xs.length ≤ n0) (hPt : P.toNat + 16 * n0 ≤ env.alloc.top)
    (hnext : ∀ R M, InI env top ret rend P rc regs m n0 xs aff 0 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 564, ret, top⟩ :: rest, R, M⟩)
    {R : Reg → Word} {M : MachineState} (h2 : R .x2 = top + 0xfffffffffffffe00#64)
    (h10 : R .x10 = (Model.limbs aff).1) (h9 : R .x9 = (Model.limbs aff).2) (hm : Masks R)
    (hj : 0 < xs.length / 2) (hB : BufE M P xs)
    (hF : FrameAt M top (outL top ret rend P regs (xs.length / 2) ++ [(top + 0xfffffffffffffe30#64, rc)]))
    (hcode : M.code = m.code) (hS : env.Static M) (hFW : FrameW (BW env top P n0) m M) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 228, ret, top⟩ :: rest, R, M⟩ := by
  obtain ⟨X, hmem⟩ := hF
  obtain ⟨m18, m23, m25, m19, m20, m22, m26⟩ := hm
  have hsl := hW.stackLimit_ge
  have hht := hW.heapEnd_le
  have hPl : P.toNat + 16 * xs.length < 2 ^ 64 := by omega
  simp only [outL, saves, base, List.cons_append, List.nil_append, wr] at hmem
  generalize hA : Model.limbs aff = A at h10 h9
  obtain ⟨a0, a1⟩ := A
  have hR := And.intro h2 (And.intro h10 (And.intro h9 (And.intro m18 (And.intro m23 (And.intro m25
    (And.intro m19 (And.intro m20 (And.intro m22 m26))))))))
  rv_introT hR
  rv_symTH hp stop [318] with [hlim]
  refine total_upd .x11 (v := a0.reverse) ?_ ?_
  · rv_mem
    rw [← reverse_net]
    simp only [swapBits, bswap]
  rv_symTH hp stop [424] with [hlim]
  refine total_upd .x11 (v := a1.reverse) ?_ ?_
  · rv_mem
    rw [← reverse_net]
    simp only [swapBits, bswap]
  rv_symTH hp stop [536] with [hlim]
  refine total_upd .x11 (v := (a0 ^^^ a1).reverse) ?_ ?_
  · rv_mem
    rw [← reverse_net]
    simp only [swapBits, bswap]
  rv_symTH hp stop [564] with [hlim]
  refine hnext _ _ ⟨?x2, ?x11, ?x12, ⟨?m1, ?m2, ?m3, ?m4, ?m5, ?m6, ?m7⟩, by omega, ?buf, ?fr, ?code, ?st, ?fw⟩
  case buf =>
    show BufE _ P xs
    refine BufE.frame hB (W := fun a => env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < top.toNat) ?_ fun t ht => ?_
    · rv_frameTH
    · simp only [GenF.Layouts.E.c0, GenF.Layouts.E.c1, BitVec.add_zero]
      have pk : (P + BitVec.ofNat 64 (16 * t)).toNat = P.toNat + 16 * t := toNat_add_ofNat (by omega)
      have pk8 : (P + BitVec.ofNat 64 (16 * t) + 8#64).toNat = P.toNat + 16 * t + 8 := by
        rw [toNat_add_ofNat (by rw [pk]; omega), pk]
      exact ⟨fun h => by omega, fun h => by omega⟩
  case fr =>
    refine FrameAt.of ?_
    rw [hA]
    simp only [inL, saves, base, affL, List.cons_append, List.nil_append, List.forall_mem_cons, List.not_mem_nil,
      IsEmpty.forall_iff, implies_true, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals (rv_mem; try rfl)
    exact lend_eq _ _
  case code => simp only [MachineState.code_setMem]; exact hcode
  case st => rv_staticTH
  case fw => rv_frameTH
  all_goals (rv_mem; rfl)

end Rv64mc.ProofF.Whir.FoldRow
