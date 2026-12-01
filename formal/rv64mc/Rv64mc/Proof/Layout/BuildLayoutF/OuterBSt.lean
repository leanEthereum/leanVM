/-
  Rv64mc.Proof.Layout.BuildLayoutF.OuterBSt

  The values across one iteration of `build_layout`'s inner loop: the three vectors' headers read in the frame
  (`hdr_eq`); the blocks kept by `Fr` from the iteration's start (`vals_fr`); and across the six stores of a
  `BusBlock` into `count`'s slot `nC` (labels 303 to 308), the old blocks kept and the new one holding the clone at
  `sp + 0xd8` as coordinates, in a region above the three buffers, and its three words (`inner_vals`).

  ## Main results

  * `hdr_eq`, `vals_fr`, `inner_vals`, `chain_reads`, `owner_word`, `take_succ_map`
-/

import Rv64mc.Proof.Layout.BuildLayoutF.OuterBV

namespace Rv64mc.Proof.Layout.BuildLayoutF

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Model
open Rv64mc.Proof.Layout.BuildLayoutT (SFc Fr Kb InB Off3 VI hP hQ hC hD)
open Rv64mc.Proof.Layout.ExtendTrustedT (bufHi)
open Rv64mc.Proof.Layout.FormInKeep (CoordsIn coordsIn_move)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)
open LeanVM.Protocol.Verifier (BusBlock)

variable {env : Env}

/-- **The three headers' words** kept by a memory agreeing on the frame below `sp + 0xa0`. -/
theorem hdr_eq {M M' : MachineState} {top : Word}
    (h : ∀ c : Word, 18446744073709551072 ≤ c.toNat → c.toNat < 18446744073709551232 →
      M'.getMem (top + c) = M.getMem (top + c)) :
    (vecCap M' (hP top) = vecCap M (hP top) ∧ vecPtr M' (hP top) = vecPtr M (hP top) ∧
      vecLen M' (hP top) = vecLen M (hP top)) ∧
    (vecCap M' (hQ top) = vecCap M (hQ top) ∧ vecPtr M' (hQ top) = vecPtr M (hQ top) ∧
      vecLen M' (hQ top) = vecLen M (hQ top)) ∧
    (vecCap M' (hC top) = vecCap M (hC top) ∧ vecPtr M' (hC top) = vecPtr M (hC top) ∧
      vecLen M' (hC top) = vecLen M (hC top)) := by
  simp only [vecCap_eq, vecPtr_eq, vecLen_eq, hP, hQ, hC, BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨⟨h _ ?_ ?_, h _ ?_ ?_, h _ ?_ ?_⟩, ⟨h _ ?_ ?_, h _ ?_ ?_, h _ ?_ ?_⟩, ⟨h _ ?_ ?_, h _ ?_ ?_, h _ ?_ ?_⟩⟩ <;>
    decide

/-- **The values kept by `Fr`** from the iteration's start `Mj`: `push`, `pull`, `count`'s blocks and
    `log_bytecode`. -/
theorem vals_fr {Mj M MT : MachineState} {top ret : Word} {regs : Reg → Word} {m : MachineState}
    {B hc hp hl : Word} {nC : Nat} {bP bQ cs : List BusBlock} {lb : Word}
    (hlim : env.stackLimit.toNat + 544 ≤ top.toNat) (hS : SFc env top ret regs m MT B hc hp hl nC Mj)
    (hF : Fr env ret top regs m Mj M)
    (vP : VF env (env.next MT).toNat Mj (hP top) (hQ top) (hC top) (hP top) bP)
    (vQ : VF env (env.next MT).toNat Mj (hP top) (hQ top) (hC top) (hQ top) bQ)
    (vC : VB env (env.next MT).toNat Mj (hP top) (hQ top) (hC top) (hC top) cs) (hcs : cs.length ≤ nC)
    (hlb : Mj.getMem (top + 18446744073709551104#64) = lb) :
    VF env (env.next MT).toNat M (hP top) (hQ top) (hC top) (hP top) bP ∧
      VF env (env.next MT).toNat M (hP top) (hQ top) (hC top) (hQ top) bQ ∧
      VB env (env.next MT).toNat M (hP top) (hQ top) (hC top) (hC top) cs ∧
      M.getMem (top + 18446744073709551104#64) = lb := by
  obtain ⟨-, hn1, hK1, -⟩ := hF.get
  obtain ⟨⟨cP, pP, lP⟩, ⟨cQ, pQ, lQ⟩, ⟨cC, pC, -⟩⟩ := hdr_eq (M := Mj) (M' := M) fun c h1 h2 => hF.lo hlim h1 h2
  obtain ⟨-, -, -, -, -, iP, iQ, iC, -⟩ := hS
  exact ⟨vP.keepK iP hK1 hn1 cP pP cQ pQ cC pC pP lP, vQ.keepK iQ hK1 hn1 cP pP cQ pQ cC pC pQ lQ,
    VB.keepK vC iC hcs hK1 hn1 cP pP cQ pQ cC pC pC, by rw [hF.lo hlim (by decide) (by decide)]; exact hlb⟩

/-- **The six stores of a `BusBlock`** into `count`'s slot `nC`, given the memory `M6` after them agreeing with `M`
    outside the slot: the old blocks kept, the new block `b` holding the coordinates at `sp + 0xd8` (in `[lo, hi)`,
    above the three buffers) and its three words. -/
theorem inner_vals {M M6 MT : MachineState} {top ret : Word} {regs : Reg → Word} {m : MachineState}
    {B hc hp hl : Word} {S lo hi : Word} {bP bQ cs : List BusBlock} {b : BusBlock}
    (hlim : env.stackLimit.toNat + 544 ≤ top.toNat)
    (hS : SFc env top ret regs m MT B hc hp hl cs.length M)
    (vP : VF env (env.next MT).toNat M (hP top) (hQ top) (hC top) (hP top) bP)
    (vQ : VF env (env.next MT).toNat M (hP top) (hQ top) (hC top) (hQ top) bQ)
    (vC : VB env (env.next MT).toNat M (hP top) (hQ top) (hC top) (hC top) cs)
    (hnc : cs.length < (vecCap M (hC top)).toNat) (hSe : S = vecPtr M (hC top) + BitVec.ofNat 64 (48 * cs.length))
    (eS : S.toNat = (vecPtr M (hC top)).toNat + 48 * cs.length)
    (hrd : ∀ x : Word, (x.toNat < S.toNat ∨ S.toNat + 48 ≤ x.toNat) → M6.getMem x = M.getMem x)
    (hn6 : env.next M6 = env.next M)
    (hco : CoordsIn lo hi M (hD top) b.coordinates) (hlo : (env.next MT).toNat ≤ lo.toNat)
    (hhi : hi.toNat ≤ (env.next M).toNat)
    (hbP : (vecCap M (hP top)).toNat = 0 ∨ bufHi M (hP top) ≤ lo.toNat)
    (hbQ : (vecCap M (hQ top)).toNat = 0 ∨ bufHi M (hQ top) ≤ lo.toNat) (hbC : bufHi M (hC top) ≤ lo.toNat)
    (w0 : M6.getMem S = M.getMem (hD top)) (w8 : M6.getMem (S + 8#64) = M.getMem (hD top + 8#64))
    (w16 : M6.getMem (S + 16#64) = M.getMem (hD top + 16#64))
    (w24 : M6.getMem (S + 24#64) = BitVec.ofNat 64 b.logRows) (w32 : M6.getMem (S + 32#64) = BitVec.ofNat 64 b.rows)
    (w40 : M6.getMem (S + 40#64) = BitVec.ofNat 64 b.owner) :
    VF env (env.next MT).toNat M6 (hP top) (hQ top) (hC top) (hP top) bP ∧
      VF env (env.next MT).toNat M6 (hP top) (hQ top) (hC top) (hQ top) bQ ∧
      VB env (env.next MT).toNat M6 (hP top) (hQ top) (hC top) (hC top) (cs ++ [b]) ∧
      ∀ c : Word, 18446744073709551072 ≤ c.toNat → M6.getMem (top + c) = M.getMem (top + c) := by
  obtain ⟨hM, -, -, -, -, iP, iQ, iC, -, dPC, dQC⟩ := hS
  have hlay := env.layout
  have hnx := hM.1.2.1
  have hbig := (env.next M).isLt
  obtain ⟨-, gC, -⟩ := iC.buf.resolve_left (by omega)
  unfold bufHi at gC hbC hbP hbQ
  have hSt : S.toNat + 48 ≤ (vecPtr M (hC top)).toNat + 48 * (vecCap M (hC top)).toNat := by
    rw [eS]; have := Nat.mul_le_mul_left 48 (show cs.length + 1 ≤ (vecCap M (hC top)).toNat by omega); omega
  have hfr : ∀ c : Word, 18446744073709551072 ≤ c.toNat → M6.getMem (top + c) = M.getMem (top + c) := fun c h1 =>
    hrd _ (.inr (by have := c.isLt; rw [BitVec.toNat_add]; omega))
  obtain ⟨⟨cP, pP, lP⟩, ⟨cQ, pQ, lQ⟩, ⟨cC, pC, -⟩⟩ := hdr_eq (M := M) (M' := M6) fun c h1 _ => hfr c h1
  have hoff : ∀ x : Word, Off3 M (hP top) (hQ top) (hC top) x → Off3 M6 (hP top) (hQ top) (hC top) x :=
    fun x h => (off3_congr cP pP cQ pQ cC pC).2 h
  have hk : ∀ x : Word, x.toNat < (env.next M).toNat → Off3 M (hP top) (hQ top) (hC top) x →
      M6.getMem x = M.getMem x := fun x _ ⟨_, _, o3⟩ => hrd x (by unfold InB bufHi at o3; omega)
  have hn : (env.next M).toNat ≤ (env.next M6).toNat := by rw [hn6]
  have cell : ∀ {h : Word} {n : Nat} {bs : List BusBlock}, VI env (env.next MT).toNat M (hP top) (hQ top) (hC top) h n →
      bs.length ≤ n → ((vecCap M h).toNat = 0 ∨ (vecCap M (hC top)).toNat = 0 ∨
        bufHi M h ≤ (vecPtr M (hC top)).toNat ∨ bufHi M (hC top) ≤ (vecPtr M h).toNat) →
      ∀ j, j < bs.length → ∀ o, o < 6 →
        M6.getMem (vecPtr M h + BitVec.ofNat 64 (48 * j) + BitVec.ofNat 64 (8 * o)) =
          M.getMem (vecPtr M h + BitVec.ofNat 64 (48 * j) + BitVec.ofNat 64 (8 * o)) := by
    intro h n bs hv hl hd j hj o ho
    obtain ⟨e, -⟩ := VI.word_lt (j := j) hv (by omega) ho
    obtain ⟨-, hlt, -⟩ := BuildLayoutT.VI.blk_lt hv (show j < n by omega)
    have hcn := hv.2.1
    unfold bufHi at hd hlt
    refine hrd _ ?_
    rw [e]
    rcases hd with h0 | h0 | h0 | h0 <;> omega
  refine ⟨⟨by rw [lP]; exact vP.1, VB.move vP.2 (fun j hj o ho => by
      rw [pP]; exact cell iP vP.1.ge dPC j hj o ho) hk hn fun x _ => hoff x⟩,
    ⟨by rw [lQ]; exact vQ.1, VB.move vQ.2 (fun j hj o ho => by
      rw [pQ]; exact cell iQ vQ.1.ge dQC j hj o ho) hk hn fun x _ => hoff x⟩, fun j hj => ?_, hfr⟩
  rw [List.length_append, List.length_singleton] at hj
  by_cases hjn : j < cs.length
  · rw [List.getElem_append_left hjn]
    refine (vC j hjn).move' (fun o ho => ?_) hk hn fun x _ => hoff x
    rw [pC]
    obtain ⟨e, -⟩ := VI.word_lt (j := j) iC hjn ho
    exact hrd _ (.inl (by rw [e, eS]; omega))
  · obtain rfl : j = cs.length := by omega
    rw [List.getElem_concat_length, pC, ← hSe]
    refine ⟨⟨lo, hi, hlo, by omega, coordsIn_move hco (fun j hj => ?_) fun x h1 _ => hrd x (.inr (by omega)),
      fun x h1 _ => hoff x ?_⟩, w24, w32, w40⟩
    · rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
      · rw [show BitVec.ofNat 64 (8 * 0) = 0#64 from rfl, BitVec.add_zero, BitVec.add_zero]; exact w0
      · exact w8
      · exact w16
    · refine ⟨fun ⟨a1, a2⟩ => ?_, fun ⟨a1, a2⟩ => ?_, fun ⟨a1, a2⟩ => ?_⟩ <;> unfold bufHi at a2 <;> omega
    · rfl

/-- **The six stores' words** of a `BusBlock` at `S`. -/
theorem chain_reads {M M6 : MachineState} {S : Word} (a b c d e f : Word) (hS : S.toNat + 48 < 2 ^ 64)
    (h6 : M6 = (((((M.setMem (S + 32#64) a).setMem (S + 40#64) b).setMem S c).setMem (S + 8#64) d).setMem
      (S + 16#64) e).setMem (S + 24#64) f) :
    M6.getMem S = c ∧ M6.getMem (S + 8#64) = d ∧ M6.getMem (S + 16#64) = e ∧ M6.getMem (S + 24#64) = f ∧
      M6.getMem (S + 32#64) = a ∧ M6.getMem (S + 40#64) = b := by
  subst h6
  have e8 : (S + 8#64).toNat = S.toNat + 8 := toNat_add_ofNat (by omega)
  have e16 : (S + 16#64).toNat = S.toNat + 16 := toNat_add_ofNat (by omega)
  have e24 : (S + 24#64).toNat = S.toNat + 24 := toNat_add_ofNat (by omega)
  have e32 : (S + 32#64).toNat = S.toNat + 32 := toNat_add_ofNat (by omega)
  have e40 : (S + 40#64).toNat = S.toNat + 40 := toNat_add_ofNat (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    repeat (first | rw [MachineState.getMem_setMem_eq] | rw [StateDerivedT.get_ne (by omega)])

/-- **Table `k`'s tag** in its buffer, read in a memory agreeing below `NEXT`. -/
theorem owner_word {M X MT : MachineState} {top ret : Word} {regs : Reg → Word} {m : MachineState}
    {B hc hp hl : Word} {nC k : Nat} (hS : SFc env top ret regs m MT B hc hp hl nC M) (hk : k < 6)
    (hK : Kb (env.next M).toNat M X) :
    X.getMem (B + BitVec.ofNat 64 (80 * k) + 72#64) = BitVec.ofNat 64 (tablesRust.getD k default).opcode := by
  obtain ⟨hT, hw, -, hB, hn, hK0⟩ := hS.2.2.2.2.1
  have hBlt : B.toNat + 480 < 2 ^ 64 := hw.lt
  have e : B + BitVec.ofNat 64 (80 * k) + 72#64 = B + BitVec.ofNat 64 (80 * k + 72) := by
    rw [BitVec.add_assoc, BitVec.ofNat_add]
  have et : (B + BitVec.ofNat 64 (80 * k + 72)).toNat = B.toNat + 80 * k + 72 := toNat_add_ofNat (by omega)
  rw [e, hK _ (by omega), hK0 _ (by omega), (hT k hk).2.2, opcode_eq k hk]

theorem take_succ_map {α β : Type} (g : α → β) {l : List α} {j : Nat} (d : α) (h : j < l.length) :
    (l.take (j + 1)).map g = (l.take j).map g ++ [g (l.getD j d)] := by
  rw [List.take_add_one, List.getElem?_eq_getElem h, List.map_append]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

end Rv64mc.Proof.Layout.BuildLayoutF
