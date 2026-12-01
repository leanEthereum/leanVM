/-
  Rv64mc.Proof.Bus.TableSumcheckW.Head.Defs

  What the head parts of `table_sumcheck`'s functional proof (instructions 29 to 203) share: the entry's values read
  at a later memory. Every memory a part reaches keeps what lies below the entry's `NEXT` and, outside `Out`, at or
  above `top` (`keep_m`), so the entry's heights (`ht_read`) and proof stay; the transcript at `tc` is rebuilt in a
  later memory from its own words, kept at or above `top`, and the entry's proof (`trF_keep`).

  ## Main results

  * `tr_eq`, `keep_m`, `heapKept`, `trF_keep`, `heights_len`, `tables_len`, `ht_read`, `max_take_succ`
-/

import Rv64mc.Proof.Bus.TableSumcheckW.FDefs
import Rv64mc.Proof.Bus.TableSumcheckT
import Rv64mc.Proof.Transcript.SumcheckW
import Rv64mc.Proof.Runtime.FromElemOptW
import Rv64mc.Proof.Runtime.FromElemEW
import Rv64mc.Proof.Bus.GkrW.Layer
import Rv64mc.Proof.Multilinear.MultilinearEvalEW.Vals

namespace Rv64mc.Proof.Bus.TableSumcheckW.Head

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Bus.TableSumcheckT (Ctx BaseM tr Out keep_low)
open Rv64mc.Spec.Bus

variable {env : Env} {a : Arg} {ret top : Word} {regs : Reg → Word} {m M X : MachineState}

/-- The transcript's address the spec reads is the stack word `tr`. -/
theorem tr_eq (hx2 : regs .x2 = top) : TableSumcheck.transcript regs m = tr m top := by
  unfold TableSumcheck.transcript TableSumcheck.arg
  rw [hx2]

/-- **The entry's words a later memory keeps**: below the entry's `NEXT`, and at or above `top` outside `Out`. -/
theorem keep_m (hC : Ctx env top regs m) (hx2 : regs .x2 = top) (hlim : env.stackLimit.toNat ≤ top.toNat)
    (hB : BaseM env ret top regs m M) {b : Word}
    (hb : b.toNat < (env.next m).toNat ∨ top.toNat ≤ b.toNat ∧ ¬ Out regs m b) : M.getMem b = m.getMem b := by
  rcases hb with hb | ⟨hb, ho⟩
  · exact keep_low hC hx2 hB (le_trans hB.1.1.1 hB.1.1.2.1) hlim hb
  · exact hB.1.1.getMem_above hlim hb ho

/-- The heap below the entry's `NEXT` kept. -/
theorem heapKept (hC : Ctx env top regs m) (hx2 : regs .x2 = top) (hlim : env.stackLimit.toNat ≤ top.toNat)
    (hB : BaseM env ret top regs m M) : HeapKept env m M :=
  ⟨hB.1.1.1, fun _ hb => keep_m hC hx2 hlim hB (.inl hb)⟩

/-- **The entry's proof kept** by a memory `BaseM` reaches. -/
theorem proof_keeps (hA : PreA env a regs m) (hC : Ctx env top regs m) (hx2 : regs .x2 = top)
    (hlim : env.stackLimit.toNat ≤ top.toNat) (hB : BaseM env ret top regs m M) :
    Keeps m M (proofAddr m (tr m top)) Layouts.Proof.byteSize := by
  obtain ⟨⟨hP, hq, hap, -, -⟩, -⟩ := hA
  have hT := hP.2.2.2.2.2.2.2.2.2.2.2.1
  rw [tr_eq hx2] at hq hap hT
  rw [hx2] at hq
  have hpa := hT.proof_apart
  rcases hq with hq | hq
  · exact (heapKept hC hx2 hlim hB).keeps hq
  · intro b hb
    refine keep_m hC hx2 hlim hB (.inr ⟨by unfold InRange at hb; omega, fun ho => ?_⟩)
    have hT32 := hC.hT
    have hlt := hC.lts hlim
    unfold Out at ho
    rw [hx2] at ho
    unfold proofAddr at hb hap
    unfold Apart at hap hpa
    unfold InRange at hb
    simp only [Layouts.Proof.byteSize, Layouts.Transcript.byteSize, Layouts.ResultTableEvaluations.byteSize,
      Layouts.Transcript.proof] at hap hpa hb
    rcases ho with ho | ho | ho
    · unfold InRange at ho; omega
    · unfold InRange at ho; simp only [Layouts.Sponge.byteSize] at ho; omega
    · rw [ho, toNat_add_ofNat (by simp only [Layouts.Transcript.stream_offset]; omega)] at hb
      simp only [Layouts.Transcript.stream_offset] at hb
      omega

/-- **The transcript at `tc` kept** by a memory that `BaseM` reaches and that reads as `M` at or above `top`. -/
theorem trF_keep {tc : Model.TState} (hA : PreA env a regs m) (hC : Ctx env top regs m) (hx2 : regs .x2 = top)
    (hlim : env.stackLimit.toNat ≤ top.toNat) (h : TrF env a top m M tc) (hB : BaseM env ret top regs m X)
    (hk : ∀ b : Word, top.toNat ≤ b.toNat → X.getMem b = M.getMem b) : TrF env a top m X tc := by
  have hT32 := hC.hT
  have hlt := hC.lts hlim
  refine ⟨h.1.reproof (by simp only [Layouts.Transcript.byteSize]; omega)
    (fun b hb => hk b (by unfold InRange at hb; omega)) ?_, h.2⟩
  have e : X.getMem (tr m top + BitVec.ofNat 64 Layouts.Transcript.proof) = proofAddr m (tr m top) := hB.2.2
  rw [e, h.2]
  have hT := hA.1.1.2.2.2.2.2.2.2.2.2.2.2.1
  rw [tr_eq hx2] at hT
  exact hT.proof.keep (heapKept hC hx2 hlim hB) (proof_keeps hA hC hx2 hlim hB)

/-- The heights' count. -/
theorem heights_len (hA : PreA env a regs m) : (regs .x14).toNat = a.heights.length := by
  obtain ⟨⟨⟨-, -, ⟨h14, -⟩, hl, -⟩, -⟩, -⟩ := hA
  unfold Env.Live at hl
  have := (env.next m).isLt
  rw [h14, BitVec.toNat_ofNat]
  omega

/-- The tables' count. -/
theorem tables_len (hA : PreA env a regs m) : (regs .x12).toNat = a.tables.length := by
  obtain ⟨⟨⟨⟨h12, -⟩, hl, -⟩, -⟩, -⟩ := hA
  unfold Env.Live at hl
  have := (env.next m).isLt
  rw [h12, BitVec.toNat_ofNat]
  simp only [Layouts.Table.byteSize] at hl
  omega

/-- **A height read at a later memory** is the entry's, its word's value the height (`Bounds`). -/
theorem ht_read (hA : PreA env a regs m) (hC : Ctx env top regs m) (hx2 : regs .x2 = top)
    (hlim : env.stackLimit.toNat ≤ top.toNat) (hB : BaseM env ret top regs m M) {w : Word} {j : Nat}
    (hj : j < a.heights.length) (hw : w.toNat = (regs .x13).toNat + 8 * j) :
    (M.getMem w).toNat = a.heights[j] := by
  obtain ⟨⟨⟨-, -, ⟨-, hU⟩, hl, -⟩, -⟩, hBd, -⟩ := hA
  unfold Env.Live at hl
  have hn := (env.next m).isLt
  have e : w = regs .x13 + BitVec.ofNat 64 (8 * j) := BitVec.eq_of_toNat_eq (by rw [hw, toNat_add_ofNat (by omega)])
  rw [keep_m hC hx2 hlim hB (.inl (by omega)), e]
  have h := hU.2 j (by simpa using hj)
  rw [List.getElem_map] at h
  rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hBd _ (List.getElem_mem hj))]

/-- The running maximum over one more height. -/
theorem max_take_succ (l : List Nat) {j : Nat} (hj : j < l.length) :
    (l.take (j + 1)).foldl max 0 = max ((l.take j).foldl max 0) l[j] :=
  TableSumcheckW.foldl_take_succ max 0 l hj

end Rv64mc.Proof.Bus.TableSumcheckW.Head
