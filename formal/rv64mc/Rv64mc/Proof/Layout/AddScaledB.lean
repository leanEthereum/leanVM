/-
  Rv64mc.Proof.Layout.AddScaledB

  `Form::add_scaled` (163) never aborts where the heap at entry holds `asBudget f os` (`AddScaledBudgetB`): its
  functional contract (`AddScaledF.SpecF`) with no stopping set, under `PreB`, `PreF` and `Fits`. Only the insertion
  allocates (`clone`, `grow_one`), at most `insCharge f os` per term of `other`; the outer loop's invariant `OInvB`
  is `OInvF` with `NEXT` at most `t` charges past the entry's after `t` terms.

  Each pass runs `AddScaledF`'s parts that do not allocate at a lower heap end (`AddScaledLowerB`): the search and
  the term at the index (`searchF`, `at108F`, `at116F`) at `NEXT₀ + t charges`, the move and the stores (`moveF`,
  `storeF`) at `NEXT₀ + (t + 1) charges`, so each part's frame bounds `NEXT` with nothing re-proved. The insertion
  is `AddScaledInsB.insB`, at `env`, with the clone's length at most `monoBound` (`mono_foldl_step`) and `grow_one`'s
  capacity, the terms when full, at most `f`'s and `os`'s (`length_foldl_step`).

  ## Main definitions

  * `PreB`, `SpecB`, `OInvB`, `ExtraB`

  ## Main results

  * `outerB`, `totalB`, `total`, `preB_lower`, `within`
-/

import Rv64mc.Proof.Layout.AddScaledInsB
import Rv64mc.Proof.Layout.AddScaledLowerB
import Rv64mc.Proof.Layout.AddScaledBudgetB

namespace Rv64mc.Proof.Layout.AddScaledB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Spec.Layout
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (BufT RawVecT VecT)
open Rv64mc.Proof.Runtime.MemcmpT (MemcmpSpecT)
open Rv64mc.Proof.Runtime.MemmoveT (MemmoveSpecT)
open Rv64mc.Proof.Layout.FormReprT
open Rv64mc.Proof.Layout.PairT (KeptOrFresh)
open Rv64mc.Proof.Layout.AddScaledSearchT (SKeep inWin_word sh40 sh40' termT)
open Rv64mc.Proof.Layout.AddScaledT
open Rv64mc.Proof.Layout.AddScaledVals
open Rv64mc.Proof.Layout.AddScaledF
open Rv64mc.Proof.Layout.AddScaledInsB (CloneBF MulW GrowW insB)
open Rv64mc.Proof.Layout.AddScaledLowerB
open Rv64mc.Proof.Layout.AddScaledBudgetB
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)
open Rv64mc.Proof.Runtime.GrowOne (rvCapAt_eq rvPtrAt_eq)
open Rv64mc.Gen.Verifier.Layout.Form.AddScaled (Link tmpl)
open LeanVM.Protocol.Verifier (Form)
open LeanVM.Parameters (E)

/-- **The precondition with no abort**: `PreF`, and the heap at entry holding `asBudget f os`. -/
def PreB (env : Env) (f : Form) (os : List (List Nat × E)) (w : E) (lo lo2 hi2 : Word) (regs : Reg → Word)
    (m : MachineState) : Prop :=
  PreF env f os w lo lo2 hi2 regs m ∧ Fits env (fun _ _ => asBudget f os) regs m

/-- **`Form::add_scaled` with no abort**, computing `addScaledRust`. -/
def SpecB (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ f os w lo lo2 hi2, HoldsT env p i need (PreB env f os w lo lo2 hi2) (PostF env f os w lo) OutT

/-- **The outer loop's head with no abort**: `OInvF`, `NEXT` at most one `insCharge` past the entry's per term
    taken. -/
def OInvB (env : Env) (m : MachineState) (top ret : Word) (regs : Reg → Word) (f : Form)
    (os : List (List Nat × E)) (w : E) (lo : Word) (k : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  OInvF env m top ret regs f os w lo k R M ∧
    (env.next M).toNat ≤ (env.next m).toNat + ((regs .x12).toNat - (k + 1)) * insCharge f os

variable {env : Env}

/-- The insertion's bounds: the clone at most `monoBound` words, the terms before it fewer than `f`'s and
    `os`'s. -/
theorem ins_bounds {f : Form} {os : List (List Nat × E)} {wt : E} {t : Nat} {acc : List (List Nat × E)}
    {mo : List Nat} {c : E} {w n : Nat} (ht : t < os.length) (hw : w ≤ n) (hal : acc.length = n)
    (hacc : acc.insertIdx w (mo, c) = (os.take (t + 1)).foldl (AddScaledF.step wt) f.terms) :
    mo.length ≤ monoBound f os ∧ n + 1 ≤ f.terms.length + os.length := by
  have hle : w ≤ acc.length := by omega
  refine ⟨?_, ?_⟩
  · have hmem : (mo, c) ∈ (os.take (t + 1)).foldl (AddScaledF.step wt) f.terms := by
      rw [← hacc]; exact (List.mem_insertIdx hle).2 (.inl rfl)
    exact mono_foldl_step wt _ _ (fun x hx => le_monoBound (.inl hx))
      (fun y hy => le_monoBound (.inr (List.mem_of_mem_take hy))) _ hmem
  · have h1 := length_foldl_step wt (os.take (t + 1)) f.terms
    rw [← hacc] at h1
    simp only [List.length_insertIdx, hle, ↓reduceIte, List.length_take] at h1
    omega

set_option rv_sym.heap true in
/-- **The outer loop with no abort**, from its head (25, pc 50) to the return. -/
theorem outerB {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needM needE needC needG needV : Nat} (hnM : 144 + needM ≤ need) (hnE : 144 + needE ≤ need)
    (hnC : 144 + needC ≤ need) (hnG : 144 + needG ≤ need) (hnV : 144 + needV ≤ need)
    (hcmp : ∀ H, MemcmpSpecT (env.lowerHeap H) p L.memcmp.idx needM)
    (hmulT : ∀ H, Field.EMulT.specT (env.lowerHeap H) p L.mul.idx needE)
    (hmul : MulW env p L.mul.idx needE) (hcl : CloneBF env p L.clone.idx needC)
    (hgo : GrowW env p L.growOne.idx needG) (hmv : ∀ H, MemmoveSpecT (env.lowerHeap H) p L.memmove.idx needV)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {f : Form} {os : List (List Nat × E)} {wt : E} {lo lo2 hi2 : Word}
    (hk : ∀ r' m', HoldsT.post env (PostF env f os wt lo) OutT ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hA : Args env m top regs)
    (hO : OthV env lo2 hi2 (regs .x10) (regs .x11) m os) (hlen : (regs .x12).toNat = os.length)
    (hlo0 : lo.toNat ≤ (env.next m).toNat) (hfit : (env.next m).toNat + asBudget f os ≤ env.heapEnd.toNat) :
    ∀ k R M, OInvB env m top ret regs f os wt lo k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 50, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) (OInvB env m top ret regs f os wt lo) fun k R M hI ih => ?_
  have hlay := env.layout
  obtain ⟨hOI, hNM⟩ := hI
  obtain ⟨h2, h18, h23, h24, h22, t, htk, h19, hM, hF, hkf, hSV, hwt⟩ := id hOI
  have ht : t < os.length := by omega
  obtain ⟨hstk, hW, -, -, -, -, hsrc, -, -, -⟩ := id hA
  have hsrc' : (regs .x11).toNat ≥ 0x10000000 ∧ (regs .x11).toNat + 40 * (regs .x12).toNat ≤ (env.next m).toNat := by
    rcases hsrc with h | ⟨h1, h2, -⟩
    · omega
    · unfold Env.Live at h2; omega
  have hnm := hM.2.1.1
  have hnx := hM.2.1.2.1
  have hW1 := hW.heapEnd_le
  rw [show (regs .x12).toNat - (k + 1) = t by omega] at hNM
  -- the heap after `t` and `t + 1` insertions
  have hb1 : (t + 1) * insCharge f os ≤ asBudget f os := Nat.mul_le_mul_right _ (by omega)
  have hGi : growCharge f os ≤ insCharge f os := by unfold insCharge; omega
  have hN01 : (t + 1) * insCharge f os = t * insCharge f os + insCharge f os := Nat.succ_mul _ _
  have hN1E : (env.next m).toNat + (t + 1) * insCharge f os ≤ env.heapEnd.toNat := by omega
  have hG63 : growCharge f os < 2 ^ 62 := by omega
  have e0 : (BitVec.ofNat 64 ((env.next m).toNat + t * insCharge f os)).toNat =
      (env.next m).toNat + t * insCharge f os := by rw [BitVec.toNat_ofNat]; omega
  have e1 : (BitVec.ofNat 64 ((env.next m).toNat + (t + 1) * insCharge f os)).toNat =
      (env.next m).toNat + (t + 1) * insCharge f os := by rw [BitVec.toNat_ofNat]; omega
  set E0 := env.lowerHeap (BitVec.ofNat 64 ((env.next m).toNat + t * insCharge f os)) with hE0
  set E1 := env.lowerHeap (BitVec.ofNat 64 ((env.next m).toNat + (t + 1) * insCharge f os)) with hE1
  have he0 : E0.heapEnd.toNat = (env.next m).toNat + t * insCharge f os := by
    rw [hE0, Env.lowerHeap_heapEnd (by rw [e0]; omega), e0]
  have he1 : E1.heapEnd.toNat = (env.next m).toNat + (t + 1) * insCharge f os := by
    rw [hE1, Env.lowerHeap_heapEnd (by rw [e1]; omega), e1]
  have hnx0 : (env.next m).toNat ≤ env.heapEnd.toNat := by omega
  have hA0 : Args E0 m top regs := args_lower hA hnx0 (by rw [e0]; omega)
  have hA1 : Args E1 m top regs := args_lower hA hnx0 (by rw [e1]; omega)
  have hk0 : ∀ r' m', HoldsT.post E0 (PostF E0 f os wt lo) OutT ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩ := fun r' m' h => hk r' m' (post_raise h)
  have hk1 : ∀ r' m', HoldsT.post E1 (PostF E1 f os wt lo) OutT ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩ := fun r' m' h => hk r' m' (post_raise h)
  -- back to the loop's head
  have hback : 0 < k → ∀ R' M', OInvF env m top ret regs f os wt lo (k - 1) R' M' →
      (env.next M').toNat ≤ (env.next m).toNat + (t + 1) * insCharge f os →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 50, ret, top⟩ :: rest, R', M'⟩ := fun hk0 R' M' h hn =>
    ih (k - 1) R' M' (by omega) ⟨h, by rw [show (regs .x12).toNat - (k - 1 + 1) = t + 1 by omega]; exact hn⟩
  have h50_0 : 0 < k → ∀ R' M', OInvF E0 m top ret regs f os wt lo (k - 1) R' M' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 50, ret, top⟩ :: rest, R', M'⟩ := fun hk0 R' M' h => by
    obtain ⟨-, -, -, -, -, -, -, -, hM', -⟩ := id h
    have hn : (env.next M').toNat ≤ _ := hM'.2.1.2.1
    rw [he0] at hn
    exact hback hk0 R' M' (oInvF_raise h) (by omega)
  have h50_1 : 0 < k → ∀ R' M', OInvF E1 m top ret regs f os wt lo (k - 1) R' M' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 50, ret, top⟩ :: rest, R', M'⟩ := fun hk0 R' M' h => by
    obtain ⟨-, -, -, -, -, -, -, -, hM', -⟩ := id h
    have hn : (env.next M').toNat ≤ _ := hM'.2.1.2.1
    rw [he1] at hn
    exact hback hk0 R' M' (oInvF_raise h) hn
  -- the pass's state at `E0`
  have hM0 : MemOk E0 m top ret regs M := memOk_lower hM (by rw [e0]; exact hNM)
  have hF0 : FormT E0 M (regs .x10) := formT_lower hF (self_placed hA hnm) hnx (by rw [e0]; exact hNM)
  have hoe : R .x19 = regs .x11 + BitVec.ofNat 64 (40 * t) :=
    BitVec.eq_of_toNat_eq (by rw [h19, toNat_add_ofNat (by omega)])
  have hVo : VecT E0 M (R .x19) 8 := hoe ▸ oth_terms hA0 hM0 t (by omega)
  have e40o : (R .x19 + 40#64).toNat = (regs .x11).toNat + 40 * (t + 1) := by rw [toNat_add_ofNat (by omega)]; omega
  have hlo : lo.toNat ≤ (env.next M).toNat := le_trans hlo0 hnm
  have hstore := fun (acc : List (List Nat × E)) (mo : List Nat) (c : E) =>
    storeF (env := E1) (acc := acc) (mo := mo) (c := c) hp hk1 hA1 (k := k) (t := t) hlen h50_1
  have h232 : ∀ (acc : List (List Nat × E)) (mo : List Nat) (c : E) (R' : Reg → Word) (M' : MachineState)
      (P n T : Word) (j : Nat),
      R' .x2 = top + 18446744073709551472#64 → R' .x18 = regs .x10 → R' .x23 = 1#64 → R' .x24 = P → R' .x25 = n →
      R' .x21 = T → R' .x22 = R .x22 → R' .x26 = R .x19 + 40#64 →
      T.toNat = P.toNat + 40 * j → j ≤ n.toNat →
      MemOk E1 m top ret regs M' → KeptOrFresh E1 m M' (regs .x10) → VecT E1 M' (regs .x10) 40 →
      M'.getMem (regs .x10 + 8#64) = P → M'.getMem (regs .x10 + 16#64) = n →
      n.toNat < (M'.getMem (regs .x10)).toNat →
      GapT E1 M' P n.toNat j → VecT E1 M' (top + 18446744073709551488#64) 8 →
      GapV E1 lo (regs .x10) M' acc j → CloneV E1 lo (regs .x10) M' (top + 18446744073709551488#64) mo →
      R' .x19 = (Model.limbs c).1 → R' .x20 = (Model.limbs c).2 → acc.length = n.toNat →
      acc.insertIdx j (mo, c) = (os.take (t + 1)).foldl (AddScaledF.step wt) f.terms → WtOk M' top wt →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 232, ret, top⟩ :: rest, R', M'⟩ :=
    fun acc mo c R' M' P n T j k2 k18 k23 k24 k25 k21 k22 k26 hT hj hM' hkf' hV hP hn hcap hgap hC hGV hCV h19' h20'
      hal hacc hwt' =>
      hstore acc mo c R' M' P n T j k2 k18 k23 k24 k25 k21 (by rw [k22]; exact h22)
        (by rw [k26]; exact e40o) htk hT hj hM' hkf' hV hP hn hcap hgap hC hGV hCV h19' h20' hal hacc hwt'
  have e128 := CloneFormsT.es (top := top) (c := 18446744073709551488#64) (k := 128) rfl (by omega)
  have h174 : ∀ (R' : Reg → Word) (M' : MachineState) (o' n w : Word),
      R' .x2 = top + 18446744073709551472#64 → R' .x18 = regs .x10 → R' .x19 = o' → R' .x23 = 1#64 → R' .x25 = n →
      R' .x27 = w → R' .x21 = w <<< 3 → R' .x8 = w <<< 5 → R' .x22 = R .x22 → R' .x26 = R .x19 + 40#64 →
      R' .x12 = M'.getMem (o' + 16#64) →
      w.toNat ≤ n.toNat → MemOk E0 m top ret regs M' → KeptOrFresh E0 m M' (regs .x10) →
      FormT E0 M' (regs .x10) →
      M'.getMem (regs .x10 + 16#64) = n → VecT E0 M' o' 8 → InWin E0 o' 40 →
      ∀ (acc : List (List Nat × E)) (mo : List Nat) (co : E),
      SelfV E0 lo (regs .x10) M' acc → lo.toNat ≤ (E0.next M').toNat → TermIn lo2 hi2 M' o' (mo, co) →
      hi2.toNat ≤ (E0.next M').toNat → (∀ i ∈ mo, i < 2 ^ 64) → acc.length = n.toNat →
      acc.insertIdx w.toNat (mo, wt * co) = (os.take (t + 1)).foldl (AddScaledF.step wt) f.terms →
      WtOk M' top wt → o'.toNat + 40 ≤ (E0.next M').toNat →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 174, ret, top⟩ :: rest, R', M'⟩ :=
    fun R' M' o' n w k2 k18 k19 k23 k25 k27 k21 k8 k22 k26 k12 hw hM' hkf' hF' hn ho hoW acc mo co hSV' hlo' hO'
      hhi2 hbd hal hacc hwt' hoN => by
      obtain ⟨hmo, hnl⟩ := ins_bounds ht hw hal hacc
      have hN' : (env.next M').toNat ≤ _ := hM'.2.1.2.1
      rw [he0] at hN'
      have hic : insCharge f os = 8 * monoBound f os + 7 + growCharge f os := rfl
      refine insB (env := env) (acc := acc) (mo := mo) (co := co) (t := t) (G := growCharge f os)
        (N1 := (env.next m).toNat + (t + 1) * insCharge f os) hp hL hnC hnE hnG hcl hmul hgo hneed hA hN1E hG63
        (fun R'' M'' n' w' j2 j18 j23 j25 j27 j21 j8 j22 j26 hw' hM'' hkf'' hF'' hn' hcap' hC'' hSV'' hlo'' hCV''
            h19'' h20'' hal'' hacc'' hwt'' hN'' =>
          moveF (env := E1) (acc := acc) (mo := mo) (c := wt * co) (t := t) hp hL hnV (hmv _) hneed hA1
            (h232 acc mo (wt * co)) R'' M'' n' w' j2 j18 j23 j25 j27 j21 j8 j22 j26 hw'
            (memOk_lower hM'' (by rw [e1]; exact hN'')) hkf''
            (formT_lower hF'' (self_placed hA hM''.2.1.1) hM''.2.1.2.1 (by rw [e1]; exact hN'')) hn' hcap'
            (Runtime.WinB.VecT.lower hC'' (.inr (by rw [e128]; omega)) hM''.2.1.2.1 (by rw [e1]; exact hN''))
            hSV'' hlo'' hCV'' h19'' h20'' hal'' hacc'' hwt'')
        R' M' o' n w k2 k18 k19 k23 k25 k27 k21 k8 k22 k26 k12 hw (memOk_raise hM') hkf' (formT_raise hF') hn
        (vecT_raise ho) hoW.raise hSV' hlo' hO' hhi2 hbd hal hacc hwt' hoN ?_ ?_
      · omega
      · unfold growCharge; omega
  have h116 := at116F (env := E0) hp hL hnM hnE (hcmp _) (hmulT _) hk0 hneed hA0 (t := t) (o := R .x19)
    (e := R .x22) hO hlen ht h50_0 h174
  have h108 := at108F (env := E0) hp hA0 (k := k) (t := t) (o := R .x19) (e := R .x22) hO hlen ht h116 h174
  have hOt : TermIn lo2 hi2 M (R .x19) os[t] := by rw [hoe]; exact oth_term hA hM hO hlen ht
  obtain ⟨hlenA, -, -, -, -⟩ := selfV_parts hSV
  rw [vecLen_eq] at hlenA
  exact AddScaledSearchF.searchF (env := E0) hp (show (env.next M).toNat ≤ 0x78000000 by omega) hA0.2.1.heapEnd_le
    hW.nextAddr_ge hF0 hVo (monos_of_selfV hSV)
    (by rw [List.length_map]; exact hlenA) (ovals_of hOt (hO.2.2.1 _ (List.getElem_mem ht)))
    (fun R' hK h27 => h108 R' M hK (by
        rw [h27, partitionPoint_map, hlenA]; exact Model.partitionPointRust_le _ _) h19 htk h22 hM0 hF0 hkf hSV hlo
      hwt (by rw [h27, partitionPoint_map])) R h2 h18 rfl rfl h23 h24

/-! ## The entry -/

/-- `PreB`'s conjuncts past `PreT`. -/
def ExtraB (env : Env) (f : Form) (os : List (List Nat × E)) (w : E) (lo lo2 hi2 : Word) (regs : Reg → Word)
    (m : MachineState) : Prop :=
  ExtraF env f os w lo lo2 hi2 regs m ∧ Fits env (fun _ _ => asBudget f os) regs m

set_option rv_sym.heap true in
/-- **`Form::add_scaled` with no abort**, its extra precondition sealed. -/
theorem totalB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needM needE needC needG needV : Nat} (hnM : 144 + needM ≤ need) (hnE : 144 + needE ≤ need)
    (hnC : 144 + needC ≤ need) (hnG : 144 + needG ≤ need) (hnV : 144 + needV ≤ need)
    (hcmp : ∀ H, MemcmpSpecT (env.lowerHeap H) p L.memcmp.idx needM)
    (hmulT : ∀ H, Field.EMulT.specT (env.lowerHeap H) p L.mul.idx needE)
    (hmul : MulW env p L.mul.idx needE) (hcl : CloneBF env p L.clone.idx needC)
    (hgo : GrowW env p L.growOne.idx needG) (hmv : ∀ H, MemmoveSpecT (env.lowerHeap H) p L.memmove.idx needV)
    (f : Form) (os : List (List Nat × E)) (w : E) (lo lo2 hi2 : Word) :
    HoldsT env p i need (fun regs m => PreT env regs m ∧ Hide (ExtraB env f os w lo lo2 hi2 regs m))
      (PostF env f os w lo) OutT := by
  rv_autoT hp stop [50, 324] with [hL]
  all_goals
    have hlay := env.layout
    have hlim : env.stackLimit.toNat + 144 ≤ top.toNat := by omega
    obtain ⟨hM0, hn0, hk0⟩ := saved_ok (ret := ret) (regs := regs) hlim hpre_5 hpre_4
    have hA : Args env m top regs := ⟨hlim, hpre_21, hpre_20, hpre_2, ⟨⟨hpre_6, ⟨hpre_7, hpre_8, hpre_9, hpre_10⟩,
      hpre_11⟩, hpre_12⟩, ⟨hpre_13, hpre_14⟩, hpre_15, hpre_16, hpre_17, hpre_18⟩
    have hF : FormT env m (regs .x10) := ⟨⟨hpre_6, ⟨hpre_7, hpre_8, hpre_9, hpre_10⟩, hpre_11⟩, hpre_12⟩
    rw [hpre_2] at hpre_13
    have hkeep : ∀ b : Word, b.toNat < (env.next m).toNat ∨ top.toNat ≤ b.toNat →
        (saved m top ret regs).getMem b = m.getMem b := fun b h => hk0 b (by have := hpre_21.heapEnd_le; omega)
    have hF0 : FormT env (saved m top ret regs) (regs .x10) := hF.keep (by rw [hn0])
      (fun b h1 h2 => hkeep b (by rcases hpre_13 with h | h <;> omega)) fun b h1 h2 => hkeep b (.inl (by
        rcases hF.foot with h | ⟨-, h3, -⟩
        · omega
        · omega))
    have a8 : (regs .x10 + 8#64).toNat = (regs .x10).toNat + 8 := toNat_add_ofNat (by omega)
    have g8 : (saved m top ret regs).getMem (regs .x10 + 8#64) = m.getMem (regs .x10 + 8#64) :=
      hkeep _ (by rcases hpre_13 with h | h <;> omega)
    have g0 : (saved m top ret regs).getMem (regs .x10) = m.getMem (regs .x10) :=
      hkeep _ (by rcases hpre_13 with h | h <;> omega)
    have hkf0 : KeptOrFresh env m (saved m top ret regs) (regs .x10) := .inl ⟨g8, by rw [vecCap_eq, vecCap_eq, g0]⟩
    obtain ⟨⟨hSV0, hlo0, hO, hlen, hw13, hw14⟩, hfit⟩ := hide_iff.1 hpre_19
    have hSV1 : SelfV env lo (regs .x10) (saved m top ret regs) f.terms :=
      selfV_keep hSV0 (fun b hb => hkeep b (.inl hb)) (fun j hj => hkeep _ (by
        rw [toNat_add_ofNat (by omega)]; rcases hpre_13 with h | h <;> omega)) (by rw [hn0])
    have hwt0 : WtOk (saved m top ret regs) top w := by
      refine ⟨?_, ?_⟩
      · simp only [saved]; rw [MachineState.getMem_setMem_eq, hw13]
      · simp only [saved]
        rw [MachineState.getMem_setMem_ne (fun e => by
          have := congrArg BitVec.toNat e
          rw [CloneFormsT.es (top := top) (c := 18446744073709551480#64) (k := 136) rfl (by omega),
            CloneFormsT.es (top := top) (c := 18446744073709551472#64) (k := 144) rfl (by omega)] at this
          omega), MachineState.getMem_setMem_eq, hw14]
    simp only [saved] at hM0 hF0 hkf0 g8 hSV1 hwt0 hn0
  · -- no terms in `other`
    have hos : os = [] := List.eq_nil_of_length_eq_zero (by rw [← hlen, hc]; rfl)
    subst hos
    exact exitF hp hk hA _ _ rfl hM0 hF0 hkf0 hSV1
  · -- into the outer loop
    have hn0' : (regs .x12).toNat ≠ 0 := fun h => hc (BitVec.eq_of_toNat_eq h)
    obtain ⟨hp1, hp2⟩ : (regs .x11).toNat ≥ 0x10000000 ∧ (regs .x11).toNat + 40 * (regs .x12).toNat ≤
        (env.next m).toNat := by
      rcases hpre_15 with h | ⟨h1, h2, -⟩
      · omega
      · unfold Env.Live at h2; omega
    have e40 := sh40' (x := regs .x12) (by omega)
    exact outerB hp hL hnM hnE hnC hnG hnV hcmp hmulT hmul hcl hgo hmv hk hpre_3 hA hO hlen hlo0 hfit
      ((regs .x12).toNat - 1) _ _
      ⟨⟨rfl, rfl, rfl, g8.symm, by simp only [Tactic.rf]; rw [BitVec.toNat_add, e40]; omega, 0, by omega,
        by simp only [Tactic.rf]; omega, hM0, hF0, hkf0, hSV1, hwt0⟩,
        by rw [hn0, show (regs .x12).toNat - ((regs .x12).toNat - 1 + 1) = 0 by omega]; omega⟩

/-- **`Form::add_scaled` with no abort**, with 144 bytes of stack beyond its callees'. -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needM needE needC needG needV : Nat} (hnM : 144 + needM ≤ need) (hnE : 144 + needE ≤ need)
    (hnC : 144 + needC ≤ need) (hnG : 144 + needG ≤ need) (hnV : 144 + needV ≤ need)
    (hcmp : ∀ H, MemcmpSpecT (env.lowerHeap H) p L.memcmp.idx needM)
    (hmulT : ∀ H, Field.EMulT.specT (env.lowerHeap H) p L.mul.idx needE)
    (hmul : MulW env p L.mul.idx needE) (hcl : CloneBF env p L.clone.idx needC)
    (hgo : GrowW env p L.growOne.idx needG) (hmv : ∀ H, MemmoveSpecT (env.lowerHeap H) p L.memmove.idx needV) :
    SpecB env p i need := fun f os w lo lo2 hi2 =>
  Isa.TContract.mono (totalB env p i L hp hL hnM hnE hnC hnG hnV hcmp hmulT hmul hcl hgo hmv f os w lo lo2 hi2)
    (fun _ _ _ _ ⟨⟨he, hs, hst, hn, hP, hal⟩, hw⟩ =>
      ⟨⟨he, hs, hst, hn, ⟨hP.1.1, hide_iff.2 ⟨hP.1.2, hP.2⟩⟩, hal⟩, hw⟩)
    (fun _ _ _ _ _ _ _ h => h) fun _ _ _ _ _ _ _ h => h

/-- `PreB` at the heap end `hE = NEXT + asBudget`: `PreT`'s objects `Placed` (`preT_lower`), the rest reads `NEXT`. -/
theorem preB_lower {f : Form} {os : List (List Nat × E)} {w : E} {lo lo2 hi2 : Word} {need : Nat} {ret top : Word}
    {regs : Reg → Word} {m : MachineState} {hE : Word}
    (h : HoldsT.pre env need (PreB env f os w lo lo2 hi2) ret top regs m)
    (hle : (env.next m).toNat + asBudget f os = hE.toNat) : PreB (env.lowerHeap hE) f os w lo lo2 hi2 regs m := by
  obtain ⟨⟨⟨-, ht⟩, hs, -, hn, ⟨⟨hpre, hrest⟩, hf⟩, -⟩, -⟩ := h
  have hf' : (env.next m).toNat + asBudget f os ≤ env.heapEnd.toNat := hf
  have hhE : hE.toNat ≤ env.heapEnd.toNat := by omega
  refine ⟨⟨preT_lower (H := hE) hpre (by rw [ht]; omega) hn (by omega), hrest⟩, ?_⟩
  unfold Fits
  rw [Env.lowerHeap_heapEnd hhE]
  exact Nat.le_of_eq hle

/-- **`add_scaled`'s heap use**: `NEXT` at most `asBudget f os` higher (`HoldsT.within`). -/
theorem within {p : Lprog (Op Reg) Reg} {i need : Nat} (h : SpecB env p i need)
    (hl : ∀ hE, SpecB (env.lowerHeap hE) p i need) (f : Form) (os : List (List Nat × E)) (w : E) (lo lo2 hi2 : Word) :
    HoldsT env p i need (PreB env f os w lo lo2 hi2)
      (fun regs m r' m' => PostF env f os w lo regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + asBudget f os) OutT :=
  HoldsT.within (Pre := fun e => PreB e f os w lo lo2 hi2) (Post' := fun hE => PostF (env.lowerHeap hE) f os w lo)
    (B := fun _ _ => asBudget f os) (h f os w lo lo2 hi2) (fun hE => hl hE f os w lo lo2 hi2)
    fun _ _ _ _ _ h hE => preB_lower h hE

end Rv64mc.Proof.Layout.AddScaledB

/-- info: 'Rv64mc.Proof.Layout.AddScaledB.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Layout.AddScaledB.total
