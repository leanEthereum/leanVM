/-
  Rv64mc.Proof.Bus.TableSumcheckW.Mid.Vals

  What a terminal pass's middle of `table_sumcheck` (instructions 349 to 426) carries with values, and the facts its
  three parts share. The values the pass keeps in memory (`VB`: the transcript, the claim, the weights, the rows,
  the accumulator's and the weight's spills) are stated once, at the pass's start (`M0`); every later memory agrees
  with it where they live (`VK`: the heap below `M0`'s `NEXT`, the caller's words at or above `top`, the five frame
  words `vCs`), so they hold there too (`vb_keep`). `VK` is kept by a call writing at most the frame's result slot
  (`vk_call`) and by a store elsewhere (`vk_store`). `termRest_eq` is the mirror's pass once its constraints' `dot`
  returned; `elist_slice`, `row_vals`, `termDataE_move` read the callees' arguments.

  ## Main definitions

  * `Gh`, `vCs`, `VK`, `VB`, `fvals`

  ## Main results

  * `getD_of_lt`, `anchor`, `sret_out`, `vk_refl`, `vk_call`, `vk_store`, `vk_slot`, `vk_slot'`, `forms_t`,
    `vb_keep`, `termRest_eq`, `elist_slice`, `row_vals`, `termDataE_move`
-/

import Rv64mc.Proof.Bus.TableSumcheckW.FDefs
import Rv64mc.Proof.Bus.TableSumcheckT.TD
import Rv64mc.Proof.Layout.FormIdxGlue
import Rv64mc.Proof.Layout.ConstraintsW
import Rv64mc.Proof.Layout.FormEvaluateWE
import Rv64mc.Proof.Multilinear.DotLenT
import Rv64mc.Core.HoldsTComb

namespace Rv64mc.Proof.Bus.TableSumcheckW.Mid

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Spec.Transcript
  Rv64mc.Spec.Runtime
open Rv64mc.Proof.Bus.TableSumcheckT (Ctx BaseM PM tr out_ge)
open Rv64mc.Spec.Bus
open Rv64mc.Proof.Field.ESumFormWE (TermDataE)

set_option hygiene false in
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- The mirror's values a terminal pass carries: the weights, the claim, the transcript's state, the rows and the
    accumulator. -/
structure Gh where
  ws : List E
  claim : E
  tc : Model.TState
  rs : List (List E × List E)
  acc : E × Nat

/-- The frame words holding values: the claim (`sp + 8`, `sp`), the weight's first limb (`sp + 0x78`), the
    accumulator's limbs (`sp + 0x80`, `sp + 0x88`). -/
abbrev vCs : List Word :=
  [18446744073709551288#64, 18446744073709551280#64, 18446744073709551400#64, 18446744073709551408#64,
    18446744073709551416#64]

/-- **`X` agrees with `M0` where the values live**: the heap below `M0`'s `NEXT`, every word at or above `top`, the
    words `vCs` of the frame. -/
def VK (env : Env) (top : Word) (M0 X : MachineState) : Prop :=
  HeapKept env M0 X ∧ (∀ b : Word, top.toNat ≤ b.toNat → X.getMem b = M0.getMem b) ∧
    ∀ c ∈ vCs, X.getMem (top + c) = M0.getMem (top + c)

/-- **The values in memory** at the table `t`: the transcript at `g.tc`, the claim, the weights at `W`, the rows at
    `RP`, the accumulator's limbs and the weight's first limb in the frame. -/
def VB (env : Env) (a : Arg) (top : Word) (regs : Reg → Word) (m : MachineState) (W RP : Word) (t : Nat) (g : Gh)
    (M : MachineState) : Prop :=
  TrF env a top m M g.tc ∧ ClaimF top M g.claim ∧ SliceArgs EListAt M W (regs .x12) (g.ws.map Model.limbs) ∧
    RowsF env M RP g.rs ∧ M.getMem (top + 18446744073709551408#64) = (Model.limbs g.acc.1).1 ∧
    M.getMem (top + 18446744073709551416#64) = (Model.limbs g.acc.1).2 ∧
    M.getMem (top + 18446744073709551400#64) = (Model.limbs (g.ws.getD t 0)).1

variable {env : Env} {ret top : Word} {regs : Reg → Word} {m : MachineState}

theorem getD_of_lt {α : Type} {l : List α} {k : Nat} (d : α) (h : k < l.length) : l.getD k d = l[k] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]

/-- **The entry's heap kept** by a memory `BaseM` reaches. -/
theorem anchor {M : MachineState} (hC : Ctx env top regs m) (hx2 : regs .x2 = top)
    (hlim : env.stackLimit.toNat ≤ top.toNat) (hB : BaseM env ret top regs m M) : HeapKept env m M := by
  have hl := env.layout
  have hf := hB.1.1
  exact HeapKept.of_frame hf (le_trans hf.1 hf.2.1) fun b hb => by
    have := out_ge hC hlim hx2 hb
    have := hf.2.1
    have := hf.1
    omega

/-- A callee's result slot at `sp + 0x90`, as numbers. -/
theorem sret_out {r : Reg → Word} {X : MachineState} (h10 : r .x10 = top + 18446744073709551424#64)
    (hlim : 336 ≤ top.toNat) (b : Word) (hb : SretVecOut r X b) :
    top.toNat - 192 ≤ b.toNat ∧ b.toNat < top.toNat - 168 := by
  have e : (top + 18446744073709551424#64).toNat = top.toNat - 192 := by tn
  simp only [SretVecOut, InRange, Layouts.Vec.byteSize, h10, e] at hb
  omega

theorem vk_refl {M : MachineState} : VK env top M M :=
  ⟨⟨le_refl _, fun _ _ => rfl⟩, fun _ _ => rfl, fun _ _ => rfl⟩

/-- **`VK` across a call** from a stack pointer writing at most the frame's result slot `[sp + 0x90, sp + 0xa8)`. -/
theorem vk_call {M0 Y X : MachineState} {sp : Word} {out' : Word → Prop} (hK : VK env top M0 Y)
    (hf : env.Frame sp out' Y X) (hlim : env.stackLimit.toNat + 336 ≤ top.toNat)
    (hnY : (env.next Y).toNat ≤ env.heapEnd.toNat)
    (hout : ∀ b, out' b → top.toNat - 192 ≤ b.toNat ∧ b.toNat < top.toNat - 168)
    (rd : ∀ b : Word, top.toNat - 336 ≤ b.toNat → ¬ out' b → X.getMem b = Y.getMem b) : VK env top M0 X := by
  obtain ⟨⟨hn, hb⟩, ha, hc⟩ := hK
  have hl := env.layout
  refine ⟨⟨le_trans hn hf.1, fun b hbl => ?_⟩, fun b hbt => ?_, fun c hcm => ?_⟩
  · rw [hf.getMem_below_next hnY (by omega) fun ho => by have := hout b ho; omega]
    exact hb b hbl
  · rw [rd b (by omega) fun ho => by have := hout b ho; omega]
    exact ha b hbt
  · have e : top.toNat - 336 ≤ (top + c).toNat ∧ (top + c).toNat + 200 ≤ top.toNat := by
      simp only [vCs, List.mem_cons, List.not_mem_nil, or_false] at hcm
      rcases hcm with rfl | rfl | rfl | rfl | rfl <;> constructor <;> tn
    obtain ⟨e1, e2⟩ := e
    rw [rd _ e1 fun ho => by have ho' := hout _ ho; omega]
    exact hc c hcm

/-- **`VK` across a store** above `M0`'s `NEXT`, below `top`, at none of the words `vCs`. -/
theorem vk_store {M0 Y : MachineState} {a v : Word} (hK : VK env top M0 Y)
    (hn : env.next (Y.setMem a v) = env.next Y) (h1 : (env.next M0).toNat ≤ a.toNat) (h2 : a.toNat < top.toNat)
    (h3 : ∀ c ∈ vCs, top + c ≠ a) : VK env top M0 (Y.setMem a v) := by
  obtain ⟨⟨hn0, hb⟩, ha, hc⟩ := hK
  refine ⟨⟨by rw [hn]; exact hn0, fun b hbl => ?_⟩, fun b hbt => ?_, fun c hcm => ?_⟩
  · rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]; exact hb b hbl
  · rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]; exact ha b hbt
  · rw [MachineState.getMem_setMem_ne (h3 c hcm)]; exact hc c hcm

/-- A store into the frame at `top + c`, `c` none of `vCs`: `VK` kept. -/
theorem vk_slot {M0 Y : MachineState} {c v : Word} (hK : VK env top M0 Y)
    (hn : env.next (Y.setMem (top + c) v) = env.next Y) (hnx : (env.next M0).toNat ≤ env.heapEnd.toNat)
    (hlim : env.stackLimit.toNat + 336 ≤ top.toNat) (hlo : top.toNat - 336 ≤ (top + c).toNat)
    (hhi : (top + c).toNat < top.toNat) (hc : c ∉ vCs) : VK env top M0 (Y.setMem (top + c) v) := by
  have hl := env.layout
  refine vk_store hK hn (by omega) hhi fun c' hc' e => hc ?_
  rw [(BitVec.add_right_inj top).1 e] at hc'
  exact hc'

/-- `vk_slot` with `NEXT` kept by the store into the frame. -/
theorem vk_slot' {M0 Y : MachineState} {c v : Word} (hK : VK env top M0 Y)
    (hlim : env.stackLimit.toNat + 336 ≤ top.toNat) (hnx : (env.next M0).toNat ≤ env.heapEnd.toNat) (hc : c ∉ vCs)
    (hlo : top.toNat - 336 ≤ (top + c).toNat) (hhi : (top + c).toNat < top.toNat) :
    VK env top M0 (Y.setMem (top + c) v) :=
  vk_slot hK (TableSumcheckT.next_slot hlim hlo) hnx hlim hlo hhi hc

/-- The forms' values of the table `t` on its row's values. -/
abbrev fvals (a : Arg) (t : Nat) (g : Gh) : List E :=
  (a.forms.getD t []).map fun f => Model.formEvaluateRust f (g.rs.getD t default).2

/-- **The forms `t`** as the code reads them at the entry: their count at the header's length word, each a live
    form at its 24 bytes of the buffer the header's pointer word gives. -/
theorem forms_t {a : Arg} (hA : PreA env a regs m) {t : Nat} (ht : t < a.forms.length) :
    (m.getMem (regs .x15 + BitVec.ofNat 64 (24 * t) + 16#64)).toNat = (a.forms.getD t []).length ∧
      ∀ k (hk : k < (a.forms.getD t []).length), LiveFormAt env m
        (m.getMem (regs .x15 + BitVec.ofNat 64 (24 * t) + 8#64) + BitVec.ofNat 64 (24 * k))
        ((a.forms.getD t [])[k]) := by
  obtain ⟨-, -, -, -, hFo, -⟩ := hA.1.1
  have hF := hFo.2 t ht
  rw [← getD_of_lt [] ht] at hF
  simp only [Layouts.Vec.byteSize] at hF
  refine ⟨?_, fun k hk => ?_⟩
  · obtain ⟨ptr, cap, hv, hl⟩ := id hF
    have hn := hv.len_eq
    rw [Runtime.VecHdrT.vecLen_eq] at hn
    rw [hn, BitVec.toNat_ofNat]
    unfold Env.Live at hl
    have := (env.next m).isLt
    simp only [Layouts.Form.byteSize] at hl
    omega
  · have h := Layout.FormIdxGlue.formsAt_get hF hk
    rw [Runtime.VecHdrT.vecPtr_eq] at h
    exact h

/-- **The values kept**: `VB` at `M0`, `PM` there, and `VK` give `VB` at `X`. -/
theorem vb_keep {a : Arg} {W RP : Word} {n t : Nat} {g : Gh} {M0 X : MachineState}
    (hV : VB env a top regs m W RP t g M0) (hP : PM env ret top regs m W RP n M0) (hn : g.rs.length = n)
    (hC : Ctx env top regs m) (hA : PreA env a regs m) (hx2 : regs .x2 = top)
    (hlim : env.stackLimit.toNat + 336 ≤ top.toNat) (hK : VK env top M0 X) : VB env a top regs m W RP t g X := by
  obtain ⟨⟨hT, hpf⟩, ⟨hc1, hc2⟩, ⟨hWl, hWe⟩, hR, h1, h2, h3⟩ := hV
  obtain ⟨hh, ha, hc⟩ := hK
  have hB := hP.1
  have hnm : (env.next m).toNat ≤ (env.next M0).toNat := hB.1.1.1
  have hlts := hC.lts (by omega)
  have hTt := hC.hT
  refine ⟨⟨hT.keep (by simp only [Layouts.Transcript.byteSize]; omega)
    (fun b hb => ha b (by unfold InRange at hb; omega)) ?_ hh, hpf⟩, ⟨(hc _ (by simp)).trans hc1,
    (hc _ (by simp)).trans hc2⟩, ⟨hWl, hWe.keep fun b hb => hh.2 b ?_⟩, fun k hk => ?_,
    (hc _ (by simp)).trans h1, (hc _ (by simp)).trans h2, (hc _ (by simp)).trans h3⟩
  · have e : M0.getMem (tr m top + BitVec.ofNat 64 Layouts.Transcript.proof) = proofAddr m (tr m top) := hB.2.2
    rw [e]
    have hq := hA.1.2.1
    have et : TableSumcheck.transcript regs m = tr m top := by
      simp only [TableSumcheck.transcript, TableSumcheck.arg, hx2]
    rw [hx2, et] at hq
    rcases hq with hq | hq
    · exact fun b hb => hh.2 b (by unfold InRange at hb; unfold Env.Live at hq; omega)
    · exact fun b hb => ha b (by unfold InRange at hb; omega)
  · have hPt := hP.2.2.2.2
    have hl1 := hWe.1
    have e : (regs .x12).toNat = (g.ws.map Model.limbs).length := by
      rw [hWl, BitVec.toNat_ofNat]; simp only [Layouts.E.byteSize] at hl1; omega
    unfold InRange at hb
    simp only [Layouts.E.byteSize] at hb
    unfold TableSumcheckT.PointOk at hPt
    omega
  · obtain ⟨e1, e2⟩ := hR k hk
    have hRo := hP.2.2.2.1
    obtain ⟨hR1, -, hR3, -⟩ := hRo
    rcases hR1 with h0 | ⟨hw, -, -, hRn⟩
    · omega
    have hlt := hw.lt
    have ek : (RP + BitVec.ofNat 64 (Layouts.VecEVecE.byteSize * k)).toNat = RP.toNat + 48 * k := by
      simp only [Layouts.VecEVecE.byteSize]; exact toNat_add_ofNat (by omega)
    have e0 : (RP + BitVec.ofNat 64 (Layouts.VecEVecE.byteSize * k) + BitVec.ofNat 64 Layouts.VecEVecE.f0).toNat =
        RP.toNat + 48 * k := by
      simp only [Layouts.VecEVecE.f0]; rw [toNat_add_ofNat (by rw [ek]; omega), ek, Nat.add_zero]
    have e1' : (RP + BitVec.ofNat 64 (Layouts.VecEVecE.byteSize * k) + BitVec.ofNat 64 Layouts.VecEVecE.f1).toNat =
        RP.toNat + 48 * k + 24 := by
      simp only [Layouts.VecEVecE.f1]; rw [toNat_add_ofNat (by rw [ek]; omega), ek]
    refine ⟨LiveVecAt.keep hh e1 (by unfold Env.Live; rw [e0]; simp only [Layouts.Vec.byteSize]; omega)
      fun ptr hl he => keepEList hh he hl,
      LiveVecAt.keep hh e2 (by unfold Env.Live; rw [e1']; simp only [Layouts.Vec.byteSize]; omega)
      fun ptr hl he => keepEList hh he hl⟩

/-- **The mirror's pass `t` once its constraints' `dot` gave `s`**: `termRest` is `termTail`. -/
theorem termRest_eq (a : Arg) (ws : List E) (claim : E) (rs : List (List E × List E)) (tc : Model.TState) {t : Nat}
    (acc : E × Nat) (ht : t < (zip4 a.tables rs a.forms ws).length) {s : E}
    (hd : Model.dotRust ((a.cps.drop acc.2).take (a.tables.getD t default).nConstraints)
      ((a.tables.getD t default).constraints (rs.getD t default).2) = some s) :
    termRest a ws claim rs tc t acc = termTail a ws claim rs tc t acc s := by
  have hl := ht
  simp only [zip4_length] at hl
  unfold termRest termTail
  rw [termsFrom_drop _ _ _ ht, zip4_getElem]
  rw [getD_of_lt _ (by omega : t < a.tables.length), getD_of_lt _ (by omega : t < rs.length)] at hd ⊢
  rw [getD_of_lt _ (by omega : t < a.forms.length), getD_of_lt _ (by omega : t < ws.length)]
  simp only [termStep, hd, bind, Option.bind_some]
  rcases Model.dotRust a.fps _ with _ | v <;> rfl

/-- **A sub-slice** of `k` elements from `o` of an `E` list at `p`. -/
theorem elist_slice {M : MachineState} {p : Word} {L : List E} {o k : Nat} (h : EListAt M p (L.map Model.limbs))
    (hk : o + k ≤ L.length) :
    EListAt M (p + BitVec.ofNat 64 (16 * o)) (((L.drop o).take k).map Model.limbs) := by
  unfold EListAt at h ⊢
  obtain ⟨h1, h2⟩ := h
  have hlen : ((L.drop o).take k).length = k := by simp only [List.length_take, List.length_drop]; omega
  simp only [Layouts.E.byteSize, List.length_map] at h1 h2 ⊢
  have ep : (p + BitVec.ofNat 64 (16 * o)).toNat = p.toNat + 16 * o := toNat_add_ofNat (by omega)
  refine ⟨by rw [ep, hlen]; omega, fun j hj => ?_⟩
  rw [hlen] at hj
  have e : p + BitVec.ofNat 64 (16 * o) + BitVec.ofNat 64 (16 * j) = p + BitVec.ofNat 64 (16 * (o + j)) :=
    BitVec.eq_of_toNat_eq (by rw [toNat_add_ofNat (by omega), ep, toNat_add_ofNat (by omega)]; omega)
  rw [e]
  have := h2 (o + j) (by omega)
  simp only [List.getElem_map, List.getElem_take, List.getElem_drop] at this ⊢
  exact this

/-- **The row `t`'s values** from the rows at `RP` (`48 n` bytes below `NEXT`), read at `a` (pointer) and `b`
    (length): an `E` list, its length word, owned. -/
theorem row_vals {M : MachineState} {RP a b sp : Word} {rs : List (List E × List E)} {t : Nat}
    (h : RowsF env M RP rs) (ht : t < rs.length) (ha : a.toNat = RP.toNat + 48 * t + 32)
    (hb : b.toNat = RP.toNat + 48 * t + 40) :
    EListAt M (M.getMem a) ((rs.getD t default).2.map Model.limbs) ∧
      M.getMem b = BitVec.ofNat 64 ((rs.getD t default).2.map Model.limbs).length ∧
      env.Owned M sp (M.getMem a) (16 * ((rs.getD t default).2.map Model.limbs).length) := by
  obtain ⟨-, ⟨ptr, cap, hv, hl⟩⟩ := h t ht
  rw [getD_of_lt _ ht]
  have ek : (RP + BitVec.ofNat 64 (Layouts.VecEVecE.byteSize * t)).toNat = RP.toNat + 48 * t := by
    simp only [Layouts.VecEVecE.byteSize]; exact toNat_add_ofNat (by omega)
  have e24 : (RP + BitVec.ofNat 64 (Layouts.VecEVecE.byteSize * t) + BitVec.ofNat 64 Layouts.VecEVecE.f1).toNat =
      RP.toNat + 48 * t + 24 := by
    simp only [Layouts.VecEVecE.f1]; rw [toNat_add_ofNat (by rw [ek]; omega), ek]
  have ea : RP + BitVec.ofNat 64 (Layouts.VecEVecE.byteSize * t) + BitVec.ofNat 64 Layouts.VecEVecE.f1 + 8#64 = a :=
    BitVec.eq_of_toNat_eq (by rw [toNat_add_ofNat (by omega), e24, ha])
  have eb : RP + BitVec.ofNat 64 (Layouts.VecEVecE.byteSize * t) + BitVec.ofNat 64 Layouts.VecEVecE.f1 + 16#64 = b :=
    BitVec.eq_of_toNat_eq (by rw [toNat_add_ofNat (by omega), e24, hb])
  have hp := hv.ptr_eq
  have hn := hv.len_eq
  have he := hv.elems
  rw [Runtime.VecHdrT.vecPtr_eq, ea] at hp
  rw [Runtime.VecHdrT.vecLen_eq, eb] at hn
  rw [hp, hn]
  refine ⟨he, rfl, ?_⟩
  unfold Env.Live at hl
  have := (env.next M).isLt
  simp only [Layouts.E.byteSize] at hl
  exact ⟨.inl hl, by omega⟩

/-- **A form's terms moved** from `m` to `X` keeping the heap below `m`'s `NEXT`: stated at `m` with the largest
    stack top (so every monomial's buffer is below `NEXT` or empty), they hold at `X` for any stack top. -/
theorem termDataE_move {X : MachineState} {top' q : Word} {ts : List (List Word × Model.Limbs)}
    (h : TermDataE env (BitVec.allOnes 64) m q ts)
    (hq : ts.length = 0 ∨ q.toNat + 40 * ts.length ≤ (env.next m).toNat) (hk : HeapKept env m X) :
    TermDataE env top' X q ts := by
  have kq : ∀ j, j < ts.length → ∀ o, o + 8 ≤ 40 →
      X.getMem (q + BitVec.ofNat 64 (40 * j) + BitVec.ofNat 64 o) =
        m.getMem (q + BitVec.ofNat 64 (40 * j) + BitVec.ofNat 64 o) := fun j hj o ho => by
    have hq := hq.resolve_left (by omega)
    have hb := h.bnd
    refine hk.2 _ ?_
    rw [toNat_add_ofNat (by rw [toNat_add_ofNat (by omega)]; omega), toNat_add_ofNat (by omega)]
    omega
  have own : ∀ j (hj : j < ts.length), ts[j].1.length = 0 ∨
      ((m.getMem (q + BitVec.ofNat 64 (40 * j) + 8#64)).toNat + 8 * ts[j].1.length ≤ (env.next m).toNat) := by
    intro j hj
    rcases h.mown j hj with h0 | ⟨h1 | h1, h2⟩
    · exact .inl h0
    · exact .inr h1
    · simp only [BitVec.toNat_allOnes] at h1
      exact .inl (by omega)
  refine ⟨h.bnd, fun j hj => ?_, fun j hj => ?_, fun j hj => ?_, fun j hj => ?_, fun j hj => ?_⟩
  · rw [kq j hj 8 (by omega)]
    refine (h.mono j hj).keep fun b hb => hk.2 b ?_
    unfold InRange at hb
    rcases own j hj with h0 | h0 <;> omega
  · rw [kq j hj 16 (by omega)]; exact h.mlen j hj
  · rw [kq j hj 8 (by omega)]
    rcases own j hj with h0 | h0
    · exact .inl h0
    · have := (env.next m).isLt
      exact .inr ⟨.inl (by have := hk.1; omega), by omega⟩
  · rw [kq j hj 24 (by omega)]; exact h.c0 j hj
  · rw [kq j hj 32 (by omega)]; exact h.c1 j hj

end Rv64mc.Proof.Bus.TableSumcheckW.Mid

/-- info: 'Rv64mc.Proof.Bus.TableSumcheckW.Mid.vb_keep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.TableSumcheckW.Mid.vb_keep
