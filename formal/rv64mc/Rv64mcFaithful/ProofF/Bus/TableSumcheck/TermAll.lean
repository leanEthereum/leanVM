/-
  Rv64mcFaithful.ProofF.Bus.TableSumcheck.TermAll

  **`table_sumcheck` from the terminal's entry to the epilogue** (labels 1167 to 1520): the checked test, the zip's
  length, the terminal loop over the zip, the comparison, and the `Ok` or `Err(TableSumcheckTerminal)` exits, each to
  the epilogue (label 1521) with the output slot's words.

  ## Main results

  * `term_tail`
-/

import Rv64mcFaithful.ProofF.Bus.TableSumcheck.Back
import Rv64mcFaithful.ProofF.Bus.TableSumcheck.TmLoop

namespace Rv64mc.ProofF.Bus.TableSumcheck

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared LeanVM.Protocol.Verifier
open Rv64mc.ProofF.Shared.Contracts (DotC ClmulC)
open Rv64mc.ProofF.Layout.TableConstraints (ConstraintsC constraintsP)
open Rv64mc.ProofF.Layout.FormEval (FormEvalC FormFail)
open Rv64mc.ProofF.Bytecode.Evaluate (At)
open Rv64mc.ProofF.Alloc.AllocateFirstFit (AffSpecT)
open Rv64mc.ProofF.Alloc.Deallocate (DeallocSpecTC)
open Rv64mc.ProofF.Auto (allocFacts)
open Rv64mc.GenF.Verifier.Bus.TableSumcheck (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame}

/-- The memory after the terminal's entry stores the rows' pointer `R`, `N_CONSTRAINTS`' address and the zip's
length `z` (the frame's `0x168`, `0x170`, `0x160`). -/
def zM (L : Link) (top R : Word) (z : Nat) (M : MachineState) : MachineState :=
  ((M.setMem (top + 18446744073709551400#64) R).setMem (top + 18446744073709551408#64)
    (L.d_c48_401b839e.hi + L.d_c48_401b839e.lo)).setMem (top + 18446744073709551392#64) (BitVec.ofNat 64 z)

theorem Mx.tau {Out : Word → Prop} {live lv : List Hole} {τ1 τ2 : Nat} {regs : Reg → Word} {m M : MachineState}
    (h : Mx env Out live lv τ1 top ret regs m M) (hle : τ1 ≤ τ2) : Mx env Out live lv τ2 top ret regs m M :=
  ⟨let ⟨g, hA, hh⟩ := h.1; ⟨g, hA, hh.trans hle⟩, h.2⟩

theorem limbs_zero : Model.limbs 0 = (0#64, 0#64) := by decide

section Kt

variable {Out : Word → Prop} {live : List Hole} {c : Tf} {τ : Nat} {regs : Reg → Word} {m M M' : MachineState}
  {R : Word} {z : Nat}

/-- **The frame below the saves outside the terminal's scratch is kept** from before the terminal's entry. -/
theorem Kt.frEq (hc : TmH env top Out live c) (hM' : Mx env Out live c.lv0 τ top ret regs m M')
    (hK : Kt env top Out c M') (hM0 : c.M0 = zM L top R z M) : FrEq top M M' := by
  intro y h1 h2 h3 h4
  have hroom := hc.room
  have hlay := env.layout
  obtain ⟨f1, f2, f3, f4⟩ := allocFacts env hM'.2.2.2.2.1
  have t040 : (top + 18446744073709551040#64).toNat = top.toNat - 576 := toNat_neg rfl (by omega)
  have a1 : (top + 18446744073709551400#64).toNat = top.toNat - 216 := toNat_neg rfl (by omega)
  have a2 : (top + 18446744073709551408#64).toNat = top.toNat - 208 := toNat_neg rfl (by omega)
  have a3 : (top + 18446744073709551392#64).toNat = top.toNat - 224 := toNat_neg rfl (by omega)
  have e : (zM L top R z M).getMem y = M.getMem y := by
    unfold zM
    rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]
  refine (hK y ?_).trans ((congrArg (fun M => M.getMem y) hM0).trans e)
  intro hy
  rcases hy with hy | hO
  · rcases hy with hs | ⟨a, b⟩
    · rcases hs with ⟨a, b⟩ | h | ⟨a, b⟩ | ⟨a, b, -⟩
      · omega
      · exact h
      · omega
      · omega
    · omega
  · exact hO.elim

/-- **A word of a block in use since the terminal's entry is kept.** -/
theorem Kt.blk (hc : TmH env top Out live c) (hM' : Mx env Out live c.lv0 τ top ret regs m M')
    (hK : Kt env top Out c M') (hM0 : c.M0 = zM L top R z M) {y : Word} (hy : ∃ b ∈ c.lv0, b.Mem y.toNat) :
    M'.getMem y = M.getMem y := by
  obtain ⟨b, hb, hm⟩ := hy
  have hbb := hM'.blk hb
  have hroom := hc.room
  have hlay := env.layout
  obtain ⟨f1, f2, f3, f4⟩ := allocFacts env hM'.2.2.2.2.1
  simp only [Hole.Mem, Hole.stop] at hm
  have a1 : (top + 18446744073709551400#64).toNat = top.toNat - 216 := toNat_neg rfl (by omega)
  have a2 : (top + 18446744073709551408#64).toNat = top.toNat - 208 := toNat_neg rfl (by omega)
  have a3 : (top + 18446744073709551392#64).toNat = top.toNat - 224 := toNat_neg rfl (by omega)
  have e : (zM L top R z M).getMem y = M.getMem y := by
    unfold zM
    rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]
  refine (hK y ?_).trans ((congrArg (fun M => M.getMem y) hM0).trans e)
  intro hy
  rcases hy with hy | h
  · rcases hy with hs | ⟨a, b⟩
    · rcases hs with ⟨a, b⟩ | h | ⟨a, b⟩ | ⟨a, b, hp⟩
      · omega
      · exact h
      · omega
      · exact hp ⟨_, hb, List.not_mem_nil, by simp only [Hole.Mem, Hole.stop]; omega⟩
    · omega
  · exact h.elim

/-- **A word above `top` is kept** from before the terminal's entry. -/
theorem Kt.above (hc : TmH env top Out live c) (hM' : Mx env Out live c.lv0 τ top ret regs m M')
    (hK : Kt env top Out c M') (hM0 : c.M0 = zM L top R z M) {y : Word} (hy : top.toNat ≤ y.toNat) :
    M'.getMem y = M.getMem y := by
  have hroom := hc.room
  have hlay := env.layout
  obtain ⟨f1, f2, f3, f4⟩ := allocFacts env hM'.2.2.2.2.1
  have t040 : (top + 18446744073709551040#64).toNat = top.toNat - 576 := toNat_neg rfl (by omega)
  have a1 : (top + 18446744073709551400#64).toNat = top.toNat - 216 := toNat_neg rfl (by omega)
  have a2 : (top + 18446744073709551408#64).toNat = top.toNat - 208 := toNat_neg rfl (by omega)
  have a3 : (top + 18446744073709551392#64).toNat = top.toNat - 224 := toNat_neg rfl (by omega)
  have e : (zM L top R z M).getMem y = M.getMem y := by
    unfold zM
    rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]
  refine (hK y ?_).trans ((congrArg (fun M => M.getMem y) hM0).trans e)
  intro hy'
  rcases hy' with hy' | h
  · rcases hy' with hs | ⟨a, b⟩
    · rcases hs with ⟨a, b⟩ | h | ⟨a, b⟩ | ⟨a, b, -⟩
      · omega
      · exact h
      · omega
      · omega
    · omega
  · exact h.elim

end Kt

/-- **From the terminal's entry** (labels 1167 to 1520): unchecked to `Ok`; checked, the terminal over the zip
(`tm_loop`, none for an empty zip), then the comparison against the claim `cl`: `Ok` when equal, else
`Err(TableSumcheckTerminal)` with the `n` rows dropped; each to the epilogue with the slot's words. -/
theorem term_tail (hp : p[i]? = some (tmpl L)) (hL : L.WF p) (hae : env.alloc = AllocEnv.image)
    (hDA7 : L.d_ALLOCATOR_7.addr = 0xa0002008#64) (hDA8 : L.d_ALLOCATOR_8.addr = 0xa0002008#64)
    (hDA9 : L.d_ALLOCATOR_9.addr = 0xa0002008#64) (hDA10 : L.d_ALLOCATOR_10.addr = 0xa0002008#64)
    (hDA11 : L.d_ALLOCATOR_11.addr = 0xa0002008#64) (hDA12 : L.d_ALLOCATOR_12.addr = 0xa0002008#64)
    (hDA13 : L.d_ALLOCATOR_13.addr = 0xa0002008#64) (hDA14 : L.d_ALLOCATOR_14.addr = 0xa0002008#64)
    (hDA8a : L.d_c48_17b0761f_at8_1.addr = 0xa0002010#64) (hDA8b : L.d_c48_17b0761f_at8_2.addr = 0xa0002010#64)
    (hF : AffSpecT env p L.allocateFirstFit.idx)
    (hH : HaltH env p L.halt.idx) {nC nD nDe nE nCl : Nat} (hC : ConstraintsC env p L.constraints.idx nC)
    (hD : DotC env p L.dot.idx nD) (hDe : DeallocSpecTC env p L.deallocate.idx nDe)
    (hE : FormEvalC env p L.evaluate.idx nE) (hCl : ClmulC env p L.clmul.idx nCl)
    (hroomC : env.stackLimit.toNat + 0x240 + nC ≤ top.toNat) (hroomD : env.stackLimit.toNat + 0x240 + nD ≤ top.toNat)
    (hroomDe : env.stackLimit.toNat + 0x240 + nDe ≤ top.toNat)
    (hroomE : env.stackLimit.toNat + 0x240 + nE ≤ top.toNat) (hroomCl : env.stackLimit.toNat + 0x240 + nCl ≤ top.toNat)
    {Out : Word → Prop} {live : List Hole} {regs : Reg → Word} {m M : MachineState} {c : Tf}
    (hc : TmH env top Out live c) (hx2 : regs .x2 = top) (hM : Mx env Out live c.lv0 c.τ0 top ret regs m M)
    {mR F T : Nat} (hm : mR < 2 ^ 64) (hF64 : F < 2 ^ 64) (hT : 16 * T < 2 ^ 64) {trp R : Word} {ck : Bool}
    {r : Reg → Word} (h2 : r .x2 = top + 18446744073709551040#64) (h11 : r .x11 = BitVec.ofNat 64 mR)
    (m258 : M.getMem (top + 24#64) = trp) (w258 : inWindow (top + 24#64) 8 = true)
    (hck : M.getByte (trp + 352#64) = Spec.Transcript.boolByte ck) (wck : inWindow (trp + 352#64) 1 = true)
    (m30 : M.getMem (top + 18446744073709551088#64) = BitVec.ofNat 64 (16 * T))
    (m0 : M.getMem (top + 18446744073709551040#64) = BitVec.ofNat 64 F)
    (m1c8 : M.getMem (top + 18446744073709551496#64) = R)
    (hX : c.X.length = min (min mR F) T) (hM0 : c.M0 = zM L top R (min (min mR F) T) M)
    (hA30 : c.A30 = BitVec.ofNat 64 (16 * T))
    (hstopC : ck = true → ∀ k (hk : k < c.X.length) r M fr st r' m', r' .x10 = 2 →
      (¬ Room env.alloc (ttau c k) (constraintsP c.X[k].1.1.1 r M) ∨
        (c.X[k].1.1.1.opcode = 4 ∧ c.X[k].1.1.2.2.length ≤ 13)) →
      rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hstopA : ck = true → ∀ k (hk : k < c.X.length) fr st r' m', r' .x10 = 2 ∧ 0 < c.X[k].1.2.length ∧
      ¬ Room env.alloc (ttau c k + (if c.X[k].1.1.1.opcode = 4 then alignSize 32 else 0))
        (alignSize (16 * c.X[k].1.2.length)) →
      rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hstopE : ck = true → ∀ k (hk : k < c.X.length) fr st r' m', r' .x10 = 2 →
      (∃ j, ∃ hj : j < c.X[k].1.2.length, FormFail c.X[k].1.2[j] c.X[k].1.1.2.2) →
      rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hstopD : ck = true → ∀ k (hk : k < c.X.length) fr st r' m', r' .x10 = 2 →
      Model.dotRust c.fps (vals c k hk) = none →
      rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    {sl : Word} (hsl : M.getMem (top + 18446744073709551080#64) = sl) (hS : TSlot top Out live sl)
    {n : Nat} (hn64 : n < 2 ^ 64) (m178 : M.getMem (top + 18446744073709551416#64) = BitVec.ofNat 64 n)
    (hov : (R + 32#64).toNat + 48 * n < 2 ^ 64) (ha8 : (R + 32#64).toNat % 8 = 0) (ha32 : 32 ≤ (R + 32#64).toNat)
    (hw : ∀ k < n, inWindow (dA (R + 32#64) k + 18446744073709551584#64) 8 = true ∧
      inWindow (dA (R + 32#64) k + 18446744073709551592#64) 8 = true ∧
      inWindow (dA (R + 32#64) k + 18446744073709551608#64) 8 = true ∧ inWindow (dA (R + 32#64) k) 8 = true)
    (hDd : (dAll M (R + 32#64) n).Nodup) (hDl : ∀ b ∈ dAll M (R + 32#64) n, b ∈ c.lv0 ∧ b ∉ live)
    (hrw : ∀ k < n, ∀ y, dWord (dA (R + 32#64) k) y → ∃ rb ∈ c.lv0, rb ∉ dAll M (R + 32#64) n ∧ rb.Mem y.toNat)
    (hsr : ∀ k < n, ∀ y, dWord (dA (R + 32#64) k) y → y ≠ sl ∧ y ≠ sl + 8#64)
    (hro : ∀ k < n, ∀ y, dWord (dA (R + 32#64) k) y → ¬ Out y)
    {cl : Word × Word} (m10 : M.getMem (top + 18446744073709551056#64) = cl.1)
    (m8 : M.getMem (top + 18446744073709551048#64) = cl.2)
    (hB : TailB top M R (BitVec.ofNat 64 (16 * T)) live c.lv0 (dAll M (R + 32#64) n))
    (hok : ck = false ∨ (∀ k, TOk c k) ∧ Model.limbs (tacc c c.X.length).1 = cl → ∀ r' M',
      r' .x2 = top + 18446744073709551040#64 →
      Mx env Out live (ers (M.getMem (top + 18446744073709551064#64)) (ptBlk top M)
        (ers (M.getMem (top + 18446744073709551104#64)) (wtBlk top M (BitVec.ofNat 64 (16 * T))) c.lv0))
        (ttau c c.X.length) top ret regs m M' →
      M'.getMem sl = M.getMem (top + 18446744073709551488#64) →
      M'.getMem (sl + 8#64) = M.getMem (top + 18446744073709551496#64) →
      M'.getMem (sl + 16#64) = M.getMem (top + 18446744073709551504#64) →
      (∀ y : Word, top.toNat ≤ y.toNat ∨ (∃ b ∈ ers (M.getMem (top + 18446744073709551064#64)) (ptBlk top M)
        (ers (M.getMem (top + 18446744073709551104#64)) (wtBlk top M (BitVec.ofNat 64 (16 * T))) c.lv0),
          b.Mem y.toNat) → y ≠ sl → y ≠ sl + 8#64 → y ≠ sl + 16#64 → M'.getMem y = M.getMem y) →
      At p i Q ret top rest 3042 r' M')
    (herr : ck = true → (∀ k, TOk c k) → Model.limbs (tacc c c.X.length).1 ≠ cl → ∀ r' M',
      r' .x2 = top + 18446744073709551040#64 →
      Mx env Out live (tailLv top M R (BitVec.ofNat 64 (16 * T)) ((dAll M (R + 32#64) n).foldl List.erase c.lv0))
        (ttau c c.X.length) top ret regs m M' →
      M'.getMem sl = 18446744073709551615#64 → M'.getMem (sl + 8#64) = 14#64 →
      At p i Q ret top rest 3042 r' M') :
    At p i Q ret top rest 2334 r M := by
  have hroom := hc.room
  have h16 := hc.h16
  have h576 : 576 ≤ top.toNat := by omega
  have hlim : env.stackLimit.toNat + 104 ≤ top.toNat := by omega
  have hτ0 : c.τ0 ≤ ttau c c.X.length := Nat.le_add_right _ _
  have hl := hc.hl0
  have hOs := hc.hOs
  have hWn := hM.2.2.2.2.1
  have cmp : ∀ (M' : MachineState) (r' : Reg → Word) (t : Word × Word), FrEq top M M' →
      (∀ y, (∃ b ∈ c.lv0, b.Mem y.toNat) → ¬ Out y → M'.getMem y = M.getMem y) →
      (∀ y : Word, top.toNat ≤ y.toNat ∨ (∃ b ∈ c.lv0, b.Mem y.toNat) → M'.getMem y = M.getMem y) →
      Mx env Out live c.lv0 (ttau c c.X.length) top ret regs m M' →
      r' .x2 = top + 18446744073709551040#64 → r' .x16 = t.1 → r' .x15 = t.2 →
      r' .x21 = BitVec.ofNat 64 (16 * T) → t = Model.limbs (tacc c c.X.length).1 → ck = true →
      (∀ k, TOk c k) → At p i Q ret top rest 2816 r' M' := by
    intro M' r' t hF hK hK' hM' e2 e16 e15 e21 et hct hO
    have eD : dAll M' (R + 32#64) n = dAll M (R + 32#64) n := dAll_keep fun k hk y hy =>
      hK y (by obtain ⟨rb, h1, -, h3⟩ := hrw k hk y hy; exact ⟨rb, h1, h3⟩) (hro k hk y hy)
    refine cmp_tail hp hL hae hDA10 hDA11 hDA12 hDA13 hDA14 hDA8a hDA8b hDe hroomDe h16 hM' hx2 hl hOs
      ((hF.at h576 (c := 18446744073709551080#64) (k := 536) rfl).trans hsl) hS hn64
      ((hF.at h576 (c := 18446744073709551416#64) (k := 200) rfl).trans m178)
      ((hF.at h576 (c := 18446744073709551496#64) (k := 120) rfl).trans m1c8) hov ha8 ha32 hw (by rw [eD]; exact hDd)
      (by rw [eD]; exact hDl) (fun k hk y hy => by rw [eD]; exact hrw k hk y hy) hsr e2 e16 e15
      ((hF.at h576 (c := 18446744073709551056#64) (k := 560) rfl).trans m10)
      ((hF.at h576 (c := 18446744073709551048#64) (k := 568) rfl).trans m8) (by rw [eD, e21]; exact hB.keep h576 hF)
      (fun he r2 M2 f2 hM2 s0 s8 s16 hK2 => ?_) (fun he r2 M2 f2 hM2 s0 s8 => ?_)
    · rw [hF.at h576 (c := 18446744073709551064#64) (k := 552) rfl,
        hF.at h576 (c := 18446744073709551104#64) (k := 512) rfl, ptBlk_keep h576 hF, wtBlk_keep h576 hF,
        e21] at hM2 hK2
      rw [hF.at h576 (c := 18446744073709551488#64) (k := 128) rfl] at s0
      rw [hF.at h576 (c := 18446744073709551496#64) (k := 120) rfl] at s8
      rw [hF.at h576 (c := 18446744073709551504#64) (k := 112) rfl] at s16
      refine hok (.inr ⟨hO, et.symm.trans he⟩) r2 M2 f2 hM2 s0 s8 s16 fun y hy n0 n8 n16 => ?_
      refine (hK2 y hy n0 n8 n16).trans (hK' y ?_)
      rcases hy with h | ⟨b, hb, hm⟩
      · exact .inl h
      · exact .inr ⟨b, ers_sub (ers_sub hb), hm⟩
    · rw [tailLv_keep h576 hF, eD, e21] at hM2
      exact herr hct hO (fun h => he (et.trans h)) r2 M2 f2 hM2 s0 s8
  have a1 : (top + 18446744073709551400#64).toNat = top.toNat - 216 := toNat_neg rfl (by omega)
  have a2 : (top + 18446744073709551408#64).toNat = top.toNat - 208 := toNat_neg rfl (by omega)
  have a3 : (top + 18446744073709551392#64).toNat = top.toNat - 224 := toNat_neg rfl (by omega)
  refine zip_head hp hWn (by omega) h16 hm hF64 hT h2 h11 m258 w258 hck wck m30 m0 m1c8
    (fun r' hcf e2 _ e21 => ?_) (fun r' hct hz e2 e21 e16 e15 => ?_)
    (fun r' hct hz e2 e21 e16 e15 e10 e24 => ?_)
  · refine ok_tail hp hL hae hDA10 hDA14 hDA8a hDe hroomDe h16 (hM.tau hτ0) hx2 hl hOs hsl hS e2 ?_ ?_ ?_ <;>
      rw [e21]
    · exact fun h => ⟨(hB.wb h).1, (hB.wb h).2.1⟩
    · exact fun h => ⟨(hB.pb h).1, (hB.pb h).2.1, (hB.pb h).2.2.2.2⟩
    · exact hok (.inl hcf)
  · have h0 : c.X.length = 0 := by omega
    refine cmp M r' (0#64, 0#64) (fun _ _ _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) (hM.tau hτ0) e2 e16 e15
      e21 ?_ hct
      fun k h => absurd h (by omega)
    rw [h0]
    exact limbs_zero.symm
  · have hT0 : TM env Out live top ret regs m c 0 r' (zM L top R (min (min mR F) T) M) :=
      ⟨e2, e24, e10, by rw [e16]; exact (congrArg Prod.fst limbs_zero).symm,
        by rw [e15]; exact (congrArg Prod.snd limbs_zero).symm,
        ((hM.stk hx2 hlim (by omega) (by omega)).stk hx2 hlim (by omega) (by omega)).stk hx2 hlim (by omega)
          (by omega),
        fun y _ => (congrArg (fun M => M.getMem y) hM0).symm⟩
    exact tm_loop hp hL hae hDA7 hDA8 hDA9 hF hH hC hD hDe hE hCl hroomC hroomD hroomDe hroomE hroomCl hc hx2
      (hstopC hct) (hstopA hct) (hstopE hct) (hstopD hct)
      (fun r3 M3 f2 f16 f15 f21 hM3 hK3 hO => cmp M3 r3 _ (Kt.frEq hc hM3 hK3 hM0)
        (fun y hy _ => Kt.blk hc hM3 hK3 hM0 hy)
        (fun y hy => hy.elim (Kt.above hc hM3 hK3 hM0) (Kt.blk hc hM3 hK3 hM0)) hM3 f2 f16 f15
        (f21.trans hA30) rfl hct hO)
      (c.X.length - 1) 0 (by omega) (fun _ h => absurd h (by omega)) r' _ hT0

/-- info: 'Rv64mc.ProofF.Bus.TableSumcheck.term_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms term_tail

end Rv64mc.ProofF.Bus.TableSumcheck
