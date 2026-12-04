/-
  Rv64mcFaithful.ProofF.Bus.TableSumcheck.TmPre

  **`table_sumcheck`'s terminal loop, first part of a table** (labels 1235 to 1291): from the cut `TM k` (label 1235)
  through `tm_head` (`Table::constraints`), `cs_dot` (the constraints' `dot`) and `cv_free` (the constraints' buffer
  freed) to label 1292 with `TA k`: the summand in `s11`, `s2`, the weight in `s9`, `s10`, the new cursor and the
  terminal spilled.

  ## Main definitions

  * `summ`, `TA`

  ## Main results

  * `ofNat_shl`, `tm_pre`
-/

import Rv64mcFaithful.ProofF.Bus.TableSumcheck.TmCut
import Rv64mcFaithful.ProofF.Bus.BusLayout.Basic
import Rv64mcFaithful.ProofF.Shared.Lemmas.Slice

namespace Rv64mc.ProofF.Bus.TableSumcheck

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared LeanVM.Protocol.Verifier
open Rv64mc.ProofF.Shared.Contracts (ESliceH DotC)
open Rv64mc.ProofF.Layout.TableConstraints (ConstraintsC constraintsP)
open Rv64mc.ProofF.Bytecode.Evaluate (At)
open Rv64mc.ProofF.Auto (allocFacts)
open Rv64mc.ProofF.Alloc.Deallocate (DeallocSpecTC)
open Rv64mc.GenF.Verifier.Bus.TableSumcheck (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame}

theorem ofNat_shl (k s : Nat) : (BitVec.ofNat 64 k <<< s : Word) = BitVec.ofNat 64 (k * 2 ^ s) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.mod_mul_mod]

theorem ofNat_shl2 (k a b : Nat) :
    (BitVec.ofNat 64 k <<< a + BitVec.ofNat 64 k <<< b : Word) = BitVec.ofNat 64 (k * 2 ^ a + k * 2 ^ b) := by
  rw [ofNat_shl, ofNat_shl, BitVec.ofNat_add]

/-- Table `k`'s summand: its constraint powers' range dotted with its constraints. -/
def summ (c : Tf) (k : Nat) (hk : k < c.X.length) : E :=
  dot ((c.cps.drop (tacc c k).2).take c.X[k].1.1.1.nConstraints) (c.X[k].1.1.1.constraints c.X[k].1.1.2.2)

/-- **After the constraints** (label 1292), at table `k`: the index in `s8`, `16 k` in `s4`, the row in `s0`, the
summand's limbs in `s11`, `s2`, the weight's in `s9`, `s10`; `Mx` with the entry's blocks in use and the top past
the constraints' peak, the entry memory kept; the new cursor and the terminal at the frame's `0x180` to `0x190`. -/
def TA (env : EnvH) (Out : Word → Prop) (live : List Hole) (top ret : Word) (regs : Reg → Word) (m : MachineState)
    (c : Tf) (k : Nat) (hk : k < c.X.length) (r : Reg → Word) (M : MachineState) : Prop :=
  r .x2 = top + 18446744073709551040#64 ∧ r .x24 = BitVec.ofNat 64 k ∧ r .x20 = BitVec.ofNat 64 (16 * k) ∧
    r .x8 = c.RP + BitVec.ofNat 64 (48 * k) ∧ r .x27 = (Model.limbs (summ c k hk)).1 ∧
    r .x18 = (Model.limbs (summ c k hk)).2 ∧ r .x25 = (Model.limbs c.X[k].2).1 ∧ r .x26 = (Model.limbs c.X[k].2).2 ∧
    Mx env Out live c.lv0 (ttau c k + (if c.X[k].1.1.1.opcode = 4 then alignSize 32 else 0)) top ret regs m M ∧
    Kt env top Out c M ∧
    M.getMem (top + 18446744073709551424#64) = BitVec.ofNat 64 ((tacc c k).2 + c.X[k].1.1.1.nConstraints) ∧
    M.getMem (top + 18446744073709551432#64) = (Model.limbs (tacc c k).1).1 ∧
    M.getMem (top + 18446744073709551440#64) = (Model.limbs (tacc c k).1).2

/-- **A frame word is no step's write**: above `sp`, below the stack's top. -/
theorem frame_nStep {lv : List Hole} {M : MachineState} (hW : WindowsH env top M)
    (hr : env.stackLimit.toNat + 0x240 ≤ top.toNat) {y : Word}
    (h1 : top.toNat - 576 ≤ y.toNat) (h2 : y.toNat < top.toNat) :
    ¬ StepW env lv (top + 18446744073709551040#64) y := by
  obtain ⟨f1, f2, f3, f4⟩ := allocFacts env hW
  have hlay := env.layout
  have t040 : (top + 18446744073709551040#64).toNat = top.toNat - 576 := toNat_neg rfl (by omega)
  rintro (⟨-, h⟩ | h | ⟨h3, h4⟩ | ⟨-, h4, -⟩)
  · omega
  · exact h
  · rcases f2 with f2 | f2 <;> omega
  · omega

/-- **A `Vec<E>`'s blocks**: none at capacity zero, else its buffer `cvBlk ptr cap`. -/
theorem evec_bs {M : MachineState} {a : Word} {es : List (Word × Word)} {bs : List Hole} (h : EVecAtH M a es bs) :
    (M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.cap) = 0#64 → bs = []) ∧
    (M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.cap) ≠ 0#64 →
      bs = [cvBlk (M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.ptr))
        (M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.cap))]) := by
  obtain ⟨cap, ptr, buf, ebs, hc, hp, -, -, hlt, hw, hb, hl, he, rfl⟩ := h
  have hf : ebs.flatten = [] := List.flatten_eq_nil_iff.2 fun l hl' => by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hl'
    exact (he j (by omega) hj).2
  rw [hf, List.append_nil, hc, hp]
  simp only [GenF.Layouts.E.byteSize] at hw hb
  refine ⟨fun h0 => ?_, fun h0 => ?_⟩
  · have : cap = 0 := by
      have := congrArg BitVec.toNat h0
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at this
      exact this
    rcases hb with ⟨-, rfl⟩ | ⟨h1, -⟩
    · rfl
    · omega
  · have : cap ≠ 0 := fun e => h0 (by rw [e])
    rcases hb with ⟨h1, -⟩ | ⟨-, b, rfl, hba, hbs⟩
    · omega
    · have e16 : (BitVec.ofNat 64 cap <<< 4 : Word).toNat = 16 * cap := by
        rw [ofNat_shl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by simp only [Nat.reducePow]; omega)]
        simp only [Nat.reducePow]; omega
      simp only [cvBlk, e16]
      rw [← hba, ← hbs]

set_option linter.unusedVariables false in -- the stop's room argument names the entry's registers
/-- **Labels 1235 to 1291**: from `TM k` (`k` below the zip's length) through the constraints, their `dot` and their
buffer's free to label 1292 with `TA k`. The stop is `Table::constraints`'. -/
theorem tm_pre (hp : p[i]? = some (tmpl L)) (hL : L.WF p) (hae : env.alloc = AllocEnv.image)
    (hDA : L.d_ALLOCATOR_7.addr = 0xa0002008#64) {nC nD nDe : Nat}
    (hC : ConstraintsC env p L.constraints.idx nC) (hD : DotC env p L.dot.idx nD)
    (hDe : DeallocSpecTC env p L.deallocate.idx nDe)
    (hroomC : env.stackLimit.toNat + 0x240 + nC ≤ top.toNat) (hroomD : env.stackLimit.toNat + 0x240 + nD ≤ top.toNat)
    (hroomDe : env.stackLimit.toNat + 0x240 + nDe ≤ top.toNat)
    {Out : Word → Prop} {live : List Hole} {regs : Reg → Word} {m : MachineState} {c : Tf}
    (hc : TmH env top Out live c) (hx2 : regs .x2 = top) {k : Nat} (hk : k < c.X.length) {r : Reg → Word}
    {M : MachineState} (hT : TM env Out live top ret regs m c k r M)
    (hstop : ∀ fr st r' m', r' .x10 = 2 → (¬ Room env.alloc (ttau c k) (constraintsP c.X[k].1.1.1 r M) ∨
      (c.X[k].1.1.1.opcode = 4 ∧ c.X[k].1.1.2.2.length ≤ 13)) →
      rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hnext : ∀ r' M', ¬ (c.X[k].1.1.1.opcode = 4 ∧ c.X[k].1.1.2.2.length ≤ 13) →
      TA env Out live top ret regs m c k hk r' M' → At p i Q ret top rest 2584 r' M') :
    At p i Q ret top rest 2470 r M := by
  obtain ⟨r2, r24, r10, r16, r15, hMx, hK⟩ := hT
  have hW := hMx.2.2.2.2.1
  have hst := hMx.2.2.2.1
  obtain ⟨f1, f2, f3, f4⟩ := allocFacts env hW
  have hlay := env.layout
  have hr := hc.room
  have hz := hc.z58
  have t040 : (top + 18446744073709551040#64).toNat = top.toNat - 576 := toNat_neg rfl (by omega)
  have t424 : (top + 18446744073709551424#64).toNat = top.toNat - 192 := toNat_neg rfl (by omega)
  have t432 : (top + 18446744073709551432#64).toNat = top.toNat - 184 := toNat_neg rfl (by omega)
  have t440 : (top + 18446744073709551440#64).toNat = top.toNat - 176 := toNat_neg rfl (by omega)
  have t448 : (top + 18446744073709551448#64).toNat = top.toNat - 168 := toNat_neg rfl (by omega)
  have R := hc.rd M hK hst
  obtain ⟨hcl, hcs⟩ := R.cur k hk
  have hCL := c.CL.isLt
  have hcur64 : (tacc c k).2 < 2 ^ 64 := by omega
  have r10n : (r .x10).toNat = (tacc c k).2 := by rw [r10, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcur64]
  have s80 : (r .x24 <<< 6 + r .x24 <<< 4 : Word) = BitVec.ofNat 64 (80 * k) := by
    rw [r24, ofNat_shl2, show k * 2 ^ 6 + k * 2 ^ 4 = 80 * k by simp only [Nat.reducePow]; omega]
  have s48 : (r .x24 <<< 5 + r .x24 <<< 4 : Word) = BitVec.ofNat 64 (48 * k) := by
    rw [r24, ofNat_shl2, show k * 2 ^ 5 + k * 2 ^ 4 = 48 * k by simp only [Nat.reducePow]; omega]
  have s16 : (r .x24 <<< 4 : Word) = BitVec.ofNat 64 (16 * k) := by
    rw [r24, ofNat_shl, show k * 2 ^ 4 = 16 * k by simp only [Nat.reducePow]; omega]
  -- the spills
  set S := tmS M top (BitVec.ofNat 64 c.X[k].1.1.1.nConstraints + r .x10) (r .x16) (r .x15) with hSdef
  have hS : Mx env Out live c.lv0 (ttau c k) top ret regs m S :=
    ((hMx.stk hx2 (by omega) (by rw [t424]; omega) (by rw [t424]; omega)).stk hx2 (by omega)
      (by rw [t432]; omega) (by rw [t432]; omega)).stk hx2 (by omega) (by rw [t440]; omega) (by rw [t440]; omega)
  have hKS0 : ∀ y : Word, ¬ (top.toNat - 192 ≤ y.toNat ∧ y.toNat < top.toNat - 144) → S.getMem y = M.getMem y :=
    fun y hy => by
      rw [hSdef, tmS, MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]
  have hKS : Kt env top Out c S := hK.trans fun y hy => hKS0 y fun h => hy (.inl (.inr h))
  have RS := hc.rd S hKS hS.2.2.2.1
  obtain ⟨mop, hop, wop, aop, hrdT⟩ := R.op k hk
  obtain ⟨mnk, wnk, ank⟩ := R.nk k hk
  obtain ⟨mw, ww0, aw0, ww1, aw1⟩ := R.w k hk
  obtain ⟨wr0, ar0, wr1, ar1, -, -, hcl64, hcr, -, -⟩ := R.row k hk
  obtain ⟨-, -, -, -, s32, s40, -, -, -, hce⟩ := RS.row k hk
  have sop := (RS.op k hk).1
  have e72 : BitVec.ofNat 64 GenF.Layouts.Table.opcode = 72#64 := rfl
  refine tm_head hp hL hC hroomC hc.h16 hMx hx2 (t := c.X[k].1.1.1) (cols := c.X[k].1.1.2.2) r2 R.mTP R.mNP R.mCL
    R.mWP R.mRP R.mCP (by rw [s80]; exact mop) hop mnk (by rw [r10n]; omega) (by rw [s80]; exact wop)
    (by rw [s80]; exact aop) wnk ank (by rw [s16]; exact ww0) (by rw [s16]; exact aw0) (by rw [s16]; exact ww1)
    (by rw [s16]; exact aw1) (by rw [s48]; exact wr0) (by rw [s48]; exact ar0) (by rw [s48]; exact wr1)
    (by rw [s48]; exact ar1) (by rw [s80]; exact hrdT) (by rw [s80, e72]; rw [e72] at sop; exact sop)
    (by rw [s48]; exact s32) (by rw [s48]; exact s40) hcl64 hcr hce hstop ?_
  intro r1 M1 lv1 g1 e2 e8 e9 e18 e19 e20 e21 e22 e23 e24 e25 e26 e27 hfr hA1 hPR hst1 hcode1 hnj hpost
  obtain ⟨bs, rfl, hbn, hcv⟩ := hpost
  obtain ⟨⟨g, hA, hτ⟩, -⟩ := id hS
  have hhi := BusLayout.hi_le_of_postRel hA.1 hτ hA1.1 hPR env.alloc_ok.2.1
  have hl0 : ∀ b ∈ c.lv0, b ∈ bs ++ c.lv0 := fun b hb => List.mem_append_right _ hb
  have hlv : ∀ b ∈ live, b ∈ c.lv0 := hc.hl0
  have hMx1 : Mx env Out live (bs ++ c.lv0) (ttau c k + constraintsP c.X[k].1.1.1 r M) top ret regs m M1 :=
    hS.call (sp := top + 18446744073709551040#64) hx2 (by omega) hlv (by rw [t040]; omega)
      (fun a ha => .inl ⟨by omega, by omega⟩) (fun y hy => (hc.hOs y hy).1) hfr hA1 hhi hst1 hcode1
  have hK1 : Kt env top Out c M1 := hKS.trans fun y hy => hfr y fun h => hy (by
    rcases h with h | h | h | ⟨h1, h2, hp⟩
    · exact .inl (.inl (.inl h))
    · exact .inl (.inr ⟨by omega, by omega⟩)
    · exact .inl (.inl (.inr (.inr (.inl h))))
    · exact .inl (.inl (.inr (.inr (.inr ⟨h1, h2, fun ⟨b, hb, hbo, hm⟩ => hp ⟨b, hb, hbo, hm⟩⟩)))))
  -- the frame's words the run keeps
  have hf1 : ∀ y : Word, top.toNat - 576 ≤ y.toNat → y.toNat < top.toNat →
      ¬ (top.toNat - 168 ≤ y.toNat ∧ y.toNat < top.toNat - 144) → M1.getMem y = S.getMem y := fun y h1 h2 h3 =>
    hfr y fun h => by
      rcases h with ⟨-, h⟩ | h | h | ⟨-, h, -⟩
      · omega
      · exact h3 ⟨by omega, by omega⟩
      · rcases f2 with f2 | f2 <;> omega
      · omega
  have hwin : 0x10000000 ≤ env.alloc.bottom ∧ env.alloc.top ≤ 0x78000000 := by
    rw [hae]; exact ⟨by decide, by decide⟩
  have hcl6 := constraints_length hop c.X[k].1.1.2.2
  have hsl := ESliceH.of_eVecAtH_allocAt (top := top + 18446744073709551040#64) hcv hA1
    (fun b hb => List.mem_append_left _ hb) hwin
  have R1 := hc.rd M1 hK1 hst1
  obtain ⟨-, hcs1⟩ := R1.cur k hk
  have hlen1 : ((c.cps.drop (tacc c k).2).take c.X[k].1.1.1.nConstraints).length =
      (c.X[k].1.1.1.constraints c.X[k].1.1.2.2).length := by
    have h1 := hcs1.1
    have h2 : ((c.cps.drop (tacc c k).2).take c.X[k].1.1.1.nConstraints).length ≤ c.X[k].1.1.1.nConstraints :=
      List.length_take_le _ _
    rw [hcl6]
    have h3 : c.X[k].1.1.1.nConstraints < 2 ^ 64 := by omega
    have := congrArg BitVec.toNat h1
    simp only [BitVec.toNat_ofNat] at this
    rw [Nat.mod_eq_of_lt h3, Nat.mod_eq_of_lt (show ((c.cps.drop (tacc c k).2).take
      c.X[k].1.1.1.nConstraints).length < 2 ^ 64 by omega)] at this
    omega
  have ea : top + 18446744073709551448#64 + BitVec.ofNat 64 GenF.Layouts.Vec.ptr = top + 18446744073709551456#64 := by
    rw [BitVec.add_assoc]; rfl
  have eb : top + 18446744073709551448#64 + BitVec.ofNat 64 GenF.Layouts.Vec.len = top + 18446744073709551464#64 := by
    rw [BitVec.add_assoc]; rfl
  rw [ea, eb] at hsl
  refine cs_dot hp hL hD hroomD hc.h16 hMx1.2.2.2.2.1 hst1 (cps := (c.cps.drop (tacc c k).2).take
    c.X[k].1.1.1.nConstraints) e2 rfl rfl (by rw [e18, e9, r10]; exact hcs1) hsl (fun _ _ _ _ _ h => ?_) ?_
  · simp [Model.dotRust_eq hlen1] at h
  intro r3 M3 v hv f2' f27 f18 f19 f13 f8 f9 f20 f21 f22 f23 f24 f25 f26 hup hfr3 hst3 hcode3
  rw [Model.dotRust_eq hlen1] at hv
  obtain rfl := Option.some.inj hv
  have hMx3 := hMx1.keep hx2 (by omega) (fun y hy => hfr3 y (by
    rintro (⟨h1, h2⟩ | h)
    · exact hy ⟨h1, by omega⟩
    · exact h)) hst3 (hcode3.trans rfl)
  have hK3 : Kt env top Out c M3 := hK1.trans fun y hy => hfr3 y fun h => hy (by
    rcases h with h | h
    · exact .inl (.inl (.inl h))
    · exact h.elim)
  have hup' : ∀ y : Word, top.toNat - 576 ≤ y.toNat → M3.getMem y = M1.getMem y := fun y hy =>
    hup y (by rw [BitVec.le_def, t040]; exact hy)
  -- the constraints' blocks
  have hbs := evec_bs hcv
  have e0 : top + 18446744073709551448#64 + BitVec.ofNat 64 GenF.Layouts.Vec.cap = top + 18446744073709551448#64 := by
    simp only [GenF.Layouts.Vec.cap, BitVec.add_zero]
  rw [e0, ea] at hbs
  have hbl : ∀ b ∈ bs, b ∉ live := fun b hb hl => hbn b hb (hc.hl0 b hl)
  obtain ⟨i1, -⟩ := imgFacts hae
  have hA7 : L.d_ALLOCATOR_7.hi + L.d_ALLOCATOR_7.lo = 0xa0002008#64 := hL.d_ALLOCATOR_7.trans hDA
  have eA : (L.d_ALLOCATOR_7.hi + L.d_ALLOCATOR_7.lo).toNat = env.alloc.heap := by rw [hA7, i1]; rfl
  have hs0 : 0 < env.alloc.statSize := by
    have := (env.alloc_fields.2.2.1 env.alloc.firstSizeOff (List.mem_cons_self ..)).2; omega
  refine cv_free hp hL hae hDA hDe hroomDe hc.h16 hMx3 hx2 (fun b hb => List.mem_append_right _ (hc.hl0 b hb))
    (fun y hy => (hc.hOs y hy).1) f2' (fun hne => ?_) ?_
  · rw [f13] at hne
    rw [f13, f19, hbs.2 hne]
    exact ⟨List.mem_append_left _ (List.mem_singleton_self _),
      hbl _ (by rw [hbs.2 hne]; exact List.mem_singleton_self _)⟩
  intro r4 M4 lv4 g2 g8 g18 g19 g20 g21 g22 g23 g24 g25 g26 g27 hz hnz hMx4 hk4
  have hlv4 : lv4 = c.lv0 := by
    by_cases h0 : r3 .x13 = 0#64
    · rw [hz h0, (hbs.1 (by rw [← f13]; exact h0)), List.nil_append]
    · rw [hnz h0, hbs.2 (by rw [← f13]; exact h0), f13, f19, List.singleton_append, List.erase_cons_head]
  subst hlv4
  have hK4 : ∀ y : Word, ¬ YT env top c.lv0 y → M4.getMem y = M3.getMem y := fun y hy => by
    refine hk4 y (fun e => hy (.inl (.inr (.inr (.inl ?_))))) fun h => hy (.inl h)
    rw [e, eA]; omega
  have hf : ∀ y : Word, top.toNat - 576 ≤ y.toNat → y.toNat < top.toNat →
      ¬ (top.toNat - 168 ≤ y.toNat ∧ y.toNat < top.toNat - 144) → M4.getMem y = S.getMem y := fun y h1 h2 h3 => by
    rw [hk4 y (fun e => by rw [e, eA] at h1; omega) (frame_nStep hW hr h1 h2), hup' y h1, hf1 y h1 h2 h3]
  have hw := (RS.w k hk).1
  simp only [EAtH, GenF.Layouts.E.c0, GenF.Layouts.E.c1, BitVec.add_zero] at hw
  refine hnext r4 M4 hnj ⟨g2, by rw [g24, f24, e24, r24], by rw [g20, f20, e20, s16], by rw [g8, f8, e8, s48],
    by rw [g27, f27]; rfl, by rw [g18, f18]; rfl, by rw [g25, f25, e25, s16]; exact hw.1,
    by rw [g26, f26, e26, s16]; exact hw.2, hMx4, hK3.trans fun y hy => hK4 y fun h => hy (.inl h), ?_, ?_, ?_⟩
  · rw [hf _ (by omega) (by omega) (by omega), hSdef, tmS, MachineState.getMem_setMem_ne (Tactic.ne_of_toNat
      (by omega)), MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)), MachineState.getMem_setMem_eq,
      r10, ← BitVec.ofNat_add, Nat.add_comm]
  · rw [hf _ (by omega) (by omega) (by omega), hSdef, tmS, MachineState.getMem_setMem_ne (Tactic.ne_of_toNat
      (by omega)), MachineState.getMem_setMem_eq, r16]
  · rw [hf _ (by omega) (by omega) (by omega), hSdef, tmS, MachineState.getMem_setMem_eq, r15]

/-- info: 'Rv64mc.ProofF.Bus.TableSumcheck.tm_pre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tm_pre

end Rv64mc.ProofF.Bus.TableSumcheck
