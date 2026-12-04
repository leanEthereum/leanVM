/-
  Rv64mcFaithful.ProofF.Bus.TableSumcheck.TermJoin

  **The rows' drop facts at the terminal's entry** (`campaign/faithful/maps/table_sumcheck.md`, `DR j`): the blocks
  the drop loop frees, read from the rows' headers (`dAll`), are the rows' blocks (`dAll_rows`), new over the blocks
  in use at the rows' entry; the drop's words lie in the rows' buffer, apart from the caller's blocks and `Out`.
  With `tmh_mk`, the slot and the tail's blocks, `term_tail` from the rows' exit (`tm_join`).

  ## Main results

  * `dRow_row`, `dAll_rows`, `drop_facts`, `tslot_mk`, `tailB_mk`
  * `tm_join`: from the rows' exit through `term_tail`

  ## Main definitions

  * `tfj`
-/

import Rv64mcFaithful.ProofF.Bus.TableSumcheck.TermPre

namespace Rv64mc.ProofF.Bus.TableSumcheck

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared LeanVM.Protocol.Verifier
open Rv64mc.ProofF.Auto (allocFacts)
open Rv64mc.ProofF.Shared.Contracts (DotC ClmulC ESliceH)
open Rv64mc.Spec.Transcript (Apart)
open Rv64mc.ProofF.Layout.TableConstraints (ConstraintsC constraintsP)
open Rv64mc.ProofF.Layout.FormEval (FormEvalC FormFail)
open Rv64mc.ProofF.Bytecode.Evaluate (At)
open Rv64mc.ProofF.Alloc.AllocateFirstFit (AffSpecT)
open Rv64mc.ProofF.Alloc.Deallocate (DeallocSpecTC)
open Rv64mc.GenF.Verifier.Bus.TableSumcheck (Link tmpl)

variable {env : EnvH} {top : Word}

/-- A buffer's block as the drop reads it: none for a zero capacity, else the pointer and `16` times the capacity
rounded up. -/
theorem buf_drop {cap : Nat} {ptr : Word} {buf : List Hole} (hc : cap < 2 ^ 64) (hp : ptr.toNat + 16 * cap < 2 ^ 64)
    (hb : BufH ptr (16 * cap) buf) :
    (if BitVec.ofNat 64 cap = 0#64 then [] else [(⟨ptr.toNat, alignSize (BitVec.ofNat 64 cap <<< 4).toNat⟩ : Hole)])
      = buf := by
  rcases Nat.eq_zero_or_pos cap with h0 | h0
  · subst h0
    rcases hb with ⟨-, rfl⟩ | ⟨h, -⟩
    · rfl
    · omega
  · have hne : BitVec.ofNat 64 cap ≠ 0#64 := fun h => by
      have := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc] at this
      simp at this; omega
    have hs : (BitVec.ofNat 64 cap <<< 4).toNat = 16 * cap := by
      rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc, Nat.shiftLeft_eq]
      omega
    simp only [hne, ↓reduceIte]
    rw [hs, buf_blk hb (by omega) (by omega)]

/-- **A row's blocks as the drop reads them** from its header at `a`. -/
theorem dRow_row {M : MachineState} {a : Word} {r : List E × List E} {bs : List Hole} (h : RowAtH M a r bs) :
    dRow M (a + 32#64) = bs := by
  obtain ⟨b1, b2, h1, h2, rfl⟩ := h
  obtain ⟨c1, p1, e1, f1, l1, w1, u1⟩ := pvec_buf h1
  obtain ⟨c2, p2, e2, f2, l2, w2, u2⟩ := pvec_buf h2
  simp only [GenF.Layouts.VecEVecE.f0, GenF.Layouts.VecEVecE.f1, GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr,
    GenF.Layouts.E.byteSize] at e1 f1 e2 f2 w1 w2 u1 u2
  have a0 : a + 32#64 + 18446744073709551584#64 = a + BitVec.ofNat 64 0 + BitVec.ofNat 64 0 := by bv_omega
  have a8 : a + 32#64 + 18446744073709551592#64 = a + BitVec.ofNat 64 0 + BitVec.ofNat 64 8 := by bv_omega
  have a24 : a + 32#64 + 18446744073709551608#64 = a + BitVec.ofNat 64 24 + BitVec.ofNat 64 0 := by bv_omega
  have a32 : a + 32#64 = a + BitVec.ofNat 64 24 + BitVec.ofNat 64 8 := by bv_omega
  unfold dRow dB0 dB1
  rw [a0, a8, a24, e1, f1, e2]
  rw [a32, f2]
  rw [buf_drop l1 w1 u1, buf_drop l2 w2 u2]

/-- **The first `n` rows' blocks as the drop reads them.** -/
theorem dAll_rows {M : MachineState} {rp : Word} {rows : List (List E × List E)} {ebs : List (List Hole)}
    (hR : RowsOk M rp rows ebs) : ∀ n, n ≤ rows.length → dAll M (rp + 32#64) n = (ebs.take n).flatten
  | 0, _ => by simp [dAll]
  | n + 1, hn => by
    have hn' : n < ebs.length := by rw [hR.1]; omega
    rw [dAll, dAll_rows hR n (by omega), List.take_succ_eq_append_getElem hn', List.flatten_append,
      List.flatten_singleton]
    congr 1
    have e : dA (rp + 32#64) n = rp + BitVec.ofNat 64 (48 * n) + 32#64 := by unfold dA; bv_omega
    rw [e]
    exact dRow_row (hR.2 n (by omega) hn').1

/-- **The drop's facts** for the rows at `rp` (`RowsOk`), in their buffer `rb`, their blocks `ebs` new over `lv0`
and in use in `lv`; `Out` above the frame or inside the caller's blocks, apart from `rb`. -/
theorem drop_facts {M : MachineState} (hW : WindowsH env top M)
    (hroom : env.stackLimit.toNat + 0x240 ≤ top.toNat) {rp : Word} {rows : List (List E × List E)}
    {ebs : List (List Hole)} (hR : RowsOk M rp rows ebs) {rb : Hole} (hrba : rb.addr = rp.toNat)
    (hrbs : 48 * rows.length ≤ rb.size)
    (hrbb : env.alloc.bottom ≤ rb.addr ∧ rb.addr + rb.size ≤ env.alloc.top ∧ rb.addr % 8 = 0)
    {lv lv0 live : List Hole} (hnd : lv.Nodup) (hperm : lv.Perm (ebs.flatten ++ lv0))
    (hnl : ∀ b ∈ ebs.flatten, b ∉ lv0) (hl0 : ∀ b ∈ live, b ∈ lv0) (hrb0 : rb ∈ lv0)
    (hdj : ∀ b ∈ live, Disj b rb) {Out : Word → Prop}
    (hOut : ∀ y, Out y → top.toNat ≤ y.toNat ∨ ∃ b ∈ live, b.Mem y.toNat) {sl : Word} (hs0 : Out sl)
    (hs8 : Out (sl + 8#64)) :
    dAll M (rp + 32#64) rows.length = ebs.flatten ∧
      (rp + 32#64).toNat + 48 * rows.length < 2 ^ 64 ∧ (rp + 32#64).toNat % 8 = 0 ∧ 32 ≤ (rp + 32#64).toNat ∧
      (∀ k < rows.length, inWindow (dA (rp + 32#64) k + 18446744073709551584#64) 8 = true ∧
        inWindow (dA (rp + 32#64) k + 18446744073709551592#64) 8 = true ∧
        inWindow (dA (rp + 32#64) k + 18446744073709551608#64) 8 = true ∧ inWindow (dA (rp + 32#64) k) 8 = true) ∧
      ebs.flatten.Nodup ∧ (∀ b ∈ ebs.flatten, b ∈ lv ∧ b ∉ live) ∧
      (∀ k < rows.length, ∀ y, dWord (dA (rp + 32#64) k) y →
        ∃ c ∈ lv, c ∉ ebs.flatten ∧ c.Mem y.toNat) ∧
      (∀ k < rows.length, ∀ y, dWord (dA (rp + 32#64) k) y → y ≠ sl ∧ y ≠ sl + 8#64) ∧
      (∀ k < rows.length, ∀ y, dWord (dA (rp + 32#64) k) y → ¬ Out y) := by
  have hlay := env.layout
  obtain ⟨f1, f2, f3, f4⟩ := allocFacts env hW
  have hle : rp.toNat + 48 * rows.length ≤ env.alloc.top := by omega
  have := top.isLt
  have t32 : (rp + 32#64).toNat = rp.toNat + 32 := by
    rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
  -- a drop word of row `k` lies in the row's 48 bytes
  have hin : ∀ k < rows.length, ∀ y, dWord (dA (rp + 32#64) k) y →
      rp.toNat + 48 * k ≤ y.toNat ∧ y.toNat + 8 ≤ rp.toNat + 48 * k + 40 := by
    intro k hk y hy
    have ta : (dA (rp + 32#64) k).toNat = rp.toNat + 32 + 48 * k := by
      unfold dA; rw [toNat_off (by omega), t32]
    rcases hy with rfl | rfl | rfl | rfl
    · rw [toNat_neg (t := dA (rp + 32#64) k) (k := 32) rfl (by omega), ta]; omega
    · rw [toNat_neg (t := dA (rp + 32#64) k) (k := 24) rfl (by omega), ta]; omega
    · rw [toNat_neg (t := dA (rp + 32#64) k) (k := 8) rfl (by omega), ta]; omega
    · rw [ta]; omega
  have hro : ∀ k < rows.length, ∀ y, dWord (dA (rp + 32#64) k) y → ¬ Out y := by
    intro k hk y hy hO
    obtain ⟨h1, h2⟩ := hin k hk y hy
    rcases hOut y hO with h | ⟨b, hb, hm⟩
    · omega
    · have := hdj b hb
      simp only [Disj, Hole.stop, Hole.Mem] at this hm
      omega
  have hnd' := hperm.nodup_iff.1 hnd
  have hrbn : rb ∉ ebs.flatten := fun h => hnl rb h hrb0
  refine ⟨by rw [dAll_rows hR _ (le_refl _), ← hR.1, List.take_length], by omega, by omega, by omega,
    fun k hk => ?_, (List.nodup_append.1 hnd').1, fun b hb => ⟨hperm.symm.subset (List.mem_append_left _ hb),
      fun h => hnl b hb (hl0 b h)⟩, fun k hk y hy => ?_, fun k hk y hy => ⟨fun e => hro k hk y hy (e ▸ hs0),
      fun e => hro k hk y hy (e ▸ hs8)⟩, hro⟩
  · have w : ∀ y, dWord (dA (rp + 32#64) k) y → inWindow y 8 = true := fun y hy => by
      obtain ⟨h1, h2⟩ := hin k hk y hy
      exact hW.heap (by omega) (by omega)
    exact ⟨w _ (.inl rfl), w _ (.inr (.inl rfl)), w _ (.inr (.inr (.inl rfl))), w _ (.inr (.inr (.inr rfl)))⟩
  · obtain ⟨h1, h2⟩ := hin k hk y hy
    exact ⟨rb, hperm.symm.subset (List.mem_append_right _ hrb0), hrbn,
      by simp only [Hole.Mem, Hole.stop]; omega⟩

/-- **The output slot** from `Pre`'s: on the caller's stack or inside a block in use, in the windows, in
`TableSumcheckOut`. -/
theorem tslot_mk {M : MachineState} (hW : WindowsH env top M) (hroom : env.stackLimit.toNat + 0x240 ≤ top.toNat)
    {live bs : List Hole}
    {regs : Reg → Word} {m : MachineState} {t : Model.TState}
    (hpre : TranscSlotPre env live bs top (trAddr regs m) (regs .x10) GenF.Layouts.ResultTableEvaluations.byteSize t
      m) : TSlot top (TableSumcheckOut regs m) live (regs .x10) := by
  have hlay := env.layout
  obtain ⟨f1, f2, f3, f4⟩ := allocFacts env hW
  obtain ⟨-, -, -, -, hdS, hal, hoS, -⟩ := hpre
  simp only [DstOk, OffFree, GenF.Layouts.ResultTableEvaluations.byteSize] at hdS hoS
  have hst : True → top.toNat ≤ (regs .x10).toNat ∨
      ∃ b ∈ live, b.addr ≤ (regs .x10).toNat ∧ (regs .x10).toNat + 24 ≤ b.addr + b.size := by
    intro _
    rcases hdS with h | h | h
    · omega
    · exact .inl (by omega)
    · rcases hoS with h' | h' | ⟨b, hb, hb1, hb2⟩
      · omega
      · omega
      · exact .inr ⟨b, hb, hb1, hb2⟩
  have hSR : (top.toNat ≤ (regs .x10).toNat ∧ (regs .x10).toNat + 24 ≤ 0xc0000000) ∨
      (env.alloc.bottom ≤ (regs .x10).toNat ∧ (regs .x10).toNat + 24 ≤ env.alloc.top) := by
    rcases hdS with h | h | h
    · omega
    · exact .inl (by omega)
    · exact .inr (by omega)
  clear hoS hdS
  have hsw : (regs .x10).toNat + 24 ≤ 2 ^ 64 := by omega
  have s8 : (regs .x10 + 8#64).toNat = (regs .x10).toNat + 8 := by bv_omega
  have s16 : (regs .x10 + 16#64).toNat = (regs .x10).toNat + 16 := by bv_omega
  have hwin : ∀ x : Word, (regs .x10).toNat ≤ x.toNat → x.toNat + 8 ≤ (regs .x10).toNat + 24 →
      inWindow x 8 = true := by
    intro x h1 h2
    rcases hSR with h | h
    · exact hW.stackObj (by omega) (by omega)
    · exact hW.heap (by omega) (by omega)
  have hOo : ∀ x : Word, (regs .x10).toNat ≤ x.toNat → x.toNat < (regs .x10).toNat + 24 →
      TableSumcheckOut regs m x := fun x h1 h2 => .inl ⟨h1, h2⟩
  exact ⟨hst trivial, hsw, hal, hwin _ (by omega) (by omega), hwin _ (by omega) (by omega),
    hwin _ (by omega) (by omega), hOo _ (by omega) (by omega), hOo _ (by omega) (by omega),
    hOo _ (by omega) (by omega)⟩

/-- **The tail's three blocks** at the terminal's entry: the rows' buffer `rb`, the weights' `wb` and the point's
(for `n > 0`), distinct, in use, not the caller's nor the rows'. -/
theorem tailB_mk {M : MachineState} {rp wp pp : Word} {T n : Nat} (hT : T < 2 ^ 58) (hn : n ≤ 0x0555555555555555)
    {live lv3 lv : List Hole} {D : List Hole}
    (hnd : ((⟨rp.toNat, alignSize (48 * T)⟩ : Hole) :: (⟨wp.toNat, alignSize (16 * T)⟩ : Hole) :: lv3).Nodup)
    (hl : ∀ b ∈ (⟨rp.toNat, alignSize (48 * T)⟩ : Hole) :: (⟨wp.toNat, alignSize (16 * T)⟩ : Hole) :: lv3,
      b ∈ lv)
    (hD : ∀ b ∈ D, b ∉ (⟨rp.toNat, alignSize (48 * T)⟩ : Hole) ::
      (⟨wp.toNat, alignSize (16 * T)⟩ : Hole) :: lv3)
    (hl3 : ∀ b ∈ live, b ∈ lv3)
    (hpp : 0 < n → (⟨pp.toNat, alignSize (16 * n)⟩ : Hole) ∈ lv3 ∧
      (⟨pp.toNat, alignSize (16 * n)⟩ : Hole) ∉ live)
    (f128 : M.getMem (top + 18446744073709551488#64) = BitVec.ofNat 64 T)
    (f520 : M.getMem (top + 18446744073709551096#64) = wp)
    (f552 : M.getMem (top + 18446744073709551064#64) = BitVec.ofNat 64 n)
    (f544 : M.getMem (top + 18446744073709551072#64) = pp) :
    TailB top M rp (BitVec.ofNat 64 (16 * T)) live lv D := by
  have erw : rwBlk top M rp = ⟨rp.toNat, alignSize (48 * T)⟩ := by
    unfold rwBlk; rw [f128]; congr 2
    rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
      Nat.shiftLeft_eq]
    omega
  have ewt : wtBlk top M (BitVec.ofNat 64 (16 * T)) = ⟨wp.toNat, alignSize (16 * T)⟩ := by
    unfold wtBlk; rw [f520, BitVec.toNat_ofNat]; congr 2; omega
  have ept : ptBlk top M = ⟨pp.toNat, alignSize (16 * n)⟩ := by
    unfold ptBlk; rw [f544, f552]; congr 2
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    omega
  obtain ⟨hrn, hnd'⟩ := List.nodup_cons.1 hnd
  obtain ⟨hwn, -⟩ := List.nodup_cons.1 hnd'
  have hrw : (⟨rp.toNat, alignSize (48 * T)⟩ : Hole) ≠ ⟨wp.toNat, alignSize (16 * T)⟩ :=
    fun e => hrn (e ▸ List.mem_cons_self ..)
  refine ⟨fun _ => ?_, fun _ => ?_, fun h => ?_⟩
  · rw [erw]
    exact ⟨hl _ (List.mem_cons_self ..), fun h => hrn (List.mem_cons_of_mem _ (hl3 _ h)),
      fun h => hD _ h (List.mem_cons_self ..)⟩
  · rw [ewt, erw]
    exact ⟨hl _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)), fun h => hwn (hl3 _ h),
      fun h => hD _ h (List.mem_cons_of_mem _ (List.mem_cons_self ..)), fun e => hrw e.symm⟩
  · have hn0 : 0 < n := by
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · exact absurd (by rw [f552, h0]) h
      · exact h0
    obtain ⟨hp3, hpl⟩ := hpp hn0
    rw [ept, ewt, erw]
    exact ⟨hl _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp3)), hpl,
      fun h => hD _ h (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp3)),
      fun e => hrn (e ▸ List.mem_cons_of_mem _ hp3), fun e => hwn (e ▸ hp3)⟩

section Join

/-- `tf0` with the weights' size `16 T` at the frame's `0x30`. -/
abbrev tfj (L : Link) (regs : Reg → Word) (m M' : MachineState) (tables : List Model.TableRust)
    (rows : List (List E × List E)) (busForms : List (List Form)) (ws cps fps : List E) (wp rp : Word)
    (lv' : List Hole) (τ' : Nat) (top : Word) (bss : Nat → List (List Hole)) : Tf :=
  tf0 L regs m M' tables rows busForms ws cps fps wp rp (BitVec.ofNat 64 (16 * tables.length)) bss lv' τ' top

variable {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {Q : State rvIsa → Prop} {ret : Word} {rest : List Frame}

/-- **`term_tail`'s stops and exits** at the rows' exit `M'`, for the loop's data `tfj` with the forms' blocks
`bss`: the constraints' and the values' allocations, a form's and the values' `dot` failures; `Ok` and
`Err(TableSumcheckTerminal)` at the epilogue. -/
def TmK (env : EnvH) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (Q : State rvIsa → Prop) (ret top : Word)
    (rest : List Frame) (live : List Hole) (regs : Reg → Word) (m M' : MachineState)
    (tables : List Model.TableRust) (rows : List (List E × List E)) (busForms : List (List Form))
    (ws cps fps : List E) (wp rp : Word) (lv' : List Hole) (τ' : Nat) (t' : Model.TState) (cl : Word × Word)
    (bss : Nat → List (List Hole)) : Prop :=
  let c := tfj L regs m M' tables rows busForms ws cps fps wp rp lv' τ' top bss
  (t'.checked = true → ∀ k (hk : k < c.X.length) r M fr st r' m', r' .x10 = 2 →
    (¬ Room env.alloc (ttau c k) (constraintsP c.X[k].1.1.1 r M) ∨
      (c.X[k].1.1.1.opcode = 4 ∧ c.X[k].1.1.2.2.length ≤ 13)) →
    rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
  ∧ (t'.checked = true → ∀ k (hk : k < c.X.length) fr st r' m', r' .x10 = 2 ∧ 0 < c.X[k].1.2.length ∧
    ¬ Room env.alloc (ttau c k + (if c.X[k].1.1.1.opcode = 4 then alignSize 32 else 0))
      (alignSize (16 * c.X[k].1.2.length)) →
    rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
  ∧ (t'.checked = true → ∀ k (hk : k < c.X.length) fr st r' m', r' .x10 = 2 →
    (∃ j, ∃ hj : j < c.X[k].1.2.length, FormFail c.X[k].1.2[j] c.X[k].1.1.2.2) →
    rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
  ∧ (t'.checked = true → ∀ k (hk : k < c.X.length) fr st r' m', r' .x10 = 2 →
    Model.dotRust c.fps (vals c k hk) = none →
    rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
  ∧ (t'.checked = false ∨ (∀ k, TOk c k) ∧ Model.limbs (tacc c c.X.length).1 = cl → ∀ r' M'',
    r' .x2 = top + 18446744073709551040#64 →
    Mx env (TableSumcheckOut regs m) live (ers (M'.getMem (top + 18446744073709551064#64)) (ptBlk top M')
      (ers (M'.getMem (top + 18446744073709551104#64))
        (wtBlk top M' (BitVec.ofNat 64 (16 * tables.length))) lv'))
      (ttau c c.X.length) top ret regs m M'' →
    M''.getMem (regs .x10) = M'.getMem (top + 18446744073709551488#64) →
    M''.getMem (regs .x10 + 8#64) = M'.getMem (top + 18446744073709551496#64) →
    M''.getMem (regs .x10 + 16#64) = M'.getMem (top + 18446744073709551504#64) →
    (∀ y : Word, top.toNat ≤ y.toNat ∨ (∃ b ∈ ers (M'.getMem (top + 18446744073709551064#64)) (ptBlk top M')
      (ers (M'.getMem (top + 18446744073709551104#64))
        (wtBlk top M' (BitVec.ofNat 64 (16 * tables.length))) lv'), b.Mem y.toNat) →
      y ≠ regs .x10 → y ≠ regs .x10 + 8#64 → y ≠ regs .x10 + 16#64 → M''.getMem y = M'.getMem y) →
    At p i Q ret top rest 3042 r' M'')
  ∧ (t'.checked = true → (∀ k, TOk c k) → Model.limbs (tacc c c.X.length).1 ≠ cl → ∀ r' M'',
    r' .x2 = top + 18446744073709551040#64 →
    Mx env (TableSumcheckOut regs m) live (tailLv top M' rp (BitVec.ofNat 64 (16 * tables.length))
      ((dAll M' (rp + 32#64) rows.length).foldl List.erase lv'))
      (ttau c c.X.length) top ret regs m M'' →
    M''.getMem (regs .x10) = 18446744073709551615#64 → M''.getMem (regs .x10 + 8#64) = 14#64 →
    At p i Q ret top rest 3042 r' M'')

/-- **From the rows' exit to the epilogue** (label 1167): `term_tail` for the loop's data `tf0` (`tmh_mk`), the
drop's facts for the rows at `rp` (`drop_facts`), the tail's blocks (`tailB_mk`) and the slot (`tslot_mk`), from the
entry's `Pre` facts and at the rows' exit `M'` the frame's words, the weights `ws`, the rows (`RowsOk`) and their
blocks `ebs` new over the rows' buffer, the weights' and `lv3`. The stops and the exits are `term_tail`'s (`TmK`), for
each choice of the forms' blocks `bss`. -/
theorem tm_join (hp : p[i]? = some (tmpl L)) (hL : L.WF p) (hae : env.alloc = AllocEnv.image)
    (hDA7 : L.d_ALLOCATOR_7.addr = 0xa0002008#64) (hDA8 : L.d_ALLOCATOR_8.addr = 0xa0002008#64)
    (hDA9 : L.d_ALLOCATOR_9.addr = 0xa0002008#64) (hDA10 : L.d_ALLOCATOR_10.addr = 0xa0002008#64)
    (hDA11 : L.d_ALLOCATOR_11.addr = 0xa0002008#64) (hDA12 : L.d_ALLOCATOR_12.addr = 0xa0002008#64)
    (hDA13 : L.d_ALLOCATOR_13.addr = 0xa0002008#64) (hDA14 : L.d_ALLOCATOR_14.addr = 0xa0002008#64)
    (hDA8a : L.d_c48_17b0761f_at8_1.addr = 0xa0002010#64) (hDA8b : L.d_c48_17b0761f_at8_2.addr = 0xa0002010#64)
    (hF : AffSpecT env p L.allocateFirstFit.idx)
    (hH : HaltH env p L.halt.idx) {nC nD nDe nE nCl : Nat} (hC : ConstraintsC env p L.constraints.idx nC)
    (hD : DotC env p L.dot.idx nD) (hDe : DeallocSpecTC env p L.deallocate.idx nDe)
    (hE : FormEvalC env p L.evaluate.idx nE) (hCl : ClmulC env p L.clmul.idx nCl)
    (hroomC : env.stackLimit.toNat + 0x240 + nC ≤ top.toNat)
    (hroomD : env.stackLimit.toNat + 0x240 + nD ≤ top.toNat)
    (hroomDe : env.stackLimit.toNat + 0x240 + nDe ≤ top.toNat)
    (hroomE : env.stackLimit.toNat + 0x240 + nE ≤ top.toNat)
    (hroomCl : env.stackLimit.toNat + 0x240 + nCl ≤ top.toNat)
    (h16 : top.toNat % 16 = 0) {live : List Hole} {regs : Reg → Word} {m : MachineState} (hx2 : regs .x2 = top)
    {tables : List Model.TableRust} {busForms : List (List Form)} {cps fps : List E} {t : Model.TState}
    {bs : List Hole} (hAs : Apart top 32 (trAddr regs m) GenF.Layouts.Transcript.byteSize)
    (h32 : top.toNat + 32 ≤ 0xc0000000)
    (hpre : TranscSlotPre env live bs top (trAddr regs m) (regs .x10) GenF.Layouts.ResultTableEvaluations.byteSize t
      m)
    (hT58 : tables.length < 2 ^ 58)
    (hKt : tables = [] ∨ (regs .x11).toNat % 8 = 0 ∧
      KeptH env live [] top (regs .x11) (GenF.Layouts.Table.byteSize * tables.length))
    (hRt : tables = [] ∨ ReadAtH live top (regs .x11) (GenF.Layouts.Table.byteSize * tables.length))
    (hop : ∀ k (h : k < tables.length), tables[k].opcode < 6 ∧
      m.getMem (regs .x11 + BitVec.ofNat 64 (GenF.Layouts.Table.byteSize * k + GenF.Layouts.Table.opcode)) =
        BitVec.ofNat 64 tables[k].opcode)
    (hAt : tables = [] ∨ Apart (regs .x11) (GenF.Layouts.Table.byteSize * tables.length) (trAddr regs m)
      GenF.Layouts.Transcript.byteSize)
    (hTr : (regs .x11).toNat + GenF.Layouts.Table.byteSize * tables.length < 2 ^ 64)
    (hx16 : regs .x16 = BitVec.ofNat 64 busForms.length)
    (hTf : (regs .x15).toNat + GenF.Layouts.Vec.byteSize * busForms.length < 2 ^ 64)
    (hKf : busForms = [] ∨ (regs .x15).toNat % 8 = 0 ∧
      KeptH env live [] top (regs .x15) (GenF.Layouts.Vec.byteSize * busForms.length))
    (hRf : busForms = [] ∨ ReadAtH live top (regs .x15) (GenF.Layouts.Vec.byteSize * busForms.length))
    (hfm : ∀ k (h : k < busForms.length), ∃ bk,
      FormsAtH m (regs .x15 + BitVec.ofNat 64 (GenF.Layouts.Vec.byteSize * k)) busForms[k] bk ∧
        ∀ b ∈ bk, b ∈ live ∧ b.addr % 8 = 0)
    (hAf : busForms = [] ∨ Apart (regs .x15) (GenF.Layouts.Vec.byteSize * busForms.length) (trAddr regs m)
      GenF.Layouts.Transcript.byteSize)
    (hAb : ∀ k (h : k < busForms.length), ∀ bk,
      FormsAtH m (regs .x15 + BitVec.ofNat 64 (GenF.Layouts.Vec.byteSize * k)) busForms[k] bk →
        ∀ b ∈ bk, Apart (BitVec.ofNat 64 b.addr) b.size (trAddr regs m) GenF.Layouts.Transcript.byteSize)
    (hcps : ESliceH env top (regs .x17) (regs .x28) cps m)
    (hKc : KeptH env live [] top (regs .x17) (GenF.Layouts.E.byteSize * cps.length))
    (hAc : cps = [] ∨ Apart (regs .x17) (GenF.Layouts.E.byteSize * cps.length) (trAddr regs m)
      GenF.Layouts.Transcript.byteSize)
    (hfps : ESliceH env top (regs .x29) (regs .x30) fps m)
    (hKp : KeptH env live [] top (regs .x29) (GenF.Layouts.E.byteSize * fps.length))
    (hAp : fps = [] ∨ Apart (regs .x29) (GenF.Layouts.E.byteSize * fps.length) (trAddr regs m)
      GenF.Layouts.Transcript.byteSize)
    (hsum : (tables.map (·.nConstraints)).sum ≤ cps.length)
    (hNC : ∀ k, k < 6 → (L.d_c48_401b839e.hi + L.d_c48_401b839e.lo + BitVec.ofNat 64 (8 * k),
      BitVec.ofNat 64 (Model.nConstraintsRust.getD k 0)) ∈ env.data ∧
      inWindow (L.d_c48_401b839e.hi + L.d_c48_401b839e.lo + BitVec.ofNat 64 (8 * k)) 8 = true ∧
      (L.d_c48_401b839e.hi + L.d_c48_401b839e.lo + BitVec.ofNat 64 (8 * k)).toNat % 8 = 0)
    {rp wp pp : Word} {lv3 lv' : List Hole} {τ' n : Nat} {M' : MachineState}
    {rows : List (List E × List E)} {ebs : List (List Hole)} {t' : Model.TState} {ws : List E} {cl : Word × Word}
    (hM' : Mx env (TrOut regs m) live lv' τ' top ret regs m M') (hl3 : ∀ b ∈ live, b ∈ lv3)
    (hperm : lv'.Perm (ebs.flatten ++ ((⟨rp.toNat, alignSize (48 * tables.length)⟩ : Hole) ::
      (⟨wp.toNat, alignSize (16 * tables.length)⟩ : Hole) :: lv3)))
    (hnl : ∀ b ∈ ebs.flatten, b ∉ (⟨rp.toNat, alignSize (48 * tables.length)⟩ : Hole) ::
      (⟨wp.toNat, alignSize (16 * tables.length)⟩ : Hole) :: lv3)
    (hR : RowsOk M' rp rows ebs) (hrT : rows.length ≤ tables.length)
    (hn60 : n ≤ 0x0555555555555555)
    (hpp : 0 < n → (⟨pp.toNat, alignSize (16 * n)⟩ : Hole) ∈ lv3 ∧
      (⟨pp.toNat, alignSize (16 * n)⟩ : Hole) ∉ live)
    (hTs : TranscriptAtH env M' (trAddr regs m) t' bs)
    (hwt : WtAt M' wp ws) (hwl : ws.length = tables.length)
    (f440 : M'.getMem (top + 18446744073709551176#64) = regs .x11)
    (f464 : M'.getMem (top + 18446744073709551152#64) = regs .x28)
    (f472 : M'.getMem (top + 18446744073709551144#64) = regs .x17)
    (f520 : M'.getMem (top + 18446744073709551096#64) = wp)
    (f480 : M'.getMem (top + 18446744073709551136#64) = regs .x15)
    (f496 : M'.getMem (top + 18446744073709551120#64) = regs .x29)
    (f488 : M'.getMem (top + 18446744073709551128#64) = regs .x30)
    (f528 : M'.getMem (top + 18446744073709551088#64) = BitVec.ofNat 64 (16 * tables.length))
    (f576 : M'.getMem (top + 18446744073709551040#64) = regs .x16)
    (f536 : M'.getMem (top + 18446744073709551080#64) = regs .x10)
    (f552 : M'.getMem (top + 18446744073709551064#64) = BitVec.ofNat 64 n)
    (f544 : M'.getMem (top + 18446744073709551072#64) = pp)
    (f560 : M'.getMem (top + 18446744073709551056#64) = cl.1)
    (f568 : M'.getMem (top + 18446744073709551048#64) = cl.2)
    (f128 : M'.getMem (top + 18446744073709551488#64) = BitVec.ofNat 64 tables.length)
    (f120 : M'.getMem (top + 18446744073709551496#64) = rp)
    (f200 : M'.getMem (top + 18446744073709551416#64) = BitVec.ofNat 64 rows.length)
    {r : Reg → Word} (h2 : r .x2 = top + 18446744073709551040#64) (h11 : r .x11 = BitVec.ofNat 64 rows.length)
    (hK : ∀ bss, TmK env p i L Q ret top rest live regs m M' tables rows busForms ws cps fps wp rp lv' τ' t' cl
      bss) :
    At p i Q ret top rest 2334 r M' := by
  have hroom : env.stackLimit.toNat + 0x240 ≤ top.toNat := by omega
  have hW := hM'.2.2.2.2.1
  have hlay := env.layout
  obtain ⟨f1, f2, f3, f4⟩ := allocFacts env hW
  have hnd := hM'.nodup
  have hnd' := hperm.nodup_iff.1 hnd
  have hnd3 := (List.nodup_append.1 hnd').2.1
  have hl' : ∀ b ∈ (⟨rp.toNat, alignSize (48 * tables.length)⟩ : Hole) ::
      (⟨wp.toNat, alignSize (16 * tables.length)⟩ : Hole) :: lv3, b ∈ lv' :=
    fun b hb => hperm.symm.subset (List.mem_append_right _ hb)
  have hl0 : ∀ b ∈ live, b ∈ lv' :=
    fun b hb => hl' b (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hl3 b hb)))
  have hblk : ∀ b ∈ live, env.alloc.bottom ≤ b.addr ∧ b.addr + b.size ≤ env.alloc.top ∧ b.addr % 8 = 0 :=
    fun b hb => hM'.blk (hl0 b hb)
  have hOut := out_safe hpre rfl rfl
  have hOs : ∀ y, TableSumcheckOut regs m y → ¬ (top.toNat - 104 ≤ y.toNat ∧ y.toNat < top.toNat) ∧
      ¬ (env.alloc.heap ≤ y.toNat ∧ y.toNat < env.alloc.heap + env.alloc.statSize) ∧
      (¬ (env.alloc.bottom ≤ y.toNat ∧ y.toNat < env.alloc.top) ∨ ∃ b ∈ live, b.Mem y.toNat) := by
    intro y hy
    rcases hOut y hy with h | ⟨b, hb, hm⟩
    · exact ⟨by omega, by omega, .inl (by omega)⟩
    · have := hblk b hb
      have hm' := hm
      simp only [Hole.Mem, Hole.stop] at hm'
      exact ⟨by omega, by omega, .inr ⟨b, hb, hm⟩⟩
  have hOf : ∀ y, TableSumcheckOut regs m y → ¬ (env.stackLimit.toNat ≤ y.toNat ∧ y.toNat < top.toNat) := by
    intro y hy
    rcases hOut y hy with h | ⟨b, hb, hm⟩
    · omega
    · have := hblk b hb
      simp only [Hole.Mem, Hole.stop] at hm
      omega
  have hrb := hl' _ (List.mem_cons_self ..)
  have hwb := hl' _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have hle48 := le_alignSize (48 * tables.length)
  have hle16 := le_alignSize (16 * tables.length)
  obtain ⟨bss, hc⟩ := tmh_mk (τ0 := τ') hroom h16 hx2 hOs hOf hM' hl0 hT58 hKt hRt hop hAt hTr hTf hKf hRf hfm hAf
    hAb hcps hKc hAc hfps hKp hAp hsum hNC f440 f464 f472 f520 f480 f496 f488 f528 hwt hwb rfl
    (by simp only; omega) hR hrb rfl (by simp only; omega)
    (fun b hb => hperm.symm.subset (List.mem_append_left _ hb))
  obtain ⟨⟨g, hA, -⟩, -⟩ := id hM'
  have hrbn : (⟨rp.toNat, alignSize (48 * tables.length)⟩ : Hole) ∉ live :=
    fun h => (List.nodup_cons.1 hnd3).1 (List.mem_cons_of_mem _ (hl3 _ h))
  have hdj : ∀ b ∈ live, Disj b ⟨rp.toNat, alignSize (48 * tables.length)⟩ := fun b hb =>
    Layout.live_disj hA (hl0 b hb) hrb fun e => hrbn (e ▸ hb)
  have hS := tslot_mk hW hroom hpre
  obtain ⟨eD, hov, ha8, ha32, hw, hDd, hDl, hrw, hsr, hro⟩ := drop_facts hW hroom hR rfl (by simp only; omega)
    (hM'.blk hrb) hnd hperm hnl (fun b hb => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hl3 b hb)))
    (List.mem_cons_self ..) hdj hOut hS.o0 hS.o8
  have hB := tailB_mk (M := M') (top := top) (live := live) (D := ebs.flatten) hT58 hn60 hnd3 hl' hnl hl3 hpp f128
    f520 f552 f544
  have hTn := hTs.nowrap
  obtain ⟨-, ⟨-, hdT, -, -⟩, -⟩ := id hpre
  simp only [DstOk, GenF.Layouts.Transcript.byteSize] at hdT hTn
  have t352 : (trAddr regs m + 352#64).toNat = (trAddr regs m).toNat + 352 := by
    rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
  have wck : inWindow (trAddr regs m + 352#64) 1 = true := by
    rcases hdT with h | h | h
    · omega
    · exact hW.stackObj (by rw [t352]; omega) (by rw [t352]; omega)
    · exact hW.heap (by rw [t352]; omega) (by rw [t352]; omega)
  have t24 : (top + 24#64).toNat = top.toNat + 24 := by bv_omega
  have m258 : M'.getMem (top + 24#64) = trAddr regs m := by
    rw [hM'.up hx2 (by omega) (by omega) fun h => ?_, trAddr, arg, hx2]
    simp only [TrOut, Apart, GenF.Layouts.Transcript.byteSize] at h hAs; omega
  have hF64 : busForms.length < 2 ^ 64 := by simp only [GenF.Layouts.Vec.byteSize] at hTf; omega
  obtain ⟨hstopC, hstopA, hstopE, hstopD, hok, herr⟩ := hK bss
  refine term_tail (c := tfj L regs m M' tables rows busForms ws cps fps wp rp lv' τ' top bss)
    (Out := TableSumcheckOut regs m) (mR := rows.length) (F := busForms.length) (T := tables.length) (R := rp)
    (ck := t'.checked) (n := rows.length) (cl := cl) (sl := regs .x10) hp hL hae hDA7 hDA8 hDA9 hDA10 hDA11 hDA12
    hDA13 hDA14 hDA8a hDA8b hF hH hC hD hDe hE hCl hroomC hroomD hroomDe hroomE hroomCl hc hx2
    (hM'.mono fun _ h => .inr h) (by omega) hF64 (by omega) h2 h11 m258 (hW.stackObj (by omega) (by omega))
    hTs.checked wck f528 (f576.trans hx16) f120 ?_ ?_ rfl hstopC hstopA hstopE hstopD f536
    hS (by omega) f200 hov ha8 ha32 hw (by rw [eD]; exact hDd) (by rw [eD]; exact hDl) (by rw [eD]; exact hrw) hsr
    hro f560 f568 (by rw [eD]; exact hB) hok herr
  · show (((tables.zip rows).zip busForms).zip ws).length = _
    simp only [List.length_zip, hwl]; omega
  · show zM L top rp (min (min (min tables.length rows.length) busForms.length) ws.length) M' = _
    rw [hwl]; congr 1; omega

end Join

/-- info: 'Rv64mc.ProofF.Bus.TableSumcheck.tm_join' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tm_join

end Rv64mc.ProofF.Bus.TableSumcheck
