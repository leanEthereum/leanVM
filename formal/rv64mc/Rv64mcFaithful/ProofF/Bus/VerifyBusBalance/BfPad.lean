/-
  Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.BfPad

  **Part B35 of `verify_bus_balance`** (wave B2), labels 3156 to 3252: from `Pw`, `padding_weight`'s last factor
  `1 + bit(rows, log_rows)` times its low part (two `clmul` calls and the reduction), that times the block's selector
  (three `clmul` calls, Karatsuba, the reduction), the owner's table read; to `EvCall` at 3253.

  ## Main results

  * `Vx.pad_col`: the owner's table's padding row, as `Form::evaluate` reads it
  * `Vx.core_keep`: the state shared by the block loop's cuts, kept across a stack-only run
  * `ev_of`: `EvCall` from `Pw` and the new state
  * `Vx.b35`: the run
-/

import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.BlkKeep
import Rv64mcFaithful.ProofF.Shared.Lemmas.FieldBlocks
import Rv64mcFaithful.ProofF.Layout.FormEval.Defs

namespace Rv64mc.ProofF.Bus.VerifyBusBalance.Bf

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.GenF.Verifier.Bus.VerifyBusBalance (Link tmpl)
open Rv64mc.ProofF.Bus.VerifyBusBalance Rv64mc.ProofF.Bus.VerifyBusBalance.Blk
open Rv64mc.ProofF.Shared.Contracts (ClmulC)
open Rv64mc.ProofF.Layout.FormEval (RdH FormEvalPre)
open Rv64mc.Spec.Field (lo128 hi128)

variable {env : EnvH} {l : Model.LayoutRust} {bc : Model.BytecodeRust} {t : Model.TState} {bs live0 : List Hole}
  {τ0 : Nat} {R0 : Reg → Word} {m0 : MachineState} {live : List Hole} {regs : Reg → Word} {m : MachineState}
  {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {need : Nat} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame} {bl bbs : List Hole}

theorem limbs_eNew' (k : BitVec 64) : Model.limbs (Model.eNew k) = (k, 0#64) := by
  rw [Model.eNew, Model.ofK_eq_ofLimbs, Model.limbs_ofLimbs, BF64.toBitVec_ofBitVec]
  rfl

theorem clmul_zero_left (b : BitVec 64) : Model.clmul 0#64 b = 0#128 := by
  have h0 : (0#64).reverse = 0#64 := by ext i hi; simp [BitVec.getElem_reverse]
  simp [Model.clmul, Model.clmulLow, h0]

theorem and63 (lr : Nat) : (BitVec.ofNat 64 lr &&& 63#64).toNat = lr % 64 := by
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, show (63#64).toNat = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

/-- `1 + bit(n, k)` on limbs, as the code computes it: the bit's complement. -/
theorem limbs_one_bit (n : BitVec 64) (k : Nat) :
    Model.limbs (1 + Model.bitE n k) = ((n >>> (k % 64) ^^^ 18446744073709551615#64) &&& 1#64, 0#64) := by
  rw [← Model.eAdd_eq, Model.limbs_one, Model.bitE, limbs_eNew']
  simp only [Model.eAdd, Model.eOne, BitVec.xor_zero, Prod.mk.injEq, and_true]
  ext i hi
  rcases i with _ | i <;> simp

/-- **`padding_weight`'s last factor on limbs**: `(1 + bit(rows, log_rows)) * low` from the low part's limbs
`(x, x + y)`, by two carry-less products of the bit `c`. -/
theorem pw_limbs (rows : BitVec 64) (lr : Nat) (low : E) {x y : Word} (hlow : (x, x ^^^ y) = Model.limbs low) :
    Model.limbs ((1 + Model.bitE rows lr) * low) =
      (reduce64 (lo128 (Model.clmul ((rows >>> (lr % 64) ^^^ 18446744073709551615#64) &&& 1#64) x))
          (hi128 (Model.clmul ((rows >>> (lr % 64) ^^^ 18446744073709551615#64) &&& 1#64) x)),
        reduce64 (lo128 (Model.clmul ((rows >>> (lr % 64) ^^^ 18446744073709551615#64) &&& 1#64) y) ^^^
            lo128 (Model.clmul ((rows >>> (lr % 64) ^^^ 18446744073709551615#64) &&& 1#64) x))
          (hi128 (Model.clmul ((rows >>> (lr % 64) ^^^ 18446744073709551615#64) &&& 1#64) y) ^^^
            hi128 (Model.clmul ((rows >>> (lr % 64) ^^^ 18446744073709551615#64) &&& 1#64) x))) := by
  have e0 : lo128 (0#128) = 0#64 := rfl
  have e1 : hi128 (0#128) = 0#64 := rfl
  rw [← Model.eMul_eq, limbs_one_bit, ← hlow, eMul_eq_halves]
  simp only [clmul_zero_left, e0, e1, BitVec.xor_zero, BitVec.zero_shiftLeft, BitVec.zero_ushiftRight,
    BitVec.or_zero, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]

/-- **Table `o`'s padding row**, read through the layout's tables in a memory that keeps `Fr`'s frame: its length at
the table's word 16, its buffer's pointer at word 8 readable as `Form::evaluate`'s column (`RdH`), its elements. -/
theorem Vx.pad_col (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0) {M : MachineState}
    (hM : FrameW (VW env (R0 .x2) (R0 .x10) (R0 .x12) live0) m0 M) {o : Nat} (ho : o < l.tables.length)
    (sp' : Word) :
    M.getMem (blocksPtr R0 m0 GenF.Layouts.Layout.tables + BitVec.ofNat 64 (GenF.Layouts.Table.byteSize * o) +
        16#64) = BitVec.ofNat 64 (l.tables.getD o default).padding.length ∧
      (l.tables.getD o default).padding.length < 2 ^ 64 ∧
      ((l.tables.getD o default).padding = [] ∨ RdH env sp' (M.getMem (blocksPtr R0 m0 GenF.Layouts.Layout.tables +
        BitVec.ofNat 64 (GenF.Layouts.Table.byteSize * o) + 8#64))
          (16 * (l.tables.getD o default).padding.length)) ∧
      ∀ k (hk : k < (l.tables.getD o default).padding.length),
        EAtH M (M.getMem (blocksPtr R0 m0 GenF.Layouts.Layout.tables +
          BitVec.ofNat 64 (GenF.Layouts.Table.byteSize * o) + 8#64) + BitVec.ofNat 64 (16 * k))
          (Model.limbs ((l.tables.getD o default).padding[k]'hk)) := by
  have hbl := V.pre.2.2.2.2.2.1
  obtain ⟨g, hA, -⟩ := V.heap
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, bt, x1, x2, x3, x4, x5, hT, -, -, -, -, -, hbt⟩ := V.pre.2.2.1
  obtain ⟨cap, ptr, buf, ebs, -, hptr, -, hle, -, hend, hbuf, hebs, hel, hbb⟩ := hT
  have hle0 : l.tables.length ≤ cap := hle
  have hbl' : ∀ b ∈ buf ++ ebs.flatten, b ∈ bl := fun b hb => by
    rw [hbt, hbb]; simp only [List.mem_append] at hb ⊢; tauto
  have hp : blocksPtr R0 m0 GenF.Layouts.Layout.tables = ptr := by
    rw [← hptr, blocksPtr, BitVec.add_assoc]; rfl
  rw [hp]
  have hlay := env.layout
  have hao := env.alloc_ok.2.2.1
  have hst := env.stat_le_stack
  have hin : ∀ b ∈ buf ++ ebs.flatten, b ∈ live0 := fun b hb =>
    (hbl b (hbl' b hb)).1
  have hbw : ∀ b ∈ buf ++ ebs.flatten, ∀ x : Word, b.addr ≤ x.toNat → x.toNat < b.addr + b.size →
      M.getMem x = m0.getMem x := fun b hb x h1 h2 =>
    V.blk_word hM (hbl' b hb) h1 h2
  have hgo : l.tables.getD o default = l.tables[o] := List.getD_eq_getElem _ _ ho
  rw [hgo]
  obtain ⟨-, -, b1, b2, hev, -, hbs⟩ := hel o ho (by omega)
  have hb1 : ∀ b ∈ b1, b ∈ buf ++ ebs.flatten := fun b hb =>
    List.mem_append_right _ (List.mem_flatten.2 ⟨_, List.getElem_mem (by omega), hbs ▸ List.mem_append_left _ hb⟩)
  simp only [GenF.Layouts.Table.byteSize, GenF.Layouts.Table.padding, BitVec.add_zero] at hev hle hend ⊢
  obtain ⟨cap', ptr', buf', ebs', -, hp', hl', hle', hc', hend', hbuf', hebs', hel', rfl⟩ := hev
  simp only [List.length_map] at hl' hle' hel' hebs'
  -- the table's words lie in the tables' buffer
  have hcap : 0 < cap := by omega
  obtain ⟨-, b, rfl, hba, hbs'⟩ := hbuf.resolve_left fun h => by
    have := h.1; simp only [GenF.Layouts.Table.byteSize] at this; omega
  have hal := le_alignSize (80 * cap)
  simp only [GenF.Layouts.Table.byteSize] at hbs'
  have e8 : (ptr + BitVec.ofNat 64 (80 * o) + 8#64).toNat = ptr.toNat + (80 * o + 8) := by
    rw [BitVec.add_assoc, show BitVec.ofNat 64 (80 * o) + 8#64 = BitVec.ofNat 64 (80 * o + 8) by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega]
    exact toNat_add_ofNat (by omega)
  have e16 : (ptr + BitVec.ofNat 64 (80 * o) + 16#64).toNat = ptr.toNat + (80 * o + 16) := by
    rw [BitVec.add_assoc, show BitVec.ofNat 64 (80 * o) + 16#64 = BitVec.ofNat 64 (80 * o + 16) by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega]
    exact toNat_add_ofNat (by omega)
  have r8 : M.getMem (ptr + BitVec.ofNat 64 (80 * o) + 8#64) = ptr' := by
    rw [hbw b (by simp) _ (by rw [e8]; omega) (by rw [e8]; omega)]
    exact hp'
  have r16 : M.getMem (ptr + BitVec.ofNat 64 (80 * o) + 16#64) = BitVec.ofNat 64 l.tables[o].padding.length := by
    rw [hbw b (by simp) _ (by rw [e16]; omega) (by rw [e16]; omega)]
    exact hl'
  rw [r8, r16]
  refine ⟨rfl, by omega, ?_, fun k hk => ?_⟩
  · rcases Nat.eq_zero_or_pos l.tables[o].padding.length with h0 | h0
    · exact .inl (List.length_eq_zero_iff.1 h0)
    obtain ⟨-, b', rfl, hba', hbs''⟩ := hbuf'.resolve_left (by simp only [GenF.Layouts.E.byteSize]; omega)
    obtain ⟨c1, c2, c3⟩ := allocAt_block hA (hin b' (hb1 b' (by simp)))
    have := le_alignSize (16 * cap')
    simp only [GenF.Layouts.E.byteSize] at hbs'' hle' hend'
    refine .inr ⟨by omega, .inr ⟨by omega, ?_⟩⟩
    have : 16 * l.tables[o].padding.length ≤ 16 * cap' := Nat.mul_le_mul_left _ hle'
    omega
  · obtain ⟨-, b', rfl, hba', hbs''⟩ := hbuf'.resolve_left (by simp only [GenF.Layouts.E.byteSize]; omega)
    have := le_alignSize (16 * cap')
    simp only [GenF.Layouts.E.byteSize] at hbs'' hle' hend' hel'
    have hkc : 16 * (k + 1) ≤ 16 * cap' := Nat.mul_le_mul_left _ (by omega)
    obtain ⟨⟨h0, h1⟩, -⟩ := hel' k (by simpa using hk) (by omega)
    have ek : (ptr' + BitVec.ofNat 64 (16 * k)).toNat = ptr'.toNat + 16 * k := toNat_add_ofNat (by omega)
    have ek8 : (ptr' + BitVec.ofNat 64 (16 * k) + BitVec.ofNat 64 GenF.Layouts.E.c1).toNat =
        ptr'.toNat + 16 * k + 8 := by
      rw [toNat_add_ofNat (by rw [ek]; simp only [GenF.Layouts.E.c1]; omega), ek]
    simp only [List.getElem_map] at h0 h1
    refine ⟨?_, ?_⟩
    · rw [hbw b' (hb1 b' (by simp)) _ (by simp only [GenF.Layouts.E.c0, BitVec.add_zero]; rw [ek]; omega)
        (by simp only [GenF.Layouts.E.c0, BitVec.add_zero]; rw [ek]; omega)]
      exact h0
    · rw [hbw b' (hb1 b' (by simp)) _ (by rw [ek8]; omega) (by rw [ek8]; omega)]
      exact h1

/-- **Table `o`'s words 8 and 16 are readable**: inside the tables' buffer, in the heap, 8-aligned. -/
theorem Vx.tab_win (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0) {M : MachineState}
    (hw : WindowsH env top M) {o : Nat} (ho : o < l.tables.length) {c : Nat} (hc : c + 8 ≤ 80) (h8 : c % 8 = 0) :
    inWindow (blocksPtr R0 m0 GenF.Layouts.Layout.tables + BitVec.ofNat 64 (GenF.Layouts.Table.byteSize * o) +
        BitVec.ofNat 64 c) 8 = true ∧
      (blocksPtr R0 m0 GenF.Layouts.Layout.tables + BitVec.ofNat 64 (GenF.Layouts.Table.byteSize * o) +
        BitVec.ofNat 64 c).toNat % 8 = 0 := by
  have hbl := V.pre.2.2.2.2.2.1
  obtain ⟨g, hA, -⟩ := V.heap
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, bt, x1, x2, x3, x4, x5, hT, -, -, -, -, -, hbt⟩ := V.pre.2.2.1
  obtain ⟨cap, ptr, buf, ebs, -, hptr, -, hle, -, hend, hbuf, -, -, hbb⟩ := hT
  have hle0 : l.tables.length ≤ cap := hle
  have hp : blocksPtr R0 m0 GenF.Layouts.Layout.tables = ptr := by
    rw [← hptr, blocksPtr, BitVec.add_assoc]; rfl
  rw [hp]
  simp only [GenF.Layouts.Table.byteSize] at hend ⊢
  obtain ⟨-, b, rfl, hba, hbs'⟩ := hbuf.resolve_left fun h => by
    have := h.1; simp only [GenF.Layouts.Table.byteSize] at this; omega
  simp only [GenF.Layouts.Table.byteSize] at hbs'
  have hb : b ∈ bl := by rw [hbt, hbb]; simp
  obtain ⟨c1, c2, c3⟩ := allocAt_block hA (hbl b hb).1
  have hal := le_alignSize (80 * cap)
  have e : (ptr + BitVec.ofNat 64 (80 * o) + BitVec.ofNat 64 c).toNat = ptr.toNat + (80 * o + c) := by
    rw [BitVec.add_assoc, show BitVec.ofNat 64 (80 * o) + BitVec.ofNat 64 c = BitVec.ofNat 64 (80 * o + c) by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega]
    exact toNat_add_ofNat (by omega)
  exact ⟨hw.heap (by rw [e]; omega) (by rw [e]; omega), by rw [e]; omega⟩

/-- **What a block's cuts share in memory** (`AsForm`, `Pw`, `EvCall`): the frame, the side loop's words, the block
loop's, the records from `k + 1`, the layouts, `Rest`, the forms `fj` at capacities `caps`, the totals, the blocks
in use (with the block's form's `bfb`), the allocator and the top within `X`, the transcript. -/
structure Core (env : EnvH) (l : Model.LayoutRust) (bs live0 : List Hole) (R0 : Reg → Word) (m0 : MachineState)
    (τ0 : Nat) (live : List Hole) (regs : Reg → Word) (m : MachineState) (bc : Model.BytecodeRust)
    (bL wb bp bm bk bb : List Hole) (bfs : List (List Hole)) (bfm bt bfb : List Hole) (V : Bcv) (tb : Model.TState)
    (fp0 fp1 : List E) (k : Nat) (ts : List E) (S : SideVals) (fj : List (List Form)) (caps : List (List Nat))
    (X : Nat) : Prop where
  fr : Fr env live0 R0 m0 regs m
  sd : SideHd env R0 m0 regs m l
  loop : LoopAt env R0 m0 m l k (min S.tsel.length (sideBlocks l k).length) S
    (sideArgs l V.mid.w V.mid.b fp0 fp1 k).2.2.2.1 (sideArgs l V.mid.w V.mid.b fp0 fp1 k).2.2.2.2
  records : RecordsAt env l R0 m0 m V.mid.w V.mid.b fp0 fp1 (k + 1) bfs
  layouts : LayoutsAt l (spOf R0) m bL
  rest : Rest l R0 live m wb bp bm bk bb V
  forms : FormsAt l R0 live m fj caps bfm
  totals : TotalsAt R0 m ts bt
  perm : live.Perm (loopOwn bL wb bp bm bk bb bfs bfm bt k R0 m ++ bfb ++ live0)
  allocator : ∃ τ, HeapPre env.alloc live [] τ m
  budget : ∃ τ, HeapPre env.alloc live [] τ m ∧ τ + X ≤ τ0 + spentTo l bc (18 + k)
  transcript : TranscriptAtH env m (R0 .x12) tb bs

/-- **`Core` across writes to the stack below `sp'` and to frame words of `wr ⊆ Wb`** (a callee that writes only its
stack, the block's scratch, the call slots), the forms' shape at least their capacities'. -/
theorem Vx.core_keep (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0)
    {bL wb bp bm bk bb : List Hole} {bfs : List (List Hole)} {bfm bt bfb : List Hole} {B : Bcv} {tb : Model.TState}
    {fp0 fp1 : List E} {k : Nat} {ts : List E} {S : SideVals} {fj : List (List Form)} {caps : List (List Nat)}
    {X : Nat} (h : Core env l bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk bb bfs bfm bt bfb B tb fp0 fp1 k ts S fj
      caps X)
    {M' : MachineState} {wr : Nat → Prop} {sp' : Word} (hsp : sp'.toNat ≤ (spOf R0).toNat)
    (hf : FrameW (fun x => StackW env sp' (fun _ => False) x ∨ FSb R0 wr x) m M') (hw : ∀ c, wr c → Wb c)
    (hk3 : k < 3) (htv : B.mid.tv.length ≤ 3) (hsl : B.slot.length ≤ 4) (hc1 : caps.length ≤ fj.length)
    (hc2 : ∀ i (hi : i < caps.length) (hi' : i < fj.length), caps[i].length ≤ fj[i].length)
    {regs' : Reg → Word} (r2 : regs' .x2 = spOf R0) (r26 : regs' .x26 = regs .x26) (r27 : regs' .x27 = regs .x27) :
    Core env l bs live0 R0 m0 τ0 live regs' M' bc bL wb bp bm bk bb bfs bfm bt bfb B tb fp0 fp1 k ts S fj caps X := by
  have hs := V.sp_toNat
  have hwt := V.win.top_le
  have hlim := V.lim
  obtain ⟨τ, ⟨g, hA, -, -⟩, -⟩ := h.budget
  have hW : ∀ c, wr c → Wk c := fun c hc => (hw c hc).wk
  have hf' : FrameW (fun x => StepW env live sp' x ∨ FSb R0 wr x) m M' :=
    hf.mono fun x hx => hx.elim (fun h => .inl (h.elim .inl False.elim)) .inr
  have ag : Agr R0 live wr m M' := Vx.blk_agr V hA (fun _ h => h) hsp hf'
  have w : ∀ c, c < 0x5d0 → ¬ Wb c → M'.getMem (spOf R0 + BitVec.ofNat 64 c) =
      m.getMem (spOf R0 + BitVec.ofNat 64 c) := fun c h1 h2 => ag.word h1 fun h => h2 (hw c h)
  have hown : ∀ x ∈ loopOwn bL wb bp bm bk bb bfs bfm bt k R0 m, x ∈ live := fun x hx =>
    h.perm.symm.subset (List.mem_append_left _ (List.mem_append_left _ hx))
  have hS : ∀ x ∈ sideOwn bL wb bp bm bk bb bfs bfm bt R0 m, x ∈ live := fun x hx => hown x (sideOwn_sub_loopOwn x hx)
  have h0 : ∀ b ∈ live0, b ∈ live := fun b hb => h.perm.symm.subset (List.mem_append_right _ hb)
  have hP := sideOwn_parts (bL := bL) (wb := wb) (bp := bp) (bm := bm) (bk := bk) (bb := bb) (bfs := bfs) (bfm := bfm)
    (bt := bt) (R0 := R0) (m := m)
  have hB := loopOwn_bufs (bL := bL) (wb := wb) (bp := bp) (bm := bm) (bk := bk) (bb := bb) (bfs := bfs) (bfm := bfm)
    (bt := bt) (R0 := R0) (m := m) (k := k)
  have hfW : ∀ x, FSb R0 wr x → (spOf R0).toNat ≤ x.toNat ∧ x.toNat < (spOf R0).toNat + 0x568 :=
    fun x hx => by obtain ⟨c, -, hc, he⟩ := hx; exact ⟨by omega, by omega⟩
  have fr' := V.fr_keep h.fr hf' (fun x hx => hx.elim .inl fun h => .inr (.inl (hfW x h))) h0 hsp r2
  have hst := V.static fr'.frame
  have hR := h.rest.keep hA htv hsl ag (fun c hc hwc => by
    have := hw c hwc; simp [restOffs] at hc; unfold Wb at this; omega) (fun b hb => hS b (hP.1 b hb))
  have hstk : ∀ x, (StackW env sp' (fun _ => False) x ∨ FSb R0 wr x) → env.stackLimit.toNat ≤ x.toNat :=
    fun x hx => by
      rcases hx with (⟨h1, -⟩ | h1) | h1
      · exact h1
      · exact h1.elim
      · have := hfW x h1; omega
  have hpre : ∀ τ, HeapPre env.alloc live [] τ m → HeapPre env.alloc live [] τ M' := fun τ ⟨g, hA, ho, hhi⟩ =>
    ⟨g, allocAt_frameW (sp := env.stackLimit) hA hf fun x hx => notStep_frame (Nat.le_refl _) (Nat.le_refl _)
      (hstk x hx), ho, hhi⟩
  have hsw : EsAt M' (m.getMem (spOf R0 + 0x118#64) - 8#64) (sideArgs l B.mid.w B.mid.b fp0 fp1 k).2.2.2.1 :=
    wts_keep hR.1 (fun h2 => (h.loop.sw_loc.1 h2).trans (w 0x2c8 (by decide) (by decide)).symm)
      (fun h2 => (h.loop.sw_loc.2 h2).2.2) hst hk3
  refine ⟨fr', sd_keep h.sd ag hW r26 r27, loopAt_keep h.loop hA ag hw hk3 (fun x hx => hown x (hB.2.1 x hx))
    (fun x hx => hown x (hB.2.2.1 x hx)) hsw, recs_keep3 h.records ag hW (fun x hx => hS x (hP.2.2.1 x hx)) hR.1 hst,
    Vx.layouts_keep2 V h.layouts ag hW (fun x hx => hS x (hP.2.1 x hx)), hR.1,
    forms_keep2 h.forms ag hW (fun x hx => hS x (hP.2.2.2.1 x hx)) hc1 hc2,
    TotalsAt.keep h.totals ag ⟨fun h => (by decide : ¬ Wb 0x390) (hw _ h), fun h => (by decide : ¬ Wb 0x398) (hw _ h),
      fun h => (by decide : ¬ Wb 0x3a0) (hw _ h)⟩ (fun x hx => hS x (hP.2.2.2.2 x hx)), ?_,
    h.allocator.imp fun τ => hpre τ, h.budget.imp fun τ hτ => ⟨hpre τ hτ.1, hτ.2⟩,
    V.tr_keep h.transcript h.fr.proof hA hf' (fun x hx => hx.elim .inl fun h => .inr (hfW x h)) h0 hsp⟩
  rw [loopOwn_congr (M' := M') (m := m) fun c hc => w c (by simp at hc; omega) (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; unfold Wb; omega)]
  exact h.perm

/-- **`EvCall` from `Pw`'s Model and checks, `Core` at the new state, and the call's arguments.** -/
theorem ev_of {bL wb bp bm bk bb : List Hole} {bfs : List (List Hole)} {bfm bt bfb : List Hole} {B : Bcv}
    {tb : Model.TState} {fp0 fp1 : List E} {k : Nat} {fs : List (List Form)} {ts : List E} {S : SideVals} {j : Nat}
    {b : BusBlock} {fj : List (List Form)} {pr : E} {regs' : Reg → Word} {m' : MachineState}
    (h : Pw env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk bb bfs bfm bt bfb B tb fp0 fp1 k fs ts S j b fj pr)
    (hC : Core env l bs live0 R0 m0 τ0 live regs' m' bc bL wb bp bm bk bb bfs bfm bt bfb B tb fp0 fp1 k ts S
      (blocksTo l B.mid.pt k (sideArgs l B.mid.w B.mid.b fp0 fp1 k).2.2.2.1
        (sideArgs l B.mid.w B.mid.b fp0 fp1 k).2.2.2.2 S (sideBlocks l k) fs (j + 1)).1 (capsTo l k (j + 1))
      (blocksP k ((sideBlocks l k).take (j + 1) |>.foldl (blockStep k) (fcAt l k)) ((sideBlocks l k).drop (j + 1)) +
        alignSize (4 * GenF.Layouts.E.byteSize)))
    (self : regs' .x10 = spOf R0 + 0x520#64)
    (cols : regs' .x19 = blocksPtr R0 m0 GenF.Layouts.Layout.tables +
        BitVec.ofNat 64 (GenF.Layouts.Table.byteSize * b.owner) ∧
      regs' .x11 = m'.getMem (regs' .x19 + 8#64) ∧
      regs' .x12 = BitVec.ofNat 64 (l.tables.getD b.owner default).padding.length)
    (pre : ∃ bs', FormEvalPre env (Model.blockFormRust b (sideArgs l B.mid.w B.mid.b fp0 fp1 k).2.2.2.1
      (sideArgs l B.mid.w B.mid.b fp0 fp1 k).2.2.2.2) (l.tables.getD b.owner default).padding bs' regs' m')
    (weight : (regs' .x9, regs' .x20) = Model.limbs (S.tsel.getD j 0 *
      Model.paddingWeightRust (B.mid.pt.take b.logRows) (BitVec.ofNat 64 b.rows)))
    (blk : m'.getMem (spOf R0 + 0x190#64) = m.getMem (spOf R0 + 0x190#64))
    (p198 : m'.getMem (spOf R0 + 0x198#64) = m.getMem (spOf R0 + 0x198#64))
    (p188 : m'.getMem (spOf R0 + 0x188#64) = m.getMem (spOf R0 + 0x188#64))
    (form : FormAtH m' (spOf R0 + 0x520#64) (Model.blockFormRust b (sideArgs l B.mid.w B.mid.b fp0 fp1 k).2.2.2.1
      (sideArgs l B.mid.w B.mid.b fp0 fp1 k).2.2.2.2) bfb) :
    EvCall env l t bs live0 R0 m0 τ0 live regs' m' bc bL wb bp bm bk bb bfs bfm bt bfb B tb fp0 fp1 k fs ts S j b fj
      pr :=
  ⟨hC.fr, self, cols, pre, hC.sd, h.block, weight, ⟨blk.trans h.blk.1, h.blk.2⟩, by rw [p198, p188]; exact h.part,
    form, hC.loop, hC.records, hC.layouts, hC.rest, hC.forms, hC.totals, hC.perm, hC.allocator,
    hC.budget.imp fun τ hτ => ⟨hτ.1, by omega⟩, hC.transcript, h.model, h.early, h.sides_ok, h.blocks_ok,
    h.blk_owner, h.blk_side, h.blk_coords, h.blk_table, h.blk_rows⟩

set_option maxHeartbeats 220000 in -- one executor run from `Pw` to `EvCall`
set_option maxRecDepth 16384 in
set_option rv_sym.heap true in
/-- **Labels 3156 to 3252**: from `Pw` to `EvCall` at 3253. -/
theorem Vx.b35 (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0) {nC : Nat}
    (hC : ClmulC env p L.clmul.idx nC) (hnC : 0x5d0 + nC ≤ need)
    {bL wb bp bm bk bb : List Hole} {B : Bcv} {tb : Model.TState} {fp0 fp1 : List E} {bfs : List (List Hole)}
    {bt : List Hole} {k : Nat} {fs : List (List Form)} {ts : List E} {S : SideVals} :
    ∀ j live regs m bfm bfb b fj pr, Pw env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk bb bfs bfm bt bfb
      B tb fp0 fp1 k fs ts S j b fj pr →
      (∀ live' regs' m', EvCall env l t bs live0 R0 m0 τ0 live' regs' m' bc bL wb bp bm bk bb bfs bfm bt bfb B tb fp0
        fp1 k fs ts S j b fj pr → Run p i Q ret top rest m0 6506 regs' m') →
      Run p i Q ret top rest m0 6312 regs m := by
  intro j live regs m bfm bfb b fj pr h hk hcd
  have hw : WindowsH env top m := V.win.after hcd
  have hp := V.hp
  have hL := V.hL
  have hs := V.sp_toNat
  have hlim := V.lim
  have h16 := V.al
  have hwt := V.win.top_le
  have hspc : (top + 18446744073709550128#64).toNat = (spOf R0).toNat := by rw [V.sp_eq]
  have hR : regs .x2 = top + 18446744073709550128#64 := h.fr.sp.trans V.sp_eq
  -- the padding weight's factor on limbs, named
  have hlr : (B.mid.pt.take b.logRows).length = b.logRows := by
    rw [List.length_take]; have := h.blk_rows; omega
  have hq := pw_limbs (BitVec.ofNat 64 b.rows) b.logRows _ h.low
  obtain ⟨q0, hq0⟩ : ∃ x, x = (Model.limbs (Model.paddingWeightRust (B.mid.pt.take b.logRows)
      (BitVec.ofNat 64 b.rows))).1 := ⟨_, rfl⟩
  obtain ⟨q1, hq1⟩ : ∃ x, x = (Model.limbs (Model.paddingWeightRust (B.mid.pt.take b.logRows)
      (BitVec.ofNat 64 b.rows))).2 := ⟨_, rfl⟩
  have hpw : Model.paddingWeightRust (B.mid.pt.take b.logRows) (BitVec.ofNat 64 b.rows) =
      (1 + Model.bitE (BitVec.ofNat 64 b.rows) b.logRows) * (B.mid.pt.take b.logRows).zipIdx.foldl
        (fun pad (rk : E × ℕ) => (1 + Model.bitE (BitVec.ofNat 64 b.rows) rk.2) * rk.1 +
          (1 + Model.bitE (BitVec.ofNat 64 b.rows) rk.2 + rk.1) * pad) 1 := by
    simp only [Model.paddingWeightRust, hlr]
  have hqq : (q0, q1) = Model.limbs (Model.paddingWeightRust (B.mid.pt.take b.logRows) (BitVec.ofNat 64 b.rows)) := by
    rw [hq0, hq1]
  rw [hpw, hq] at hq0 hq1
  have e11 := and63 b.logRows
  rw [← h.rows.2] at e11
  generalize hP : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0 = P at V
  rv_introT hR
  rv_symTH hp stop [6394] with [hL, hnC] using [hC]
  all_goals subst hP
  · rw [hspc]; have := V.stk; omega
  · exact V.static h.fr.frame
  · rw [hspc]; have := V.stk; omega
  refine total_upd .x8 (v := q0) ?_ ?_
  · rv_mem
    rw [hq0, e11, h.rows.1]
    field_norm
    ac_rfl
  refine total_upd .x9 (v := q1) ?_ ?_
  · rv_mem
    rw [hq1, e11, h.rows.1]
    field_norm
    ac_rfl
  have f2 : FrameW (StackW env (spOf R0) fun _ => False) m m2 := by
    have f1 : FrameW (StackW env (top + 18446744073709550128#64) fun _ => False) m m1 := hret1_14
    have f1' : FrameW (StackW env (top + 18446744073709550128#64) fun _ => False) m1 m2 := hret2_14
    rw [V.sp_eq]; exact f1.trans f1' fun _ h => h
  have hcd2 : m2.code = m0.code := by rw [hret2_18, hret1_18]; exact hcd
  have hk3 := h.model.2.1
  have hmod := h.model.1
  have eA : m.getMem (top + 18446744073709550424#64) + (regs .x13 <<< 6 + regs .x10) =
      blocksPtr R0 m0 GenF.Layouts.Layout.tables + BitVec.ofNat 64 (GenF.Layouts.Table.byteSize * b.owner) := by
    have e128 : top + 18446744073709550424#64 = spOf R0 + 0x128#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
    rw [e128, h.owner.1, h.owner.2, h.sd.tables.1]
    refine congrArg (fun x => blocksPtr R0 m0 GenF.Layouts.Layout.tables + x) ?_
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, GenF.Layouts.Table.byteSize]
    rw [Nat.shiftLeft_eq]; omega
  have hTw8 := Vx.tab_win V hw (o := b.owner) (by have := h.blk_table; omega) (c := 8) (by norm_num) (by norm_num)
  have hTw16 := Vx.tab_win V hw (o := b.owner) (by have := h.blk_table; omega) (c := 16) (by norm_num) (by norm_num)
  generalize hP : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0 = P at V
  rv_symTH hp stop [6506] with [hL, hnC] using [hC]
  all_goals subst hP
  · rw [hspc]; have := V.stk; omega
  · rw [hspc]; have := V.stk; omega
  · rw [hspc]; have := V.stk; omega
  · rw [eA]; exact hTw8.1
  · rw [eA]; exact hTw8.2
  · rw [eA]; exact hTw16.1
  · rw [eA]; exact hTw16.2
  -- the memory after the five calls: only their stacks written
  have nS : ∀ x : Word, (spOf R0).toNat ≤ x.toNat → ¬ StackW env (spOf R0) (fun _ => False) x := fun x hx hw' => by
    rcases hw' with ⟨-, h'⟩ | h'
    · omega
    · exact h'
  have nS' : ∀ x : Word, (spOf R0).toNat ≤ x.toNat →
      ¬ StackW env (top + 18446744073709550128#64) (fun _ => False) x := fun x hx => by rw [← V.sp_eq]; exact nS x hx
  have e1a8 : top + 18446744073709550552#64 = spOf R0 + 0x1a8#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e1a0 : top + 18446744073709550544#64 = spOf R0 + 0x1a0#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e520 : top + 18446744073709551440#64 = spOf R0 + 0x520#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have hge : ∀ c, c < 0x5d0 → (spOf R0).toNat ≤ (spOf R0 + BitVec.ofNat 64 c).toNat := fun c hc => by
    rw [V.frame_toNat hc]; omega
  have es0 := f2 (spOf R0 + 0x1a8#64) (nS _ (hge 0x1a8 (by decide)))
  have es1 := (hret1_14 (spOf R0 + 0x1a0#64) (nS' _ (hge 0x1a0 (by decide)))).trans
    (f2 (spOf R0 + 0x1a0#64) (nS _ (hge 0x1a0 (by decide))))
  rw [← e1a8] at es0
  rw [← e1a0] at es1
  have f3 : FrameW (StackW env (spOf R0) fun _ => False) m m3 := by
    have g1 : FrameW (StackW env (spOf R0) fun _ => False) m m1 :=
      FrameW.trans f2 (by rw [V.sp_eq]; exact hret1_14) fun _ h => h
    have g2 : FrameW (StackW env (spOf R0) fun _ => False) m1 m2 := by rw [V.sp_eq]; exact hret2_14
    have g3 : FrameW (StackW env (spOf R0) fun _ => False) m2 m3 := by rw [V.sp_eq]; exact hret3_14
    exact (g1.trans g2 fun _ h => h).trans g3 fun _ h => h
  have hcd3 : m3.code = m0.code := by rw [hret3_18, hret2_18, hret1_18]; exact hcd2
  have fk : ∀ c, c < 0x5d0 → m3.getMem (spOf R0 + BitVec.ofNat 64 c) = m.getMem (spOf R0 + BitVec.ofNat 64 c) :=
    fun c hc => f3 _ (nS _ (hge c hc))
  -- the shared state kept
  have hlens := chkd_lens hmod.1
  have hfn := shp_blocksTo (l := l) (pt := B.mid.pt) (k := k) (sw := (sideArgs l B.mid.w B.mid.b fp0 fp1 k).2.2.2.1)
    (sb := (sideArgs l B.mid.w B.mid.b fp0 fp1 k).2.2.2.2) (S := S) (bl := sideBlocks l k)
    (shp_sidesTo hmod.2.2.2).1 (j + 1)
  have sc := shp_caps hfn (shp_capsTo l k (j + 1))
  have hC0 : Core env l bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk bb bfs bfm bt bfb B tb fp0 fp1 k ts S
      (blocksTo l B.mid.pt k (sideArgs l B.mid.w B.mid.b fp0 fp1 k).2.2.2.1
        (sideArgs l B.mid.w B.mid.b fp0 fp1 k).2.2.2.2 S (sideBlocks l k) fs (j + 1)).1 (capsTo l k (j + 1))
      (blocksP k ((sideBlocks l k).take (j + 1) |>.foldl (blockStep k) (fcAt l k)) ((sideBlocks l k).drop (j + 1)) +
        alignSize (4 * GenF.Layouts.E.byteSize)) :=
    ⟨h.fr, h.sd, h.loop, h.records, h.layouts, h.rest, h.forms, h.totals, h.perm, h.allocator,
      h.budget.imp fun τ hτ => ⟨hτ.1, by omega⟩, h.transcript⟩
  obtain ⟨τ, g, hA, -, -⟩ := h.allocator
  have hbf : ∀ x ∈ bfb, x ∈ live := fun x hx =>
    h.perm.symm.subset (List.mem_append_left _ (List.mem_append_right _ hx))
  have hf' : FrameW (fun x => StepW env live (spOf R0) x ∨ FSb R0 (fun _ => False) x) m m3 :=
    f3.mono fun x hx => .inl (hx.elim .inl False.elim)
  have ag : Agr R0 live (fun _ => False) m m3 := Vx.blk_agr V hA (fun _ h => h) (Nat.le_refl _) hf'
  have hfm : FormAtH m3 (spOf R0 + 0x520#64) (Model.blockFormRust b (sideArgs l B.mid.w B.mid.b fp0 fp1 k).2.2.2.1
      (sideArgs l B.mid.w B.mid.b fp0 fp1 k).2.2.2.2) bfb :=
    form_keep h.form.1 (ag.hk (c := 0x520) (by decide) ⟨id, id, id⟩) (ag.blk hbf)
  have fr3 := V.fr_keep h.fr hf' (fun x hx => hx.elim .inl fun h => by obtain ⟨c, h, -⟩ := h; exact h.elim) (fun b hb =>
    h.perm.symm.subset (List.mem_append_right _ hb)) (Nat.le_refl _) h.fr.sp
  have hot : b.owner < l.tables.length := by have := h.blk_table; omega
  have pc := Vx.pad_col V fr3.frame hot (top + 18446744073709550128#64)
  rw [← eA] at pc
  refine hk live _ m3 ?_ hcd3
  refine ev_of h ?_ ?_ ?_ ?_ ?_ (fk 0x190 (by decide)) (fk 0x198 (by decide)) (fk 0x188 (by decide)) hfm
  · exact Vx.core_keep V hC0 (Nat.le_refl _) (f3.mono fun x hx => .inl hx)
      (wr := fun _ => False) (fun _ h => h.elim) hk3 (by rw [hlens.1]) (by rw [hlens.2.1]) sc.1 sc.2
      ((Tactic.rf_get_x2 ..).trans V.sp_eq.symm) (Tactic.rf_get_x26 ..) (Tactic.rf_get_x27 ..)
  · simp only [Tactic.rf_get_x10]; exact e520
  · simp only [Tactic.rf_get_x19, Tactic.rf_get_x11, Tactic.rf_get_x12]
    exact ⟨eA, trivial, pc.1⟩
  · refine ⟨bfb, ?_, ?_, fun x hx => allocAt_block hA (hbf x hx), ?_, ?_, ?_⟩ <;>
      simp only [Tactic.rf_get_x2, Tactic.rf_get_x10, Tactic.rf_get_x11, Tactic.rf_get_x12]
    · have := V.frame_toNat (c := 0x520) (by decide)
      refine ⟨?_, .inl ⟨?_, ?_⟩⟩ <;> rw [e520, this] <;> omega
    · rw [e520]; exact hfm
    · rw [pc.1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt pc.2.1]
    · exact pc.2.2.1
    · exact pc.2.2.2
  · rw [← Model.eMul_eq, ← h.sel, ← hqq, eMul_eq_halves']
    rw [e1a8] at es0
    rw [e1a0] at es1
    simp only [Tactic.rf_get_x9, Tactic.rf_get_x20, e1a8, e1a0]
    simp only [es0, es1, Prod.mk.injEq]
    constructor <;> field_norm <;> ac_rfl

end Rv64mc.ProofF.Bus.VerifyBusBalance.Bf
