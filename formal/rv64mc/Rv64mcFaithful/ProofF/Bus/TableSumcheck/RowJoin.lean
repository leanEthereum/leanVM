/-
  Rv64mcFaithful.ProofF.Bus.TableSumcheck.RowJoin

  **`table_sumcheck` from the rows' head into the rows loop** (labels 1063 to 1161, `campaign/faithful/maps/
  table_sumcheck.md`, `RW k`): the loop's fixed data `rf0` and facts `RwH` built from the entry's `Pre` and the
  memory at the loop's entry (`rwh_mk`), the cut `RW 0`, and `rw_head` joined to `rw_loop` (`rows_join`).

  ## Main definitions

  * `rf0`

  ## Main results

  * `kept_nY`, `prot_tr`, `rwh_mk`, `rows_join`
-/

import Rv64mcFaithful.ProofF.Bus.TableSumcheck.RowHead
import Rv64mcFaithful.ProofF.Bus.TableSumcheck.RowLoop
import Rv64mcFaithful.ProofF.Bus.TableSumcheck.DvIn
import Rv64mcFaithful.ProofF.Bus.TableSumcheck.ErrExit

namespace Rv64mc.ProofF.Bus.TableSumcheck

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared LeanVM.Protocol.Verifier
open Rv64mc.Spec.Transcript (Apart)
open Rv64mc.ProofF.Bytecode.Evaluate (At)
open Rv64mc.ProofF.Alloc.AllocateFirstFit (AffSpecT)
open Rv64mc.ProofF.Auto (allocFacts)
open Rv64mc.GenF.Verifier.Bus.TableSumcheck (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame}

/-- **The rows loop's fixed data** for the entry's registers `regs` and memory `m`: the rows' buffer at `rp`, the
point `pt` at `pp`, the widths' table `TW`, the allocator's word `A`, the transcript `t₁` owning `bs`, the blocks
in use `lv0`, the top `τ0` and the memory `M0` at the loop's entry. -/
def rf0 (regs : Reg → Word) (m : MachineState) (tables : List Model.TableRust) (heights : List Nat) (rp pp TW A : Word)
    (pt : List E) (t₁ : Model.TState) (bs lv0 : List Hole) (τ0 : Nat) (M0 : MachineState) : Rf :=
  ⟨regs .x13, regs .x11, rp, pp, TW, trAddr regs m, A, tables.zip heights, tables.length, pt.length, pt, t₁, bs,
    ⟨rp.toNat, alignSize (48 * tables.length)⟩, ⟨pp.toNat, alignSize (16 * pt.length)⟩, lv0, τ0, M0⟩

/-- **A word an allocating callee entered at `top` keeps** (`KeptH`'s), outside `Out`, is outside the rows loop's
writes. -/
theorem kept_nY {Out : Word → Prop} {live : List Hole} {c : Rf} (hroom : env.stackLimit.toNat + 0x240 ≤ top.toNat)
    (hl0 : ∀ b ∈ live, b ∈ c.lv0) (hrbh : env.alloc.bottom ≤ c.rb.addr ∧ c.rb.addr + c.rb.size ≤ env.alloc.top)
    (hdj : ∀ b ∈ live, Disj b c.rb) {x : Word}
    (hK : ¬ MayWriteH env.stackLimit env.alloc live [] top (fun _ => False) x) (hO : ¬ Out x) :
    ¬ (Yw env top c c.lv0 0 x ∨ Out x) := by
  have t040 : (top + 18446744073709551040#64).toNat = top.toNat - 576 := toNat_neg rfl (by omega)
  rintro ((h | h | h | ⟨h1, h2⟩) | h)
  · refine hK ?_
    rcases stepW_lv h hl0 with ⟨h1, h2⟩ | h | h | ⟨h1, h2, hp⟩
    · exact .inl ⟨h1, by omega⟩
    · exact h.elim
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr ⟨h1, h2, hp⟩))
  · exact hK (.inl ⟨by omega, by omega⟩)
  · exact hK (.inl ⟨by omega, by omega⟩)
  · have : ∃ b ∈ live, b.Mem x.toNat := by
      by_contra hn
      exact hK (.inr (.inr (.inr ⟨by omega, by omega, fun ⟨b, hb, _, hm⟩ => hn ⟨b, hb, hm⟩⟩)))
    obtain ⟨b, hb, hm⟩ := this
    have := hdj b hb
    simp only [Disj, Hole.stop, Hole.Mem] at this hm
    omega
  · exact hO h

/-- **The transcript, its proof and its blocks are kept** by an allocating callee entered at `top` with the blocks
in use `live` (`TranscSlotPre`: off the free heap; on the caller's stack, below the stack, or in the heap). -/
theorem prot_tr (hae : env.alloc = AllocEnv.image) {live bs : List Hole} {trp sl : Word} {n : Nat}
    {t : Model.TState} {m M : MachineState} (hpre : TranscSlotPre env live bs top trp sl n t m)
    (hw : WindowsH env top M)
    (hblk : ∀ b ∈ live, env.alloc.bottom ≤ b.addr ∧ b.addr + b.size ≤ env.alloc.top ∧ b.addr % 8 = 0) :
    ∀ x : Word, (trp.toNat ≤ x.toNat ∧ x.toNat < trp.toNat + GenF.Layouts.Transcript.byteSize) ∨
      ((proofAddr m trp).toNat / 8 * 8 ≤ x.toNat ∧
        x.toNat < (proofAddr m trp).toNat + GenF.Layouts.Proof.byteSize) ∨
      (∃ b ∈ bs, b.addr / 8 * 8 ≤ x.toNat ∧ x.toNat < b.addr + b.size) →
      ¬ MayWriteH env.stackLimit env.alloc live [] top (fun _ => False) x := by
  obtain ⟨hbs, ⟨-, hdT, hrP, -⟩, hoT, hoP, -⟩ := hpre
  obtain ⟨i1, i2, -, -, -, -, -, -, -, -, i11, i12⟩ := imgFacts hae
  obtain ⟨f1, f2, f3, f4⟩ := allocFacts env hw
  have hlay := env.layout
  have inb : ∀ x : Word, (∃ b ∈ live, b.Mem x.toNat) →
      ¬ MayWriteH env.stackLimit env.alloc live [] top (fun _ => False) x := by
    rintro x ⟨b, hb, hm⟩ (⟨h1, h2⟩ | h | ⟨h1, h2⟩ | ⟨h1, h2, hp⟩)
    · have := hblk b hb; simp only [Hole.Mem, Hole.stop] at hm; omega
    · exact h
    · have := hblk b hb; simp only [Hole.Mem, Hole.stop] at hm; omega
    · exact hp ⟨b, hb, List.not_mem_nil, hm⟩
  have outb : ∀ x : Word, ¬ (env.alloc.bottom ≤ x.toNat ∧ x.toNat < env.alloc.top) →
      ¬ (env.alloc.heap ≤ x.toNat ∧ x.toNat < env.alloc.heap + env.alloc.statSize) →
      (x.toNat < env.stackLimit.toNat ∨ top.toNat ≤ x.toNat) →
      ¬ MayWriteH env.stackLimit env.alloc live [] top (fun _ => False) x := by
    rintro x n1 n2 n3 (⟨h1, h2⟩ | h | h | ⟨h1, h2, -⟩)
    · omega
    · exact h
    · exact n2 h
    · exact n1 ⟨h1, h2⟩
  rintro x (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨b, hb, h1, h2⟩)
  · simp only [OffFree, DstOk, GenF.Layouts.Transcript.byteSize] at hoT hdT h2
    rcases hoT with h | ⟨ho1, ho2⟩ | ⟨b, hb, hb1, hb2⟩
    · omega
    · refine outb x (by omega) (by omega) ?_
      rcases hdT with h | h | h
      · omega
      · right; omega
      · omega
    · exact inb x ⟨b, hb, by simp only [Hole.Mem, Hole.stop]; omega⟩
  · simp only [OffFree, ReadOk, GenF.Layouts.Proof.byteSize] at hoP hrP h2
    rcases hoP with h | ⟨ho1, ho2⟩ | ⟨b, hb, hb1, hb2⟩
    · omega
    · refine outb x (by omega) (by omega) ?_
      rcases hrP with h | ⟨-, h | h⟩
      · omega
      · left; omega
      · right; omega
    · have := hblk b hb
      exact inb x ⟨b, hb, by simp only [Hole.Mem, Hole.stop]; omega⟩
  · have := hblk b (hbs b hb)
    exact inb x ⟨b, hbs b hb, by simp only [Hole.Mem, Hole.stop]; omega⟩

/-- An index scaled to words by a shift. -/
theorem ofNat_shl3 {k : Nat} (_h : k < 2 ^ 61) : BitVec.ofNat 64 k <<< 3 = BitVec.ofNat 64 (8 * k) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

set_option maxHeartbeats 400000 in -- the loop's thirty-four facts, each from the entry's or the frame's
/-- **The rows loop's fixed facts** from the entry's `Pre` (the heights, the tables' opcodes, the transcript), the
widths' table in the static data, and the memory `M0` at the loop's entry (`rw_head`'s exit): the rows' buffer
and the weights' block `wb` new over `lv3`, the frame's words, the point `pt` at `pp`. -/
theorem rwh_mk (hae : env.alloc = AllocEnv.image) (hroom : env.stackLimit.toNat + 0x240 ≤ top.toNat)
    (h16 : top.toNat % 16 = 0) {Out : Word → Prop} {live : List Hole} {regs : Reg → Word} {m : MachineState}
    (hx2 : regs .x2 = top)
    (hOs : ∀ y, Out y → ¬ (top.toNat - 104 ≤ y.toNat ∧ y.toNat < top.toNat) ∧
      ¬ (env.alloc.heap ≤ y.toNat ∧ y.toNat < env.alloc.heap + env.alloc.statSize) ∧
      (¬ (env.alloc.bottom ≤ y.toNat ∧ y.toNat < env.alloc.top) ∨ ∃ b ∈ live, b.Mem y.toNat))
    (hOf : ∀ y, Out y → ¬ (env.stackLimit.toNat ≤ y.toNat ∧ y.toNat < top.toNat))
    (hOt : ∀ y : Word, Out y ↔
      (trAddr regs m).toNat ≤ y.toNat ∧ y.toNat < (trAddr regs m).toNat + GenF.Layouts.Transcript.byteSize)
    {tables : List Model.TableRust} {heights : List Nat} {t : Model.TState} {bs : List Hole} {sl : Word}
    (hpre : TranscSlotPre env live bs top (trAddr regs m) sl GenF.Layouts.ResultTableEvaluations.byteSize t m)
    (hT : tables.length < 2 ^ 58)
    (hU : UsizeSliceH env top (regs .x13) (regs .x14) heights m)
    (hKh : KeptH env live [] top (regs .x13) (usizeBytes * heights.length))
    (hAh : heights = [] ∨ Apart (regs .x13) (usizeBytes * heights.length) (trAddr regs m)
      GenF.Layouts.Transcript.byteSize)
    (hKt : tables = [] ∨ (regs .x11).toNat % 8 = 0 ∧
      KeptH env live [] top (regs .x11) (GenF.Layouts.Table.byteSize * tables.length))
    (hRt : tables = [] ∨ ReadAtH live top (regs .x11) (GenF.Layouts.Table.byteSize * tables.length))
    (hop : ∀ k (h : k < tables.length), tables[k].opcode < 6 ∧
      m.getMem (regs .x11 + BitVec.ofNat 64 (GenF.Layouts.Table.byteSize * k + GenF.Layouts.Table.opcode)) =
        BitVec.ofNat 64 tables[k].opcode)
    (hAt : tables = [] ∨ Apart (regs .x11) (GenF.Layouts.Table.byteSize * tables.length) (trAddr regs m)
      GenF.Layouts.Transcript.byteSize)
    (hTr : (regs .x11).toNat + GenF.Layouts.Table.byteSize * tables.length < 2 ^ 64)
    (h32 : top.toNat + 32 ≤ 0xc0000000) (hAs : Apart top 32 (trAddr regs m) GenF.Layouts.Transcript.byteSize)
    {TW : Word} (hTW : ∀ k, k < 6 → (TW + BitVec.ofNat 64 (8 * k),
      BitVec.ofNat 64 (Model.tableWidthsRust.getD k 0)) ∈ env.data ∧
      inWindow (TW + BitVec.ofNat 64 (8 * k)) 8 = true ∧ (TW + BitVec.ofNat 64 (8 * k)).toNat % 8 = 0)
    {rp pp A : Word} {pt : List E} {t₁ : Model.TState} {wb : Hole} {lv3 : List Hole} {τ0 : Nat}
    {M0 : MachineState}
    (hM0 : Mx env Out live (⟨rp.toNat, alignSize (48 * tables.length)⟩ :: wb :: lv3) τ0 top ret regs m M0)
    (hl3 : ∀ b ∈ live, b ∈ lv3)
    (mT : M0.getMem (top + 18446744073709551488#64) = BitVec.ofNat 64 tables.length)
    (mZ : M0.getMem (top + 18446744073709551416#64) = BitVec.ofNat 64 (min tables.length heights.length))
    (mn : M0.getMem (top + 18446744073709551112#64) = BitVec.ofNat 64 pt.length)
    (mP : M0.getMem (top + 18446744073709551072#64) = pp)
    (mTW : M0.getMem (top + 18446744073709551440#64) = TW)
    (hnb : pt.length ≤ 0x0555555555555555) (hzn : ∀ h ∈ heights, h ≤ pt.length)
    (hpp : 0 < pt.length → (⟨pp.toNat, alignSize (16 * pt.length)⟩ : Hole) ∈ lv3 ∧
      (⟨pp.toNat, alignSize (16 * pt.length)⟩ : Hole) ∉ live)
    (hpt : ∀ j, j < pt.length → EAtH M0 (pp + BitVec.ofNat 64 (16 * j)) (Model.limbs (pt.getD j 0)))
    (hpq : proofAddr M0 (trAddr regs m) = proofAddr m (trAddr regs m)) :
    RwH env top Out live (rf0 regs m tables heights rp pp TW A pt t₁ bs
      (⟨rp.toNat, alignSize (48 * tables.length)⟩ :: wb :: lv3) τ0 M0) := by
  have hW := hM0.2.2.2.2.1
  have hsl := hW.stackLimit_ge
  have hlay := env.layout
  obtain ⟨f1, f2, f3, f4⟩ := allocFacts env hW
  obtain ⟨i1, i2, -, -, -, -, -, -, -, -, i11, i12⟩ := imgFacts hae
  have t040 : (top + 18446744073709551040#64).toNat = top.toNat - 576 := toNat_neg rfl (by omega)
  have t24 : (top + 24#64).toNat = top.toNat + 24 := by bv_omega
  have hnd := hM0.nodup
  have hrbn := (List.nodup_cons.1 hnd).1
  have hrbl : (⟨rp.toNat, alignSize (48 * tables.length)⟩ : Hole) ∉ live :=
    fun h => hrbn (List.mem_cons_of_mem _ (hl3 _ h))
  obtain ⟨⟨g0, hA0, -⟩, -⟩ := id hM0
  have hrbh := hM0.blk (List.mem_cons_self ..)
  simp only at hrbh
  have hl0 : ∀ b ∈ live, b ∈ (⟨rp.toNat, alignSize (48 * tables.length)⟩ : Hole) :: wb :: lv3 :=
    fun b hb => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hl3 b hb))
  have hdj : ∀ b ∈ live, Disj b ⟨rp.toNat, alignSize (48 * tables.length)⟩ := fun b hb =>
    Layout.live_disj hA0 (hl0 b hb) (List.mem_cons_self ..) fun e => hrbl (e ▸ hb)
  have hblk : ∀ b ∈ live, env.alloc.bottom ≤ b.addr ∧ b.addr + b.size ≤ env.alloc.top ∧ b.addr % 8 = 0 :=
    fun b hb => hM0.blk (hl0 b hb)
  have nY : ∀ x : Word, ¬ MayWriteH env.stackLimit env.alloc live [] top (fun _ => False) x → ¬ Out x →
      ¬ (Yw env top (rf0 regs m tables heights rp pp TW A pt t₁ bs
        (⟨rp.toNat, alignSize (48 * tables.length)⟩ :: wb :: lv3) τ0 M0) ((⟨rp.toNat, alignSize (48 * tables.length)⟩ :
          Hole) :: wb :: lv3) 0 x ∨ Out x) :=
    fun x hK hO => kept_nY hroom hl0 ⟨hrbh.1, hrbh.2.1⟩ hdj hK hO
  have hOt' : ∀ y, Out y → ¬ Apart y 8 (trAddr regs m) GenF.Layouts.Transcript.byteSize := by
    intro y hy ha; have := (hOt y).1 hy; simp only [Apart] at ha; omega
  -- a word of a nonempty slice, by its offset
  have word : ∀ (q : Word) (n o : Nat), q.toNat % 8 = 0 → inWindow q n = true → o % 8 = 0 → o + 8 ≤ n →
      q.toNat + n < 2 ^ 64 → inWindow (q + BitVec.ofNat 64 o) 8 = true ∧ (q + BitVec.ofNat 64 o).toNat % 8 = 0 ∧
        (q + BitVec.ofNat 64 o).toNat = q.toNat + o := by
    intro q n o hq hw ho hon hb
    have e : (q + BitVec.ofNat 64 o).toNat = q.toNat + o := toNat_off (by omega)
    have := inWindow_iff.1 hw
    exact ⟨inWindow_iff.2 (by rw [e]; omega), by rw [e]; omega, e⟩
  refine ⟨h16, hroom, hl0, hOs, hOf, fun y h1 h2 => (hOt y).2 ⟨h1, h2⟩, List.mem_cons_self .., hrbl, rfl,
    le_alignSize _, ?_, by show tables.length < 2 ^ 64; omega, mT, ?_, mn, hnb, ?_, rfl, mP,
    fun h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hpp h).1), fun _ => rfl, le_alignSize _, hpt, ?_, ?_,
    ?_, ?_, mTW, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show (tables.zip heights).length ≤ tables.length
    rw [List.length_zip]; omega
  · show M0.getMem _ = BitVec.ofNat 64 (tables.zip heights).length
    rw [List.length_zip]; exact mZ
  · intro j hj
    simp only [rf0] at hj ⊢
    rw [List.getElem_zip]; exact hzn _ (List.getElem_mem _)
  · -- the point's words, in its block
    intro y h1 h2
    simp only [rf0] at h1 h2 ⊢
    have hn0 : 0 < pt.length := by omega
    obtain ⟨hpb, hpl⟩ := hpp hn0
    have hpb0 : (⟨pp.toNat, alignSize (16 * pt.length)⟩ : Hole) ∈
        (⟨rp.toNat, alignSize (48 * tables.length)⟩ : Hole) :: wb :: lv3 :=
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hpb)
    have hpbh := hM0.blk hpb0
    simp only at hpbh
    have hle := le_alignSize (16 * pt.length)
    rintro ((h | h | h | ⟨h3, h4⟩) | h)
    · rcases h with ⟨h5, -⟩ | h | ⟨h5, h6⟩ | ⟨-, -, hp⟩
      · omega
      · exact h
      · omega
      · exact hp ⟨_, hpb0, List.not_mem_nil, by simp only [Hole.Mem, Hole.stop]; omega⟩
    · omega
    · omega
    · have hd := Layout.live_disj hA0 (List.mem_cons_self ..) hpb0 fun e => hrbn (by
        rw [e]; exact List.mem_cons_of_mem _ hpb)
      simp only [Disj, Hole.stop] at hd
      simp only at h3 h4
      omega
    · rcases (hOs y h).2.2 with h' | ⟨b, hb, hm⟩
      · exact h' ⟨by omega, by omega⟩
      · have hd := Layout.live_disj hA0 (hl0 b hb) hpb0 fun e => hpl (e ▸ hb)
        simp only [Disj, Hole.stop, Hole.Mem] at hd hm
        omega
  · -- the prefixes' reads
    intro j hj
    simp only [rf0] at hj ⊢
    by_cases h0 : (tables.zip heights)[j].2 = 0
    · exact .inl (by rw [h0])
    have hzj : (tables.zip heights)[j].2 ≤ pt.length := by
      rw [List.getElem_zip]; exact hzn _ (List.getElem_mem _)
    have hn0 : 0 < pt.length := by omega
    have hpbh := hM0.blk (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hpp hn0).1))
    simp only at hpbh
    have hle := le_alignSize (16 * pt.length)
    have hq8 : pp.toNat / 8 * 8 = pp.toNat := by omega
    refine .inr ⟨?_, .inl ?_⟩
    · rw [hq8, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      exact hW.heap (by omega) (by omega)
    · omega
  · -- the heights
    intro j hj
    simp only [rf0] at hj ⊢
    have hj' : j < heights.length := by rw [List.length_zip] at hj; omega
    have hne : heights ≠ [] := List.ne_nil_of_length_pos (by omega)
    obtain ⟨hal, hw, -⟩ := hU.2.2.2.resolve_left hne
    have hA := hAh.resolve_left hne
    have hUb := hU.2.1
    simp only [usizeBytes, GenF.Layouts.RawVecInner.ptr] at hw hA hKh hUb
    obtain ⟨w0, a0, e0⟩ := word _ _ (8 * j) hal hw (by omega) (by omega) (by omega)
    have hK := hKh (regs .x13 + BitVec.ofNat 64 (8 * j)) (by omega) (by omega)
    have hO : ¬ Out (regs .x13 + BitVec.ofNat 64 (8 * j)) :=
      fun h => hOt' _ h (by simp only [Apart] at hA ⊢; omega)
    obtain ⟨-, v0⟩ := kept_rds hM0 hx2 hl0 hK hO w0 a0
    have hv := (hU.2.2.1 j hj').2
    simp only [usizeBytes] at hv
    refine ⟨?_, nY _ hK hO, w0, a0⟩
    rw [List.getElem_zip]; exact v0.trans hv
  · -- the tables' opcodes
    intro j hj
    simp only [rf0] at hj ⊢
    have hj' : j < tables.length := by rw [List.length_zip] at hj; omega
    have hne : tables ≠ [] := List.ne_nil_of_length_pos (by omega)
    obtain ⟨hal, hKt'⟩ := hKt.resolve_left hne
    have hA := hAt.resolve_left hne
    obtain ⟨-, hR⟩ := hRt.resolve_left hne
    simp only [GenF.Layouts.Table.byteSize] at hKt' hA hR hTr
    have e : (regs .x11 + BitVec.ofNat 64 (80 * j + 72)).toNat = (regs .x11).toNat + (80 * j + 72) :=
      toNat_off (by omega)
    have hw : inWindow (regs .x11 + BitVec.ofNat 64 (80 * j + 72)) 8 = true := by
      rcases hR with ⟨h1, h2⟩ | ⟨b, hb, h1, h2⟩
      · exact hW.stackObj (by rw [e]; omega) (by rw [e]; omega)
      · have := hblk b hb; exact hW.heap (by rw [e]; omega) (by rw [e]; omega)
    have hK := hKt' (regs .x11 + BitVec.ofNat 64 (80 * j + 72)) (by omega) (by omega)
    have hO : ¬ Out (regs .x11 + BitVec.ofNat 64 (80 * j + 72)) :=
      fun h => hOt' _ h (by simp only [Apart] at hA ⊢; omega)
    obtain ⟨-, v0⟩ := kept_rds hM0 hx2 hl0 hK hO hw (by omega)
    obtain ⟨hlt, hv⟩ := hop j hj'
    simp only [GenF.Layouts.Table.byteSize, GenF.Layouts.Table.opcode] at hv
    refine ⟨?_, ?_, nY _ hK hO, hw, by omega⟩
    · rw [List.getElem_zip]; exact v0.trans hv
    · exact Nat.le_of_lt_succ (by rw [List.getElem_zip]; exact hlt)
  · -- the widths, in the static data
    intro j hj M hs
    simp only [rf0] at hj ⊢
    have hj' : j < tables.length := by rw [List.length_zip] at hj; omega
    have hlt := (hop j hj').1
    have ho : (tables.zip heights)[j].1.opcode < 6 := by rw [List.getElem_zip]; exact hlt
    obtain ⟨hd, hw, ha⟩ := hTW _ ho
    rw [ofNat_shl3 (by omega)]
    exact ⟨env.static_data M hs _ hd, hw, ha⟩
  · -- the transcript's word
    show M0.getMem (top + 24#64) = trAddr regs m
    rw [hM0.up hx2 (by omega) (by omega) fun h => hOt' _ h (by simp only [Apart] at hAs ⊢; omega), trAddr, arg,
      hx2]
  · rintro ((h | h | h | ⟨h3, h4⟩) | h)
    · rcases h with ⟨-, h⟩ | h | ⟨-, h⟩ | ⟨-, h, -⟩
      · omega
      · exact h
      · omega
      · omega
    · omega
    · omega
    · simp only [rf0] at h3 h4
      omega
    · exact hOt' _ h (by simp only [Apart] at hAs ⊢; omega)
  · exact hW.stackObj (by omega) (by omega)
  · -- the transcript's bytes, outside the loop's writes
    intro x hx h
    rw [show proofAddr (rf0 regs m tables heights rp pp TW A pt t₁ bs
      (⟨rp.toNat, alignSize (48 * tables.length)⟩ :: wb :: lv3) τ0 M0).M0
      (rf0 regs m tables heights rp pp TW A pt t₁ bs
      (⟨rp.toNat, alignSize (48 * tables.length)⟩ :: wb :: lv3) τ0 M0).trp = proofAddr m (trAddr regs m) from hpq]
      at hx
    exact kept_nY (Out := fun _ => False) hroom hl0 ⟨hrbh.1, hrbh.2.1⟩ hdj (prot_tr hae hpre hW hblk x hx) id (.inl h)
  · -- the transcript's precondition, at each row
    intro M lv t' hl hT' hq
    obtain ⟨-, ⟨-, hd0, hr0, -⟩, -⟩ := id hpre
    simp only [GenF.Layouts.Transcript.byteSize, GenF.Layouts.Proof.byteSize, DstOk, ReadOk] at hd0 hr0
    have t448 : (top + 18446744073709551448#64).toNat = top.toNat - 168 := toNat_neg rfl (by omega)
    refine hpre.next hT' (hq.trans hpq) (fun b hb => hl b (hl0 b hb)) (by omega) ?_ (by omega) ?_ ?_ ?_
      fun b hb => ?_
    · simp only [DstOk, GenF.Layouts.ResultVecE.byteSize]; omega
    · exact .inr (.inl ⟨.inr (by omega), .inr (by omega)⟩)
    · simp only [Apart, GenF.Layouts.ResultVecE.byteSize, GenF.Layouts.Transcript.byteSize]; omega
    · simp only [Apart, GenF.Layouts.ResultVecE.byteSize, GenF.Layouts.Proof.byteSize]; omega
    · have := hblk b (hpre.1 b hb)
      have e : (BitVec.ofNat 64 b.addr).toNat = b.addr := by rw [BitVec.toNat_ofNat]; omega
      simp only [Apart, GenF.Layouts.ResultVecE.byteSize, e]; omega

/-- **A word of a heap block in use is outside `rw_head`'s writes.** -/
theorem blk_nRH {lv : List Hole} {b : Hole} {M : MachineState} {sp y : Word} (hb : b ∈ lv)
    (hbb : env.alloc.bottom ≤ b.addr ∧ b.addr + b.size ≤ env.alloc.top) (hW : WindowsH env top M)
    (hroom : env.stackLimit.toNat + 200 ≤ top.toNat) (hy : b.Mem y.toNat) :
    ¬ (StepW env lv sp y ∨ (top.toNat - 200 ≤ y.toNat ∧ y.toNat < top.toNat - 104)) := by
  obtain ⟨f1, f2, f3, f4⟩ := allocFacts env hW
  have hlay := env.layout
  simp only [Hole.Mem, Hole.stop] at hy
  rintro ((⟨h1, -⟩ | h | h | ⟨-, -, hp⟩) | ⟨h1, -⟩)
  · omega
  · exact h
  · omega
  · exact hp ⟨b, hb, List.not_mem_nil, by simp only [Hole.Mem, Hole.stop]; omega⟩
  · omega

/-- **A word an allocating callee entered at `top` keeps** is outside `rw_head`'s writes. -/
theorem nMW_nRH {live lv : List Hole} {sp x : Word}
    (hK : ¬ MayWriteH env.stackLimit env.alloc live [] top (fun _ => False) x) (hl : ∀ b ∈ live, b ∈ lv)
    (hsp : sp.toNat ≤ top.toNat) (hroom : env.stackLimit.toNat + 200 ≤ top.toNat) :
    ¬ (StepW env lv sp x ∨ (top.toNat - 200 ≤ x.toNat ∧ x.toNat < top.toNat - 104)) := by
  rintro (h | ⟨h1, h2⟩)
  · rcases stepW_lv h hl with ⟨h1, h2⟩ | h | h | h
    · exact hK (.inl ⟨h1, by omega⟩)
    · exact h.elim
    · exact hK (.inr (.inr (.inl h)))
    · exact hK (.inr (.inr (.inr h)))
  · exact hK (.inl ⟨by omega, by omega⟩)

/-- **`rw_head`'s facts at the rows' entry**: the rows' buffer at `rp` new over `lv`, the frame's words it stores,
`Mx` with the buffer in use, and the memory `M` before it kept outside its writes. -/
def HJ (env : EnvH) (Out : Word → Prop) (live lv : List Hole) (τ : Nat) (top ret : Word) (regs : Reg → Word)
    (m M : MachineState) (T h : Nat) (rp : Word) (M' : MachineState) : Prop :=
  rp.toNat % 8 = 0 ∧ env.alloc.bottom ≤ rp.toNat ∧ rp.toNat + alignSize (48 * T) ≤ env.alloc.top ∧
    M'.getMem (top + 18446744073709551488#64) = BitVec.ofNat 64 T ∧
    M'.getMem (top + 18446744073709551496#64) = rp ∧ M'.getMem (top + 18446744073709551504#64) = 0#64 ∧
    M'.getMem (top + 18446744073709551416#64) = BitVec.ofNat 64 (min T h) ∧
    Mx env Out live (⟨rp.toNat, alignSize (48 * T)⟩ :: lv) (τ + alignSize (48 * T)) top ret regs m M' ∧
    (∀ y, ¬ (StepW env lv (top + 18446744073709551040#64) y ∨ (top.toNat - 200 ≤ y.toNat ∧
      y.toNat < top.toNat - 104)) → M'.getMem y = M.getMem y)

set_option maxHeartbeats 800000 in -- `rwh_mk`'s and `RW 0`'s facts, each from `rw_head`'s exit or the entry
/-- **Labels 1063 to 1167**: `rw_head`, then for a nonempty zip `RwH` and `RW 0` (`rwh_mk`) and the rows loop
`rw_loop`, from the memory `M5` with the weights' block `wb` in use over `lv3`. Exits: label 1370 (`T = 0`), label
1167 for an empty zip or after the last row, label 1378 at the first `next_scalars` `Err`. -/
theorem rows_join (hp : p[i]? = some (tmpl L)) (hL : L.WF p) (hae : env.alloc = AllocEnv.image)
    (hDA5 : L.d_ALLOCATOR_5.addr = 0xa0002008#64) (hDA6 : L.d_ALLOCATOR_6.addr = 0xa0002008#64)
    (hF : AffSpecT env p L.allocateFirstFit.idx) (hH : HaltH env p L.halt.idx) {nM nN : Nat}
    (hMC : MemcpyGH env p L.memcpy.idx nM) (hNS : NextScalarsC env p L.nextScalars.idx nN)
    (hroomM : env.stackLimit.toNat + 0x240 + nM ≤ top.toNat) (hroomN : env.stackLimit.toNat + 0x240 + nN ≤ top.toNat)
    (h16 : top.toNat % 16 = 0) {live : List Hole} {regs : Reg → Word} {m : MachineState}
    (hx2 : regs .x2 = top)
    (hOs : ∀ y, TrOut regs m y → ¬ (top.toNat - 104 ≤ y.toNat ∧ y.toNat < top.toNat) ∧
      ¬ (env.alloc.heap ≤ y.toNat ∧ y.toNat < env.alloc.heap + env.alloc.statSize) ∧
      (¬ (env.alloc.bottom ≤ y.toNat ∧ y.toNat < env.alloc.top) ∨ ∃ b ∈ live, b.Mem y.toNat))
    (hOf : ∀ y, TrOut regs m y → ¬ (env.stackLimit.toNat ≤ y.toNat ∧ y.toNat < top.toNat))
    {tables : List Model.TableRust} {heights : List Nat} {t : Model.TState} {bs : List Hole} {sl : Word}
    (hpre : TranscSlotPre env live bs top (trAddr regs m) sl GenF.Layouts.ResultTableEvaluations.byteSize t m)
    (hT : tables.length < 2 ^ 58)
    (hU : UsizeSliceH env top (regs .x13) (regs .x14) heights m)
    (hKh : KeptH env live [] top (regs .x13) (usizeBytes * heights.length))
    (hAh : heights = [] ∨ Apart (regs .x13) (usizeBytes * heights.length) (trAddr regs m)
      GenF.Layouts.Transcript.byteSize)
    (hKt : tables = [] ∨ (regs .x11).toNat % 8 = 0 ∧
      KeptH env live [] top (regs .x11) (GenF.Layouts.Table.byteSize * tables.length))
    (hRt : tables = [] ∨ ReadAtH live top (regs .x11) (GenF.Layouts.Table.byteSize * tables.length))
    (hop : ∀ k (h : k < tables.length), tables[k].opcode < 6 ∧
      m.getMem (regs .x11 + BitVec.ofNat 64 (GenF.Layouts.Table.byteSize * k + GenF.Layouts.Table.opcode)) =
        BitVec.ofNat 64 tables[k].opcode)
    (hAt : tables = [] ∨ Apart (regs .x11) (GenF.Layouts.Table.byteSize * tables.length) (trAddr regs m)
      GenF.Layouts.Transcript.byteSize)
    (hTr : (regs .x11).toNat + GenF.Layouts.Table.byteSize * tables.length < 2 ^ 64)
    (h32 : top.toNat + 32 ≤ 0xc0000000) (hAs : Apart top 32 (trAddr regs m) GenF.Layouts.Transcript.byteSize)
    (hTW : ∀ k, k < 6 → (L.d_c48_a47cc263.hi + L.d_c48_a47cc263.lo + BitVec.ofNat 64 (8 * k),
      BitVec.ofNat 64 (Model.tableWidthsRust.getD k 0)) ∈ env.data ∧
      inWindow (L.d_c48_a47cc263.hi + L.d_c48_a47cc263.lo + BitVec.ofNat 64 (8 * k)) 8 = true ∧
      (L.d_c48_a47cc263.hi + L.d_c48_a47cc263.lo + BitVec.ofNat 64 (8 * k)).toNat % 8 = 0)
    {pp : Word} {pt : List E} {t₁ : Model.TState} {wb : Hole} {lv3 : List Hole} {τ1 : Nat} {M5 : MachineState}
    (hM5 : Mx env (TrOut regs m) live (wb :: lv3) τ1 top ret regs m M5) (hl3 : ∀ b ∈ live, b ∈ lv3)
    (m40 : M5.getMem (top + 18446744073709551104#64) = BitVec.ofNat 64 tables.length)
    (m30 : M5.getMem (top + 18446744073709551088#64) = BitVec.ofNat 64 (16 * tables.length))
    (mn : M5.getMem (top + 18446744073709551112#64) = BitVec.ofNat 64 pt.length)
    (mP : M5.getMem (top + 18446744073709551072#64) = pp)
    (m98 : M5.getMem (top + 18446744073709551192#64) = regs .x13)
    (m88 : M5.getMem (top + 18446744073709551176#64) = regs .x11)
    (hnb : pt.length ≤ 0x0555555555555555) (hzn : ∀ h ∈ heights, h ≤ pt.length)
    (hpp : 0 < pt.length → (⟨pp.toNat, alignSize (16 * pt.length)⟩ : Hole) ∈ lv3 ∧
      (⟨pp.toNat, alignSize (16 * pt.length)⟩ : Hole) ∉ live)
    (hpt : ∀ j, j < pt.length → EAtH M5 (pp + BitVec.ofNat 64 (16 * j)) (Model.limbs (pt.getD j 0)))
    (hT5 : TranscriptAtH env M5 (trAddr regs m) t₁ bs)
    (hq5 : proofAddr M5 (trAddr regs m) = proofAddr m (trAddr regs m))
    {r : Reg → Word} (h2 : r .x2 = top + 18446744073709551040#64)
    (h22 : r .x22 = BitVec.ofNat 64 heights.length)
    (hstopR : ∀ fr st r' m', r' .x10 = 2 ∧ 0 < tables.length ∧
      ¬ Room env.alloc τ1 (alignSize (48 * tables.length)) →
      rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hstopA : ∀ k (hk : k < (tables.zip heights).length) fr st r' m', r' .x10 = 2 ∧
      0 < (tables.zip heights)[k].2 ∧
      ¬ Room env.alloc (τ1 + alignSize (48 * tables.length) + (((tables.zip heights).take k).map rcost).sum)
        (alignSize (16 * (tables.zip heights)[k].2)) →
      rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hstopN : ∀ k (hk : k < (tables.zip heights).length) rows t', rowsK pt (tables.zip heights) t₁ k =
      some (rows, t') → ∀ fr st r' m', r' .x10 = 2 →
      (¬ Room env.alloc (τ1 + alignSize (48 * tables.length) + (((tables.zip heights).take k).map rcost).sum +
        allocP (GenF.Layouts.E.byteSize * (tables.zip heights)[k].2)) (collectP (tables.zip heights)[k].1.width) ∨
        nextScalarsFail (tables.zip heights)[k].1.width t') →
      rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (h0 : tables.length = 0 → ∀ r', r' .x2 = top + 18446744073709551040#64 → r' .x22 = r .x22 →
      r' .x13 = 0#64 → At p i Q ret top rest 2740 r' M5)
    (hz : ∀ (rp : Word) r' M', 0 < tables.length → min tables.length heights.length = 0 →
      r' .x2 = top + 18446744073709551040#64 → r' .x26 = rp → r' .x11 = 0#64 →
      HJ env (TrOut regs m) live (wb :: lv3) τ1 top ret regs m M5 tables.length heights.length rp M' →
      At p i Q ret top rest 2334 r' M')
    (herr : ∀ (rp : Word) (M0 : MachineState), 0 < min tables.length heights.length →
      HJ env (TrOut regs m) live (wb :: lv3) τ1 top ret regs m M5 tables.length heights.length rp M0 →
      ∀ k (hk : k < (tables.zip heights).length) r' M' lv' lv t' rows ebs pw pb,
      RE env (TrOut regs m) live top ret regs m (rf0 regs m tables heights rp pp
        (L.d_c48_a47cc263.hi + L.d_c48_a47cc263.lo) (L.d_ALLOCATOR_6.hi + L.d_ALLOCATOR_6.lo) pt t₁ bs
        (⟨rp.toNat, alignSize (48 * tables.length)⟩ :: wb :: lv3) (τ1 + alignSize (48 * tables.length)) M0) k
        (tables.zip heights)[k] r' M' lv' lv t' rows ebs pw pb → At p i Q ret top rest 2756 r' M')
    (hdone : ∀ (rp : Word) (M0 : MachineState), 0 < min tables.length heights.length →
      HJ env (TrOut regs m) live (wb :: lv3) τ1 top ret regs m M5 tables.length heights.length rp M0 →
      ∀ r' M' lv' t' rows' ebs', r' .x11 = BitVec.ofNat 64 (tables.zip heights).length →
      RW env (TrOut regs m) live top ret regs m (rf0 regs m tables heights rp pp
        (L.d_c48_a47cc263.hi + L.d_c48_a47cc263.lo) (L.d_ALLOCATOR_6.hi + L.d_ALLOCATOR_6.lo) pt t₁ bs
        (⟨rp.toNat, alignSize (48 * tables.length)⟩ :: wb :: lv3) (τ1 + alignSize (48 * tables.length)) M0)
        (tables.zip heights).length r' M' lv' t' rows' ebs' → At p i Q ret top rest 2334 r' M') :
    At p i Q ret top rest 2126 r M5 := by
  have hW := hM5.2.2.2.2.1
  have hsl := hW.stackLimit_ge
  have hlay := env.layout
  obtain ⟨f1, f2, f3, f4⟩ := allocFacts env hW
  have hroom : env.stackLimit.toNat + 0x240 ≤ top.toNat := by omega
  have hl5 : ∀ b ∈ live, b ∈ wb :: lv3 := fun b hb => List.mem_cons_of_mem _ (hl3 b hb)
  have hblk : ∀ b ∈ live, env.alloc.bottom ≤ b.addr ∧ b.addr + b.size ≤ env.alloc.top ∧ b.addr % 8 = 0 :=
    fun b hb => hM5.blk (hl5 b hb)
  have hhl : heights.length < 2 ^ 64 := by
    have := hU.2.1; simp only [usizeBytes, GenF.Layouts.RawVecInner.ptr] at this; omega
  have t040 : (top + 18446744073709551040#64).toNat = top.toNat - 576 := toNat_neg rfl (by omega)
  have hT56 : tables.length < 2 ^ 56 := by
    rcases hRt with h | ⟨-, ⟨-, h2⟩ | ⟨b, hb, -, h2⟩⟩
    · simp [h]
    · simp only [GenF.Layouts.Table.byteSize] at h2; omega
    · have := hblk b hb; simp only [GenF.Layouts.Table.byteSize] at h2; omega
  have m30' : M5.getMem (top + 18446744073709551088#64) = BitVec.ofNat 64 tables.length <<< 4 := by
    rw [m30]; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega
  refine rw_head hp hL hae hDA5 hF hH hroom h16 hM5 hx2 hl5 hT56 hhl m40 m30' h2 h22 hstopR h0 ?_
  intro rp r' M' hT0 e2 rp8 rpb rpt e26 e21 mT mrp m0 mZ hM' hkeep
  have hJ : HJ env (TrOut regs m) live (wb :: lv3) τ1 top ret regs m M5 tables.length heights.length rp M' :=
    ⟨rp8, rpb, rpt, mT, mrp, m0, mZ, hM', hkeep⟩
  refine ⟨fun hz0 e11 => hz rp r' M' hT0 hz0 e2 e26 e11 hJ, fun hm0 e8 e23 e24 e22 mTW => ?_⟩
  -- the transcript and the point at the loop's entry
  have hTn := hT5.nowrap
  have hTp : ∀ x : Word, (trAddr regs m).toNat ≤ x.toNat →
      x.toNat < (trAddr regs m).toNat + GenF.Layouts.Transcript.byteSize →
      ¬ (StepW env (wb :: lv3) (top + 18446744073709551040#64) x ∨
        (top.toNat - 200 ≤ x.toNat ∧ x.toNat < top.toNat - 104)) := fun x h1 h2 =>
    nMW_nRH (prot_tr hae hpre hW hblk x (.inl ⟨h1, h2⟩)) hl5 (by rw [t040]; omega) (by omega)
  have hq' : proofAddr M' (trAddr regs m) = proofAddr m (trAddr regs m) := by
    unfold proofAddr at hq5 ⊢
    have e : (trAddr regs m + BitVec.ofNat 64 GenF.Layouts.Transcript.proof).toNat = (trAddr regs m).toNat + 328 :=
      toNat_add_ofNat (by simp only [GenF.Layouts.Transcript.byteSize, GenF.Layouts.Transcript.proof] at hTn ⊢; omega)
    rw [hkeep _ (hTp _ (by rw [e]; omega) (by rw [e]; simp only [GenF.Layouts.Transcript.byteSize]; omega)), hq5]
  have hT' : TranscriptAtH env M' (trAddr regs m) t₁ bs := by
    refine hT5.keep hkeep hTp (fun x h1 h2 => ?_) fun b hb x h1 h2 => ?_
    · rw [hq5] at h1 h2
      exact nMW_nRH (prot_tr hae hpre hW hblk x (.inr (.inl ⟨h1, h2⟩))) hl5
        (by rw [t040]; omega) (by omega)
    · exact nMW_nRH (prot_tr hae hpre hW hblk x (.inr (.inr ⟨b, hb, h1, h2⟩))) hl5
        (by rw [t040]; omega) (by omega)
  have hpt' : ∀ j, j < pt.length → EAtH M' (pp + BitVec.ofNat 64 (16 * j)) (Model.limbs (pt.getD j 0)) := by
    intro j hj
    obtain ⟨hpb, -⟩ := hpp (by omega)
    have hpb5 : (⟨pp.toNat, alignSize (16 * pt.length)⟩ : Hole) ∈ wb :: lv3 := List.mem_cons_of_mem _ hpb
    have hpbh := hM5.blk hpb5
    simp only at hpbh
    have hle := le_alignSize (16 * pt.length)
    obtain ⟨p0, p1⟩ := hpt j hj
    simp only [GenF.Layouts.E.c0, GenF.Layouts.E.c1] at p0 p1 ⊢
    have e0 : (pp + BitVec.ofNat 64 (16 * j) + BitVec.ofNat 64 0).toNat = pp.toNat + 16 * j := by
      rw [toNat_add_ofNat (by rw [toNat_add_ofNat (by omega)]; omega), toNat_add_ofNat (by omega), Nat.add_zero]
    have e1 : (pp + BitVec.ofNat 64 (16 * j) + BitVec.ofNat 64 8).toNat = pp.toNat + 16 * j + 8 := by
      rw [toNat_add_ofNat (by rw [toNat_add_ofNat (by omega)]; omega), toNat_add_ofNat (by omega)]
    refine ⟨(hkeep _ (blk_nRH hpb5 ⟨hpbh.1, hpbh.2.1⟩ hW (by omega) ?_)).trans p0,
      (hkeep _ (blk_nRH hpb5 ⟨hpbh.1, hpbh.2.1⟩ hW (by omega) ?_)).trans p1⟩
    · simp only [Hole.Mem, Hole.stop]; rw [e0]; omega
    · simp only [Hole.Mem, Hole.stop]; rw [e1]; omega
  -- the frame's words at the loop's entry
  have kF : ∀ y : Word, top.toNat - 576 ≤ y.toNat → y.toNat < top.toNat - 200 → M'.getMem y = M5.getMem y := by
    intro y h1 h2
    refine hkeep y ?_
    rintro ((⟨-, h⟩ | h | ⟨h3, h4⟩ | ⟨h3, h4, -⟩) | ⟨h3, -⟩)
    · rw [t040] at h; omega
    · exact h
    · omega
    · omega
    · omega
  have t504 : (top + 18446744073709551112#64).toNat = top.toNat - 504 := toNat_neg rfl (by omega)
  have t544 : (top + 18446744073709551072#64).toNat = top.toNat - 544 := toNat_neg rfl (by omega)
  have mn' := (kF _ (by omega) (by omega)).trans mn
  have mP' := (kF _ (by omega) (by omega)).trans mP
  have hc := rwh_mk (M0 := M') (A := L.d_ALLOCATOR_6.hi + L.d_ALLOCATOR_6.lo) (t₁ := t₁) hae hroom h16 hx2 hOs hOf
    (fun y => Iff.rfl) hpre hT hU hKh hAh hKt hRt hop hAt hTr h32 hAs hTW hM' hl3 mT mZ mn' mP' mTW hnb hzn hpp
    hpt' hq'
  have hRW : RW env (TrOut regs m) live top ret regs m (rf0 regs m tables heights rp pp
      (L.d_c48_a47cc263.hi + L.d_c48_a47cc263.lo) (L.d_ALLOCATOR_6.hi + L.d_ALLOCATOR_6.lo) pt t₁ bs
      (⟨rp.toNat, alignSize (48 * tables.length)⟩ :: wb :: lv3) (τ1 + alignSize (48 * tables.length)) M') 0 r' M'
      (⟨rp.toNat, alignSize (48 * tables.length)⟩ :: wb :: lv3) t₁ [] [] := by
    refine ⟨e2, e8, ?_, e22, e23, ?_, e26, ?_, fun _ h => h, fun _ _ => rfl, m0, by simp [rf0], by simp,
      ⟨rfl, fun j h => absurd h (by simp)⟩, rfl, hT', rfl, rowsK_zero _ _ _⟩
    · rw [e21, m98]; simp [rf0]
    · rw [e24, m88]; simp [rf0]
    · simpa [rtau, rf0] using hM'
  have hzl : (tables.zip heights).length = min tables.length heights.length := List.length_zip
  exact rw_loop hp hL hae hDA6 hF hH hMC hNS hroomM hroomN hc hx2 rfl
    (fun k hk => hstopA k hk) (fun k hk rows t' h => hstopN k hk rows t' h)
    (herr rp M' hm0 hJ) (hdone rp M' hm0 hJ) ((tables.zip heights).length - 1) 0 (by simp only [rf0]; omega)
    r' M' _ t₁ [] [] hRW

/-- info: 'Rv64mc.ProofF.Bus.TableSumcheck.rows_join' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rows_join

end Rv64mc.ProofF.Bus.TableSumcheck
