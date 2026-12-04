/-
  Rv64mcFaithful.ProofF.Layout.Flushes.Memory.Col

  **`memory`'s `col` call** (label 51, pc 103): `col(count, 1)` into the frame's slot `sp + 48` through `ColC`
  (`ContractTH.call`), from `S1` to `S2`: the column's blocks `cbs` fresh beside the constant's buffer, the prefix
  and the saved registers kept; the callee's stop is `memory`'s, at the higher peak `memoryP`.

  ## Main definitions

  * `S2`

  ## Main results

  * `notW_blk`: a word of a protected block is outside a heap contract's write set
  * `col_call`
-/

import Rv64mcFaithful.ProofF.Layout.Flushes.Memory.Entry
import Rv64mcFaithful.ProofF.Layout.Concat.Defs

namespace Rv64mc.ProofF.Layout.Flushes.Memory

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Alloc.Hyps
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier
open Rv64mc.GenF.Verifier.Layout.Flushes.Memory (Link tmpl)

/-- **The state after the `col` call** (label 52): `S1`'s with the column `colRust count 1` at `sp + 48` owning
`cbs`, fresh beside the constant's buffer and the entry's blocks. -/
structure S2 (env : EnvH) (top ret : Word) (R0 : Reg → Word) (m0 : MachineState) (live : List Hole) (τ : Nat)
    (address : Form) (abs : List Hole) (q : Nat) (cbs : List Hole) (R : Reg → Word) (M : MachineState) (g : LHeap)
    (lv : List Hole) : Prop where
  r2 : R .x2 = spOf top
  r8 : R .x8 = 0xa0002010#64
  r9 : R .x9 = BitVec.ofNat 64 q
  r18 : R .x18 = R0 .x13
  r19 : R .x19 = R0 .x12
  r20 : R .x20 = R0 .x10
  r22 : R .x22 = 0xa0002008#64
  r24 : R .x24 = R0 .x24
  r25 : R .x25 = R0 .x25
  r26 : R .x26 = R0 .x26
  r27 : R .x27 = R0 .x27
  mem : AllocAt env.alloc M g lv
  perm : lv.Perm (cbs ++ ⟨q, 40⟩ :: live)
  cnew : ∀ b ∈ cbs, b ∉ (⟨q, 40⟩ : Hole) :: live ∧ b.stop ≤ τ + (40 + colP)
  hi : g.list.hi ≤ τ + (40 + colP)
  fresh : (⟨q, 40⟩ : Hole) ∉ live
  qlo : env.alloc.bottom ≤ q
  qhi : q + 40 ≤ env.alloc.top
  q8 : q % 8 = 0
  frame : FrameW (StepW env live top) m0 M
  saved : Saved top ret R0 M
  static : env.Static M
  code : M.code = m0.code
  cst : FormAtH M (spOf top) (Model.constantRust gen) [⟨q, 40⟩]
  cap0 : M.getMem (BitVec.ofNat 64 q) = 0#64
  addr : FormAtH M (spOf top + 24#64) address abs
  col : FormAtH M (spOf top + 48#64) (Model.colRust (R0 .x12).toNat 1) cbs

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {needC needK needD : Nat} {top ret : Word}
  {m0 : MachineState} {R0 : Reg → Word} {live own : List Hole} {τ : Nat} {f : Flushes} {address : Form}
  {values : List Form} {ebs abs vbs : List Hole}

/-- **A word of a block in use and not owned is outside a heap contract's write set**, when `Out` misses it. -/
theorem notW_blk {lv own' : List Hole} {Out : (Reg → Word) → MachineState → Word → Prop} {regs : Reg → Word}
    {m M mw : MachineState} {g : LHeap} (hw : WindowsH env top mw) (hA : AllocAt env.alloc M g lv) {b : Hole}
    (hb : b ∈ lv) (hbo : b ∉ own') {x : Word} (hx : b.Mem x.toNat) (ho : ¬ Out regs m x) :
    ¬ HeapW env lv own' Out regs m x := by
  obtain ⟨f1, f2, f3, -⟩ := Rv64mc.ProofF.Auto.allocFacts env hw
  have hk := hA.1.2.2.1.block b hb
  have e1 := hA.1.1
  have e2 := hA.1.2.1
  simp only [Hole.Mem, Hole.stop] at hx hk
  rintro (h | h | h | ⟨-, -, hp⟩)
  · omega
  · exact ho h
  · omega
  · exact hp ⟨b, hb, hbo, by simp only [Hole.Mem, Hole.stop]; omega⟩

/-- **The `col` call**: from `S1` at pc 103 to `S2` at pc 104; the callee's stop is `memory`'s. -/
theorem col_call (F : Fx env p i L needC needK needD top m0 R0 live own τ f address values ebs abs vbs)
    {Q : State rvIsa → Prop} {rest : List Frame}
    (hstop : ∀ fr st r' m', HeapStop env.alloc τ (memoryP f.push.length f.pull.length address (R0 .x12).toNat values)
      R0 m0 r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    {q : Nat} {R : Reg → Word} {M : MachineState} {g : LHeap}
    (hS : S1 env top ret R0 m0 live τ address abs q L.s1.hi R M g)
    (hk : ∀ cbs R' M' g' lv', S2 env top ret R0 m0 live τ address abs q cbs R' M' g' lv' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 104, ret, top⟩ :: rest, R', M'⟩) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 103, ret, top⟩ :: rest, R, M⟩ := by
  have hw := F.win
  obtain ⟨f1, f2, f3, f4⟩ := Rv64mc.ProofF.Auto.allocFacts env hw
  have hstk := F.stkC
  have hal := F.al
  have hsl := hw.stackLimit_ge
  have eS : (spOf top).toNat = top.toNat - 144 := toNat_neg rfl (by omega)
  have e48 : (spOf top + 48#64).toNat = top.toNat - 96 := by rw [toNat_add_ofNat (by omega), eS]; omega
  have a40 : alignSize 40 = 40 := by decide
  have hq40 : (⟨q, 40⟩ : Hole).stop ≤ τ + 40 := by
    have := hS.mem.1.2.2.1.stop_le_hi (List.mem_cons_self ..); have := hS.hi; omega
  have u2 : updReg R .x1 (L.base + 0xd0#64) .x2 = spOf top := (Concat.upd_ne (by decide)).trans hS.r2
  have u10 : updReg R .x1 (L.base + 0xd0#64) .x10 = spOf top + 48#64 := (Concat.upd_ne (by decide)).trans hS.r10
  have u11 : updReg R .x1 (L.base + 0xd0#64) .x11 = R0 .x12 := (Concat.upd_ne (by decide)).trans hS.r11
  have u12 : updReg R .x1 (L.base + 0xd0#64) .x12 = 1#64 := (Concat.upd_ne (by decide)).trans hS.r12
  have hP : 40 + colP ≤ memoryP f.push.length f.pull.length address (R0 .x12).toNat values := by
    unfold memoryP; simp only [GenF.Layouts.VecUsizeE.byteSize, a40]; omega
  have hmq : ∀ x : Word, (⟨q, 40⟩ : Hole).Mem x.toNat → top.toNat - 96 ≤ x.toNat → False := fun x hx h => by
    simp only [Hole.Mem, Hole.stop] at hx; have := hS.qhi; omega
  refine ContractTH.call F.hcol (live := ⟨q, 40⟩ :: live) (own := []) (τ := τ + 40) F.hp rfl
    (callee_site F.hL.col F.hL.s1 hS.r1) (by rw [hS.r2, eS]; omega) hS.static (by rw [hS.r2, eS]; omega)
    (by rw [hS.r2]; exact (hw.after hS.code).callee (by rw [eS]; omega)) hS.mem (by simp) hS.hi
    ⟨rfl, by
      rw [u2, u10, e48]
      exact ⟨by omega, .inl ⟨by rw [eS]; omega, by simp only [GenF.Layouts.Form.byteSize]; omega⟩⟩⟩
    ?_ ?_
  · intro fr st r' m' ⟨h10', hr⟩
    exact hstop fr st r' m' ⟨h10', fun hroom => hr (by unfold Room at *; omega)⟩
  · intro r' m' g' lv' hA' hrel ⟨cbs, hF, hperm, hfresh⟩ habi hfr' hst' hcode'
    rw [u10, u11, u12] at hF
    rw [hS.r2] at habi
    obtain ⟨a2, a8, a9, a18, a19, a20, -, a22, -, a24, a25, a26, a27⟩ := Concat.abiRegs_upd habi
    have hcn : ∀ b ∈ cbs, b ∉ (⟨q, 40⟩ : Hole) :: live ∧ b.stop ≤ τ + (40 + colP) := fun b hb =>
      ⟨hfresh b hb, by have := hrel.2 b (hperm.mem_iff.2 (List.mem_append_left _ hb)) (hfresh b hb); omega⟩
    have hOut : ∀ a : Word, FormOut (updReg R .x1 (L.base + 0xd0#64)) M a →
        top.toNat - 96 ≤ a.toNat ∧ a.toNat < top.toNat - 72 := fun a ha => by
      unfold FormOut at ha; rw [u10, e48] at ha; simp only [GenF.Layouts.Form.byteSize] at ha; omega
    have hW : ∀ a, ¬ StepW env live top a →
        ¬ HeapW env (⟨q, 40⟩ :: live) [] FormOut (updReg R .x1 (L.base + 0xd0#64)) M a := fun a ha hw' => ha (by
      rcases hw' with ⟨h1, h3⟩ | h1 | h1 | ⟨h1, h3, hp⟩
      · rw [u2, eS] at h3; exact StepW.stack h1 (by omega)
      · have := hOut a h1; exact StepW.stack (by omega) (by omega)
      · exact .inr (.inr (.inl h1))
      · exact StepW.free h1 h3 fun b hb hm => hp ⟨b, List.mem_cons_of_mem _ hb, by simp, hm⟩)
    -- words at and above `sp`, outside the column's slot and the heap, are kept
    have hkeep : ∀ a : Word, top.toNat - 144 ≤ a.toNat → (a.toNat < top.toNat - 96 ∨ top.toNat - 72 ≤ a.toNat) →
        m'.getMem a = M.getMem a := fun a h1 h3 =>
      HeapW.keeps hfr' (by rw [u2, eS]; omega) (fun h => by have := hOut a h; omega) (by omega) (by omega)
    have hblk : ∀ x : Word, (⟨q, 40⟩ : Hole).Mem x.toNat → m'.getMem x = M.getMem x := fun x hx =>
      hfr' x (notW_blk (own' := []) hw hS.mem (List.mem_cons_self ..) (by simp) hx fun h => hmq x hx (hOut x h).1)
    have hlv : ∀ b ∈ live, ∀ x : Word, b.addr ≤ x.toNat → x.toNat < b.addr + b.size → m'.getMem x = M.getMem x :=
      fun b hb x h1 h3 => hfr' x (notW_blk (own' := []) hw hS.mem (List.mem_cons_of_mem _ hb) (by simp)
        (by simp only [Hole.Mem, Hole.stop]; omega) fun h => by
          have := hOut x h; have := F.live_bound hb; simp only [Hole.stop] at this; omega)
    have hhdr : ∀ (a : Word) (o : Nat), top.toNat - 144 ≤ a.toNat → a.toNat + o + 8 ≤ top.toNat - 96 → o ≤ 16 →
        m'.getMem (a + BitVec.ofNat 64 o) = M.getMem (a + BitVec.ofNat 64 o) := fun a o h1 h3 h4 => by
      have e : (a + BitVec.ofNat 64 o).toNat = a.toNat + o := toNat_add_ofNat (by omega)
      exact hkeep _ (by rw [e]; omega) (.inl (by rw [e]; omega))
    have eA24 : (spOf top + 24#64).toNat = top.toNat - 120 := by rw [toNat_add_ofNat (by omega), eS]; omega
    refine hk cbs r' m' g' lv'
      { r2 := a2, r8 := a8.trans hS.r8, r9 := a9.trans hS.r9, r18 := a18.trans hS.r18,
        r19 := a19.trans hS.r19, r20 := a20.trans hS.r20, r22 := a22.trans hS.r22, r24 := a24.trans hS.r24,
        r25 := a25.trans hS.r25, r26 := a26.trans hS.r26, r27 := a27.trans hS.r27, mem := hA', perm := hperm,
        cnew := hcn, hi := ?_, fresh := hS.fresh, qlo := hS.qlo, qhi := hS.qhi, q8 := hS.q8,
        frame := fun a ha => (hfr' a (hW a ha)).trans (hS.frame a ha),
        saved := saved_keep (by omega) hS.saved fun a h1 h3 => hkeep a (by omega) (.inr h1),
        static := hst', code := hcode'.trans hS.code, cst := ?_, cap0 := ?_, addr := ?_, col := hF }
    · obtain ⟨h0, hA0, -, hτ0⟩ := F.hheap
      refine Concat.hi_le_new env.alloc_ok.2.1 hA0 hτ0 hA' (fun b hb hbl => ?_)
        fun b _ hbl => (F.live_bound hbl).2.2.1
      rcases List.mem_append.1 (hperm.mem_iff.1 hb) with h | h
      · exact (hcn b h).2
      · rcases List.mem_cons.1 h with rfl | h
        · omega
        · exact absurd h hbl
    · refine formAtH_congr hS.cst (fun o ho => hhdr _ o (by rw [eS]) (by rw [eS]; omega) (by omega)) ?_
      rintro y ⟨b, hb, hm⟩
      rw [List.mem_singleton] at hb; subst hb
      exact hblk y hm
    · rw [← hS.cap0]
      exact hblk _ (by simp only [Hole.Mem, Hole.stop, BitVec.toNat_ofNat]; have := hS.qhi; omega)
    · refine formAtH_congr hS.addr (fun o ho => hhdr _ o (by rw [eA24]; omega) (by rw [eA24]; omega) (by omega)) ?_
      rintro y ⟨b, hb, hm⟩
      obtain ⟨hown, -⟩ := F.pre
      exact hlv b (F.hheap.choose_spec.2.1 b (hown ▸ List.mem_append_right _ hb)) y hm.1 hm.2

end Rv64mc.ProofF.Layout.Flushes.Memory
