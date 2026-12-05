/-
  Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.B31Base

  **What part B31 of `verify_bus_balance` carries between its runs** (wave B2), labels 2668 to 2796: from `Chkd`,
  the fingerprints of the push and pull sides (closure 2 twice, the pull side's `pc` from `pow`), the empty totals,
  `forms = vec![vec![Form::default(); 3]; tables.len()]` (`from_elem` twice) and the sides' records, to `SInv 0`.
  Each run ends after a call; its state is `Chkd`'s at the part's entry (`Gh.h`, at `mC`) and a memory agreeing with
  it off the frame words the part writes (`Wr`), with the new vectors.

  ## Main definitions

  * `Wr`, `FS`: the frame words the part writes
  * `Gh`: what every state of the part keeps
  * `S1`, `S2`, `S3`, `S4`: the states at labels 2699, 2717, 2742, 2748

  ## Main results

  * `Vx.b31_agr`, `Vx.gh_agr`: a run's writes as an agreement
  * `Vx.gh_run`, `gh_init`, `Gh.sub`, `Vx.b31_tr`: `Gh` across a run
  * `b31_heapW`, `b31_consume`, `b31_heapFr`: a consuming callee's write set and `HeapAt` across calls and writes
  * `b31_fail`: a fingerprint's failure is the contract's panic
  * `b31_fw_len`, `b31_gpow0`, `b31_gpow`, `b31_exp`, `b31_lb`: the Model's fingerprints and exponent
  * `b31_spent15`, `b31_spent16`, `b31_spent17`: the budget's parts
  * `Vx.b31_fs`, `b31_fsI`, `b31_gs_ne`, `Vx.b31_rd_ne`, `Vx.b31_e`, `Vx.b31_top`: frame words and their reads
  * `Vx.b31_tables`, `b31_ne_rb`, `b31_vec0`, `b31_vecRd`, `b31_capsKeep`: the forms' vectors
-/

import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.SideKeep
import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.FinCall
import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.BpKeep
import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.FailSplit
import Rv64mcFaithful.ProofF.Bus.Framework.Defs
import Rv64mcFaithful.ProofF.Bus.FromElemForm.Defs
import Rv64mcFaithful.ProofF.Bus.FromElemForms.Defs
import Rv64mcFaithful.ProofF.Shared.Contracts.Field
import Rv64mcFaithful.ProofF.Shared.Contracts.Hash

namespace Rv64mc.ProofF.Bus.VerifyBusBalance.B31

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.GenF.Verifier.Bus.VerifyBusBalance (Link tmpl)
open Rv64mc.ProofF.Bus.VerifyBusBalance
open Rv64mc.ProofF.Bus.FromElemForms (fromElemFormsP)

/-- **The frame words part B31 writes**: `ALLOC` at `0x68`, the tables' pointer and length at `0x128`, `0x130`, and
everything from the captures at `0x368` on. -/
def Wr (c : Nat) : Prop := c = 0x68 ∨ c = 0x128 ∨ c = 0x130 ∨ 0x360 < c

/-- **The frame words of `wr`** below the saves, as addresses. -/
def FS (R0 : Reg → Word) (wr : Nat → Prop) (x : Word) : Prop :=
  ∃ c, wr c ∧ c < 0x568 ∧ x.toNat = (spOf R0).toNat + c

variable (env : EnvH) (l : Model.LayoutRust) (t : Model.TState) (bs live0 : List Hole) (R0 : Reg → Word)
  (m0 : MachineState) (τ0 : Nat) (live : List Hole) (regs : Reg → Word) (m : MachineState)

/-- **What every state of part B31 keeps**: `Chkd` at the entry (`liveC`, `regsC`, `mC`), the frame, the memory
agreeing with `mC` off `Wr` and on `Chkd`'s blocks, the heap owning `own` besides `Chkd`'s with `D` more spent, the
transcript, the layout's address, the count's length, the allocator's static. -/
structure Gh (bc : Model.BytecodeRust) (bL wb bp bm bk bb : List Hole) (V : Bcv) (tb : Model.TState)
    (liveC : List Hole) (regsC : Reg → Word) (mC : MachineState) (own : List Hole) (D : Nat) : Prop where
  h : Chkd env l t bs live0 R0 m0 τ0 liveC regsC mC bc bL wb bp bm bk bb V tb
  fr : Fr env live0 R0 m0 regs m
  agr : Agr R0 liveC Wr mC m
  heap : HeapAt env live0 τ0 live m (bpOwn bL wb bp bm bk bb R0 mC ++ own) (spentTo l bc 14 + D)
  tr : TranscriptAtH env m (R0 .x12) tb bs
  x21 : regs .x21 = R0 .x11
  x22 : regs .x22 = BitVec.ofNat 64 l.count.length
  x26 : regs .x26 = allocW env

/-- The fingerprints' charge, one `Vec<E>` of three. -/
abbrev fwA : Nat := alignSize (3 * GenF.Layouts.E.byteSize)

/-- **`S1`, label 2699**: the push fingerprints `fp0` at `sp + 0x3c0` (owning `b0`, capacity three), the captures
at `sp + 0x368`, the pull side's `pc` in `x9`, `x20`, `memory_final`'s low limb in `x24`, `1` in `x23`. -/
structure S1 (bc : Model.BytecodeRust) (bL wb bp bm bk bb : List Hole) (V : Bcv) (tb : Model.TState)
    (liveC : List Hole) (regsC : Reg → Word) (mC : MachineState) (b0 : List Hole) (fp0 : List E) : Prop where
  g : Gh env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk bb V tb liveC regsC mC b0 fwA
  fw : EVecAtH m (spOf R0 + 0x3c0#64) (fp0.map Model.limbs) b0 ∧ m.getMem (spOf R0 + 0x3c0#64) = 3#64 ∧
    V.fp0 l = some fp0
  caps : m.getMem (spOf R0 + 0x368#64) = spOf R0 + 0x2c0#64 ∧
    m.getMem (spOf R0 + 0x370#64) = spOf R0 + 0x320#64 ∧ m.getMem (spOf R0 + 0x378#64) = spOf R0 + 0x2f0#64 ∧
    m.getMem (spOf R0 + 0x380#64) = spOf R0 + 0x330#64 ∧ m.getMem (spOf R0 + 0x388#64) = spOf R0 + 0x340#64
  pc : (regs .x9, regs .x20) = Model.limbs (fwPc l 1)
  mf : regs .x24 = (Model.limbs V.mid.mf).1
  x23 : regs .x23 = 1#64

/-- **`S2`, label 2717**: the push fingerprints moved to `sp + 0x508`, the pull fingerprints `fp1` at `sp + 0x520`
(owning `b1`, capacity three), the weights' pointer and length in `x18`, `x19`, `1` in `x23`. -/
structure S2 (bc : Model.BytecodeRust) (bL wb bp bm bk bb : List Hole) (V : Bcv) (tb : Model.TState)
    (liveC : List Hole) (regsC : Reg → Word) (mC : MachineState) (b0 b1 : List Hole) (fp0 fp1 : List E) : Prop where
  g : Gh env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk bb V tb liveC regsC mC (b0 ++ b1) (2 * fwA)
  fw0 : EVecAtH m (spOf R0 + 0x508#64) (fp0.map Model.limbs) b0 ∧ m.getMem (spOf R0 + 0x508#64) = 3#64 ∧
    V.fp0 l = some fp0
  fw1 : EVecAtH m (spOf R0 + 0x520#64) (fp1.map Model.limbs) b1 ∧ m.getMem (spOf R0 + 0x520#64) = 3#64 ∧
    V.fp1 l = some fp1
  w : regs .x18 = mC.getMem (spOf R0 + 0x2c8#64) ∧ regs .x19 = mC.getMem (spOf R0 + 0x2d0#64)
  x23 : regs .x23 = 1#64

/-- The records' fingerprints at `sp + 0x3d0` and `sp + 0x420`, and the empty totals at `sp + 0x390`. -/
structure Fps (V : Bcv) (b0 b1 : List Hole) (fp0 fp1 : List E) : Prop where
  fw0 : EVecAtH m (spOf R0 + 0x3d0#64) (fp0.map Model.limbs) b0 ∧ m.getMem (spOf R0 + 0x3d0#64) = 3#64 ∧
    V.fp0 l = some fp0
  fw1 : EVecAtH m (spOf R0 + 0x420#64) (fp1.map Model.limbs) b1 ∧ m.getMem (spOf R0 + 0x420#64) = 3#64 ∧
    V.fp1 l = some fp1
  totals : m.getMem (spOf R0 + 0x390#64) = 0#64 ∧ m.getMem (spOf R0 + 0x398#64) = 8#64 ∧
    m.getMem (spOf R0 + 0x3a0#64) = 0#64

/-- **`S3`, label 2742**: the records' fingerprints and the totals (`Fps`), the row `vec![Form::default(); 3]` at
`sp + 0x508` (owning its buffer `rb`, capacity three, no term's capacity), the weights' pointer and length in `x8`,
`x9` and in `x18`, `x19`, `8` in `x20`, `1` in `x23`. -/
structure S3 (bc : Model.BytecodeRust) (bL wb bp bm bk bb : List Hole) (V : Bcv) (tb : Model.TState)
    (liveC : List Hole) (regsC : Reg → Word) (mC : MachineState) (b0 b1 : List Hole) (fp0 fp1 : List E)
    (rb : Hole) : Prop where
  g : Gh env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk bb V tb liveC regsC mC (b0 ++ b1 ++ [rb])
    (2 * fwA + alignSize (3 * GenF.Layouts.Form.byteSize))
  fps : Fps l R0 m V b0 b1 fp0 fp1
  row : FormsAtH m (spOf R0 + 0x508#64) (List.replicate 3 {}) [rb] ∧ m.getMem (spOf R0 + 0x508#64) = 3#64 ∧
    ∀ i < 3, m.getMem (m.getMem (spOf R0 + 0x510#64) + BitVec.ofNat 64 (24 * i)) = 0#64
  w : regs .x8 = mC.getMem (spOf R0 + 0x2c8#64) ∧ regs .x9 = mC.getMem (spOf R0 + 0x2d0#64)
  w0 : regs .x18 = mC.getMem (spOf R0 + 0x2c8#64) ∧ regs .x19 = mC.getMem (spOf R0 + 0x2d0#64)
  x20 : regs .x20 = 8#64
  x23 : regs .x23 = 1#64

/-- **`S4`, label 2748**: the records' fingerprints and the totals, the forms `forms0 l` at `sp + 0x3a8` (owning
`bfm`, capacity `|tables|`, no term's capacity), `|tables|` at `sp + 0x130`, the weights' pointer and length in
`x8`, `x9` and in `x18`, `x19`, `8` in `x20`, `1` in `x23`. -/
structure S4 (bc : Model.BytecodeRust) (bL wb bp bm bk bb : List Hole) (V : Bcv) (tb : Model.TState)
    (liveC : List Hole) (regsC : Reg → Word) (mC : MachineState) (b0 b1 : List Hole) (fp0 fp1 : List E)
    (bfm : List Hole) : Prop where
  g : Gh env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk bb V tb liveC regsC mC (b0 ++ b1 ++ bfm)
    (2 * fwA + alignSize (3 * GenF.Layouts.Form.byteSize) + fromElemFormsP l.tables.length 3)
  fps : Fps l R0 m V b0 b1 fp0 fp1
  forms : FormsAt l R0 live m (forms0 l) (fcAt l 0).2 bfm
  tl : m.getMem (spOf R0 + 0x130#64) = BitVec.ofNat 64 l.tables.length
  w : regs .x8 = mC.getMem (spOf R0 + 0x2c8#64) ∧ regs .x9 = mC.getMem (spOf R0 + 0x2d0#64)
  w0 : regs .x18 = mC.getMem (spOf R0 + 0x2c8#64) ∧ regs .x19 = mC.getMem (spOf R0 + 0x2d0#64)
  x20 : regs .x20 = 8#64
  x23 : regs .x23 = 1#64

variable {env l t bs live0 R0 m0 τ0 live regs m}
variable {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {need : Nat} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame} {bc : Model.BytecodeRust} {bl bbs : List Hole}

/-! ### Writes -/

/-- **A run's writes as an agreement**: a step's words below the function's `sp` (over `lv`, among the blocks in use
`lvA`) and the frame words of `wr` miss every other frame word and every block of `lv`. -/
theorem Vx.b31_agr (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0) {lv lvA : List Hole}
    {M M' : MachineState} {g : Rv64mc.Heap.Llff.LHeap} (hA : AllocAt env.alloc M g lvA) (hsub : ∀ b ∈ lv, b ∈ lvA)
    {sp' : Word} (hsp : sp'.toNat ≤ (spOf R0).toNat) {wr : Nat → Prop}
    (hf : FrameW (fun x => StepW env lv sp' x ∨ FS R0 wr x) M M') : Agr R0 lv wr M M' := by
  have hs := V.sp_toNat
  have ht := V.win.top_le
  have hlim := V.lim
  have hlay := env.layout
  have hao := env.alloc_ok.2.2.1
  have hst := env.stat_le_stack
  refine ⟨fun c hc hw => hf _ fun hx => ?_, fun b hb y h1 h2 => hf _ fun hx => ?_⟩
  · have e := frame_ofNat hs ht hc
    rcases hx with hx | ⟨c', hw', -, he⟩
    · exact notStep_frame (by omega) hsp (by omega) hx
    · rw [e] at he
      exact hw ((show c = c' by omega) ▸ hw')
  · obtain ⟨c1, c2, -⟩ := allocAt_block hA (hsub b hb)
    simp only [Hole.stop] at h2
    rcases hx with (⟨h3, -⟩ | h3 | ⟨h3, h4⟩ | ⟨-, -, hp⟩) | ⟨c', -, -, he⟩
    · omega
    · exact h3
    · omega
    · exact hp ⟨b, hb, by simp, by simp only [Hole.Mem, Hole.stop]; omega⟩
    · omega

/-- **A consuming callee's write set**: a step's over the blocks it does not own, or its `Out`. -/
theorem b31_heapW {lv own : List Hole} {Out : (Reg → Word) → MachineState → Word → Prop} {regs : Reg → Word}
    {M : MachineState} {a : Word} (h : HeapW env lv own Out regs M a) :
    StepW env (lv.filter (fun b => decide (b ∉ own))) (regs .x2) a ∨ Out regs M a := by
  rcases h with h | h | h | ⟨h1, h2, h3⟩
  · exact .inl (.inl h)
  · exact .inr h
  · exact .inl (.inr (.inr (.inl h)))
  · refine .inl (.inr (.inr (.inr ⟨h1, h2, fun ⟨b, hb, _, hm⟩ => h3 ⟨b, ?_, ?_, hm⟩⟩)))
    · exact (List.mem_filter.1 hb).1
    · simpa using (List.mem_filter.1 hb).2


/-- **The transcript across a run's writes** (a step's over `lv`, among the blocks in use `lvA`, or frame words below
the saves). -/
theorem Vx.b31_tr (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0) {lv lvA : List Hole}
    {sp' : Word} {W : Word → Prop} {M M' : MachineState} {g : Rv64mc.Heap.Llff.LHeap} {t' : Model.TState}
    (htr : TranscriptAtH env M (R0 .x12) t' bs) (hpa : proofAddr M (R0 .x12) = proofAddr m0 (R0 .x12))
    (hA : AllocAt env.alloc M g lvA) (hsub : ∀ b ∈ lv, b ∈ lvA) (hf : FrameW W M M')
    (hW : ∀ x, W x → StepW env lv sp' x ∨ ((spOf R0).toNat ≤ x.toNat ∧ x.toNat < (spOf R0).toNat + 0x568))
    (hl : ∀ b ∈ live0, b ∈ lv) (hsp : sp'.toNat ≤ (spOf R0).toNat) : TranscriptAtH env M' (R0 .x12) t' bs := by
  have hs := V.sp_toNat
  have hlim := V.lim
  have hlay := env.layout
  have hao := env.alloc_ok.2.2.1
  have hst := env.stat_le_stack
  refine htr.keep hf (fun x h1 h2 hw => ?_) (fun x h1 h2 hw => ?_) (fun b hb x h1 h2 hw => ?_)
  · rcases hW x hw with hs' | ⟨h3, h4⟩
    · exact V.notStep_ta hl (by omega) h1 h2 hs'
    · have := V.ta_off h1 h2; omega
  · have hal := htr.proof.aligned
    rw [hpa] at h1 h2 hal
    have ho := V.pre.2.1.2.2.2.1
    have hr := V.pre.2.1.2.1.2.2.1
    simp only [GenF.Layouts.Proof.byteSize] at h2 ho hr
    have hs2 : x.toNat < env.stackLimit.toNat ∨ top.toNat ≤ x.toNat := by
      rw [V.x2] at hr; unfold ReadOk at hr; omega
    rcases hW x hw with hs' | ⟨h3, h4⟩
    · rcases hs' with ⟨h5, h6⟩ | h5 | ⟨h5, h6⟩ | ⟨h5, h6, hp⟩
      · omega
      · exact h5
      · rcases ho with ho | ho | ⟨b, hb, d1, d2⟩
        · omega
        · omega
        · obtain ⟨c1, c2, -⟩ := allocAt_block hA (hsub b (hl b hb))
          have e1 := hA.1.1
          omega
      · rcases ho with ho | ho | ⟨b, hb, d1, d2⟩
        · omega
        · omega
        · exact hp ⟨b, hl b hb, by simp, by simp only [Hole.Mem, Hole.stop]; omega⟩
    · omega
  · have hbl := hl b (V.pre.2.1.1 b hb)
    obtain ⟨c1, c2, c3⟩ := allocAt_block hA (hsub b hbl)
    rcases hW x hw with (⟨h5, h6⟩ | h | h | ⟨-, -, hp⟩) | ⟨h3, h4⟩
    · omega
    · exact h
    · omega
    · exact hp ⟨b, hbl, by simp, by simp only [Hole.Mem, Hole.stop]; omega⟩
    · omega

/-- **`Gh` across a run** whose writes are a step's over `lv` (among the blocks in use `lvA`, holding `Chkd`'s and the
entry's) and frame words of `wr ⊆ Wr`, at the new heap `hH`. -/
theorem Vx.gh_run (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0)
    {bL wb bp bm bk bb : List Hole} {B : Bcv} {tb : Model.TState} {liveC : List Hole} {regsC : Reg → Word}
    {mC : MachineState} {own : List Hole} {D : Nat}
    (hG : Gh env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk bb B tb liveC regsC mC own D)
    {lv lvA : List Hole} {g : Rv64mc.Heap.Llff.LHeap} (hA : AllocAt env.alloc m g lvA) (hsub : ∀ b ∈ lv, b ∈ lvA)
    (hC : ∀ b ∈ liveC, b ∈ lv) (h0 : ∀ b ∈ live0, b ∈ lv) {wr : Nat → Prop} (hwr : ∀ c, wr c → Wr c)
    {M' : MachineState} (hf : FrameW (fun x => StepW env lv (spOf R0) x ∨ FS R0 wr x) m M')
    {live' : List Hole} {regs' : Reg → Word} {own' : List Hole} {D' : Nat}
    (hH : HeapAt env live0 τ0 live' M' (bpOwn bL wb bp bm bk bb R0 mC ++ own') (spentTo l bc 14 + D'))
    (r2 : regs' .x2 = spOf R0) (r21 : regs' .x21 = regs .x21) (r22 : regs' .x22 = regs .x22)
    (r26 : regs' .x26 = regs .x26) :
    Gh env l t bs live0 R0 m0 τ0 live' regs' M' bc bL wb bp bm bk bb B tb liveC regsC mC own' D' := by
  have hs := V.sp_toNat
  have hW : ∀ x, (StepW env lv (spOf R0) x ∨ FS R0 wr x) → StepW env lv (spOf R0) x ∨
      ((spOf R0).toNat ≤ x.toNat ∧ x.toNat < (spOf R0).toNat + 0x568) := fun x hx => by
    rcases hx with hx | ⟨c, -, hc, he⟩
    · exact .inl hx
    · exact .inr ⟨by omega, by omega⟩
  have ag := Vx.b31_agr V hA hsub (Nat.le_refl _) hf
  refine ⟨hG.h, V.fr_keep hG.fr hf (fun x hx => (hW x hx).imp_right .inl) h0 (Nat.le_refl _) r2,
    (hG.agr.trans (ag.mono (fun _ h => h) hC) (fun b hb => hb)).mono (fun c hc => hc.elim id (hwr c))
      (fun b hb => hb), hH, Vx.b31_tr V hG.tr hG.fr.proof hA hsub hf hW h0 (Nat.le_refl _), r21.trans hG.x21,
    r22.trans hG.x22, r26.trans hG.x26⟩

/-- **`HeapAt` after a consuming call** that owned the block `rb` among the cut's own and returned `bs`
(`FreshBufs`), its `PostRel` of drift `D`. -/
theorem b31_consume {live own live' bs : List Hole} {rb : Hole} {spent D τ : Nat} {g' : Rv64mc.Heap.Llff.LHeap}
    {M M' : MachineState} (h : HeapAt env live0 τ0 live M (own ++ [rb]) spent)
    (hpre : HeapPre env.alloc live [rb] τ M) (hτ : τ ≤ τ0 + spent) (hA' : AllocAt env.alloc M' g' live')
    (hr : PostRel live [rb] τ D live') (hfb : FreshBufs live [rb] bs live') :
    HeapAt env live0 τ0 live' M' (own ++ bs) (spent + D) := by
  obtain ⟨g, hA, -, hhi⟩ := hpre
  have hg : g'.list.hi ≤ τ + D := by
    have hb0 := GhostOk.bottom_le_hi hA.1 env.alloc_ok.2.1
    have e1 := hA.1.1
    have e2 := hA'.1.1
    have e3 := hA'.1.2.1
    by_cases ht : τ + D ≤ env.alloc.top
    · refine hA'.1.2.2.1.hi_le (by omega) (by omega) fun b hb => ?_
      by_cases hbl : b ∈ live
      · have := hA.1.2.2.1.stop_le_hi hbl; omega
      · exact hr.2 b hb hbl
    · have := hA'.1.2.2.1.hi_le_top; omega
  have hnd : (own ++ [rb] ++ live0).Nodup := h.perm.nodup_iff.1 (canon_nodup hA.1.2.2.1)
  have hro : rb ∉ own := fun hm => by
    rw [List.append_assoc, List.nodup_append] at hnd
    exact hnd.2.2 rb hm rb (by simp) rfl
  have hd : live.diff [rb] = live.erase rb := by
    simp only [List.diff_cons, List.diff_nil]
  have he : (own ++ [rb] ++ live0).erase rb = own ++ live0 := by
    rw [List.append_assoc, List.erase_append_right _ hro]; simp
  have hp : live'.Perm (own ++ bs ++ live0) := by
    refine hfb.1.trans ?_
    rw [hd]
    refine ((h.perm.erase rb).append_left bs).trans ?_
    rw [he, ← List.append_assoc]
    exact List.perm_append_comm.append_right _
  exact ⟨hp, ⟨τ + D, g', hA', by simp, hg⟩, ⟨τ + D, ⟨g', hA', by simp, hg⟩, by omega⟩⟩


/-- **`Gh` at the entry**: `Chkd` itself, nothing more owned or spent. -/
theorem gh_init {bL wb bp bm bk bb : List Hole} {B : Bcv} {tb : Model.TState}
    (h : Chkd env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk bb B tb) :
    Gh env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk bb B tb live regs m [] 0 :=
  ⟨h, h.fr, Agr.refl, by simpa using h.heap, h.transcript, h.hd.la, h.blocks.2.2.2.2.2, h.hd.alloc.1⟩

/-- **A frame word from `top`**: `top + k` is `sp + c` where `k = 2^64 - 0x5d0 + c`. -/
theorem Vx.b31_e (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0) {c : Nat} (k : Word)
    (hk : k = BitVec.ofNat 64 (2 ^ 64 - 0x5d0 + c)) : top + k = spOf R0 + BitVec.ofNat 64 c := by
  rw [V.sp_eq, BitVec.add_assoc, hk]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add]

/-! ### The Model -/

/-- `closure 2`'s result: three fingerprints. -/
theorem b31_fw_len {ws mem : List E} {mi bi bs' pc mc bcnt : E} {v : List E}
    (h : Model.frameworkRust ws mem mi bi bs' pc mc bcnt = some v) : v.length = 3 := by
  unfold Model.frameworkRust at h
  obtain ⟨a, -, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨b, -, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨c, -, h⟩ := Option.bind_eq_some_iff.1 h
  cases h; rfl

/-- **`gpow 0`'s limbs**: one. -/
theorem b31_gpow0 : Model.limbs (Model.gpowRust 0) = (1#64, 0#64) := by
  rw [Model.gpowRust, Model.ePow_eq, Model.ofLimbsW_limbs]
  simp [Model.limbs_one, Model.eOne]

/-- **`pow(GEN, e)`'s limbs** are `gpow e`'s. -/
theorem b31_gpow (e : Word) : Model.ePow (2#64, 0#64) e = Model.limbs (Model.gpowRust e) := by
  rw [Model.gpowRust, Model.ePow_eq, Model.ofLimbsW_limbs, ← Model.ePow_eq, Model.limbs_gen]
  rfl

/-- **The pull side's exponent**: `!(-1 << lb) = (1 << lb) - 1` for `lb < 64`. -/
theorem b31_exp {lb : Nat} (h : lb < 64) :
    ((18446744073709551615#64) <<< ((BitVec.ofNat 64 lb &&& 63#64).toNat)) ^^^ 18446744073709551615#64 =
      (1#64 <<< (lb % 64)) - 1#64 := by
  have key : ∀ n : _root_.Fin 64, ((18446744073709551615#64) <<< ((BitVec.ofNat 64 n.val &&& 63#64).toNat)) ^^^
      18446744073709551615#64 = (1#64 <<< (n.val % 64)) - 1#64 := by decide
  exact key ⟨lb, h⟩

/-- **`spentTo`'s parts 15 to 17**: the fingerprints, the row and the forms. -/
theorem b31_spent17 (l : Model.LayoutRust) (bc : Model.BytecodeRust) :
    spentTo l bc 17 = spentTo l bc 14 + (2 * fwA + alignSize (3 * GenF.Layouts.Form.byteSize) +
      fromElemFormsP l.tables.length 3) := by
  simp only [spentTo, vbbParts, List.take, List.sum_cons, List.sum_nil, fwA]
  omega

/-- **A fingerprint's failure is the contract's panic** (`vbbTail`'s `fw = none` or `fwPull = none`). -/
theorem b31_fail {V : Bcv} {tb : Model.TState} (hc : (chkdRun l bc).run t = some (V, tb))
    (h : V.fp0 l = none ∨ V.fp1 l = none) : VerifyBusBalanceFail l bc t := by
  obtain ⟨tm, t1, t2, t3, t4, t5, hm, hs1, hs2, hs3, hs4, hs5, hs6, hw⟩ := chkd_dec hc
  refine vbb_of_tail hm (.inr (.inr (.inr ⟨_, _, hs1, .inr ⟨_, _, hs2, .inr ⟨_, _, hs3, .inr (.inr ⟨_, _, hs4,
    .inr ⟨_, _, hs5, .inr ⟨_, _, hs6, .inr ⟨(), _, hw, ?_⟩⟩⟩⟩)⟩⟩⟩)))
  simp only [Bcv.fp0, Bcv.fp1, Mid.mi, Mid.bi] at h
  rcases h with h | h
  · exact .inl h
  · exact .inr (.inl h)

/-! ### Helpers for the runs -/

/-- A frame word of `Wr`. -/
theorem Vx.b31_fs (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0) {c : Nat} (hc : 0x360 < c)
    (hc' : c < 0x568) : FS R0 Wr (spOf R0 + BitVec.ofNat 64 c) :=
  ⟨c, .inr (.inr (.inr hc)), hc', V.frame_toNat (by omega)⟩

/-- A word between two frame offsets of `Wr`. -/
theorem b31_fsI {a : Word} {lo hi : Nat} (h1 : (spOf R0).toNat + lo ≤ a.toNat) (h2 : a.toNat < (spOf R0).toNat + hi)
    (hlo : 0x360 < lo) (hhi : hi ≤ 0x568) : FS R0 Wr a :=
  ⟨a.toNat - (spOf R0).toNat, .inr (.inr (.inr (by omega))), by omega, by omega⟩

/-- **`HeapAt` across writes above the stack limit.** -/
theorem b31_heapFr {own : List Hole} {s : Nat} {M M' : MachineState} {W : Word → Prop}
    (h : HeapAt env live0 τ0 live M own s) (hf : FrameW W M M')
    (hW : ∀ x, W x → env.stackLimit.toNat ≤ x.toNat) :
    HeapAt env live0 τ0 live M' own s := by
  obtain ⟨τ, ⟨g, hA, ho, hhi⟩, hτ⟩ := h.budget
  have hA' : AllocAt env.alloc M' g live :=
    allocAt_frameW (sp := env.stackLimit) hA hf fun x hx => notStep_frame (Nat.le_refl _) (Nat.le_refl _) (hW x hx)
  exact ⟨h.perm, ⟨τ, g, hA', ho, hhi⟩, ⟨τ, ⟨g, hA', ho, hhi⟩, hτ⟩⟩

/-- **`log_bytecode` is below 64**: at most the point's length, `busDepth`. -/
theorem b31_lb {V : Bcv} {tb : Model.TState} (hc : (chkdRun l bc).run t = some (V, tb))
    (hp : ¬ V.mid.pt.length < l.logBytecode) : l.logBytecode < 64 := by
  unfold chkdRun at hc
  obtain ⟨V', t6, h6, h⟩ := bind_some_inv hc
  obtain ⟨⟨⟩, t7, -, h⟩ := bind_some_inv h
  simp only [StateT.run_pure] at h
  obtain ⟨rfl, rfl⟩ := h
  obtain ⟨-, -, hpl, hd⟩ := bv_lens h6
  omega

/-- A word stored at `top + c1` is not read back at `top + c2 ≠ top + c1`. -/
theorem b31_gs_ne {M : MachineState} {top c1 c2 v : Word} (h : c1 ≠ c2) :
    (M.setMem (top + c1) v).getMem (top + c2) = M.getMem (top + c2) :=
  MachineState.getMem_setMem_ne fun e => h (by simpa using e.symm)

/-- **`spentTo`'s part 15**: both fingerprints. -/
theorem b31_spent15 (l : Model.LayoutRust) (bc : Model.BytecodeRust) :
    spentTo l bc 15 = spentTo l bc 14 + 2 * fwA := by
  simp only [spentTo, vbbParts, List.take, List.sum_cons, List.sum_nil, fwA]
  omega

/-- **`Gh`'s blocks in use**: `Chkd`'s, the entry's and the part's own. -/
theorem Gh.sub {bL wb bp bm bk bb : List Hole} {B : Bcv} {tb : Model.TState} {liveC : List Hole}
    {regsC : Reg → Word} {mC : MachineState} {own : List Hole} {D : Nat}
    (hG : Gh env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk bb B tb liveC regsC mC own D) :
    (∀ b ∈ liveC, b ∈ live) ∧ (∀ b ∈ bpOwn bL wb bp bm bk bb R0 mC, b ∈ liveC) ∧ (∀ b ∈ own, b ∈ live) ∧
      ∀ b ∈ live0, b ∈ live := by
  have p1 := hG.h.heap.perm
  have p2 := hG.heap.perm
  refine ⟨fun b hb => p2.symm.subset ?_, fun b hb => p1.symm.subset (List.mem_append_left _ hb),
    fun b hb => p2.symm.subset (List.mem_append_left _ (List.mem_append_right _ hb)),
    fun b hb => p2.symm.subset (List.mem_append_right _ hb)⟩
  rcases List.mem_append.1 (p1.subset hb) with h' | h'
  · exact List.mem_append_left _ (List.mem_append_left _ h')
  · exact List.mem_append_right _ h'

/-- **`Gh`'s agreement carried across writes** of a step over the blocks in use and of `Wr`'s frame words. -/
theorem Vx.gh_agr (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0)
    {bL wb bp bm bk bb : List Hole} {B : Bcv} {tb : Model.TState} {liveC : List Hole}
    {regsC : Reg → Word} {mC : MachineState} {own : List Hole} {D : Nat}
    (hG : Gh env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk bb B tb liveC regsC mC own D)
    {g : Rv64mc.Heap.Llff.LHeap} (hA : AllocAt env.alloc m g live) {M' : MachineState}
    (hf : FrameW (fun x => StepW env live (spOf R0) x ∨ FS R0 Wr x) m M') : Agr R0 liveC Wr mC M' :=
  (hG.agr.trans ((Vx.b31_agr V hA (fun _ h => h) (Nat.le_refl _) hf).mono (fun _ h => h) hG.sub.1)
    (fun _ h => h)).mono (fun _ h => h.elim id id) (fun _ h => h)

/-- **A frame store at offset `d` is not read back at offset `c ≠ d`.** -/
theorem Vx.b31_rd_ne (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0) {M : MachineState}
    {c d : Nat} {v : Word} (hc : c < 0x5d0) (hd : d < 0x5d0) (hcd : c ≠ d) :
    (M.setMem (spOf R0 + BitVec.ofNat 64 d) v).getMem (spOf R0 + BitVec.ofNat 64 c) =
      M.getMem (spOf R0 + BitVec.ofNat 64 c) :=
  MachineState.getMem_setMem_ne fun e => hcd (by
    have := congrArg BitVec.toNat e
    rw [V.frame_toNat hc, V.frame_toNat hd] at this
    omega)

/-- **An empty `Vec`** (capacity `0`, the dangling pointer `8`, length `0`) owns nothing. -/
theorem b31_vec0 {α : Type} {sz : Nat} {El : MachineState → Word → α → List Hole → Prop} {M : MachineState}
    {a : Word} (h0 : M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.cap) = 0#64)
    (h8 : M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.ptr) = 8#64)
    (hl : M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.len) = 0#64) : VecAtH sz El M a [] [] :=
  ⟨0, 8#64, [], [], h0, h8, hl, Nat.le_refl _, by decide, by simp, .inl ⟨by simp, rfl⟩, rfl,
    fun k hk => absurd hk (by simp), rfl⟩

/-- **`spentTo`'s parts 15 and 16**: the fingerprints and the row. -/
theorem b31_spent16 (l : Model.LayoutRust) (bc : Model.BytecodeRust) :
    spentTo l bc 16 = spentTo l bc 14 + (2 * fwA + alignSize (3 * GenF.Layouts.Form.byteSize)) := by
  simp only [spentTo, vbbParts, List.take, List.sum_cons, List.sum_nil, fwA]
  omega

/-- **An address from `top` as one from `sp`.** -/
theorem Vx.b31_top (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0) (k : Word) :
    top + k = spOf R0 + (k + 1488#64) := by
  rw [V.sp_eq]; bv_omega

/-- **The tables' length word at the entry**, and `24 |tables|` below `isize::MAX` (`from_elem`'s bound). -/
theorem Vx.b31_tables (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0) :
    m0.getMem (R0 .x11 + 16#64) = BitVec.ofNat 64 l.tables.length ∧ 24 * l.tables.length ≤ 2 ^ 63 - 1 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, ⟨cap, ptr, -, -, -, -, h, hle, -, hp, -⟩, -⟩ :=
    V.pre.2.2.1
  rw [add_fold (e := 16#64) rfl] at h
  simp only [GenF.Layouts.Table.byteSize] at hp
  exact ⟨h, by omega⟩

/-- **A block owned once is not `rb`**, where `rb` is owned besides. -/
theorem b31_ne_rb {A B C : List Hole} {rb b : Hole} (hnd : (A ++ (B ++ [rb]) ++ C).Nodup)
    (hb : b ∈ A ∨ b ∈ B ∨ b ∈ C) : b ≠ rb := by
  rintro rfl
  have hs : List.Sublist ([b] ++ [b]) (A ++ (B ++ [b]) ++ C) := by
    rcases hb with h | h | h
    · rw [List.append_assoc]
      exact (List.singleton_sublist.2 h).append (List.singleton_sublist.2 (by simp))
    · refine List.Sublist.trans ?_ ((List.sublist_append_right A _).trans (List.sublist_append_left _ C))
      exact (List.singleton_sublist.2 h).append (List.Sublist.refl _)
    · exact (List.singleton_sublist.2 (by simp)).append (List.singleton_sublist.2 h)
  have := hnd.sublist hs
  simp at this

/-- **A word of a `Vec`'s buffer** (element `k`, offset `o`) is kept where the buffer's block is. -/
theorem b31_vecRd {α : Type} {sz : Nat} {El : MachineState → Word → α → List Hole → Prop} {M M' : MachineState}
    {a : Word} {xs : List α} {bs : List Hole} (h : VecAtH sz El M a xs bs) {k o : Nat} (hk : k < xs.length)
    (ho : o < sz) (hb : BKs M M' bs) :
    M'.getMem (M.getMem (a + 8#64) + BitVec.ofNat 64 (sz * k + o)) =
      M.getMem (M.getMem (a + 8#64) + BitVec.ofNat 64 (sz * k + o)) := by
  obtain ⟨cap, ptr, buf, ebs, -, hp, -, hle, -, hpb, hbuf, -, -, rfl⟩ := h
  have hp' : M.getMem (a + 8#64) = ptr := hp
  rw [hp']
  have hkc : sz * (k + 1) ≤ sz * cap := Nat.mul_le_mul_left _ (by omega)
  rw [Nat.mul_succ] at hkc
  rcases hbuf with ⟨h0, -⟩ | ⟨-, b, rfl, hba, hbs⟩
  · omega
  · have e : (ptr + BitVec.ofNat 64 (sz * k + o)).toNat = ptr.toNat + (sz * k + o) := toNat_add_ofNat (by omega)
    have := le_alignSize (sz * cap)
    exact hb b (by simp) _ (by rw [e]; omega) (by rw [e]; simp only [Hole.stop]; omega)

/-- **The forms' terms' capacities kept** where the forms' blocks and the header's pointer are. -/
theorem b31_capsKeep {M M' : MachineState} {a : Word} {fss : List (List Form)} {bs : List Hole}
    {caps : List (List Nat)} (hf : FormVecsAtH M a fss bs) (hc : FormCapsAt M a caps)
    (hl : caps.length ≤ fss.length) (hl2 : ∀ i (hi : i < caps.length) (hi' : i < fss.length),
      caps[i].length ≤ fss[i].length) (h8 : M'.getMem (a + 8#64) = M.getMem (a + 8#64)) (hb : BKs M M' bs) :
    FormCapsAt M' a caps := by
  intro i hi j hj
  have hi' : i < fss.length := by omega
  have hj' : j < fss[i].length := Nat.lt_of_lt_of_le hj (hl2 i hi hi')
  have r8 := b31_vecRd hf hi' (o := 8) (by decide) hb
  have e8 : ∀ x : Word, x + BitVec.ofNat 64 (24 * i) + 8#64 = x + BitVec.ofNat 64 (24 * i + 8) := fun x => by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
  obtain ⟨cap, ptr, buf, ebs, -, hp, -, hle, -, hpb, hbuf, hebs, hel, hbs⟩ := hf
  have hp' : M.getMem (a + 8#64) = ptr := hp
  have hin := hel i hi' (by omega)
  have hsub : BKs M M' ebs[i] := fun b hb' => hb b (by
    rw [hbs]; exact List.mem_append_right _ (List.mem_flatten.2 ⟨_, List.getElem_mem _, hb'⟩))
  have r0 := b31_vecRd hin hj' (o := 0) (by decide) hsub
  have hci := hc i hi j hj
  dsimp only at hci
  rw [hp'] at hci
  simp only [Nat.add_zero] at r0
  simp only [GenF.Layouts.Vec.byteSize, GenF.Layouts.Form.byteSize] at r0 r8
  rw [hp'] at r8
  show M'.getMem (M'.getMem (M'.getMem (a + 8#64) + BitVec.ofNat 64 (24 * i) + 8#64) +
    BitVec.ofNat 64 (24 * j)) = _
  rw [h8, hp', e8, r8, ← e8]
  exact r0.trans hci

end Rv64mc.ProofF.Bus.VerifyBusBalance.B31
