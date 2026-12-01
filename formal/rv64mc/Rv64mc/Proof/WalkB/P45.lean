/-
  Rv64mc.Proof.WalkB.P45

  `walk`'s part `P45B` (pc 146 to pc 170 or pc 402) with no abort: `WalkT.p45`'s run, `build_layout` (45) taken with
  its no-abort contract and its heap use (`BlW`, `Table/BoolB1e19.buildLayoutW`) together with its functional
  partial contract (`BlF`, `Table/LayoutP8P5oE.buildLayoutW`), combined by `HoldsT.of_holds` (`blBoth`). At the one
  call (`sealed45B`) the no-abort precondition (`BuildLayoutB.PreB`: six rows, the bytecode and the rows `Placed`,
  the heap holding `blBud 6`) and the functional one (`BuildLayoutF.PreFA`: the bytecode a Model bytecode, the six
  words of the rows' buffer as the rows, the slot in `walk`'s frame apart from the bytecode) come from `I73B`
  (`pre45B`); after it (`post45B`), the transcript's ground state and stream, `NEXT` within `k45`, the bytecode's
  positions (`posB_keepF`) are kept, and unless `Err` the slot holds the Model's layout, `LayoutOkI` and `RowsOk`,
  whose bytecode is the argument's.

  ## Main definitions

  * `BlW`, `BlF`, `rows45`, `CallPost45B`

  ## Main results

  * `blBoth`, `posB_keepF`, `pre45B`, `post45B`, `sealed45B`, `p45B`
-/

import Rv64mc.Proof.WalkB.Defs
import Rv64mc.Proof.WalkT.P45
import Rv64mc.Proof.Layout.BuildLayoutB.Total
import Rv64mc.Proof.Layout.BuildLayoutF.Total
import Rv64mc.Core.HoldsTOfHolds
import Rv64mc.Core.HoldsOfHoldsTStop

namespace Rv64mc.Proof.WalkB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Spec.Transcript
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT)
open Rv64mc.Proof.Runtime.WinB (Placed)
open Rv64mc.Proof.Transcript.TranscriptOkB (Ground StreamPlaced)
open Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript.MerkleT (OpeningsT)
open Rv64mc.Proof.WalkT (Inv Goes Ctx BaseM BcT sp tr I73 I85 X201 CallPre45 CallPost45 fw)
open Rv64mc.Gen.Verifier.Walk (Link tmpl)

variable {env : Env}

/-- `build_layout` with no abort and its heap use (`BoolB1e19.buildLayoutW`). -/
abbrev BlW (env : Env) (p : Lprog (Op Reg) Reg) (j n : Nat) : Prop :=
  HoldsT env p j n (Layout.BuildLayoutB.PreB env)
    (fun regs m r' m' => Layout.BuildLayoutT.PostT env regs m r' m' ∧
      (env.next m').toNat ≤ (env.next m).toNat + Layout.BuildLayoutBudB.blBudget regs m)
    Layout.BuildLayoutT.OutT

/-- `build_layout`'s functional partial contract (`LayoutP8P5oE.buildLayoutW`, `specWA`). -/
abbrev BlF (env : Env) (p : Lprog (Op Reg) Reg) (j n : Nat) : Prop :=
  ∀ bc rows, HoldsW env p j n (Layout.BuildLayoutF.PreFA env bc rows) (Layout.BuildLayoutF.PostF env bc rows)
    Layout.BuildLayoutT.OutT

/-- **Both contracts of `build_layout` in one**, for a bytecode `bc` and rows `rows`. -/
theorem blBoth {p : Lprog (Op Reg) Reg} {j n : Nat} (h : BlW env p j n) (hf : BlF env p j n)
    (bc : Model.BytecodeRust) (rows : List Word) :
    HoldsT env p j n (fun r M => Layout.BuildLayoutB.PreB env r M ∧ Layout.BuildLayoutF.PreFA env bc rows r M)
      (fun r M r' M' => (Layout.BuildLayoutT.PostT env r M r' M' ∧
        (env.next M').toNat ≤ (env.next M).toNat + Layout.BuildLayoutBudB.blBudget r M) ∧
        Spec.Layout.BuildLayout.Post env bc rows r M r' M') Layout.BuildLayoutT.OutT :=
  Isa.TContract.mono (h.of_holds (hf bc rows))
    (fun _ _ _ _ ⟨⟨⟨he, ht⟩, hs, hst, hn, ⟨hP, hP'⟩, hal⟩, hw⟩ =>
      ⟨⟨⟨he, ht⟩, hs, hst, hn, ⟨hP, hP', ht ▸ hw⟩, hal⟩, hw⟩)
    (fun _ _ _ _ _ _ _ ⟨⟨ha, hfr, hs, hq, hq'⟩, hc⟩ => ⟨⟨ha, hfr, hs, hq, hq'.1.2⟩, hc⟩)
    fun _ _ _ _ _ _ _ h => h

/-- The six words of the rows' buffer at `q`. -/
def rows45 (M : MachineState) (q : Word) : List Word :=
  List.ofFn fun k : Fin 6 => M.getMem (q + BitVec.ofNat 64 (8 * k.val))

theorem rows45_len {M : MachineState} {q : Word} : (rows45 M q).length = 6 := List.length_ofFn

theorem rows45_at {M : MachineState} {q : Word} (hq : q.toNat + 48 < 2 ^ 64) : WordsAt M q (rows45 M q) :=
  ⟨by rw [rows45_len]; omega, fun k hk => by simp only [rows45, List.getElem_ofFn]⟩

/-- **The bytecode's positions kept** by a memory agreeing below `NEXT` and at or above `top`, `NEXT` no lower:
    every word they read lies in the bytecode's header (owned) or in a vector's buffer below `NEXT`. -/
theorem posB_keepF {M X : MachineState} {top a : Word} (h : BcT env M top a)
    (hP : Field.ESumBlocksB.PosW env M top (vecPtr M a) 0 (vecLen M a).toNat
      (min (M.getMem (a + 24#64)).toNat (2 ^ 14)))
    (hn : (env.next M).toNat ≤ (env.next X).toNat)
    (kb : ∀ b : Word, b.toNat < (env.next M).toNat → X.getMem b = M.getMem b)
    (kt : ∀ b : Word, top.toNat ≤ b.toNat → X.getMem b = M.getMem b) :
    Field.ESumBlocksB.PosW env X top (vecPtr X a) 0 (vecLen X a).toNat
      (min (X.getMem (a + 24#64)).toNat (2 ^ 14)) := by
  obtain ⟨-, -, ho, vb, bb⟩ := h
  have hh : ∀ b : Word, a.toNat ≤ b.toNat → b.toNat < a.toNat + 64 → X.getMem b = M.getMem b :=
      fun b h1 h2 => by
    rcases ho.1 with h3 | h3
    · exact kb b (by simp only [Layouts.Bytecode.byteSize] at h3; omega)
    · exact kt b (by omega)
  have hlt := ho.2
  simp only [Layouts.Bytecode.byteSize] at hlt
  have ep : vecPtr X a = vecPtr M a := hh _ (by rw [Layouts.Vec.ptr, toNat_add_ofNat (by omega)]; omega)
    (by rw [Layouts.Vec.ptr, toNat_add_ofNat (by omega)]; omega)
  have el : vecLen X a = vecLen M a := hh _ (by rw [Layouts.Vec.len, toNat_add_ofNat (by omega)]; omega)
    (by rw [Layouts.Vec.len, toNat_add_ofNat (by omega)]; omega)
  have e24 : X.getMem (a + 24#64) = M.getMem (a + 24#64) :=
    hh _ (by rw [toNat_add_ofNat (by omega)]; omega) (by rw [toNat_add_ofNat (by omega)]; omega)
  rw [ep, el, e24]
  have hnl := (env.next M).isLt
  intro j hij hjn
  obtain ⟨hp, ho⟩ := hP j hij hjn
  have hbuf : (vecPtr M a).toNat + 24 * (vecLen M a).toNat ≤ (env.next M).toNat := by
    rcases (Layout.FormReprT.vecT_buf vb).1 with h0 | ⟨-, h2, -⟩
    · omega
    · unfold Env.Live at h2; omega
  have e : ∀ c : Nat, c < 24 →
      (vecPtr M a + BitVec.ofNat 64 (24 * j) + BitVec.ofNat 64 c).toNat = (vecPtr M a).toNat + 24 * j + c :=
    fun c hc => by rw [BitVec.toNat_add, BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
  have k8 := kb (vecPtr M a + BitVec.ofNat 64 (24 * j) + 8#64) (by have := e 8 (by omega); omega)
  have k16 := kb (vecPtr M a + BitVec.ofNat 64 (24 * j) + 16#64) (by have := e 16 (by omega); omega)
  rw [k8, k16]
  obtain ⟨hmv, hmt⟩ := bb j hjn
  rw [Runtime.VecHdrT.vecPtr_eq, Runtime.VecHdrT.vecLen_eq] at hmt
  have hqb : (M.getMem (vecPtr M a + BitVec.ofNat 64 (24 * j) + 16#64)).toNat = 0 ∨
      (M.getMem (vecPtr M a + BitVec.ofNat 64 (24 * j) + 8#64)).toNat +
        32 * (M.getMem (vecPtr M a + BitVec.ofNat 64 (24 * j) + 16#64)).toNat ≤ (env.next M).toNat := by
    have hb := (Layout.FormReprT.vecT_buf hmv).1
    rw [Runtime.VecHdrT.vecLen_eq (a := vecPtr M a + BitVec.ofNat 64 (24 * j)),
      Runtime.VecHdrT.vecPtr_eq (a := vecPtr M a + BitVec.ofNat 64 (24 * j))] at hb
    rcases hb with h0 | ⟨-, h2, -⟩
    · exact .inl h0
    · unfold Env.Live at h2; exact .inr (by omega)
  generalize M.getMem (vecPtr M a + BitVec.ofNat 64 (24 * j) + 8#64) = q at *
  generalize M.getMem (vecPtr M a + BitVec.ofNat 64 (24 * j) + 16#64) = l at *
  have ee : ∀ e c : Nat, e < l.toNat → c < 32 →
      (q + BitVec.ofNat 64 (32 * e) + BitVec.ofNat 64 c).toNat = q.toNat + 32 * e + c := fun e c he hc => by
    rcases hqb with h0 | h0
    · omega
    rw [BitVec.toNat_add, BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
  have w16 : ∀ e, e < l.toNat →
      X.getMem (q + BitVec.ofNat 64 (32 * e) + 16#64) = M.getMem (q + BitVec.ofNat 64 (32 * e) + 16#64) :=
    fun e he => kb _ (by have := ee e 16 he (by omega); rcases hqb with h0 | h0 <;> omega)
  have w24 : ∀ e, e < l.toNat →
      X.getMem (q + BitVec.ofNat 64 (32 * e) + 24#64) = M.getMem (q + BitVec.ofNat 64 (32 * e) + 24#64) :=
    fun e he => kb _ (by have := ee e 24 he (by omega); rcases hqb with h0 | h0 <;> omega)
  refine ⟨fun e he t ht' => ?_, fun e he => ?_⟩
  · rw [w24 e he] at ht'
    rw [w16 e he]
    obtain ⟨hbf, -, hlc, -⟩ := hmt e he
    have hlt := (ho e he).2
    have ea : (M.getMem (q + BitVec.ofNat 64 (32 * e) + 16#64) + BitVec.ofNat 64 (2 * t)).toNat =
        (M.getMem (q + BitVec.ofNat 64 (32 * e) + 16#64)).toNat + 2 * t := toNat_add_ofNat (by omega)
    have hal8 := toNat_alignToDword (M.getMem (q + BitVec.ofNat 64 (32 * e) + 16#64) + BitVec.ofNat 64 (2 * t))
    rw [ea] at hal8
    rcases hbf with h0 | ⟨-, h2, -⟩
    · omega
    unfold Env.Live at h2
    rw [MachineState.getHalfword, kb _ (by omega), ← MachineState.getHalfword]
    exact hp e he t ht'
  · rw [w16 e he, w24 e he]
    have h := ho e he
    exact ⟨h.1.imp (fun h' => by omega) (fun h' => by omega), h.2⟩

theorem fit45 {a n x c W H : Nat} (h1 : a ≤ n + k1) (h2 : x ≤ c) (h3 : n + W ≤ H) (h4 : k1 + c ≤ W) :
    a + x ≤ H := by omega

theorem nx45 {a b n x : Nat} (h1 : b ≤ a + x) (h2 : a ≤ n + k1) (h3 : x ≤ cP45) : b ≤ n + k45 := by
  show b ≤ n + (k1 + cP45); omega

theorem k45_le : k1 + cP45 ≤ wB := by
  show k45 ≤ k45 + cS2 + Bus.BusBalB.bbB + cS3 + cS4 + cS5 + cS6 + cS7 + cS8 + cS9 + cP66
  simp only [Nat.add_assoc]; exact Nat.le_add_right _ _

/-- **`build_layout`'s two preconditions at the call**, from `I73B`: `WalkT.preT45_at`, six rows, the bytecode
    (owned) and the rows (allocated) `Placed`, `blBud 6` within the heap; the slot in `walk`'s frame, owned and apart
    from the bytecode, the bytecode `bc`, the six words of the rows' buffer. -/
theorem pre45B {ret top : Word} {regs R r : Reg → Word} {m M : MachineState} {bc : Model.BytecodeRust}
    (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat) (htop : top.toNat ≤ 0xc0000000) (hal : top.toNat % 16 = 0)
    (hCB : CtxB env top regs m) (hI : I73B env ret top regs m R M)
    (hbc : Spec.Walk.BytecodeAt env M (regs .x11) bc) (e2 : r .x2 = sp top) (e10 : r .x10 = slot top)
    (e11 : r .x11 = R .x19) (e13 : r .x13 = R .x9) (e14 : r .x14 = 6#64) :
    Layout.BuildLayoutB.PreB env r M ∧ Layout.BuildLayoutF.PreFA env bc (rows45 M (R .x9)) r M := by
  obtain ⟨hI73, ⟨-, -, hnk⟩, -, hlive⟩ := hI
  have hPT := WalkT.preT45_at hlim htop hal hI73 e2 e10 e11 e13 e14
  obtain ⟨⟨-, -, hB, -⟩, h19, -, ⟨-, -, hbo, -⟩, -, -, -⟩ := hI73
  have hlay := env.layout
  have hnx : (env.next M).toNat ≤ env.heapEnd.toNat := hB.1.1.2.1
  have hnl := (env.next M).isLt
  have esp : (sp top).toNat = top.toNat - 1264 := fw (by omega) rfl
  have esl : (slot top).toNat = top.toNat - 560 := fw (by omega) rfl
  unfold Env.Owned at hbo
  simp only [Layouts.Bytecode.byteSize] at hbo
  unfold Env.Live at hlive
  have e6 : (r .x14).toNat = 6 := by rw [e14]; rfl
  have eb : Layout.BuildLayoutBudB.blBudget r M = Layout.BuildLayoutBudB.blBud 6 := by
    unfold Layout.BuildLayoutBudB.blBudget; rw [e6]; rfl
  refine ⟨⟨hPT, by unfold Layout.BuildLayoutBudB.RowsB; omega, ⟨?_, ?_⟩, ?_⟩,
    ⟨hPT, ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩⟩, ?_, ?_⟩
  · rw [e11, h19]; rcases hbo.1 with h | h
    · exact .inl (by omega)
    · exact .inr (by omega)
  · rw [e13, e6]; exact .inl (by omega)
  · unfold Fits; rw [eb]
    exact fit45 hnk cP45_ok hCB.fit k45_le
  · rw [e2, e10]; unfold Env.Owned; simp only [Layouts.Layout.byteSize]
    exact ⟨.inr (by rw [esp, esl]; omega), by rw [esl]; omega⟩
  · rw [e2, e11, h19]; simp only [Layouts.Bytecode.byteSize]
    exact ⟨hbo.1.imp id fun h => by rw [esp]; omega, hbo.2⟩
  · rw [e11, h19]; exact hbc
  · rw [e10, e11, h19]; unfold Spec.Layout.Apart
    rcases hbo.1 with h | h
    · left; show (regs .x11).toNat + 64 ≤ (slot top).toNat; omega
    · right; exact le_trans (b := 1264) (by decide) (by omega)
  · rw [e13, e14]; exact ⟨by rw [rows45_len], rows45_at (by omega)⟩
  · rw [e13, rows45_len]; exact hlive
  · rw [e2, e10]; unfold InFrame; simp only [Layouts.Layout.byteSize]
    exact ⟨by rw [esp, esl]; omega, by rw [esl]; omega⟩
  · rw [e10, e11, h19, esl]; rcases hbo.1 with h | h
    · exact .inr (by omega)
    · exact .inl (by omega)
  · intro h; have := congrArg List.length h; rw [rows45_len] at this; exact absurd this (by decide)

/-- What `I85B` and `X201` need of `build_layout`'s return: `CallPost45`, the transcript's ground state and stream,
    `NEXT` within `k45`, the bytecode's positions, and unless `Err` the bytecode a Model bytecode and the slot
    `LayM`. -/
@[irreducible] def CallPost45B (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState)
    (r : Reg → Word) (M : MachineState) (r' : Reg → Word) (M' : MachineState) : Prop :=
  CallPost45 env ret top regs m r M r' M' ∧ TB env top m k45 M' ∧
    Field.ESumBlocksB.PosW env M' top (vecPtr M' (regs .x11)) 0 (vecLen M' (regs .x11)).toNat
      (min (M'.getMem (regs .x11 + 24#64)).toNat (2 ^ 14)) ∧
    (M'.getMem (slot top) ≠ 18446744073709551615#64 →
      (∃ bc, Spec.Walk.BytecodeAt env M' (regs .x11) bc) ∧ LayM env M' (slot top) fun _ => True)

/-- **After `build_layout`**: `WalkT.post45_keep`, the ground state and the stream kept (the slot misses the
    transcript and the proof's header), `NEXT` within `k1 + cP45`, the positions kept (`posB_keepF`), and unless
    `Err` the Model's layout (`ResultLayoutAt` at `some`), whose bytecode word is the argument. -/
theorem post45B {ret top : Word} {regs R r r' : Reg → Word} {m M X : MachineState} {bc : Model.BytecodeRust}
    {rows : List Word} (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat) (hC : Ctx env top regs m)
    (hI : I73B env ret top regs m R M) (e10 : r .x10 = slot top) (e11 : r .x11 = R .x19) (e14 : r .x14 = 6#64)
    (hlen : rows.length = 6) (hf : env.Frame (sp top) (fun b => InRange (slot top) 192 b) M X)
    (hc : X.code = M.code) (hst : env.Static X)
    (hL : (Layout.BuildLayoutT.PostT env r M r' X ∧
      (env.next X).toNat ≤ (env.next M).toNat + Layout.BuildLayoutBudB.blBudget r M) ∧
      Spec.Layout.BuildLayout.Post env bc rows r M r' X) :
    CallPost45B env ret top regs m r M r' X := by
  obtain ⟨⟨⟨-, -, hB, hP⟩, h19, -, hb, -⟩, ⟨hg, hsp, hnk⟩, ⟨-, hpos⟩, -⟩ := hI
  have hlay := env.layout
  have hnx : (env.next M).toNat ≤ env.heapEnd.toNat := hB.1.1.2.1
  have hnm : (env.next m).toNat ≤ (env.next M).toNat := hB.1.1.1
  have esp : (sp top).toNat = top.toNat - 1264 := fw (by omega) rfl
  have etr : (tr top).toNat = top.toNat - 1112 := fw (by omega) rfl
  have nS : ∀ b : Word, InRange (slot top) 192 b → top.toNat - 560 ≤ b.toNat ∧ b.toNat < top.toNat - 368 :=
    fun b h => by unfold InRange at h; rw [fw (k := 560) (by omega) rfl] at h; omega
  have kb : ∀ b : Word, b.toNat < (env.next M).toNat → X.getMem b = M.getMem b := fun b hb =>
    hf.getMem_below_next hnx hb fun h => by have := nS b h; omega
  have ka : ∀ b : Word, top.toNat - 1264 ≤ b.toNat → ¬ InRange (slot top) 192 b → X.getMem b = M.getMem b :=
    fun b h1 h2 => hf.getMem_above (by omega) (by omega) h2
  have kt : ∀ b : Word, top.toNat ≤ b.toNat → X.getMem b = M.getMem b := fun b h =>
    ka b (by omega) fun h' => by have := nS b h'; omega
  have hpO := hC.pO
  unfold Env.Owned at hpO
  simp only [Layouts.Proof.byteSize] at hpO
  have e6 : (r .x14).toNat = 6 := by rw [e14]; rfl
  have hnX : (env.next X).toNat ≤ (env.next M).toNat + Layout.BuildLayoutBudB.blBud 6 := by
    have h := hL.1.2
    unfold Layout.BuildLayoutBudB.blBudget at h
    rw [e6] at h
    exact h
  have hk := WalkT.post45_keep hlim hC hB hP hb hf hc hst
  obtain ⟨⟨hLT, -⟩, hpost⟩ := hL
  unfold Layout.BuildLayoutT.PostT at hLT
  rw [e10, e11, h19] at hLT
  unfold Spec.Layout.BuildLayout.Post at hpost
  rw [e10] at hpost
  unfold CallPost45B CallPost45
  refine ⟨⟨hk.1, hk.2.1, hk.2.2, fun hne => ⟨r .x12, ?_⟩⟩, ⟨?_, ?_, nx45 hnX hnk cP45_ok⟩,
    posB_keepF hb hpos hf.1 kb kt, fun hne => ?_⟩
  · have h := hLT hne; rw [e14] at h; exact h
  · show X.getMem (tr top) = 0#64
    rw [ka _ (by omega) fun h => by have := nS _ h; omega]
    exact hg
  · refine Transcript.TranscriptOkB.StreamPlaced.frame hsp hB.2.2.1 hf hnx (by omega) (fun h => ?_) ?_
    · have := nS _ h
      rw [toNat_add_ofNat (by omega), etr] at this
      omega
    · intro k hk h
      have := nS _ h
      rw [hB.2.2.2, toNat_add_ofNat (by rcases hk with rfl | rfl <;> omega)] at this
      rcases hpO.1 with h1 | h1 <;> rcases hk with rfl | rfl <;> omega
  · cases hm : Model.buildLayoutRust bc.len (r .x12) rows with
    | none =>
      rw [hm] at hpost
      exact absurd (by simpa [Spec.Layout.BuildLayout.ResultLayoutAt, Spec.Layout.BuildLayout.errNiche] using hpost)
        hne
    | some l =>
      rw [hm] at hpost
      have e144 : X.getMem (slot top + BitVec.ofNat 64 Layouts.Layout.bytecode) = regs .x11 :=
        (hLT hne).2.2.2.2.2.2.1
      have hbc := hpost.bus.bytecode
      rw [e144] at hbc
      exact ⟨⟨bc, hbc⟩, l, bc, hpost, Layout.LayoutOkB.buildLayoutRust_okI hm hlen,
        Bus.BusBalB.PC.buildLayoutRust_rowsOk hm hlen, trivial⟩

/-- **`build_layout`'s two contracts at the one call**, from `I73B`'s memory `M1`: `CallPre45` to `CallPost45B`. -/
theorem sealed45B {p : Lprog (Op Reg) Reg} {j need45 : Nat} {ret top : Word} {regs R : Reg → Word}
    {m M1 : MachineState} (h45 : BlW env p j need45) (h45f : BlF env p j need45)
    (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat) (htop : top.toNat ≤ 0xc0000000) (hal : top.toNat % 16 = 0)
    (hC : Ctx env top regs m) (hCB : CtxB env top regs m) (hI : I73B env ret top regs m R M1) :
    HoldsT env p j need45 (CallPre45 top (R .x19) (R .x9) M1) (CallPost45B env ret top regs m)
      Layout.BuildLayoutT.OutT := by
  obtain ⟨bc, hbc⟩ := hI.2.2.1.1
  refine Isa.TContract.mono (blBoth h45 h45f bc (rows45 M1 (R .x9)))
    (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ => ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩)
    (fun ret' top' r M' r' M'' hp hq => ?_) (fun _ _ _ _ _ _ _ h => h)
  · unfold CallPre45 at hcp
    obtain ⟨e2, e10, e11, e13, e14, eM⟩ := hcp
    subst eM
    exact pre45B hlim htop hal hCB hI hbc e2 e10 e11 e13 e14
  · obtain ⟨⟨⟨-, he2⟩, -, -, -, hcp, -⟩, -⟩ := hp
    unfold CallPre45 at hcp
    obtain ⟨e2, e10, e11, -, e14, eM⟩ := hcp
    subst M'
    obtain ⟨⟨hab, hfr, hst, hL⟩, hc⟩ := hq
    have et : top' = sp top := he2.symm.trans e2
    subst et
    refine ⟨⟨hab, hfr, hst, ?_⟩, hc⟩
    have hf : env.Frame (sp top) (fun b => InRange (slot top) 192 b) M1 M'' := by
      unfold Layout.BuildLayoutT.OutT at hfr; rw [e10] at hfr; exact hfr
    exact post45B hlim hC hI e10 e11 e14 rows45_len hf hc hst hL

/-- The result's word at offset `c`. -/
private theorem inR {a : Word} {c : Nat} (hc : c + 8 ≤ 80) (hl : a.toNat + 80 < 2 ^ 64) :
    InRange a Layouts.ResultSummary.byteSize (a + BitVec.ofNat 64 c) := by
  unfold InRange; rw [toNat_add_ofNat (by omega)]; simp only [Layouts.ResultSummary.byteSize]; omega

private theorem inR0 {a : Word} : InRange a Layouts.ResultSummary.byteSize a := by
  unfold InRange; simp only [Layouts.ResultSummary.byteSize]; omega

/-- **`P45B`**: `build_layout` with no abort, then `Ok` to `I85B` or the error stored into the result to `X201`. -/
theorem p45B (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need need45 : Nat} (hn : 1264 + need45 ≤ need) (h45 : BlW env p L.buildLayout.idx need45)
    (h45f : BlF env p L.buildLayout.idx need45) : P45B env p i need := by
  intro Q ret top rest regs m hstk hal hW h2 hC hCB houts R M hI
  have g85 : Goes env p i Q ret top rest regs m 170 I85B := houts (170, I85B) (by simp)
  have g201 : Goes env p i Q ret top rest regs m 402 X201 := houts (402, X201) (by simp)
  have hlim : env.stackLimit.toNat + 1264 ≤ top.toNat := by omega
  have htop := hW.top_le
  have hs := sealed45B h45 h45f hlim htop hal hC hCB hI
  obtain ⟨⟨⟨hR, h8, hB, -⟩, -, h22, -, -, -, h18a, h18b⟩, -, -, -⟩ := hI
  have hst : env.Static M := hB.1.2.2.1
  have hnx : (env.next M).toNat ≤ env.heapEnd.toNat := hB.1.1.2.1
  have hW' : Windows env (top + 18446744073709550352#64) M := (hW.after hB.1.2.1 hB.1.1.1).callee (by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
  have hR' : R .x2 = top + 18446744073709550352#64 := hR
  have hRl : (regs .x10).toNat + 80 < 2 ^ 64 := by have := hC.wS.lt; simp at this; omega
  have hw8 : InWin env (R .x8) 80 := h8 ▸ hC.wS
  have ha8 : (R .x8).toNat % 8 = 0 := h8 ▸ hC.aS
  unfold InWin at hw8
  have hC0 := fun (_ : True) => hC
  replace h18a := fun (_ : True) => h18a
  replace h18b := fun (_ : True) => h18b
  clear hR houts hB hC hCB
  rv_introT hR'
  rv_symT hp stop [170, 402] with [hL, hlim] using [hs]
  · unfold CallPre45; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · unfold CallPost45B CallPost45 at hret1_16
    obtain ⟨⟨hB1, -, -, -⟩, -⟩ := hret1_16
    have hS := (hC0 trivial).hS
    have hQ1 : WalkT.QS env ret top regs m m1 m1 := ⟨hB1.1, fun _ _ => rfl, rfl⟩
    refine g201 _ _ ⟨rfl, ?_⟩
    refine (?_ : WalkT.QS env ret top regs m m1 _).1
    repeat (refine WalkT.qs_store hlim hS ?_ (by rw [h8]; first | exact inR0 | exact inR (by decide) hRl))
    exact hQ1
  · unfold CallPost45B CallPost45 at hret1_16
    obtain ⟨⟨hB1, hP1, hb1, hLay⟩, hTB, hPos, hOk⟩ := hret1_16
    obtain ⟨hbc, hLM⟩ := hOk hc
    exact g85 _ _ ⟨⟨⟨rfl, h8, hB1, hP1⟩, h22, hb1, h18a trivial, h18b trivial, rfl, rfl, rfl, hc, hLay hc⟩,
      hTB, ⟨hbc, hPos⟩, hLM⟩

end Rv64mc.Proof.WalkB

/-- info: 'Rv64mc.Proof.WalkB.p45B' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.WalkB.p45B
