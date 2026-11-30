/-
  Rv64mc.Proof.WalkB.S2

  `walk`'s part `S2B` (pc 170 to pc 258 or pc 472) with no abort: `WalkT.s2`'s three runs (`s2aB`, `s2bB`, `s2cB`,
  between the cuts `I85B`, `JB k45` at pc 194, `JB (k45 + 565)` at pc 234 and `I129B`), every call through a sealed
  no-abort contract with its heap use: `memcpy` (`cpSealedB`, `NEXT` kept), `next_scalars(2)` (`nsSealedB2`: no ground
  challenge waiting, the stream `Placed`, `565` bytes; unless `Err` exactly two elements, so that the bounds checks
  at labels 108 and 109 never branch to `panic_bounds_check`), `Digest::from_halves` (`fhSealedB`, `NEXT` kept) and
  `read_ood` (`roSealedB`: `vars` the `stack_log` word, from `16` to `30`; `2080` bytes; unless `Err` the ground
  state `none` and the point `stack_log` long).

  Kept along: the transcript's ground state and stream (`tb_mk`), the bytecode's facts (`bcB_keep`, with the
  positions' `posB_keepS`), and the Model `Layout`, moved from the slot to `sp + 0x200` with the copy and the three
  stores, then kept (`builtLayoutAt_move`, `layM_move`).

  ## Main definitions

  * `CpWB`, `NsWE2`, `FhWB`, `RoWB`, `CpPostB`, `NsPreB2`, `NsPostB2`, `FhPostB`, `RoPreB`, `RoPostB`, `JB`

  ## Main results

  * `posB_keepS`, `bcB_keep`, `tb_mk`, `builtLayoutAt_move`, `layM_move`, `cpSealedB`, `nsSealedB2`, `fhSealedB`,
    `roSealedB`, `s2aB`, `s2bB`, `s2cB`, `s2B`
-/

import Rv64mc.Proof.WalkB.Defs
import Rv64mc.Proof.WalkT.S2
import Rv64mc.Proof.Transcript.NextScalarsEB
import Rv64mc.Proof.Whir.ReadOodB
import Rv64mc.Proof.Layout.BuildLayoutF.TailOkLay
import Rv64mc.Proof.Layout.AddScaledVals

namespace Rv64mc.Proof.WalkB.S2H

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Spec.Transcript
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT)
open Rv64mc.Proof.Runtime.WinB (Placed)
open Rv64mc.Proof.Transcript.TranscriptOkB (Ground StreamPlaced)
open Rv64mc.Proof.WalkT (BcT tr Agree)
open Rv64mc.Spec.Layout.BuildLayout (BuiltLayoutAt)

variable {env : Env}

/-! ## The bytecode and the transcript kept -/

/-- **The bytecode's positions kept** by a memory agreeing below `NEXT` and at or above `top`, `NEXT` no lower:
    every word they read lies in the bytecode's header (owned) or in a vector's buffer below `NEXT`. -/
theorem posB_keepS {M X : MachineState} {top a : Word} (h : BcT env M top a)
    (hP : Field.ESumBlocksB.PosW env M top (vecPtr M a) 0 (vecLen M a).toNat
      (min (M.getMem (a + 24#64)).toNat (2 ^ 14)))
    (hA : Agree env top M X) :
    Field.ESumBlocksB.PosW env X top (vecPtr X a) 0 (vecLen X a).toNat
      (min (X.getMem (a + 24#64)).toNat (2 ^ 14)) := by
  obtain ⟨-, -, ho, vb, bb⟩ := h
  have kb := hA.below
  have ep : vecPtr X a = vecPtr M a := hA.word (o := 8) ho (by decide)
  have el : vecLen X a = vecLen M a := hA.word (o := 16) ho (by decide)
  have e24 : X.getMem (a + 24#64) = M.getMem (a + 24#64) := hA.word (o := 24) ho (by decide)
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
    have hn := hA.next
    exact ⟨h.1.imp (fun h' => by omega) (fun h' => by omega), h.2⟩

/-- **The bytecode's facts kept** (`BcB`) by an agreeing memory. -/
theorem bcB_keep {top : Word} {regs : Reg → Word} {M X : MachineState} (hb : BcT env M top (regs .x11))
    (h : BcB env top regs M) (hA : Agree env top M X) : BcB env top regs X := by
  obtain ⟨⟨bc, hbc⟩, hp⟩ := h
  refine ⟨⟨bc, Layout.BuildLayoutF.bytecodeAt_keep hbc hb.2.1 hb.2.2.1.2 hA.next fun x hx => ?_⟩,
    posB_keepS hb hp hA⟩
  rcases hx with hx | ⟨h1, h2⟩
  · exact hA.below x hx
  · exact hA.owned hb.2.2.1 x h1 h2

/-- **No ground challenge waiting, the stream `Placed`, `NEXT` within `c'`**, at a memory agreeing with `M`, the
    transcript's proof address kept. -/
theorem tb_mk {top : Word} {regs : Reg → Word} {m M X : MachineState} {c' : Nat}
    (hsp : StreamPlaced env M (tr top)) (hA : Agree env top M X) (hq : M.getMem (tr top + 328#64) = regs .x13)
    (hpO : env.Owned M top (regs .x13) Layouts.Proof.byteSize)
    (k328 : X.getMem (tr top + 328#64) = M.getMem (tr top + 328#64)) (hg : Ground X (tr top) false)
    (hn : (env.next X).toNat ≤ (env.next m).toNat + c') : TB env top m c' X := by
  refine ⟨hg, ?_, hn⟩
  have w8 : X.getMem (regs .x13 + 8#64) = M.getMem (regs .x13 + 8#64) := hA.word (o := 8) hpO (by decide)
  have w16 : X.getMem (regs .x13 + 0x10#64) = M.getMem (regs .x13 + 0x10#64) := hA.word (o := 16) hpO (by decide)
  have hnx := hA.next
  unfold StreamPlaced at hsp ⊢
  rw [k328, hq, w8, w16]
  rw [hq] at hsp
  rcases hsp with h | h
  · exact .inl h
  · exact .inr (h.imp (fun h' => by omega) id)

/-! ## The `Layout` moved and kept -/

/-- The word at `e + j` of an object of `n` bytes `Live` in `M`, kept by a memory with `M`'s heap. -/
theorem live_word {M X : MachineState} {e : Word} {n j : Nat} (hK : HeapKept env M X) (hl : env.Live M e n)
    (hj : j + 8 ≤ n) : X.getMem (e + BitVec.ofNat 64 j) = M.getMem (e + BitVec.ofNat 64 j) := by
  unfold Env.Live at hl
  have := (env.next M).isLt
  exact hK.2 _ (by rw [toNat_add_ofNat (by omega)]; omega)

/-- A `Vec<Form>` kept by a memory with the heap's words, `NEXT` no lower, its header `Live`. -/
theorem formsAt_keep {M X : MachineState} {a : Word} {fs : List LeanVM.Protocol.Verifier.Form}
    (hK : HeapKept env M X) (h : Spec.Bus.FormsAt env M a fs) (ha : env.Live M a Layouts.Vec.byteSize) :
    Spec.Bus.FormsAt env X a fs := by
  refine LiveVecAt.keep hK h ha fun ptr hl he k hk' => ?_
  have hle := ArrayAt.live_elem hl hk'
  exact Layout.AddScaledVals.formIn_mono (Layout.FormInKeep.formIn_keep (he k hk')
    (fun j hj => live_word hK hle (by simp only [Layouts.Form.byteSize]; omega)) fun b _ hb => hK.2 b hb) hK.1

/-- A `Table` kept. -/
theorem tableAt_keep {M X : MachineState} {e : Word} {t : Model.TableRust} (hK : HeapKept env M X)
    (h : Spec.Bus.TableAt env M e t) (hl : env.Live M e Layouts.Table.byteSize) : Spec.Bus.TableAt env X e t :=
  ⟨(live_word hK hl (by decide)).trans h.1, h.2.1,
    LiveVecAt.keep hK h.2.2 (live_sub hl (by decide)) fun _ hl' he => keepEList hK he hl'⟩

/-- A `BusBlock` kept. -/
theorem busBlockAt_keep {M X : MachineState} {e : Word} {b : LeanVM.Protocol.Verifier.BusBlock}
    (hK : HeapKept env M X) (h : Spec.Bus.BusBlockAt env M e b) (hl : env.Live M e Layouts.BusBlock.byteSize) :
    Spec.Bus.BusBlockAt env X e b := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  exact ⟨formsAt_keep hK h1 (live_sub hl (by decide)), (live_word hK hl (by decide)).trans h2, h3,
    (live_word hK hl (by decide)).trans h4, h5, (live_word hK hl (by decide)).trans h6, h7⟩

/-- An `Option<Placement>` kept. -/
theorem optPl_keep {M X : MachineState} {e : Word} {o : Option Model.PlacementRust} (hK : HeapKept env M X)
    (h : Spec.Layout.OptPlacementAt M e o) (hl : env.Live M e Layouts.OptionPlacement.byteSize) :
    Spec.Layout.OptPlacementAt X e o := by
  cases o with
  | none =>
    simp only [Spec.Layout.OptPlacementAt] at h ⊢
    exact (live_word hK hl (by decide)).trans h
  | some q =>
    simp only [Spec.Layout.OptPlacementAt] at h ⊢
    exact ⟨(live_word hK hl (by decide)).trans h.1, (live_word hK hl (by decide)).trans h.2.1,
      (live_word hK hl (by decide)).trans h.2.2⟩

/-- **A live vector moved**: its header's three words from `a` to `b`, its elements kept with the heap. -/
theorem liveVec_move {α : Type} {size : Nat} {Elems : MachineState → Word → List α → Prop} {M X : MachineState}
    {a b : Word} {xs : List α} (hK : HeapKept env M X) (h : LiveVecAt env size Elems M a xs)
    (hw : ∀ j, j < 3 → X.getMem (b + BitVec.ofNat 64 (8 * j)) = M.getMem (a + BitVec.ofNat 64 (8 * j)))
    (he : ∀ ptr, env.Live M ptr (size * xs.length) → Elems M ptr xs → Elems X ptr xs) :
    LiveVecAt env size Elems X b xs :=
  let ⟨ptr, cap, hv, hl⟩ := h
  ⟨ptr, cap, Layout.FormInKeep.vecAt_move hv hw (he ptr hl), hK.live hl⟩

theorem add_ofNat (s : Word) (a b : Nat) :
    s + BitVec.ofNat 64 a + BitVec.ofNat 64 b = s + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]

/-- **A Model `Layout` moved** from `a` to `b`: its `24` words copied, the heap below `NEXT` and its bytecode's
    `64`-byte header kept. -/
theorem builtLayoutAt_move {M X : MachineState} {a b : Word} {l : Model.LayoutRust} {bc : Model.BytecodeRust}
    (h : BuiltLayoutAt env M a l bc) (hK : HeapKept env M X)
    (hw : ∀ o : Nat, o + 8 ≤ 192 → o % 8 = 0 →
      X.getMem (b + BitVec.ofNat 64 o) = M.getMem (a + BitVec.ofNat 64 o))
    (hb8 : (M.getMem (a + BitVec.ofNat 64 Layouts.Layout.bytecode)).toNat % 8 = 0)
    (hb64 : (M.getMem (a + BitVec.ofNat 64 Layouts.Layout.bytecode)).toNat + 64 < 2 ^ 64)
    (hbk : ∀ x : Word, (M.getMem (a + BitVec.ofNat 64 Layouts.Layout.bytecode)).toNat ≤ x.toNat →
      x.toNat < (M.getMem (a + BitVec.ofNat 64 Layouts.Layout.bytecode)).toNat + 64 → X.getMem x = M.getMem x) :
    BuiltLayoutAt env X b l bc := by
  obtain ⟨⟨lm, lmlt, lb, lblt, tb, pu, pl, co, bcd⟩, plc, sl, hts, ks, kd⟩ := h
  have hdr : ∀ o, o + 24 ≤ 192 → o % 8 = 0 → ∀ j, j < 3 →
      X.getMem (b + BitVec.ofNat 64 o + BitVec.ofNat 64 (8 * j)) =
        M.getMem (a + BitVec.ofNat 64 o + BitVec.ofNat 64 (8 * j)) := fun o h1 h2 j hj => by
    rw [add_ofNat, add_ofNat]; exact hw _ (by omega) (by omega)
  have blocks : ∀ {o : Nat} {bs : List LeanVM.Protocol.Verifier.BusBlock}, o + 24 ≤ 192 → o % 8 = 0 →
      Spec.Bus.BlocksAt env M (a + BitVec.ofNat 64 o) bs → Spec.Bus.BlocksAt env X (b + BitVec.ofNat 64 o) bs :=
    fun h1 h2 hb => liveVec_move hK hb (hdr _ h1 h2) fun _ hl hA k hk' =>
      busBlockAt_keep hK (hA k hk') (ArrayAt.live_elem hl hk')
  refine ⟨⟨(hw _ (by decide) (by decide)).trans lm, lmlt, (hw _ (by decide) (by decide)).trans lb, lblt, ?_,
    blocks (by decide) (by decide) pu, blocks (by decide) (by decide) pl, blocks (by decide) (by decide) co, ?_⟩,
    ?_, (hw _ (by decide) (by decide)).trans sl, ?_, (hw _ (by decide) (by decide)).trans ks,
    (hw _ (by decide) (by decide)).trans kd⟩
  · exact liveVec_move hK tb (hdr _ (by decide) (by decide)) fun _ hl hA k hk' =>
      tableAt_keep hK (hA k hk') (ArrayAt.live_elem hl hk')
  · rw [hw _ (by decide) (by decide)]
    exact Layout.BuildLayoutF.bytecodeAt_keep bcd hb8 hb64 hK.1 fun x hx => hx.elim (hK.2 x) fun h => hbk x h.1 h.2
  · exact liveVec_move hK plc (hdr _ (by decide) (by decide)) fun _ hl hA k hk' =>
      optPl_keep hK (hA k hk') (ArrayAt.live_elem hl hk')
  · exact liveVec_move hK hts (hdr _ (by decide) (by decide)) fun _ hl hw' =>
      keepWords hK hw' (by rw [List.length_map]; exact hl)

/-- **`LayM` moved** from `a` to `b` by an agreeing memory copying the `Layout`'s `24` words, its bytecode the
    argument's (`BcT`). -/
theorem layM_move {P : Model.LayoutRust → Prop} {top : Word} {regs : Reg → Word} {M X : MachineState} {a b : Word}
    (h : LayM env M a P) (hA : Agree env top M X) (hbc : BcT env M top (regs .x11))
    (h144 : M.getMem (a + 144#64) = regs .x11)
    (hw : ∀ o : Nat, o + 8 ≤ 192 → o % 8 = 0 →
      X.getMem (b + BitVec.ofNat 64 o) = M.getMem (a + BitVec.ofNat 64 o)) :
    LayM env X b P := by
  obtain ⟨l, bc, hB, hI, hR, hP⟩ := h
  obtain ⟨-, hal, ho, -, -⟩ := hbc
  have e : M.getMem (a + BitVec.ofNat 64 Layouts.Layout.bytecode) = regs .x11 := h144
  refine ⟨l, bc, builtLayoutAt_move hB ⟨hA.next, hA.below⟩ hw (by rw [e]; exact hal) (by rw [e]; exact ho.2)
    (fun x h1 h2 => ?_), hI, hR, hP⟩
  rw [e] at h1 h2
  exact hA.owned ho x h1 h2

/-- **`LayM` with more**: `P` to `Q` given the Model layout's facts. -/
theorem layM_imp {P Q : Model.LayoutRust → Prop} {M : MachineState} {a : Word} (h : LayM env M a P)
    (hq : ∀ l bc, BuiltLayoutAt env M a l bc → Layout.LayoutOkB.LayoutOkI l → P l → Q l) : LayM env M a Q :=
  let ⟨l, bc, hB, hI, hR, hP⟩ := h
  ⟨l, bc, hB, hI, hR, hq l bc hB hI hP⟩

end Rv64mc.Proof.WalkB.S2H

namespace Rv64mc.Proof.WalkB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Spec.Transcript
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT BufT)
open Rv64mc.Proof.Runtime.WinB (Placed)
open Rv64mc.Proof.Transcript.TranscriptOkB (Ground StreamPlaced)
open Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript.MerkleT (OpeningsT)
open Rv64mc.Proof.WalkT (Inv Goes Ctx BaseM BcT sp tr Agree I85 I129 X236 J LayS CpPre CpPost NsPre NsPost FhPre
  RoPre RoPost cpOut nsOut fhOut tOut moved stk_of ld_goals outs2 outs3 mem_call)
open Rv64mc.Proof.WalkB.S2H
open Rv64mc.Gen.Verifier.Walk (Link tmpl)

variable {env : Env}

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-! ## The calls' no-abort contracts, sealed -/

/-- `memcpy` with no abort, `NEXT` kept (`BoolB0.memcpyW`). -/
abbrev CpWB (env : Env) (p : Lprog (Op Reg) Reg) (j n : Nat) : Prop :=
  HoldsT env p j n (fun regs m => CopyPreT false env regs m ∧
      ((regs .x12).toNat = 0 ∨ Placed env m (regs .x10) (regs .x12).toNat))
    (fun regs m r' m' => CopyPostT env regs m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + 0) CopyOut

/-- `next_scalars` with no abort, `count` elements unless `Err` (`BoolB2b2.nextScalarsWE`). -/
abbrev NsWE2 (env : Env) (p : Lprog (Op Reg) Reg) (j n : Nat) : Prop :=
  HoldsT env p j n (Transcript.NextScalarsB.PreB env)
    (fun r m r' m' => Transcript.NextScalarsEB.PostE env r m r' m' ∧
      (env.next m').toNat ≤ (env.next m).toNat + Transcript.NextScalarsB.nsBudget r m)
    (NextScalar.Out Layouts.ResultVecE.byteSize)

/-- `Digest::from_halves` with no abort, `NEXT` kept (`BoolB2a7.digestFromHalvesW`). -/
abbrev FhWB (env : Env) (p : Lprog (Op Reg) Reg) (j n : Nat) : Prop :=
  HoldsT env p j n (Hash.DigestFromHalvesT.PreT env)
    (fun r m r' m' => Spec.Hash.DigestFromHalves.Post r m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + 0)
    Spec.Hash.DigestFromHalves.Out

/-- `read_ood` with no abort (`BoolB2a5.readOodW`). -/
abbrev RoWB (env : Env) (p : Lprog (Op Reg) Reg) (j n : Nat) : Prop :=
  HoldsT env p j n (Whir.ReadOodB.PreB env)
    (fun regs m r' m' => Whir.ReadOodB.PostB env regs m r' m' ∧
      (env.next m').toNat ≤ (env.next m).toNat + Whir.ReadOodB.roBudget regs m)
    (Spec.Whir.Transcript.TOut Layouts.ResultVecEE.byteSize)

/-- After `memcpy` at step 89: `CpPost`, `NEXT` kept. -/
@[irreducible] def CpPostB (env : Env) (top : Word) (M1 : MachineState) (r : Reg → Word) (M : MachineState)
    (r' : Reg → Word) (M' : MachineState) : Prop :=
  CpPost top M1 r M r' M' ∧ (env.next M').toNat ≤ (env.next M1).toNat

/-- **`memcpy`'s no-abort contract at step 89**: its destination on the stack, so `Placed`. -/
theorem cpSealedB {p : Lprog (Op Reg) Reg} {j needM : Nat} (hcp : CpWB env p j needM) {top : Word}
    {M1 : MachineState} (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat) (htop : top.toNat ≤ 0xc0000000)
    (hal : top.toNat % 16 = 0) (hna : 0xa0000000 ≤ env.nextAddr.toNat) :
    HoldsT env p j needM (CpPre top M1) (CpPostB env top M1) CopyOut := by
  have hlay := env.layout
  have e1 : (top + 18446744073709550888#64).toNat = top.toNat - 728 := by tn
  have e2 : (top + 18446744073709551080#64).toNat = top.toNat - 536 := by tn
  have esp : (sp top).toNat = top.toNat - 1264 := by tn
  refine Isa.TContract.mono hcp (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' M'' hpre ⟨⟨ha, hf, hst, hP⟩, hc⟩ =>
      ⟨⟨ha, hf, hst, ?_⟩, hc⟩) (fun _ _ _ _ _ _ _ h => h)
  · unfold CpPre at hcp
    obtain ⟨e2', e10, e11, e12, rfl⟩ := hcp
    refine ⟨?_, .inr (.inr (by rw [e10, e1]; omega))⟩
    unfold CopyPreT CopyPre NoWrap
    rw [e10, e11, e12, e2', e1, e2]
    simp only [BitVec.toNat_ofNat, OffStack, esp, e1, e2]
    refine ⟨⟨by omega, by omega, fun _ _ => ?_⟩, .inr ⟨.inr ⟨by omega, by omega⟩, ?_, ?_, ?_⟩⟩
    · unfold InRange; rw [e1, e2]; omega
    · omega
    · rw [inWindow_iff, e2]; omega
    · omega
  · have hcp := hpre.1.2.2.2.2.1
    unfold CpPre at hcp
    obtain ⟨e2', e10, e11, e12, rfl⟩ := hcp
    obtain ⟨⟨-, hby, -⟩, hnx⟩ := hP
    rw [e10, e11, e12] at hby
    unfold CpPostB CpPost
    refine ⟨fun c c1 c2 c3 => ?_, by omega⟩
    have ec : (top + 18446744073709550864#64 + c).toNat = top.toNat - 752 + c.toNat := by
      rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have es : (top + 18446744073709551056#64 + c).toNat = top.toNat - 560 + c.toNat := by
      rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    refine Transcript.getMem_of_bytes (by rw [ec]; omega) (by rw [es]; omega) fun k hk => ?_
    have := hby (c.toNat - 24 + k) (by simp only [BitVec.toNat_ofNat]; omega)
    have a1 : top + 18446744073709550864#64 + c + BitVec.ofNat 64 k =
        top + 18446744073709550888#64 + BitVec.ofNat 64 (c.toNat - 24 + k) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, ec, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, e1]; omega
    have a2 : top + 18446744073709551056#64 + c + BitVec.ofNat 64 k =
        top + 18446744073709551080#64 + BitVec.ofNat 64 (c.toNat - 24 + k) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, es, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, e2]; omega
    rw [a1, a2]; exact this

/-- `next_scalars`' arguments at step 101: `NsPre`, the count two. -/
@[irreducible] def NsPreB2 (top : Word) (M1 : MachineState) (r : Reg → Word) (M' : MachineState) : Prop :=
  NsPre top M1 r M' ∧ r .x12 = 2#64

/-- After `next_scalars(2)`: `NsPost`, no ground challenge waiting, unless `Err` two elements, `NEXT` within
    `565`. -/
@[irreducible] def NsPostB2 (env : Env) (top : Word) (M1 : MachineState) (r : Reg → Word) (M : MachineState)
    (r' : Reg → Word) (M' : MachineState) : Prop :=
  NsPost env top M1 r M r' M' ∧ Ground M' (tr top) false ∧
    (M'.getMem (slot top) ≠ 18446744073709551615#64 → (M'.getMem (slot top + 16#64)).toNat = 2) ∧
    (env.next M').toNat ≤ (env.next M1).toNat + 565

/-- **`next_scalars`' no-abort contract at step 101**, from the transcript in `M1`: no ground challenge waiting,
    its stream `Placed`, the heap holding `565` bytes. -/
theorem nsSealedB2 {p : Lprog (Op Reg) Reg} {j needN : Nat} (hns : NsWE2 env p j needN) {top : Word}
    {M1 : MachineState} (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat) (htop : top.toNat ≤ 0xc0000000)
    (hal : top.toNat % 16 = 0) (hT : TranscriptAtT env M1 (tr top)) (hO : OwnedT env M1 (sp top) (tr top))
    (hpO : env.Owned M1 top (M1.getMem (tr top + 328#64)) Layouts.Proof.byteSize)
    (hg : Ground M1 (tr top) false) (hsp : StreamPlaced env M1 (tr top))
    (hfit : (env.next M1).toNat + 565 ≤ env.heapEnd.toNat) :
    HoldsT env p j needN (NsPreB2 top M1) (NsPostB2 env top M1) (NextScalar.Out Layouts.ResultVecE.byteSize) := by
  have hlay := env.layout
  have esp : (sp top).toNat = top.toNat - 1264 := by tn
  have es : (top + 18446744073709551056#64).toNat = top.toNat - 560 := by tn
  have etr : (tr top).toNat = top.toNat - 1112 := by tn
  have e2 : (2#64).toNat = 2 := rfl
  refine Isa.TContract.mono hns (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' M'' hpre ⟨⟨ha, hf, hst, hP⟩, hc⟩ =>
      ⟨⟨ha, hf, hst, ?_⟩, hc⟩) (fun _ _ _ _ _ _ _ h => h)
  · unfold NsPreB2 NsPre at hcp
    obtain ⟨⟨e2', e10, e11, rfl⟩, e12⟩ := hcp
    simp only [Layouts.Proof.byteSize] at hpO
    refine ⟨?_, by rw [e11]; exact hg, by rw [e11]; exact hsp, ?_⟩
    · show Transcript.NextSafeT.PreT env r M' ∧ _
      unfold Transcript.NextSafeT.PreT
      rw [e10, e11, e2']
      simp only [Layouts.ResultE.byteSize, Layouts.Transcript.byteSize]
      refine ⟨⟨hT, hO, .inr ⟨by omega, by omega⟩, by rw [es]; omega, .inr (by omega), ?_⟩,
        ⟨.inr (by omega), by omega⟩⟩
      unfold Apart; simp only [Layouts.Proof.byteSize]; rcases hpO.1 with h | h <;> omega
    · unfold Fits Transcript.NextScalarsB.nsBudget; rw [e12, e2]; omega
  · have hcp := hpre.1.2.2.2.2.1
    unfold NsPreB2 NsPre at hcp
    obtain ⟨⟨e2', e10, e11, rfl⟩, e12⟩ := hcp
    obtain ⟨⟨⟨⟨h1, h2, h3, h4⟩, hg'⟩, hlen⟩, hnx⟩ := hP
    unfold Transcript.NextScalarsT.OkVec at h4
    unfold Transcript.NextScalarsEB.LenEq at hlen
    unfold Transcript.NextScalarsB.nsBudget at hnx
    rw [e12, e2] at hnx
    rw [e12, e2] at hlen
    simp only [e10, e11, e2'] at h1 h2 h3 h4 hg' hlen
    unfold NsPostB2 NsPost
    exact ⟨⟨h1, h2, h3, h4⟩, hg', hlen, by omega⟩

/-- After `from_halves`: `NEXT` kept. -/
@[irreducible] def FhPostB (env : Env) (_r : Reg → Word) (M : MachineState) (_r' : Reg → Word) (M' : MachineState) :
    Prop :=
  (env.next M').toNat ≤ (env.next M).toNat

/-- **`from_halves`' no-abort contract at step 116.** -/
theorem fhSealedB {p : Lprog (Op Reg) Reg} {j needF : Nat} (hfh : FhWB env p j needF)
    {top : Word} (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat) (htop : top.toNat ≤ 0xc0000000)
    (hal : top.toNat % 16 = 0) :
    HoldsT env p j needF (FhPre top) (FhPostB env) Spec.Hash.DigestFromHalves.Out := by
  have hlay := env.layout
  have e : (top + 18446744073709551248#64).toNat = top.toNat - 368 := by tn
  refine Isa.TContract.mono hfh (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' M'' _ ⟨⟨ha, hf, hst, hP⟩, hc⟩ =>
      ⟨⟨ha, hf, hst, by unfold FhPostB; have := hP.2; omega⟩, hc⟩) (fun _ _ _ _ _ _ _ h => h)
  unfold FhPre at hcp
  obtain ⟨e2', e10⟩ := hcp
  have esp : (sp top).toNat = top.toNat - 1264 := by tn
  unfold Hash.DigestFromHalvesT.PreT Spec.Hash.DigestFromHalves.Pre Env.Owned
  rw [e10, e2', toNat_alignToDword, e, esp]
  simp only [Layouts.Digest.byteSize]
  exact ⟨⟨.inr (by omega), by omega⟩, .inr ⟨by omega, by omega⟩⟩

/-- `read_ood`'s arguments at step 121: `RoPre`, `vars` the `stack_log` word (`sp + 0x2a8`) of `M1`. -/
@[irreducible] def RoPreB (top : Word) (M1 : MachineState) (r : Reg → Word) (M' : MachineState) : Prop :=
  RoPre top M1 r M' ∧ r .x12 = M1.getMem (top + 18446744073709551032#64)

/-- After `read_ood`: `RoPost`, unless `Err` no ground challenge waiting and the point `stack_log` long, `NEXT`
    within `2080`. -/
@[irreducible] def RoPostB (env : Env) (top : Word) (M1 : MachineState) (r : Reg → Word) (M : MachineState)
    (r' : Reg → Word) (M' : MachineState) : Prop :=
  RoPost env top M1 r M r' M' ∧
    (M'.getMem (slot top) ≠ 18446744073709551615#64 →
      Ground M' (tr top) false ∧ vecLen M' (slot top) = M1.getMem (top + 18446744073709551032#64)) ∧
    (env.next M').toNat ≤ (env.next M1).toNat + 2080

/-- **`read_ood`'s no-abort contract at step 121**, from the transcript in `M1`: no ground challenge waiting, its
    stream `Placed`, `stack_log` from `16` to `30`, the heap holding `2080` bytes. -/
theorem roSealedB {p : Lprog (Op Reg) Reg} {j needR : Nat} (hro : RoWB env p j needR) {top : Word}
    {M1 : MachineState} (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat) (htop : top.toNat ≤ 0xc0000000)
    (hal : top.toNat % 16 = 0) (hT : TranscriptAtT env M1 (tr top)) (hO : OwnedT env M1 (sp top) (tr top))
    (hpO : env.Owned M1 top (M1.getMem (tr top + 328#64)) Layouts.Proof.byteSize)
    (hg : Ground M1 (tr top) false) (hsp : StreamPlaced env M1 (tr top))
    (h16 : 16 ≤ (M1.getMem (top + 18446744073709551032#64)).toNat)
    (h30 : (M1.getMem (top + 18446744073709551032#64)).toNat ≤ 30)
    (hfit : (env.next M1).toNat + 2080 ≤ env.heapEnd.toNat) :
    HoldsT env p j needR (RoPreB top M1) (RoPostB env top M1)
      (Spec.Whir.Transcript.TOut Layouts.ResultVecEE.byteSize) := by
  have hlay := env.layout
  have es : (top + 18446744073709551056#64).toNat = top.toNat - 560 := by tn
  have etr : (tr top).toNat = top.toNat - 1112 := by tn
  have esp : (sp top).toNat = top.toNat - 1264 := by tn
  refine Isa.TContract.mono hro (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' M'' hpre ⟨⟨ha, hf, hst, hP⟩, hc⟩ =>
      ⟨⟨ha, hf, hst, ?_⟩, hc⟩) (fun _ _ _ _ _ _ _ h => h)
  · unfold RoPreB RoPre at hcp
    obtain ⟨⟨e2, e10, e11, rfl⟩, e12⟩ := hcp
    simp only [Layouts.Proof.byteSize] at hpO
    refine ⟨?_, by rw [e11]; exact hg, by rw [e11]; exact hsp, ?_, fun h0 => ?_⟩
    · unfold Whir.ReadOodT.PreT
      rw [e10, e11, e2]
      simp only [Layouts.ResultVecEE.byteSize, Layouts.Transcript.byteSize]
      refine ⟨hT, hO, .inr ⟨by omega, by omega⟩, by rw [es]; omega, ⟨.inr (by omega), by omega⟩,
        .inr (by omega), ?_⟩
      unfold Apart; simp only [Layouts.Proof.byteSize]; rcases hpO.1 with h | h <;> omega
    · unfold Fits Whir.ReadOodB.roBudget; rw [e12]; omega
    · rw [e12] at h0; rw [h0] at h16; exact absurd h16 (by decide)
  · have hcp := hpre.1.2.2.2.2.1
    unfold RoPreB RoPre at hcp
    obtain ⟨⟨e2, e10, e11, rfl⟩, e12⟩ := hcp
    obtain ⟨⟨⟨h1, h2, h3, h4⟩, hg', hlen⟩, hnx⟩ := hP
    unfold Whir.ReadOodT.OkVec at h4
    unfold Whir.ReadOodB.roBudget at hnx
    rw [e12] at hnx hlen
    simp only [e10, e11, e2] at h1 h2 h3 h4 hg' hlen
    unfold RoPostB RoPost
    exact ⟨⟨h1, h2, h3, h4⟩, fun hne => ⟨hg' hne, hlen hne⟩, by omega⟩

/-! ## The budget -/

theorem k2_le : k45 + cS2 ≤ wB := by
  show k45 + cS2 ≤ k45 + cS2 + Bus.BusBalB.bbB + cS3 + cS4 + cS5 + cS6 + cS7 + cS8 + cS9 + cP66
  omega

theorem fitNs2 {a n H : Nat} (h1 : a ≤ n + k45) (h2 : n + wB ≤ H) : a + 565 ≤ H := by
  have h3 := cS2_ok (n := 30) (le_refl _); have h4 := k2_le; omega

theorem fitRo2 {a n H : Nat} (h1 : a ≤ n + (k45 + 565)) (h2 : n + wB ≤ H) : a + 2080 ≤ H := by
  have h3 := cS2_ok (n := 30) (le_refl _); have h4 := k2_le; omega

theorem nxRo2 {a b n : Nat} (h1 : b ≤ a + 2080) (h2 : a ≤ n + (k45 + 565)) : b ≤ n + k2 := by
  have h3 := cS2_ok (n := 30) (le_refl _); show b ≤ n + (k45 + cS2); omega

theorem nx565 {a b c n K : Nat} (h1 : c ≤ b) (h2 : b ≤ a + 565) (h3 : a ≤ n + K) : c ≤ n + (K + 565) := by
  omega

/-! ## The frame's stores -/

/-- The three stores of the `Layout`'s first words at `sp + 0x200` miss a word ending below it or starting at or
    above `sp + 0x218`. -/
theorem st3L {M1 : MachineState} {top a v0 v1 v2 : Word} (hlim : 1264 ≤ top.toNat)
    (ha : a.toNat + 8 ≤ top.toNat - 752 ∨ top.toNat - 728 ≤ a.toNat) :
    (((M1.setMem (top + 18446744073709550864#64) v0).setMem (top + 18446744073709550872#64) v1).setMem
      (top + 18446744073709550880#64) v2).getMem a = M1.getMem a := by
  have e0 : (top + 18446744073709550864#64).toNat = top.toNat - 752 := by tn
  have e8 : (top + 18446744073709550872#64).toNat = top.toNat - 744 := by tn
  have e16 : (top + 18446744073709550880#64).toNat = top.toNat - 736 := by tn
  rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
    MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
    MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]

/-- The three stores keep `NEXT`. -/
theorem st3L_next {M1 : MachineState} {top v0 v1 v2 : Word} (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat) :
    env.next (((M1.setMem (top + 18446744073709550864#64) v0).setMem (top + 18446744073709550872#64) v1).setMem
      (top + 18446744073709550880#64) v2) = env.next M1 := by
  have hlay := env.layout
  have e0 : (top + 18446744073709550864#64).toNat = top.toNat - 752 := by tn
  have e8 : (top + 18446744073709550872#64).toNat = top.toNat - 744 := by tn
  have e16 : (top + 18446744073709550880#64).toNat = top.toNat - 736 := by tn
  rw [Tactic.next_setMem (Tactic.ne_of_toNat (by omega)), Tactic.next_setMem (Tactic.ne_of_toNat (by omega)),
    Tactic.next_setMem (Tactic.ne_of_toNat (by omega))]

/-! ## The parts -/

/-- `S2B`'s cut at pc 194 (`c = k45`) and pc 234 (`c = k45 + 565`): `WalkT.J`, `TB` within `c`, `BcB`, the `Layout`
    at `sp + 0x200` `LayM`. -/
def JB (c : Nat) : Inv := fun env ret top regs m R M =>
  J env ret top regs m R M ∧ TB env top m c M ∧ BcB env top regs M ∧ LayM env M (lay top) fun _ => True

set_option rv_sym.heap true in
/-- `S2B` to step 97: the `Layout` moved, `stack_log`'s check. -/
theorem s2aB (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needM : Nat} (hnM : 1264 + needM ≤ need) (hcp : CpWB env p L.memcpy.idx needM)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (g472 : Goes env p i Q ret top rest regs m 472 X236)
    (g194 : Goes env p i Q ret top rest regs m 194 (JB k45)) : Goes env p i Q ret top rest regs m 170 I85B := by
  intro R M hI
  have hlim : env.stackLimit.toNat + 1264 ≤ top.toNat := by omega
  obtain ⟨⟨⟨hR2, hR8, hB, hpM⟩, h22, hbc, h18a, h18b, h21, h20, h19, -, lm, hLay⟩, hTB, hBc, hLM⟩ := hI
  have hpO : env.Owned M top (regs .x13) Layouts.Proof.byteSize :=
    ⟨by have := hB.1.1.1; rcases hC.pO.1 with h | h <;> omega, hC.pO.2⟩
  have hcp' := cpSealedB hcp (M1 := M) hlim hW.top_le hal hW.nextAddr_ge
  have hRR : R .x2 = top + 18446744073709550352#64 ∧ R .x8 = regs .x10 ∧ R .x22 = regs .x12 ∧
      R .x21 = M.getMem (top + 18446744073709551056#64) ∧ R .x20 = M.getMem (top + 18446744073709551064#64) ∧
      R .x19 = M.getMem (top + 18446744073709551072#64) := ⟨hR2, hR8, h22, h21, h20, h19⟩
  clear hR2 hR8 h22 h21 h20 h19
  have hX := PLift.up (And.intro hLay (And.intro hbc (And.intro hpM (And.intro hTB (And.intro hBc hLM)))))
  clear hLay hbc hpM hTB hBc hLM
  have hlay := env.layout
  have htop := hW.top_le
  have esp : (top + 18446744073709550352#64).toNat = top.toNat - 1264 := by tn
  have hst : env.Static M := hB.1.2.2.1
  have hnx : (env.next M).toNat ≤ env.heapEnd.toNat := hB.1.1.2.1
  have hW' : Windows env (top + 18446744073709550352#64) M := (hW.after hB.1.2.1 hB.1.1.1).callee (by omega)
  have hwS := hC.wS
  have haS := hC.aS
  have hhS := hC.hS
  unfold InWin at hwS
  simp only [Layouts.ResultSummary.byteSize] at hwS
  have hwS' : env.stackLimit.toNat ≤ (regs .x10).toNat ∧ (regs .x10).toNat + 80 ≤ 0xc0000000 := by omega
  clear hwS
  rv_introT hRR
  rv_symT hp stop [194, 472] with [hL, hlim] using [hcp']
  · unfold CpPre; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  all_goals
    obtain ⟨hLay, hbc, hpM, hTB, hBc, hLM⟩ := hX.down
    have hcpB := hret1_16
    unfold CpPostB at hcpB
    obtain ⟨hcpw, hcpn⟩ := hcpB
    obtain ⟨hB1, hA1⟩ := hB.callKeep hpO hret1_14 (fun a ha => by
      have := cpOut (by omega) hal rfl rfl ha; omega) hret1_17 hret1_15 hlim
    obtain ⟨-, -, hr1⟩ := mem_call hB.1 hret1_14 (fun a ha => by
      have := cpOut (by omega) hal rfl rfl ha; omega) hret1_17 hret1_15 hlim
    have e0 : (top + 18446744073709550864#64).toNat = top.toNat - 752 := by tn
    have e8 : (top + 18446744073709550872#64).toNat = top.toNat - 744 := by tn
    have e16 : (top + 18446744073709550880#64).toNat = top.toNat - 736 := by tn
    have esl : (top + 18446744073709551032#64).toNat = top.toNat - 584 := by tn
    have etr : (tr top).toNat = top.toNat - 1112 := by tn
    have hpO1 := hA1.owned_keep hpO
    obtain ⟨b1, a1⟩ := hB1.slot (a := top + 18446744073709550864#64)
      (v := M.getMem (top + 18446744073709551056#64)) hpO1 (by omega) (by omega) (.inl (by omega)) hlim
    obtain ⟨b2, a2⟩ := b1.slot (a := top + 18446744073709550872#64)
      (v := M.getMem (top + 18446744073709551064#64)) (a1.owned_keep hpO1) (by omega) (by omega) (.inl (by omega)) hlim
    obtain ⟨b3, a3⟩ := b2.slot (a := top + 18446744073709550880#64)
      (v := M.getMem (top + 18446744073709551072#64)) (a2.owned_keep (a1.owned_keep hpO1)) (by omega) (by omega)
      (.inl (by omega)) hlim
    have hA := hA1.trans (a1.trans (a2.trans a3))
    unfold CpPost at hcpw
    have hmv := moved (by omega) hal hcpw
    have hLay' := WalkT.LayW.move hLay (.inr ⟨by omega, by omega⟩) (by omega) hmv hA.next
      (fun x hx => hA.below x hx)
    have ksl : (((m1.setMem (top + 18446744073709550864#64) (M.getMem (top + 18446744073709551056#64))).setMem
        (top + 18446744073709550872#64) (M.getMem (top + 18446744073709551064#64))).setMem
        (top + 18446744073709550880#64) (M.getMem (top + 18446744073709551072#64))).getMem
        (top + 18446744073709551032#64) = m1.getMem (top + 18446744073709551032#64) := by
      rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]
  · obtain ⟨l1, n1⟩ := hLay'.set_out (top := top) (r := regs .x10) (v := 18446744073709551615#64) hhS (by omega)
      (by have := b3.1.1.2.1; omega) (by omega)
    obtain ⟨l2, -⟩ := l1.set_out (top := top) (r := regs .x10 + 8#64) (v := 28#64)
      (by rw [toNat_add_ofNat (by omega)]; omega) (by omega) (by rw [n1]; have := b3.1.1.2.1; omega) (by omega)
    exact g472 _ _ ⟨⟨rfl, WalkT.outs2 b3.1 hC hlim⟩, lm, l2⟩
  · have hs := stk_of hc
    rw [← ksl] at hs
    have hk1 : ∀ a : Word, a.toNat + 8 ≤ top.toNat - 752 → top.toNat ≤ a.toNat + 1264 →
        m1.getMem a = M.getMem a := fun a h1 h2 => hr1 a h2 fun ho => by
      have := cpOut (by omega) hal rfl rfl ho; omega
    refine g194 _ _ ⟨⟨⟨rfl, rfl, b3, WalkT.OpeningsT.keep hpM hpO hA⟩, rfl, hbc.keep hA, h18a, h18b,
      ⟨lm, hLay'⟩, hs⟩, tb_mk hTB.2.1 hA hB.2.2.2 hpO ?_ ?_ ?_, bcB_keep hbc hBc hA,
      layM_move hLM hA hbc hLay.2.2.2.2.2.2.1 fun o h1 h2 => ?_⟩
    · rw [st3L (by omega) (.inl (by rw [toNat_add_ofNat (by omega)]; omega)), hk1 _
        (by rw [toNat_add_ofNat (by omega)]; omega) (by rw [toNat_add_ofNat (by omega)]; omega)]
    · show _ = 0#64
      rw [st3L (by omega) (.inl (by omega)), hk1 _ (by omega) (by omega)]
      exact hTB.1
    · rw [st3L_next hlim]; have := hTB.2.2; omega
    · exact hmv (BitVec.ofNat 64 o) (by rw [BitVec.toNat_ofNat]; omega) (by rw [BitVec.toNat_ofNat]; omega)


set_option rv_sym.heap true in
/-- `S2B` from step 97 to step 117: `next_scalars(2)`, the length checks (never failing: two elements),
    `from_halves`. -/
theorem s2bB (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needN needF : Nat} (hnN : 1264 + needN ≤ need) (hnF : 1264 + needF ≤ need)
    (hns : NsWE2 env p L.nextScalars.idx needN) (hfh : FhWB env p L.fromHalves.idx needF)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hCB : CtxB env top regs m) (g472 : Goes env p i Q ret top rest regs m 472 X236)
    (g234 : Goes env p i Q ret top rest regs m 234 (JB (k45 + 565))) :
    Goes env p i Q ret top rest regs m 194 (JB k45) := by
  intro R M hI
  have hlim : env.stackLimit.toNat + 1264 ≤ top.toNat := by omega
  obtain ⟨⟨⟨hR2, hR8, hB, hpM⟩, h22, hbc, h18a, h18b, hLS⟩, hTB, hBc, hLM⟩ := hI
  have hpO : env.Owned M top (regs .x13) Layouts.Proof.byteSize :=
    ⟨by have := hB.1.1.1; rcases hC.pO.1 with h | h <;> omega, hC.pO.2⟩
  have hns' := nsSealedB2 hns (M1 := M) hlim hW.top_le hal hB.2.1 hB.2.2.1 (by rw [hB.2.2.2]; exact hpO) hTB.1
    hTB.2.1 (fitNs2 hTB.2.2 hCB.fit)
  have hfh' := fhSealedB hfh hlim hW.top_le hal
  have hRR : R .x2 = top + 18446744073709550352#64 ∧ R .x8 = regs .x10 ∧ R .x22 = regs .x12 := ⟨hR2, hR8, h22⟩
  clear hR2 hR8 h22
  have hX := PLift.up (And.intro hLS (And.intro hbc (And.intro hpM (And.intro hTB (And.intro hBc hLM)))))
  clear hLS hbc hpM hTB hBc hLM hCB
  have hlay := env.layout
  have htop := hW.top_le
  have esp : (top + 18446744073709550352#64).toNat = top.toNat - 1264 := by tn
  have hst : env.Static M := hB.1.2.2.1
  have hnx : (env.next M).toNat ≤ env.heapEnd.toNat := hB.1.1.2.1
  have hW' : Windows env (top + 18446744073709550352#64) M := (hW.after hB.1.2.1 hB.1.1.1).callee (by omega)
  have hwS := hC.wS
  have haS := hC.aS
  have hhS := hC.hS
  unfold InWin at hwS
  simp only [Layouts.ResultSummary.byteSize] at hwS
  have hwS' : env.stackLimit.toNat ≤ (regs .x10).toNat ∧ (regs .x10).toNat + 80 ≤ 0xc0000000 := by omega
  clear hwS
  rv_introT hRR
  rv_symT hp stop [234, 472] with [hL, hlim] using [hns', hfh']
  · unfold NsPreB2 NsPre; exact ⟨⟨rfl, rfl, rfl, rfl⟩, rfl⟩
  all_goals
    obtain ⟨hLS, hbc, hpM, hTB, hBc, hLM⟩ := hX.down
    have hpost := hret1_16
    unfold NsPostB2 at hpost
    obtain ⟨hpost, hg1, hlen1, hnx1'⟩ := hpost
    unfold NsPost at hpost
    obtain ⟨hT, hO, h328, hV⟩ := hpost
    obtain ⟨hB1, hA1⟩ := WalkT.BaseM.call hB hret1_14 (fun a ha => by
      have := WalkT.nsOut (by omega) rfl rfl ha; omega) hret1_17 hret1_15 hlim hT hO h328
    obtain ⟨-, -, hr1⟩ := mem_call hB.1 hret1_14 (fun a ha => by
      have := WalkT.nsOut (by omega) rfl rfl ha; omega) hret1_17 hret1_15 hlim
    have hLS1 := hLS.keep hA1 (by omega) fun b h1 h2 => hr1 b (by omega) fun ho => by
      rcases tOut (by decide) (by omega) rfl rfl ho with h | h <;> omega
    have hnx1 : (env.next m1).toNat ≤ env.heapEnd.toNat := hB1.1.1.2.1
    have e0 : (top + 18446744073709550864#64).toNat = top.toNat - 752 := by tn
    have etr : (tr top).toNat = top.toNat - 1112 := by tn
    have hsl : slot top + 16#64 = top + 18446744073709551072#64 := by rw [BitVec.add_assoc]; rfl
  · obtain ⟨lm, hl⟩ := hLS1.1
    exact g472 _ _ ⟨⟨rfl, outs3 hB1.1 hC hlim⟩, lm, hl.out3 hhS hwS'.2 (by omega) hnx1 (by omega)⟩
  · exfalso; have h2 := hlen1 hc_1; rw [hsl, hc] at h2; exact absurd h2 (by decide)
  · exfalso; have h2 := hlen1 hc_1; rw [hsl, hc] at h2; exact absurd h2 (by decide)
  iterate 8
    first
      | exact (ld_goals hV hnx1 hW hc_1 hc_2 hc).1
      | exact (ld_goals hV hnx1 hW hc_1 hc_2 hc).2.1
      | exact (ld_goals hV hnx1 hW hc_1 hc_2 hc).2.2.1
      | exact (ld_goals hV hnx1 hW hc_1 hc_2 hc).2.2.2.1
      | exact (ld_goals hV hnx1 hW hc_1 hc_2 hc).2.2.2.2.1
      | exact (ld_goals hV hnx1 hW hc_1 hc_2 hc).2.2.2.2.2.1
      | exact (ld_goals hV hnx1 hW hc_1 hc_2 hc).2.2.2.2.2.2.1
      | exact (ld_goals hV hnx1 hW hc_1 hc_2 hc).2.2.2.2.2.2.2
  · unfold FhPre; exact ⟨rfl, rfl⟩
  · have hpO1 := hA1.owned_keep hpO
    obtain ⟨hB4, hA4⟩ := hB1.callKeep hpO1 hret4_14 (fun a ha => by have := fhOut (by omega) hal rfl ha; omega)
      hret4_17 hret4_15 hlim
    obtain ⟨-, -, hr4⟩ := mem_call hB1.1 hret4_14 (fun a ha => by have := fhOut (by omega) hal rfl ha; omega)
      hret4_17 hret4_15 hlim
    have hLS4 := hLS1.keep hA4 (by omega) fun b h1 h2 => hr4 b (by omega) fun ho => by
      have := fhOut (by omega) hal rfl ho; omega
    have hA := hA1.trans hA4
    have hn4 := hret4_16
    unfold FhPostB at hn4
    have k4 : ∀ a : Word, top.toNat ≤ a.toNat + 752 → a.toNat + 568 ≤ top.toNat → m4.getMem a = M.getMem a :=
      fun a h1 h2 =>
      (hr4 a (by omega) fun ho => by have := fhOut (by omega) hal rfl ho; omega).trans
        (hr1 a (by omega) fun ho => by rcases tOut (by decide) (by omega) rfl rfl ho with h | h <;> omega)
    have e328 : (tr top + 328#64).toNat = top.toNat - 784 := by rw [toNat_add_ofNat (by omega), etr]; omega
    refine g234 _ _ ⟨⟨⟨rfl, rfl, hB4, WalkT.OpeningsT.keep hpM hpO hA⟩, rfl, hbc.keep hA, h18a, h18b, hLS4⟩,
      tb_mk hTB.2.1 hA hB.2.2.2 hpO ?_ ?_ ?_, bcB_keep hbc hBc hA,
      layM_move hLM hA hbc hLS.1.choose_spec.2.2.2.2.2.2.1 fun o h1 h2 => ?_⟩
    · rw [hr4 (tr top + 328#64) (by omega) fun ho => by have := fhOut (by omega) hal rfl ho; omega]; exact h328
    · show _ = 0#64
      rw [hr4 (tr top) (by omega) fun ho => by have := fhOut (by omega) hal rfl ho; omega]; exact hg1
    · exact nx565 hn4 hnx1' hTB.2.2
    · have e0' : (lay top).toNat = top.toNat - 752 := e0
      have e : (lay top + BitVec.ofNat 64 o).toNat = top.toNat - 752 + o := by
        rw [toNat_add_ofNat (by omega), e0']
      exact k4 _ (by omega) (by omega)


theorem lay168 (top : Word) : lay top + BitVec.ofNat 64 Layouts.Layout.stack_log = top + 18446744073709551032#64 := by
  rw [BitVec.add_assoc]; rfl

set_option rv_sym.heap true in
/-- `S2B` from step 117: `read_ood` with `vars` the `stack_log` word, its tag; unless `Err`, the point `stack_log`
    long. -/
theorem s2cB (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needR : Nat} (hnR : 1264 + needR ≤ need) (hro : RoWB env p L.readOod.idx needR)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hCB : CtxB env top regs m) (g472 : Goes env p i Q ret top rest regs m 472 X236)
    (g258 : Goes env p i Q ret top rest regs m 258 I129B) :
    Goes env p i Q ret top rest regs m 234 (JB (k45 + 565)) := by
  intro R M hI
  have hlim : env.stackLimit.toNat + 1264 ≤ top.toNat := by omega
  obtain ⟨⟨⟨hR2, hR8, hB, hpM⟩, h22, hbc, h18a, h18b, hLS⟩, hTB, hBc, hLM⟩ := hI
  have hpO : env.Owned M top (regs .x13) Layouts.Proof.byteSize :=
    ⟨by have := hB.1.1.1; rcases hC.pO.1 with h | h <;> omega, hC.pO.2⟩
  have hro' := roSealedB hro (M1 := M) hlim hW.top_le hal hB.2.1 hB.2.2.1 (by rw [hB.2.2.2]; exact hpO) hTB.1
    hTB.2.1 hLS.2.1 hLS.2.2 (fitRo2 hTB.2.2 hCB.fit)
  have hRR : R .x2 = top + 18446744073709550352#64 ∧ R .x8 = regs .x10 ∧ R .x22 = regs .x12 := ⟨hR2, hR8, h22⟩
  clear hR2 hR8 h22
  have hX := PLift.up (And.intro hLS (And.intro hbc (And.intro hpM (And.intro hTB (And.intro hBc hLM)))))
  clear hLS hbc hpM hTB hBc hLM hCB
  have hlay := env.layout
  have htop := hW.top_le
  have esp : (top + 18446744073709550352#64).toNat = top.toNat - 1264 := by tn
  have hst : env.Static M := hB.1.2.2.1
  have hnx : (env.next M).toNat ≤ env.heapEnd.toNat := hB.1.1.2.1
  have hW' : Windows env (top + 18446744073709550352#64) M := (hW.after hB.1.2.1 hB.1.1.1).callee (by omega)
  have hwS := hC.wS
  have haS := hC.aS
  have hhS := hC.hS
  unfold InWin at hwS
  simp only [Layouts.ResultSummary.byteSize] at hwS
  have hwS' : env.stackLimit.toNat ≤ (regs .x10).toNat ∧ (regs .x10).toNat + 80 ≤ 0xc0000000 := by omega
  clear hwS
  rv_introT hRR
  rv_symT hp stop [258, 472] with [hL, hlim] using [hro']
  · unfold RoPreB RoPre; exact ⟨⟨rfl, rfl, rfl, rfl⟩, rfl⟩
  all_goals
    obtain ⟨hLS, hbc, hpM, hTB, hBc, hLM⟩ := hX.down
    have hpost := hret1_16
    unfold RoPostB at hpost
    obtain ⟨hpost, hok1, hnx1'⟩ := hpost
    unfold RoPost at hpost
    obtain ⟨hT, hO, h328, hV⟩ := hpost
    obtain ⟨hB1, hA1⟩ := WalkT.BaseM.call hB hret1_14 (fun a ha => by
      have := WalkT.roOut (by omega) rfl rfl ha; omega) hret1_17 hret1_15 hlim hT hO h328
    obtain ⟨-, -, hr1⟩ := mem_call hB.1 hret1_14 (fun a ha => by
      have := WalkT.roOut (by omega) rfl rfl ha; omega) hret1_17 hret1_15 hlim
    have k1 : ∀ a : Word, top.toNat ≤ a.toNat + 752 → a.toNat + 568 ≤ top.toNat → m1.getMem a = M.getMem a :=
      fun a h1 h2 => hr1 a (by omega) fun ho => by
        rcases tOut (by decide) (by omega) rfl rfl ho with h | h <;> omega
    have hLS1 := hLS.keep hA1 (by omega) fun b h1 h2 => hr1 b (by omega) fun ho => by
      rcases tOut (by decide) (by omega) rfl rfl ho with h | h <;> omega
    have hnx1 : (env.next m1).toNat ≤ env.heapEnd.toNat := hB1.1.1.2.1
    have e0 : (top + 18446744073709550864#64).toNat = top.toNat - 752 := by tn
  · obtain ⟨lm, hl⟩ := hLS1.1
    exact g472 _ _ ⟨⟨rfl, outs3 hB1.1 hC hlim⟩, lm, hl.out3 hhS hwS'.2 (by omega) hnx1 (by omega)⟩
  · have hv := Bus.GkrT.vecOk_of (hV hc)
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hv
    obtain ⟨hg1, hlen⟩ := hok1 hc
    have e0' : (lay top).toNat = top.toNat - 752 := e0
    have hLM1 := layM_move hLM hA1 hbc hLS.1.choose_spec.2.2.2.2.2.2.1 fun o h1 h2 => by
      have e : (lay top + BitVec.ofNat 64 o).toNat = top.toNat - 752 + o := by
        rw [toNat_add_ofNat (by omega), e0']
      exact k1 _ (by omega) (by omega)
    have esl : (top + 18446744073709551032#64).toNat = top.toNat - 584 := by tn
    have kst := k1 (top + 18446744073709551032#64) (by omega) (by omega)
    refine g258 _ _ ⟨⟨⟨rfl, rfl, hB1, WalkT.OpeningsT.keep hpM hpO hA1⟩, rfl, h18a, h18b, hLS1, hbc.keep hA1,
      hv⟩, tb_mk hTB.2.1 hA1 hB.2.2.2 hpO h328 hg1 (nxRo2 hnx1' hTB.2.2), bcB_keep hbc hBc hA1,
      layM_imp hLM1 fun l bc hBL hI _ => ?_⟩
    have hs := hBL.stackLog
    rw [lay168, kst, ← hlen] at hs
    show (m1.getMem (top + 18446744073709551072#64)).toNat = l.stackLog
    have e72 : vecLen m1 (slot top) = m1.getMem (top + 18446744073709551072#64) := by
      rw [Runtime.VecHdrT.vecLen_eq, BitVec.add_assoc]; rfl
    rw [← e72, hs, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_trans hI.ok.stackLog.2 (by decide))]

/-- **`S2B`**: the `Layout` moved, `stack_log`'s check, the root, `read_ood`, with no abort. -/
theorem s2B (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needM needN needF needR : Nat} (hnM : 1264 + needM ≤ need) (hnN : 1264 + needN ≤ need)
    (hnF : 1264 + needF ≤ need) (hnR : 1264 + needR ≤ need) (hcp : CpWB env p L.memcpy.idx needM)
    (hns : NsWE2 env p L.nextScalars.idx needN) (hfh : FhWB env p L.fromHalves.idx needF)
    (hro : RoWB env p L.readOod.idx needR) : S2B env p i need := by
  intro Q ret top rest regs m hstk h16 hW h2 hC hCB houts
  have g258 : Goes env p i Q ret top rest regs m 258 I129B := houts (258, I129B) (by simp)
  have g472 : Goes env p i Q ret top rest regs m 472 X236 := houts (472, X236) (by simp)
  exact s2aB p i L hp hL hnM hcp hstk h16 hW hC g472
    (s2bB p i L hp hL hnN hnF hns hfh hstk h16 hW hC hCB g472
      (s2cB p i L hp hL hnR hro hstk h16 hW hC hCB g472 g258))

end Rv64mc.Proof.WalkB

/-- info: 'Rv64mc.Proof.WalkB.s2B' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.WalkB.s2B
