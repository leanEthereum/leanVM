/-
  Rv64mc.Proof.WalkB.S3

  `walk`'s part `S3B` (template labels 138 to 251) with no abort accepted: from `I138B`, `verify_bus_balance`'s
  result's words stored into the frame, `n_constraints` summed over the `Layout`'s six tables, `grinding_bits`,
  `grind_check` (`Err` into the result, `X192`), `xi` by `Sponge::sample`, `powers(xi, n_constraints + 3)`, to
  `I252B`. The three runs of `WalkT.S3` (`s3a`, `s3loop`, `s3c`) again, each callee through its no-abort contract
  (the `Table` theorems' statements: `BoolB1e.nConstraintsW`, `BoolB3b.grindingBitsW`, `BoolB1c.grindCheckW`,
  `BoolB1c.sampleW`, `BoolB1b3.powersW`), carrying besides `WalkT`'s invariants `XB3`: the stream `Placed` and the
  `Layout` a Model layout whose `stack_log` the out-of-domain point's length word is, whose shape the claims fit, the
  bus point's length word its push depth and the forms `FormsQ`, all read from the frame words the stores wrote.

  The tables' opcodes are `0` to `5` (`TabOps`: the `Layout`'s tables are `tablesRust`), so `n_constraints`' no-abort
  precondition holds and the loop sums `Model.nConstraintsRust` (`ncPart`). `grind_check` needs no ground challenge
  waiting, which the stores and the two calls before it keep; `sample` leaves none whatever the grind left. `powers`
  is charged `16 (n_constraints + 3) + 7` bytes (`cS3_ok`). Every call writes at most words of the frame apart from
  `XB3`'s (`FrameW`), so `XB3.keep` carries it as `WalkT.M3.keep` carries `M3`.

  ## Main definitions

  * `ncPart`, `TabOps`, `XB3`, `C3B`, `L170B`, `TabIB`, `GcPreB`, `GcPostB`, `SaPostB`, `PwPreB`, `PwPostB`

  ## Main results

  * `XB3.keep`, `xb3_intro`, `tabOps_of`, `TabOps.keep`, `stores_next`, `gcSealedB`, `saSealedB`, `pwSealedB`,
    `s3aB`, `ncPart_six`, `s3loopB`, `s3cB`, `s3B`
-/

import Rv64mc.Proof.WalkB.Defs
import Rv64mc.Proof.WalkT.S3
import Rv64mc.Proof.Layout.BuildLayoutF.TailOkLay
import Rv64mc.Proof.Layout.AddScaledVals
import Rv64mc.Proof.Layout.TableB
import Rv64mc.Proof.Transcript.GrindCheckB
import Rv64mc.Proof.Transcript.SampleB
import Rv64mc.Proof.Field.PowersB

namespace Rv64mc.Proof.WalkB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Spec.Transcript
open Rv64mc.Proof.WalkT (Inv Goes Ctx sp tr BaseM LayS Agree M3 FrameW stores I138 I252 X192)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT BufT)
open Rv64mc.Proof.Runtime.WinB (Placed)
open Rv64mc.Proof.Transcript.TranscriptOkB (Ground StreamPlaced)
open Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript.MerkleT (OpeningsT)
open Rv64mc.Proof.Bus.GkrT (VecOk VecOk.mono)
open Rv64mc.Proof.Runtime.ExtendDesugaredB (ClaimOk nOf)
open Rv64mc.Proof.Bus.OnStackBL (plAt)
open Rv64mc.Spec.Layout.BuildLayout (BuiltLayoutAt)
open Rv64mc.Proof.Layout.LayoutOkB (LayoutOkI)
open Rv64mc.Gen.Verifier.Walk (Link tmpl)

variable {env : Env}

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

set_option hygiene false in
/-- A word read through the stores of steps 138 to 161. -/
local macro "rd" : tactic => `(tactic| simp (disch := decide) only [stores, List.zip_cons_cons, List.zip_nil_left,
  Transcript.getMem_setMem_off, MachineState.getMem_setMem_eq])

/-! ## The `Layout` and the column claims kept (as `WalkB.S6`'s) -/

/-- The word at `e + j` of an object of `n` bytes `Live` in `M`, kept by a memory with `M`'s heap. -/
private theorem live_word {M X : MachineState} {e : Word} {n j : Nat} (hK : HeapKept env M X)
    (hl : env.Live M e n) (hj : j + 8 ≤ n) : X.getMem (e + BitVec.ofNat 64 j) = M.getMem (e + BitVec.ofNat 64 j) := by
  unfold Env.Live at hl
  have := (env.next M).isLt
  exact hK.2 _ (by rw [toNat_add_ofNat (by omega)]; omega)

/-- The `n` bytes at `a + o` of a `Layout` whose `192` bytes are kept. -/
private theorem lay_keeps {M X : MachineState} {a : Word} (ha : a.toNat + 192 < 2 ^ 64) (hk : Keeps M X a 192)
    {o n : Nat} (hon : o + n ≤ 192) : Keeps M X (a + BitVec.ofNat 64 o) n :=
  hk.mono (by rw [toNat_add_ofNat (by omega)]; omega) (by rw [toNat_add_ofNat (by omega)]; omega)

/-- The word at `a + o` of a `Layout` whose `192` bytes are kept. -/
private theorem lay_word {M X : MachineState} {a : Word} (ha : a.toNat + 192 < 2 ^ 64) (hk : Keeps M X a 192)
    {o : Nat} (ho : o + 8 ≤ 192) : X.getMem (a + BitVec.ofNat 64 o) = M.getMem (a + BitVec.ofNat 64 o) :=
  hk _ ⟨by rw [toNat_add_ofNat (by omega)]; omega, by rw [toNat_add_ofNat (by omega)]; omega⟩

/-- A `Vec<Form>` kept by a memory with the heap's words, `NEXT` no lower, its header `Live`. -/
private theorem formsAt_keepH {M X : MachineState} {a : Word} {fs : List LeanVM.Protocol.Verifier.Form}
    (hK : HeapKept env M X) (h : Spec.Bus.FormsAt env M a fs) (ha : env.Live M a Layouts.Vec.byteSize) :
    Spec.Bus.FormsAt env X a fs := by
  refine LiveVecAt.keep hK h ha fun ptr hl he k hk' => ?_
  have hle := ArrayAt.live_elem hl hk'
  exact Layout.AddScaledVals.formIn_mono (Layout.FormInKeep.formIn_keep (he k hk')
    (fun j hj => live_word hK hle (by simp only [Layouts.Form.byteSize]; omega)) fun b _ hb => hK.2 b hb) hK.1

/-- A `Table` kept. -/
private theorem tableAt_keep {M X : MachineState} {e : Word} {t : Model.TableRust} (hK : HeapKept env M X)
    (h : Spec.Bus.TableAt env M e t) (hl : env.Live M e Layouts.Table.byteSize) : Spec.Bus.TableAt env X e t :=
  ⟨(live_word hK hl (by decide)).trans h.1, h.2.1,
    LiveVecAt.keep hK h.2.2 (live_sub hl (by decide)) fun _ hl' he => keepEList hK he hl'⟩

/-- A `BusBlock` kept. -/
private theorem busBlockAt_keep {M X : MachineState} {e : Word} {b : LeanVM.Protocol.Verifier.BusBlock}
    (hK : HeapKept env M X) (h : Spec.Bus.BusBlockAt env M e b) (hl : env.Live M e Layouts.BusBlock.byteSize) :
    Spec.Bus.BusBlockAt env X e b := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  exact ⟨formsAt_keepH hK h1 (live_sub hl (by decide)), (live_word hK hl (by decide)).trans h2, h3,
    (live_word hK hl (by decide)).trans h4, h5, (live_word hK hl (by decide)).trans h6, h7⟩

/-- An `Option<Placement>` kept. -/
private theorem optPl_keep {M X : MachineState} {e : Word} {o : Option Model.PlacementRust} (hK : HeapKept env M X)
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

/-- A Model `Layout` kept by a memory with the heap's words below `NEXT`, `NEXT` no lower, the `Layout`'s `192` bytes
    and its bytecode's `64`-byte header. -/
private theorem builtLayoutAt_keep {M X : MachineState} {a : Word} {l : Model.LayoutRust} {bc : Model.BytecodeRust}
    (h : BuiltLayoutAt env M a l bc) (hK : HeapKept env M X) (ha : a.toNat + 192 < 2 ^ 64)
    (hk : Keeps M X a 192)
    (hb8 : (M.getMem (a + BitVec.ofNat 64 Layouts.Layout.bytecode)).toNat % 8 = 0)
    (hb64 : (M.getMem (a + BitVec.ofNat 64 Layouts.Layout.bytecode)).toNat + 64 < 2 ^ 64)
    (hbk : Keeps M X (M.getMem (a + BitVec.ofNat 64 Layouts.Layout.bytecode)) 64) :
    BuiltLayoutAt env X a l bc := by
  obtain ⟨⟨lm, lmlt, lb, lblt, tb, pu, pl, co, bcd⟩, plc, sl, hts, ks, kd⟩ := h
  have hdr : ∀ {o : Nat}, o + 24 ≤ 192 → (a + BitVec.ofNat 64 o).toNat + Layouts.Vec.byteSize < 2 ^ 64 :=
    fun ho => by rw [toNat_add_ofNat (by omega)]; simp only [Layouts.Vec.byteSize]; omega
  have blocks : ∀ {o : Nat} {bs : List LeanVM.Protocol.Verifier.BusBlock}, o + 24 ≤ 192 →
      Spec.Bus.BlocksAt env M (a + BitVec.ofNat 64 o) bs → Spec.Bus.BlocksAt env X (a + BitVec.ofNat 64 o) bs :=
    fun ho hb => LiveVecAt.keep' hK hb (hdr ho)
      (lay_keeps ha hk ho) fun _ hl hA k hk' => busBlockAt_keep hK (hA k hk') (ArrayAt.live_elem hl hk')
  refine ⟨⟨(lay_word ha hk (by decide)).trans lm, lmlt, (lay_word ha hk (by decide)).trans lb, lblt, ?_,
    blocks (by decide) pu, blocks (by decide) pl, blocks (by decide) co, ?_⟩, ?_,
    (lay_word ha hk (by decide)).trans sl, ?_, (lay_word ha hk (by decide)).trans ks,
    (lay_word ha hk (by decide)).trans kd⟩
  · exact LiveVecAt.keep' hK tb (hdr (by decide))
      (lay_keeps ha hk (by decide)) fun _ hl hA k hk' => tableAt_keep hK (hA k hk') (ArrayAt.live_elem hl hk')
  · rw [lay_word ha hk (by decide)]
    exact Layout.BuildLayoutF.bytecodeAt_keep bcd hb8 hb64 hK.1 fun x hx => hx.elim (hK.2 x) (hbk x)
  · exact LiveVecAt.keep' hK plc (hdr (by decide))
      (lay_keeps ha hk (by decide)) fun _ hl hA k hk' => optPl_keep hK (hA k hk') (ArrayAt.live_elem hl hk')
  · exact LiveVecAt.keep' hK hts (hdr (by decide))
      (lay_keeps ha hk (by decide)) fun _ hl hw => keepWords hK hw (by rw [List.length_map]; exact hl)

/-- **`LayM` kept** by a memory with the heap's words below `NEXT`, `NEXT` no lower, the `Layout`'s `192` bytes at
    `sp + 0x200` and every word at or above `top`, the `Layout`'s bytecode the argument's: the property moves along
    with both memories' `BuiltLayoutAt`. -/
private theorem layM_keepA {top : Word} {regs : Reg → Word} {m M X : MachineState} {P Q : Model.LayoutRust → Prop}
    (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat) (hC : Ctx env top regs m)
    (hbc : M.getMem (lay top + 144#64) = regs .x11) (hnm : (env.next m).toNat ≤ (env.next M).toNat)
    (hK : HeapKept env M X) (hk : Keeps M X (lay top) 192)
    (ht : ∀ b : Word, top.toNat ≤ b.toNat → X.getMem b = M.getMem b) (h : LayM env M (lay top) P)
    (hPQ : ∀ l bc, BuiltLayoutAt env M (lay top) l bc → BuiltLayoutAt env X (lay top) l bc → LayoutOkI l →
      P l → Q l) : LayM env X (lay top) Q := by
  have ea : (lay top).toNat = top.toNat - 752 := by tn
  obtain ⟨l, bc, hB, hOk, hR, hP⟩ := h
  have hb := hC.bc
  have hbo := hb.2.2.1.2
  simp only [Layouts.Bytecode.byteSize] at hbo
  have hB' : BuiltLayoutAt env X (lay top) l bc := by
    refine builtLayoutAt_keep hB hK (by rw [ea]; omega) hk ?_ ?_ ?_
    · show (M.getMem (lay top + 144#64)).toNat % 8 = 0
      rw [hbc]; exact hb.2.1
    · show (M.getMem (lay top + 144#64)).toNat + 64 < 2 ^ 64
      rw [hbc]; exact hbo
    · show Keeps M X (M.getMem (lay top + 144#64)) 64
      rw [hbc]
      intro b hb'
      unfold InRange at hb'
      have ho := hb.2.2.1.1
      simp only [Layouts.Bytecode.byteSize] at ho
      rcases ho with h1 | h1
      · exact hK.2 b (by omega)
      · exact ht b (by omega)
  exact ⟨l, bc, hB', hOk, hR, hPQ l bc hB hB' hOk hP⟩

/-- **A claim fitting the `Layout` at `l`, kept** by a memory keeping the claim's two words, the `Layout`'s three
    words and the placement's two. -/
private theorem claimOk_keep {c l : Word} {M X : MachineState} (h : ClaimOk c l M)
    (h16 : X.getMem (c + 16#64) = M.getMem (c + 16#64)) (h24 : X.getMem (c + 24#64) = M.getMem (c + 24#64))
    (h104 : X.getMem (l + 104#64) = M.getMem (l + 104#64)) (h112 : X.getMem (l + 112#64) = M.getMem (l + 112#64))
    (h168 : X.getMem (l + 168#64) = M.getMem (l + 168#64))
    (hp0 : X.getMem (plAt c l M) = M.getMem (plAt c l M))
    (hp8 : X.getMem (plAt c l M + 8#64) = M.getMem (plAt c l M + 8#64)) : ClaimOk c l X := by
  have ep : plAt c l X = plAt c l M := by unfold plAt; rw [h104, h24]
  have en : nOf l X = nOf l M := by unfold nOf; rw [h168]
  unfold ClaimOk at h ⊢
  rw [ep, en, h16, h24, h112, hp0, hp8]
  exact h

/-- **A claim's placement lies below `NEXT`**: its column is below the `Layout`'s placements' count. -/
private theorem plAt_lt {c la : Word} {M : MachineState} {l : Model.LayoutRust} {bc : Model.BytecodeRust}
    (hB : BuiltLayoutAt env M la l bc) (hc : M.getMem (c + 24#64) < M.getMem (la + 112#64)) :
    (plAt c la M).toNat + 16 ≤ (env.next M).toNat := by
  obtain ⟨ptr, cap, hV, hL⟩ := hB.placements
  have e104 : M.getMem (la + 104#64) = ptr := by
    have := hV.ptr_eq
    rw [Runtime.VecHdrT.vecPtr_eq, BitVec.add_assoc] at this
    exact this
  have e112 : M.getMem (la + 112#64) = BitVec.ofNat 64 l.placements.length := by
    have := hV.len_eq
    rw [Runtime.VecHdrT.vecLen_eq, BitVec.add_assoc] at this
    exact this
  have hlt := hV.len_le
  have hcap := hV.cap_lt
  unfold Env.Live at hL
  simp only [Layouts.OptionPlacement.byteSize] at hL
  have hN := (env.next M).isLt
  rw [e112] at hc
  have hi := BitVec.lt_def.1 hc
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hi
  unfold plAt
  rw [e104]
  generalize M.getMem (c + 24#64) = x at hi ⊢
  have e4 : (x <<< 4).toNat = x.toNat * 16 := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
  have e3 : (x <<< 3).toNat = x.toNat * 8 := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
  have es : (x <<< 4 + x <<< 3).toNat = x.toNat * 24 := by
    rw [BitVec.toNat_add, e4, e3, Nat.mod_eq_of_lt (by omega)]; omega
  rw [BitVec.toNat_add, es, Nat.mod_eq_of_lt (by omega)]
  have : x.toNat * 24 + 24 ≤ 24 * l.placements.length := by omega
  omega

/-- **The column claims fitting the `Layout` at `la`, kept** by a memory with the heap's words below `NEXT` and the
    `Layout`'s `192` bytes, each claim below `NEXT`. -/
private theorem claimsFit_keep {q la : Word} {n K : Nat} {M X : MachineState} {l : Model.LayoutRust}
    {bc : Model.BytecodeRust} (h : ClaimsFit q la n K M) (hB : BuiltLayoutAt env M la l bc) (hK : HeapKept env M X)
    (ha : la.toNat + 192 < 2 ^ 64) (hk : Keeps M X la 192)
    (hq : ∀ j, j < n → (q + BitVec.ofNat 64 (48 * j)).toNat + 48 ≤ (env.next M).toNat) :
    ClaimsFit q la n K X := by
  refine ⟨h.1, fun j hj => ?_⟩
  have hc := h.2 j hj
  have hqj := hq j hj
  have hN := (env.next M).isLt
  have hpl := plAt_lt hB hc.1
  generalize q + BitVec.ofNat 64 (48 * j) = c at hc hqj hpl
  have w : ∀ o : Nat, o + 8 ≤ 48 → X.getMem (c + BitVec.ofNat 64 o) = M.getMem (c + BitVec.ofNat 64 o) :=
    fun o ho => hK.2 _ (by rw [toNat_add_ofNat (by omega)]; omega)
  refine claimOk_keep hc (w 16 (by decide)) (w 24 (by decide)) (lay_word ha hk (o := 104) (by decide))
    (lay_word ha hk (o := 112) (by decide)) (lay_word ha hk (o := 168) (by decide)) (hK.2 _ (by omega)) ?_
  exact hK.2 _ (by rw [toNat_add_ofNat (by omega)]; omega)

/-- The claims of a `ClaimsV` vector lie below `NEXT`. -/
private theorem claims_below {c q l : Word} {M : MachineState} (h : WalkT.ClaimsV env M c q l) :
    ∀ j, j < l.toNat → (q + BitVec.ofNat 64 (48 * j)).toNat + 48 ≤ (env.next M).toNat := fun j hj => by
  obtain ⟨hb, hl, -, -⟩ := h
  rcases hb with h0 | ⟨-, hL, -⟩
  · omega
  · unfold Env.Live at hL
    have : 48 * j + 48 ≤ c.toNat * 48 := by
      rw [Nat.mul_comm c.toNat 48, ← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
    have := (env.next M).isLt
    rw [toNat_add_ofNat (by omega)]
    omega


/-! ## What `S3B` carries -/

/-- `n_constraints` of the first `j` tables' opcodes `0` to `j - 1`. -/
def ncPart : Nat → Nat
  | 0 => 0
  | j + 1 => Model.nConstraintsRust.getD j 0 + ncPart j

/-- **The tables' opcodes** at `P`: the six tables below `NEXT`, the `j`-th's opcode `j`. -/
def TabOps (env : Env) (P : Word) (M : MachineState) : Prop :=
  P.toNat + 480 ≤ (env.next M).toNat ∧
    ∀ j, j < 6 → M.getMem (P + BitVec.ofNat 64 (72 + 80 * j)) = BitVec.ofNat 64 j

/-- **`S3B`'s frame facts from step 163 on**: the stream `Placed`; the `Layout` a Model layout, the out-of-domain
    point's length (`sp + 0x60`) its `stack_log`, the claims (`sp + 0x90`, `sp + 0x70`) fitting it, at most four,
    the bus point's length (`sp + 0x88`) its push depth, the forms (`sp + 0x78`, `sp + 0x80`) `FormsQ`. -/
def XB3 (env : Env) (top : Word) (M : MachineState) : Prop :=
  StreamPlaced env M (tr top) ∧ LayM env M (lay top) fun l => OodW top M l ∧
    ClaimsFit (M.getMem (top + 18446744073709550496#64)) (lay top)
      (M.getMem (top + 18446744073709550464#64)).toNat 4 M ∧
    (M.getMem (top + 18446744073709550488#64)).toNat = pDepth l ∧
    FormsQ env M (M.getMem (top + 18446744073709550472#64)) (M.getMem (top + 18446744073709550480#64)).toNat

private theorem ofNat_add' (a b : Nat) : BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) :=
  BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod_mod, Nat.mod_add_mod])

/-- `StreamPlaced` kept by an agreeing memory keeping the proof's address. -/
private theorem streamPlaced_keepA {ret top : Word} {regs : Reg → Word} {m M X : MachineState}
    (hS : StreamPlaced env M (tr top)) (hB : BaseM env ret top regs m M) (hC : Ctx env top regs m)
    (hA : Agree env top M X) (h328 : X.getMem (tr top + 328#64) = M.getMem (tr top + 328#64)) :
    StreamPlaced env X (tr top) := by
  have hpO : env.Owned M top (regs .x13) Layouts.Proof.byteSize :=
    ⟨by have := hB.1.1.1; rcases hC.pO.1 with h | h <;> omega, hC.pO.2⟩
  unfold StreamPlaced at hS ⊢
  rw [h328, hB.2.2.2]
  rw [hB.2.2.2] at hS
  rw [hA.word hpO (o := 16) (by decide), hA.word hpO (o := 8) (by decide)]
  rcases hS with h | h
  · exact .inl h
  · right; unfold Placed at h ⊢; have := hA.next; omega

/-- **`XB3` kept** by an agreeing memory keeping the proof's address and `S3`'s frame words and the `Layout`. -/
theorem XB3.keep {ret top : Word} {regs : Reg → Word} {m M X : MachineState} {c p t n : Word}
    (h : XB3 env top M) (hM3 : M3 env top regs M c p t n) (hB : BaseM env ret top regs m M)
    (hC : Ctx env top regs m) (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat) (hA : Agree env top M X)
    (h328 : X.getMem (tr top + 328#64) = M.getMem (tr top + 328#64))
    (hs : ∀ b : Word, FrameW top b → X.getMem b = M.getMem b) : XB3 env top X := by
  have ea : (lay top).toNat = top.toNat - 752 := by tn
  have hK : HeapKept env M X := ⟨hA.next, hA.below⟩
  have hlk : Keeps M X (lay top) 192 := fun b hb => by
    unfold InRange at hb; rw [ea] at hb; exact hs b (.inr ⟨by omega, by omega⟩)
  obtain ⟨⟨lm, hLW⟩, -, -⟩ := hM3.1
  have hbc : M.getMem (lay top + 144#64) = regs .x11 := hLW.2.2.2.2.2.2.1
  have hBuf := hM3.2.1.2.2.2.2
  refine ⟨streamPlaced_keepA h.1 hB hC hA h328, layM_keepA hlim hC hbc hB.1.1.1 hK hlk hA.above h.2
    fun l bc hBL _ _ hP => ⟨?_, ?_, ?_, ?_⟩⟩
  · have hO := hP.1
    unfold OodW at hO ⊢; rw [hs _ (.inl ⟨by tn, by tn⟩)]; exact hO
  · rw [hs _ (.inl ⟨by tn, by tn⟩), hs _ (.inl ⟨by tn, by tn⟩)]
    exact claimsFit_keep hP.2.1 hBL hK (by rw [ea]; omega) hlk (claims_below hM3.2.2.1)
  · rw [hs _ (.inl ⟨by tn, by tn⟩)]; exact hP.2.2.1
  · rw [hs _ (.inl ⟨by tn, by tn⟩), hs _ (.inl ⟨by tn, by tn⟩)]
    obtain ⟨h6, hF⟩ := hP.2.2.2
    refine ⟨h6, fun o ho => ?_⟩
    obtain ⟨fs, hfs, h3, hi⟩ := hF o ho
    refine ⟨fs, formsAt_keepH hK hfs ?_, h3, hi⟩
    rcases hBuf with h0 | ⟨-, hL, -⟩
    · omega
    · unfold Env.Live at hL ⊢
      have := (env.next M).isLt
      rw [toNat_add_ofNat (by omega)]
      simp only [Layouts.Vec.byteSize]
      omega

/-- `Ground` kept by a memory keeping the transcript's first word. -/
private theorem ground_keep {top : Word} {M X : MachineState} (h : Ground M (tr top) false)
    (hk : X.getMem (tr top) = M.getMem (tr top)) : Ground X (tr top) false := by
  show X.getMem (tr top) = 0#64
  rw [hk]; exact h

/-- **`XB3` from `verify_bus_balance`'s result** at the slot of `M`, in a memory `X` agreeing with it with the
    result's words stored into the frame. -/
theorem xb3_intro {ret top : Word} {regs R : Reg → Word} {m M X : MachineState}
    (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat) (hC : Ctx env top regs m) (hB : BaseM env ret top regs m M)
    (hLS : LayS env top regs M) (hR : WalkT.BusResW env M (slot top)) (hS : StreamPlaced env M (tr top))
    (hLM : LayM env M (lay top) fun l => (R .x20).toNat = l.stackLog ∧ BusX env M (slot top) (lay top) l)
    (hA : Agree env top M X) (hk : Keeps M X (lay top) 192)
    (h328 : X.getMem (tr top + 328#64) = M.getMem (tr top + 328#64))
    (e60 : X.getMem (top + 18446744073709550448#64) = R .x20)
    (e90 : X.getMem (top + 18446744073709550496#64) = M.getMem (top + 18446744073709551064#64))
    (e70 : X.getMem (top + 18446744073709550464#64) = M.getMem (top + 18446744073709551072#64))
    (e88 : X.getMem (top + 18446744073709550488#64) = M.getMem (top + 18446744073709551120#64))
    (e78 : X.getMem (top + 18446744073709550472#64) = M.getMem (top + 18446744073709551136#64))
    (e80 : X.getMem (top + 18446744073709550480#64) = M.getMem (top + 18446744073709551144#64)) :
    XB3 env top X := by
  have ea : (lay top).toNat = top.toNat - 752 := by tn
  have hK : HeapKept env M X := ⟨hA.next, hA.below⟩
  obtain ⟨⟨lm, hLW⟩, -, -⟩ := hLS
  have hbc : M.getMem (lay top + 144#64) = regs .x11 := hLW.2.2.2.2.2.2.1
  obtain ⟨hCl, -, -, ⟨hFv, -⟩, -⟩ := hR
  have hClV := WalkT.claimsV_of hCl
  have hFb := (Layout.FormReprT.vecT_buf hFv).1
  refine ⟨streamPlaced_keepA hS hB hC hA h328, layM_keepA hlim hC hbc hB.1.1.1 hK hk hA.above hLM
    fun l bc hBL _ _ hP => ⟨?_, ?_, ?_, ?_⟩⟩
  · unfold OodW; rw [e60]; exact hP.1
  · rw [e90, e70]
    have hCF := hP.2.2.2.2
    simp only [slot, Runtime.VecHdrT.vecPtr_eq, Runtime.VecHdrT.vecLen_eq, BitVec.add_assoc,
      BitVec.reduceAdd] at hCF
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hClV
    exact claimsFit_keep hCF hBL hK (by rw [ea]; omega) hk (claims_below hClV)
  · rw [e88]
    have h := hP.2.2.1
    simp only [slot, Runtime.VecHdrT.vecLen_eq, BitVec.add_assoc, BitVec.reduceAdd] at h
    exact h
  · rw [e78, e80]
    obtain ⟨h6, hF⟩ := hP.2.1
    simp only [slot, Runtime.VecHdrT.vecPtr_eq, Runtime.VecHdrT.vecLen_eq, BitVec.add_assoc,
      BitVec.reduceAdd] at h6 hF hFb
    refine ⟨h6, fun o ho => ?_⟩
    obtain ⟨fs, hfs, h3, hi⟩ := hF o ho
    refine ⟨fs, formsAt_keepH hK hfs ?_, h3, hi⟩
    rcases hFb with h0 | ⟨-, hL, -⟩
    · omega
    · unfold Env.Live at hL ⊢
      have := (env.next M).isLt
      rw [toNat_add_ofNat (by omega)]
      simp only [Layouts.Vec.byteSize]
      omega

/-- **The tables' opcodes** of a Model `Layout` at `sp + 0x200`, at its tables' pointer (`sp + 0x208`). -/
theorem tabOps_of {top : Word} {M : MachineState} {l : Model.LayoutRust} {bc : Model.BytecodeRust}
    (hB : BuiltLayoutAt env M (lay top) l bc) (hOk : LayoutOkI l) :
    TabOps env (M.getMem (top + 18446744073709550872#64)) M := by
  obtain ⟨ptr, cap, hV, hL⟩ := hB.bus.tables
  have hp : M.getMem (top + 18446744073709550872#64) = ptr := by
    have := hV.ptr_eq
    rw [Runtime.VecHdrT.vecPtr_eq, BitVec.add_assoc, BitVec.add_assoc] at this
    exact this
  have ht := hOk.ok.tables
  have htl : Model.tablesRust.length = 6 := by decide +kernel
  have hlen : l.tables.length = 6 := by rw [ht, htl]
  rw [hlen] at hL
  unfold Env.Live at hL
  simp only [Layouts.Table.byteSize] at hL
  have hN := (env.next M).isLt
  rw [hp]
  refine ⟨by omega, fun j hj => ?_⟩
  have h1 := (hV.elems j (by omega)).1
  have ho := (Layout.LayoutOkB.tablesRust_push j (by omega)).1
  simp only [ht] at h1
  rw [ho] at h1
  rw [← h1, BitVec.add_assoc, ofNat_add']
  simp only [Layouts.Table.opcode, Layouts.Table.byteSize, Nat.add_comm (80 * j) 72]

/-- `TabOps` kept by an agreeing memory. -/
theorem TabOps.keep {top P : Word} {M X : MachineState} (h : TabOps env P M) (hA : Agree env top M X) :
    TabOps env P X := by
  have hN := (env.next M).isLt
  have h1 := h.1
  refine ⟨le_trans h1 hA.next, fun j hj => ?_⟩
  rw [hA.below _ (by rw [toNat_add_ofNat (by omega)]; omega)]
  exact h.2 j hj

/-- **Stores into the frame keep `NEXT`.** -/
theorem stores_next {top : Word} (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat) :
    ∀ {X : MachineState} (cs vs : List Word), (∀ c ∈ cs, WalkT.FrameOk c) →
      env.next (stores X top (cs.zip vs)) = env.next X
  | _, [], _, _ => rfl
  | _, _ :: _, [], _ => rfl
  | X, c :: cs, v :: vs, hl => by
    have hc := hl c (List.mem_cons_self ..)
    unfold WalkT.FrameOk at hc
    have hlay := env.layout
    have e : (top + c).toNat = top.toNat - (2 ^ 64 - c.toNat) := by
      have := c.isLt; rw [BitVec.toNat_add]; omega
    show env.next (stores (X.setMem (top + c) v) top (cs.zip vs)) = env.next X
    rw [stores_next hlim cs vs (fun p hp => hl p (List.mem_cons_of_mem _ hp))]
    unfold Env.next
    exact MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))

/-! ## The cuts -/

/-- `S3B`'s state from step 176 on: `WalkT.C3`, `XB3`, no ground challenge waiting, `NEXT` within `k48`, the totals'
    length (`s10`) `3`, `n_constraints` (`s8`) the Model's. -/
def C3B : Inv := fun env ret top regs m R M =>
  WalkT.C3 env ret top regs m R M ∧ XB3 env top M ∧ Ground M (tr top) false ∧
    (env.next M).toNat ≤ (env.next m).toNat + k48 ∧ (R .x26).toNat = 3 ∧
    (R .x24).toNat = Model.nConstraintsRust.sum

/-- The tables' loop head (step 170, pc 340): `WalkT.L170`, `XB3`, no ground challenge waiting, `NEXT` within `k48`,
    the totals' length `3`, the sum so far (`s8`) of the first `j` tables', the tables' opcodes at `P`. -/
def L170B (P : Word) (j : Nat) : Inv := fun env ret top regs m R M =>
  WalkT.L170 P j env ret top regs m R M ∧ XB3 env top M ∧ Ground M (tr top) false ∧
    (env.next M).toNat ≤ (env.next m).toNat + k48 ∧ (R .x26).toNat = 3 ∧
    R .x24 = BitVec.ofNat 64 (ncPart j) ∧ TabOps env P M

/-- The tables' loop with `k` tables left. -/
def TabIB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (P : Word) (k : Nat)
    (R : Reg → Word) (M : MachineState) : Prop :=
  L170B P (6 - k) env ret top regs m R M ∧ 1 ≤ k ∧ k ≤ 6

/-! ## The calls -/

/-- `grind_check`'s arguments at step 186 with no abort, sealed: `GcPre`, no ground challenge waiting, the stream
    `Placed`. -/
@[irreducible] def GcPreB (env : Env) (top : Word) (r : Reg → Word) (M' : MachineState) : Prop :=
  WalkT.GcPre env top r M' ∧ Ground M' (tr top) false ∧ StreamPlaced env M' (tr top)

/-- `grind_check`'s postcondition at step 186 with no abort, sealed: `GcPost`, `NEXT` kept. -/
@[irreducible] def GcPostB (env : Env) (top : Word) (r : Reg → Word) (M : MachineState) (r' : Reg → Word)
    (M' : MachineState) : Prop :=
  WalkT.GcPost env top r M r' M' ∧ (env.next M').toNat ≤ (env.next M).toNat

/-- **`grind_check`'s no-abort contract at step 186.** -/
theorem gcSealedB {p : Lprog (Op Reg) Reg} {j needC : Nat}
    (hgc : HoldsT env p j needC (Transcript.GrindCheckB.PreBP env)
      (fun r m r' m' => Transcript.GrindCheckB.PostB env r m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + 0)
      GrindCheck.Out) {top : Word} :
    HoldsT env p j needC (GcPreB env top) (GcPostB env top) GrindCheck.Out := by
  refine Isa.TContract.mono hgc (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' M'' hpre ⟨⟨ha, hf, hst, hP⟩, hc⟩ =>
      ⟨⟨ha, hf, hst, ?_⟩, hc⟩) (fun _ _ _ _ _ _ _ h => h)
  · unfold GcPreB WalkT.GcPre at hcp
    obtain ⟨⟨e2, e10, hT, hO⟩, hG, hS⟩ := hcp
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · unfold Transcript.GrindCheckT.PreT
      rw [e10, e2]; exact ⟨hT, hO⟩
    · rw [e10]; exact hG
    · rw [e10]; exact hS
  · have hcp := hpre.1.2.2.2.2.1
    unfold GcPreB WalkT.GcPre at hcp
    obtain ⟨⟨e2, e10, -, -⟩, -⟩ := hcp
    obtain ⟨⟨hP, -⟩, hn⟩ := hP
    unfold Transcript.GrindCheckT.PostT at hP
    unfold GcPostB WalkT.GcPost
    rw [e10, e2] at hP
    exact ⟨hP, hn⟩

/-- `Sponge::sample`'s postcondition at step 243 with no abort, sealed: `SaPost`, no ground challenge waiting,
    `NEXT` kept. -/
@[irreducible] def SaPostB (env : Env) (top : Word) (r : Reg → Word) (M : MachineState) (r' : Reg → Word)
    (M' : MachineState) : Prop :=
  WalkT.SaPost env top r M r' M' ∧ Ground M' (tr top) false ∧ (env.next M').toNat ≤ (env.next M).toNat

/-- **`Sponge::sample`'s no-abort contract at step 243**: the sponge again, no ground challenge waiting. -/
theorem saSealedB {p : Lprog (Op Reg) Reg} {j needS : Nat}
    (hsa : HoldsT env p j needS (Transcript.SampleT.PreT env)
      (fun r m r' m' => Transcript.SampleB.PostB env r m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + 0)
      Sample.Out) {top : Word} :
    HoldsT env p j needS (WalkT.SaPre env top) (SaPostB env top) Sample.Out := by
  refine Isa.TContract.mono hsa (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' M'' hpre ⟨⟨ha, hf, hst, hP⟩, hc⟩ =>
      ⟨⟨ha, hf, hst, ?_⟩, hc⟩) (fun _ _ _ _ _ _ _ h => h)
  · unfold WalkT.SaPre at hcp
    obtain ⟨e2, e10, hS, hO⟩ := hcp
    unfold Transcript.SampleT.PreT
    rw [e10, e2]; exact ⟨hS, hO⟩
  · have hcp := hpre.1.2.2.2.2.1
    unfold WalkT.SaPre at hcp
    obtain ⟨-, e10, -, -⟩ := hcp
    obtain ⟨⟨hS, hG⟩, hn⟩ := hP
    unfold SaPostB WalkT.SaPost
    rw [e10] at hS hG
    exact ⟨hS, hG, hn⟩

/-- `powers`' arguments at step 251 with no abort, sealed: `PwPre`, `n_constraints + 3` elements, the heap holding
    `cS3`. -/
@[irreducible] def PwPreB (env : Env) (top : Word) (r : Reg → Word) (M' : MachineState) : Prop :=
  WalkT.PwPre top r M' ∧ (r .x13).toNat = Model.nConstraintsRust.sum + 3 ∧
    (env.next M').toNat + cS3 ≤ env.heapEnd.toNat

/-- `powers`' postcondition at step 251 with no abort, sealed: `PwPost`, `NEXT` within `cS3`. -/
@[irreducible] def PwPostB (env : Env) (top : Word) (r : Reg → Word) (M : MachineState) (r' : Reg → Word)
    (M' : MachineState) : Prop :=
  WalkT.PwPost env top r M r' M' ∧ (env.next M').toNat ≤ (env.next M).toNat + cS3

/-- **`powers`' no-abort contract at step 251.** -/
theorem pwSealedB {p : Lprog (Op Reg) Reg} {j needW : Nat}
    (hpw : HoldsT env p j needW (Field.PowersB.PreB env)
      (fun regs m r' m' => Field.PowersT.PostT env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + Field.PowersB.powBudget regs m)
      (Spec.Whir.SretOut Layouts.Vec.byteSize)) {top : Word}
    (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat) (htop : top.toNat ≤ 0xc0000000) (hal : top.toNat % 16 = 0) :
    HoldsT env p j needW (PwPreB env top) (PwPostB env top) (Spec.Whir.SretOut Layouts.Vec.byteSize) := by
  have e : (top + 18446744073709551296#64).toNat = top.toNat - 320 := by tn
  have esp : (sp top).toNat = top.toNat - 1264 := by tn
  refine Isa.TContract.mono hpw (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' M'' hpre ⟨⟨ha, hf, hst, hP⟩, hc⟩ =>
      ⟨⟨ha, hf, hst, ?_⟩, hc⟩) (fun _ _ _ _ _ _ _ h => h)
  · unfold PwPreB WalkT.PwPre at hcp
    obtain ⟨⟨e2, e10⟩, h13, hfit⟩ := hcp
    refine ⟨?_, ?_⟩
    · unfold Field.PowersT.PreT Spec.Field.Powers.Pre Env.Owned
      rw [e10, e2, e, esp]
      simp only [Layouts.Vec.byteSize]
      exact ⟨⟨.inr (by omega), by omega⟩, .inr ⟨by omega, by omega⟩, by omega⟩
    · unfold Fits Field.PowersB.powBudget
      rw [h13]
      exact le_trans (Nat.add_le_add_left cS3_ok _) hfit
  · have hcp := hpre.1.2.2.2.2.1
    unfold PwPreB WalkT.PwPre at hcp
    obtain ⟨⟨-, e10⟩, h13, -⟩ := hcp
    obtain ⟨⟨-, hV, hL, -⟩, hn⟩ := hP
    unfold PwPostB WalkT.PwPost
    rw [e10] at hV hL
    rw [Runtime.VecHdrT.vecLen_eq, BitVec.add_assoc] at hL
    simp only [BitVec.reduceAdd] at hL
    unfold Field.PowersB.powBudget at hn
    rw [h13] at hn
    exact ⟨⟨hV, hL⟩, le_trans hn (Nat.add_le_add_left cS3_ok _)⟩

/-! ## The runs -/

/-- The frame offsets of the stores of steps 138 to 161. -/
private def offs3 : List Word :=
  [18446744073709550496#64, 18446744073709550456#64, 18446744073709550464#64, 18446744073709550416#64,
    18446744073709550488#64, 18446744073709550472#64, 18446744073709550480#64, 18446744073709551280#64,
    18446744073709551288#64, 18446744073709550408#64, 18446744073709550448#64, 18446744073709550440#64,
    18446744073709550432#64, 18446744073709550424#64]

/-- The values of the stores of steps 138 to 161. -/
private def vals3 (M : MachineState) (R : Reg → Word) (top : Word) : List Word :=
  [M.getMem (top + 18446744073709551064#64), R .x18, M.getMem (top + 18446744073709551072#64), R .x25,
    M.getMem (top + 18446744073709551120#64), M.getMem (top + 18446744073709551136#64),
    M.getMem (top + 18446744073709551144#64), M.getMem (top + 18446744073709551088#64),
    M.getMem (top + 18446744073709551096#64), M.getMem (top + 18446744073709551080#64), R .x20, R .x21, R .x24,
    R .x27]

private theorem offs3_ok : ∀ c ∈ offs3, WalkT.FrameOk c := by unfold offs3; frame_ok

private theorem offs3_lay : ∀ c ∈ offs3, WalkT.OffLay c := by unfold offs3; off_lay

set_option hygiene false in
/-- A word read through the stores of steps 138 to 161, `offs3` and `vals3`. -/
local macro "rd3" : tactic => `(tactic| simp (disch := decide) only [offs3, vals3, stores, List.zip_cons_cons,
  List.zip_nil_left, Transcript.getMem_setMem_off, MachineState.getMem_setMem_eq])

set_option rv_sym.heap true in
/-- `S3B` to the tables' loop: the bus result's words stored, `XB3` of them (`xb3_intro`), the tables' opcodes. -/
theorem s3aB (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 1264 ≤ need)
    (hal : top.toNat % 16 = 0) (hW : Windows env top m) (hC : Ctx env top regs m)
    (g340 : ∀ P, WalkT.POk env P → Goes env p i Q ret top rest regs m 340 (L170B P 0)) :
    Goes env p i Q ret top rest regs m 276 I138B := by
  intro R M hI
  have hlim : env.stackLimit.toNat + 1264 ≤ top.toNat := by omega
  obtain ⟨⟨⟨hR2, hR8, hB, hpM⟩, h22, h18a, h18b, hLS, hO, h23, h12, h11, -, hR⟩, hTB, hLM⟩ := hI
  have hpO : env.Owned M top (regs .x13) Layouts.Proof.byteSize :=
    ⟨by have := hB.1.1.1; rcases hC.pO.1 with h | h <;> omega, hC.pO.2⟩
  have hTab : TabOps env (M.getMem (top + 18446744073709550872#64)) M := by
    obtain ⟨l, bc, hBL, hOk, -⟩ := hLM
    exact tabOps_of hBL hOk
  have h26 : (M.getMem (top + 18446744073709551168#64)).toNat = 3 := by
    obtain ⟨l, bc, -, -, -, -, -, -, h3, -⟩ := hLM
    simp only [slot, Runtime.VecHdrT.vecLen_eq, BitVec.add_assoc, BitVec.reduceAdd] at h3
    exact h3
  have hRR : R .x2 = top + 18446744073709550352#64 ∧ R .x8 = regs .x10 ∧ R .x22 = regs .x12 ∧
      R .x23 = M.getMem (top + 18446744073709551056#64) ∧ R .x12 = M.getMem (top + 18446744073709551064#64) ∧
      R .x11 = M.getMem (top + 18446744073709551072#64) := ⟨hR2, hR8, h22, h23, h12, h11⟩
  clear hR2 hR8 h22 h23 h12 h11
  have hX := PLift.up (And.intro hLS (And.intro hO (And.intro hR hpM)))
  have hY := PLift.up (And.intro hTB (And.intro hLM hTab))
  replace hC := fun (_ : True) => hC
  clear hLS hO hR hpM hTB hLM hTab
  have hlay := env.layout
  have htop := hW.top_le
  have esp : (top + 18446744073709550352#64).toNat = top.toNat - 1264 := by tn
  have hst : env.Static M := hB.1.2.2.1
  have hnx : (env.next M).toNat ≤ env.heapEnd.toNat := hB.1.1.2.1
  have hW' : Windows env (top + 18446744073709550352#64) M := (hW.after hB.1.2.1 hB.1.1.1).callee (by omega)
  rv_introT hRR
  rv_symT hp stop [340, 352]
  all_goals
    obtain ⟨hLS, hO, hR, hpM⟩ := hX.down
    obtain ⟨⟨lm, hLay⟩, -, -⟩ := id hLS
    have e6 : M.getMem (top + 18446744073709550880#64) = 6#64 := by
      have := hLay.1.2.2.1
      rw [Runtime.VecHdrT.vecLen_eq, BitVec.add_assoc] at this
      simpa only [BitVec.reduceAdd] using this
  · exact absurd (e6.symm.trans hc) (by decide)
  · obtain ⟨hTB, hLM, hTab⟩ := hY.down
    obtain ⟨hB', hA⟩ := BaseM.stores (X := M) offs3 (vals3 M R top) hB hpO offs3_ok hlim
    have hLS' := hLS.keep hA (by omega) fun b h1 h2 => WalkT.stores_lay (by omega) _ _ offs3_lay b h1 h2
    have hM3 := WalkT.m3_intro hR hA hLS' (by rd3; exact ⟨h18a, h18b⟩) (by rd3; exact hO.mono hA.next) (by rd3)
      (by rd3) (by rd3) (by rd3) (by rd3)
    have hk : Keeps M (stores M top (offs3.zip (vals3 M R top))) (lay top) 192 := fun b hb => by
      unfold InRange at hb
      rw [show (lay top).toNat = top.toNat - 752 by tn] at hb
      exact WalkT.stores_lay (by omega) _ _ offs3_lay b (by omega) (by omega)
    have hXB := xb3_intro hlim (hC trivial) hB hLS hR hTB.2.1 hLM hA hk (hB'.2.2.2.trans hB.2.2.2.symm)
      (by rd3) (by rd3) (by rd3) (by rd3) (by rd3) (by rd3)
    have hG : Ground (stores M top (offs3.zip (vals3 M R top))) (tr top) false := ground_keep hTB.1 (by
      show (stores M top (offs3.zip (vals3 M R top))).getMem (top + 18446744073709550504#64) =
        M.getMem (top + 18446744073709550504#64)
      rd3)
    have hN := stores_next (X := M) hlim offs3 (vals3 M R top) offs3_ok
    obtain ⟨hb, -, -⟩ := Layout.FormReprT.vecT_buf hLay.1.1
    rw [hLay.1.2.2.1, Runtime.VecHdrT.vecPtr_eq, BitVec.add_assoc] at hb
    simp only [BitVec.reduceAdd] at hb
    have hP : WalkT.POk env (M.getMem (top + 18446744073709550872#64)) := by
      rcases hb with h0 | ⟨h1, h2, h3⟩
      · simp at h0
      · unfold Env.Live at h2; simp only [BitVec.toNat_ofNat] at h2; exact ⟨h1, by omega, h3⟩
    have hP' := hP
    obtain ⟨p1, p2, p3⟩ := hP'
    have := hW.heapEnd_le
    refine g340 _ hP _ _ ⟨⟨⟨⟨rfl, rfl, hB', WalkT.OpeningsT.keep hpM hpO hA⟩, rfl, hM3⟩, by decide, ?_, ?_⟩, hXB, hG,
      ?_, h26, rfl, hTab.keep hA⟩
    · show (M.getMem (top + 18446744073709550872#64) + 72#64).toNat = _
      rw [toNat_add_ofNat (by omega)]
    · show (M.getMem (top + 18446744073709550872#64) + 72#64 +
        (M.getMem (top + 18446744073709550880#64) <<< 6 + M.getMem (top + 18446744073709550880#64) <<< 4)).toNat = _
      rw [e6, show (6#64 : Word) <<< 6 + 6#64 <<< 4 = 480#64 from by decide, BitVec.add_assoc,
        show (72#64 : Word) + 480#64 = 552#64 from rfl, toNat_add_ofNat (by omega)]
    · show (env.next (stores M top (offs3.zip (vals3 M R top)))).toNat ≤ _
      rw [hN]; exact hTB.2.2

/-- `ncPart` of all six tables is `n_constraints`' sum. -/
theorem ncPart_six : ncPart 6 = Model.nConstraintsRust.sum := by decide

/-- **The tables' loop with no abort** (steps 170 to 175): each table's opcode below `6`, `n_constraints` of it
    added, to step 176 with the Model's sum. -/
theorem s3loopB (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needK : Nat} (hnK : 1264 + needK ≤ need)
    (hnc : HoldsT env p L.nConstraints.idx needK Layout.TableB.OpPre
      (fun r m r' m' => Spec.Layout.Table.NConstraintsPost r m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + 0))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) {P : Word} (hP : WalkT.POk env P) (g352 : Goes env p i Q ret top rest regs m 352 C3B) :
    Goes env p i Q ret top rest regs m 340 (L170B P 0) := by
  have hlim : env.stackLimit.toNat + 1264 ≤ top.toNat := by omega
  have hlay := env.layout
  have htop := hW.top_le
  have hhe := hW.heapEnd_le
  obtain ⟨p1, p2, p3⟩ := hP
  suffices h : ∀ k R M, TabIB env ret top regs m P k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 340, ret, top⟩ :: rest, R, M⟩ from
    fun R M hI => h 6 R M ⟨hI, by omega, by omega⟩
  refine Total.loop (I := rvIsa) (TabIB env ret top regs m P) fun k R M hI ih => ?_
  show rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 340, ret, top⟩ :: rest, R, M⟩
  obtain ⟨⟨⟨⟨⟨hR2, hR8, hB, hpM⟩, h22, hM3⟩, hj, h19, h20⟩, hXB, hG, hN, h26, h24, hTab⟩, hk1, hk6⟩ := hI
  have hpO : env.Owned M top (regs .x13) Layouts.Proof.byteSize :=
    ⟨by have := hB.1.1.1; rcases hC.pO.1 with h | h <;> omega, hC.pO.2⟩
  have hT1 := hTab.1
  have e19 : R .x19 = P + BitVec.ofNat 64 (72 + 80 * (6 - k)) :=
    BitVec.eq_of_toNat_eq (by rw [h19, toNat_add_ofNat (by have := (env.next M).isLt; omega)]; omega)
  have hop : M.getMem (R .x19) = BitVec.ofNat 64 (6 - k) := by rw [e19]; exact hTab.2 _ (by omega)
  have hRR : R .x2 = top + 18446744073709550352#64 ∧ R .x8 = regs .x10 ∧ R .x22 = regs .x12 := ⟨hR2, hR8, h22⟩
  clear hR2 hR8 h22 e19
  have hX := PLift.up (And.intro hM3 (And.intro hpM (And.intro hXB (And.intro hG hTab))))
  replace hC := fun (_ : True) => hC
  clear hM3 hpM hXB hG hTab
  have esp : (top + 18446744073709550352#64).toNat = top.toNat - 1264 := by tn
  have hst : env.Static M := hB.1.2.2.1
  have hnx : (env.next M).toNat ≤ env.heapEnd.toNat := hB.1.1.2.1
  have hW' : Windows env (top + 18446744073709550352#64) M := (hW.after hB.1.2.1 hB.1.1.1).callee (by omega)
  rv_introT hRR
  rv_symT hp stop [340, 352] with [hL, hlim] using [hnc]
  · rw [hop, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  all_goals
    obtain ⟨hM3, hpM, hXB, hG, hTab⟩ := hX.down
    obtain ⟨hB1, hA1⟩ := hB.callKeep hpO hret1_14 (fun a ha => ha.elim) hret1_18 hret1_15 hlim
    have hM3' := hM3.keep hA1 (by omega) fun b hb =>
      keep1_1 b (Tactic.le_of_toNat (by unfold FrameW at hb; rw [esp]; omega))
    have hXB' := hXB.keep hM3 hB (hC trivial) hlim hA1 (hB1.2.2.2.trans hB.2.2.2.symm) fun b hb =>
      keep1_1 b (Tactic.le_of_toNat (by unfold FrameW at hb; rw [esp]; omega))
    have hG' := ground_keep hG (keep1_1 _ (Tactic.le_of_toNat (by
      rw [esp, show (tr top).toNat = top.toNat - 1112 by tn]; omega)))
    have hn1 := hret1_17
    have e10 : BitVec.ofNat 64 (Model.nConstraintsRust.getD (M.getMem (R .x19)).toNat 0) =
        BitVec.ofNat 64 (Model.nConstraintsRust.getD (6 - k) 0) := by
      rw [hop, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hN' := le_trans hn1 hN
    have hTab' := hTab.keep hA1
    have e : (R .x19 + 80#64).toNat = (R .x19).toNat + 80 := toNat_add_ofNat (by omega)
  · have hk : 2 ≤ k := by
      refine Nat.not_lt.1 fun h => hc (BitVec.eq_of_toNat_eq ?_)
      rw [e, h19, h20]; omega
    have hstep : ∀ y : Word, y = BitVec.ofNat 64 (Model.nConstraintsRust.getD (6 - k) 0) →
        y + R .x24 = BitVec.ofNat 64 (ncPart (6 - (k - 1))) := fun y hy => by
      rw [hy, h24, ofNat_add', show 6 - (k - 1) = 6 - k + 1 by omega]
      simp only [ncPart]
    exact ih (k - 1) _ _ (by omega) ⟨⟨⟨⟨⟨rfl, rfl, hB1, WalkT.OpeningsT.keep hpM hpO hA1⟩, rfl, hM3'⟩, by omega,
      by show (R .x19 + 80#64).toNat = _; rw [e, h19]; omega, h20⟩, hXB', hG', hN', h26, hstep _ e10, hTab'⟩,
      by omega, by omega⟩
  · have hk : k = 1 := by
      have := congrArg BitVec.toNat hc
      rw [e, h19, h20] at this; omega
    have hfin : ∀ y : Word, y = BitVec.ofNat 64 (Model.nConstraintsRust.getD (6 - k) 0) →
        (y + R .x24).toNat = Model.nConstraintsRust.sum := fun y hy => by
      rw [hy, h24, ofNat_add', hk, ← ncPart_six]
      rfl
    exact g352 _ _ ⟨⟨⟨rfl, rfl, hB1, WalkT.OpeningsT.keep hpM hpO hA1⟩, rfl, hM3'⟩, hXB', hG', hN', h26,
      hfin _ e10⟩

/-- `n_constraints`' Model sum is `2`. -/
private theorem nc_sum : Model.nConstraintsRust.sum = 2 := by decide

set_option rv_sym.heap true in
/-- `S3B` from step 176: `grinding_bits`, `grind_check` (`Err` into the result, `X192`), `sample`, `powers`, each
    with no abort. -/
theorem s3cB (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needG needC needS needW : Nat} (hnG : 1264 + needG ≤ need) (hnC : 1264 + needC ≤ need)
    (hnS : 1264 + needS ≤ need) (hnW : 1264 + needW ≤ need)
    (hgb : HoldsT env p L.grindingBits.idx needG (fun _ _ => True)
      (fun regs m r' m' => Spec.Transcript.GrindingBits.Post regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + 0))
    (hgc : HoldsT env p L.grindCheck.idx needC (Transcript.GrindCheckB.PreBP env)
      (fun r m r' m' => Transcript.GrindCheckB.PostB env r m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + 0)
      GrindCheck.Out)
    (hsa : HoldsT env p L.sample.idx needS (Transcript.SampleT.PreT env)
      (fun r m r' m' => Transcript.SampleB.PostB env r m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + 0)
      Sample.Out)
    (hpw : HoldsT env p L.powers.idx needW (Field.PowersB.PreB env)
      (fun regs m r' m' => Field.PowersT.PostT env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + Field.PowersB.powBudget regs m)
      (Spec.Whir.SretOut Layouts.Vec.byteSize))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hfit : True → (env.next m).toNat + k48 + cS3 ≤ env.heapEnd.toNat)
    (g384 : Goes env p i Q ret top rest regs m 384 X192)
    (g504 : Goes env p i Q ret top rest regs m 504 I252B) : Goes env p i Q ret top rest regs m 352 C3B := by
  intro R M hI
  have hlim : env.stackLimit.toNat + 1264 ≤ top.toNat := by omega
  have hlay := env.layout
  have htop := hW.top_le
  have hgc' := gcSealedB hgc (top := top)
  have hsa' := saSealedB hsa (top := top)
  have hpw' := pwSealedB hpw hlim htop hal
  obtain ⟨⟨⟨hR2, hR8, hB, hpM⟩, h22, hM3⟩, hXB, hG, hN, h26, h24⟩ := hI
  have hpO : env.Owned M top (regs .x13) Layouts.Proof.byteSize :=
    ⟨by have := hB.1.1.1; rcases hC.pO.1 with h | h <;> omega, hC.pO.2⟩
  have hRR : R .x2 = top + 18446744073709550352#64 ∧ R .x8 = regs .x10 ∧ R .x22 = regs .x12 := ⟨hR2, hR8, h22⟩
  clear hR2 hR8 h22
  have hX := PLift.up (And.intro hM3 (And.intro hpM (And.intro hXB hG)))
  clear hM3 hpM hXB hG
  have esp : (top + 18446744073709550352#64).toNat = top.toNat - 1264 := by tn
  have etr : (tr top).toNat = top.toNat - 1112 := by tn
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
  replace hC := fun (_ : True) => hC
  rv_introT hRR
  rv_symT hp stop [384, 504] with [hL, hlim] using [hgb, hgc', hsa', hpw']
  all_goals
    obtain ⟨hM3, hpM, hXB, hG⟩ := hX.down
    obtain ⟨hB1, hA1⟩ := hB.callKeep hpO hret1_14 (fun a ha => ha.elim) hret1_18 hret1_15 hlim
    have hM31 := hM3.keep hA1 (by omega) fun b hb =>
      keep1_1 b (Tactic.le_of_toNat (by unfold FrameW at hb; rw [esp]; omega))
    have hXB1 := hXB.keep hM3 hB (hC trivial) hlim hA1 (hB1.2.2.2.trans hB.2.2.2.symm) fun b hb =>
      keep1_1 b (Tactic.le_of_toNat (by unfold FrameW at hb; rw [esp]; omega))
    have hG1 := ground_keep hG (keep1_1 _ (Tactic.le_of_toNat (by rw [esp, etr]; omega)))
    have hpO1 := hA1.owned_keep hpO
  · unfold GcPreB WalkT.GcPre; exact ⟨⟨rfl, rfl, hB1.2.1, hB1.2.2.1⟩, hG1, hXB1.1⟩
  all_goals
    have hpost := hret2_16
    unfold GcPostB WalkT.GcPost at hpost
    obtain ⟨⟨hT2, hO2, h3282⟩, hn2⟩ := hpost
    obtain ⟨hB2, hA2⟩ := BaseM.call hB1 hret2_14 (fun a ha => by have := WalkT.gcOut (by omega) rfl ha; omega)
      hret2_17 hret2_15 hlim hT2 hO2 h3282
    obtain ⟨-, -, hr2⟩ := WalkT.mem_call hB1.1 hret2_14
      (fun a ha => by have := WalkT.gcOut (by omega) rfl ha; omega) hret2_17 hret2_15 hlim
    have hs2 : ∀ b : Word, FrameW top b → _ := fun b hb => hr2 b (by unfold FrameW at hb; omega) fun ho => by
      have := WalkT.gcOut (by omega) rfl ho; unfold FrameW at hb; omega
    have hM32 := hM31.keep hA2 (by omega) hs2
    have hXB2 := hXB1.keep hM31 hB1 (hC trivial) hlim hA2 h3282 hs2
    have hpO2 := hA2.owned_keep hpO1
    have hnx2 : (env.next m2).toNat ≤ env.heapEnd.toNat := hB2.1.1.2.1
  · unfold WalkT.SaPre; exact ⟨rfl, rfl, hB2.2.1.1, hB2.2.2.1.sponge⟩
  · unfold PwPreB WalkT.PwPre
    have hS3 := hret3_16
    unfold SaPostB at hS3
    have hn3 := hS3.2.2
    have hs := nc_sum
    have hf := hfit trivial
    refine ⟨⟨rfl, rfl⟩, ?_, ?_⟩
    · show (R .x24 + 3#64).toNat = _
      rw [toNat_add_ofNat (by omega)]; omega
    · have h17 := hret1_17
      linarith
  · have hS3 := hret3_16
    unfold SaPostB at hS3
    obtain ⟨hS3, hG3, hn3⟩ := hS3
    unfold WalkT.SaPost at hS3
    have hq := hB2.2.2.2
    have hpq : (regs .x13).toNat + 48 ≤ (env.next m2).toNat ∨ top.toNat ≤ (regs .x13).toNat := hpO2.1
    have hpq2 : (regs .x13).toNat + 48 < 2 ^ 64 := hpO2.2
    obtain ⟨hT3, hO3, h3283⟩ := hB2.2.1.frameS hS3 hB2.2.2.1 hret3_14 hnx2 (by rw [esp]; omega)
      (fun ho => by have := WalkT.saOut (by omega) rfl ho; rw [toNat_add_ofNat (by omega)] at this; omega)
      (fun k hk ho => by
        have := WalkT.saOut (by omega) rfl ho
        rw [hq, toNat_add_ofNat (by omega)] at this
        rcases hk with rfl | rfl <;> omega)
    obtain ⟨hB3, hA3⟩ := BaseM.call hB2 hret3_14 (fun a ha => by have := WalkT.saOut (by omega) rfl ha; omega)
      hret3_17 hret3_15 hlim hT3 hO3 h3283
    obtain ⟨-, -, hr3⟩ := WalkT.mem_call hB2.1 hret3_14
      (fun a ha => by have := WalkT.saOut (by omega) rfl ha; omega) hret3_17 hret3_15 hlim
    have hs3 : ∀ b : Word, FrameW top b → _ := fun b hb => hr3 b (by unfold FrameW at hb; omega) fun ho => by
      have := WalkT.saOut (by omega) rfl ho; unfold FrameW at hb; omega
    have hM33 := hM32.keep hA3 (by omega) hs3
    have hXB3 := hXB2.keep hM32 hB2 (hC trivial) hlim hA3 h3283 hs3
    have hpO3 := hA3.owned_keep hpO2
    have hpost := hret4_16
    unfold PwPostB WalkT.PwPost at hpost
    obtain ⟨⟨hV, hLen⟩, hn4⟩ := hpost
    obtain ⟨hB4, hA4⟩ := hB3.callKeep hpO3 hret4_14 (fun a ha => by have := WalkT.pwOut (by omega) rfl ha; omega)
      hret4_17 hret4_15 hlim
    obtain ⟨-, -, hr4⟩ := WalkT.mem_call hB3.1 hret4_14
      (fun a ha => by have := WalkT.pwOut (by omega) rfl ha; omega) hret4_17 hret4_15 hlim
    have hs4 : ∀ b : Word, FrameW top b → _ := fun b hb => hr4 b (by unfold FrameW at hb; omega) fun ho => by
      have := WalkT.pwOut (by omega) rfl ho; unfold FrameW at hb; omega
    have hM34 := hM33.keep hA4 (by omega) hs4
    have hXB4 := hXB3.keep hM33 hB3 (hC trivial) hlim hA4 (hB4.2.2.2.trans hB3.2.2.2.symm) hs4
    have hG4 := ground_keep hG3 (hr4 _ (by rw [etr]; omega) fun ho => by
      have := WalkT.pwOut (by omega) rfl ho; rw [etr] at this; omega)
    have hN4 : (env.next m4).toNat ≤ (env.next m).toNat + k3 := by
      have h17 := hret1_17
      have ek : k3 = k48 + cS3 := rfl
      rw [ek]
      linarith
    obtain ⟨l, bc, hBL, hOk, hRo, hP⟩ := hXB4.2
    exact g504 _ _ ⟨⟨⟨rfl, rfl, hB4, WalkT.OpeningsT.keep hpM hpO (hA1.trans (hA2.trans (hA3.trans hA4)))⟩, rfl,
      rfl, hM34.1, hM34.2.1, hM34.2.2.1, hM34.2.2.2.1, hM34.2.2.2.2, hV, hLen⟩, ⟨hG4, hXB4.1, hN4⟩,
      ⟨l, bc, hBL, hOk, hRo, hP.1, hP.2.1, hP.2.2.1, hP.2.2.2, h26, h24⟩⟩
  · obtain ⟨lm, hl⟩ := hM32.1.1
    have hBuf := hM32.2.1.2.2.2.2
    have hhS := (hC trivial).hS
    refine g384 _ _ ⟨⟨⟨rfl, WalkT.outs3 hB2.1 (hC trivial) hlim⟩, lm,
      hl.out3 hhS hwS'.2 (by tn) hnx2 (by omega)⟩, ?_⟩
    rw [WalkT.out3_get hhS hwS'.2 (by tn), WalkT.out3_get hhS hwS'.2 (by tn)]
    exact hBuf.mono (by rw [WalkT.out3_next hhS hwS'.2 (by omega)])

/-- **`S3B`**: the bus result's words, `n_constraints`, the grind, `xi`, `powers`, with no abort. -/
theorem s3B (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needK needG needC needS needW : Nat} (hnK : 1264 + needK ≤ need) (hnG : 1264 + needG ≤ need)
    (hnC : 1264 + needC ≤ need) (hnS : 1264 + needS ≤ need) (hnW : 1264 + needW ≤ need)
    (hnc : HoldsT env p L.nConstraints.idx needK Layout.TableB.OpPre
      (fun r m r' m' => Spec.Layout.Table.NConstraintsPost r m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + 0))
    (hgb : HoldsT env p L.grindingBits.idx needG (fun _ _ => True)
      (fun regs m r' m' => Spec.Transcript.GrindingBits.Post regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + 0))
    (hgc : HoldsT env p L.grindCheck.idx needC (Transcript.GrindCheckB.PreBP env)
      (fun r m r' m' => Transcript.GrindCheckB.PostB env r m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + 0)
      GrindCheck.Out)
    (hsa : HoldsT env p L.sample.idx needS (Transcript.SampleT.PreT env)
      (fun r m r' m' => Transcript.SampleB.PostB env r m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + 0)
      Sample.Out)
    (hpw : HoldsT env p L.powers.idx needW (Field.PowersB.PreB env)
      (fun regs m r' m' => Field.PowersT.PostT env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + Field.PowersB.powBudget regs m)
      (Spec.Whir.SretOut Layouts.Vec.byteSize)) :
    S3B env p i need := by
  intro Q ret top rest regs m hstk h16 hW hx2 hC hCB houts
  have g504 : Goes env p i Q ret top rest regs m 504 I252B := houts (504, I252B) (by simp)
  have g384 : Goes env p i Q ret top rest regs m 384 X192 := houts (384, X192) (by simp)
  have hfit : True → (env.next m).toNat + k48 + cS3 ≤ env.heapEnd.toNat := fun _ => by
    have f := hCB.fit
    have ew : wB = k48 + cS3 + cS4 + cS5 + cS6 + cS7 + cS8 + cS9 + cP66 := rfl
    rw [ew] at f
    linarith
  exact s3aB p i L hp hstk (by omega) h16 hW hC fun P hP =>
    s3loopB p i L hp hL hnK hnc hstk h16 hW hC hP
      (s3cB p i L hp hL hnG hnC hnS hnW hgb hgc hsa hpw hstk h16 hW hC hfit g384 g504)

end Rv64mc.Proof.WalkB

/-- info: 'Rv64mc.Proof.WalkB.s3B' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.WalkB.s3B
