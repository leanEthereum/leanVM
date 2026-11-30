/-
  Rv64mc.Proof.WalkB.S6

  `walk`'s part `S6B` (template labels 524 to 541) with no abort accepted: from `I524B`, `verify_keccak` (60) on the
  sixth row's point and its values from the 40th on, to `I541B`. The two bounds checks before the call never fail:
  `RowsW` gives six rows (`evaluations[OP_KECCAK]`, label 526) and the sixth row's values `TABLE_WIDTHS[5] = 92` long
  (`values[40..65]`, label 529). The call goes through `vkSealedB`, `WalkT.vk_sealed` over the no-abort contract
  (`BoolB2b5.verifyKeccakW`'s statement): its precondition `VerifyKeccakB.PreB` adds to `VerifyKeccakT.PreT` no
  ground challenge waiting and the stream `Placed` (`TB`), the depth `12` and `log_steps ≤ 30` (the `Layout`'s,
  `LayoutOk.keccak`), and `Fits vkBudget` (`cS6_ok`, `TB`'s `k5`); its postcondition's `PostXL` gives `I541B`'s result
  shape at the `Layout`'s `log_steps`.

  The call writes only its result, the sponge and the stream offset, all in `walk`'s frame between the transcript and
  the `Layout` or in the result's slot, and keeps the heap below `NEXT`: so the `Layout` (`layM_keepA`, over
  `builtLayoutAt_keep`), the out-of-domain point's length, and the column claims fitting the `Layout`
  (`claimsFit_keep`: a claim's words, its placement and the `Layout`'s words kept) are kept.

  ## Main definitions

  * `VkPreB`, `VkPostB`

  ## Main results

  * `layM_keepA`, `claimOk_keep`, `plAt_lt`, `claimsFit_keep`, `claims_below`, `vkSealedB`, `logSteps_word`,
    `depth_word`, `fin541B`, `s6B`
-/

import Rv64mc.Proof.WalkB.Defs
import Rv64mc.Proof.WalkT.S6
import Rv64mc.Proof.Layout.BuildLayoutF.TailOkLay
import Rv64mc.Proof.Layout.AddScaledVals
import Rv64mc.Proof.Keccak.VerifyKeccakB

namespace Rv64mc.Proof.WalkB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Spec.Transcript
open Rv64mc.Proof.WalkT (Inv Goes Ctx sp tr BaseM LayS VkPre VkPost B6 row5 row5_w I524 I541 X192)
open Rv64mc.Proof.Runtime.VecReprT (VecT BufT)
open Rv64mc.Proof.Runtime.WinB (Placed)
open Rv64mc.Proof.Transcript.TranscriptOkB (Ground StreamPlaced)
open Rv64mc.Proof.Runtime.ExtendDesugaredB (ClaimOk nOf)
open Rv64mc.Proof.Bus.OnStackBL (plAt)
open Rv64mc.Spec.Layout.BuildLayout (BuiltLayoutAt)
open Rv64mc.Proof.Layout.LayoutOkB (LayoutOkI)
open Rv64mc.Gen.Verifier.Walk (Link tmpl)

variable {env : Env}

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-! ## The `Layout` kept (as `WalkB.S8`'s) -/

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
theorem layM_keepA {top : Word} {regs : Reg → Word} {m M X : MachineState} {P Q : Model.LayoutRust → Prop}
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

/-! ## The column claims kept -/

/-- **A claim fitting the `Layout` at `l`, kept** by a memory keeping the claim's two words, the `Layout`'s three
    words and the placement's two. -/
theorem claimOk_keep {c l : Word} {M X : MachineState} (h : ClaimOk c l M)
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
theorem plAt_lt {c la : Word} {M : MachineState} {l : Model.LayoutRust} {bc : Model.BytecodeRust}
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
theorem claimsFit_keep {q la : Word} {n K : Nat} {M X : MachineState} {l : Model.LayoutRust}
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
theorem claims_below {c q l : Word} {M : MachineState} (h : WalkT.ClaimsV env M c q l) :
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

/-! ## The call -/

/-- `verify_keccak`'s arguments at its call (label 540) with no abort, sealed: `VkPre`, no ground challenge waiting,
    the stream `Placed`, `log_steps` (`a2`, the word at `sp + 0x2b0`) at most `30`, the depth (`a3`) above `8` and
    at most `12`, the heap holding `cS6`. -/
@[irreducible] def VkPreB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (r : Reg → Word)
    (M' : MachineState) : Prop :=
  VkPre env ret top regs m r M' ∧ Ground M' (tr top) false ∧ StreamPlaced env M' (tr top) ∧
    r .x12 = M'.getMem (top + 18446744073709551040#64) ∧ (r .x12).toNat ≤ 30 ∧ 8 < (r .x13).toNat ∧
    (r .x13).toNat ≤ 12 ∧ (env.next M').toNat + cS6 ≤ env.heapEnd.toNat

/-- After `verify_keccak` with no abort, sealed: `VkPost`, `NEXT` within `cS6`, the stream `Placed`, the heap below
    `NEXT`, the `Layout`, the words at or above `top`, the out-of-domain point's length and the column claims'
    pointer kept; unless `Err`, no ground challenge waiting and the result's shape at `log_steps`. -/
@[irreducible] def VkPostB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (r : Reg → Word)
    (M' : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  VkPost env ret top regs m r M' r' m' ∧ (env.next m').toNat ≤ (env.next M').toNat + cS6 ∧
    StreamPlaced env m' (tr top) ∧ HeapKept env M' m' ∧ Keeps M' m' (lay top) 192 ∧
    (∀ b : Word, top.toNat ≤ b.toNat → m'.getMem b = M'.getMem b) ∧
    m'.getMem (top + 18446744073709550448#64) = M'.getMem (top + 18446744073709550448#64) ∧
    m'.getMem (top + 18446744073709551328#64) = M'.getMem (top + 18446744073709551328#64) ∧
    (m'.getMem (slot top) ≠ 18446744073709551615#64 →
      Ground m' (tr top) false ∧
        (m'.getMem (slot top + 16#64)).toNat = (M'.getMem (top + 18446744073709551040#64)).toNat + 6 ∧
        (m'.getMem (slot top + 40#64)).toNat = 64 ∧
        (m'.getMem (slot top + 48#64) ≠ 18446744073709551615#64 →
          (m'.getMem (slot top + 64#64)).toNat = (M'.getMem (top + 18446744073709551040#64)).toNat + 6))

/-- A word between `t - lo` and `t - lo + n` lies in the frame below the saved slots. -/
private theorem win6 {t a lo n : Nat} (h1 : t - lo ≤ a) (h2 : a < t - lo + n) (hl : lo ≤ 1264) (hn : n + 104 ≤ lo)
    (ht : 1264 ≤ t) : t - 1264 ≤ a ∧ a + 104 < t := by omega

/-- A word of the result is none of the frame words `B6` reads. -/
private theorem nwS {t a b : Nat} (h1 : t - 560 ≤ a) (h2 : a < t - 560 + 88) (ht : 1264 ≤ t)
    (hb : (t - 1184 ≤ b ∧ b < t - 1112) ∨ (t - 752 ≤ b ∧ b < t - 560) ∨ (t - 296 ≤ b ∧ b < t - 272)) :
    a ≠ b := by omega

/-- A word of the sponge is none of the frame words `B6` reads. -/
private theorem nwT {t a b : Nat} (h1 : t - 1112 ≤ a) (h2 : a < t - 1112 + 328) (ht : 1264 ≤ t)
    (hb : (t - 1184 ≤ b ∧ b < t - 1112) ∨ (t - 752 ≤ b ∧ b < t - 560) ∨ (t - 296 ≤ b ∧ b < t - 272)) :
    a ≠ b := by omega

/-- **`verify_keccak`'s no-abort contract at its call** (label 540), from `VkPreB` to `VkPostB`. -/
theorem vkSealedB {p : Lprog (Op Reg) Reg} {j needK : Nat} {ret top : Word} {regs : Reg → Word} {m : MachineState}
    (hvk : HoldsT env p j needK (Keccak.VerifyKeccakB.PreB env)
      (fun regs m r' m' => Keccak.VerifyKeccakB.PostB env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + Keccak.VerifyKeccakB.vkBudget regs m) Keccak.VerifyKeccakT.Out)
    (hC : Ctx env top regs m) (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat) (htop : top.toNat ≤ 0xc0000000)
    (hal : top.toNat % 16 = 0) :
    HoldsT env p j needK (VkPreB env ret top regs m) (VkPostB env ret top regs m) Keccak.VerifyKeccakT.Out := by
  have hl := env.layout
  have hsp : (sp top).toNat = top.toNat - 1264 := by tn
  have es : (top + 18446744073709551056#64).toNat = top.toNat - 560 := by tn
  have etr' : (tr top).toNat = top.toNat - 1112 := by tn
  refine Isa.TContract.mono hvk (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP⟩, hc⟩ => ?_)
    (fun _ _ _ _ _ _ _ h => h)
  · unfold VkPreB at hcp
    obtain ⟨hv, hG, hS, -, h30, hd1, hd2, hfit⟩ := hcp
    unfold VkPre at hv
    obtain ⟨e2, e10, e11, s1, s2, hB, -⟩ := hv
    have hnM : (env.next M').toNat ≤ env.heapEnd.toNat := hB.1.1.2.1
    have hnm : (env.next m).toNat ≤ (env.next M').toNat := hB.1.1.1
    have hP1 := hC.pO.1
    simp only [Layouts.Proof.byteSize] at hP1
    refine ⟨?_, ?_, ?_, hd1, hd2, ?_⟩
    · unfold Keccak.VerifyKeccakT.PreT
      rw [e2, e10, e11]
      refine ⟨hB.2.1, hB.2.2.1, .inr ⟨by omega, by omega⟩, by rw [es]; omega, ⟨.inr (by rw [es, hsp]; omega),
        by omega⟩, by unfold Rv64mc.Spec.Transcript.Apart; simp only [Layouts.Transcript.byteSize]
                      rw [es, etr']; omega,
        by rw [hB.2.2.2]; unfold Rv64mc.Spec.Transcript.Apart; simp only [Layouts.Proof.byteSize]; rw [es]
           rcases hP1 with h | h <;> omega, s1, s2⟩
    · rw [e11]; exact hG
    · rw [e11]; exact hS
    · unfold Fits Keccak.VerifyKeccakB.vkBudget
      exact le_trans (Nat.add_le_add_left (cS6_ok (by omega) hd2) _) hfit
  · have he2 := hpre.1.1.2
    have hcp := hpre.1.2.2.2.2.1
    unfold VkPreB at hcp
    obtain ⟨hv, -, hS, e12, h30, -, hd2, -⟩ := hcp
    unfold VkPre at hv
    obtain ⟨e2, e10, e11, -, -, hB, hO, hL, h3, hCl, h70⟩ := hv
    have e2' : top' = sp top := he2.symm.trans e2
    subst e2'
    refine ⟨⟨ha, hf, hst, ?_⟩, hc⟩
    obtain ⟨⟨hPT, hXL⟩, hnx⟩ := hP
    unfold Keccak.VerifyKeccakT.PostT at hPT
    rw [e11, e10] at hPT
    obtain ⟨hT, -, hP328, hres⟩ := hPT
    have e336 : (tr top + BitVec.ofNat 64 Layouts.Transcript.stream_offset).toNat = top.toNat - 776 := by
      simp only [Layouts.Transcript.stream_offset]; rw [toNat_add_ofNat (by omega)]; omega
    have hO' : ∀ a, Keccak.VerifyKeccakT.Out r M' a → InRange (top + 18446744073709551056#64) 88 a ∨
        InRange (tr top) Layouts.Sponge.byteSize a ∨ a = tr top + BitVec.ofNat 64 Layouts.Transcript.stream_offset :=
      fun a h => by unfold Keccak.VerifyKeccakT.Out at h; rwa [e10, e11] at h
    have hon : ∀ a, Keccak.VerifyKeccakT.Out r M' a →
        (top.toNat - 560 ≤ a.toNat ∧ a.toNat < top.toNat - 472) ∨
          (top.toNat - 1112 ≤ a.toNat ∧ a.toNat < top.toNat - 784) ∨ a.toNat = top.toNat - 776 := fun a h => by
      rcases hO' a h with h | h | h
      · unfold InRange at h; rw [es] at h; omega
      · unfold InRange at h; simp only [Layouts.Sponge.byteSize] at h; rw [etr'] at h; omega
      · rw [h, e336]; omega
    have ho : ∀ a, Keccak.VerifyKeccakT.Out r M' a → top.toNat - 1264 ≤ a.toNat ∧ a.toNat + 104 < top.toNat :=
      fun a h => by
        rcases hO' a h with h | h | h
        · unfold InRange at h; rw [es] at h; exact win6 h.1 h.2 (by decide) (by decide) (by omega)
        · unfold InRange at h; simp only [Layouts.Sponge.byteSize] at h; rw [etr'] at h
          exact win6 h.1 h.2 (by decide) (by decide) (by omega)
        · rw [h, e336]; omega
    have nw : ∀ b : Word, (top.toNat - 1184 ≤ b.toNat ∧ b.toNat < top.toNat - 1112) ∨
        (top.toNat - 752 ≤ b.toNat ∧ b.toNat < top.toNat - 560) ∨
        (top.toNat - 296 ≤ b.toNat ∧ b.toNat < top.toNat - 272) → ¬ Keccak.VerifyKeccakT.Out r M' b :=
      fun b hb h => by
        rcases hO' b h with h | h | h
        · unfold InRange at h; rw [es] at h
          exact nwS h.1 h.2 (by omega) hb rfl
        · unfold InRange at h; simp only [Layouts.Sponge.byteSize] at h; rw [etr'] at h
          exact nwT h.1 h.2 (by omega) hb rfl
        · rw [h, e336] at hb; omega
    obtain ⟨hB', hO'', rd, hb⟩ := WalkT.base_call_b hB hO hC hlim hf hc hst ho
      (fun a h1 h2 => hf.getMem_above (by omega) (BitVec.le_def.1 h1) h2) hT hP328
    have k : ∀ b : Word, (top.toNat - 1184 ≤ b.toNat ∧ b.toNat < top.toNat - 1112) ∨
        (top.toNat - 752 ≤ b.toNat ∧ b.toNat < top.toNat - 560) ∨
        (top.toNat - 296 ≤ b.toNat ∧ b.toNat < top.toNat - 272) → m'.getMem b = M'.getMem b :=
      fun b hb' => rd b (by rcases hb' with h | h | h <;> exact (Nat.sub_le_sub_left (by decide) _).trans h.1)
        (nw b hb')
    have kt : ∀ b : Word, top.toNat ≤ b.toNat → m'.getMem b = M'.getMem b :=
      fun b hb' => rd b (by omega) fun h => by have := ho b h; omega
    have k3c8 := k (top + 18446744073709551320#64) (.inr (.inr ⟨by tn, by tn⟩))
    have k3d0 := k (top + 18446744073709551328#64) (.inr (.inr ⟨by tn, by tn⟩))
    have k3d8 := k (top + 18446744073709551336#64) (.inr (.inr ⟨by tn, by tn⟩))
    have k70 := k (top + 18446744073709550464#64) (.inl ⟨by tn, by tn⟩)
    have k60 := k (top + 18446744073709550448#64) (.inl ⟨by tn, by tn⟩)
    have hnm : (env.next m).toNat ≤ (env.next M').toNat := hB.1.1.1
    have hK : HeapKept env M' m' := ⟨hf.1, hb⟩
    have hpw : ∀ j : Nat, j + 8 ≤ 48 →
        m'.getMem (regs .x13 + BitVec.ofNat 64 j) = M'.getMem (regs .x13 + BitVec.ofNat 64 j) := fun j hj => by
      have hpO := hC.pO
      simp only [Layouts.Proof.byteSize] at hpO
      have := hpO.2
      have e : (regs .x13 + BitVec.ofNat 64 j).toNat = (regs .x13).toNat + j := toNat_add_ofNat (by omega)
      rcases hpO.1 with h | h
      · exact hb _ (by omega)
      · exact kt _ (by omega)
    have hSP : StreamPlaced env m' (tr top) := by
      unfold StreamPlaced at hS ⊢
      rw [hP328, hB.2.2.2]
      rw [hB.2.2.2] at hS
      rw [hpw 16 (by decide), hpw 8 (by decide)]
      rcases hS with h | h
      · exact .inl h
      · right; unfold Placed at h ⊢; have := hf.1; omega
    have hlk : Keeps M' m' (lay top) 192 := fun b hb' => by
      unfold InRange at hb'
      rw [show (lay top).toNat = top.toNat - 752 by tn] at hb'
      exact k b (.inr (.inl ⟨hb'.1, by omega⟩))
    unfold Keccak.VerifyKeccakB.PostXL at hXL
    rw [e10, e11, e12] at hXL
    unfold VkPostB VkPost B6
    rw [k3c8, k3d0, k3d8, k70]
    refine ⟨⟨⟨hB', hO'', WalkT.layS_keep_b hL hlim hf.1 hb fun b h1 h2 => k b (.inr (.inl ⟨h1, h2⟩)),
      WalkT.w3_keep_b h3 hlim hf.1 hb fun b h1 h2 =>
        k b (.inl ⟨h1, Nat.lt_of_lt_of_le h2 (Nat.sub_le_sub_left (by decide) _)⟩),
      WalkT.claimsV_keep_b hCl hf.1 hb, h70⟩, rfl, hres⟩, ?_, hSP, hK, hlk, kt, k60, rfl, hXL⟩
    unfold Keccak.VerifyKeccakB.vkBudget at hnx
    exact le_trans hnx (Nat.add_le_add_left (cS6_ok (by omega) hd2) _)

/-! ## The part -/

/-- The `Layout`'s `log_steps` word (`sp + 0x2b0`), at most `30`. -/
theorem logSteps_word {top : Word} {M : MachineState} {l : Model.LayoutRust} {bc : Model.BytecodeRust}
    (hB : BuiltLayoutAt env M (lay top) l bc) (hOk : LayoutOkI l) :
    (M.getMem (top + 18446744073709551040#64)).toNat = l.keccak.logSteps ∧ l.keccak.logSteps ≤ 30 := by
  have h := hB.keccakLogSteps
  rw [show lay top + BitVec.ofNat 64 (Layouts.Layout.keccak + Layouts.KeccakShape.log_steps) =
    top + 18446744073709551040#64 by simp only [lay, BitVec.add_assoc]; rfl] at h
  have h30 := hOk.ok.keccak.2.2
  rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact ⟨rfl, h30⟩

/-- The `Layout`'s depth word (`sp + 0x2b8`): `12`. -/
theorem depth_word {top : Word} {M : MachineState} {l : Model.LayoutRust} {bc : Model.BytecodeRust}
    (hB : BuiltLayoutAt env M (lay top) l bc) (hOk : LayoutOkI l) :
    (M.getMem (top + 18446744073709551048#64)).toNat = 12 := by
  have h := hB.keccakDepth
  rw [show lay top + BitVec.ofNat 64 (Layouts.Layout.keccak + Layouts.KeccakShape.depth) =
    top + 18446744073709551048#64 by simp only [lay, BitVec.add_assoc]; rfl, hOk.ok.keccak.1] at h
  rw [h]
  rfl

/-- **`I541B`'s facts beyond `I541`** after the call from `I524B`'s memory `M`: the stream `Placed`, `NEXT` within
    `k6`, `LayM` with `OodW`, the column claims fitting, the result's shape. -/
theorem fin541B {ret top : Word} {regs R r r' : Reg → Word} {m M X : MachineState}
    (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat) (hC : Ctx env top regs m)
    (hI : I524B env ret top regs m R M) (hP : VkPostB env ret top regs m r M r' X) :
    StreamPlaced env X (tr top) ∧ (env.next X).toNat ≤ (env.next m).toNat + k6 ∧
      LayM env X (lay top) fun l => OodW top X l ∧
        ClaimsFit (X.getMem (top + 18446744073709551328#64)) (lay top)
          (X.getMem (top + 18446744073709551336#64)).toNat 159 X ∧
        (X.getMem (slot top) ≠ 18446744073709551615#64 →
          Ground X (tr top) false ∧ (X.getMem (slot top + 16#64)).toNat = l.keccak.logSteps + 6 ∧
            (X.getMem (slot top + 40#64)).toNat = 64 ∧
            (X.getMem (slot top + 48#64) ≠ 18446744073709551615#64 →
              (X.getMem (slot top + 64#64)).toNat = l.keccak.logSteps + 6)) := by
  obtain ⟨⟨⟨-, -, hB, -⟩, hLS, -, hCl, -⟩, hTB, hLM⟩ := hI
  unfold VkPostB at hP
  obtain ⟨hv, hnx, hSP, hK, hlk, kt, k60, k3d0, hXL⟩ := hP
  unfold VkPost at hv
  have k3d8 := hv.2.1
  obtain ⟨lm, hLW⟩ := hLS.1
  have hbc : M.getMem (lay top + 144#64) = regs .x11 := hLW.2.2.2.2.2.2.1
  have hnm : (env.next m).toNat ≤ (env.next M).toNat := hB.1.1.1
  refine ⟨hSP, ?_, layM_keepA hlim hC hbc hnm hK hlk kt hLM fun l bc hBL _ hOk hPl => ⟨?_, ?_, ?_⟩⟩
  · have h1 := hTB.2.2
    have e6 : k6 = k5 + cS6 := rfl
    rw [e6]
    linarith
  · have hO := hPl.1
    unfold OodW at hO ⊢; rw [k60]; exact hO
  · rw [k3d0, k3d8]
    exact claimsFit_keep hPl.2.1 hBL hK (by rw [show (lay top).toNat = top.toNat - 752 by tn]; omega) hlk
      (claims_below hCl)
  · intro hne
    obtain ⟨hG, h16, h40, h64⟩ := hXL hne
    have hls := (logSteps_word hBL hOk).1
    rw [hls] at h16 h64
    exact ⟨hG, h16, h40, h64⟩

/-- **`S6B`**: from `I524B`, `verify_keccak` with no abort, to `I541B`. -/
theorem s6B (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needK : Nat} (hnK : 1264 + needK ≤ need)
    (hvk : HoldsT env p L.verifyKeccak.idx needK (Keccak.VerifyKeccakB.PreB env)
      (fun regs m r' m' => Keccak.VerifyKeccakB.PostB env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + Keccak.VerifyKeccakB.vkBudget regs m) Keccak.VerifyKeccakT.Out) :
    S6B env p i need := by
  intro Q ret top rest regs m hstk hal hW hx2 hC hCB houts R M hI
  have g541 : Goes env p i Q ret top rest regs m 1082 I541B := houts (1082, I541B) (by simp)
  clear houts
  have hlim : env.stackLimit.toNat + 1264 ≤ top.toNat := by omega
  have htop := hW.top_le
  have hIB := hI
  obtain ⟨⟨⟨hR, hR8, hB, hO⟩, hLS, hW3, hCl, h22, hRows, h13, h70⟩, hTB, hLM⟩ := hI
  have hfit : (env.next M).toNat + cS6 ≤ env.heapEnd.toNat := by
    have f1 := hTB.2.2
    have f2 := hCB.fit
    have ew : wB = k5 + cS6 + cS7 + cS8 + cS9 + cP66 := rfl
    rw [ew] at f2
    linarith
  obtain ⟨l, bc, hBL, hOk, -, -, -, hRW⟩ := hLM
  have hn6 : (M.getMem (top + 18446744073709550392#64)).toNat = 6 := hRW.1
  have h92 : (M.getMem (M.getMem (top + 18446744073709550400#64) + 280#64)).toNat = 92 := by
    have := (hRW.2 5 (by decide)).2.1
    rw [Runtime.VecHdrT.vecLen_eq, BitVec.add_assoc] at this
    exact this
  obtain ⟨hls, h30⟩ := logSteps_word hBL hOk
  have hd := depth_word hBL hOk
  have hvk' := vkSealedB (ret := ret) hvk hC hlim htop hal
  have hR' : R .x2 = top + 18446744073709550352#64 := hR
  clear hR
  have hlay := env.layout
  have esp : (top + 18446744073709550352#64).toNat = top.toNat - 1264 := by tn
  have hst : env.Static M := hB.1.2.2.1
  have hnx : (env.next M).toNat ≤ env.heapEnd.toNat := hB.1.1.2.1
  have hW' : Windows env (top + 18446744073709550352#64) M := (hW.after hB.1.2.1 hB.1.1.1).callee (by omega)
  have hB6 : B6 env ret top regs m M := ⟨hB, hO, hLS, hW3, hCl, h70⟩
  have h5 := PLift.up fun hc => row5_w hRows h13 hc hW'
  have hX := PLift.up (And.intro hB6 (And.intro hRows (And.intro hTB (And.intro hfit (And.intro hls hd)))))
  replace hC := fun (_ : True) => hC
  replace hIB := fun (_ : True) => hIB
  clear hB hO hLS hW3 hCl h70 hB6 hRows hTB hfit hls hd hBL hOk hRW hCB
  rv_introT hR'
  rv_symT hp stop [1082, 1496, 1518] with [hL, hlim] using [hvk']
  -- `evaluations[OP_KECCAK]`: six rows
  · exfalso; have := BitVec.le_def.1 hc; rw [h13] at this; simp only [BitVec.toNat_ofNat] at this; omega
  · exact (h5.down (by assumption)).2.2.2.1
  · exact (h5.down (by assumption)).2.2.2.2
  -- `values[40..65]`: `92` values
  · exfalso; have := BitVec.le_def.1 hc; simp only [BitVec.toNat_ofNat] at this; omega
  · exact (h5.down (by assumption)).1.1
  · exact (h5.down (by assumption)).1.2
  · exact (h5.down (by assumption)).2.1.1
  · exact (h5.down (by assumption)).2.1.2
  · exact (h5.down (by assumption)).2.2.1.1
  · exact (h5.down (by assumption)).2.2.1.2
  · obtain ⟨hB6, hRows, hTB, hfit, hls, hd⟩ := hX.down
    rw [h13] at hc_1
    obtain ⟨v1, v2⟩ := row5 hRows (BitVec.lt_def.1 hc_1)
    have o1 := Rv64mc.Proof.Keccak.VerifyKeccakT.vecOk_of v1
    have o2 := Rv64mc.Proof.Keccak.VerifyKeccakT.vecOk_of v2
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at o1 o2
    have hl := BitVec.lt_def.1 hc
    simp only [BitVec.toNat_ofNat] at hl
    unfold VkPreB
    refine ⟨?_, hTB.1, hTB.2.1, rfl, ?_, ?_, ?_, hfit⟩
    rotate_left
    · show (M.getMem (top + 18446744073709551040#64)).toNat ≤ 30
      rw [hls]; exact h30
    · show 8 < (M.getMem (top + 18446744073709551048#64)).toNat
      rw [hd]; decide
    · show (M.getMem (top + 18446744073709551048#64)).toNat ≤ 12
      rw [hd]
    unfold VkPre
    refine ⟨rfl, rfl, rfl, Multilinear.OwnSliceT.OwnSlice.of_bufT o1.1 o1.2.1 hnx, ?_, hB6⟩
    have s2 := ((Multilinear.OwnSliceT.OwnSlice.of_bufT (top := top + 18446744073709550352#64) o2.1 o2.2.1
      hnx).drop (k := 40) (by omega)).take (k := 25) (by omega)
    rw [show (640#64 : Word) = BitVec.ofNat 64 (16 * 40) from rfl]
    exact s2
  · have hfin := fin541B hlim (hC trivial) (hIB trivial) hret1_16
    unfold VkPostB at hret1_16
    obtain ⟨hv, -⟩ := hret1_16
    unfold VkPost at hv
    obtain ⟨⟨bB, bO, bL, b3, bC, b70⟩, k3d8, bres⟩ := hv
    exact g541 _ _ ⟨⟨⟨rfl, hR8, bB, bO⟩, bL, b3, bC, h22.trans k3d8.symm, bres, b70⟩, hfin⟩

end Rv64mc.Proof.WalkB

/-- info: 'Rv64mc.Proof.WalkB.s6B' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.WalkB.s6B
