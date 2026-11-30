/-
  Rv64mc.Proof.WalkC.S9Defs

  What `walk`'s combined part `S9` (template labels 665 to 690) needs beyond `Defs.lean`: a stronger join at label
  665 inside this worker's chain, and the stack claims kept and extended in memory.

  **The join `I665E`** (step 665): `I665C` and the functional facts at a memory `M0` before the stack claims' buffer
  was written (`X665`): the transcript and the ghosts (`FrF`) there, `G` there, `M` changing only the header, the
  stack below `sp` and fresh allocations since, the buffer allocated since `M0` when it has room, and the claims at
  `M` with each of their weights' buffers below `M0`'s `NEXT` or apart from the stack claims' buffer (`ClaimsR`).
  `S9`'s stores into a buffer with room land above `M0`'s `NEXT` and apart from every weight's buffer, so they keep
  the transcript, the ghosts and the claims; `I665C`'s facts at `M` alone do not place them apart (`claimsAt_move`
  needs the buffers off the store). `i665C_of_E` gives `I665C` back.

  **The claims in memory.** `WR` and `ClaimsR` state a property `O` of each weight's buffers (start and length);
  `claimsR_of_at` gives them `Live` from `ClaimsAt`, `claimsR_move` moves them with the claims' words,
  `claimsAt_move` moves `ClaimsAt` to where the claims' words are copied when every buffer is kept, and `oodAt` gives
  the out-of-domain claim's `ClaimsAt` from its words.

  ## Main definitions

  * `WR`, `ClaimsR`, `X665`, `I665E`

  ## Main results

  * `eVecAt_move`, `claimsR_of_at`, `claimsR_imp`, `claimsR_move`, `claimsAt_move`, `oodAt`, `frF_keepE`,
    `i665C_of_E`
-/

import Rv64mc.Proof.WalkC.Defs
import Rv64mc.Proof.WalkW.S3Bus
import Rv64mc.Proof.WalkW.S2Call
import Rv64mc.Proof.Transcript.SpongeMem

namespace Rv64mc.Proof.WalkC

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Compile
open Rv64mc.Spec.Runtime Rv64mc.Spec.Transcript
open Rv64mc.Proof.WalkT (Goes Ctx sp tr fw Hdr G Agree)
open Rv64mc.Proof.WalkW (InvW Gh GhOk FrF RunEq Rest kOpen stackClaims F665 lay rootA)
open Rv64mc.Proof.WalkB (I665X)
open Rv64mc.Spec.Whir.StackedOpening (ClaimsAt)
open Rv64mc.Spec.Whir.StackWeight (StackWeightAt)
open Rv64mc.Spec.Whir.RingWeight (EVecAt RingWeightAt)
open Rv64mc.Proof.Runtime.ExtendDesugaredWT (add_add add0)

variable {env : Env}

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-! ## The weights' buffers -/

/-- **A property `O` of each buffer of the weight `w` at `a`** (its start and its length in bytes). -/
def WR (M : MachineState) (a : Word) (O : Nat → Nat → Prop) : Model.StackWeightRust → Prop
  | .eq pt => O (vecPtr M (a + BitVec.ofNat 64 Layouts.StackWeight.Eq.f0)).toNat (16 * pt.length)
  | .ring w =>
      O (vecPtr M (a + BitVec.ofNat 64 Layouts.StackWeight.Ring.f0 + BitVec.ofNat 64 Layouts.RingWeight.point)).toNat
        (16 * w.point.length) ∧
      O (vecPtr M (a + BitVec.ofNat 64 Layouts.StackWeight.Ring.f0 +
        BitVec.ofNat 64 Layouts.RingWeight.coefficients)).toNat (16 * w.coefficients.length)
  | .placedRing _ w =>
      O (vecPtr M (a + BitVec.ofNat 64 Layouts.StackWeight.PlacedRing.f1 +
        BitVec.ofNat 64 Layouts.RingWeight.point)).toNat (16 * w.point.length) ∧
      O (vecPtr M (a + BitVec.ofNat 64 Layouts.StackWeight.PlacedRing.f1 +
        BitVec.ofNat 64 Layouts.RingWeight.coefficients)).toNat (16 * w.coefficients.length)

/-- **`O` of every weight's buffers** of the claims `cs` from `a`. -/
def ClaimsR (M : MachineState) (a : Word) (cs : List (Model.StackWeightRust × E)) (O : Nat → Nat → Prop) : Prop :=
  ∀ k (h : k < cs.length),
    WR M (a + BitVec.ofNat 64 (Layouts.StackClaim.byteSize * k + Layouts.StackClaim.f0)) O cs[k].1

theorem wR_imp {M : MachineState} {a : Word} {O1 O2 O3 : Nat → Nat → Prop} {w : Model.StackWeightRust}
    (h1 : WR M a O1 w) (h2 : WR M a O2 w) (h : ∀ s n, O1 s n → O2 s n → O3 s n) : WR M a O3 w := by
  cases w with
  | eq pt => exact h _ _ h1 h2
  | ring w => exact ⟨h _ _ h1.1 h2.1, h _ _ h1.2 h2.2⟩
  | placedRing q w => exact ⟨h _ _ h1.1 h2.1, h _ _ h1.2 h2.2⟩

theorem claimsR_imp {M : MachineState} {a : Word} {cs : List (Model.StackWeightRust × E)}
    {O1 O2 O3 : Nat → Nat → Prop} (h1 : ClaimsR M a cs O1) (h2 : ClaimsR M a cs O2)
    (h : ∀ s n, O1 s n → O2 s n → O3 s n) : ClaimsR M a cs O3 :=
  fun k hk => wR_imp (h1 k hk) (h2 k hk) h

/-- A vector's buffer is live. -/
theorem eVecAt_live {M : MachineState} {h : Word} {xs : List E} (hv : EVecAt env M h xs) :
    (vecPtr M h).toNat + 16 * xs.length ≤ (env.next M).toNat := by
  obtain ⟨ptr, cap, v, hl⟩ := hv
  rw [v.ptr_eq]; unfold Env.Live at hl; simpa only [Layouts.E.byteSize] using hl

/-- **Every weight's buffers live**, from `ClaimsAt`. -/
theorem claimsR_of_at {M : MachineState} {a : Word} {cs : List (Model.StackWeightRust × E)}
    (h : ClaimsAt env M a cs) : ClaimsR M a cs fun s n => s + n ≤ (env.next M).toNat := by
  intro k hk
  have hw := (h.2 k hk).1
  generalize cs[k].1 = w at hw ⊢
  cases w with
  | eq pt => exact eVecAt_live hw.2
  | ring w => exact ⟨eVecAt_live hw.2.1, eVecAt_live hw.2.2⟩
  | placedRing q w => exact ⟨eVecAt_live hw.2.2.2.1, eVecAt_live hw.2.2.2.2⟩

/-- The words `o` bytes into a claim, as offsets into the claims' run. -/
theorem claim_word {M X : MachineState} {a a' : Word} {n k : Nat}
    (hw : ∀ c, c < 80 * n → c % 8 = 0 → X.getMem (a' + BitVec.ofNat 64 c) = M.getMem (a + BitVec.ofNat 64 c))
    (hk : k < n) (o : Nat) (ho : o + 8 ≤ 80) (ho8 : o % 8 = 0) :
    X.getMem (a' + BitVec.ofNat 64 (Layouts.StackClaim.byteSize * k + Layouts.StackClaim.f0) + BitVec.ofNat 64 o) =
      M.getMem (a + BitVec.ofNat 64 (Layouts.StackClaim.byteSize * k + Layouts.StackClaim.f0) +
        BitVec.ofNat 64 o) := by
  rw [add_add, add_add]
  exact hw _ (by simp only [Layouts.StackClaim.byteSize, Layouts.StackClaim.f0]; omega)
    (by simp only [Layouts.StackClaim.byteSize, Layouts.StackClaim.f0]; omega)

/-- A vector header `o` bytes into a claim. -/
theorem claim_vec {M X : MachineState} {A A' : Word}
    (hw : ∀ o, o + 8 ≤ 80 → o % 8 = 0 → X.getMem (A' + BitVec.ofNat 64 o) = M.getMem (A + BitVec.ofNat 64 o))
    (o : Nat) (ho : o + 24 ≤ 80) (ho8 : o % 8 = 0) :
    vecPtr X (A' + BitVec.ofNat 64 o) = vecPtr M (A + BitVec.ofNat 64 o) ∧
      vecCap X (A' + BitVec.ofNat 64 o) = vecCap M (A + BitVec.ofNat 64 o) ∧
      vecLen X (A' + BitVec.ofNat 64 o) = vecLen M (A + BitVec.ofNat 64 o) := by
  unfold vecPtr vecCap vecLen
  simp only [Layouts.Vec.ptr, Layouts.Vec.cap, Layouts.Vec.len, add_add]
  exact ⟨hw _ (by omega) (by omega), hw _ (by omega) (by omega), hw _ (by omega) (by omega)⟩

/-- A vector header `o1 + o2` bytes into a claim. -/
theorem claim_vec2 {M X : MachineState} {A A' : Word}
    (hw : ∀ o, o + 8 ≤ 80 → o % 8 = 0 → X.getMem (A' + BitVec.ofNat 64 o) = M.getMem (A + BitVec.ofNat 64 o))
    (o1 o2 : Nat) (ho : o1 + o2 + 24 ≤ 80) (ho8 : (o1 + o2) % 8 = 0) :
    vecPtr X (A' + BitVec.ofNat 64 o1 + BitVec.ofNat 64 o2) = vecPtr M (A + BitVec.ofNat 64 o1 + BitVec.ofNat 64 o2) ∧
      vecCap X (A' + BitVec.ofNat 64 o1 + BitVec.ofNat 64 o2) =
        vecCap M (A + BitVec.ofNat 64 o1 + BitVec.ofNat 64 o2) ∧
      vecLen X (A' + BitVec.ofNat 64 o1 + BitVec.ofNat 64 o2) =
        vecLen M (A + BitVec.ofNat 64 o1 + BitVec.ofNat 64 o2) := by
  rw [add_add, add_add]
  exact claim_vec hw _ ho ho8

/-- **A vector moved**: its header's words copied, its buffer kept, `NEXT` no lower. -/
theorem eVecAt_move {M X : MachineState} {h h' : Word} {xs : List E} (hv : EVecAt env M h xs)
    (hh : vecPtr X h' = vecPtr M h ∧ vecCap X h' = vecCap M h ∧ vecLen X h' = vecLen M h)
    (hk : ∀ b : Word, (vecPtr M h).toNat ≤ b.toNat → b.toNat < (vecPtr M h).toNat + 16 * xs.length →
      X.getMem b = M.getMem b) (hn : (env.next M).toNat ≤ (env.next X).toNat) : EVecAt env X h' xs := by
  obtain ⟨ptr, cap, v, hl⟩ := hv
  obtain ⟨hp, hc, hln⟩ := hh
  have hp0 := v.ptr_eq
  refine ⟨ptr, cap, ⟨hp.trans v.ptr_eq, hc.trans v.cap_eq, hln.trans v.len_eq, v.len_le, v.cap_lt,
    v.elems.keep fun b hb => hk b ?_ ?_⟩, ?_⟩
  · unfold InRange at hb; rw [hp0]; exact hb.1
  · unfold InRange at hb; rw [hp0]; simp only [Layouts.E.byteSize, List.length_map] at hb; omega
  · unfold Env.Live at hl ⊢; omega

/-- **The claims moved**: their words copied from `a` to `a'`, every weight's buffer kept, `NEXT` no lower, the
    new run live. -/
theorem claimsAt_move {M X : MachineState} {a a' : Word} {cs : List (Model.StackWeightRust × E)}
    (h : ClaimsAt env M a cs)
    (hw : ∀ c, c < 80 * cs.length → c % 8 = 0 → X.getMem (a' + BitVec.ofNat 64 c) = M.getMem (a + BitVec.ofNat 64 c))
    (hR : ClaimsR M a cs fun s n => ∀ b : Word, s ≤ b.toNat → b.toNat < s + n → X.getMem b = M.getMem b)
    (hn : (env.next M).toNat ≤ (env.next X).toNat) (hl : env.Live X a' (Layouts.StackClaim.byteSize * cs.length)) :
    ClaimsAt env X a' cs := by
  refine ⟨hl, fun k hk => ?_⟩
  have hW := claim_word hw hk
  have hV := claim_vec (M := M) (X := X) (fun o h1 h2 => hW o h1 h2)
  have hV2 := claim_vec2 (M := M) (X := X) (fun o h1 h2 => hW o h1 h2)
  obtain ⟨hs, he⟩ := h.2 k hk
  have hr := hR k hk
  refine ⟨?_, ?_⟩
  · generalize cs[k].1 = w at hs hr ⊢
    cases w with
    | eq pt =>
      exact ⟨(hW 0 (by decide) (by decide)).trans hs.1,
        eVecAt_move hs.2 (hV 8 (by decide) (by decide)) hr hn⟩
    | ring w =>
      obtain ⟨h0, h1, h2⟩ := hs
      refine ⟨(hW 0 (by decide) (by decide)).trans h0, ?_, ?_⟩
      · exact eVecAt_move h1 (hV2 _ _ (by decide) (by decide)) hr.1 hn
      · exact eVecAt_move h2 (hV2 _ _ (by decide) (by decide)) hr.2 hn
    | placedRing q w =>
      obtain ⟨h0, hlt, h1, h2, h3⟩ := hs
      refine ⟨(hW 48 (by decide) (by decide)).trans h0, hlt, (hW 56 (by decide) (by decide)).trans h1,
        ?_, ?_⟩
      · exact eVecAt_move h2 (hV2 _ _ (by decide) (by decide)) hr.1 hn
      · exact eVecAt_move h3 (hV2 _ _ (by decide) (by decide)) hr.2 hn
  · simp only [EAt, Layouts.E.c0, Layouts.E.c1, Layouts.StackClaim.f1] at he ⊢
    have e1 := hW 64 (by decide) (by decide)
    have e2 := hW 72 (by decide) (by decide)
    simp only [Layouts.StackClaim.f0, add_add] at e1 e2
    rw [add_add, add_add] at he ⊢
    simp only [Nat.add_zero] at e1 e2 he ⊢
    exact ⟨e1.trans he.1, e2.trans he.2⟩

/-- **`O` moved with the claims' words.** -/
theorem claimsR_move {M X : MachineState} {a a' : Word} {cs : List (Model.StackWeightRust × E)}
    {O : Nat → Nat → Prop} (h : ClaimsR M a cs O)
    (hw : ∀ c, c < 80 * cs.length → c % 8 = 0 → X.getMem (a' + BitVec.ofNat 64 c) = M.getMem (a + BitVec.ofNat 64 c)) :
    ClaimsR X a' cs O := by
  intro k hk
  have hW := claim_word hw hk
  have hV := claim_vec (M := M) (X := X) (fun o h1 h2 => hW o h1 h2)
  have hV2 := claim_vec2 (M := M) (X := X) (fun o h1 h2 => hW o h1 h2)
  have hr := h k hk
  generalize cs[k].1 = w at hr ⊢
  cases w with
  | eq pt =>
    simp only [WR] at hr ⊢; rw [(hV 8 (by decide) (by decide)).1]; exact hr
  | ring w =>
    simp only [WR] at hr ⊢
    rw [(hV2 _ _ (by decide) (by decide)).1, (hV2 _ _ (by decide) (by decide)).1]; exact hr
  | placedRing q w =>
    simp only [WR] at hr ⊢
    rw [(hV2 _ _ (by decide) (by decide)).1, (hV2 _ _ (by decide) (by decide)).1]; exact hr

/-- **The out-of-domain claim at `d`**: the `Eq` tag, the point's `Vec` header (capacity, pointer, length) over a
    live slice holding `pt`, the value's limbs. -/
theorem oodAt {X : MachineState} {d c q l : Word} {pt : List E} {v : E}
    (hd : d.toNat + 80 ≤ (env.next X).toNat)
    (h0 : X.getMem d = 0x8000000000000000#64) (h8 : X.getMem (d + 8#64) = c) (h16 : X.getMem (d + 16#64) = q)
    (h24 : X.getMem (d + 24#64) = l) (h64 : X.getMem (d + 64#64) = (Model.limbs v).1)
    (h72 : X.getMem (d + 72#64) = (Model.limbs v).2)
    (hlc : l.toNat ≤ c.toNat) (hc : c.toNat * 16 < 2 ^ 63) (hS : Spec.Bus.TableSumcheck.ESlice env X q l pt) :
    ClaimsAt env X d [(.eq pt, v)] := by
  obtain ⟨⟨hl, he⟩, hlv⟩ := hS
  have hlen : l.toNat = pt.length := by
    rw [hl, BitVec.toNat_ofNat, List.length_map]
    have := he.1
    simp only [Layouts.E.byteSize, List.length_map] at this
    omega
  refine ⟨by unfold Env.Live; simp only [Layouts.StackClaim.byteSize, List.length_singleton]; omega,
    fun k hk => ?_⟩
  obtain rfl : k = 0 := by simpa using hk
  simp only [List.getElem_cons_zero, Layouts.StackClaim.byteSize, Layouts.StackClaim.f0, Layouts.StackClaim.f1,
    Nat.mul_zero, Nat.zero_add, add0]
  refine ⟨⟨by simp only [Layouts.StackWeight.tagOffset, add0, Layouts.StackWeight.Eq.tag]; exact h0, q, c.toNat,
    ⟨?_, ?_, ?_, ?_, by omega, he⟩, ?_⟩, ?_⟩
  · unfold vecPtr; simp only [Layouts.StackWeight.Eq.f0, Layouts.Vec.ptr, add_add]; exact h16
  · unfold vecCap; simp only [Layouts.StackWeight.Eq.f0, Layouts.Vec.cap, add_add]
    rw [h8, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · unfold vecLen; simp only [Layouts.StackWeight.Eq.f0, Layouts.Vec.len, add_add]
    rw [h24, List.length_map, ← hlen, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · rw [List.length_map, ← hlen]; exact hlc
  · simpa only [Layouts.E.byteSize] using hlv
  · simp only [EAt, Layouts.E.c0, Layouts.E.c1, add_add]
    exact ⟨h64, h72⟩

/-! ## The ghosts kept -/

/-- The frame words `FrF` reads: the `Layout` (`sp + 0x200` to `sp + 0x2c0`), the out-of-domain value's limbs, point
    and the rate (`sp + 0x40` to `sp + 0x70`), the root (`sp + 0x380` to `sp + 0x3a0`). -/
def FrWE (top b : Word) : Prop :=
  (top.toNat - 752 ≤ b.toNat ∧ b.toNat < top.toNat - 560) ∨
    (top.toNat - 1200 ≤ b.toNat ∧ b.toNat < top.toNat - 1152) ∨
    (top.toNat - 368 ≤ b.toNat ∧ b.toNat < top.toNat - 336)

/-- **`FrF` kept** by a memory agreeing with the heap below `NEXT` and the words at or above `top`, and keeping the
    frame words `FrWE`; the `Layout`'s bytecode header (`q`) owned and aligned. -/
theorem frF_keepE {bc : Model.BytecodeRust} {top q : Word} {M X : MachineState} {g : Gh}
    (h : FrF env bc top M g) (hA : Agree env top M X) (hk : ∀ b, FrWE top b → X.getMem b = M.getMem b)
    (hlim : 1264 ≤ top.toNat) (hal : top.toNat % 8 = 0) (hq : M.getMem (lay top + 144#64) = q)
    (hqa : q.toNat % 8 = 0) (hqo : env.Owned M top q Layouts.Bytecode.byteSize) : FrF env bc top X g := by
  obtain ⟨hB, hD, hr, hE, h1, h2⟩ := h
  have hH : HeapKept env M X := ⟨hA.next, hA.below⟩
  refine ⟨WalkW.layKeep hB hA (fun b h1 h2 => hk b (.inl ⟨by omega, by omega⟩)) hlim hq hqa hqo, ?_,
    by rw [hk _ (.inr (.inl ⟨by tn, by tn⟩))]; exact hr, ?_,
    by rw [hk _ (.inr (.inl ⟨by tn, by tn⟩))]; exact h1, by rw [hk _ (.inr (.inl ⟨by tn, by tn⟩))]; exact h2⟩
  · refine Rv64mc.Proof.Transcript.digest_keep hD fun y h1 h2 => hk y (.inr (.inr ⟨?_, ?_⟩))
    · rw [toNat_alignToDword] at h1
      have e : (rootA top).toNat = top.toNat - 368 := by tn
      rw [e] at h1; omega
    · have e : (rootA top).toNat = top.toNat - 368 := by tn
      rw [e] at h2; omega
  · rw [hk _ (.inr (.inl ⟨by tn, by tn⟩)), hk _ (.inr (.inl ⟨by tn, by tn⟩))]
    exact WalkW.eSlice_keep hH hE

/-! ## The join at label 665 -/

/-- The stack claims' header, `sp + 0x458`. -/
abbrev sclE (top : Word) : Word := top + 18446744073709551464#64

/-- **What `S9` needs at label 665 beyond `I665C`**, for the ghosts `g`, the claims `cl`, the transcript `tk` and a
    memory `M0`: the rest of the run `kOpen` of `stackClaims` from `tk`; the transcript at `M0` `tk` and the ghosts
    at `M0` (`FrF`), `G` at `M0`; `M` changing of `M0` only the header, the stack below `sp` and fresh allocations,
    the buffer allocated since `M0` when it has room; the claims at `M` the placed ring claim and the column claims'
    stacked ones, their count the vector's length, every weight's buffers below `M0`'s `NEXT` or apart from the
    vector's buffer. -/
def X665 (env : Env) (bc : Model.BytecodeRust) (pi : List (BitVec 8)) (pf : Proof) (ret top : Word)
    (regs : Reg → Word) (m M : MachineState) : Prop :=
  ∃ (g : Gh) (q : Model.PlacementRust) (rw : Model.RingWeightRust) (rt : E)
    (cl : List LeanVM.Protocol.Verifier.ColumnClaim) (s : Model.SummaryRust) (tk : Model.TState) (M0 : MachineState),
    RunEq bc pi pf
      (kOpen g.root g.layout.stackLog g.rate.toNat (stackClaims g.layout q rw rt cl g.oodPoint g.oodValue) s) tk ∧
    GhOk bc g ∧ TranscriptAt env M0 (tr top) tk ∧ FrF env bc top M0 g ∧ G env ret top regs m M0 ∧
    env.Frame (sp top) (Hdr top) M0 M ∧
    ((vecLen M (sclE top)).toNat < (vecCap M (sclE top)).toNat →
      (env.next M0).toNat ≤ (vecPtr M (sclE top)).toNat) ∧
    ClaimsAt env M (vecPtr M (sclE top)) ((.placedRing q rw, rt) :: cl.filterMap (Model.onStackRust g.layout)) ∧
    (vecLen M (sclE top)).toNat = 1 + (cl.filterMap (Model.onStackRust g.layout)).length ∧
    ClaimsR M (vecPtr M (sclE top)) ((.placedRing q rw, rt) :: cl.filterMap (Model.onStackRust g.layout))
      fun s n => s + n ≤ (env.next M0).toNat ∨ s + n ≤ (vecPtr M (sclE top)).toNat ∨
        (vecPtr M (sclE top)).toNat + 80 * (vecCap M (sclE top)).toNat ≤ s

/-- **Step 1330, stronger** (this worker's chain): `I665C` and `X665`. -/
def I665E : InvW := fun bc pi pf env ret top regs m R M =>
  I665C bc pi pf env ret top regs m R M ∧ X665 env bc pi pf ret top regs m M

/-- `I665E` gives `I665C`. -/
theorem i665C_of_E {bc : Model.BytecodeRust} {pi : List (BitVec 8)} {pf : Proof} {ret top : Word}
    {regs R : Reg → Word} {m M : MachineState} (h : I665E bc pi pf env ret top regs m R M) :
    I665C bc pi pf env ret top regs m R M :=
  h.1

end Rv64mc.Proof.WalkC
