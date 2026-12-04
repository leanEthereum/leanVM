/-
  Rv64mcFaithful.ProofF.Transcript.Merkle.SibW

  **One level's sibling** (part 3's first half, labels 174 to 267): from `SibAt k j`, the sibling's 32 bytes loaded
  and packed into its four words (`s1`, `s9`, `s4`, `s3`), the position's bit at the level, `memset`'s arguments
  set; to `SibB k j` at label 268 (bit `0`, the node on the left) or 150 (bit `1`).

  ## Main definitions

  * `sw`, `bitAt`, `SibB`

  ## Main results

  * `shape_at`, `sibs_at`, `sib_bytes`
-/

import Rv64mcFaithful.ProofF.Transcript.Merkle.Entry
import Rv64mcFaithful.ProofF.Transcript.Merkle.Node

namespace Rv64mc.ProofF.Transcript.Merkle

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Shared Rv64mc.ProofF.Heap
open LeanVM.Parameters LeanVM.Protocol.Compile
open Rv64mc.ProofF.Transcript.NextScalars (Cx)
open Rv64mc.GenF.Verifier.Transcript.Transcript.Merkle (Link tmpl)

variable {X : Ctx} {need : Nat}

/-- Path `k`'s sibling `j`. -/
def Ctx.sib (X : Ctx) (k j : Nat) : List (BitVec 8) := (X.P k).siblings.getD j []

/-- Word `i` of path `k`'s sibling `j`. -/
def sw (X : Ctx) (k j i : Nat) : Word := (Model.digestWordsRust (X.sib k j)).getD i 0

/-- The position's bit at level `j`, as the code computes it (`srl` by `j & 63`). -/
def bitAt (X : Ctx) (k j : Nat) : Word := ((X.P k).leafIndex >>> (BitVec.ofNat 64 j &&& 63#64).toNat) &&& 1#64

/-- **Level `j`'s sibling loaded** (labels 150 and 268): `SibAt`, the sibling's words in `s1`, `s9`, `s4`, `s3`,
`memset(sp + 0x98, 0, 0x80)`'s arguments. -/
def SibB (X : Ctx) (k j : Nat) (r : Reg → Word) (M : MachineState) : Prop :=
  SibAt X k j r M ∧ r .x9 = sw X k j 0 ∧ r .x25 = sw X k j 1 ∧ r .x20 = sw X k j 2 ∧ r .x19 = sw X k j 3 ∧
    r .x10 = X.at_ 0x98 ∧ r .x11 = 0#64 ∧ r .x12 = 0x80#64

/-- Path `k`'s shape, from the phase's acceptance. -/
theorem shape_at (hPh : Ph X) {k : Nat} (hk : k < X.n) :
    (X.P k).leaf.length = X.w ∧ (X.P k).siblings.length = X.height := by
  have h3 := hPh.2.2.1
  have hk' : k < X.paths.length := hk
  have hm : X.P k ∈ X.paths := by unfold Ctx.P; rw [List.getD_eq_getElem _ _ hk']; exact List.getElem_mem _
  have := List.all_eq_true.1 h3 _ hm
  simpa using this

/-- **Path `k`'s siblings at a cut**: their buffer `sibs k` (its words in a proof block), and sibling `j` there. -/
theorem sibs_at (O : X.Ok need) (C : Cx X.env X.live X.bs X.top X.regs X.m) {r : Reg → Word} {M : MachineState}
    (F : Fr X r M) (hPh : Ph X) {k : Nat} (hk : k < X.n) {j : Nat} (hj : j < X.height) :
    M.getMem (X.path k + 32#64) = X.sibs k ∧ (X.sibs k).toNat + 32 * X.height < 2 ^ 64 ∧
      DigestAtH M (X.sibs k + BitVec.ofNat 64 (32 * j)) (X.sib k j) ∧
      X.env.alloc.bottom ≤ (X.sibs k).toNat + 32 * j ∧ (X.sibs k).toNat + 32 * j + 32 ≤ X.env.alloc.top ∧
      (X.sibs k + BitVec.ofNat 64 (32 * j)).toNat = (X.sibs k).toNat + 32 * j := by
  have hT := F.1.2.1.2.1.1
  have hw := O.win.winFacts
  unfold WinFacts at hw
  obtain ⟨-, -, hpf⟩ := path_facts hT hPh.2.1
  obtain ⟨⟨b0, hb0, hb01, hb02⟩, he, pb, hpb, bl, bsib, hK, hS, hI, hpbe⟩ := hpf k hk
  have hkp : k < X.phase.length := by simpa [Ctx.n, Ctx.paths] using hk
  have eP : X.P k = Model.MerklePathRust.ofOpening (X.phase[k]'hkp) := by
    unfold Ctx.P Ctx.paths
    rw [List.getD_eq_getElem _ _ (by simpa using hkp), List.getElem_map]
  have hsl := (shape_at hPh hk).2
  rw [eP] at hsl
  have hj' : j < (Model.MerklePathRust.ofOpening (X.phase[k]'hkp)).siblings.length := by omega
  obtain ⟨b, hb, eb, -, ⟨hE, -⟩, hba, hbe, hnw⟩ := VecAtH.elemBlk hS hj' (by decide)
  have e32 : X.path k + BitVec.ofNat 64 GenF.Layouts.MerklePath.siblings + BitVec.ofNat 64 GenF.Layouts.Vec.ptr =
      X.path k + 32#64 := by rw [BitVec.add_assoc]; rfl
  rw [e32] at hE hba hbe hnw
  rw [show X.m.getMem (X.path k + 32#64) = X.sibs k from rfl] at hE hba hbe hnw
  simp only [GenF.Layouts.Digest.byteSize] at hbe hnw
  have hbB : b ∈ X.bs := hpb b (hpbe ▸ List.mem_append_right _ hb)
  obtain ⟨hh1, hh2, hh8⟩ := hT.proof.heap b hbB
  obtain ⟨hh01, hh02, -⟩ := hT.proof.heap b0 hb0
  have hpk : (X.path k + 32#64).toNat = (X.path k).toNat + 32 := toNat_add_lt (by omega)
  have es : (X.sibs k + BitVec.ofNat 64 (32 * j)).toNat = (X.sibs k).toNat + 32 * j := toNat_add_ofNat (by omega)
  have esib : (Model.MerklePathRust.ofOpening (X.phase[k]'hkp)).siblings[j] = X.sib k j := by
    unfold Ctx.sib; rw [eP, List.getD_eq_getElem]
  rw [esib] at hE
  refine ⟨(blk_keep O C F hb0 (by omega) (by omega)), by rw [← hsl]; exact hnw, ?_, by omega, by omega, es⟩
  obtain ⟨hl, hw', hbt⟩ := hE
  refine ⟨hl, hw', fun t ht => ?_⟩
  rw [← hbt t ht]
  simp only [hl, Layouts.Digest.byteSize] at ht
  refine getByte_congr (blk_keep O C F hbB ?_ ?_)
  · rw [toNat_alignToDword, toNat_add_ofNat (by omega), es]; omega
  · rw [toNat_alignToDword, toNat_add_ofNat (by omega), es]; omega

set_option rv_sym.heap true in
-- The sibling's 32 byte loads, each a window side goal of the executor.
set_option maxHeartbeats 300000 in
/-- **The sibling's loads** (labels 174 to 267). -/
theorem sib_bytes {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (O : X.Ok need)
    {Q : State rvIsa → Prop} {rest : List Frame} {k j : Nat}
    (hL0 : ∀ R M, SibB X k j R M → bitAt X k j = 0#64 →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 536, X.regs .x1, X.top⟩ :: rest, R, M⟩)
    (hL1 : ∀ R M, SibB X k j R M → bitAt X k j ≠ 0#64 →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 300, X.regs .x1, X.top⟩ :: rest, R, M⟩)
    {R : Reg → Word} {M : MachineState} (hS : SibAt X k j R M) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 348, X.regs .x1, X.top⟩ :: rest, R, M⟩ := by
  obtain ⟨⟨F, H, T, hPh, hFx, hCk, hR⟩, h20, hj, r21, r22, r24, r23, hN⟩ := id hS
  have C := Ctx.cx O F H
  obtain ⟨-, hsw, hD, hlo, hhi, es⟩ := sibs_at O C F hPh hCk.2.1 hj
  have hW := O.win.after F.code
  have hroom := O.room'
  have hal := O.align
  have hw := O.win.winFacts
  unfold WinFacts at hw
  have hx2 : R .x2 = X.top + 18446744073709551232#64 := F.2.2.1
  have hx22 : (R .x22).toNat = (X.sibs k).toNat + 32 * j := by rw [r22, es]
  have hD' : DigestAtH M (R .x22) (X.sib k j) := r22 ▸ hD
  have w0 := asm_word hD' (i := 0) (by decide)
  have w1 := asm_word hD' (i := 1) (by decide)
  have w2 := asm_word hD' (i := 2) (by decide)
  have w3 := asm_word hD' (i := 3) (by decide)
  simp only [Nat.reduceMul, Nat.reduceAdd, BitVec.add_zero] at w0 w1 w2 w3
  have hL : Loop X k R M := ⟨F, H, T, hPh, hFx, hCk, hR⟩
  rv_introT hx2
  rv_symTH hp stop [536, 300]
  · refine hL1 _ _ ?_ ?_
    refine ⟨⟨hL.regs rfl, h20, hj, r21, r22, r24, r23, hN⟩, w0, w1, w2, w3, ?_, rfl, rfl⟩
    · show X.top + 18446744073709551384#64 = _
      rw [Ctx.at_eq]; rfl
    · rw [bitAt, ← r23, ← r21]; exact hc
  · refine hL0 _ _ ?_ ?_
    refine ⟨⟨hL.regs rfl, h20, hj, r21, r22, r24, r23, hN⟩, w0, w1, w2, w3, ?_, rfl, rfl⟩
    · show X.top + 18446744073709551384#64 = _
      rw [Ctx.at_eq]; rfl
    · rw [bitAt, ← r23, ← r21]; exact hc

end Rv64mc.ProofF.Transcript.Merkle
