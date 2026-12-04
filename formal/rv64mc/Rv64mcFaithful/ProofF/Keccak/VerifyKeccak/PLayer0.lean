/-
  Rv64mcFaithful.ProofF.Keccak.VerifyKeccak.PLayer0

  **The first layer of `verify_keccak`** (labels 488 to 540, part F), its first part: the first claim's header
  built at `0xd0` by the stores of labels 488 to 500, as `verify_layer`'s precondition reads it. `Layer0Goal`
  itself is not proved here yet.

  ## Main definitions

  * `st488`, `W488`: the memory and the slots of labels 488 to 500

  ## Main results

  * `fw488`, `st488_rd`: what the stores keep and write
  * `evec_mk`: a `Vec<E>` from its header's words, its buffer and its elements
  * `first_at`: the first claim at `0xd0` after the stores
-/

import Rv64mcFaithful.ProofF.Keccak.VerifyKeccak.PSeg
import Rv64mcFaithful.ProofF.Keccak.VerifyKeccak.PDrops

namespace Rv64mc.ProofF.Keccak.VerifyKeccak

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Keccak.Pending Rv64mc.ProofF.Heap Rv64mc.ProofF.Auto
open Rv64mc.GenF.Verifier.Keccak.VerifyKeccak (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {n : Needs} {need : Nat}

/-! ## Labels 488 to 500: the first claim's header -/

/-- Two frame slots apart. -/
theorem spne {X : Ctx} (G : Geo X) {o o' : Nat} (ho : o < 0xa50) (ho' : o' < 0xa50) (h : o ≠ o') :
    X.sp + BitVec.ofNat 64 o ≠ X.sp + BitVec.ofNat 64 o' :=
  ne_toNat (by rw [G.fr ho, G.fr ho']; omega)

/-- **The memory after labels 488 to 500**: the point's header copied from `0xa0` to `0xe8`, the weights' header
(capacity and length `1600`, the buffer at `0x70`) at `0x100`, the value at `0x118`. -/
abbrev st488 (X : Ctx) (M : MachineState) (v0 v1 : Word) : MachineState :=
  (((((((M.setMem (X.sp + 264#64) (M.getMem (X.sp + 112#64))).setMem (X.sp + 272#64) 1600#64).setMem
    (X.sp + 280#64) v0).setMem (X.sp + 288#64) v1).setMem (X.sp + 232#64) (M.getMem (X.sp + 160#64))).setMem
    (X.sp + 240#64) (M.getMem (X.sp + 168#64))).setMem (X.sp + 248#64) (M.getMem (X.sp + 176#64))).setMem
    (X.sp + 256#64) 1600#64

/-- The slots stored at labels 488 to 500. -/
def W488 (X : Ctx) (a : Word) : Prop := X.sp.toNat + 0xe8 ≤ a.toNat ∧ a.toNat < X.sp.toNat + 0x128

theorem fw488 {X : Ctx} (G : Geo X) (M : MachineState) (v0 v1 : Word) : FrameW (W488 X) M (st488 X M v0 v1) := by
  intro a ha
  unfold W488 at ha
  have n : ∀ o, 0xe8 ≤ o → o < 0x128 → a ≠ X.sp + BitVec.ofNat 64 o := fun o h1 h2 =>
    ne_toNat (by rw [G.fr (by omega)]; omega)
  simp only [st488]
  rw [MachineState.getMem_setMem_ne (n 256 (by norm_num) (by norm_num)),
    MachineState.getMem_setMem_ne (n 248 (by norm_num) (by norm_num)),
    MachineState.getMem_setMem_ne (n 240 (by norm_num) (by norm_num)),
    MachineState.getMem_setMem_ne (n 232 (by norm_num) (by norm_num)),
    MachineState.getMem_setMem_ne (n 288 (by norm_num) (by norm_num)),
    MachineState.getMem_setMem_ne (n 280 (by norm_num) (by norm_num)),
    MachineState.getMem_setMem_ne (n 272 (by norm_num) (by norm_num)),
    MachineState.getMem_setMem_ne (n 264 (by norm_num) (by norm_num))]

theorem st488_rd {X : Ctx} (G : Geo X) (M : MachineState) (v0 v1 : Word) :
    (st488 X M v0 v1).getMem (X.at_ 0xe8) = M.getMem (X.at_ 0xa0) ∧
    (st488 X M v0 v1).getMem (X.at_ 0xf0) = M.getMem (X.at_ 0xa8) ∧
    (st488 X M v0 v1).getMem (X.at_ 0xf8) = M.getMem (X.at_ 0xb0) ∧
    (st488 X M v0 v1).getMem (X.at_ 0x100) = 1600#64 ∧
    (st488 X M v0 v1).getMem (X.at_ 0x108) = M.getMem (X.at_ 0x70) ∧
    (st488 X M v0 v1).getMem (X.at_ 0x110) = 1600#64 ∧
    (st488 X M v0 v1).getMem (X.at_ 0x118) = v0 ∧ (st488 X M v0 v1).getMem (X.at_ 0x120) = v1 := by
  simp only [st488, Ctx.at_]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp (disch := exact spne G (by norm_num) (by norm_num) (by decide)) only
      [MachineState.getMem_setMem_eq, MachineState.getMem_setMem_ne]

/-- **A `Vec<E>` from its header's words**, its buffer of `cap` elements and its elements. -/
theorem evec_mk {M : MachineState} {a ptr : Word} {cap : Nat} {es : List (Word × Word)} {b : List Hole}
    (h0 : M.getMem a = BitVec.ofNat 64 cap) (h8 : M.getMem (a + 8#64) = ptr)
    (h16 : M.getMem (a + 16#64) = BitVec.ofNat 64 es.length) (hle : es.length ≤ cap) (hc : cap < 2 ^ 64)
    (hw : ptr.toNat + 16 * cap < 2 ^ 64) (hb : BufH ptr (16 * cap) b) (he : EListAtH M ptr es) :
    EVecAtH M a es b := by
  refine ⟨cap, ptr, b, List.replicate es.length [], ?_, h8, h16, hle, hc, hw, hb, by simp,
    fun k hk _ => ⟨he.2 k hk, by simp⟩, by rw [List.flatten_replicate_nil, List.append_nil]⟩
  rw [show BitVec.ofNat 64 GenF.Layouts.Vec.cap = 0#64 from rfl, BitVec.add_zero]; exact h0

/-- **The first claim at `0xd0`** after labels 488 to 500: `mu` there, the point's header copied from `0xa0`, the
weights' header over their buffer at `0x70`, the value's limbs. -/
theorem first_at {X : Ctx} (G : Geo X) {c : KeccakClaim} {M : MachineState} {bP bW bMu : List Hole} {g : LHeap}
    {lv : List Hole} (hat : AllocAt X.env.alloc M g lv) (hb : ∀ b ∈ bMu ++ bP ++ bW, b ∈ lv)
    (hEVP : EVecAtH M (X.at_ 0xa0) (c.point.map Model.limbs) bP)
    (hBW : BufH (M.getMem (X.at_ 0x70)) 25600 bW) (hESW : ES M (M.getMem (X.at_ 0x70)) c.weights)
    (hEVMu : EVecAtH M (X.at_ 0xd0) (c.mu.map Model.limbs) bMu) (hwl : c.weights.length = 1600) :
    KeccakClaimAtH (st488 X M (Model.limbs c.value).1 (Model.limbs c.value).2) (X.at_ 0xd0) c
      (bMu ++ bP ++ bW) := by
  have hk := fw488 G M (Model.limbs c.value).1 (Model.limbs c.value).2
  have rd := st488_rd G M (Model.limbs c.value).1 (Model.limbs c.value).2
  have hsp := G.sp
  have hlo := G.lo
  have hl := X.env.layout
  have nB : ∀ d ∈ bMu ++ bP ++ bW, ∀ y : Word, d.addr ≤ y.toNat → y.toNat < d.stop → ¬ W488 X y :=
    fun d hd y h1 h2 hy => by
      have := block_heap hat (hb d hd); unfold W488 at hy; simp only [Hole.stop] at h2; omega
  have hW : BufH (M.getMem (X.at_ 0x70)) (16 * 1600) bW := hBW
  have hwn := hESW.1
  simp only [List.length_map, hwl, GenF.Layouts.E.byteSize] at hwn
  refine ⟨bMu, bP, bW, ⟨?_, ?_⟩, ?_, ?_, ?_, rfl⟩
  · simp only [GenF.Layouts.KeccakClaim.value, GenF.Layouts.E.c0, Drops.at_add]; exact rd.2.2.2.2.2.2.1
  · simp only [GenF.Layouts.KeccakClaim.value, GenF.Layouts.E.c1, Drops.at_add]; exact rd.2.2.2.2.2.2.2
  · simp only [GenF.Layouts.KeccakClaim.mu, BitVec.add_zero]
    exact EVecAtH.keep hEVMu hk (by
      simp only [GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.len, Drops.at_add]
      unfold W488; refine ⟨?_, ?_, ?_⟩ <;> rw [G.at (by norm_num)] <;> omega)
      (fun d hd y h1 h2 => nB d (by simp [hd]) y h1 (by simpa only [Hole.stop] using h2))
  · refine EVecAtH.move hEVP (fun o ho => ?_) (fun d hd y h1 h2 => hk y (nB d (by simp [hd]) y h1 h2))
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    simp only [GenF.Layouts.KeccakClaim.point, Drops.at_add]
    rcases ho with rfl | rfl | rfl
    · exact rd.1
    · exact rd.2.1
    · exact rd.2.2.1
  · simp only [GenF.Layouts.KeccakClaim.weights, Drops.at_add]
    refine evec_mk (cap := 1600) ?_ ?_ ?_ (by simp [hwl]) (by norm_num) (by omega) hW ?_
    · exact rd.2.2.2.1
    · rw [Drops.at_add]; exact rd.2.2.2.2.1
    · rw [Drops.at_add, List.length_map, hwl]; exact rd.2.2.2.2.2.1
    · refine elist_frame hESW hk fun y h1 h2 => ?_
      rcases hBW with ⟨h0, -⟩ | ⟨-, bw, rfl, hba, hbs⟩
      · omega
      · have := le_alignSize 25600
        simp only [List.length_map, hwl] at h2
        exact nB bw (by simp) y (by omega) (by simp only [Hole.stop]; omega)

end Rv64mc.ProofF.Keccak.VerifyKeccak

/-- info: 'Rv64mc.ProofF.Keccak.VerifyKeccak.first_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Keccak.VerifyKeccak.first_at
