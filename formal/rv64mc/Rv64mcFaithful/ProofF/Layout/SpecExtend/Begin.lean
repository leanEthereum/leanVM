/-
  Rv64mcFaithful.ProofF.Layout.SpecExtend.Begin

  **The outer loop's first state** (`OuMem` at `k = 0`) from the state after the reserve (or none): the saved
  registers, the count and `begin` in the frame, the header naming the buffer `Pd` of capacity `Cp`, the old elements
  from `Pd`, the source slice, the allocator with the buffer's blocks `bufB` and the entry's not owned, the contract's
  frame, after the code's two stores of `self` (`sp + 8`) and `Pd` (`sp + 16`).

  ## Main results

  * `ou_start`
-/

import Rv64mcFaithful.ProofF.Layout.SpecExtend.Start

namespace Rv64mc.ProofF.Layout.SpecExtend

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Alloc.Hyps
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier
open Rv64mc.GenF.Alloc.Vec.SpecExtend.VecForm.AsSpecExtendRefFormIterForm.SpecExtend (Link tmpl)

/-- **The outer loop's first state** after the stores of `self` and `Pd`. -/
theorem ou_start {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {needM needR : Nat} {top ret : Word}
    {m0 : MachineState} {R0 : Reg → Word} {live own : List Hole} {τ : Nat} {fs src : List Form}
    {ebsL : List (List Hole)} {sbs : List Hole}
    (F : Fx env p i L needM needR top m0 R0 live own τ fs src ebsL sbs) {M1 : MachineState} {Cp res : Nat}
    {Pd : Word} {bufB : List Hole} {g : LHeap} {lv : List Hole}
    (hsv : Saved top ret R0 M1) (s24 : M1.getMem (top + 18446744073709551464#64) = BitVec.ofNat 64 src.length)
    (s32 : M1.getMem (top + 18446744073709551472#64) = R0 .x11)
    (hc : M1.getMem (R0 .x10) = BitVec.ofNat 64 Cp) (hpt : M1.getMem (R0 .x10 + 8#64) = Pd)
    (hln : M1.getMem (R0 .x10 + 16#64) = BitVec.ofNat 64 fs.length)
    (hle : fs.length + src.length ≤ Cp) (hCp : Cp < 2 ^ 64) (hPd : Pd.toNat + 24 * Cp < 2 ^ 64)
    (hbuf : BufH Pd (24 * Cp) bufB) (harr : ArrH 24 FormAtH M1 Pd fs ebsL)
    (hsl : FormSliceAtH M1 (R0 .x11) src sbs)
    (hA : AllocAt env.alloc M1 g lv) (hperm : lv.Perm (bufB ++ live.diff own)) (hhi : g.list.hi ≤ τ + res)
    (hfresh : ∀ b ∈ bufB, (b ∉ live ∨ b ∈ own) ∧ (b ∉ live → b.stop ≤ τ + res))
    (happ : ∀ b ∈ bufB, (R0 .x10).toNat + 24 ≤ b.addr ∨ b.stop ≤ (R0 .x10).toNat)
    (hF : FrameW (HeapW env live own FormOut R0 m0) m0 M1)
    (hcap : Cp = specExtendCap (memNat m0 (R0 .x10).toNat) fs.length src.length) {M2 : MachineState}
    (hk : ∀ y : Word, y.toNat ≠ top.toNat - 168 → y.toNat ≠ top.toNat - 160 → M2.getMem y = M1.getMem y)
    (hS2 : env.Static M2) (hcode2 : M2.code = m0.code) :
    OuT env top ret m0 R0 live own τ res fs src ebsL sbs 0 Cp Pd bufB [] g lv M2 := by
  have hw := F.win
  have hstk := F.stk
  have htp := hw.top_le
  have hlay := env.layout
  have hss := env.stat_le_stack
  have hat : env.alloc.top ≤ env.stackLimit.toNat := by omega
  have hnd := F.nodup
  have hcan := hA.1.2.2.1
  have eb := hA.1.1
  have et := hA.1.2.1
  obtain ⟨hs8, hsw⟩ := F.self_where
  have hx : (R0 .x10).toNat + 24 ≤ 0xc0000000 := by rcases hsw with ⟨-, h⟩ | ⟨-, h, -⟩ <;> omega
  have hxs : top.toNat ≤ (R0 .x10).toNat ∨ (R0 .x10).toNat + 24 ≤ env.alloc.top := by
    rcases hsw with ⟨h, -⟩ | ⟨-, h, -⟩ <;> omega
  clear hsw hs8
  have e168 : (top + 18446744073709551448#64).toNat = top.toNat - 168 := toNat_neg rfl (by omega)
  have e160 : (top + 18446744073709551456#64).toNat = top.toNat - 160 := toNat_neg rfl (by omega)
  have e8 : (R0 .x10 + 8#64).toNat = (R0 .x10).toNat + 8 := toNat_add_ofNat (k := 8) (by omega)
  have e16 : (R0 .x10 + 16#64).toNat = (R0 .x10).toNat + 16 := toNat_add_ofNat (k := 16) (by omega)
  have hkf : ∀ y : Word, (y.toNat < top.toNat - 176 ∨ top.toNat ≤ y.toNat) → M2.getMem y = M1.getMem y :=
    fun y hy => hk y (by omega) (by omega)
  have hslot : ∀ (c : Word) (k : Nat), c.toNat + k = 2 ^ 64 → k ≤ 104 ∨ k = 144 ∨ k = 152 →
      M2.getMem (top + c) = M1.getMem (top + c) := fun c k hc hk' => by
    have := toNat_neg (t := top) hc (by omega)
    exact hk _ (by rw [this]; omega) (by rw [this]; omega)
  -- the blocks in use but not owned at entry are in use, in the heap
  have hlv : ∀ b ∈ live, b ∉ own → b ∈ lv := fun b hb hbo =>
    hperm.mem_iff.2 (List.mem_append_right _ ((hnd.mem_sdiff_iff).2 ⟨hb, hbo⟩))
  have hheap : ∀ b ∈ lv, env.alloc.bottom ≤ b.addr ∧ b.stop ≤ env.alloc.top := fun b hb => by
    obtain ⟨-, -, -, h1, h2⟩ := hcan.block b hb
    exact ⟨by omega, by omega⟩
  have hinb : ∀ (bs : List Hole), (∀ b ∈ bs, b ∈ live ∧ b ∉ own) → ∀ y, InBlocks bs y →
      y.toNat < top.toNat - 176 := fun bs hbs y ⟨b, hb, hm⟩ => by
    obtain ⟨h1, h2⟩ := hheap b (hlv b (hbs b hb).1 (hbs b hb).2)
    simp only [Hole.Mem, Hole.stop] at hm h2
    omega
  obtain ⟨v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13⟩ := hsv
  have hfr2 : FrameW (fun a : Word => a.toNat = top.toNat - 168 ∨ a.toNat = top.toNat - 160) M1 M2 :=
    fun a ha => hk a (fun h => ha (.inl h)) (fun h => ha (.inr h))
  refine ⟨(hslot _ 152 rfl (by omega)).trans s24,
    (hslot _ 144 rfl (by omega)).trans s32,
    ⟨(hslot _ 8 rfl (by omega)).trans v1, (hslot _ 16 rfl (by omega)).trans v2, (hslot _ 24 rfl (by omega)).trans v3,
      (hslot _ 32 rfl (by omega)).trans v4, (hslot _ 40 rfl (by omega)).trans v5,
      (hslot _ 48 rfl (by omega)).trans v6, (hslot _ 56 rfl (by omega)).trans v7,
      (hslot _ 64 rfl (by omega)).trans v8, (hslot _ 72 rfl (by omega)).trans v9,
      (hslot _ 80 rfl (by omega)).trans v10, (hslot _ 88 rfl (by omega)).trans v11,
      (hslot _ 96 rfl (by omega)).trans v12, (hslot _ 104 rfl (by omega)).trans v13⟩,
    (hkf _ (by omega)).trans hc, (hkf _ (by rw [e8]; omega)).trans hpt, (hkf _ (by rw [e16]; omega)).trans hln,
    by simpa using hle, hCp, hPd, hbuf, Nat.zero_le _, rfl, ?_, ?_, ?_, by simpa using hperm,
    by simpa [spent] using hhi, by simpa [spent] using hfresh, by simpa using happ, ?_, hS2, hcode2, hcap⟩
  · -- the old elements, in the buffer and their blocks
    rw [List.take_zero, List.append_nil, List.append_nil]
    refine harr.keepF (by have := Nat.mul_le_mul_left 24 (show fs.length ≤ Cp by omega); omega) fun y hy => ?_
    refine hkf y (.inl ?_)
    rcases hy with ⟨h1, h2⟩ | hy
    · rcases hbuf with ⟨h0, -⟩ | ⟨-, b, rfl, hb1, hb2⟩
      · have : fs.length = 0 := by
          rcases Nat.eq_zero_or_pos fs.length with h | h
          · exact h
          · exact absurd h0 (by omega)
        omega
      · have hb := hperm.mem_iff.2 (List.mem_append_left _ (List.mem_singleton_self b))
        obtain ⟨-, h3⟩ := hheap b hb
        have := le_alignSize' (24 * Cp)
        simp only [Hole.stop] at h3
        omega
    · exact hinb _ (fun b hb => ⟨(F.hebs b hb).1, (F.hebs b hb).2.1⟩) y hy
  · -- the source slice: from `begin`, on the caller's stack or in a block in use, its blocks in use
    obtain ⟨ebs, hn, harrS, rfl⟩ := formSliceAtH_arr hsl
    have harrS' := harrS.keepF hn fun y hy => by
      refine hkf y ?_
      rcases hy with ⟨h1, h2⟩ | hy
      · rcases F.hsrc with h0 | ⟨-, ⟨h3, -⟩ | ⟨b, hb, hbo, h3, h4⟩⟩
        · omega
        · exact .inr (by omega)
        · obtain ⟨-, h5⟩ := hheap b (hlv b hb hbo)
          simp only [Hole.stop] at h4 h5
          exact .inl (by omega)
      · exact .inl (hinb _ (fun b hb => ⟨(F.hsbs b hb).1, (F.hsbs b hb).2.1⟩) y hy)
    exact ⟨ebs, hn, harrS'.1, harrS'.2, rfl⟩
  · -- the allocator: the two stores are on the stack
    refine allocAt_keep' hA hfr2 fun a ha => ⟨?_, fun gh hgh hm => ?_⟩
    · rcases ha with h | h <;> rw [h] <;> omega
    · have := hcan.hole gh hgh
      simp only [Hole.Mem, Hole.stop] at hm this
      rcases ha with h | h <;> rw [h] at hm <;> omega
  · refine hF.trans hfr2 fun a ha => ?_
    refine .inl ⟨?_, ?_⟩ <;> rcases ha with h | h <;> simp only [h, F.hsp] <;> omega

end Rv64mc.ProofF.Layout.SpecExtend
