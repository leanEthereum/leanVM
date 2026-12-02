/-
  Rv64mcFaithful.ProofF.Layout.SpecExtend.Basic

  The lemmas `spec_extend`'s parts share: where the header lies (`Fx.self_where`), the frame's words as numbers,
  stores apart from a block's words, and the vector's elements kept by a store outside their blocks and slots.

  ## Main results

  * `Fx.nodup`, `Fx.self_where`, `getMem_setMem_far`
  * `arr_keep_store`: the elements kept by one store apart from their slots' block and their blocks
-/

import Rv64mcFaithful.ProofF.Layout.SpecExtend.Defs

namespace Rv64mc.ProofF.Layout.SpecExtend

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Alloc.Hyps
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier
open Rv64mc.GenF.Alloc.Vec.SpecExtend.VecForm.AsSpecExtendRefFormIterForm.SpecExtend (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {needM needR : Nat} {top : Word}
  {m0 : MachineState} {R0 : Reg → Word} {live own : List Hole} {τ : Nat} {fs src : List Form}
  {ebsL : List (List Hole)} {sbs : List Hole}

/-- The entry's blocks in use are distinct. -/
theorem Fx.nodup (F : Fx env p i L needM needR top m0 R0 live own τ fs src ebsL sbs) : live.Nodup := by
  obtain ⟨h, hA, -, -⟩ := F.hheap; exact canon_nodup hA.1.2.2.1

/-- **Where the header lies**: on the caller's stack, or inside a block in use the call does not own, in the
heap. -/
theorem Fx.self_where (F : Fx env p i L needM needR top m0 R0 live own τ fs src ebsL sbs) :
    (R0 .x10).toNat % 8 = 0 ∧ ((top.toNat ≤ (R0 .x10).toNat ∧ (R0 .x10).toNat + 24 ≤ 0xc0000000) ∨
      (env.alloc.bottom ≤ (R0 .x10).toNat ∧ (R0 .x10).toNat + 24 ≤ env.alloc.top ∧
        ∃ b ∈ live, b ∉ own ∧ b.addr ≤ (R0 .x10).toNat ∧ (R0 .x10).toNat + 24 ≤ b.stop)) := by
  obtain ⟨h8, hd⟩ := F.hdr
  refine ⟨h8, ?_⟩
  rcases hd with hd | ⟨b, hb, hbo, h1, h2⟩
  · exact .inl hd
  · obtain ⟨h, hA, -, -⟩ := F.hheap
    have hk := hA.1.2.2.1.block b hb
    have e1 := hA.1.1
    have e2 := hA.1.2.1
    simp only [Hole.stop] at hk h2
    exact .inr ⟨by omega, by omega, b, hb, hbo, h1, by simp only [Hole.stop]; omega⟩

/-- **A store keeps a word eight bytes or more away.** -/
theorem getMem_setMem_far {M : MachineState} {a b v : Word} (h : a.toNat + 8 ≤ b.toNat ∨ b.toNat + 8 ≤ a.toNat) :
    (M.setMem a v).getMem b = M.getMem b :=
  MachineState.getMem_setMem_ne fun e => by rw [e] at h; omega

/-- **A store keeps every other word.** -/
theorem getMem_setMem_nat {M : MachineState} {a b v : Word} (h : a.toNat ≠ b.toNat) :
    (M.setMem a v).getMem b = M.getMem b :=
  MachineState.getMem_setMem_ne fun e => by rw [e] at h; exact h rfl

/-- A word of a frame slot, `top - c` as a number. -/
theorem toNat_top {top c : Word} {k : Nat} (hc : c.toNat + k = 2 ^ 64) (hk : k ≤ top.toNat) :
    (top + c).toNat = top.toNat - k :=
  toNat_neg hc hk

/-- **The elements kept by a store at `a`**: the vector's slots lie in its buffer `bufB`, the elements' blocks in
`ebs`, and `a` lies outside every one of them. -/
theorem arr_keep_store {M : MachineState} {Pd a v : Word} {Cp : Nat} {bufB : List Hole} {xs : List Form}
    {ebs : List (List Hole)} (harr : ArrH 24 FormAtH M Pd xs ebs) (hle : xs.length ≤ Cp)
    (hPd : Pd.toNat + 24 * Cp < 2 ^ 64) (hbuf : BufH Pd (24 * Cp) bufB)
    (hout : ∀ b ∈ bufB ++ ebs.flatten, a.toNat + 8 ≤ b.addr ∨ b.stop ≤ a.toNat) :
    ArrH 24 FormAtH (M.setMem a v) Pd xs ebs := by
  refine harr.congr fun k h1 h2 he => formAtH_congr he (fun o ho => ?_) (fun y hy => ?_)
  · have hk1 : k + 1 ≤ Cp := by omega
    have h24 : 24 * k + 24 ≤ 24 * Cp := by omega
    rcases hbuf with ⟨h0, -⟩ | ⟨-, b, rfl, hba, hbs⟩
    · omega
    · have := le_alignSize' (24 * Cp)
      have hb := hout b (by simp)
      apply getMem_setMem_nat
      rw [toNat_add_ofNat (by rw [toNat_add_ofNat (by omega)]; omega), toNat_add_ofNat (by omega)]
      simp only [Hole.stop] at hb; rw [hba, hbs] at hb; omega
  · obtain ⟨b, hb, hm⟩ := hy
    have := hout b (List.mem_append_right _ (List.mem_flatten.2 ⟨_, List.getElem_mem h2, hb⟩))
    simp only [Hole.Mem, Hole.stop] at hm this
    apply getMem_setMem_nat
    omega

/-- **The entry's live set is its owned blocks and the rest.** -/
theorem live_perm_own {live : List Hole} {cap ptr sz : Nat}
    (hown : ∀ b ∈ oldBlocks cap ptr sz, b ∈ live) :
    live.Perm (oldBlocks cap ptr sz ++ live.diff (oldBlocks cap ptr sz)) := by
  by_cases hc : cap = 0
  · simp [oldBlocks, hc]
  · have hb := hown ⟨ptr, alignSize (sz * cap)⟩ (by simp [oldBlocks, hc])
    simp only [oldBlocks, hc, ite_false, List.singleton_append, List.diff_cons, List.diff_nil]
    exact List.perm_cons_erase hb

/-- **A grow's live set** is the new buffer and the entry's without the old one. -/
theorem growLive_perm {live : List Hole} {cap ptr sz q nc : Nat}
    (hold : ∀ b ∈ oldBlocks cap ptr sz, b ∈ live) (hnb : (⟨q, alignSize (sz * nc)⟩ : Hole) ∉ live) :
    (growLive live cap ptr sz q nc).Perm ([⟨q, alignSize (sz * nc)⟩] ++ live.diff (oldBlocks cap ptr sz)) := by
  by_cases hc : cap = 0
  · simp [growLive, oldBlocks, hc]
  · have hb := hold ⟨ptr, alignSize (sz * cap)⟩ (by simp [oldBlocks, hc])
    have hne : (⟨q, alignSize (sz * nc)⟩ : Hole) ≠ ⟨ptr, alignSize (sz * cap)⟩ := fun e => hnb (e ▸ hb)
    simp only [growLive, oldBlocks, hc, ite_false, List.singleton_append, List.diff_cons, List.diff_nil]
    rw [List.erase_cons_tail (by simpa using hne)]

/-- **The top after a call is at most `τ + D`** where every block it added ends there. -/
theorem hi_le_of_new {ae : AllocEnv} {m0 M : MachineState} {h0 g : LHeap} {live lv : List Hole} {τ D : Nat}
    (hok : ae.bottom ≤ ae.top) (hA0 : AllocAt ae m0 h0 live) (hτ : h0.list.hi ≤ τ) (hA : AllocAt ae M g lv)
    (hr : ∀ b ∈ lv, b ∉ live → b.stop ≤ τ + D) (hl : ∀ b ∈ lv, b ∈ live → b.stop ≤ τ) : g.list.hi ≤ τ + D := by
  have hb0 := GhostOk.bottom_le_hi hA0.1 hok
  have e1 := hA0.1.1
  have e2 := hA.1.1
  have e3 := hA.1.2.1
  by_cases ht : τ + D ≤ ae.top
  · refine hA.1.2.2.1.hi_le (by omega) (by omega) fun b hb => ?_
    by_cases hbl : b ∈ live
    · have := hl b hb hbl; omega
    · exact hr b hb hbl
  · have := hA.1.2.2.1.hi_le_top; omega

/-- **The calling convention's registers on return**, from the register file's callee-saved entries. -/
theorem abiRegs_rf {top : Word} {R0 : Reg → Word}
    {a0 a1 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30
      a31 : Word}
    (h8 : a8 = R0 .x8) (h9 : a9 = R0 .x9) (h18 : a18 = R0 .x18) (h19 : a19 = R0 .x19) (h20 : a20 = R0 .x20)
    (h21 : a21 = R0 .x21) (h22 : a22 = R0 .x22) (h23 : a23 = R0 .x23) (h24 : a24 = R0 .x24) (h25 : a25 = R0 .x25)
    (h26 : a26 = R0 .x26) (h27 : a27 = R0 .x27) :
    AbiRegs top R0 (Tactic.rf a0 a1 top a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23
      a24 a25 a26 a27 a28 a29 a30 a31) :=
  ⟨rfl, h8, h9, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27⟩

/-- **Two distinct blocks in use are disjoint.** -/
theorem canon_disj {l : HoleList} {live : List Hole} (hc : Canon l live) {a b : Hole} (ha : a ∈ live) (hb : b ∈ live)
    (hne : a ≠ b) : Disj a b := by
  have h1 := hc.block a ha
  have h2 := hc.block b hb
  simp only [minSize] at h1 h2
  exact disj_of_mem (by omega) (by omega) fun x hx hx' =>
    hne (hc.eq_of_mem (List.mem_append_right _ ha) (List.mem_append_right _ hb) hx hx')

end Rv64mc.ProofF.Layout.SpecExtend
