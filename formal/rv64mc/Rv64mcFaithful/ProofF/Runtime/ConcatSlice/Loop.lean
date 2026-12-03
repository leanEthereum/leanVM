/-
  Rv64mcFaithful.ProofF.Runtime.ConcatSlice.Loop

  **`[&[E]]::concat`'s copy loop** (labels 73 to 78, 64 to 72, pc 146): from the state after `k` slices (`Stg … k`),
  the `k`-th slice's pointer and length read from the array, the reserve (unreachable: the capacity is the total), and
  for a nonempty slice `memcpy` of its `16 len` bytes to the buffer after the first `k` slices' (`MemcpyGH`), then the
  length's store: the state after `k + 1` slices (`Stg.next`), back to the head or, after the last, to the exit.

  ## Main definitions

  * `L2R`: the registers at the loop's head

  ## Main results

  * `loop2`
-/

import Rv64mcFaithful.ProofF.Runtime.ConcatSlice.Next
import Rv64mcFaithful.ProofF.Auto.Loop

namespace Rv64mc.ProofF.Runtime.ConcatSlice

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Alloc.Hyps
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Parameters
open Rv64mc.ProofF.Layout.Concat (Saved vOf)
open Rv64mc.GenF.Alloc.Slice.SliceRefSliceE.AsConcatE.Concat (Link tmpl)

/-- **The registers at the copy loop's head** after `k` slices: the frame's `sp`, `sret` in `s0`, the cursor `s1` at
slice `k`, the array's end in `s6`, the total in `s4`, the buffer in `s5`, the length so far in `s2`, `s7` to `s11`
as at entry. -/
def L2R (top : Word) (R0 : Reg → Word) (ss : List (List E)) (q : Word) (k : Nat) (R : Reg → Word) : Prop :=
  R .x2 = top + 18446744073709551520#64 ∧ R .x8 = R0 .x10 ∧ R .x9 = R0 .x11 + BitVec.ofNat 64 (16 * k) ∧
    R .x22 = R0 .x11 + BitVec.ofNat 64 (16 * ss.length) ∧ R .x20 = BitVec.ofNat 64 ss.flatten.length ∧
    R .x21 = q ∧ R .x18 = BitVec.ofNat 64 (preLen ss k) ∧ R .x23 = R0 .x23 ∧ R .x24 = R0 .x24 ∧
    R .x25 = R0 .x25 ∧ R .x26 = R0 .x26 ∧ R .x27 = R0 .x27

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {needC : Nat} {top ret : Word}
  {m0 : MachineState} {R0 : Reg → Word} {live : List Hole} {τ : Nat} {ss : List (List E)}

set_option rv_sym.heap true in
/-- **The copy loop**, from its head after any `k < n` slices. -/
theorem loop2 (F : Fx env p i L needC top m0 R0 live τ ss) {Q : State rvIsa → Prop} {rest : List Frame}
    (hk : Cont env p live τ ss Q ret top rest R0 m0) {q : Word} {g : LHeap} {lv : List Hole} :
    ∀ k R M, k < ss.length → (L2R top R0 ss q k R ∧ Stg env top ret R0 m0 live τ ss k q M g lv) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 146, ret, top⟩ :: rest, R, M⟩ := by
  refine Auto.loopUp _ fun k R M hkn ⟨hR, hS⟩ ih => ?_
  obtain ⟨h2, h8, h9, h22, h20, h21, h18, h23, h24, h25, h26, h27⟩ := hR
  have hp := F.hp
  have hL := F.hL
  have hcpy := F.hcpy
  have hstk := F.stk
  have hl := F.arr_lt
  have hlen : M.getMem (R0 .x11 + BitVec.ofNat 64 (16 * k) + 8#64) = BitVec.ofNat 64 ss[k].length := by
    rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, addK_addK, F.arr_kept hS.frame (by omega)]
    exact F.len_at hkn
  have hwl : inWindow (R0 .x11 + BitVec.ofNat 64 (16 * k) + 8#64) 8 = true := by
    rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, addK_addK]; exact F.arr_win (by omega)
  have hwp : inWindow (R0 .x11 + BitVec.ofNat 64 (16 * k)) 8 = true := F.arr_win (by omega)
  have ha8 : (R0 .x11).toNat % 8 = 0 := F.pre.2.1
  have hal0 : (R0 .x11 + BitVec.ofNat 64 (16 * k)).toNat % 8 = 0 := by rw [toNat_add_ofNat (by omega)]; omega
  have hal8 : (R0 .x11 + BitVec.ofNat 64 (16 * k) + 8#64).toNat % 8 = 0 := by
    rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, addK_addK, toNat_add_ofNat (by omega)]; omega
  obtain ⟨f1, f2, f3, f4⟩ := Rv64mc.ProofF.Auto.allocFacts env F.win
  have hlay := env.layout
  have hS16 := F.total_le
  have hpk : preLen ss (k + 1) ≤ ss.flatten.length := preLen_le ss (k + 1)
  have hps : preLen ss (k + 1) = preLen ss k + ss[k].length := preLen_succ hkn
  have hsh : (BitVec.ofNat 64 ss[k].length <<< 4).toNat = 16 * ss[k].length := shl4 (by omega)
  have hd := hS.dst hkn
  have hqt := hS.qlt
  simp only [eB, GenF.Layouts.E.byteSize] at hqt
  have hqh := hS.q_top
  have eS : (top + 18446744073709551520#64).toNat = top.toNat - 96 := toNat_neg rfl (by omega)
  have e72 : (top + 18446744073709551544#64).toNat = top.toNat - 72 := toNat_neg rfl (by omega)
  have hP : M.getMem (R0 .x11 + BitVec.ofNat 64 (16 * k)) =
      m0.getMem (R0 .x11 + BitVec.ofNat 64 (16 * k)) := F.arr_kept hS.frame (by omega)
  have hsum : BitVec.ofNat 64 (preLen ss k) + BitVec.ofNat 64 ss[k].length =
      BitVec.ofNat 64 (preLen ss (k + 1)) := by rw [hps, BitVec.ofNat_add]
  have hx9 : R0 .x11 + BitVec.ofNat 64 (16 * k) + 16#64 = R0 .x11 + BitVec.ofNat 64 (16 * (k + 1)) := by
    rw [show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, addK_addK]; rfl
  have hend : R0 .x11 + BitVec.ofNat 64 (16 * k) + 16#64 = R0 .x11 + BitVec.ofNat 64 (16 * ss.length) →
      k + 1 = ss.length := fun h => by
    rw [hx9] at h
    have := congrArg BitVec.toNat h
    rw [toNat_add_ofNat (by omega), toNat_add_ofNat (by omega)] at this
    omega
  have hnend : ¬ R0 .x11 + BitVec.ofNat 64 (16 * k) + 16#64 =
      R0 .x11 + BitVec.ofNat 64 (16 * ss.length) → k + 1 ≠ ss.length := fun h e => h (by rw [hx9, e])
  have hwS := F.win.after hS.code
  have hR := And.intro h2 (And.intro h8 (And.intro h9 (And.intro h22 (And.intro h20 (And.intro h21 h18)))))
  rv_introT hR
  rv_symTH hp stop [146, 158, 106] through [128, 138] with [hL] using [hcpy]
  all_goals try first | exact hwl | exact hwp | exact hS.static
  -- the reserve: unreachable, the capacity left is at least the slice's length
  · exfalso
    rw [hlen] at hc
    simp only [BitVec.lt_def, BitVec.toNat_sub, BitVec.toNat_ofNat] at hc
    omega
  -- `memcpy`'s source: readable
  · rw [hlen, hP, hsh]
    have hne : ss[k] ≠ [] := fun h => hc (by rw [hlen, h]; rfl)
    obtain ⟨hP8, hPw, hPs, -⟩ := F.slice_facts hkn hne
    generalize m0.getMem (R0 .x11 + BitVec.ofNat 64 (16 * k)) = P at *
    have e1 : P.toNat / 8 * 8 = P.toNat := by omega
    have e2 : (P.toNat + 16 * ss[k].length + 7) / 8 * 8 = P.toNat + 16 * ss[k].length := by omega
    rw [e1, e2, BitVec.ofNat_toNat, BitVec.setWidth_eq, Nat.add_sub_cancel_left, eS]
    exact .inr ⟨hPw, by omega⟩
  -- `memcpy`'s destination: the buffer
  · rw [hlen, hsh, hd]
    have hne : 0 < ss[k].length := Nat.pos_of_ne_zero fun h => hc (by simp [hlen, h])
    have hq8 : q.toNat % 8 = 0 := by rcases hS.q8 with h | h <;> omega
    rcases hqh with h | ⟨h1, h2⟩
    · omega
    · exact .inr (.inr ⟨by omega, by omega⟩)
  -- `memcpy`'s ranges apart: the buffer is new, the slice in use or outside the heap
  · rw [hlen, hsh, hd, hP]
    have hne : ss[k] ≠ [] := fun h => hc (by rw [hlen, h]; rfl)
    obtain ⟨-, hPw, -, hPo⟩ := F.slice_facts hkn hne
    have hpos : 0 < ss[k].length := List.length_pos_iff.2 hne
    have hw := inWindow_iff.1 hPw
    generalize m0.getMem (R0 .x11 + BitVec.ofNat 64 (16 * k)) = P at *
    by_contra hcon
    have hy : (BitVec.ofNat 64 (max P.toNat (q.toNat + 16 * preLen ss k))).toNat =
        max P.toNat (q.toNat + 16 * preLen ss k) := by rw [BitVec.toNat_ofNat]; omega
    obtain ⟨b, -, -, hm, hbb, hbt, hnp⟩ := hS.buf_word (y := max P.toNat (q.toNat + 16 * preLen ss k)) (by omega)
      (by omega)
    simp only [Hole.Mem, Hole.stop] at hm hbt
    rcases hPo with h0 | ⟨h1, -⟩ | ⟨b0, hb0, h1, h2⟩
    · omega
    · omega
    · exact hnp ⟨b0, hb0, by simp, by simp only [Hole.Mem, Hole.stop]; omega⟩
  -- after `memcpy`: the last slice, then another
  · have hne : ss[k] ≠ [] := fun h => hc_2 (by rw [hlen, h]; rfl)
    have hpos := List.length_pos_iff.2 hne
    have hq8 : q.toNat % 8 = 0 := by rcases hS.q8 with h | h <;> omega
    have hfr1 : FrameW (fun a => (env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < top.toNat - 96) ∨
        (q.toNat + 16 * preLen ss k ≤ a.toNat ∧ a.toNat < q.toNat + 16 * preLen ss (k + 1))) M m1 :=
      fun a ha => hret1_14 a fun h => ha (by
        rcases h with h | h
        · exact .inl (by rw [eS] at h; exact h)
        · rw [hd, hlen, hsh] at h; exact .inr (by omega))
    have hel1 := copy_els F hkn hS hne (m1 := m1) (by rw [hlen, hsh] at hret1_16; exact hret1_16)
    have hS' := hS.next F hkn hfr1 hel1 hret1_15 hret1_18
    rw [hlen, hsum]
    have e := hend hc
    rw [e] at hS' ⊢
    exact exit_ok F hk hS' rfl rfl h23 h24 h25 h26 h27
  · have hne : ss[k] ≠ [] := fun h => hc_2 (by rw [hlen, h]; rfl)
    have hpos := List.length_pos_iff.2 hne
    have hq8 : q.toNat % 8 = 0 := by rcases hS.q8 with h | h <;> omega
    have hfr1 : FrameW (fun a => (env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < top.toNat - 96) ∨
        (q.toNat + 16 * preLen ss k ≤ a.toNat ∧ a.toNat < q.toNat + 16 * preLen ss (k + 1))) M m1 :=
      fun a ha => hret1_14 a fun h => ha (by
        rcases h with h | h
        · exact .inl (by rw [eS] at h; exact h)
        · rw [hd, hlen, hsh] at h; exact .inr (by omega))
    have hel1 := copy_els F hkn hS hne (m1 := m1) (by rw [hlen, hsh] at hret1_16; exact hret1_16)
    have hS' := hS.next F hkn hfr1 hel1 hret1_15 hret1_18
    rw [hlen, hsum]
    exact ih _ _ (by have := hnend hc; omega) ⟨⟨rfl, rfl, hx9, rfl, rfl, rfl, rfl, h23, h24, h25, h26, h27⟩, hS'⟩
  -- an empty slice: no copy
  · have h0 : ss[k].length = 0 := by
      have := congrArg BitVec.toNat (hlen.symm.trans hc_2)
      simp only [BitVec.toNat_ofNat] at this
      omega
    have hS' := hS.next F hkn (M1 := M) (fun _ _ => rfl) (fun t ht => absurd ht (by omega)) hS.static rfl
    rw [hlen, hsum]
    have e := hend hc
    rw [e] at hS' ⊢
    exact exit_ok F hk hS' rfl rfl h23 h24 h25 h26 h27
  · have h0 : ss[k].length = 0 := by
      have := congrArg BitVec.toNat (hlen.symm.trans hc_2)
      simp only [BitVec.toNat_ofNat] at this
      omega
    have hS' := hS.next F hkn (M1 := M) (fun _ _ => rfl) (fun t ht => absurd ht (by omega)) hS.static rfl
    rw [hlen, hsum]
    exact ih _ _ (by have := hnend hc; omega) ⟨⟨rfl, rfl, hx9, rfl, rfl, rfl, rfl, h23, h24, h25, h26, h27⟩, hS'⟩

end Rv64mc.ProofF.Runtime.ConcatSlice
