/-
  Rv64mcFaithful.ProofF.Runtime.ConcatVec.Copy

  **`[Vec<E>; 2]::concat`'s two copies** (labels 44 to 63, pc 88 to 128): `xs`'s elements to the buffer's start, then
  `ys`'s after them, each by `memcpy` (`MemcpyGH`) when nonempty; each reserve is unreachable (the capacity is the
  total). Then the exit (`exit_ok`).

  ## Main results

  * `Fx.src_kept`, `copy2`, `copy1`
-/

import Rv64mcFaithful.ProofF.Runtime.ConcatVec.Exit

namespace Rv64mc.ProofF.Runtime.ConcatVec

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Alloc.Hyps
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts
open Rv64mc.ProofF.Layout.Concat (Saved vOf)
open Rv64mc.ProofF.Runtime.ConcatSlice (shl4 elist_copy)
open Rv64mc.GenF.Alloc.Slice.SliceVecE.AsConcatE.Concat (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {needC : Nat} {top ret : Word}
  {m0 : MachineState} {R0 : Reg → Word} {live : List Hole} {τ : Nat} {xs ys : List (Word × Word)}
  {bx by' : List Hole}

/-- **A source vector's elements are kept** by a memory written only where `StepW` says: they lie in a block in use. -/
theorem Fx.src_kept (F : Fx env p i L needC top m0 R0 live τ xs ys bx by') {M : MachineState}
    (hf : FrameW (StepW env live top) m0 M) {P : Word} {zs : List (Word × Word)}
    (hlt : P.toNat + 16 * zs.length < 2 ^ 64) (hel : ∀ t (ht : t < zs.length), EAtH m0 (P + BitVec.ofNat 64 (16 * t)) zs[t])
    (hb : zs ≠ [] → P.toNat % 8 = 0 ∧ ∃ b ∈ live, b.addr = P.toNat ∧ P.toNat + 16 * zs.length ≤ b.stop) :
    EListAtH M P zs := by
  refine ⟨by simp only [GenF.Layouts.E.byteSize]; omega, fun t ht => ?_⟩
  have hne : zs ≠ [] := fun h => by simp [h] at ht
  obtain ⟨-, b, hbl, hba, hbe⟩ := hb hne
  obtain ⟨e0, e1⟩ := hel t ht
  unfold EAtH
  simp only [GenF.Layouts.E.byteSize, GenF.Layouts.E.c0, GenF.Layouts.E.c1] at e0 e1 ⊢
  have ea : (P + BitVec.ofNat 64 (16 * t)).toNat = P.toNat + 16 * t := toNat_add_ofNat (by omega)
  refine ⟨?_, ?_⟩
  · rw [hf _ (F.not_stepW_live hbl (by simp only [Hole.Mem, Hole.stop] at hbe ⊢; rw [BitVec.add_zero, ea]; omega))]
    exact e0
  · rw [hf _ (F.not_stepW_live hbl (by
      simp only [Hole.Mem, Hole.stop] at hbe ⊢; rw [toNat_add_ofNat (by omega), ea]; omega))]
    exact e1

set_option rv_sym.heap true in
/-- **The second copy and the exit**, from label 53 with `xs` copied. -/
theorem copy2 (F : Fx env p i L needC top m0 R0 live τ xs ys bx by') {Q : State rvIsa → Prop} {rest : List Frame}
    (hk : Cont env p live τ xs ys Q ret top rest R0 m0) {q : Word} {R : Reg → Word} {M : MachineState} {g : LHeap}
    {lv : List Hole} (hS : Stg env top ret R0 m0 live τ (xs.length + ys.length) xs q M g lv)
    (h2 : R .x2 = top + 18446744073709551520#64) (h9 : R .x9 = R0 .x10) (h18 : R .x18 = R0 .x11)
    (h19 : R .x19 = BitVec.ofNat 64 xs.length) (h8 : R .x8 = BitVec.ofNat 64 ys.length) (h10 : R .x10 = 0#64)
    (h20 : R .x20 = BitVec.ofNat 64 (xs.length + ys.length)) (h21 : R .x21 = q) (h23 : R .x23 = R0 .x23)
    (h24 : R .x24 = R0 .x24) (h25 : R .x25 = R0 .x25) (h26 : R .x26 = R0 .x26) (h27 : R .x27 = R0 .x27) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 106, ret, top⟩ :: rest, R, M⟩ := by
  have hp := F.hp
  have hL := F.hL
  have hcpy := F.hcpy
  have hstk := F.stk
  have hw := F.win
  obtain ⟨f1, f2, f3, f4⟩ := Rv64mc.ProofF.Auto.allocFacts env hw
  have hlay := env.layout
  have hS16 := F.total_le
  obtain ⟨P, hP, hly, hyl, hy64, hyel, hyb⟩ := F.ys_at
  have hPM : M.getMem (R0 .x11 + 32#64) = P := (F.hdr_kept hS.frame (c := 32) (by omega)).trans hP
  have hw32 : inWindow (R0 .x11 + 32#64) 8 = true := F.hdr_win (c := 32) (by omega)
  have hal32 : (R0 .x11 + 32#64).toNat % 8 = 0 := by
    have := F.hdr_lt; have := F.pre.1
    rw [show (32#64 : Word) = BitVec.ofNat 64 32 from rfl, toNat_add_ofNat (by omega)]; omega
  have hqt := hS.q_top
  have hqlt := hS.qlt
  simp only [eB, GenF.Layouts.E.byteSize] at hqlt
  have eS : (top + 18446744073709551520#64).toNat = top.toNat - 96 := toNat_neg rfl (by omega)
  have e72 : (top + 18446744073709551544#64).toNat = top.toNat - 72 := toNat_neg rfl (by omega)
  have hshx : (BitVec.ofNat 64 xs.length <<< 4).toNat = 16 * xs.length := shl4 (by omega)
  have hshy : (BitVec.ofNat 64 ys.length <<< 4).toNat = 16 * ys.length := shl4 (by omega)
  have hd : (q + BitVec.ofNat 64 xs.length <<< 4).toNat = q.toNat + 16 * xs.length := by
    rw [BitVec.toNat_add, hshx]; omega
  have hS1 := hS.store (by omega) hw (BitVec.ofNat 64 xs.length)
  have hq8 : ys ≠ [] → q.toNat % 8 = 0 := fun h => by
    have := List.length_pos_iff.2 h; rcases hS.q8 with h | h <;> omega
  have hR := And.intro h2 (And.intro h9 (And.intro h18 (And.intro h19 (And.intro h8 (And.intro h10
    (And.intro h20 h21))))))
  rv_introT hR
  rv_symTH hp stop [128, 198] through [118] with [hL] using [hcpy]
  · exact hw32
  · exact (hw.after hS.code).noCodeAt (hw.stack (by rw [e72]; omega) (by rw [e72]; omega)) (by decide)
  -- the reserve: unreachable
  · exfalso
    simp only [BitVec.lt_def, BitVec.toNat_sub, BitVec.toNat_ofNat] at hc
    omega
  -- `ys` empty: no copy
  · have h0 : ys.length = 0 := by
      have := congrArg BitVec.toNat hc; simp only [BitVec.toNat_ofNat] at this; omega
    have hS2 := hS1.app (zs := ys) (by omega) (hw := hw) (by omega) (FrameW.refl _ _)
      (fun t ht => absurd ht (by omega)) hS1.static rfl
    exact exit_ok F hk hS2 rfl rfl rfl rfl h23 h24 h25 h26 h27
  · exact hS1.static
  -- `memcpy`'s source: `ys`'s buffer, in a block in use
  · have hne : ys ≠ [] := fun h => hc (by simp [h])
    obtain ⟨hP8, b, hb, hba, hbe⟩ := hyb hne
    obtain ⟨b1, b2, -, -⟩ := F.live_bound hb
    rw [hPM, hshy]
    have hpos := List.length_pos_iff.2 hne
    have e1 : P.toNat / 8 * 8 = P.toNat := by omega
    have e2 : (P.toNat + 16 * ys.length + 7) / 8 * 8 = P.toNat + 16 * ys.length := by omega
    rw [e1, e2, BitVec.ofNat_toNat, BitVec.setWidth_eq, Nat.add_sub_cancel_left]
    exact .inr ⟨hw.heap (by omega) (by omega), .inl (by omega)⟩
  -- `memcpy`'s ranges apart
  · have hne : ys ≠ [] := fun h => hc (by simp [h])
    obtain ⟨hP8, b, hb, hba, hbe⟩ := hyb hne
    rw [hPM, hshy, hd]
    have hpos := List.length_pos_iff.2 hne
    by_contra hcon
    have := hS1.live_off hb (y := max P.toNat (q.toNat + 16 * xs.length)) (by omega)
    omega
  · rw [Tactic.rf_get_x2]
    exact (hw.after hS1.code).callee (by rw [eS]; omega)
  -- after `memcpy`: `ys` appended, then the exit
  · have hne : ys ≠ [] := fun h => hc (by simp [h])
    obtain ⟨hP8, b, hb, hba, hbe⟩ := hyb hne
    have hpos := List.length_pos_iff.2 hne
    have hq := hq8 hne
    have hfr1 : FrameW (fun a => (env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < top.toNat - 96) ∨
        (q.toNat + 16 * xs.length ≤ a.toNat ∧ a.toNat < q.toNat + 16 * (xs.length + ys.length)))
        (M.setMem (top + 18446744073709551544#64) (BitVec.ofNat 64 xs.length)) m1 :=
      fun a ha => hret1_14 a fun h => ha (by
        rcases h with h | h
        · exact .inl (by rw [eS] at h; exact h)
        · rw [hd, hshy] at h; exact .inr (by omega))
    rw [hPM, hshy] at hret1_16
    have hcp := elist_copy (es := ys) (d := q + BitVec.ofNat 64 xs.length <<< 4) (by rw [hd]; omega) hP8
      (by rw [hd]; omega) (F.src_kept hS1.frame hy64 hyel hyb) hret1_16
    have hel1 : ∀ t (ht : t < ys.length), EAtH m1 (q + BitVec.ofNat 64 (16 * (xs.length + t))) ys[t] := by
      intro t ht
      have h := hcp t ht
      have e : q + BitVec.ofNat 64 xs.length <<< 4 + BitVec.ofNat 64 (16 * t) =
          q + BitVec.ofNat 64 (16 * (xs.length + t)) := by
        apply BitVec.eq_of_toNat_eq
        rw [toNat_add_ofNat (by omega), hd, toNat_add_ofNat (by omega)]
        ring
      rwa [e] at h
    have hS2 := hS1.app (zs := ys) (by omega) (hw := hw) (by omega) hfr1 hel1 hret1_15
      (by rw [hret1_18])
    exact exit_ok F hk hS2 rfl rfl rfl rfl h23 h24 h25 h26 h27

set_option rv_sym.heap true in
/-- **The first copy**, from label 44 with no element copied, then `copy2`. -/
theorem copy1 (F : Fx env p i L needC top m0 R0 live τ xs ys bx by') {Q : State rvIsa → Prop} {rest : List Frame}
    (hk : Cont env p live τ xs ys Q ret top rest R0 m0) {q : Word} {R : Reg → Word} {M : MachineState} {g : LHeap}
    {lv : List Hole} (hS : Stg env top ret R0 m0 live τ (xs.length + ys.length) [] q M g lv)
    (h2 : R .x2 = top + 18446744073709551520#64) (h9 : R .x9 = R0 .x10) (h18 : R .x18 = R0 .x11)
    (h19 : R .x19 = BitVec.ofNat 64 xs.length) (h8 : R .x8 = BitVec.ofNat 64 ys.length)
    (h11 : R .x11 = m0.getMem (R0 .x11 + 8#64))
    (h20 : R .x20 = BitVec.ofNat 64 (xs.length + ys.length)) (h21 : R .x21 = q) (h23 : R .x23 = R0 .x23)
    (h24 : R .x24 = R0 .x24) (h25 : R .x25 = R0 .x25) (h26 : R .x26 = R0 .x26) (h27 : R .x27 = R0 .x27) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 88, ret, top⟩ :: rest, R, M⟩ := by
  have hp := F.hp
  have hL := F.hL
  have hcpy := F.hcpy
  have hstk := F.stk
  have hw := F.win
  obtain ⟨f1, f2, f3, f4⟩ := Rv64mc.ProofF.Auto.allocFacts env hw
  have hlay := env.layout
  have hS16 := F.total_le
  obtain ⟨P, hP, hlx, hxl, hx64, hxel, hxb⟩ := F.xs_at
  have hqt := hS.q_top
  have hqlt := hS.qlt
  simp only [eB, GenF.Layouts.E.byteSize] at hqlt
  have eS : (top + 18446744073709551520#64).toNat = top.toNat - 96 := toNat_neg rfl (by omega)
  have hshx : (BitVec.ofNat 64 xs.length <<< 4).toNat = 16 * xs.length := shl4 (by omega)
  have hq8 : xs ≠ [] → q.toNat % 8 = 0 := fun h => by
    have := List.length_pos_iff.2 h; rcases hS.q8 with h | h <;> omega
  rw [hP] at h11
  have hR := And.intro h2 (And.intro h9 (And.intro h18 (And.intro h19 (And.intro h8 (And.intro h11
    (And.intro h20 h21))))))
  rv_introT hR
  rv_symTH hp stop [106] through [94] with [hL] using [hcpy]
  -- `xs` empty: no copy
  · have h0 : xs.length = 0 := by
      have := congrArg BitVec.toNat hc; simp only [BitVec.toNat_ofNat] at this; omega
    have hx0 : xs = [] := List.eq_nil_of_length_eq_zero h0
    subst hx0
    exact copy2 F hk hS rfl rfl rfl rfl rfl rfl rfl rfl h23 h24 h25 h26 h27
  · exact hS.static
  -- `memcpy`'s source: `xs`'s buffer, in a block in use
  · have hne : xs ≠ [] := fun h => hc (by simp [h])
    obtain ⟨hP8, b, hb, hba, hbe⟩ := hxb hne
    obtain ⟨b1, b2, -, -⟩ := F.live_bound hb
    rw [hshx]
    have hpos := List.length_pos_iff.2 hne
    have e1 : P.toNat / 8 * 8 = P.toNat := by omega
    have e2 : (P.toNat + 16 * xs.length + 7) / 8 * 8 = P.toNat + 16 * xs.length := by omega
    rw [e1, e2, BitVec.ofNat_toNat, BitVec.setWidth_eq, Nat.add_sub_cancel_left]
    exact .inr ⟨hw.heap (by omega) (by omega), .inl (by omega)⟩
  -- `memcpy`'s ranges apart
  · have hne : xs ≠ [] := fun h => hc (by simp [h])
    obtain ⟨hP8, b, hb, hba, hbe⟩ := hxb hne
    rw [hshx]
    have hpos := List.length_pos_iff.2 hne
    by_contra hcon
    have := hS.live_off hb (y := max P.toNat q.toNat) (by omega)
    omega
  · rw [Tactic.rf_get_x2]
    exact (hw.after hS.code).callee (by rw [eS]; omega)
  -- after `memcpy`: `xs` copied, then `copy2`
  · have hne : xs ≠ [] := fun h => hc (by simp [h])
    obtain ⟨hP8, b, hb, hba, hbe⟩ := hxb hne
    have hpos := List.length_pos_iff.2 hne
    have hq := hq8 hne
    have hfr1 : FrameW (fun a => (env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < top.toNat - 96) ∨
        (q.toNat + 16 * ([] : List (Word × Word)).length ≤ a.toNat ∧
          a.toNat < q.toNat + 16 * (([] : List (Word × Word)).length + xs.length))) M m1 :=
      fun a ha => hret1_14 a fun h => ha (by
        rcases h with h | h
        · exact .inl (by rw [eS] at h; exact h)
        · rw [hshx] at h; exact .inr (by simp only [List.length_nil]; omega))
    rw [hshx] at hret1_16
    have hcp := elist_copy (es := xs) (d := q) hq hP8 (by omega) (F.src_kept hS.frame hx64 hxel hxb)
      (by simpa only [BitVec.add_zero] using hret1_16)
    have hel1 : ∀ t (ht : t < xs.length),
        EAtH m1 (q + BitVec.ofNat 64 (16 * (([] : List (Word × Word)).length + t))) xs[t] := by
      intro t ht
      simpa only [List.length_nil, Nat.zero_add] using hcp t ht
    have hS2 := hS.app (zs := xs) (by omega) (hw := hw) (by simp only [List.length_nil]; omega) hfr1 hel1 hret1_15
      (by rw [hret1_18])
    rw [List.nil_append] at hS2
    exact copy2 F hk hS2 rfl rfl rfl rfl rfl rfl rfl rfl h23 h24 h25 h26 h27

end Rv64mc.ProofF.Runtime.ConcatVec
