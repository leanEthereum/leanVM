/-
  Rv64mcFaithful.ProofF.Layout.BuildLayout.LKT

  **Pieces of `GKT`'s head** for a height that is not `0`: the fill loop of `vec![height; width]` (labels 864 to
  867, state `S864` after `i` words, `fill`) and the kappas' room test after it (labels 868 to 871, from `SF` to
  `KM` at label 850 or 872, `segX`). The labels before the loop (794 to 823, 859 to 863: the opcode bound, the
  overflow tests, the allocation at 813) and the path for height `0` (824 to 849: the allocation at 831, `memset`)
  are not here.

  ## Main results

  * in `LKT`: `wd_two`, `cmp8`, `add8`, `post0_store`, `S864`, `st_keep`, `SF`, `fill`, `room_lt`, `kc_room`, `segX`
-/

import Rv64mcFaithful.ProofF.Layout.BuildLayout.KKR
import Rv64mcFaithful.ProofF.Layout.BuildLayout.GCommon

namespace Rv64mc.ProofF.Layout.BuildLayout

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier Rv64mc.Model
open Rv64mc.ProofF.Layout.Tables (HeapAt sl tab getMem_sl_ne)
open Rv64mc.GenF.Verifier.Layout.BuildLayout (Link tmpl)

namespace LKT

variable {V : Ent} {L : Link} {need : Nat}

/-- Every table has two columns or more (the fill loop writes `w - 1` words, then the last). -/
theorem wd_two : ∀ t, t < 6 → 2 ≤ wd t := by decide +kernel

/-- **The fill loop's exit test** (label 866). -/
theorem cmp8 (p : Word) {i w : Nat} (hw : 8 * w < 2 ^ 64) (hi : i + 2 ≤ w) :
    p + BitVec.ofNat 64 (8 * i) + 8#64 = p + BitVec.ofNat 64 (8 * w) + 18446744073709551608#64 ↔ i + 2 = w := by
  rw [BitVec.add_assoc, BitVec.add_assoc, BitVec.add_right_inj, BitVec.ofNat_add_ofNat, BitVec.ofNat_add_ofNat]
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat] at this
    omega
  · intro h
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat]
    omega

/-- The next word of the buffer. -/
theorem add8 (p : Word) (i : Nat) : p + BitVec.ofNat 64 (8 * i) + 8#64 = p + BitVec.ofNat 64 (8 * (i + 1)) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat, Nat.mul_succ]

/-- **`Post0` through a store into one of its extra blocks.** -/
theorem post0_store {V : Frame.Ent} {fd : Lfundef (Op Reg) Reg} (hC : Frame.Ctx lay V need fd) {rows : List Word}
    {D : Nat} {Bt : List Hole} {r r' : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hP : Post0 V.env V.sp V.R0 V.m0 V.live V.τ rows D Bt r M g lv) {b : Hole} (hb : b ∈ Bt) {a : Word}
    (ha : b.Mem a.toNat) (v : Word) (h2 : r' .x2 = V.sp) :
    Post0 V.env V.sp V.R0 V.m0 V.live V.τ rows D Bt r' (M.setMem a v) g lv := by
  obtain ⟨-, hin⟩ := post0_blocks hP
  have hbl := (hin b hb).1
  obtain ⟨bh, bT, bu, bl, bc, ⟨hB0, -⟩, -⟩ := id hP
  have hA := hB0.heap.1
  have hf : FrameW (fun x => b.Mem x.toNat) M (M.setMem a v) := (FrameW.refl _ _).setMem ha
  have hP' := post0_trans (Bn := []) (r' := r') (M' := M.setMem a v) (D' := D) (g' := g) (lv' := lv) hP
    (fun B hBt hB => by simpa using Frame.base_storeB hC hB (hBt b hb) hf (by simp) h2 trivial)
    (fun o ho => by
      have : o < 0x240 := by simp only [p0slots, List.mem_cons, List.not_mem_nil, or_false] at ho; omega
      exact slot_keepB hC hA hbl hf this)
    (fun c hc hn y hy => MachineState.getMem_setMem_ne (store_out hA hbl hc (fun h => hn (h ▸ hb)) ha hy))
  simpa using hP'

/-- **The fill loop's head** (label 864) after `i` words, `i + 2 ≤ w`: `KT`'s facts at the bound raised by the new
buffer (at `s9`, owning `bt`, holding `i` heights), `a0` at word `i`, `a1` at word `w - 1`; `s3 = s7 = w`,
`s8 = 8 w`, `s4` the height, `s11` table `t`'s address, `TABLE_WIDTHS` at `s1` in the static data. -/
def S864 (V : Ent) (D t i : Nat) (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  t < 6 ∧ i + 2 ≤ wd t ∧ ∃ bK, Post0 V.env V.sp V.R0 V.m0 V.live V.τ V.rows D
      (bK ++ [⟨(r .x25).toNat, alignSize (8 * wd t)⟩]) r M g lv ∧
    M.getMem (sl V.sp 0x1c0) = BitVec.ofNat 64 (kc t) ∧ M.getMem (sl V.sp 0x1c8) = r .x21 ∧
    BufW 8 UEl M (r .x21) (kc t) (kapE V.R0 V.m0 V.rows t) bK ∧
    r .x22 = BitVec.ofNat 64 (kapE V.R0 V.m0 V.rows t).length ∧ M.getMem (sl V.sp 0x1d0) = r .x22 ∧
    BufW 8 UEl M (r .x25) (wd t) (List.replicate i (htt V.rows t)) [⟨(r .x25).toNat, alignSize (8 * wd t)⟩] ∧
    r .x10 = r .x25 + BitVec.ofNat 64 (8 * i) ∧
    r .x11 = r .x25 + BitVec.ofNat 64 (8 * wd t) + 18446744073709551608#64 ∧
    r .x20 = BitVec.ofNat 64 (htt V.rows t) ∧
    r .x19 = BitVec.ofNat 64 (wd t) ∧ r .x23 = BitVec.ofNat 64 (wd t) ∧ r .x24 = BitVec.ofNat 64 (8 * wd t) ∧
    r .x27 = tP V.sp M t ∧ r .x8 = tP V.sp M 6 ∧ r .x9 = 0xa0001258#64 ∧
    (∀ i, i < 6 → (r .x9 + BitVec.ofNat 64 (8 * i), BitVec.ofNat 64 (tableWidthsRust.getD i 0)) ∈ V.env.data) ∧
    r .x18 = 0x7ffffffffffffff8#64 ∧ r .x26 = 0xa0002010#64

/-- **A height stored at word `i` of the new buffer** keeps `Post0`, the kappas and their slots, and pushes one
height. -/
theorem st_keep (hO : Ok V L need) {D t i : Nat} {bK : List Hole} {p : Word} {r r' : Reg → Word} {M : MachineState}
    {g : LHeap} {lv : List Hole}
    (hP : Post0 V.env V.sp V.R0 V.m0 V.live V.τ V.rows D (bK ++ [⟨p.toNat, alignSize (8 * wd t)⟩]) r M g lv)
    (hK : BufW 8 UEl M (r .x21) (kc t) (kapE V.R0 V.m0 V.rows t) bK)
    (hT : BufW 8 UEl M p (wd t) (List.replicate i (htt V.rows t)) [⟨p.toNat, alignSize (8 * wd t)⟩])
    (hi : i < wd t) (h2 : r' .x2 = V.sp) (h21 : r' .x21 = r .x21) :
    let M' := M.setMem (p + BitVec.ofNat 64 (8 * i)) (BitVec.ofNat 64 (htt V.rows t))
    Post0 V.env V.sp V.R0 V.m0 V.live V.τ V.rows D (bK ++ [⟨p.toNat, alignSize (8 * wd t)⟩]) r' M' g lv ∧
      BufW 8 UEl M' (r' .x21) (kc t) (kapE V.R0 V.m0 V.rows t) bK ∧
      BufW 8 UEl M' p (wd t) (List.replicate (i + 1) (htt V.rows t)) [⟨p.toNat, alignSize (8 * wd t)⟩] ∧
      (∀ o, o < 0x240 → M'.getMem (sl V.sp o) = M.getMem (sl V.sp o)) ∧
      inWindow (p + BitVec.ofNat 64 (8 * i)) 8 = true ∧ (p + BitVec.ofNat 64 (8 * i)).toNat % 8 = 0 ∧
      noCodeAt M (p + BitVec.ofNat 64 (8 * i)) 8 = true := by
  intro M'
  have hC := hO.fx.ctx
  obtain ⟨hdj, hin⟩ := post0_blocks hP
  obtain ⟨bh, bT, bu, bl, bc, ⟨hB0, -⟩, -⟩ := id hP
  have hA := hB0.heap.1
  have hbt : (⟨p.toNat, alignSize (8 * wd t)⟩ : Hole) ∈ bK ++ [⟨p.toNat, alignSize (8 * wd t)⟩] := by simp
  have hbl := (hin _ hbt).1
  have hWs : WindowsH V.env V.sp M := (hO.pre.2.after hB0.code).callee (by have := hC.spN; omega)
  obtain ⟨e, hw, hal, hnc, b, hb, -, hm⟩ := buf_acc hWs hT hA (fun b hb => by simp at hb; simp [hb, hbl])
    (t := 8 * i) (by omega)
  simp only [List.mem_singleton] at hb
  subst hb
  have hf : FrameW (fun x => (⟨p.toNat, alignSize (8 * wd t)⟩ : Hole).Mem x.toNat) M M' :=
    (FrameW.refl _ _).setMem hm
  refine ⟨post0_store hC hP hbt hm _ h2, ?_, ?_, fun o ho => slot_keepB hC hA hbl hf ho, hw, hal (by omega), hnc⟩
  · rw [h21]
    refine bufW_keep uEl_keep hK fun y ⟨c, hc, hy⟩ => MachineState.getMem_setMem_ne ?_
    have hcl := (hin c (List.mem_append_left _ hc)).1
    refine store_out hA hbl hcl (fun h => ?_) hm hy
    have hd := (List.pairwise_append.1 hdj).2.2 c hc _ (List.mem_singleton_self _)
    have hpc := (hin c (List.mem_append_left _ hc)).2
    subst h; have := hpc; simp only [Disj, Hole.stop] at hd this; omega
  · rw [List.replicate_succ']
    refine bufW_push hT (by simp; omega) (fun k hk eb h => ?_) ⟨by have := htt_le V.rows t; omega, ?_, rfl⟩
    · refine ⟨h.1, ?_, h.2.2⟩
      rw [MachineState.getMem_setMem_ne (fun he => ?_)]; exact h.2.1
      have := congrArg BitVec.toNat he
      obtain ⟨-, -, hw', -⟩ := hT
      simp only [List.length_replicate] at hk
      rw [toNat_add_ofNat (by omega), e] at this; omega
    · simp only [List.length_replicate, MachineState.getMem_setMem_eq, M']

/-- **After the fill loop** (label 868): `S864`'s facts with all `w` heights stored. -/
def SF (V : Ent) (D t : Nat) (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  t < 6 ∧ ∃ bK, Post0 V.env V.sp V.R0 V.m0 V.live V.τ V.rows D
      (bK ++ [⟨(r .x25).toNat, alignSize (8 * wd t)⟩]) r M g lv ∧
    M.getMem (sl V.sp 0x1c0) = BitVec.ofNat 64 (kc t) ∧ M.getMem (sl V.sp 0x1c8) = r .x21 ∧
    BufW 8 UEl M (r .x21) (kc t) (kapE V.R0 V.m0 V.rows t) bK ∧
    r .x22 = BitVec.ofNat 64 (kapE V.R0 V.m0 V.rows t).length ∧ M.getMem (sl V.sp 0x1d0) = r .x22 ∧
    BufW 8 UEl M (r .x25) (wd t) (List.replicate (wd t) (htt V.rows t)) [⟨(r .x25).toNat, alignSize (8 * wd t)⟩] ∧
    r .x19 = BitVec.ofNat 64 (wd t) ∧ r .x23 = BitVec.ofNat 64 (wd t) ∧ r .x24 = BitVec.ofNat 64 (8 * wd t) ∧
    r .x27 = tP V.sp M t ∧ r .x8 = tP V.sp M 6 ∧ r .x9 = 0xa0001258#64 ∧
    (∀ i, i < 6 → (r .x9 + BitVec.ofNat 64 (8 * i), BitVec.ofNat 64 (tableWidthsRust.getD i 0)) ∈ V.env.data) ∧
    r .x18 = 0x7ffffffffffffff8#64 ∧ r .x26 = 0xa0002010#64

set_option rv_sym.heap true in
/-- **The fill loop** (labels 864 to 867): one height per pass, the last after the loop. -/
theorem fill (hO : Ok V L need) {D t : Nat} (k : ∀ r M g lv, SF V D t r M g lv → At V 1736 r M) :
    ∀ i, i < wd t - 1 → ∀ r M g lv, S864 V D t i r M g lv → At V 1728 r M := by
  refine down (wd t - 1) fun i hi ih r M g lv hS => ?_
  obtain ⟨ht, hi2, bK, hP, h1c0, h1c8, hK, h22, h1d0, hT, h10, h11, h20, h19, h23, h24, h27, h8, h9, hW, h18,
    h26⟩ := hS
  have hCx := hO.fx.ctx
  have hp := hCx.hp
  have hL := hO.fx.hL
  obtain ⟨bh, bT, bu, bl, bc, ⟨hB, -⟩, -⟩ := id hP
  have h2 := hB.hsp
  have hw92 : wd t ≤ 92 := (tab_facts.1 t ht).2.2
  obtain ⟨hP1, hK1, hT1, hs1, hw1, ha1, hn1⟩ := st_keep hO hP hK hT (by omega) h2 (r' := r) rfl
  obtain ⟨-, -, -, -, hw2, ha2, hn2⟩ := st_keep hO hP1 hK1 hT1 (by omega) h2 (r' := r) rfl
  rw [← add8] at hw2 ha2 hn2
  unfold At Frame.At
  have hR := And.intro h2 (And.intro h10 (And.intro h11 h20))
  rv_introT hR
  rv_symTH hp stop [1728, 1736] with [hL]
  all_goals try first | exact hw1 | exact hn1 | exact hw2 | exact hn2
  have e108 := hs1 0x108 (by decide)
  · have hne : i + 2 ≠ wd t := fun h => hc ((cmp8 _ (by omega) (by omega)).2 h)
    refine ih (by omega) _ _ g lv ⟨ht, by omega, bK, post0_regs hP1 rfl,
      (hs1 0x1c0 (by decide)).trans h1c0, (hs1 0x1c8 (by decide)).trans h1c8, hK1, h22,
      (hs1 0x1d0 (by decide)).trans h1d0, hT1, by rw [Tactic.rf_get_x10 .., Tactic.rf_get_x25 ..]; exact add8 _ _,
      by rw [Tactic.rf_get_x11 .., Tactic.rf_get_x25 ..], Tactic.rf_get_x20 ..,
      by rw [Tactic.rf_get_x19 ..] ; exact h19, by rw [Tactic.rf_get_x23 ..] ; exact h23,
      by rw [Tactic.rf_get_x24 ..] ; exact h24, ?_, ?_, by rw [Tactic.rf_get_x9 ..] ; exact h9,
      by rw [Tactic.rf_get_x9 ..] ; exact hW, by rw [Tactic.rf_get_x18 ..] ; exact h18,
      by rw [Tactic.rf_get_x26 ..] ; exact h26⟩
    · rw [Tactic.rf_get_x27 ..]; unfold tP; rw [e108]; exact h27
    · rw [Tactic.rf_get_x8 ..]; unfold tP; rw [e108]; exact h8
  · have he : i + 2 = wd t := (cmp8 _ (by omega) (by omega)).1 hc
    obtain ⟨hP2, hK2, hT2, hs2, -⟩ := st_keep hO hP1 hK1 hT1 (by omega) (r' := r) h2 rfl
    rw [show i + 1 + 1 = wd t by omega] at hT2
    have s : ∀ o, o < 0x240 → MachineState.getMem ((M.setMem (r .x25 + BitVec.ofNat 64 (8 * i))
        (BitVec.ofNat 64 (htt V.rows t))).setMem (r .x25 + BitVec.ofNat 64 (8 * (i + 1)))
        (BitVec.ofNat 64 (htt V.rows t))) (sl V.sp o) = M.getMem (sl V.sp o) := fun o ho => (hs2 o ho).trans (hs1 o ho)
    rw [add8]
    refine k _ _ g lv ⟨ht, bK, post0_regs hP2 rfl, (s 0x1c0 (by decide)).trans h1c0, (s 0x1c8 (by decide)).trans h1c8,
      hK2, h22, (s 0x1d0 (by decide)).trans h1d0, hT2, by rw [Tactic.rf_get_x19 ..] ; exact h19,
      by rw [Tactic.rf_get_x23 ..] ; exact h23, by rw [Tactic.rf_get_x24 ..] ; exact h24, ?_, ?_,
      by rw [Tactic.rf_get_x9 ..] ; exact h9, by rw [Tactic.rf_get_x9 ..] ; exact hW,
      by rw [Tactic.rf_get_x18 ..] ; exact h18, by rw [Tactic.rf_get_x26 ..] ; exact h26⟩
    · rw [Tactic.rf_get_x27 ..]; unfold tP; rw [s 0x108 (by decide)]; exact h27
    · rw [Tactic.rf_get_x8 ..]; unfold tP; rw [s 0x108 (by decide)]; exact h8

/-- **The kappas' room test** (labels 849, 871): `cap - len < w` unsigned. -/
theorem room_lt {c l n : Nat} (hl : l ≤ c) (hc : c < 2 ^ 64) (hn : n < 2 ^ 64) :
    BitVec.ofNat 64 c - BitVec.ofNat 64 l < BitVec.ofNat 64 n ↔ ¬ n ≤ c - l := by
  rw [BitVec.lt_def, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  constructor <;> intro h <;> omega

/-- **The kappas' capacity after table `t`** where they have room for it. -/
theorem kc_room (rows : List Word) (R0 : Reg → Word) (m0 : MachineState) {t : Nat} (ht : t < 6)
    (h : wd t ≤ kc t - (kapE R0 m0 rows t).length) : kc (t + 1) = kc t := by
  rw [kc_succ _ _ rows ht, rsvCap]
  split_ifs with h'
  · rfl
  · exact absurd h h'

set_option rv_sym.heap true in
/-- **Labels 868 to 871**: `s4 = 6`, then the kappas' room test, to label 850 or 872 at `KM`. -/
theorem segX (hO : Ok V L need) {D t : Nat}
    (k1 : ∀ r M g lv, KM V D t (kc t) r M g lv → ¬ wd t ≤ kc t - (kapE V.R0 V.m0 V.rows t).length →
      At V 1700 r M)
    (k2 : ∀ r M g lv, KM V D t (kc (t + 1)) r M g lv → At V 1744 r M) :
    ∀ r M g lv, SF V D t r M g lv → At V 1736 r M := by
  intro r M g lv ⟨ht, bK, hP, h1c0, h1c8, hK, h22, h1d0, hT, h19, h23, h24, h27, h8, h9, hW, h18, h26⟩
  have hCx := hO.fx.ctx
  have hp := hCx.hp
  have hL := hO.fx.hL
  obtain ⟨bh, bT, bu, bl, bc, ⟨hB, hF, -⟩, -⟩ := id hP
  have h2 := hB.hsp
  have h48 : M.getMem (V.sp + 72#64) = 6#64 := hF.2.2.2.2.2.1
  obtain ⟨-, -, hle, hc64, -⟩ := id hK
  have hWs : WindowsH V.env V.sp M := (hO.pre.2.after hB.code).callee (by have := hCx.spN; omega)
  have hwf := hWs.winFacts
  unfold WinFacts at hwf
  have hw92 : wd t ≤ 92 := (tab_facts.1 t ht).2.2
  have hR := And.intro h2 (And.intro h22 h23)
  unfold At Frame.At
  rv_introT hR
  rv_symTH hp stop [1700, 1744] with [hL]
  all_goals rw [show M.getMem (V.sp + 448#64) = _ from h1c0] at hc
  · refine k1 _ _ g lv ⟨ht, bK, _, post0_regs hP rfl, h1c0, h1c8, hK, Tactic.rf_get_x22 .., h1d0.trans h22, hT,
      by rw [Tactic.rf_get_x19 ..] ; exact h19, by rw [Tactic.rf_get_x23 ..],
      by rw [Tactic.rf_get_x24 ..] ; exact h24, by rw [Tactic.rf_get_x27 ..] ; exact h27,
      by rw [Tactic.rf_get_x8 ..] ; exact h8, by rw [Tactic.rf_get_x9 ..] ; exact h9,
      by rw [Tactic.rf_get_x9 ..] ; exact hW, by rw [Tactic.rf_get_x18 ..] ; exact h18,
      by rw [Tactic.rf_get_x26 ..] ; exact h26, by rw [Tactic.rf_get_x20 ..] ; exact h48⟩
      ((room_lt hle hc64 (by omega)).1 hc)
  · have e := kc_room V.rows V.R0 V.m0 ht
      (Classical.not_not.1 fun hn => BitVec.not_lt.2 hc ((room_lt hle hc64 (by omega)).2 hn))
    rw [← e] at h1c0 hK
    exact k2 _ _ g lv ⟨ht, bK, _, post0_regs hP rfl, h1c0, h1c8, hK, Tactic.rf_get_x22 .., h1d0.trans h22, hT,
      by rw [Tactic.rf_get_x19 ..] ; exact h19, by rw [Tactic.rf_get_x23 ..],
      by rw [Tactic.rf_get_x24 ..] ; exact h24, by rw [Tactic.rf_get_x27 ..] ; exact h27,
      by rw [Tactic.rf_get_x8 ..] ; exact h8, by rw [Tactic.rf_get_x9 ..] ; exact h9,
      by rw [Tactic.rf_get_x9 ..] ; exact hW, by rw [Tactic.rf_get_x18 ..] ; exact h18,
      by rw [Tactic.rf_get_x26 ..] ; exact h26, by rw [Tactic.rf_get_x20 ..] ; exact h48⟩

end LKT

end Rv64mc.ProofF.Layout.BuildLayout
