/-
  Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.ProdLoop

  **Parts B14 to B19 of `verify_bus_balance`, the products' loop** (wave B2), labels 1013 to 1777 and the loop's
  step at labels 988 to 1012: from `Prod j k` to `Prods` (label 1778). One round (`prod_step`) is the inlined `E`
  product (`prod_mul`) of the running product and `ch[j][k]`, to `Prod j (k + 1)` or, at the child's end, to label 988
  (`PNext`); `prod_next` stores the product `j` and moves to `Prod (j + 1) 0` or, after the third, to `Prods`. The loop
  writes the product's spills, the cursor's three frame words and the products' buffer (`PW`) and allocates nothing.
  The exit at label 986 (a child with no scalars) is dead.

  ## Main definitions

  * `PNext`: label 988, child `j`'s product in `x5`, `x28`; `PRegs`: the masks' registers

  ## Main results

  * `pcore_prods`: `Prods` from `PCore`
  * `child_at`: child `j`'s scalars under the cursor
  * `Vx.prod_step`: one round, from `Prod j k`
  * `Vx.prod_next`: labels 988 to 1012, from `PNext j`
  * `Vx.prod_loop`: parts B14 to B19, from `Prod j k` to `Prods`
-/

import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.ProdKeep
import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.ProdMul

namespace Rv64mc.ProofF.Bus.VerifyBusBalance

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.GenF.Verifier.Bus.VerifyBusBalance (Link tmpl)

variable {env : EnvH} {l : Model.LayoutRust} {bc : Model.BytecodeRust} {t : Model.TState} {bs live0 : List Hole}
  {τ0 : Nat} {R0 : Reg → Word} {m0 : MachineState} {live : List Hole} {regs : Reg → Word} {m : MachineState}
  {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {need : Nat} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame} {bl bbs : List Hole}

/-- The masks' registers at `Prod` (`ProdMasks`' registers). -/
abbrev PRegs (R0 : Reg → Word) (regs : Reg → Word) (m : MachineState) : Prop :=
  regs .x23 = 0x1111111111111111#64 ∧ regs .x22 = 0x2222222222222222#64 ∧ regs .x19 = 0x4444444444444444#64 ∧
    regs .x8 = 0x8888888888888888#64 ∧ regs .x20 = m.getMem (spOf R0 + 0x1d0#64) ∧
    regs .x25 = m.getMem (spOf R0 + 0x1d8#64) ∧ regs .x21 = 0xff0000#64

/-- **The products' loop at label 988**: `PCore`, the first `j` products stored, child `j`'s product in `x5`, `x28`,
`j` and `16 j` at `sp + 0x140`, `sp + 0x138`, the masks' registers. -/
structure PNext (env : EnvH) (l : Model.LayoutRust) (t : Model.TState) (bs live0 : List Hole) (R0 : Reg → Word)
    (m0 : MachineState) (τ0 : Nat) (live : List Hole) (regs : Reg → Word) (m : MachineState) (bL wb : List Hole)
    (w : List E) (b sh ct : E) (tc : Model.TState) (L : Nat) (vs pt : List E) (ti : Model.TState) (c : E)
    (xs : List E) (cl : E) (ch : List (List E)) (t3 : Model.TState) (j : Nat) : Prop where
  core : PCore env l t bs live0 R0 m0 τ0 live regs m bL wb w b sh ct tc L vs pt ti c xs cl ch t3
  products : EsAt m (m.getMem (spOf R0 + 0x110#64)) (prods (ch.take j))
  acc : (regs .x5, regs .x28) = Model.limbs ((ch.getD j []).foldl (· * ·) 1)
  cursor : m.getMem (spOf R0 + 0x140#64) = BitVec.ofNat 64 j ∧ m.getMem (spOf R0 + 0x138#64) = BitVec.ofNat 64 (16 * j)
  masks : PRegs R0 regs m
  lt : j < 3

/-- **`Prods` from `PCore`**, the three products at `x18` (`sp + 0x110`), `x9 = 3`. -/
theorem pcore_prods {bL wb : List Hole} {w : List E} {b sh ct : E} {tc : Model.TState} {Ly : Nat} {vs pt : List E}
    {ti : Model.TState} {c : E} {xs : List E} {cl : E} {ch : List (List E)} {t3 : Model.TState}
    (h : PCore env l t bs live0 R0 m0 τ0 live regs m bL wb w b sh ct tc Ly vs pt ti c xs cl ch t3)
    (h9 : regs .x9 = 3#64) (h18 : regs .x18 = m.getMem (spOf R0 + 0x110#64))
    (hE : EsAt m (m.getMem (spOf R0 + 0x110#64)) (prods ch)) :
    Prods env l t bs live0 R0 m0 τ0 live regs m bL wb w b sh ct tc Ly vs pt ti c xs cl ch t3 := by
  refine ⟨h.fr, h.slots, h.x, h.comb_hi, h.claim, h.children, ⟨h9, h18, ?_, by rw [h18]; exact hE⟩, by
    rw [h18]; exact h.heap, h.transcript, h.model⟩
  rw [h18]
  exact .inr ⟨fun b hb => h.heap.perm.symm.subset (List.mem_append_left _ (List.mem_append_right _ hb)),
    Nat.le_refl _, h.phdr.2⟩

/-- **Child `j`'s scalars** at `A` (the cursor's base): aligned, in the heap, `ch[j]` there. -/
theorem child_at {bL wb : List Hole} {w : List E} {b sh ct : E} {tc : Model.TState} {Ly : Nat} {vs pt : List E}
    {ti : Model.TState} {c : E} {xs : List E} {cl : E} {ch : List (List E)} {t3 : Model.TState}
    (h : PCore env l t bs live0 R0 m0 τ0 live regs m bL wb w b sh ct tc Ly vs pt ti c xs cl ch t3) {j : Nat}
    (hj : j < 3) :
    let A := m.getMem (m.getMem (spOf R0 + 0x148#64) + BitVec.ofNat 64 (24 * j) + 8#64)
    ∃ hjl : j < ch.length, A.toNat % 8 = 0 ∧ env.alloc.bottom ≤ A.toNat ∧
      A.toNat + 16 * 2 ^ layerStep Ly ≤ env.alloc.top ∧ ch[j].length = 2 ^ layerStep Ly ∧ EsAt m A ch[j] ∧
      ch.getD j [] = ch[j] ∧
      (m.getMem (spOf R0 + 0x148#64) + BitVec.ofNat 64 (24 * j) + 8#64).toNat =
        (m.getMem (spOf R0 + 0x148#64)).toNat + 24 * j + 8 ∧
      (m.getMem (spOf R0 + 0x148#64) + BitVec.ofNat 64 (24 * j) + 16#64).toNat =
        (m.getMem (spOf R0 + 0x148#64)).toNat + 24 * j + 16 ∧
      env.alloc.bottom ≤ (m.getMem (spOf R0 + 0x148#64)).toNat ∧
      (m.getMem (spOf R0 + 0x148#64)).toNat + 24 * j + 24 ≤ env.alloc.top ∧
      (m.getMem (spOf R0 + 0x148#64)).toNat % 8 = 0 := by
  intro A
  have hlay := env.layout
  have hao := env.alloc_ok.2.2.1
  have hst := env.stat_le_stack
  obtain ⟨τ, ⟨g, hA, -, -⟩, -⟩ := h.heap.budget
  have hp := h.heap.perm
  have hown : ∀ e ∈ chOwn m (spOf R0), e ∈ live := fun e he => hp.symm.subset (List.mem_append_left _
    (List.mem_append_left _ (List.mem_append_right _ he)))
  obtain ⟨-, h70, hpa, hlen, hch⟩ := h.children
  have hjl : j < ch.length := by omega
  obtain ⟨-, cl, cb, ce⟩ := hch j hjl
  have hob : (⟨(m.getMem (spOf R0 + 0x148#64)).toNat, alignSize (24 * (m.getMem (spOf R0 + 0x70#64)).toNat)⟩ :
      Hole) ∈ chOwn m (spOf R0) :=
    List.mem_append_right _ (by simp [vBuf, show (m.getMem (spOf R0 + 0x70#64)).toNat ≠ 0 by omega])
  obtain ⟨o1, o2, -⟩ := allocAt_block hA (hown _ hob)
  dsimp only at o1 o2
  have hle := le_alignSize (24 * (m.getMem (spOf R0 + 0x70#64)).toNat)
  have e8 : (m.getMem (spOf R0 + 0x148#64) + BitVec.ofNat 64 (24 * j) + 8#64).toNat =
      (m.getMem (spOf R0 + 0x148#64)).toNat + 24 * j + 8 := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat (by omega)]; omega
  have e16 : (m.getMem (spOf R0 + 0x148#64) + BitVec.ofNat 64 (24 * j) + 16#64).toNat =
      (m.getMem (spOf R0 + 0x148#64)).toNat + 24 * j + 16 := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat (by omega)]; omega
  have hpos := Nat.two_pow_pos (layerStep Ly)
  rcases cb with ⟨-, h0⟩ | ⟨hin, hnc, hal⟩
  · omega
  have hc0 : (m.getMem (m.getMem (spOf R0 + 0x148#64) + BitVec.ofNat 64 (24 * j))).toNat ≠ 0 := by omega
  have hmem : (⟨A.toNat, alignSize (16 * (m.getMem (m.getMem (spOf R0 + 0x148#64) +
      BitVec.ofNat 64 (24 * j))).toNat)⟩ : Hole) ∈ eBuf A (m.getMem (m.getMem (spOf R0 + 0x148#64) +
        BitVec.ofNat 64 (24 * j))).toNat := by simp [vBuf, hc0]
  obtain ⟨c1, c2, -⟩ := allocAt_block hA (hin _ hmem)
  have hle' := le_alignSize (16 * (m.getMem (m.getMem (spOf R0 + 0x148#64) + BitVec.ofNat 64 (24 * j))).toNat)
  dsimp only at c1 c2
  exact ⟨hjl, hal, c1, by omega, cl, ce, by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjl],
    e8, e16, o1, by omega, hpa⟩

namespace Vx

variable (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0)
include V

/-- `sp + c` as the executor writes it, `top + (2 ^ 64 - 0x5d0 + c)`. -/
theorem top_sp {c d : Nat} (hd : d = 2 ^ 64 - 0x5d0 + c) :
    top + BitVec.ofNat 64 d = spOf R0 + BitVec.ofNat 64 c := by
  rw [V.sp_eq, BitVec.add_assoc, ← BitVec.ofNat_add, hd]
  congr 2

/-- **One round of the products' loop** (labels 1013 to 1777): from `Prod j k`, the product times `ch[j][k]`, to
`Prod j (k + 1)` at label 1013 or, after the child's last scalar, to `PNext j` at label 988. -/
theorem prod_step {bL wb : List Hole} {w : List E} {b sh ct : E} {tc : Model.TState} {Ly : Nat} {vs pt : List E}
    {ti : Model.TState} {c : E} {xs : List E} {cl : E} {ch : List (List E)} {t3 : Model.TState} {j k : Nat}
    (h : Prod env l t bs live0 R0 m0 τ0 live regs m bL wb w b sh ct tc Ly vs pt ti c xs cl ch t3 j k)
    (hk1 : ∀ regs' m', Prod env l t bs live0 R0 m0 τ0 live regs' m' bL wb w b sh ct tc Ly vs pt ti c xs cl ch t3 j
      (k + 1) → Run p i Q ret top rest m0 2026 regs' m')
    (hk2 : ∀ regs' m', PNext env l t bs live0 R0 m0 τ0 live regs' m' bL wb w b sh ct tc Ly vs pt ti c xs cl ch t3 j →
      Run p i Q ret top rest m0 1976 regs' m') :
    Run p i Q ret top rest m0 2026 regs m := by
  intro hcd
  have hw : WindowsH env top m := V.win.after hcd
  have hs := V.sp_toNat
  have hlim := V.lim
  have hlay := env.layout
  have hao := env.alloc_ok.2.2.1
  have hst := env.stat_le_stack
  have hj := h.model.2.2.2.1
  have hkn := h.model.2.2.2.2
  have hc0 := prod_core h
  obtain ⟨hjl, hal, hb, htop, hcl, hce, hgd, -⟩ := child_at hc0 hj
  obtain ⟨τ, ⟨g, hA, -, -⟩, -⟩ := h.heap.budget
  obtain ⟨r12, r180, r140, r138⟩ := h.cursor
  obtain ⟨m23, m1e0, m22, m1e8, m19, m1f8, m8, m1f0, m20, m25, m21⟩ := h.masks
  set A := m.getMem (m.getMem (spOf R0 + 0x148#64) + BitVec.ofNat 64 (24 * j) + 8#64) with hAdef
  have eA : ∀ x, x ≤ 16 * 2 ^ layerStep Ly + 8 → (A + BitVec.ofNat 64 x).toNat = A.toNat + x := fun x hx =>
    toNat_add_ofNat (by omega)
  have em8 : regs .x12 + 18446744073709551608#64 = A + BitVec.ofNat 64 (16 * k) := by
    have e : BitVec.ofNat 64 (16 * k + 8) + 18446744073709551608#64 = BitVec.ofNat 64 (16 * k) := by
      rw [BitVec.ofNat_add, BitVec.add_assoc, show (8#64 : Word) + 18446744073709551608#64 = 0#64 by decide,
        BitVec.add_zero]
    rw [r12, BitVec.add_assoc, e]
  have e8 : A + BitVec.ofNat 64 (16 * k) + BitVec.ofNat 64 GenF.Layouts.E.c1 = regs .x12 := by
    rw [r12, BitVec.add_assoc, ← BitVec.ofNat_add]
  have e0 : A + BitVec.ofNat 64 (16 * k) + BitVec.ofNat 64 GenF.Layouts.E.c0 = A + BitVec.ofNat 64 (16 * k) := by
    simp only [GenF.Layouts.E.c0, BitVec.add_zero]
  have hkl : k < ch[j].length := by omega
  obtain ⟨hv0, hv1⟩ := hce k hkl
  rw [e0] at hv0
  rw [e8] at hv1
  have ehi := eA (16 * k) (by omega)
  have ehi8 := eA (16 * k + 8) (by omega)
  have e1c8 := V.top_sp (R0 := R0) (c := 0x1c8) (d := 18446744073709550584) rfl
  have e180 := V.top_sp (R0 := R0) (c := 0x180) (d := 18446744073709550512) rfl
  have hfr := V.frame_toNat (R0 := R0) (c := 0x1c8) (by decide)
  have hcs := h.slots.consts
  refine prod_mul V.hp hlim V.al hw (h.fr.sp.trans V.sp_eq) (a := Model.limbs (((ch.getD j []).take k).foldl (· * ·) 1))
    (b := Model.limbs ch[j][k]) (congrArg Prod.fst h.acc) (congrArg Prod.snd h.acc) (by rw [em8]; exact hv0) hv1
    (by rw [em8]; exact hw.heap (by rw [ehi]; omega) (by rw [ehi]; omega))
    (by rw [r12]; exact hw.heap (by rw [ehi8]; omega) (by rw [ehi8]; omega))
    (by rw [em8, ehi]; omega) (by rw [r12, ehi8]; omega)
    (by rw [em8, e1c8]; exact Tactic.ne_of_toNat (by rw [ehi, hfr]; omega))
    (by rw [r12, e1c8]; exact Tactic.ne_of_toNat (by rw [ehi8, hfr]; omega))
    m23 m22 m19 m8 (m20.trans hcs.c1d0) (m25.trans hcs.c1d8) m21
    (by rw [V.top_sp (c := 0x168) (d := 18446744073709550488) rfl]; exact hcs.c168)
    (by rw [V.top_sp (c := 0x170) (d := 18446744073709550496) rfl]; exact hcs.c170)
    (by rw [V.top_sp (c := 0x178) (d := 18446744073709550504) rfl]; exact hcs.c178)
    (by rw [V.top_sp (c := 0x1d0) (d := 18446744073709550592) rfl]; exact hcs.c1d0)
    (by rw [V.top_sp (c := 0x1d8) (d := 18446744073709550600) rfl]; exact hcs.c1d8)
    (by rw [V.top_sp (c := 0x1e0) (d := 18446744073709550608) rfl]; exact m1e0)
    (by rw [V.top_sp (c := 0x1e8) (d := 18446744073709550616) rfl]; exact m1e8)
    (by rw [V.top_sp (c := 0x1f0) (d := 18446744073709550624) rfl]; exact m1f0)
    (by rw [V.top_sp (c := 0x1f8) (d := 18446744073709550632) rfl]; exact m1f8) ?_
  intro r' M' q2 qacc q12 _ q23 q22 q19 q8 q20 q25 q21 hf hcode
  rw [e180]
  have hW : ∀ x, ProdSpill top x → PW R0 (m.getMem (spOf R0 + 0x110#64)) x := fun x hx =>
    .inl ⟨by unfold ProdSpill at hx; omega, by unfold ProdSpill at hx; omega⟩
  have hc' := V.pcore_keep hc0 hf hW (q2.trans h.fr.sp)
  have kf : ∀ d, d < 0x5d0 → d < 0x188 ∨ 0x1c8 < d →
      M'.getMem (spOf R0 + BitVec.ofNat 64 d) = m.getMem (spOf R0 + BitVec.ofNat 64 d) := fun d hd hr =>
    hf _ fun hx => by unfold ProdSpill at hx; rw [V.frame_toNat hd] at hx; omega
  have kh : ∀ y : Word, y.toNat < env.alloc.top → M'.getMem y = m.getMem y := fun y hy =>
    hf y fun hx => by unfold ProdSpill at hx; omega
  have hpr : EsAt M' (M'.getMem (spOf R0 + 0x110#64)) (prods (ch.take j)) := by
    have hp := h.heap.perm
    have hPm : (⟨(m.getMem (spOf R0 + 0x110#64)).toNat, alignSize 48⟩ : Hole) ∈ live :=
      hp.symm.subset (List.mem_append_left _ (List.mem_append_right _ (by simp [vBuf])))
    obtain ⟨p1, p2, -⟩ := allocAt_block hA hPm
    have hle := le_alignSize 48
    dsimp only at p1 p2
    have hpl : (prods (ch.take j)).length ≤ 3 := by simp only [prods, List.length_map, List.length_take]; omega
    rw [kf 0x110 (by decide) (by decide)]
    exact esAt_keep (by omega) h.products.2.2 fun x _ hx => kh x (by omega)
  have hm' : PRegs R0 r' M' := ⟨q23, q22, q19, q8, by rw [q20, kf 0x1d0 (by decide) (by decide), hcs.c1d0],
    by rw [q25, kf 0x1d8 (by decide) (by decide), hcs.c1d8], q21⟩
  have hx12 : r' .x12 = A + BitVec.ofNat 64 (16 * (k + 1) + 8) := by
    rw [q12, r12, BitVec.add_assoc, ← BitVec.ofNat_add, show 16 * k + 8 + 16 = 16 * (k + 1) + 8 by omega]
  have hiff : regs .x12 + 16#64 = m.getMem (spOf R0 + 0x180#64) ↔ k + 1 = 2 ^ layerStep Ly := by
    rw [← q12, hx12, r180]
    constructor
    · intro he
      have := congrArg BitVec.toNat he
      rw [eA _ (by omega), eA _ (by omega)] at this
      omega
    · intro he; rw [he]
  have hacc : (r' .x5, r' .x28) = Model.limbs (((ch.getD j []).take (k + 1)).foldl (· * ·) 1) := by
    rw [qacc, Model.eMul_eq, hgd, List.take_add_one, List.getElem?_eq_getElem hkl, Option.toList_some,
      List.foldl_append]
    rfl
  have e148 := kf 0x148 (by decide) (by decide)
  have hA' : M'.getMem (M'.getMem (spOf R0 + 0x148#64) + BitVec.ofNat 64 (24 * j) + 8#64) = A := by
    obtain ⟨-, -, -, -, -, -, -, he8, -, -, hlt, -⟩ := child_at hc0 hj
    rw [e148, kh _ (by rw [he8]; omega)]
  refine ⟨fun hne => ?_, fun heq => ?_⟩
  · have hk1' : k + 1 < 2 ^ layerStep Ly := by
      have := mt hiff.2 hne
      omega
    refine hk1 _ _ (pcore_prod hc' hpr hacc ⟨?_, ?_, ?_, ?_⟩ hm' hj hk1') (hcode.trans hcd)
    · rw [hA']; exact hx12
    · rw [hA', kf 0x180 (by decide) (by decide)]; exact r180
    · rw [kf 0x140 (by decide) (by decide)]; exact r140
    · rw [kf 0x138 (by decide) (by decide)]; exact r138
  · have he := hiff.1 heq
    refine hk2 _ _ ⟨hc', hpr, ?_, ⟨?_, ?_⟩, hm', hj⟩ (hcode.trans hcd)
    · rw [hacc, he, ← hcl, hgd, List.take_length]
    · rw [kf 0x140 (by decide) (by decide)]; exact r140
    · rw [kf 0x138 (by decide) (by decide)]; exact r138

set_option maxHeartbeats 400000 in -- the executor over labels 988 to 1012 and the stores' bookkeeping
set_option rv_sym.heap true in
/-- **The loop's step at label 988** (labels 988 to 1012): child `j`'s product stored at `P + 16 j`, then `Prods` at
label 1778 after the third or `Prod (j + 1) 0` at label 1013; the exit at label 986 (no scalars) is dead. -/
theorem prod_next {bL wb : List Hole} {w : List E} {b sh ct : E} {tc : Model.TState} {Ly : Nat} {vs pt : List E}
    {ti : Model.TState} {c : E} {xs : List E} {cl : E} {ch : List (List E)} {t3 : Model.TState} {j : Nat}
    (h : PNext env l t bs live0 R0 m0 τ0 live regs m bL wb w b sh ct tc Ly vs pt ti c xs cl ch t3 j)
    (hk1 : ∀ regs' m', Prod env l t bs live0 R0 m0 τ0 live regs' m' bL wb w b sh ct tc Ly vs pt ti c xs cl ch t3
      (j + 1) 0 → Run p i Q ret top rest m0 2026 regs' m')
    (hk2 : ∀ regs' m', Prods env l t bs live0 R0 m0 τ0 live regs' m' bL wb w b sh ct tc Ly vs pt ti c xs cl ch t3 →
      Run p i Q ret top rest m0 3556 regs' m') :
    Run p i Q ret top rest m0 1976 regs m := by
  intro hcd
  have hp := V.hp
  have hw : WindowsH env top m := V.win.after hcd
  have hlim := V.lim
  have h16 := V.al
  have hs := V.sp_toNat
  have hlay := env.layout
  have hao := env.alloc_ok.2.2.1
  have hst := env.stat_le_stack
  have hj := h.lt
  have hC := h.core
  obtain ⟨τ, ⟨g, hA, -, -⟩, -⟩ := hC.heap.budget
  have hperm := hC.heap.perm
  obtain ⟨m23, m22, m19, m8, m20, m25, m21⟩ := h.masks
  obtain ⟨c140, c138⟩ := h.cursor
  have e110 := V.top_sp (R0 := R0) (c := 0x110) (d := 18446744073709550400) rfl
  have e118 := V.top_sp (R0 := R0) (c := 0x118) (d := 18446744073709550408) rfl
  have e138 := V.top_sp (R0 := R0) (c := 0x138) (d := 18446744073709550440) rfl
  have e140 := V.top_sp (R0 := R0) (c := 0x140) (d := 18446744073709550448) rfl
  have e148 := V.top_sp (R0 := R0) (c := 0x148) (d := 18446744073709550456) rfl
  have e180 := V.top_sp (R0 := R0) (c := 0x180) (d := 18446744073709550512) rfl
  set P := m.getMem (spOf R0 + 0x110#64) with hP
  have hPm : (⟨P.toNat, alignSize 48⟩ : Hole) ∈ live :=
    hperm.symm.subset (List.mem_append_left _ (List.mem_append_right _ (by simp [vBuf])))
  obtain ⟨p1, p2, -⟩ := allocAt_block hA hPm
  have hle := le_alignSize 48
  dsimp only at p1 p2
  have hP8 : P.toNat % 8 = 0 := hC.phdr.2
  have eX : (P + BitVec.ofNat 64 (16 * j)).toNat = P.toNat + 16 * j := toNat_add_ofNat (by omega)
  have eX8 : (P + BitVec.ofNat 64 (16 * j) + 8#64).toNat = P.toNat + 16 * j + 8 := by
    rw [toNat_add_ofNat (by omega), eX]
  have wX : inWindow (P + BitVec.ofNat 64 (16 * j)) 8 = true := hw.heap (by omega) (by rw [eX]; omega)
  have wX8 : inWindow (P + BitVec.ofNat 64 (16 * j) + 8#64) 8 = true := hw.heap (by omega) (by rw [eX8]; omega)
  have aX : (P + BitVec.ofNat 64 (16 * j)).toNat % 8 = 0 := by rw [eX]; omega
  have aX8 : (P + BitVec.ofNat 64 (16 * j) + 8#64).toNat % 8 = 0 := by rw [eX8]; omega
  obtain ⟨hjl0, -, -, -, -, -, hgd0, -⟩ := child_at hC hj
  have hlenc : ch.length = 3 := hC.children.2.2.2.1
  have hlen : (prods (ch.take j)).length = j := by
    simp only [prods, List.length_map, List.length_take, hlenc]; omega
  have hpre : prods (ch.take j) ++ [(ch.getD j []).foldl (· * ·) 1] = prods (ch.take (j + 1)) := by
    rw [List.take_add_one, List.getElem?_eq_getElem hjl0, Option.toList_some, ← hgd0]
    simp only [prods, List.map_append, List.map_cons, List.map_nil]
  have eX8' : P + BitVec.ofNat 64 (16 * j) + 8#64 = P + BitVec.ofNat 64 (16 * j + 8) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hsn : EsAt ((m.setMem (P + BitVec.ofNat 64 (16 * j)) (regs .x5)).setMem (P + BitVec.ofNat 64 (16 * j) + 8#64)
      (regs .x28)) P (prods (ch.take (j + 1))) := by
    have := esAt_snoc (a := P) (by rw [hlen]; omega) h.products ((ch.getD j []).foldl (· * ·) 1)
    rw [hlen, hpre, show (Model.limbs ((ch.getD j []).foldl (· * ·) 1)).1 = regs .x5 from
      (congrArg Prod.fst h.acc).symm, show (Model.limbs ((ch.getD j []).foldl (· * ·) 1)).2 = regs .x28 from
      (congrArg Prod.snd h.acc).symm] at this
    rw [eX8']; exact this
  have hinP : ∀ x : Word, P.toNat ≤ x.toNat → x.toNat < P.toNat + 48 → PW R0 P x := fun x h1 h2 =>
    .inr (.inr (.inr (.inr ⟨⟨P.toNat, alignSize 48⟩, by simp [vBuf], h1, by dsimp only; omega⟩)))
  have hf2 : FrameW (PW R0 P) m ((m.setMem (P + BitVec.ofNat 64 (16 * j)) (regs .x5)).setMem
      (P + BitVec.ofNat 64 (16 * j) + 8#64) (regs .x28)) :=
    ((FrameW.refl _ m).setMem (hinP _ (by rw [eX]; omega) (by rw [eX]; omega))).setMem
      (hinP _ (by rw [eX8]; omega) (by rw [eX8]; omega))
  have kf2 : ∀ d, d < 0x5d0 → ((m.setMem (P + BitVec.ofNat 64 (16 * j)) (regs .x5)).setMem
      (P + BitVec.ofNat 64 (16 * j) + 8#64) (regs .x28)).getMem (spOf R0 + BitVec.ofNat 64 d) =
        m.getMem (spOf R0 + BitVec.ofNat 64 d) := fun d hd => by
    have e := V.frame_toNat (R0 := R0) hd
    rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e, eX8]; omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e, eX]; omega))]
  have hR := And.intro (hC.fr.sp.trans V.sp_eq) (And.intro m23 (And.intro m22 (And.intro m19 (And.intro m8
    (And.intro m20 (And.intro m25 m21))))))
  rv_introT hR
  rv_symTH hp stop [1986]
  refine total_upd .x18 (v := P) ?_ ?_
  · rv_mem; rw [e110]
  refine total_upd .x10 (v := P + BitVec.ofNat 64 (16 * j)) ?_ ?_
  · rv_mem; rw [e110, e138, c138]
  refine total_upd .x11 (v := BitVec.ofNat 64 (j + 1)) ?_ ?_
  · rv_mem; rw [e140, c140, BitVec.ofNat_add]
  rv_symTH hp stop [1992]
  refine total_upd .x9 (v := 3#64) ?_ ?_
  · rv_mem; rw [e118]; exact hC.phdr.1
  rv_symTH hp stop [3556, 2008]
  · have hj2 : j = 2 := by
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
      · exact absurd hc (by decide)
      · exact absurd hc (by decide)
      · rfl
    refine hk2 _ _ (pcore_prods (V.pcore_keep hC hf2 (fun x hx => hx) ?_) ?_ ?_ ?_) ?_
    · rv_mem; exact V.sp_eq.symm
    · rv_mem; rfl
    · rv_mem; rfl
    · rw [kf2 0x110 (by decide)]
      have e3 : ch.take (j + 1) = ch := List.take_of_length_le (by omega)
      rw [e3] at hsn
      exact hsn
    · simp only [MachineState.code_setMem]; exact hcd
  have hj2 : j + 1 < 3 := by
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
    · decide
    · decide
    · exact absurd rfl hc
  have hsh : BitVec.ofNat 64 (j + 1) <<< 4 + BitVec.ofNat 64 (j + 1) <<< 3 = BitVec.ofNat 64 (24 * (j + 1)) := by
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> rfl
  refine total_upd .x11 (v := m.getMem (spOf R0 + 0x148#64) + BitVec.ofNat 64 (24 * (j + 1))) ?_ ?_
  · rv_mem; rw [e148, hsh]
  obtain ⟨hjl, hal, hb, htop, hcl, hce, hgd, eY8, eY16, hCb, hCt, hCp8⟩ := child_at hC hj2
  have wY16 : inWindow (m.getMem (spOf R0 + 0x148#64) + BitVec.ofNat 64 (24 * (j + 1)) + 16#64) 8 = true :=
    hw.heap (by rw [eY16]; omega) (by rw [eY16]; omega)
  have wY8 : inWindow (m.getMem (spOf R0 + 0x148#64) + BitVec.ofNat 64 (24 * (j + 1)) + 8#64) 8 = true :=
    hw.heap (by rw [eY8]; omega) (by rw [eY8]; omega)
  have aY16 : (m.getMem (spOf R0 + 0x148#64) + BitVec.ofNat 64 (24 * (j + 1)) + 16#64).toNat % 8 = 0 := by
    rw [eY16]; omega
  have aY8 : (m.getMem (spOf R0 + 0x148#64) + BitVec.ofNat 64 (24 * (j + 1)) + 8#64).toNat % 8 = 0 := by
    rw [eY8]; omega
  have hob : (⟨(m.getMem (spOf R0 + 0x148#64)).toNat, alignSize (24 * (m.getMem (spOf R0 + 0x70#64)).toNat)⟩ :
      Hole) ∈
      lOwn bL wb m (spOf R0) (m.getMem (spOf R0 + 0x40#64)) pt.length ++
        eBuf (m.getMem (spOf R0 + 0xe0#64)) pt.length ++ chOwn m (spOf R0) :=
    List.mem_append_right _ (List.mem_append_right _ (by
      simp [vBuf, show (m.getMem (spOf R0 + 0x70#64)).toNat ≠ 0 by have := hC.children.2.1; omega]))
  have h70 := hC.children.2.1
  have hle70 := le_alignSize (24 * (m.getMem (spOf R0 + 0x70#64)).toNat)
  have nY : ∀ y : Word, (m.getMem (spOf R0 + 0x148#64)).toNat ≤ y.toNat →
      y.toNat < (m.getMem (spOf R0 + 0x148#64)).toNat + 72 → ¬ PW R0 P y := fun y h1 h2 hw' =>
    V.nw_own hA hperm hob h1 (by dsimp only; omega) (V.pw_lwr' hw' fun e he => he)
  have kY16 := hf2 _ (nY (m.getMem (spOf R0 + 0x148#64) + BitVec.ofNat 64 (24 * (j + 1)) + 16#64)
    (by rw [eY16]; omega) (by rw [eY16]; omega))
  have kY8 := hf2 _ (nY (m.getMem (spOf R0 + 0x148#64) + BitVec.ofNat 64 (24 * (j + 1)) + 8#64)
    (by rw [eY8]; omega) (by rw [eY8]; omega))
  have hn16 : m.getMem (m.getMem (spOf R0 + 0x148#64) + BitVec.ofNat 64 (24 * (j + 1)) + 16#64) =
      BitVec.ofNat 64 (2 ^ layerStep Ly) := by
    have := (hC.children.2.2.2.2 (j + 1) (by omega)).1
    simpa using this
  have hn2 : 2 ^ layerStep Ly = 2 ∨ 2 ^ layerStep Ly = 4 := by unfold layerStep; split <;> simp
  rv_symTH hp stop [2026, 1972]
  · exfalso
    rw [kY16, hn16] at hc
    rcases hn2 with e | e <;> rw [e] at hc <;> exact absurd hc (by decide)
  · rw [kY16, kY8, hn16]
    simp only [e140, e138, e180]
    have hlen1 : (prods (ch.take (j + 1))).length = j + 1 := by
      simp only [prods, List.length_map, List.length_take, hlenc]; omega
    refine hk1 _ _ (pcore_prod (V.pcore_keep hC (((hf2.setMem (a := spOf R0 + 0x140#64) (.inr (.inl rfl))).setMem
      (a := spOf R0 + 0x138#64) (.inr (.inr (.inl rfl)))).setMem (a := spOf R0 + 0x180#64)
        (.inr (.inr (.inr (.inl rfl))))) (fun x hx => hx) ?_) ?_ ?_ ?_ ?_ hj2 (Nat.two_pow_pos _)) ?_
    · rv_mem; exact V.sp_eq.symm
    · simp (disch := decide) only [Vx.fw_ne V]
      rw [kf2 0x110 (by decide)]
      have hPb : (m.getMem (spOf R0 + 0x110#64)).toNat + 48 ≤ env.alloc.top := le_trans (Nat.add_le_add_left hle _) p2
      refine esAt_keep (by rw [hlen1]; omega) hsn fun x h1 h2 => ?_
      rw [hlen1] at h2
      simp (disch := omega) only [Vx.fw_heap V]
    · rw [List.take_zero, List.foldl_nil, Model.limbs_one]
      rv_mem
      rfl
    · dsimp only
      simp (disch := decide) only [Vx.fw_ne V, MachineState.getMem_setMem_eq]
      rw [kf2 0x148 (by decide)]
      simp (disch := omega) only [Vx.fw_heap V]
      rw [kY8]
      refine ⟨?_, ?_, trivial, ?_⟩
      · rv_mem; rfl
      · rcases hn2 with e | e <;> rw [e, BitVec.add_assoc] <;> rfl
      · rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> rfl
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rv_mem <;> rfl
    · simp only [MachineState.code_setMem]; exact hcd

/-- **Parts B14 to B19, the products' loop** (labels 1013 to 1777, with labels 988 to 1012): from `Prod j k` to
`Prods` at label 1778, by induction on the rounds left, `(3 - j) 2 ^ step - k`. -/
theorem prod_loop {bL wb : List Hole} {w : List E} {b sh ct : E} {tc : Model.TState} {Ly : Nat} {vs pt : List E}
    {ti : Model.TState} {c : E} {xs : List E} {cl : E} {ch : List (List E)} {t3 : Model.TState} {j k : Nat}
    (h : Prod env l t bs live0 R0 m0 τ0 live regs m bL wb w b sh ct tc Ly vs pt ti c xs cl ch t3 j k)
    (hk : ∀ regs' m', Prods env l t bs live0 R0 m0 τ0 live regs' m' bL wb w b sh ct tc Ly vs pt ti c xs cl ch t3 →
      Run p i Q ret top rest m0 3556 regs' m') :
    Run p i Q ret top rest m0 2026 regs m := by
  suffices H : ∀ N j k regs m, (3 - j) * 2 ^ layerStep Ly - k ≤ N →
      Prod env l t bs live0 R0 m0 τ0 live regs m bL wb w b sh ct tc Ly vs pt ti c xs cl ch t3 j k →
      Run p i Q ret top rest m0 2026 regs m from H _ j k regs m (Nat.le_refl _) h
  intro N
  induction N with
  | zero =>
    intro j k regs m hN h
    have hj := h.model.2.2.2.1
    have hkn := h.model.2.2.2.2
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;> omega
  | succ N ih =>
    intro j k regs m hN h
    have hj := h.model.2.2.2.1
    have hkn := h.model.2.2.2.2
    refine V.prod_step h (fun regs' m' h' => ih _ _ _ _ ?_ h')
      (fun regs' m' hn => V.prod_next hn (fun r2 m2 h2 => ih _ _ _ _ ?_ h2) hk)
    · rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;> omega
    · rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;> omega

end Vx

/-- info: 'Rv64mc.ProofF.Bus.VerifyBusBalance.Vx.prod_loop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Vx.prod_loop

end Rv64mc.ProofF.Bus.VerifyBusBalance
