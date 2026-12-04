/-
  Rv64mcFaithful.ProofF.Layout.BuildLayout.BPL

  **PL of `build_layout`** (`GPL`, labels 1333 to 1375, 1317 to 1332): column `c`'s placement, by the arm
  `placementRust` takes (its own offset, a Keccak slot over `offsets[4]`, or none), pushed onto the placements
  (`do_reserve` of one where they are full, `FReserve.reserve_call`), to `PL` at `c + 1` or `CW`. The `Err` exits
  (1339, 1353) are contradictions with `pls_some`, the bounds checks (1436, 1442) with the offsets' length.

  ## Main results

  * `gPL`
  * in `BPL`: `Enc`, `SP`, `enc_regs`, `pel_move`, `r6`, `add24`, `segTail`, `segRsv`, `sp_of_pl`, `seg1320`, `SH`,
    `ofs_m8`, `seg1337`, `seg1317`, `pl_regs`, `kshift`, `sl_sp`, `sl_in`, `tag4`, `sp_slot`, `headPL`
-/

import Rv64mcFaithful.ProofF.Layout.BuildLayout.BPL0

namespace Rv64mc.ProofF.Layout.BuildLayout

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier Rv64mc.Model
open Rv64mc.ProofF.Layout.Tables (HeapAt sl getMem_sl_ne)
open Rv64mc.GenF.Verifier.Layout.BuildLayout (Link tmpl)

namespace BPL

variable {V : Ent} {L : Link} {need : Nat}

/-- **A placement in the registers the push stores**: its tag in `s9`, its variables in `s0` and its index in
`s4`. -/
def Enc (r : Reg → Word) : Option PlacementRust → Prop
  | none => r .x25 = 0#64
  | some q => r .x25 = 1#64 ∧ q.variableCount < 2 ^ 64 ∧ r .x8 = BitVec.ofNat 64 q.variableCount ∧ r .x20 = q.index

/-- **Column `c`'s placement `p` computed** (labels 1320 and 1360): the first `c` placements at capacity `cap`
(header at `sp + 0x160`, pointer in `a0`), `p` in the registers (`Enc`), `PL`'s cursors and constants. -/
def SP (V : Ent) (D c cap : Nat) (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  1 ≤ c ∧ c < 158 ∧ ∃ bP ps p, Pl0 V.env V.sp V.R0 V.m0 V.live V.τ V.rows D bP r M g lv ∧
    pls (kapE V.R0 V.m0 V.rows 6) c = some ps ∧ pls (kapE V.R0 V.m0 V.rows 6) (c + 1) = some (ps ++ [p]) ∧
    M.getMem (sl V.sp 0x160) = BitVec.ofNat 64 cap ∧ M.getMem (sl V.sp 0x168) = r .x10 ∧
    BufW 24 PEl M (r .x10) cap ps bP ∧ Enc r p ∧
    r .x23 = BitVec.ofNat 64 (c + 1) ∧ r .x26 = BitVec.ofNat 64 (c - 1) ∧ r .x18 = BitVec.ofNat 64 (24 * (c - 1)) ∧
    r .x9 = BitVec.ofNat 64 (8 * (158 - c)) ∧ r .x27 = r .x21 + BitVec.ofNat 64 (8 * c) ∧
    r .x24 = r .x19 + BitVec.ofNat 64 (16 * c + 8) ∧ r .x14 = 0x41#64 ∧
    r .x15 = 0x18#64 ∧ r .x16 = 0x4e#64 ∧ r .x17 = 0x19#64 ∧ r .x5 = 4#64

/-- `Enc` at registers agreeing on `s0`, `s4`, `s9`. -/
theorem enc_regs {r r' : Reg → Word} {p : Option PlacementRust} (h : Enc r p) (h8 : r' .x8 = r .x8)
    (h20 : r' .x20 = r .x20) (h25 : r' .x25 = r .x25) : Enc r' p := by
  cases p with
  | none => exact h25.trans h
  | some q => exact ⟨h25.trans h.1, h.2.1, h8.trans h.2.2.1, h20.trans h.2.2.2⟩

/-- A placement moved by a word copy. -/
theorem pel_move : ∀ (M M' : MachineState) (p p' : Word) (x : Option PlacementRust) (eb : List Hole), PEl M p x eb →
    Multilinear.ExtendClaims.WK M M' p p' 24 → (∀ y, Rv64mc.ProofF.Layout.InBlocks eb y → M'.getMem y = M.getMem y) →
    PEl M' p' x eb := fun _ _ _ _ _ _ h hw _ => ⟨Multilinear.ExtendClaims.optPl_move h.1 hw, h.2⟩

/-- The registers `r` with `s4 = 6`, as `Post1` reads them. -/
def r6 (r : Reg → Word) : Reg → Word := fun x => if x = .x20 then 6#64 else r x

/-- The push's address: the element after the `c - 1`-th, `t` bytes in. -/
theorem add24 (x : Word) {c t : Nat} (hc : 1 ≤ c) :
    x + BitVec.ofNat 64 (24 * (c - 1)) + BitVec.ofNat 64 (t + 24) = x + BitVec.ofNat 64 (24 * c + t) := by
  have hk : BitVec.ofNat 64 (24 * (c - 1)) + BitVec.ofNat 64 (t + 24) = BitVec.ofNat 64 (24 * c + t) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rw [BitVec.add_assoc, hk]

set_option rv_sym.heap true in
/-- **Labels 1320 to 1332**: the placement stored at the end, the length raised, to `PL` at `c + 1` or `CW`. -/
theorem segTail (hO : Ok V L need) {D c : Nat} (k1 : c + 1 < 158 → From V (V.on PL D (c + 1)) 2666)
    (k2 : c + 1 = 158 → From V (V.on CW D) 2752) :
    ∀ r M g lv, c < pcap (c + 1) → SP V D c (pcap (c + 1)) r M g lv → At V 2640 r M := by
  intro r M g lv hlt ⟨hc1, hc2, bP, ps, p, hPl, hps, hps1, h160, h168, hPb, hE, h23, h26, h18, h9, h27, h24, h14,
    h15, h16, h17, h5⟩
  have hCx := hO.fx.ctx
  have hp := hCx.hp
  have hL := hO.fx.hL
  have hfr := hCx.fr
  have hKl : (kapE V.R0 V.m0 V.rows 6).length = 158 := kap_length_six _ _ _
  have hpl := pls_length (by omega) hps
  obtain ⟨bK, bO, hP0, -, -, h22, -⟩ := id hPl
  obtain ⟨bh, bT, bu, bl, bc, ⟨hB, hF, -⟩, hTl, -⟩ := id hP0
  have h2 := hB.hsp
  have h48 : M.getMem (sl V.sp 0x48) = 6#64 := hF.2.2.2.2.2.1
  have hWs : WindowsH V.env V.sp M := (hO.pre.2.after hB.code).callee (by omega)
  have hin := (post0_blocks hP0).2
  have hacc := fun t (ht : t + 8 ≤ 24 * pcap (c + 1)) => buf_acc hWs hPb hB.heap.1
    (fun b hb => (hin b (List.mem_append_right _ hb)).1) (t := t) ht
  have e24 : r .x10 + BitVec.ofNat 64 (24 * (c - 1)) + 24#64 = r .x10 + BitVec.ofNat 64 (24 * c) :=
    add24 _ (t := 0) hc1
  have e32 : r .x10 + BitVec.ofNat 64 (24 * (c - 1)) + 32#64 = r .x10 + BitVec.ofNat 64 (24 * c + 8) :=
    add24 _ (t := 8) hc1
  have e40 : r .x10 + BitVec.ofNat 64 (24 * (c - 1)) + 40#64 = r .x10 + BitVec.ofNat 64 (24 * c + 16) :=
    add24 _ (t := 16) hc1
  unfold At Frame.At
  have hR := And.intro h2 (And.intro h22 (And.intro h23 (And.intro h26 (And.intro h18 (And.intro h9 h24)))))
  rv_introT hR
  rv_symTH hp stop [2666, 2752] with [hL]
  all_goals simp only [e24, e32, e40]
  all_goals try first
    | exact (hacc _ (by omega)).2.1
    | exact (hacc _ (by omega)).2.2.1 (by omega)
    | exact hWs.noCodeAt_of_code (by simp only [MachineState.code_setMem]) (hacc _ (by omega)).2.1 (by decide)
  all_goals
    generalize hR : Tactic.rf _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ = R
    obtain ⟨hw24, -, -, -, b24, hb24, hl24, hm24⟩ := hacc (24 * c) (by omega)
    obtain ⟨hw32, -, -, -, b32, hb32, hl32, hm32⟩ := hacc (24 * c + 8) (by omega)
    obtain ⟨hw40, -, -, -, b40, hb40, hl40, hm40⟩ := hacc (24 * c + 16) (by omega)
    obtain ⟨-, -, -, -, hw64, -⟩ := id hPb
    have hbt := Frame.blk_heap hCx hB.heap.1 hl24
    have hlim : 2684354560 ≤ V.env.stackLimit.toNat := hfr.2.2.2.2
    have hbm := hm24
    simp only [Hole.Mem, Hole.stop] at hbm
    have hsl : ∀ o, o < 0x240 → (sl V.sp o).toNat = V.sp.toNat + o := fun o ho => Frame.sl_toNat hCx (Λ := lay) ho
    -- a word outside the stored ones reads as before
    have rd0 : ∀ y : Word, y ≠ V.sp + 368#64 → y ≠ r .x10 + BitVec.ofNat 64 (24 * c) →
        y ≠ r .x10 + BitVec.ofNat 64 (24 * c + 8) → y ≠ r .x10 + BitVec.ofNat 64 (24 * c + 16) →
        ((((M.setMem (r .x10 + BitVec.ofNat 64 (24 * c)) (r .x25)).setMem (r .x10 + BitVec.ofNat 64 (24 * c + 8))
          (r .x8)).setMem (r .x10 + BitVec.ofNat 64 (24 * c + 16)) (r .x20)).setMem (V.sp + 368#64)
          (BitVec.ofNat 64 (c + 1))).getMem y = M.getMem y := fun y n0 n1 n2 n3 => by
      rw [MachineState.getMem_setMem_ne n0, MachineState.getMem_setMem_ne n3, MachineState.getMem_setMem_ne n2,
        MachineState.getMem_setMem_ne n1]
    have neT : ∀ y : Word, ∀ t, y.toNat ≠ (r .x10).toNat + t → y ≠ r .x10 + BitVec.ofNat 64 t ∨
        (r .x10 + BitVec.ofNat 64 t).toNat ≠ (r .x10).toNat + t := fun y t h => by
      by_cases e : y = r .x10 + BitVec.ofNat 64 t
      · exact .inr (by rw [← e]; exact h)
      · exact .inl e
    -- a stack slot other than `0x170` reads as before
    have rdS : ∀ o, o < 0x240 → o ≠ 0x170 → ∀ w : Word, M.getMem (sl V.sp o) = w →
        ((((M.setMem (r .x10 + BitVec.ofNat 64 (24 * c)) (r .x25)).setMem (r .x10 + BitVec.ofNat 64 (24 * c + 8))
          (r .x8)).setMem (r .x10 + BitVec.ofNat 64 (24 * c + 16)) (r .x20)).setMem (V.sp + 368#64)
          (BitVec.ofNat 64 (c + 1))).getMem (sl V.sp o) = w := fun o ho hn w h => by
      have e0 := hsl o ho
      have e1 := hsl 0x170 (by decide)
      rw [rd0 _ (fun h => by rw [h] at e0; exact hn (by simp only [sl] at e1; omega))
        (fun h => by rw [h, hw24] at e0; omega) (fun h => by rw [h, hw32] at e0; omega)
        (fun h => by rw [h, hw40] at e0; omega), h]
    have f2 : R .x2 = V.sp := by rw [← hR]; exact Tactic.rf_get_x2 ..
    have f6 : R .x6 = r .x6 := by rw [← hR]; exact Tactic.rf_get_x6 ..
    have f10 : R .x10 = r .x10 := by rw [← hR]; exact Tactic.rf_get_x10 ..
    have f19 : R .x19 = r .x19 := by rw [← hR]; exact Tactic.rf_get_x19 ..
    have f21 : R .x21 = r .x21 := by rw [← hR]; exact Tactic.rf_get_x21 ..
    have f22 : R .x22 = 158#64 := by rw [← hR]; exact Tactic.rf_get_x22 ..
    have f20 : R .x20 = 6#64 := by
      rw [← hR, Tactic.rf_get_x20]
      have e0 := hsl 0x48 (by decide)
      simp only [sl] at e0
      rw [MachineState.getMem_setMem_ne (fun h => by rw [h, hw40] at e0; omega),
        MachineState.getMem_setMem_ne (fun h => by rw [h, hw32] at e0; omega),
        MachineState.getMem_setMem_ne (fun h => by rw [h, hw24] at e0; omega)]
      exact h48
    have f23 : R .x23 = BitVec.ofNat 64 (c + 1 + 1) := by
      rw [← hR, Tactic.rf_get_x23]; exact (BitVec.ofNat_add _ _).symm
    have f26 : R .x26 = BitVec.ofNat 64 (c + 1 - 1) := by
      rw [← hR, Tactic.rf_get_x26, show c + 1 - 1 = c - 1 + 1 by omega]; exact (BitVec.ofNat_add _ _).symm
    have f18 : R .x18 = BitVec.ofNat 64 (24 * (c + 1 - 1)) := by
      rw [← hR, Tactic.rf_get_x18, show 24 * (c + 1 - 1) = 24 * (c - 1) + 24 by omega]
      exact (BitVec.ofNat_add _ _).symm
    have f9 : R .x9 = BitVec.ofNat 64 (8 * (158 - (c + 1))) := by
      rw [← hR, Tactic.rf_get_x9, sub8_ofNat (by omega) (by omega), show 8 * (158 - c) - 8 = 8 * (158 - (c + 1)) by
        omega]
    have f27 : R .x27 = R .x21 + BitVec.ofNat 64 (8 * (c + 1)) := by
      rw [f21, ← hR, Tactic.rf_get_x27, h27, BitVec.add_assoc, show 8 * (c + 1) = 8 * c + 8 by omega]
      exact congrArg _ (BitVec.ofNat_add _ _).symm
    have f24 : R .x24 = R .x19 + BitVec.ofNat 64 (16 * (c + 1) + 8) := by
      rw [f19, ← hR, Tactic.rf_get_x24, BitVec.add_assoc, show 16 * (c + 1) + 8 = 16 * c + 8 + 16 by omega]
      exact congrArg _ (BitVec.ofNat_add _ _).symm
    have f14 : R .x14 = 0x41#64 := by rw [← hR, Tactic.rf_get_x14]; exact h14
    have f15 : R .x15 = 0x18#64 := by rw [← hR, Tactic.rf_get_x15]; exact h15
    have f16 : R .x16 = 0x4e#64 := by rw [← hR, Tactic.rf_get_x16]; exact h16
    have f17 : R .x17 = 0x19#64 := by rw [← hR, Tactic.rf_get_x17]; exact h17
    have f5 : R .x5 = 4#64 := by rw [← hR, Tactic.rf_get_x5]; exact h5
    clear hR
    -- `Post1` through the three stores and the length's
    obtain ⟨bO', hQ, hX⟩ := pl0_split hPl (r0 := R) (by rw [f2, h2]) f21 (by rw [f22, h22]) f20
    have hQ4 := post1_slot hCx (post1_store hCx (post1_store hCx (post1_store hCx hQ (List.mem_append_right _ hb24)
      hm24 (r .x25) f2 rfl rfl rfl) (List.mem_append_right _ hb32) hm32 (r .x8) f2 rfl rfl rfl)
      (List.mem_append_right _ hb40) hm40 (r .x20) f2 rfl rfl rfl) (o := 0x170) (by decide) (by decide) (by decide)
      (BitVec.ofNat 64 (c + 1)) f2 rfl rfl rfl
    obtain ⟨bK', hQ0, -⟩ := id hQ
    obtain ⟨hdj, hin'⟩ := post0_blocks hQ0
    have hd2 : (bO' ++ bP).Pairwise Disj := (List.pairwise_append.1 hdj).2.1
    have hpos : ∀ x ∈ bO', 0 < x.size := fun x hx => (hin' x (by simp [hx])).2
    obtain ⟨xd0, xd8, xO, xe0, xc8, x6, xe8⟩ := hX
    have hA := hB.heap.1
    have hkO : Multilinear.ExtendClaims.BK M ((((M.setMem (r .x10 + BitVec.ofNat 64 (24 * c)) (r .x25)).setMem
        (r .x10 + BitVec.ofNat 64 (24 * c + 8)) (r .x8)).setMem (r .x10 + BitVec.ofNat 64 (24 * c + 16))
        (r .x20)).setMem (V.sp + 368#64) (BitVec.ofNat 64 (c + 1))) bO' := fun y ⟨x, hx, hm⟩ => by
      have hxl := (hin' x (by simp [hx])).1
      have hxn : ∀ b ∈ bP, x ≠ b := fun b hb e => not_mem_of_disj hd2 hpos hx (e ▸ hb)
      have hxh := Frame.blk_heap hCx hA hxl
      have hm' := hm
      simp only [Hole.Mem, Hole.stop] at hm'
      have e1 := hsl 0x170 (by decide)
      simp only [sl] at e1
      exact rd0 y (fun h => by rw [h] at hm'; omega) (store_out hA hl24 hxl (hxn _ hb24) hm24 hm)
        (store_out hA hl32 hxl (hxn _ hb32) hm32 hm) (store_out hA hl40 hxl (hxn _ hb40) hm40 hm)
    have hPl' := pl0_join hQ4 (r := R) ⟨rdS _ (by decide) (by decide) _ xd0, rdS _ (by decide) (by decide) _ xd8,
      by rw [f19]; exact bufW_keep oEl_keep xO hkO, rdS _ (by decide) (by decide) _ xe0,
      rdS _ (by decide) (by decide) _ xc8, f6.trans x6, rdS _ (by decide) (by decide) _ xe8⟩ rfl rfl rfl
    -- the placement pushed
    have hplus : ∀ t, r .x10 + BitVec.ofNat 64 (24 * c) + BitVec.ofNat 64 t = r .x10 + BitVec.ofNat 64 (24 * c + t) :=
      fun t => by rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have hPb' := bufW_push hPb (by omega) (x := p) (M' := (((M.setMem (r .x10 + BitVec.ofNat 64 (24 * c))
        (r .x25)).setMem (r .x10 + BitVec.ofNat 64 (24 * c + 8)) (r .x8)).setMem
        (r .x10 + BitVec.ofNat 64 (24 * c + 16)) (r .x20)).setMem (V.sp + 368#64) (BitVec.ofNat 64 (c + 1)))
      (fun j hj eb he => by
        have ej := (hacc (24 * j) (by omega)).1
        obtain ⟨ej16, -, -, -, bj, -, hlj, hmj⟩ := hacc (24 * j + 16) (by omega)
        have hbj := Frame.blk_heap hCx hA hlj
        simp only [Hole.Mem, Hole.stop] at hmj
        refine pEl_keep _ _ _ _ _ he (by omega) (fun y h1 h2 => ?_) (fun y ⟨b, hb, _⟩ => by
          rw [he.2] at hb; simp at hb)
        have e1 := hsl 0x170 (by decide)
        simp only [sl] at e1
        rw [ej] at h1 h2
        exact rd0 y (fun h => by rw [h] at h2; omega) (fun h => by rw [h, hw24] at h2; omega)
          (fun h => by rw [h, hw32] at h2; omega) (fun h => by rw [h, hw40] at h2; omega))
      (by
        rw [hpl]
        have e1 := hsl 0x170 (by decide)
        simp only [sl] at e1
        have n12 : r .x10 + BitVec.ofNat 64 (24 * c) ≠ r .x10 + BitVec.ofNat 64 (24 * c + 8) := fun h => by
          have := congrArg BitVec.toNat h; rw [hw24, hw32] at this; omega
        have n13 : r .x10 + BitVec.ofNat 64 (24 * c) ≠ r .x10 + BitVec.ofNat 64 (24 * c + 16) := fun h => by
          have := congrArg BitVec.toNat h; rw [hw24, hw40] at this; omega
        have n23 : r .x10 + BitVec.ofNat 64 (24 * c + 8) ≠ r .x10 + BitVec.ofNat 64 (24 * c + 16) := fun h => by
          have := congrArg BitVec.toNat h; rw [hw32, hw40] at this; omega
        have nS : ∀ t, t ≤ 16 → r .x10 + BitVec.ofNat 64 (24 * c + t) ≠ V.sp + 368#64 := fun t ht h => by
          have := (hacc (24 * c + t) (by omega)).1
          rw [h] at this; omega
        have nS0 : r .x10 + BitVec.ofNat 64 (24 * c) ≠ V.sp + 368#64 := fun h => by
          have := hw24; rw [h] at this; omega
        refine ⟨?_, rfl⟩
        rcases p with _ | q
        · show MachineState.getMem _ (r .x10 + BitVec.ofNat 64 (24 * c) + BitVec.ofNat 64 0) = BitVec.ofNat 64 0
          rw [BitVec.add_zero, MachineState.getMem_setMem_ne nS0, MachineState.getMem_setMem_ne n13,
            MachineState.getMem_setMem_ne n12, MachineState.getMem_setMem_eq]
          exact hE
        · obtain ⟨t1, t2, t3, t4⟩ := hE
          refine ⟨?_, t2, ?_, ?_⟩
          · show MachineState.getMem _ (r .x10 + BitVec.ofNat 64 (24 * c) + BitVec.ofNat 64 0) = BitVec.ofNat 64 1
            rw [BitVec.add_zero, MachineState.getMem_setMem_ne nS0, MachineState.getMem_setMem_ne n13,
              MachineState.getMem_setMem_ne n12, MachineState.getMem_setMem_eq]
            exact t1
          · show MachineState.getMem _ (r .x10 + BitVec.ofNat 64 (24 * c) + BitVec.ofNat 64 8) = _
            rw [hplus, MachineState.getMem_setMem_ne (nS 8 (by decide)), MachineState.getMem_setMem_ne n23,
              MachineState.getMem_setMem_eq]
            exact t3
          · show MachineState.getMem _ (r .x10 + BitVec.ofNat 64 (24 * c) + BitVec.ofNat 64 16) = _
            rw [hplus, MachineState.getMem_setMem_ne (nS 16 (by decide)), MachineState.getMem_setMem_eq]
            exact t4)
    have m170 : ((((M.setMem (r .x10 + BitVec.ofNat 64 (24 * c)) (r .x25)).setMem
        (r .x10 + BitVec.ofNat 64 (24 * c + 8)) (r .x8)).setMem (r .x10 + BitVec.ofNat 64 (24 * c + 16))
        (r .x20)).setMem (V.sp + 368#64) (BitVec.ofNat 64 (c + 1))).getMem (sl V.sp 0x170) =
        BitVec.ofNat 64 (c + 1) := MachineState.getMem_setMem_eq ..
  · -- the last column: to `CW`
    have e : c = 157 := by
      rw [sub8_ofNat (by omega) (by omega)] at hc
      have := ofNat_eq_zero (by omega) hc; omega
    subst e
    exact k2 rfl R _ g lv ⟨bP, ps ++ [p], hPl', hps1, rdS _ (by decide) (by decide) _ h160,
      by rw [rdS _ (by decide) (by decide) _ h168]; exact hPb', f23⟩
  · -- to `PL` at `c + 1`
    have e : c + 1 < 158 := by
      by_contra hn
      obtain rfl : c = 157 := by omega
      exact hc (by rw [sub8_ofNat (by omega) (by omega)])
    exact k1 e R _ g lv ⟨by omega, e, bP, ps ++ [p], hPl', hps1, rdS _ (by decide) (by decide) _ h160,
      by rw [f10]; exact rdS _ (by decide) (by decide) _ h168, m170, by rw [f10]; exact hPb', f23, f26, f18, f9,
      f27, f24, f14, f15, f16, f17, f5, f20⟩

set_option rv_sym.heap true in
/-- **Labels 1360 to 1372**: the placements full, `do_reserve` of one (`FReserve.reserve_call`), then the push
(`segTail`) at the bound raised by `cPL c`. -/
theorem segRsv (hO : Ok V L need) {D c : Nat} (hS : Stops V (D + cPL c))
    (k1 : c + 1 < 158 → From V (V.on PL (D + cPL c) (c + 1)) 2666)
    (k2 : c + 1 = 158 → From V (V.on CW (D + cPL c)) 2752) :
    ∀ r M g lv, c = pcap c → r .x11 = BitVec.ofNat 64 c → SP V D c (pcap c) r M g lv → At V 2720 r M := by
  intro r M g lv heq h11 ⟨hc1, hc2, bP, ps, p, hPl, hps, hps1, h160, h168, hPb, hE, h23, h26, h18, h9, h27, h24, h14,
    h15, h16, h17, h5⟩
  have hCx := hO.fx.ctx
  have hp := hCx.hp
  have hL := hO.fx.hL
  have hfr := hCx.fr
  have hpl := pls_length (by rw [kap_length_six]; omega) hps
  obtain ⟨-, -, -, -, -, h22, -⟩ := id hPl
  obtain ⟨bO, hQ, hX⟩ := pl0_split hPl (r0 := r6 r) rfl rfl rfl rfl
  obtain ⟨bK, hQ0, hK, -, -⟩ := id hQ
  obtain ⟨bh, bT, bu, bl, bc, ⟨hB, hF, -⟩, hTl, -⟩ := id hQ0
  have h2 : r .x2 = V.sp := hB.hsp
  have hx6 : M.getMem (sl V.sp 0x18) = V.R0 .x10 := hB.km.2.1
  have hlen := pcap_succ c hc2
  have hroom : ¬ 1 ≤ pcap c - ps.length := by omega
  have hcost : rsvC 24 (pcap c) ps.length 1 = cPL c := by
    unfold rsvC cPL
    rw [ite_eq_right_of_eq_false _ _ (eq_false hroom), ite_eq_left_of_eq_true _ _ (eq_true heq), hpl]
  obtain ⟨erc, -⟩ := FReserve.rsv_eq (sz := 24) hroom
  have hnc : pcap (c + 1) = rsvCap (pcap c) ps.length 1 := by
    rw [erc, hlen.2, ite_eq_left_of_eq_true _ _ (eq_true heq), hpl]
  obtain ⟨nR, hRC, hnR⟩ := hO.callees.reserve
  have hold := pel_blocks hPb
  rw [← hcost] at hS k1 k2
  unfold At Frame.At
  have hR := And.intro h2 (And.intro h22 (And.intro h23 (And.intro h26 (And.intro h18 (And.intro h9
    (And.intro h24 h11))))))
  rv_introT hR
  rv_symTH hp stop [2729] with [hL]
  refine FReserve.reserve_call (El := PEl) (sz := 24) (Bo := bh ++ (bT ++ bu ++ bl ++ bc ++ bK) ++ bO) hCx hRC
    (by show 0x240 + nR ≤ need; omega) pel_move (by decide) (by decide) (n := 1) hroom (by decide) (by decide) hS
    (Frame.base_perm { hB with hsp := Tactic.rf_get_x2 .. } (by rw [← hold]; simp)) hPb
    (fun b hb => .inr (by rw [← hold]; exact hb)) (by rw [hold]; unfold Alloc.Hyps.oldBlocks; split <;> simp)
    (pc := 2729) (by body_at) (callee_site hL.doReserveAndHandleGlobal hL.s53 (Tactic.rf_get_x1 ..))
    (o := 0x160) (by decide) (by decide) (by decide) h160 h168 (Tactic.rf_get_x10 ..)
    (by rw [hpl]; exact Tactic.rf_get_x11 ..) (Tactic.rf_get_x12 ..) (Tactic.rf_get_x13 ..) ?_
  intro r' M' g' lv' q hB' hc' hq' ⟨E', _, hbsE, hV'⟩ habi hK'
  have eE : E' = [] := by
    have := hbsE; rw [hold] at this
    exact List.append_cancel_left (this.symm.trans (List.append_nil _).symm)
  subst eE
  obtain ⟨a2, a8, a9, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27⟩ := habi
  simp only [Tactic.rf_get_x8, Tactic.rf_get_x9, Tactic.rf_get_x18, Tactic.rf_get_x19, Tactic.rf_get_x20,
    Tactic.rf_get_x21, Tactic.rf_get_x22, Tactic.rf_get_x23, Tactic.rf_get_x24, Tactic.rf_get_x25, Tactic.rf_get_x26,
    Tactic.rf_get_x27] at a8 a9 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27
  obtain ⟨g'', hP3⟩ := post1_rsv hCx hQ (Bo := bh ++ (bT ++ bu ++ bl ++ bc ++ bK)) (r' := r6 r')
    (Bt' := bO ++ [⟨q.toNat, alignSize (24 * rsvCap (pcap c) ps.length 1)⟩])
    (Frame.base_perm hB (by simp)) (Frame.base_perm { hB' with hsp := a2 } (by simp))
    ⟨hK'.1, fun x hx => hK'.2 x (List.mem_append_left _ hx)⟩ (fun o ho => .inl (by
      simp only [p0slots, List.mem_cons, List.not_mem_nil, or_false] at ho; omega)) rfl a21 (a22.trans h22.symm)
  obtain ⟨xd0, xd8, xO, xe0, xc8, -, xe8⟩ := hX
  have kS : ∀ o, o < 0x240 → (o < 0x160 ∨ 0x170 ≤ o) → ∀ w : Word, M.getMem (sl V.sp o) = w →
      M'.getMem (sl V.sp o) = w := fun o ho hn w h => (hK'.1 o ho hn).trans h
  have hkO : Multilinear.ExtendClaims.BK M M' bO := fun y ⟨x, hx, hm⟩ => hK'.2 x (by simp [hx]) y hm
  unfold Frame.At
  have hR3 := And.intro a2 (And.intro a8 (And.intro a9 (And.intro a18 (And.intro a20 (And.intro a23
    (And.intro a24 (And.intro a25 (And.intro a26 a27))))))))
  rv_introT hR3
  rv_symTH hp stop [2640] with [hL]
  generalize hR2 : Tactic.rf _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ = R2
  have g2 : R2 .x2 = V.sp := by rw [← hR2]; exact Tactic.rf_get_x2 ..
  have g6 : R2 .x6 = V.R0 .x10 := by rw [← hR2, Tactic.rf_get_x6]; exact kS _ (by decide) (by decide) _ hx6
  have g10 : R2 .x10 = q := by rw [← hR2, Tactic.rf_get_x10]; exact hq'
  have g19 : R2 .x19 = r .x19 := by rw [← hR2, Tactic.rf_get_x19]; exact a19
  have g21 : R2 .x21 = r' .x21 := by rw [← hR2]; exact Tactic.rf_get_x21 ..
  have g22 : R2 .x22 = r' .x22 := by rw [← hR2]; exact Tactic.rf_get_x22 ..
  have hP4 := post1_regs hP3 (r' := r6 R2) g2 rfl g21 g22
  have hPl' := pl0_join hP4 (r := R2) ⟨kS _ (by decide) (by decide) _ xd0, kS _ (by decide) (by decide) _ xd8,
    by rw [g19]; exact bufW_keep oEl_keep xO hkO, kS _ (by decide) (by decide) _ xe0,
    kS _ (by decide) (by decide) _ xc8, g6, kS _ (by decide) (by decide) _ xe8⟩ rfl rfl rfl
  refine segTail hO k1 k2 R2 M' g'' lv' (by rw [hnc, erc]; omega) ⟨hc1, hc2, _, ps, p, hPl', hps, hps1,
    by rw [hnc]; exact hc', by rw [g10]; exact hq', by rw [g10, hnc]; exact hV', enc_regs hE ?_ ?_ ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [← hR2]
  · exact Tactic.rf_get_x8 ..
  · exact Tactic.rf_get_x20 ..
  · exact Tactic.rf_get_x25 ..
  · exact Tactic.rf_get_x23 ..
  · exact Tactic.rf_get_x26 ..
  · exact Tactic.rf_get_x18 ..
  · exact Tactic.rf_get_x9 ..
  · rw [Tactic.rf_get_x27, Tactic.rf_get_x21, a21]; exact h27
  · rw [Tactic.rf_get_x24, Tactic.rf_get_x19, a19]
  · exact Tactic.rf_get_x14 ..
  · exact Tactic.rf_get_x15 ..
  · exact Tactic.rf_get_x16 ..
  · exact Tactic.rf_get_x17 ..
  · exact Tactic.rf_get_x5 ..

/-- **The push from `PL`**: at registers keeping `PL`'s, column `c`'s placement `p` in them, to `SP`. -/
theorem sp_of_pl {D c : Nat} {r R : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    {p : Option PlacementRust} (h : PL V.env V.sp V.R0 V.m0 V.live V.τ V.rows D c r M g lv)
    (hp : ∀ ps, pls (kapE V.R0 V.m0 V.rows 6) c = some ps →
      pls (kapE V.R0 V.m0 V.rows 6) (c + 1) = some (ps ++ [p])) (hE : Enc R p)
    (h2 : R .x2 = r .x2) (h6 : R .x6 = r .x6) (h10 : R .x10 = r .x10) (h19 : R .x19 = r .x19)
    (h21 : R .x21 = r .x21) (h22 : R .x22 = r .x22) (h23 : R .x23 = r .x23) (h26 : R .x26 = r .x26)
    (h18 : R .x18 = r .x18) (h9 : R .x9 = r .x9) (h27 : R .x27 = r .x27) (h24 : R .x24 = r .x24)
    (h14 : R .x14 = r .x14) (h15 : R .x15 = r .x15) (h16 : R .x16 = r .x16) (h17 : R .x17 = r .x17)
    (h5 : R .x5 = r .x5) : SP V D c (pcap c) R M g lv := by
  obtain ⟨hc1, hc2, bP, ps, hPl, hps, h160, h168, -, hPb, e23, e26, e18, e9, e27, e24, e14, e15, e16, e17, e5, -⟩ := h
  exact ⟨hc1, hc2, bP, ps, p, pl0_regs hPl h2 h6 h19 h21 h22, hps, hp ps hps, h160, by rw [h10]; exact h168,
    by rw [h10]; exact hPb, hE, h23.trans e23, h26.trans e26, h18.trans e18, h9.trans e9,
    by rw [h27, h21]; exact e27, by rw [h24, h19]; exact e24, h14.trans e14, h15.trans e15, h16.trans e16,
    h17.trans e17, h5.trans e5⟩

/-- **Label 1320 with room**: no `reserve`, the push at the same bound. -/
theorem seg1320 (hO : Ok V L need) {D c : Nat} (k1 : c + 1 < 158 → From V (V.on PL (D + cPL c) (c + 1)) 2666)
    (k2 : c + 1 = 158 → From V (V.on CW (D + cPL c)) 2752) :
    ∀ r M g lv, c ≠ pcap c → SP V D c (pcap c) r M g lv → At V 2640 r M := by
  intro r M g lv hne hS
  have hc2 := hS.2.1
  have e0 : cPL c = 0 := by unfold cPL; rw [ite_eq_right_of_eq_false _ _ (eq_false hne)]
  have hlen := pcap_succ c hc2
  have hpc : pcap (c + 1) = pcap c := by rw [hlen.2, ite_eq_right_of_eq_false _ _ (eq_false hne)]
  rw [e0, Nat.add_zero] at k1 k2
  exact segTail hO k1 k2 r M g lv (by rw [hpc]; omega) (by rw [hpc]; exact hS)

/-- **A column at label 1337 or 1317**: `PL`, its kappa read into `s0`, `a1 = c`. -/
def SH (V : Ent) (D c : Nat) (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  PL V.env V.sp V.R0 V.m0 V.live V.τ V.rows D c r M g lv ∧ r .x8 = M.getMem (r .x21 + BitVec.ofNat 64 (8 * c)) ∧
    r .x11 = BitVec.ofNat 64 c

/-- `s8` back to the column's offset's tag. -/
theorem ofs_m8 (x : Word) (c : Nat) (hc : c < 158) :
    x + BitVec.ofNat 64 (16 * c + 8) + 18446744073709551608#64 = x + BitVec.ofNat 64 (16 * c) := by
  have hk : BitVec.ofNat 64 (16 * c + 8) + 18446744073709551608#64 = BitVec.ofNat 64 (16 * c) := by
    rw [sub8_ofNat (by omega) (by omega)]; rfl
  rw [BitVec.add_assoc, hk]

set_option rv_sym.heap true in
/-- **Labels 1337 to 1344**: a column with a block of its own, its offset read (`Err` at 1339 and the bounds check
at 1436 contradictions), to the push (1320) or the `reserve` (1360). -/
theorem seg1337 (hO : Ok V L need) {D c : Nat} (hS : Stops V (D + cPL c))
    (k1 : c + 1 < 158 → From V (V.on PL (D + cPL c) (c + 1)) 2666)
    (k2 : c + 1 = 158 → From V (V.on CW (D + cPL c)) 2752) :
    ∀ r M g lv, qkeccakSlotRust c = none → isOutputLaneRust c = false → SH V D c r M g lv → At V 2674 r M := by
  intro r M g lv hq ho ⟨hPL, h8, h11⟩
  obtain ⟨hc1, hc2, bP, ps, hPl, hps, h160, h168, h170, hPb, h23, h26, h18, h9, h27, h24, h14, h15, h16, h17,
    h5, h20⟩ := id hPL
  have hCx := hO.fx.ctx
  have hp := hCx.hp
  have hL := hO.fx.hL
  have hfr := hCx.fr
  obtain ⟨bK, bO, hP0, hd0, hK, h22, hd8, hOf, he0, hc8, h6, he8⟩ := id hPl
  obtain ⟨bh, bT, bu, bl, bc, ⟨hB, hF, -⟩, hTl, -⟩ := id hP0
  have h2 := hB.hsp
  have hWs : WindowsH V.env V.sp M := (hO.pre.2.after hB.code).callee (by omega)
  have hKl : (kapE V.R0 V.m0 V.rows 6).length = 158 := kap_length_six _ _ _
  obtain ⟨v, hv, hps1⟩ := pl_own hKl hc2 (pls_some hF.1) hps hq ho
  obtain ⟨hcl, hve⟩ := List.getElem?_eq_some_iff.1 hv
  obtain ⟨eb, hel, -⟩ := bufW_get hOf hcl
  rw [hve] at hel
  obtain ⟨-, htag, hval⟩ := hel
  have hin := (post0_blocks hP0).2
  have hacc := fun t (ht : t + 8 ≤ 16 * 158) => buf_acc hWs hOf hB.heap.1
    (fun b hb => (hin b (List.mem_append_left _ (List.mem_append_right _ hb))).1) (t := t) ht
  have e8 : r .x19 + BitVec.ofNat 64 (16 * c) + 8#64 = r .x19 + BitVec.ofNat 64 (16 * c + 8) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [e8] at hval
  have em8 := ofs_m8 (r .x19) c hc2
  unfold At Frame.At
  have hR := And.intro h2 (And.intro h22 (And.intro h23 (And.intro h26 (And.intro h18 (And.intro h9
    (And.intro h24 (And.intro h27 (And.intro h14 (And.intro h15 (And.intro h16 (And.intro h17 (And.intro h5
    h11))))))))))))
  rv_introT hR
  rv_symTH hp stop [2640, 2720, 2774, 2872] with [hL]
  all_goals try rw [em8]
  all_goals try rw [em8] at hc
  all_goals try first
    | exact (hacc _ (by omega)).2.1
    | exact (hacc _ (by omega)).2.2.1 (by omega)
  · exact absurd (ofNat_le_ofNat (by decide) (by omega) hc) (by omega)
  · rw [htag] at hc; exact absurd hc (by decide)
  all_goals
    obtain ⟨-, -, -, hcap64, -⟩ := id hPb
    have e160 : M.getMem (V.sp + 352#64) = BitVec.ofNat 64 (pcap c) := h160
    rw [e160] at hc
    obtain ⟨_, ⟨hk64, hkv, -⟩, -⟩ := bufW_get hK (k := c) (by rw [hKl]; omega)
    have hg : (kapE V.R0 V.m0 V.rows 6).getD c 0 = (kapE V.R0 V.m0 V.rows 6)[c]'(by rw [hKl]; omega) :=
      List.getD_eq_getElem ..
    generalize hR : Tactic.rf _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ = R
    have hE : Enc R (some ⟨(kapE V.R0 V.m0 V.rows 6).getD c 0, v⟩) := by
      refine ⟨?_, by rw [hg]; exact hk64, ?_, ?_⟩ <;> rw [← hR]
      · exact Tactic.rf_get_x25 ..
      · rw [Tactic.rf_get_x8, h8, hg]; exact hkv
      · rw [Tactic.rf_get_x20]; exact hval
    have f11 : R .x11 = BitVec.ofNat 64 c := by rw [← hR]; exact Tactic.rf_get_x11 ..
    have hSP : SP V D c (pcap c) R M g lv := by
      refine sp_of_pl hPL (fun ps' h => by rw [hps] at h; obtain rfl := Option.some.inj h; exact hps1) hE
        ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> rw [← hR] <;>
        simp only [Tactic.rf_get_x2, Tactic.rf_get_x5, Tactic.rf_get_x6, Tactic.rf_get_x9, Tactic.rf_get_x10,
          Tactic.rf_get_x14, Tactic.rf_get_x15, Tactic.rf_get_x16, Tactic.rf_get_x17, Tactic.rf_get_x18,
          Tactic.rf_get_x19, Tactic.rf_get_x21, Tactic.rf_get_x22, Tactic.rf_get_x23, Tactic.rf_get_x24,
          Tactic.rf_get_x26, Tactic.rf_get_x27] <;>
        exact (‹_ = _› : _).symm
    clear hR
  · exact seg1320 hO k1 k2 R M g lv (fun h => hc (congrArg _ h)) hSP
  · have heq : c = pcap c := by
      have := congrArg BitVec.toNat hc
      simp only [BitVec.toNat_ofNat] at this
      rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hcap64] at this
    exact segRsv hO hS k1 k2 R M g lv heq f11 hSP

set_option rv_sym.heap true in
/-- **Labels 1317 to 1319**: an output lane, no placement, to the push (1320) or the `reserve` (1360). -/
theorem seg1317 (hO : Ok V L need) {D c : Nat} (hS : Stops V (D + cPL c))
    (k1 : c + 1 < 158 → From V (V.on PL (D + cPL c) (c + 1)) 2666)
    (k2 : c + 1 = 158 → From V (V.on CW (D + cPL c)) 2752) :
    ∀ r M g lv, qkeccakSlotRust c = none → isOutputLaneRust c = true → SH V D c r M g lv → At V 2634 r M := by
  intro r M g lv hq ho ⟨hPL, _, h11⟩
  obtain ⟨hc1, hc2, bP, ps, hPl, hps, h160, h168, h170, hPb, h23, h26, h18, h9, h27, h24, h14, h15, h16, h17,
    h5, h20⟩ := id hPL
  have hCx := hO.fx.ctx
  have hp := hCx.hp
  have hL := hO.fx.hL
  obtain ⟨bK, bO, hP0, hd0, hK, h22, hd8, hOf, he0, hc8, h6, he8⟩ := id hPl
  obtain ⟨bh, bT, bu, bl, bc, ⟨hB, hF, -⟩, hTl, -⟩ := id hP0
  have h2 := hB.hsp
  have hfr := hCx.fr
  have hWs : WindowsH V.env V.sp M := (hO.pre.2.after hB.code).callee (by omega)
  have hKl : (kapE V.R0 V.m0 V.rows 6).length = 158 := kap_length_six _ _ _
  have hps1 := pl_none hKl hc2 (pls_some hF.1) hps hq ho
  obtain ⟨-, -, -, hcap64, -⟩ := id hPb
  have e160 : M.getMem (V.sp + 352#64) = BitVec.ofNat 64 (pcap c) := h160
  unfold At Frame.At
  have hR := And.intro h2 (And.intro h22 (And.intro h23 (And.intro h26 (And.intro h18 (And.intro h9
    (And.intro h24 (And.intro h27 (And.intro h14 (And.intro h15 (And.intro h16 (And.intro h17 (And.intro h5
    h11))))))))))))
  rv_introT hR
  rv_symTH hp stop [2640, 2720] with [hL]
  all_goals
    rw [e160] at hc
    generalize hR : Tactic.rf _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ = R
    have hE : Enc R none := by rw [← hR]; exact Tactic.rf_get_x25 ..
    have f11 : R .x11 = BitVec.ofNat 64 c := by rw [← hR]; exact Tactic.rf_get_x11 ..
    have hSP : SP V D c (pcap c) R M g lv := by
      refine sp_of_pl hPL (fun ps' h => by rw [hps] at h; obtain rfl := Option.some.inj h; exact hps1) hE
        ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> rw [← hR] <;>
        simp only [Tactic.rf_get_x2, Tactic.rf_get_x5, Tactic.rf_get_x6, Tactic.rf_get_x9, Tactic.rf_get_x10,
          Tactic.rf_get_x14, Tactic.rf_get_x15, Tactic.rf_get_x16, Tactic.rf_get_x17, Tactic.rf_get_x18,
          Tactic.rf_get_x19, Tactic.rf_get_x21, Tactic.rf_get_x22, Tactic.rf_get_x23, Tactic.rf_get_x24,
          Tactic.rf_get_x26, Tactic.rf_get_x27] <;>
        exact (‹_ = _› : _).symm
    clear hR
  · have heq : c = pcap c := by
      have := congrArg BitVec.toNat hc
      simp only [BitVec.toNat_ofNat] at this
      rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hcap64] at this
    exact segRsv hO hS k1 k2 R M g lv heq f11 hSP
  · exact seg1320 hO k1 k2 R M g lv (fun h => hc (congrArg _ h)) hSP

/-- **`PL` at new registers** agreeing on the ones it reads. -/
theorem pl_regs {D c : Nat} {r R : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (h : PL V.env V.sp V.R0 V.m0 V.live V.τ V.rows D c r M g lv)
    (h2 : R .x2 = r .x2) (h6 : R .x6 = r .x6) (h10 : R .x10 = r .x10) (h19 : R .x19 = r .x19)
    (h21 : R .x21 = r .x21) (h22 : R .x22 = r .x22) (h23 : R .x23 = r .x23) (h26 : R .x26 = r .x26)
    (h18 : R .x18 = r .x18) (h9 : R .x9 = r .x9) (h27 : R .x27 = r .x27) (h24 : R .x24 = r .x24)
    (h14 : R .x14 = r .x14) (h15 : R .x15 = r .x15) (h16 : R .x16 = r .x16) (h17 : R .x17 = r .x17)
    (h5 : R .x5 = r .x5) (h20 : R .x20 = r .x20) : PL V.env V.sp V.R0 V.m0 V.live V.τ V.rows D c R M g lv := by
  obtain ⟨hc1, hc2, bP, ps, hPl, hps, h160, h168, h170, hPb, e23, e26, e18, e9, e27, e24, e14, e15, e16, e17, e5,
    e20⟩ := h
  exact ⟨hc1, hc2, bP, ps, pl0_regs hPl h2 h6 h19 h21 h22, hps, h160, by rw [h10]; exact h168, h170,
    by rw [h10]; exact hPb, h23.trans e23, h26.trans e26, h18.trans e18, h9.trans e9,
    by rw [h27, h21]; exact e27, by rw [h24, h19]; exact e24, h14.trans e14, h15.trans e15, h16.trans e16,
    h17.trans e17, h5.trans e5, h20.trans e20⟩

/-- The shift the code takes, `kappa & 63`. -/
theorem kshift (k : Nat) : (BitVec.ofNat 64 k &&& 63#64).toNat = k % 64 := by
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    show (63 % 2 ^ 64 : Nat) = 2 ^ 6 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod,
    Nat.mod_mod_of_dvd _ (by decide : 2 ^ 6 ∣ 2 ^ 64)]
  rfl

/-- The spare slot from `s7`: `c - 16`. -/
theorem sl_sp {c : Nat} (hc : c < 158) (h : 66 ≤ c) :
    BitVec.ofNat 64 (c + 1) + 18446744073709551599#64 = BitVec.ofNat 64 (c - 16) := by
  apply BitVec.eq_of_toNat_eq
  rw [bv_c1 hc (by decide), BitVec.toNat_ofNat,
    show c + 1 + 18446744073709551599 = (c - 16) + 2 ^ 64 by omega, Nat.add_mod_right]

/-- The input slot from `s10`: `c - 81`. -/
theorem sl_in {c : Nat} (hc : c < 158) (h : 81 ≤ c) :
    BitVec.ofNat 64 (c - 1) + 18446744073709551536#64 = BitVec.ofNat 64 (c - 81) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : c - 1 < 2 ^ 64), Nat.mod_eq_of_lt (by decide : 18446744073709551536 < 2 ^ 64),
    show c - 1 + 18446744073709551536 = (c - 81) + 2 ^ 64 by omega, Nat.add_mod_right]

/-- **`offsets[4]`'s tag** where column `c` is a Keccak slot. -/
theorem tag4 {D c s : Nat} {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (h : PL V.env V.sp V.R0 V.m0 V.live V.τ V.rows D c r M g lv) (hq : qkeccakSlotRust c = some s) :
    M.getMem (r .x19 + 64#64) = 1#64 := by
  obtain ⟨-, hc2, bP, ps, hPl, hps, -⟩ := h
  obtain ⟨bK, bO, hP0, hd0, hK, h22, hd8, hOf, -⟩ := hPl
  obtain ⟨-, -, -, -, -, ⟨-, hF, -⟩, -⟩ := hP0
  obtain ⟨v, hv, -⟩ := pl_slot (kap_length_six _ _ _) hc2 (pls_some hF.1) hps hq
  obtain ⟨hcl, hve⟩ := List.getElem?_eq_some_iff.1 hv
  obtain ⟨eb, hel, -⟩ := bufW_get hOf hcl
  rw [hve] at hel
  exact hel.2.1

/-- **The push from a Keccak slot `s`**: `offsets[4]` plus `s` shifted by the kappa, to `SP`. -/
theorem sp_slot {D c s : Nat} {r R : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (h : PL V.env V.sp V.R0 V.m0 V.live V.τ V.rows D c r M g lv) (hq : qkeccakSlotRust c = some s)
    (e25 : R .x25 = 1#64) (e8 : R .x8 = M.getMem (r .x21 + BitVec.ofNat 64 (8 * c)))
    (e20 : R .x20 = M.getMem (r .x19 + 72#64) +
      BitVec.ofNat 64 s <<< (M.getMem (r .x21 + BitVec.ofNat 64 (8 * c)) &&& 63#64).toNat)
    (h2 : R .x2 = r .x2) (h6 : R .x6 = r .x6) (h10 : R .x10 = r .x10) (h19 : R .x19 = r .x19)
    (h21 : R .x21 = r .x21) (h22 : R .x22 = r .x22) (h23 : R .x23 = r .x23) (h26 : R .x26 = r .x26)
    (h18 : R .x18 = r .x18) (h9 : R .x9 = r .x9) (h27 : R .x27 = r .x27) (h24 : R .x24 = r .x24)
    (h14 : R .x14 = r .x14) (h15 : R .x15 = r .x15) (h16 : R .x16 = r .x16) (h17 : R .x17 = r .x17)
    (h5 : R .x5 = r .x5) : SP V D c (pcap c) R M g lv := by
  obtain ⟨-, hc2, bP, ps, hPl, hps, -⟩ := id h
  obtain ⟨bK, bO, hP0, hd0, hK, -, hd8, hOf, -⟩ := id hPl
  obtain ⟨-, -, -, -, -, ⟨-, hF, -⟩, -⟩ := hP0
  have hKl : (kapE V.R0 V.m0 V.rows 6).length = 158 := kap_length_six _ _ _
  obtain ⟨v, hv, hps1⟩ := pl_slot hKl hc2 (pls_some hF.1) hps hq
  obtain ⟨hcl, hve⟩ := List.getElem?_eq_some_iff.1 hv
  obtain ⟨eb, hel, -⟩ := bufW_get hOf hcl
  rw [hve] at hel
  have hval : M.getMem (r .x19 + 72#64) = v := by
    have := hel.2.2; rw [BitVec.add_assoc] at this; exact this
  obtain ⟨_, ⟨hk64, hkv, -⟩, -⟩ := bufW_get hK (k := c) (by rw [hKl]; omega)
  have hg : (kapE V.R0 V.m0 V.rows 6).getD c 0 = (kapE V.R0 V.m0 V.rows 6)[c]'(by rw [hKl]; omega) :=
    List.getD_eq_getElem ..
  have hE : Enc R (some ⟨(kapE V.R0 V.m0 V.rows 6).getD c 0,
      v + BitVec.ofNat 64 s <<< ((kapE V.R0 V.m0 V.rows 6).getD c 0 % 64)⟩) :=
    ⟨e25, by rw [hg]; exact hk64, by rw [e8, hg]; exact hkv, by rw [e20, hval, hkv, kshift, hg]⟩
  exact sp_of_pl h (fun ps' h' => by rw [hps] at h'; obtain rfl := Option.some.inj h'; exact hps1) hE
    h2 h6 h10 h19 h21 h22 h23 h26 h18 h9 h27 h24 h14 h15 h16 h17 h5

set_option maxHeartbeats 570000 in
set_option rv_sym.heap true in
/-- **Labels 1333 to 1375**: column `c`'s arm split, the offset or `offsets[4]` read (the `Err` at 1353 a
contradiction with its tag), to the push, the `reserve` or the own and output arms. -/
theorem headPL (hO : Ok V L need) {D c : Nat} (hS : Stops V (D + cPL c))
    (k1 : c + 1 < 158 → From V (V.on PL (D + cPL c) (c + 1)) 2666)
    (k2 : c + 1 = 158 → From V (V.on CW (D + cPL c)) 2752) :
    ∀ r M g lv, PL V.env V.sp V.R0 V.m0 V.live V.τ V.rows D c r M g lv → At V 2666 r M := by
  intro r M g lv hPL
  obtain ⟨hc1, hc2, bP, ps, hPl, hps, h160, h168, h170, hPb, h23, h26, h18, h9, h27, h24, h14, h15, h16, h17,
    h5, h20⟩ := id hPL
  have hCx := hO.fx.ctx
  have hp := hCx.hp
  have hL := hO.fx.hL
  have hfr := hCx.fr
  obtain ⟨bK, bO, hP0, hd0, hK, h22, hd8, hOf, he0, hc8, h6, he8⟩ := id hPl
  obtain ⟨bh, bT, bu, bl, bc, ⟨hB, hF, -⟩, hTl, -⟩ := id hP0
  have h2 := hB.hsp
  have hWs : WindowsH V.env V.sp M := (hO.pre.2.after hB.code).callee (by omega)
  have hKl : (kapE V.R0 V.m0 V.rows 6).length = 158 := kap_length_six _ _ _
  have hin := (post0_blocks hP0).2
  have hOacc := fun t (ht : t + 8 ≤ 16 * 158) => buf_acc hWs hOf hB.heap.1
    (fun b hb => (hin b (List.mem_append_left _ (List.mem_append_right _ hb))).1) (t := t) ht
  obtain ⟨-, -, hKle, -⟩ := id hK
  have hKacc := fun t (ht : t + 8 ≤ 8 * 158) => buf_acc hWs hK hB.heap.1
    (fun b hb => (hin b (List.mem_append_left _ (List.mem_append_left _ hb))).1) (t := t) (by rw [hKl] at hKle; omega)
  obtain ⟨-, -, -, hcap64, -⟩ := id hPb
  have e160 : M.getMem (V.sp + 352#64) = BitVec.ofNat 64 (pcap c) := h160
  unfold At Frame.At
  have hR := And.intro h2 (And.intro h22 (And.intro h23 (And.intro h26 (And.intro h18 (And.intro h9
    (And.intro h24 (And.intro h27 (And.intro h14 (And.intro h15 (And.intro h16 (And.intro h17 h5)))))))))))
  rv_introT hR
  rv_symTH hp stop [2640, 2720, 2774, 2872, 2884] with [hL]
  all_goals try first
    | exact (hKacc _ (by omega)).2.1
    | exact (hKacc _ (by omega)).2.2.1 (by omega)
    | exact (hOacc 64 (by decide)).2.1
    | exact (hOacc 64 (by decide)).2.2.1 (by decide)
    | exact (hOacc 72 (by decide)).2.1
    | exact (hOacc 72 (by decide)).2.2.1 (by decide)
  · rw [tag4 hPL ((col_class c hc2).2.1 (hd_spare hc2 hc1 hc_1 hc_2))] at hc; exact absurd hc (by decide)
  · have hq := (col_class c hc2).2.1 (hd_spare hc2 hc1 hc_1 hc_2)
    have hx := sl_sp hc2 (hd_spare hc2 hc1 hc_1 hc_2).1
    generalize hR : Tactic.rf _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ = R
    have hSP : SP V D c (pcap c) R M g lv := by
      refine sp_slot hPL hq ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> rw [← hR] <;>
        simp only [Tactic.rf_get_x2, Tactic.rf_get_x5, Tactic.rf_get_x6, Tactic.rf_get_x9,
          Tactic.rf_get_x10, Tactic.rf_get_x14, Tactic.rf_get_x15, Tactic.rf_get_x16, Tactic.rf_get_x17,
          Tactic.rf_get_x18, Tactic.rf_get_x19, Tactic.rf_get_x20, Tactic.rf_get_x21, Tactic.rf_get_x22,
          Tactic.rf_get_x23, Tactic.rf_get_x24, Tactic.rf_get_x25, Tactic.rf_get_x26, Tactic.rf_get_x27,
          Tactic.rf_get_x8, hx, h2, h22, h23, h26, h18, h9, h27, h24, h14, h15, h16, h17, h5]
    exact seg1320 hO k1 k2 R M g lv (fun h => hc (by rw [hd_a1 hc2, e160, ← h])) hSP
  · have hq := (col_class c hc2).2.1 (hd_spare hc2 hc1 hc_1 hc_2)
    have hx := sl_sp hc2 (hd_spare hc2 hc1 hc_1 hc_2).1
    generalize hR : Tactic.rf _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ = R
    have hSP : SP V D c (pcap c) R M g lv := by
      refine sp_slot hPL hq ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> rw [← hR] <;>
        simp only [Tactic.rf_get_x2, Tactic.rf_get_x5, Tactic.rf_get_x6, Tactic.rf_get_x9,
          Tactic.rf_get_x10, Tactic.rf_get_x14, Tactic.rf_get_x15, Tactic.rf_get_x16, Tactic.rf_get_x17,
          Tactic.rf_get_x18, Tactic.rf_get_x19, Tactic.rf_get_x20, Tactic.rf_get_x21, Tactic.rf_get_x22,
          Tactic.rf_get_x23, Tactic.rf_get_x24, Tactic.rf_get_x25, Tactic.rf_get_x26, Tactic.rf_get_x27,
          Tactic.rf_get_x8, hx, h2, h22, h23, h26, h18, h9, h27, h24, h14, h15, h16, h17, h5]
    have hk : c = pcap c := by
      rw [hd_a1 hc2, e160] at hc
      have := congrArg BitVec.toNat hc
      simp only [BitVec.toNat_ofNat] at this
      rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hcap64] at this
    exact segRsv hO hS k1 k2 R M g lv hk (by rw [← hR, Tactic.rf_get_x11]; exact hd_a1 hc2) hSP
  · have hq := (col_class c hc2).1 (Or.inr (hd_hi hc2 hc1 hc_2 hc_3 hc))
    generalize hR : Tactic.rf _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ = R
    have hSH : SH V D c R M g lv := by
      refine ⟨?_, by rw [← hR, Tactic.rf_get_x8, Tactic.rf_get_x21],
        by rw [← hR, Tactic.rf_get_x11]; exact hd_a1 hc2⟩
      refine pl_regs hPL ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> rw [← hR] <;>
        simp only [Tactic.rf_get_x2, Tactic.rf_get_x5, Tactic.rf_get_x6, Tactic.rf_get_x9,
          Tactic.rf_get_x10, Tactic.rf_get_x14, Tactic.rf_get_x15, Tactic.rf_get_x16, Tactic.rf_get_x17,
          Tactic.rf_get_x18, Tactic.rf_get_x19, Tactic.rf_get_x20, Tactic.rf_get_x21, Tactic.rf_get_x22,
          Tactic.rf_get_x23, Tactic.rf_get_x24, Tactic.rf_get_x26, Tactic.rf_get_x27, h2, h22, h23, h26, h18, h9,
          h27, h24, h14, h15, h16, h17, h5]
    exact seg1337 hO hS k1 k2 R M g lv hq.1 hq.2 hSH
  · have hq := (col_class c hc2).2.2.2 (hd_out hc2 hc1 hc)
    generalize hR : Tactic.rf _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ = R
    have hSH : SH V D c R M g lv := by
      refine ⟨?_, by rw [← hR, Tactic.rf_get_x8, Tactic.rf_get_x21],
        by rw [← hR, Tactic.rf_get_x11]; exact hd_a1 hc2⟩
      refine pl_regs hPL ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> rw [← hR] <;>
        simp only [Tactic.rf_get_x2, Tactic.rf_get_x5, Tactic.rf_get_x6, Tactic.rf_get_x9,
          Tactic.rf_get_x10, Tactic.rf_get_x14, Tactic.rf_get_x15, Tactic.rf_get_x16, Tactic.rf_get_x17,
          Tactic.rf_get_x18, Tactic.rf_get_x19, Tactic.rf_get_x20, Tactic.rf_get_x21, Tactic.rf_get_x22,
          Tactic.rf_get_x23, Tactic.rf_get_x24, Tactic.rf_get_x26, Tactic.rf_get_x27, h2, h22, h23, h26, h18, h9,
          h27, h24, h14, h15, h16, h17, h5]
    exact seg1317 hO hS k1 k2 R M g lv hq.1 hq.2 hSH
  · rw [tag4 hPL ((col_class c hc2).2.2.1 (hd_in hc2 hc1 hc_3))] at hc; exact absurd hc (by decide)
  · have hq := (col_class c hc2).2.2.1 (hd_in hc2 hc1 hc_3)
    have hx := sl_in hc2 (hd_in hc2 hc1 hc_3).1
    generalize hR : Tactic.rf _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ = R
    have hSP : SP V D c (pcap c) R M g lv := by
      refine sp_slot hPL hq ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> rw [← hR] <;>
        simp only [Tactic.rf_get_x2, Tactic.rf_get_x5, Tactic.rf_get_x6, Tactic.rf_get_x9,
          Tactic.rf_get_x10, Tactic.rf_get_x14, Tactic.rf_get_x15, Tactic.rf_get_x16, Tactic.rf_get_x17,
          Tactic.rf_get_x18, Tactic.rf_get_x19, Tactic.rf_get_x20, Tactic.rf_get_x21, Tactic.rf_get_x22,
          Tactic.rf_get_x23, Tactic.rf_get_x24, Tactic.rf_get_x25, Tactic.rf_get_x26, Tactic.rf_get_x27,
          Tactic.rf_get_x8, hx, h2, h22, h23, h26, h18, h9, h27, h24, h14, h15, h16, h17, h5]
    exact seg1320 hO k1 k2 R M g lv (fun h => hc (by rw [hd_a1 hc2, e160, ← h])) hSP
  · have hq := (col_class c hc2).2.2.1 (hd_in hc2 hc1 hc_3)
    have hx := sl_in hc2 (hd_in hc2 hc1 hc_3).1
    generalize hR : Tactic.rf _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ = R
    have hSP : SP V D c (pcap c) R M g lv := by
      refine sp_slot hPL hq ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> rw [← hR] <;>
        simp only [Tactic.rf_get_x2, Tactic.rf_get_x5, Tactic.rf_get_x6, Tactic.rf_get_x9,
          Tactic.rf_get_x10, Tactic.rf_get_x14, Tactic.rf_get_x15, Tactic.rf_get_x16, Tactic.rf_get_x17,
          Tactic.rf_get_x18, Tactic.rf_get_x19, Tactic.rf_get_x20, Tactic.rf_get_x21, Tactic.rf_get_x22,
          Tactic.rf_get_x23, Tactic.rf_get_x24, Tactic.rf_get_x25, Tactic.rf_get_x26, Tactic.rf_get_x27,
          Tactic.rf_get_x8, hx, h2, h22, h23, h26, h18, h9, h27, h24, h14, h15, h16, h17, h5]
    have hk : c = pcap c := by
      rw [hd_a1 hc2, e160] at hc
      have := congrArg BitVec.toNat hc
      simp only [BitVec.toNat_ofNat] at this
      rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hcap64] at this
    exact segRsv hO hS k1 k2 R M g lv hk (by rw [← hR, Tactic.rf_get_x11]; exact hd_a1 hc2) hSP
  · have hq := (col_class c hc2).1 (Or.inl (hd_lo hc2 hc1 hc))
    generalize hR : Tactic.rf _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ = R
    have hSH : SH V D c R M g lv := by
      refine ⟨?_, by rw [← hR, Tactic.rf_get_x8, Tactic.rf_get_x21],
        by rw [← hR, Tactic.rf_get_x11]; exact hd_a1 hc2⟩
      refine pl_regs hPL ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> rw [← hR] <;>
        simp only [Tactic.rf_get_x2, Tactic.rf_get_x5, Tactic.rf_get_x6, Tactic.rf_get_x9,
          Tactic.rf_get_x10, Tactic.rf_get_x14, Tactic.rf_get_x15, Tactic.rf_get_x16, Tactic.rf_get_x17,
          Tactic.rf_get_x18, Tactic.rf_get_x19, Tactic.rf_get_x20, Tactic.rf_get_x21, Tactic.rf_get_x22,
          Tactic.rf_get_x23, Tactic.rf_get_x24, Tactic.rf_get_x26, Tactic.rf_get_x27, h2, h22, h23, h26, h18, h9,
          h27, h24, h14, h15, h16, h17, h5]
    exact seg1337 hO hS k1 k2 R M g lv hq.1 hq.2 hSH

end BPL

theorem gPL : GPL := fun _ _ _ hO _ _ hS k1 k2 => BPL.headPL hO hS k1 k2

end Rv64mc.ProofF.Layout.BuildLayout

/-- info: 'Rv64mc.ProofF.Layout.BuildLayout.gPL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Layout.BuildLayout.gPL
