/-
  Rv64mcFaithful.ProofF.Layout.BuildLayout.FOT

  **OT of `build_layout`** (`GOT`, labels 235 to 262, 719 to 731): table `t`'s address, height, rows and push
  count read into the slots, then push's `reserve` for the table's flushes where the room is short
  (`FReserve.reserve_call`), to push's flush loop head `UF` at flush `0`.

  ## Main results

  * in `FOT`: `heap_ne`, `row_out`, `frame_bk`, `room_lt`, `rsv_room`, `S512`, `segA`, `tlp_store` (`TLp` through a
    slot store), `S520`, `segC`, `segB`
  * `gOT`
-/

import Rv64mcFaithful.ProofF.Layout.BuildLayout.FReserve
import Rv64mcFaithful.ProofF.Layout.BuildLayout.BKeep
import Rv64mcFaithful.ProofF.Shared.Lemmas.Exec

namespace Rv64mc.ProofF.Layout.BuildLayout

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier Rv64mc.Model
open Rv64mc.GenF.Verifier.Layout.BuildLayout (Link tmpl)
open Rv64mc.ProofF.Layout.Tables (sl getMem_sl_ne)
open Rv64mc.ProofF.Layout.Frame (KpO)

namespace FOT

variable {V : Ent} {L : Link} {need : Nat}

/-- Offsets added one after another. -/
theorem aofs (p : Word) (a b : Nat) : p + BitVec.ofNat 64 a + BitVec.ofNat 64 b = p + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]

/-- Table `t`'s offset, `(t << 6) + (t << 4)`. -/
theorem x80 {t : Nat} (ht : t < 6) : BitVec.ofNat 64 t <<< 6 + BitVec.ofNat 64 t <<< 4 = BitVec.ofNat 64 (80 * t) := by
  interval_cases t <;> decide

/-- An address below the heap's end or above the frame is no frame slot. -/
theorem heap_ne (hO : Ok V L need) {a : Word} (ha : a.toNat < 0x78000000 ∨ V.top.toNat ≤ a.toNat) {o : Nat}
    (ho : o < 0x240) : a ≠ V.sp + BitVec.ofNat 64 o := by
  intro h
  have := hO.fr
  have e := Frame.sl_toNat hO.fx.ctx (o := o) ho
  unfold sl at e
  rw [h, e] at ha
  omega

/-- Row `j`'s word is above the frame or below the heap's end. -/
theorem row_out (hO : Ok V L need) {j : Nat} (hj : j < 6) :
    (V.R0 .x13 + BitVec.ofNat 64 (8 * j)).toNat < 0x78000000 ∨
      V.top.toNat ≤ (V.R0 .x13 + BitVec.ofNat 64 (8 * j)).toNat := by
  have hpre := hO.pre.1.2.2.2.1.1
  have hH := hO.fx.r0sp ▸ hpre.2.2.2.2.2.2.1
  rw [hpre.2.1] at hH
  obtain ⟨he, hout, -⟩ := FE0.hdr_word hO (k := 8 * j) hH (by omega)
  rw [he]; omega

/-- **Blocks in use are kept** by writes into the stack above `sp`. -/
theorem frame_bk (hO : Ok V L need) {M M' : MachineState} {g : LHeap} {lv : List Hole}
    (hA : AllocAt V.env.alloc M g lv) {W : Word → Prop} (hf : FrameW W M M') (hW : ∀ x, W x → V.sp.toNat ≤ x.toNat)
    {X : List Hole} (hX : ∀ b ∈ X, b ∈ lv) : Multilinear.ExtendClaims.BK M M' X :=
  fun y ⟨b, hb, hm⟩ => hf y fun hw => by
    have := hW y hw
    have := Frame.blk_heap hO.fx.ctx hA (hX b hb)
    have := hO.fr
    simp only [Hole.Mem, Hole.stop] at hm
    omega

/-- Distinct small offsets are distinct words. -/
theorem ofNat_ne {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : a ≠ b) :
    BitVec.ofNat 64 a ≠ BitVec.ofNat 64 b := fun e => h (by
  have := congrArg BitVec.toNat e
  rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this)

/-- The room `cap - len` against `n` as the code compares it, without wrapping. -/
theorem room_lt {c l n : Nat} (hl : l ≤ c) (hc : c < 2 ^ 64) (hn : n < 2 ^ 64) :
    BitVec.ofNat 64 c - BitVec.ofNat 64 l < BitVec.ofNat 64 n ↔ c - l < n := by
  rw [BitVec.lt_def, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

/-- No reserve where the room holds the table's flushes: nothing charged, the capacity kept. -/
theorem rsv_room {c l n : Nat} (h : n ≤ c - l) : rsvCap c l n = c ∧ ∀ sz, rsvC sz c l n = 0 := by
  unfold rsvCap rsvC; simp only [h, ite_true, implies_true, and_self]

/-- **Label 256** at table `t`: `OT`'s facts but `a0`, `a4`, with table `t`'s rows, height, address, push's
pointer and `t` in their slots, its push count in `s0` and push's length in `a0`. -/
def S512 (V : Ent) (D t : Nat) (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  t < 6 ∧ ∃ bh bT bu bl bc, Hd V.env V.sp V.R0 V.m0 V.live V.τ V.rows D (bT ++ bu ++ bl ++ bc) bh r M g lv ∧
    Tl V.sp M bT ∧
    Vecs V.sp M (vcap (·.flushes.push.length) t) (vcap (·.flushes.pull.length) t) (vcap (·.countColumns.length) t)
      (blk V.rows t).1 (blk V.rows t).2.1 (blk V.rows t).2.2 bu bl bc ∧
    M.getMem (sl V.sp 0xf0) = 0xa0002010#64 ∧
    M.getMem (sl V.sp 0x140) = BitVec.ofNat 64 (blk V.rows t).2.1.length ∧
    M.getMem (sl V.sp 0x128) = BitVec.ofNat 64 (blk V.rows t).1.length ∧
    M.getMem (sl V.sp 0xb8) = BitVec.ofNat 64 (blk V.rows t).1.length ∧
    M.getMem (sl V.sp 0x158) = BitVec.ofNat 64 (blk V.rows t).2.2.length ∧
    M.getMem (sl V.sp 0xc0) = V.rows.getD t 0 ∧ M.getMem (sl V.sp 0xc8) = BitVec.ofNat 64 ((hts V.rows).getD t 0) ∧
    M.getMem (sl V.sp 0xd0) = tP V.sp M t ∧ M.getMem (sl V.sp 0xa0) = M.getMem (tP V.sp M t + 0x20#64) ∧
    M.getMem (sl V.sp 0x78) = BitVec.ofNat 64 t ∧ r .x8 = BitVec.ofNat 64 (nfl false t) ∧
    r .x10 = BitVec.ofNat 64 (blk V.rows t).1.length ∧ r .x20 = 0xa0002008#64 ∧ r .x21 = 0xa0002010#64 ∧
    ∃ b ∈ bT, b.Mem (tP V.sp M t + 0x20#64).toNat

set_option rv_sym.heap true in
/-- **Labels 235 to 255**: table `t`'s fields into the slots. -/
theorem segA (hO : Ok V L need) {D t : Nat} (k : ∀ r M g lv, S512 V D t r M g lv → At V 512 r M) :
    From V (V.on OT D t) 470 := by
  intro r M g lv ⟨ht, bh, bT, bu, bl, bc, ⟨hB, hF, hT⟩, hTl, hVs, hf0, h10, h14, h140, h128, hb8, h158, h20, h21⟩
  have hp := hO.fx.ctx.hp
  have hL := hO.fx.hL
  have hfr := hO.fr
  have h2 := hB.hsp
  have hWs : WindowsH V.env V.top M := hO.pre.2.after hB.code
  have hin : ∀ b ∈ bh ++ (bT ++ bu ++ bl ++ bc), b ∈ lv := fun b hb =>
    hB.heap.2.1.symm.subset (List.mem_append_left _ hb)
  have hbT : ∀ b ∈ bT, b ∈ lv := fun b hb => hin b (by simp [hb])
  have hbh : ∀ b ∈ bh, b ∈ lv := fun b hb => hin b (by simp [hb])
  have h6 : tablesRust.length = 6 := by decide +kernel
  have hTl' := hTl
  obtain ⟨⟨cap, ptr, buf, ebs, -, hptr, hlen, hle, hc64, hpc, hbuf, hel, hE, hbs⟩, -, -, -, t60, -⟩ := hTl'
  have hp108 : M.getMem (sl V.sp 0x108) = ptr := by
    rw [← hptr]; simp only [sl, GenF.Layouts.Vec.ptr, aofs]
  have e60 : M.getMem (V.sp + 96#64) = ptr := t60.trans hp108
  have hW1 : BufW 80 TableAtH M ptr cap tablesRust bT := ⟨buf, ebs, hle, hc64, hpc, hbuf, hel, hE, hbs⟩
  rw [h6] at hle
  have hhp : ∀ {b : Hole} {a : Word}, b ∈ lv → b.Mem a.toNat → a.toNat < 0x78000000 := fun hb hm => by
    have := Frame.blk_heap hO.fx.ctx hB.heap.1 hb; simp only [Hole.Mem, Hole.stop] at hm; omega
  obtain ⟨a20, w20, l20, -, b20, hb20T, hb20, hm20⟩ := buf_acc hWs hW1 hB.heap.1 hbT (t := 80 * t + 32) (by omega)
  obtain ⟨a28, w28, l28, -, b28, -, hb28, hm28⟩ := buf_acc hWs hW1 hB.heap.1 hbT (t := 80 * t + 40) (by omega)
  have n20 := hhp hb20 hm20
  have n28 := hhp hb28 hm28
  obtain ⟨-, -, b1, b2, -, ⟨c1, c2, hpu, -, -⟩, -⟩ := hE t (by omega) (by omega)
  obtain ⟨-, pp, -, -, -, -, hpl, -⟩ := hpu
  have hn28 : M.getMem (ptr + BitVec.ofNat 64 (80 * t + 40)) = BitVec.ofNat 64 (nfl false t) := by
    have e : ptr + BitVec.ofNat 64 (80 * t + 40) = ptr + BitVec.ofNat 64 (GenF.Layouts.Table.byteSize * t) +
        BitVec.ofNat 64 GenF.Layouts.Table.flushes + BitVec.ofNat 64 GenF.Layouts.Flushes.push +
        BitVec.ofNat 64 GenF.Layouts.Vec.len := by
      simp only [aofs, GenF.Layouts.Table.byteSize, GenF.Layouts.Table.flushes, GenF.Layouts.Flushes.push,
        GenF.Layouts.Vec.len]
    rw [e, hpl]
    simp only [nfl, fls, Tables.tab, Bool.false_eq_true, ite_false,
      List.getD_eq_getElem _ _ (show t < tablesRust.length by omega)]
  have hhts : Hts V.sp M V.rows 6 bh := hT
  obtain ⟨aH, wH, lH, -, bH0, -, hbH, hmH⟩ := buf_acc hWs hhts hB.heap.1 hbh (t := 8 * t) (by omega)
  have nH := hhp hbH hmH
  have hvH := bufU_get hhts (k := t) (by simp [hts, hF.2.1, tableLogFloorsRust]; omega)
  obtain ⟨⟨hjl, hrow⟩, wR, lR⟩ := FH.row_at hO hB.frame ht
  have e70 : M.getMem (V.sp + 112#64) = V.R0 .x13 := hF.2.2.2.2.2.2
  have e3 : BitVec.ofNat 64 t <<< 3 = BitVec.ofNat 64 (8 * t) := shl3 t (by omega)
  have eX := x80 ht
  unfold At Frame.At
  have hR := And.intro h2 (And.intro h10 (And.intro h20 h21))
  rv_introT hR
  rv_symTH hp stop [512] with [hL]
  · rw [e60, eX, aofs]; exact w20
  · rw [e60, eX, aofs]; exact l20 (by omega)
  · rw [e60, eX, aofs]; exact w28
  · rw [e60, eX, aofs]; exact l28 (by omega)
  · rw [e3]; exact wH
  · rw [e3]; exact lH (by omega)
  · rw [e3, e70]; exact wR
  · rw [e3, e70]; exact lR
  have rd : ∀ a : Word, a.toNat < 0x78000000 ∨ V.top.toNat ≤ a.toNat →
      ∀ (N : MachineState) (o : Nat) (v : Word), o < 0x240 →
      (N.setMem (V.sp + BitVec.ofNat 64 o) v).getMem a = N.getMem a :=
    fun a ha N o v ho => MachineState.getMem_setMem_ne (heap_ne hO ha ho)
  have inl' : ∀ a : Word, a.toNat < 0x78000000 → a.toNat < 0x78000000 ∨ V.top.toNat ≤ a.toNat := fun _ h => .inl h
  have n20' := inl' _ n20
  have n28' := inl' _ n28
  have nH' := inl' _ nH
  have nR := row_out hO ht
  simp only [e60, eX, e3, e70, aofs]
  simp (disch := first | assumption | omega) only [rd]
  have hgt : V.rows.getD t 0 = V.rows[t] := List.getD_eq_getElem _ _ hjl
  have hgh : (hts V.rows).getD t 0 =
      (List.take 6 (hts V.rows))[t]'(by simp [hts, hF.2.1, tableLogFloorsRust]; omega) := by
    rw [List.getElem_take, List.getD_eq_getElem]
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := hF
  simp only [sl] at g3 g4 g5 g6 g7 hf0 h140 h128 hb8 h158 hp108
  have hWr : ∀ x, Frame.FW V.toEnt 0x78 0xd8 x → V.sp.toNat + lay.lo ≤ x.toNat ∧ x.toNat < V.sp.toNat + lay.hi :=
    fun x hx => by
      unfold Frame.FW at hx; change V.sp.toNat + _ ≤ _ ∧ _ < V.sp.toNat + _ at hx
      exact ⟨by show V.sp.toNat + 0x20 ≤ _; omega, by show _ < V.sp.toNat + 0x1d8; omega⟩
  have hWl : ∀ x, Frame.FW V.toEnt 0x78 0xd8 x → V.sp.toNat ≤ x.toNat := fun x hx => by
    unfold Frame.FW at hx; change V.sp.toNat + _ ≤ _ ∧ _ < V.sp.toNat + _ at hx; omega
  refine k _ _ g lv ⟨ht, bh, bT, bu, bl, bc, ⟨Frame.base_keepW hO.fx.ctx hB
      (?hfw : FrameW (Frame.FW V.toEnt 0x78 0xd8) M _) hWr
      (by simp only [MachineState.code_setMem]) (Tactic.rf_get_x2 ..) trivial, ⟨g1, g2, ?_, ?_, ?_, ?_, ?_⟩,
      FCH.hts_keepW hT ?hfw ?_ fun c hc x _ h3 => Frame.fw_blk hO.fx.ctx hB.heap.1 (hbh c hc) x h3⟩,
    tl_keep hTl ?_ (frame_bk hO hB.heap.1 ?hfw hWl hbT),
    vecs_keep hVs ?_ (frame_bk hO hB.heap.1 ?hfw hWl
      fun b hb => hin b (by simp only [List.mem_append] at hb ⊢; rcases hb with (h | h) | h <;> simp [h])),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨b20, hb20T, ?_⟩⟩
  case hfw =>
    repeat refine FrameW.setMem ?_ ?_
    all_goals first
      | exact FrameW.refl _ _
      | exact Frame.fw_sl hO.fx.ctx (by decide) (by decide) (by decide)
  all_goals try intro o ho
  all_goals try simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
  all_goals try rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp (disch := first | assumption | decide) only [sl, getMem_sl_ne,
    MachineState.getMem_setMem_eq, tP, aofs, Tactic.rf_get_x8, Tactic.rf_get_x10, Tactic.rf_get_x20, Tactic.rf_get_x21,
    hn28, hvH, hrow, hgt, hgh, g3, g4, g5, g6, g7, hf0, h140, h128, hb8, h158, hp108]
  all_goals try exact hm20
  simp (disch := first | assumption | omega) only [rd]

/-- The frame slots `TLp` reads. -/
def tlpSlots : List Nat :=
  [0x20, 0x30, 0x38, 0x48, 0x70, 0x68, 0x100, 0x108, 0x110, 0x28, 0x40, 0x50, 0x60, 0xf8, 0x118, 0x58, 0x88,
    0x120, 0x130, 0x138, 0x148, 0x150, 0xf0, 0xc0, 0xc8, 0xd0]

/-- **`TLp` kept by a store into a scratch slot** it does not read. -/
theorem tlp_store (hO : Ok V L need) {D t cu cl cc : Nat} {u l c : List BusBlock} {Bt : List Hole}
    {r r' : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (h : TLp V.env V.sp V.R0 V.m0 V.live V.τ V.rows D t cu cl cc u l c Bt r M g lv) {o : Nat} (ho1 : 0x20 ≤ o)
    (ho2 : o + 8 ≤ 0x1d8) (hs : ∀ p ∈ tlpSlots, p ≠ o) (v : Word) (h2 : r' .x2 = V.sp) :
    TLp V.env V.sp V.R0 V.m0 V.live V.τ V.rows D t cu cl cc u l c Bt r' (M.setMem (sl V.sp o) v) g lv := by
  obtain ⟨ht, bh, bT, bu, bl, bc, ⟨hB, hF, hT⟩, hTl, hVs, hf0, hc0, hc8, hd0⟩ := h
  have hk : ∀ p ∈ tlpSlots, (M.setMem (sl V.sp o) v).getMem (sl V.sp p) = M.getMem (sl V.sp p) := fun p hp => by
    have hp' : p < 0x240 := by simp only [tlpSlots, List.mem_cons, List.not_mem_nil, or_false] at hp; omega
    refine getMem_sl_ne fun e => hs p hp ?_
    have := congrArg BitVec.toNat e
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
    exact this
  have hfw : FrameW (Frame.FW V.toEnt o (o + 8)) M (M.setMem (sl V.sp o) v) :=
    (FrameW.refl _ _).setMem (Frame.fw_sl hO.fx.ctx (Nat.le_refl o) (by omega) (show o + 8 ≤ 0x240 by omega))
  have hWl : ∀ x, Frame.FW V.toEnt o (o + 8) x → V.sp.toNat ≤ x.toNat := fun x hx => by
    unfold Frame.FW at hx; change V.sp.toNat + _ ≤ _ ∧ _ < V.sp.toNat + _ at hx; omega
  have hin : ∀ b ∈ bh ++ (bT ++ bu ++ bl ++ bc ++ Bt), b ∈ lv := fun b hb =>
    hB.heap.2.1.symm.subset (List.mem_append_left _ hb)
  have h3 : ∀ b ∈ bu ++ bl ++ bc, b ∈ lv := fun b hb => hin b (by
    simp only [List.mem_append] at hb ⊢; rcases hb with (h | h) | h <;> simp [h])
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := hF
  refine ⟨ht, bh, bT, bu, bl, bc, ⟨Frame.base_keep hO.fx.ctx hB hfw ho1 ho2 (by simp) h2 trivial,
    ⟨g1, g2, (hk 0x20 (by decide)).trans g3, (hk 0x30 (by decide)).trans g4, (hk 0x38 (by decide)).trans g5,
      (hk 0x48 (by decide)).trans g6, (hk 0x70 (by decide)).trans g7⟩,
    FCH.hts_keepW hT hfw (hk 0x68 (by decide)) fun b hb x _ h3 =>
      Frame.fw_blk hO.fx.ctx hB.heap.1 (hin b (by simp [hb])) x h3⟩,
    tl_keep hTl (fun q hq => hk q (by simp only [tlpSlots, List.mem_cons, List.not_mem_nil, or_false] at hq ⊢; omega))
      (frame_bk hO hB.heap.1 hfw hWl fun b hb => hin b (by simp [hb])),
    vecs_keep hVs (fun q hq => hk q (by simp only [tlpSlots, List.mem_cons, List.not_mem_nil, or_false] at hq ⊢; omega))
      (frame_bk hO hB.heap.1 hfw hWl h3),
    (hk 0xf0 (by decide)).trans hf0, (hk 0xc0 (by decide)).trans hc0, (hk 0xc8 (by decide)).trans hc8, ?_⟩
  rw [hk 0xd0 (by decide), tP, hk 0x108 (by decide)]
  exact hd0

/-- **Label 260** at table `t`: `TLp` with push's capacity reserved for the table, push's length in its slot,
pull's and count's lengths, the push count in `s0`, push's flushes' pointer and `t` in their slots. -/
def S520 (V : Ent) (D t : Nat) (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  TLp V.env V.sp V.R0 V.m0 V.live V.τ V.rows D t (vcap (·.flushes.push.length) (t + 1))
      (vcap (·.flushes.pull.length) t) (vcap (·.countColumns.length) t) (blk V.rows t).1 (blk V.rows t).2.1
      (blk V.rows t).2.2 [] r M g lv ∧
    M.getMem (sl V.sp 0xb8) = BitVec.ofNat 64 (blk V.rows t).1.length ∧
    M.getMem (sl V.sp 0x140) = BitVec.ofNat 64 (blk V.rows t).2.1.length ∧
    M.getMem (sl V.sp 0x158) = BitVec.ofNat 64 (blk V.rows t).2.2.length ∧
    r .x8 = BitVec.ofNat 64 (nfl false t) ∧ M.getMem (sl V.sp 0xa0) = M.getMem (tP V.sp M t + 0x20#64) ∧
    M.getMem (sl V.sp 0x78) = BitVec.ofNat 64 t ∧ r .x20 = 0xa0002008#64 ∧ r .x21 = 0xa0002010#64 ∧
    (tP V.sp M t + 0x20#64).toNat < 0x78000000

set_option rv_sym.heap true in
/-- **Labels 260 to 262**: the flush counter `0` and the push count into its slot, to `UF` at flush `0`. -/
theorem segC (hO : Ok V L need) {D t : Nat} (k : From V (V.on UF D t 0) 576) : From V (S520 V D t) 520 := by
  intro r M g lv ⟨hT, hb8, h140, h158, h8, ha0, h78, h20, h21, hA⟩
  have hp := hO.fx.ctx.hp
  have hL := hO.fx.hL
  have hfr := hO.fr
  have h2 := hT.2.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.1.1.hsp
  have hWs : WindowsH V.env V.top M := hO.pre.2.after
    hT.2.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.1.1.code
  have ht := hT.1
  have hpos := (counts_pos.1 t ht).1
  have hA' : (tP V.sp M t + 0x20#64) ≠ V.sp + BitVec.ofNat 64 0x98 := heap_ne hO (.inl hA) (by decide)
  unfold At Frame.At
  have hR := And.intro h2 (And.intro h8 (And.intro h20 h21))
  rv_introT hR
  rv_symTH hp stop [576] with [hL]
  refine k _ _ g lv ⟨hpos, ?_, ?_, ?_, ?_, Tactic.rf_get_x14 .., Tactic.rf_get_x8 .., ?_, ?_, ?_,
    Tactic.rf_get_x20 .., Tactic.rf_get_x21 ..⟩
  · simpa using tlp_store hO hT (o := 0x98) (by decide) (by decide) (by decide) (BitVec.ofNat 64 (nfl false t))
      (Tactic.rf_get_x2 ..)
  all_goals simp (disch := decide) only [sl, getMem_sl_ne, MachineState.getMem_setMem_eq, tP,
    MachineState.getMem_setMem_ne hA', Nat.add_zero, hb8, h140, h158, h78]
  exact ha0

set_option rv_sym.heap true in
/-- **Labels 256 to 259, 719 to 731**: push's room for the table's flushes checked, `reserve` where it is short. -/
theorem segB (hO : Ok V L need) {D t : Nat} (hS : Stops V (D + cOT t)) (k : From V (S520 V (D + cOT t) t) 520) :
    ∀ r M g lv, S512 V D t r M g lv → At V 512 r M := by
  intro r M g lv ⟨ht, bh, bT, bu, bl, bc, ⟨hB, hF, hT⟩, hTl, hVs, hf0, h140, h128, hb8, h158, hc0, hc8, hd0, ha0,
    h78, h8, h10, h20, h21, bA, hbA, hmA⟩
  have hp := hO.fx.ctx.hp
  have hL := hO.fx.hL
  have hfr := hO.fr
  have h2 := hB.hsp
  have hWs : WindowsH V.env V.top M := hO.pre.2.after hB.code
  have hl6 : V.rows.length = 6 := hF.2.1
  obtain ⟨hlU, -, -⟩ := blk_length V.rows hl6 t
  have hn64 : nfl false t < 2 ^ 64 := by interval_cases t <;> decide +kernel
  have hpos := (counts_pos.1 t ht).1
  have hcl : lenU t ≤ vcap (·.flushes.push.length) t := vcap_ge _ t
  have hVs' := hVs
  obtain ⟨u118, u58, u88, hU, v130, hU6, v148, hU8⟩ := hVs'
  have hU' := hU
  obtain ⟨buf, ebs, -, hc64, -, hbuf, -, -, hbu⟩ := hU'
  have hsucc : vcap (·.flushes.push.length) (t + 1) =
      rsvCap (vcap (·.flushes.push.length) t) (lenU t) (nfl false t) := vcap_succ _ ht
  have hA : (tP V.sp M t + 0x20#64).toNat < 0x78000000 := by
    have := Frame.blk_heap hO.fx.ctx hB.heap.1 (b := bA)
      (hB.heap.2.1.symm.subset (List.mem_append_left _ (by simp [hbA])))
    simp only [Hole.Mem, Hole.stop] at hmA; omega
  simp only [sl] at u58
  have hb8' := hb8
  rw [hlU] at hb8 h10
  unfold At Frame.At
  have hR := And.intro h2 (And.intro h8 (And.intro h10 (And.intro h20 h21)))
  rv_introT hR
  rv_symTH hp stop [520, 1449, 806] with [hL]
  · rw [u58] at hc
    have hroom : ¬ nfl false t ≤ vcap (·.flushes.push.length) t - (blk V.rows t).1.length := by
      rw [hlU]; have := (room_lt hcl hc64 hn64).1 hc; omega
    obtain ⟨nR, hRC, hnR⟩ := hO.callees.reserve
    have hold := FReserve.bufH_old hbuf (by decide : 0 < 48)
    have hnd0 := hB.heap.2.1.nodup_iff.1 (canon_nodup hB.heap.1.1.2.2.1)
    have hbuN : bu.Nodup :=
      (List.nodup_append.1 (List.nodup_append.1 (List.nodup_append.1 (List.nodup_append.1
        (List.nodup_append.1 hnd0).1).2.1).1).1).2.1
    unfold cOT at hS k
    rw [← hlU] at hS k
    refine FReserve.reserve_call (El := BusBlockAtH) (sz := 48) (Bo := bh ++ (bT ++ ebs.flatten ++ bl ++ bc))
      hO.fx.ctx hRC (by show 0x240 + nR ≤ need; omega)
      (fun _ _ _ _ _ _ h hw hb => Multilinear.ExtendClaims.busBlock_move h hw hb)
      (by decide) (by decide) hroom hn64 (by decide) hS
      (Frame.base_perm { hB with hsp := Tactic.rf_get_x2 .. } (List.perm_iff_count.2 fun a => by
        rw [hbu, hold]; simp only [List.count_append, GenF.Layouts.BusBlock.byteSize]; omega)) hU
      (fun b hb => by
        rw [hbu, hold] at hb
        rcases List.mem_append.1 hb with h | h
        · exact .inr h
        · exact .inl (by simp [h]))
      hbuN (pc := 1449) (by body_at) (callee_site hL.doReserveAndHandleGlobal hL.s18 (Tactic.rf_get_x1 ..))
      (o := 0x118) (by decide) (by decide) (by decide) u118 rfl (Tactic.rf_get_x10 ..)
      ((Tactic.rf_get_x11 ..).trans hb8') (Tactic.rf_get_x12 ..) (Tactic.rf_get_x13 ..) ?_
    intro r' M' g' lv' q hB' hc' hq' ⟨E', hE', hbsE, hV'⟩ habi hK
    clear hWs
    have hWs : WindowsH V.env V.top M' := hO.pre.2.after hB'.code
    unfold Frame.At
    have hR' := And.intro habi.1 (And.intro (habi.2.1.trans (Tactic.rf_get_x8 ..)) (And.intro
      (habi.2.2.2.2.2.1.trans (Tactic.rf_get_x20 ..)) (habi.2.2.2.2.2.2.1.trans (Tactic.rf_get_x21 ..))))
    have eE : E' = ebs.flatten := List.append_cancel_left (hbsE.symm.trans (hbu.trans (by rw [hold])))
    subst eE
    have hK1 : ∀ o', o' < 0x118 ∨ 0x128 ≤ o' ∧ o' < 0x240 →
        M'.getMem (V.sp + BitVec.ofNat 64 o') = M.getMem (V.sp + BitVec.ofNat 64 o') := fun o' h =>
      hK.1 o' (by show o' < 0x240; omega) (by omega)
    have hBo : ∀ b ∈ bh ++ (bT ++ ebs.flatten ++ bl ++ bc), b ∈ lv' := fun b hb =>
      hB'.heap.2.1.symm.subset (List.mem_append_left _ (List.mem_append_left _ hb))
    have hWr : ∀ x, Frame.FW V.toEnt 0x58 0xc0 x → V.sp.toNat + lay.lo ≤ x.toNat ∧ x.toNat < V.sp.toNat + lay.hi :=
      fun x hx => by
        unfold Frame.FW at hx; change V.sp.toNat + _ ≤ _ ∧ _ < V.sp.toNat + _ at hx
        exact ⟨by show V.sp.toNat + 0x20 ≤ _; omega, by show _ < V.sp.toNat + 0x1d8; omega⟩
    have hWl : ∀ x, Frame.FW V.toEnt 0x58 0xc0 x → V.sp.toNat ≤ x.toNat := fun x hx => (hWr x hx).1.trans' (by omega)
    have hfw : FrameW (Frame.FW V.toEnt 0x58 0xc0) M' (((M'.setMem (V.sp + 88#64) (M'.getMem (V.sp + 280#64))).setMem
        (V.sp + 136#64) (M'.getMem (V.sp + 288#64))).setMem (V.sp + 184#64) (M'.getMem (V.sp + 296#64))) := by
      repeat refine FrameW.setMem ?_ ?_
      all_goals first
        | exact FrameW.refl _ _
        | exact Frame.fw_sl hO.fx.ctx (by decide) (by decide) (by decide)
    have hcd : (((M'.setMem (V.sp + 88#64) (M'.getMem (V.sp + 280#64))).setMem
        (V.sp + 136#64) (M'.getMem (V.sp + 288#64))).setMem (V.sp + 184#64) (M'.getMem (V.sp + 296#64))).code =
        M'.code := by simp only [MachineState.code_setMem]
    have sk : ∀ o, o < 0x240 → o ≠ 0x58 → o ≠ 0x88 → o ≠ 0xb8 → (((M'.setMem (V.sp + 88#64)
        (M'.getMem (V.sp + 280#64))).setMem (V.sp + 136#64) (M'.getMem (V.sp + 288#64))).setMem (V.sp + 184#64)
        (M'.getMem (V.sp + 296#64))).getMem (V.sp + BitVec.ofNat 64 o) = M'.getMem (V.sp + BitVec.ofNat 64 o) :=
      fun o ho h1 h2 h3 => by
        rw [getMem_sl_ne (ofNat_ne (by omega) (by decide) h3), getMem_sl_ne (ofNat_ne (by omega) (by decide) h2),
          getMem_sl_ne (ofNat_ne (by omega) (by decide) h1)]
    generalize hM2 : (((M'.setMem (V.sp + 88#64) (M'.getMem (V.sp + 280#64))).setMem
        (V.sp + 136#64) (M'.getMem (V.sp + 288#64))).setMem (V.sp + 184#64) (M'.getMem (V.sp + 296#64))) = M2
      at hfw hcd sk
    have s58 : M2.getMem (V.sp + 88#64) = M'.getMem (V.sp + 280#64) := by
      rw [← hM2]; simp (disch := decide) only [getMem_sl_ne, MachineState.getMem_setMem_eq]
    have s88 : M2.getMem (V.sp + 136#64) = M'.getMem (V.sp + 288#64) := by
      rw [← hM2]; simp (disch := decide) only [getMem_sl_ne, MachineState.getMem_setMem_eq]
    have sb8 : M2.getMem (V.sp + 184#64) = M'.getMem (V.sp + 296#64) := by
      rw [← hM2]; simp only [MachineState.getMem_setMem_eq]
    have bkM : ∀ X : List Hole, (∀ b ∈ X, b ∈ bh ++ (bT ++ ebs.flatten ++ bl ++ bc)) →
        Multilinear.ExtendClaims.BK M M2 X := fun X hX y ⟨b, hb, hm⟩ =>
      (frame_bk hO hB'.heap.1 hfw hWl (fun c hc => hBo c (hX c hc)) y ⟨b, hb, hm⟩).trans (hK.2 b (hX b hb) y hm)
    obtain ⟨bH, hbH, hbHm⟩ := FCH.hts_words hT
    obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := hF
    simp only [sl] at g3 g4 g5 g6 g7 hf0 h140 h128 h158 hc0 hc8 hd0 ha0 h78 u118 v130 v148 hc' hq'
    rv_introT hR'
    rv_symTH hp stop [520] with [hL]
    rw [hM2]
    have e1 : vcap (·.flushes.push.length) (t + 1) =
        rsvCap (vcap (·.flushes.push.length) t) (blk V.rows t).1.length (nfl false t) := by rw [hsucc, hlU]
    refine k _ _ g' lv' ⟨⟨ht, bh, bT, ⟨q.toNat, alignSize (48 * rsvCap (vcap (·.flushes.push.length) t)
      (blk V.rows t).1.length (nfl false t))⟩ :: ebs.flatten, bl, bc, ⟨Frame.base_perm
      (Frame.base_keepW hO.fx.ctx hB' hfw hWr hcd (Tactic.rf_get_x2 ..) trivial) (List.perm_iff_count.2 fun a => by
        simp only [List.count_append, List.count_cons, List.count_nil]; omega), ⟨g1, g2, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩,
      tl_keep hTl ?_ (bkM bT fun b hb => by simp [hb]), ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩,
      ?_, ?_, ?_, Tactic.rf_get_x8 .., ?_, ?_, Tactic.rf_get_x20 .., Tactic.rf_get_x21 .., ?_⟩
    all_goals try simp (disch := decide) only [sl, tP, sk, hK1, s58, s88, sb8, g3, g4, g5, g6, g7, hf0, h140,
      h128, h158, hc0, hc8, hd0, h78, v130, v148, hc', hq', e1]
    · unfold Hts
      rw [show M2.getMem (sl V.sp 0x68) = M.getMem (sl V.sp 0x68) by simp (disch := decide) only [sl, sk, hK1]]
      exact FCH.bufU_keep hT fun i hi => bkM bh (fun b hb => by simp [hb]) _
        ⟨bH, hbH, hbHm i (by simp [hts, hl6, tableLogFloorsRust] at hi; omega)⟩
    · intro o ho
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp (disch := decide) only [sk, hK1]
    · have hnl : ∀ b ∈ (bh ++ (bT ++ ebs.flatten ++ bl ++ bc)) ++ [⟨q.toNat, alignSize (48 * rsvCap
          (vcap (·.flushes.push.length) t) (blk V.rows t).1.length (nfl false t))⟩], b ∈ lv' := fun b hb =>
        hB'.heap.2.1.symm.subset (List.mem_append_left _ hb)
      exact bufW_keep bbEl_keep hV' (frame_bk hO hB'.heap.1 hfw hWl fun b hb => hnl b (by
        simp only [List.mem_cons, List.mem_append] at hb ⊢; rcases hb with h | h <;> simp [h]))
    · exact bufW_keep bbEl_keep hU6 (bkM bl fun b hb => by simp [hb])
    · exact bufW_keep bbEl_keep hU8 (bkM bc fun b hb => by simp [hb])
    · rw [ha0]
      exact (bkM bT (fun b hb => by simp [hb]) _ ⟨bA, hbA, hmA⟩).symm
    · exact hA
  · exact absurd (ofNat_eq_zero hn64 hc) (by omega)
  · rw [u58] at hc_1
    have hroom : nfl false t ≤ vcap (·.flushes.push.length) t - lenU t := by
      exact Nat.not_lt.1 fun h => absurd hc_1 (by rw [← BitVec.not_lt, not_not]; exact (room_lt hcl hc64 hn64).2 h)
    obtain ⟨e1, e2⟩ := rsv_room hroom
    have e : D + cOT t = D := by unfold cOT; rw [e2]; rfl
    rw [e] at k
    refine k _ _ g lv ⟨⟨ht, bh, bT, bu, bl, bc,
      ⟨by rw [List.append_nil]; exact { hB with hsp := Tactic.rf_get_x2 .. }, hF, hT⟩,
      hTl, by rw [hsucc, e1]; exact hVs, hf0, hc0, hc8, hd0⟩, by rw [hlU]; exact hb8, h140, h158,
      Tactic.rf_get_x8 .., ha0, h78, Tactic.rf_get_x20 .., Tactic.rf_get_x21 .., hA⟩

end FOT

/-- **OT** (labels 235 to 262, 719 to 731). -/
theorem gOT : GOT := fun _ _ _ hO _ _ hS k => FOT.segA hO (FOT.segB hO hS (FOT.segC hO k))

end Rv64mc.ProofF.Layout.BuildLayout

/-- info: 'Rv64mc.ProofF.Layout.BuildLayout.gOT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Layout.BuildLayout.gOT
