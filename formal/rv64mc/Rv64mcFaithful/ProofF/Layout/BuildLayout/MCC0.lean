/-
  Rv64mcFaithful.ProofF.Layout.BuildLayout.MCC0

  **CC's segments** (`GCC`, labels 606 to 718, 583 to 605, 230 to 234): `CC`'s facts with extra blocks (`CK`, its
  slots and registers `CF`), `TLp` carried to new extra blocks (`tlp_gen`), through a free of one of them (`tlp_free`)
  and through an inlined allocation and stores into the new block (`tlp_alloc`), and `TLp` with one more count block
  (`tlp_pushC`); then the block's segments, each from one label's facts to the next label's: `col`'s monomial and term
  (`segA1` to `segA3`), the clone's three blocks (`segA4`, `segA5`), the original freed (`segF1`), the clone stored at
  count's length and the next column, table or exit (`segF2`, `segE`).

  ## Main definitions

  * in `MCC`: `cl`, `CF`, `CK`, `TB`, `CW`, `S1242`, `S1280`, `S1308`, `S1338`, `S1408`, `S1166`, `S460`

  ## Main results

  * in `MCC`: `cf_keep`, `tlp_gen`, `tlp_free`, `tlp_alloc`, `tlp_pushC`, `capC`, `one_limbs`, `cw_forms`, `f2_post`,
    `segA1`, `segA2`, `segA3`, `segA4`, `segA5`, `segF1`, `segF2`, `segE`
-/

import Rv64mcFaithful.ProofF.Layout.BuildLayout.HLT

namespace Rv64mc.ProofF.Layout.BuildLayout

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier Rv64mc.Model
open Rv64mc.GenF.Verifier.Layout.BuildLayout (Link tmpl)
open Rv64mc.ProofF.Layout.Tables (sl getMem_sl_ne tab)
open Rv64mc.ProofF.Auto (AllocAtS AffNew AffErr)
open FUF (tlp_move)
open FUC (tlp_regs)
open GUT (addc dec1)
open HUT (bufW_pushX)

namespace MCC

variable {V : Ent} {L : Link} {need : Nat}

/-- Count column `c` of table `t`. -/
abbrev cl (t c : Nat) : Nat := (tab t).countColumns.getD c 0

/-- **`CC`'s slots and registers** at column `c` of table `t`: push's and pull's lengths, count's length in `s9`, its
next block's field in `s0`, the columns left in `s8`, the column's word from `s1` as static data, `t + 1`. -/
def CF (V : Ent) (t c : Nat) (r : Reg → Word) (M : MachineState) : Prop :=
  M.getMem (sl V.sp 0x128) = BitVec.ofNat 64 (blk V.rows (t + 1)).1.length ∧
    M.getMem (sl V.sp 0xb8) = BitVec.ofNat 64 (blk V.rows (t + 1)).1.length ∧
    M.getMem (sl V.sp 0x140) = BitVec.ofNat 64 (blk V.rows (t + 1)).2.1.length ∧
    r .x23 = BitVec.ofNat 64 (blk V.rows (t + 1)).2.1.length ∧
    r .x25 = BitVec.ofNat 64 ((blk V.rows t).2.2.length + c) ∧
    r .x8 = M.getMem (sl V.sp 0x150) + BitVec.ofNat 64 (48 * ((blk V.rows t).2.2.length + c) + 0x18) ∧
    r .x24 = BitVec.ofNat 64 ((tab t).countColumns.length - c) ∧
    (∃ p, (0xa00010c0#64 + BitVec.ofNat 64 (16 * (tab t).opcode), p) ∈ V.env.data ∧
      r .x9 = p + BitVec.ofNat 64 (8 * c) ∧ ∀ i, c + i < (tab t).countColumns.length →
        (r .x9 + BitVec.ofNat 64 (8 * i), BitVec.ofNat 64 ((tab t).countColumns.getD (c + i) 0)) ∈ V.env.data) ∧
    M.getMem (sl V.sp 0x78) = BitVec.ofNat 64 (t + 1)

/-- **`CC`'s facts with extra blocks `Bt`**, its allocator registers dropped. -/
def CK (V : Ent) (D t c : Nat) (Bt : List Hole) (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) :
    Prop :=
  c < (tab t).countColumns.length ∧
    TLp V.env V.sp V.R0 V.m0 V.live V.τ V.rows D t (vcap (·.flushes.push.length) (t + 1))
      (vcap (·.flushes.pull.length) (t + 1)) (vcap (·.countColumns.length) (t + 1)) (blk V.rows (t + 1)).1
      (blk V.rows (t + 1)).2.1 ((blk V.rows t).2.2 ++ ((tab t).countColumns.take c).map (cbb V.rows t)) Bt r M g lv ∧
    CF V t c r M

/-- `CC` is `CK` without extra blocks and the allocator's registers. -/
theorem cc_ck {D t c : Nat} {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (h : V.on CC D t c r M g lv) : CK V D t c [] r M g lv ∧ r .x20 = 0xa0002008#64 ∧ r .x21 = 0xa0002010#64 :=
  let ⟨hc, hT, h128, hb8, h140, h23, h25, h8, h24, hp, h78, h20, h21⟩ := h
  ⟨⟨hc, hT, h128, hb8, h140, h23, h25, h8, h24, hp, h78⟩, h20, h21⟩

/-- **`CF` kept** by the slots it reads and the registers it names. -/
theorem cf_keep {t c : Nat} {r r' : Reg → Word} {M M' : MachineState} (h : CF V t c r M)
    (hs : ∀ o ∈ [0x128, 0xb8, 0x140, 0x150, 0x78], M'.getMem (sl V.sp o) = M.getMem (sl V.sp o))
    (e23 : r' .x23 = r .x23) (e25 : r' .x25 = r .x25) (e8 : r' .x8 = r .x8) (e24 : r' .x24 = r .x24)
    (e9 : r' .x9 = r .x9) : CF V t c r' M' := by
  obtain ⟨h128, hb8, h140, h23, h25, h8, h24, ⟨p, hp, h9, hd⟩, h78⟩ := h
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hs
  obtain ⟨s1, s2, s3, s4, s5⟩ := hs
  exact ⟨s1.trans h128, s2.trans hb8, s3.trans h140, e23.trans h23, e25.trans h25, by rw [e8, h8, s4],
    e24.trans h24, ⟨p, hp, e9.trans h9, by rw [e9]; exact hd⟩, s5.trans h78⟩

/-- **`TLp` carried to new extra blocks `Bt'`**: the base carried from the blocks before `Bt` with `Bt` to them with
`Bt'`, `TLp`'s slots kept, the words of every block in use outside `Bt` kept. -/
theorem tlp_gen {D D' t cu cl cc : Nat} {u l c : List BusBlock} {Bt Bt' : List Hole} {r r' : Reg → Word}
    {M M' : MachineState} {g : LHeap} {lv lv' : List Hole}
    (h : TLp V.env V.sp V.R0 V.m0 V.live V.τ V.rows D t cu cl cc u l c Bt r M g lv)
    (hB : ∀ X, (∀ b ∈ X, b ∉ Bt) → Frame.BaseG lay V.env V.sp V.R0 V.m0 V.live V.τ D (X ++ Bt) r M g lv →
      ∃ g', Frame.BaseG lay V.env V.sp V.R0 V.m0 V.live V.τ D' (X ++ Bt') r' M' g' lv')
    (hs : ∀ p ∈ FOT.tlpSlots, M'.getMem (sl V.sp p) = M.getMem (sl V.sp p))
    (hk : ∀ b ∈ lv, b ∉ Bt → ∀ a : Word, b.Mem a.toNat → M'.getMem a = M.getMem a) :
    ∃ g', TLp V.env V.sp V.R0 V.m0 V.live V.τ V.rows D' t cu cl cc u l c Bt' r' M' g' lv' := by
  obtain ⟨ht, bh, bT, bu, bl, bc, ⟨hB0, hF, hT⟩, hTl, hVs, hf0, hc0, hc8, hd0⟩ := h
  have hd := base_disj hB0
  have eX : bh ++ (bT ++ bu ++ bl ++ bc ++ Bt) = (bh ++ bT ++ bu ++ bl ++ bc) ++ Bt := by simp
  rw [eX] at hd hB0
  have hin : ∀ b ∈ bh ++ bT ++ bu ++ bl ++ bc, b ∈ lv := fun b hb =>
    hB0.heap.2.1.symm.subset (List.mem_append_left _ (List.mem_append_left _ hb))
  have hpos : ∀ b ∈ bh ++ bT ++ bu ++ bl ++ bc, 0 < b.size := fun b hb => by
    have := hB0.heap.1.1.2.2.1.block b (hin b hb); simp only [minSize] at this; omega
  have bk : ∀ X : List Hole, (∀ b ∈ X, b ∈ bh ++ bT ++ bu ++ bl ++ bc) → Multilinear.ExtendClaims.BK M M' X :=
    fun X hX y ⟨b, hb, hm⟩ => hk b (hin b (hX b hb)) (not_mem_of_disj hd hpos (hX b hb)) y hm
  obtain ⟨g', hB1⟩ := hB _ (fun b hb => not_mem_of_disj hd hpos hb) hB0
  have hk' : ∀ p ∈ FOT.tlpSlots, M'.getMem (sl V.sp p) = M.getMem (sl V.sp p) := hs
  simp only [FOT.tlpSlots, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hs
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := hF
  obtain ⟨bH, hbH, hbHm⟩ := FCH.hts_words hT
  have sub : ∀ q ∈ [0x100, 0x108, 0x110, 0x28, 0x40, 0x50, 0x60, 0xf8], q ∈ FOT.tlpSlots := by decide
  have sub' : ∀ q ∈ [0x118, 0x58, 0x88, 0x120, 0x130, 0x138, 0x148, 0x150], q ∈ FOT.tlpSlots := by decide
  refine ⟨g', ht, bh, bT, bu, bl, bc, ⟨by simpa only [List.append_assoc] using hB1,
    ⟨g1, g2, hs.1.trans g3, hs.2.1.trans g4, hs.2.2.1.trans g5, hs.2.2.2.1.trans g6, hs.2.2.2.2.1.trans g7⟩, ?_⟩,
    tl_keep hTl (fun q hq => hk' q (sub q hq)) (bk bT fun b hb => by simp [hb]),
    vecs_keep hVs (fun q hq => hk' q (sub' q hq)) (bk _ fun b hb => by
        simp only [List.mem_append] at hb ⊢; rcases hb with (h | h) | h <;> simp [h]),
    (hk' 0xf0 (by decide)).trans hf0, (hk' 0xc0 (by decide)).trans hc0, (hk' 0xc8 (by decide)).trans hc8, ?_⟩
  · unfold Hts
    rw [hk' 0x68 (by decide)]
    exact FCH.bufU_keep hT fun i hi => bk bh (fun b hb => by simp [hb]) _
      ⟨bH, hbH, hbHm i (by simp [hts, g2, tableLogFloorsRust] at hi; omega)⟩
  · rw [hk' 0xd0 (by decide), tP, hk' 0x108 (by decide)]
    exact hd0

/-- **`TLp` through a free of one of its extra blocks**: after `deallocate` and the `used` update, `TLp` without the
block, and the frame slots and the words of the blocks still in use kept. -/
theorem tlp_free {D t cu cl cc : Nat} {u l c : List BusBlock} {Bt : List Hole} {r : Reg → Word}
    {M : MachineState} {g : LHeap} {lv : List Hole} {b : Hole} (hO : Ok V L need)
    (h : TLp V.env V.sp V.R0 V.m0 V.live V.τ V.rows D t cu cl cc u l c Bt r M g lv) (hb : b ∈ Bt)
    {regs r1 : Reg → Word} {m1 : MachineState} (h2 : regs .x2 = V.sp)
    (h10 : (regs .x10).toNat = V.env.alloc.heap + 8) (h11 : (regs .x11).toNat = b.addr)
    (h13 : alignSize (regs .x13).toNat = b.size)
    (hf : FrameW (Alloc.Hyps.DeallocW V.env g.list regs M) M m1) (hpost : Alloc.Hyps.DeallocPost g.list regs M r1 m1)
    (hS : V.env.Static m1) (hc : m1.code = M.code) (r' : Reg → Word) (e2 : r' .x2 = V.sp) :
    ∃ g', TLp V.env V.sp V.R0 V.m0 V.live V.τ V.rows D t cu cl cc u l c (Bt.erase b) r'
        (m1.setMem 2684362760#64 (m1.getMem 2684362760#64 - r1 .x11)) g' (lv.erase b) ∧
      Frame.Kp lay V.toEnt (lv.erase b) M (m1.setMem 2684362760#64 (m1.getMem 2684362760#64 - r1 .x11)) := by
  have hC := hO.fx.ctx
  obtain ⟨_, _, _, _, _, _, ⟨hB0, -⟩, -⟩ := id h
  obtain ⟨-, -, hKp⟩ := Frame.free_post hC hB0 (b := b) (by simp [hb]) (Frame.Kp.refl lv M) h2 h10 h11 h13 hf hpost
    hS hc
  obtain ⟨g', hT⟩ := tlp_gen (Bt' := Bt.erase b) (r' := r') h (fun X hX hB => by
      have hbX : b ∉ X := fun h => hX b h hb
      obtain ⟨g', hB', -⟩ := Frame.free_post hC hB (b := b) (by simp [hb]) (Frame.Kp.refl lv M) h2 h10 h11 h13 hf
        hpost hS hc
      refine ⟨g', ?_⟩
      have := hB' r' e2 trivial
      rwa [List.erase_append_right _ hbX] at this)
    (fun o ho => hKp.1 o (by
      simp only [FOT.tlpSlots, List.mem_cons, List.not_mem_nil, or_false] at ho; show o < 0x240; omega))
    (fun c hc hn y hy => hKp.2 c ((List.mem_erase_of_ne fun e => hn (by rw [e]; exact hb)).2 hc) y hy)
  exact ⟨g', hT, hKp⟩

/-- **`TLp` through an inlined allocation** (`allocate_first_fit` into `sp + 0x160`, `used` raised) **and stores into
the new block or below `sp`**: `TLp` at `D + alignSize s` with the block as a new extra block, and the slots outside
the result's and the words of the blocks in use before kept. -/
theorem tlp_alloc (hO : Ok V L need) {D s q t cu cl cc : Nat} {u l c : List BusBlock} {Bt : List Hole}
    {r r' : Reg → Word} {M m1 M' : MachineState} {g g' : LHeap} {lv : List Hole}
    (h : TLp V.env V.sp V.R0 V.m0 V.live V.τ V.rows D t cu cl cc u l c Bt r M g lv)
    (hf1 : FrameW (fun a => StepW V.env lv V.sp a ∨ a = V.sp + 352#64 ∨ a = V.sp + 352#64 + 8 ∨
      a = V.sp + 352#64 + 16) M m1) (hs1 : V.env.Static m1)
    (hD : Auto.AllocNew V.env g lv (V.τ + D) s 8 q g'
      (m1.setMem 2684362760#64 (m1.getMem 2684362760#64 + m1.getMem (V.sp + 368#64))))
    (hf2 : FrameW (fun a => (q ≤ a.toNat ∧ a.toNat < q + alignSize s) ∨
      (V.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < V.sp.toNat))
      (m1.setMem 2684362760#64 (m1.getMem 2684362760#64 + m1.getMem (V.sp + 368#64))) M')
    (hc : M'.code = M.code) (h2 : r' .x2 = V.sp) :
    TLp V.env V.sp V.R0 V.m0 V.live V.τ V.rows (D + alignSize s) t cu cl cc u l c (Bt ++ [⟨q, alignSize s⟩]) r' M'
        g' (⟨q, alignSize s⟩ :: lv) ∧
      (∀ o, o < 0x240 → (o < 0x160 ∨ 0x178 ≤ o) → M'.getMem (sl V.sp o) = M.getMem (sl V.sp o)) ∧
      ∀ b ∈ lv, ∀ a : Word, b.Mem a.toNat → M'.getMem a = M.getMem a := by
  have hC := hO.fx.ctx
  have hfr := hC.fr
  have hae := hC.hae
  obtain ⟨_, _, _, _, _, _, ⟨hB0, -⟩, -⟩ := id h
  have hWs : WindowsH V.env V.sp M := (hO.pre.2.after hB0.code).callee (by have := hO.fr; omega)
  have hwf := hWs.winFacts
  unfold WinFacts at hwf
  have eA : (2684362760#64 : Word).toNat = V.env.alloc.heap := by rw [hae]; rfl
  have hhi := hD.hi
  have hst : V.env.Static M' := V.env.static_frameW (V.env.static_setMem hs1 (by rw [eA]; omega)) hf2
    fun a ha => by rcases ha with ⟨h1, h3⟩ | ⟨h1, h3⟩ <;> omega
  have hf2' : FrameW (fun a => (q ≤ a.toNat ∧ a.toNat < q + alignSize s) ∨ Frame.FW V.toEnt 0x160 0x160 a ∨
      (V.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < V.sp.toNat))
      (m1.setMem 2684362760#64 (m1.getMem 2684362760#64 + m1.getMem (V.sp + 368#64))) M' :=
    hf2.mono fun a ha => by rcases ha with h1 | h1; exact .inl h1; exact .inr (.inr h1)
  have hG := fun B (hB : Frame.BaseG lay V.env V.sp V.R0 V.m0 V.live V.τ D B r M g lv) =>
    Frame.allocG hC (lo := 0x20) (hi := 0x1d8) (o := 0x160) (w0 := 0x160) (w1 := 0x160) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) hB hf1 hD hf2' hst hc h2 trivial
  have hK := (hG _ hB0).2
  have hS0 : ∀ o, o < 0x240 → (o < 0x160 ∨ 0x178 ≤ o) → M'.getMem (sl V.sp o) = M.getMem (sl V.sp o) :=
    fun o h1 h3 => hK.1 o h1 (by omega)
  refine ⟨tlp_move h (N := [_]) (fun B hB => (hG B hB).1) (fun p hp => hS0 p ?_ ?_) hK.2, hS0, hK.2⟩ <;>
    simp only [FOT.tlpSlots, List.mem_cons, List.not_mem_nil, or_false] at hp <;> omega

/-- **`TLp` with one more count block**: words written only in count's buffer past its blocks, the new block at its
length owning `TLp`'s extra blocks `Bt`, which move into count's; the frame's slots kept. -/
theorem tlp_pushC (hO : Ok V L need) {D t cu cl cc : Nat} {u l c : List BusBlock} {Bt : List Hole}
    {r r' : Reg → Word} {M M' : MachineState} {g : LHeap} {lv : List Hole}
    (h : TLp V.env V.sp V.R0 V.m0 V.live V.τ V.rows D t cu cl cc u l c Bt r M g lv) (hlt : c.length < cc)
    (hf : FrameW (fun a => (M.getMem (sl V.sp 0x150)).toNat + 48 * c.length ≤ a.toNat ∧
      a.toNat < (M.getMem (sl V.sp 0x150)).toNat + 48 * c.length + 48) M M')
    (hc : M'.code = M.code) (h2 : r' .x2 = V.sp) {x : BusBlock}
    (hnew : Multilinear.ExtendClaims.BK M M' Bt →
      BusBlockAtH M' (M.getMem (sl V.sp 0x150) + BitVec.ofNat 64 (48 * c.length)) x Bt) :
    TLp V.env V.sp V.R0 V.m0 V.live V.τ V.rows D t cu cl cc u l (c ++ [x]) [] r' M' g lv ∧
      ∀ o, o < 0x240 → M'.getMem (sl V.sp o) = M.getMem (sl V.sp o) := by
  obtain ⟨ht, bh, bT, bu, bl, bc, ⟨hB0, hF, hT⟩, hTl, hVs, hf0, hc0, hc8, hd0⟩ := h
  obtain ⟨u118, u58, u88, hU, v130, hU6, v148, hU8⟩ := hVs
  obtain ⟨buf, ebs, hle, hc64, hw, hbuf, hl, he, hbl⟩ := id hU8
  have hbo := FReserve.bufH_old hbuf (by decide : 0 < 48)
  have hc0' : cc ≠ 0 := by omega
  simp only [Alloc.Hyps.oldBlocks, hc0', ite_false] at hbo
  subst hbo
  set P := M.getMem (sl V.sp 0x150) with eP
  set cb : Hole := ⟨P.toNat, alignSize (GenF.Layouts.BusBlock.byteSize * cc)⟩ with ecb
  set E := ebs.flatten with eE
  have hbl' : bc = cb :: E := by rw [hbl]; rfl
  subst hbl'
  have hA := hB0.heap.1
  have hnd0 := hB0.heap.2.1.nodup_iff.1 (canon_nodup hB0.heap.1.1.2.2.1)
  have hnd : (bh ++ (bT ++ bu ++ bl ++ cb :: E ++ Bt)).Nodup := (List.nodup_append.1 hnd0).1
  have hpm : (bh ++ (bT ++ bu ++ bl ++ cb :: E ++ Bt)).Perm (cb :: (bh ++ bT ++ bu ++ bl ++ E ++ Bt)) :=
    List.perm_iff_count.2 fun a => by simp only [List.count_append, List.count_cons]; omega
  have hcn := (List.nodup_cons.1 (hpm.nodup_iff.1 hnd)).1
  have hin : ∀ b ∈ bh ++ (bT ++ bu ++ bl ++ cb :: E ++ Bt), b ∈ lv := fun b hb =>
    hB0.heap.2.1.symm.subset (List.mem_append_left _ hb)
  have hcl : cb ∈ lv := hin cb (by simp)
  have hal := le_alignSize (GenF.Layouts.BusBlock.byteSize * cc)
  have hfc : FrameW (fun a => cb.Mem a.toNat) M M' := hf.mono fun a ha => by
    simp only [ecb, Hole.Mem, Hole.stop, GenF.Layouts.BusBlock.byteSize] at ha hal ⊢
    have := Nat.mul_le_mul_left 48 (show c.length + 1 ≤ cc by omega)
    omega
  have bk : ∀ X : List Hole, (∀ b ∈ X, b ∈ bh ++ bT ++ bu ++ bl ++ E ++ Bt) →
      Multilinear.ExtendClaims.BK M M' X := fun X hX y ⟨b, hb, hm⟩ => by
    have hbl : b ∈ lv := hin b (by have := hX b hb; simp only [List.mem_append, List.mem_cons] at this ⊢; tauto)
    have hne : b ≠ cb := fun e => hcn (e ▸ hX b hb)
    exact hfc.getMem (fun hy => store_out hA hcl hbl hne hy hm rfl)
  have hk' : ∀ p, p < 0x240 → M'.getMem (sl V.sp p) = M.getMem (sl V.sp p) := fun p hp =>
    slot_keepB hO.fx.ctx hA hcl hfc hp
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := hF
  obtain ⟨bH, hbH, hbHm⟩ := FCH.hts_words hT
  have hP : M'.getMem (sl V.sp 0x150) = P := hk' _ (by decide)
  have tk : ∀ k, k ≤ cc → (P + BitVec.ofNat 64 (48 * k)).toNat = P.toNat + 48 * k := fun k hk => by
    rw [toNat_add_ofNat]; simp only [GenF.Layouts.BusBlock.byteSize] at hw
    have := Nat.mul_le_mul_left 48 hk; omega
  have hU' : BufW GenF.Layouts.BusBlock.byteSize BusBlockAtH M' P cc (c ++ [x]) (cb :: E ++ Bt) := by
    refine bufW_pushX hU8 (by decide) hlt (fun k hk eb' hsub hel => bbEl_keep _ _ _ _ _ hel ?_ ?_ ?_)
      (hnew (bk Bt fun b hb => by simp [hb]))
    · rw [tk k (by omega)]; simp only [GenF.Layouts.BusBlock.byteSize] at hw ⊢
      have := Nat.mul_le_mul_left 48 (show k + 1 ≤ cc by omega); omega
    · intro y h1 h2
      rw [tk k (by omega)] at h1 h2
      refine hf y fun h3 => ?_
      have := Nat.mul_le_mul_left 48 (show k + 1 ≤ c.length by omega)
      omega
    · exact bk eb' fun b hb => by simp [hsub b hb]
  have hpm2 : (bh ++ (bT ++ bu ++ bl ++ cb :: E ++ Bt)).Perm (bh ++ (bT ++ bu ++ bl ++ (cb :: E ++ Bt) ++ [])) :=
    List.perm_iff_count.2 fun a => by simp only [List.count_append, List.count_cons, List.count_nil]; omega
  refine ⟨⟨ht, bh, bT, bu, bl, cb :: E ++ Bt, ⟨Frame.base_perm (Frame.base_storeB hO.fx.ctx hB0 (by simp) hfc hc
      h2 trivial) hpm2,
    ⟨g1, g2, (hk' _ (by decide)).trans g3, (hk' _ (by decide)).trans g4, (hk' _ (by decide)).trans g5,
      (hk' _ (by decide)).trans g6, (hk' _ (by decide)).trans g7⟩, ?_⟩,
    tl_keep hTl (fun q hq => hk' q (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; omega))
      (bk bT fun b hb => by simp [hb]),
    ⟨(hk' _ (by decide)).trans u118, (hk' _ (by decide)).trans u58,
      (by rw [hk' _ (by decide), hk' _ (by decide)]; exact u88),
      by rw [hk' _ (by decide)]; exact bufW_keep bbEl_keep hU (bk bu fun b hb => by simp [hb]),
      (hk' _ (by decide)).trans v130,
      by rw [hk' _ (by decide)]; exact bufW_keep bbEl_keep hU6 (bk bl fun b hb => by simp [hb]),
      (hk' _ (by decide)).trans v148, by rw [hP]; exact hU'⟩,
    (hk' _ (by decide)).trans hf0, (hk' _ (by decide)).trans hc0, (hk' _ (by decide)).trans hc8, ?_⟩, hk'⟩
  · unfold Hts
    rw [hk' 0x68 (by decide)]
    exact FCH.bufU_keep hT fun i hi => bk bh (fun b hb => by simp [hb]) _
      ⟨bH, hbH, hbHm i (by simp [hts, g2, tableLogFloorsRust] at hi; omega)⟩
  · rw [hk' 0xd0 (by decide), tP, hk' 0x108 (by decide)]
    exact hd0

/-- Count's capacity for table `t` holds its column `c`'s block. -/
theorem capC {rows : List Word} (hr : rows.length = 6) {t c : Nat} (ht : t < 6) (hc : c < ncc t) :
    (blk rows t).2.2.length + c < vcap (·.countColumns.length) (t + 1) := by
  have h1 := (blk_length rows hr t).2.2
  have h2 := vcap_ge (·.countColumns.length) (t + 1)
  rw [take_succ_tab ht, List.map_append, List.sum_append] at h2
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h2
  unfold lenC at h1
  have e : ncc t = (tab t).countColumns.length := rfl
  omega

/-- `E::ONE`'s limbs: `col`'s coefficient `g^0`. -/
theorem one_limbs : limbs (gpowRust (BitVec.ofNat 64 0)) = (1#64, 0#64) := by decide +kernel

/-- Two words at distinct offsets below `40` of `x` differ. -/
theorem off_ne {x : Word} {a b : Nat} (hx : x.toNat + 40 < 2 ^ 64) (ha : a < 40) (hb : b < 40) (hab : a ≠ b) :
    x + BitVec.ofNat 64 a ≠ x + BitVec.ofNat 64 b := fun e => by
  have := congrArg BitVec.toNat e
  rw [toNat_add_ofNat (by omega), toNat_add_ofNat (by omega)] at this
  omega

/-- **Five words stored at `x + 0` to `x + 32`**: each read back, every word outside `[x, x + 40)` kept. -/
theorem rd5 {m : MachineState} {x : Word} (hx : x.toNat + 40 < 2 ^ 64) (v0 v1 v2 v3 v4 : Word) :
    ∀ m', m' = ((((m.setMem x v0).setMem (x + 8#64) v1).setMem (x + 16#64) v2).setMem (x + 24#64) v3).setMem
      (x + 32#64) v4 →
    m'.getMem x = v0 ∧ m'.getMem (x + 8#64) = v1 ∧ m'.getMem (x + 16#64) = v2 ∧ m'.getMem (x + 24#64) = v3 ∧
      m'.getMem (x + 32#64) = v4 ∧
      ∀ y : Word, (y.toNat < x.toNat ∨ x.toNat + 40 ≤ y.toNat) → m'.getMem y = m.getMem y := by
  rintro m' rfl
  have n0 : ∀ b, 0 < b → b < 40 → x ≠ x + BitVec.ofNat 64 b := fun b h1 h3 => by
    have := off_ne (a := 0) (b := b) hx (by omega) h3 (by omega); rwa [BitVec.add_zero] at this
  have ny : ∀ y : Word, (y.toNat < x.toNat ∨ x.toNat + 40 ≤ y.toNat) → ∀ b, b < 40 → y ≠ x + BitVec.ofNat 64 b :=
    fun y hy b hb e => by rw [e, toNat_add_ofNat (by omega)] at hy; omega
  refine ⟨?_, ?_, ?_, ?_, MachineState.getMem_setMem_eq, fun y hy => ?_⟩
  · rw [MachineState.getMem_setMem_ne (n0 32 (by omega) (by omega)), MachineState.getMem_setMem_ne (n0 24 (by omega)
      (by omega)), MachineState.getMem_setMem_ne (n0 16 (by omega) (by omega)),
      MachineState.getMem_setMem_ne (n0 8 (by omega) (by omega)), MachineState.getMem_setMem_eq]
  · rw [MachineState.getMem_setMem_ne (off_ne hx (by omega) (by omega) (by omega)),
      MachineState.getMem_setMem_ne (off_ne hx (by omega) (by omega) (by omega)),
      MachineState.getMem_setMem_ne (off_ne hx (by omega) (by omega) (by omega)), MachineState.getMem_setMem_eq]
  · rw [MachineState.getMem_setMem_ne (off_ne hx (by omega) (by omega) (by omega)),
      MachineState.getMem_setMem_ne (off_ne hx (by omega) (by omega) (by omega)), MachineState.getMem_setMem_eq]
  · rw [MachineState.getMem_setMem_ne (off_ne hx (by omega) (by omega) (by omega)), MachineState.getMem_setMem_eq]
  · have h0 : y ≠ x := fun e => by rw [e] at hy; omega
    rw [MachineState.getMem_setMem_ne (ny y hy 32 (by omega)), MachineState.getMem_setMem_ne (ny y hy 24 (by omega)),
      MachineState.getMem_setMem_ne (ny y hy 16 (by omega)), MachineState.getMem_setMem_ne (ny y hy 8 (by omega)),
      MachineState.getMem_setMem_ne h0]

/-- **Three words stored at `x + 0` to `x + 16`**: each read back, every word outside `[x, x + 24)` kept. -/
theorem rd3 {m : MachineState} {x : Word} (hx : x.toNat + 40 < 2 ^ 64) (v0 v1 v2 : Word) :
    ∀ m', m' = ((m.setMem x v0).setMem (x + 8#64) v1).setMem (x + 16#64) v2 →
    m'.getMem x = v0 ∧ m'.getMem (x + 8#64) = v1 ∧ m'.getMem (x + 16#64) = v2 ∧
      ∀ y : Word, (y.toNat < x.toNat ∨ x.toNat + 24 ≤ y.toNat) → m'.getMem y = m.getMem y := by
  rintro m' rfl
  have n0 : ∀ b, 0 < b → b < 40 → x ≠ x + BitVec.ofNat 64 b := fun b h1 h3 => by
    have := off_ne (a := 0) (b := b) hx (by omega) h3 (by omega); rwa [BitVec.add_zero] at this
  have ny : ∀ y : Word, (y.toNat < x.toNat ∨ x.toNat + 24 ≤ y.toNat) → ∀ b, b < 24 → y ≠ x + BitVec.ofNat 64 b :=
    fun y hy b hb e => by rw [e, toNat_add_ofNat (by omega)] at hy; omega
  refine ⟨?_, ?_, MachineState.getMem_setMem_eq, fun y hy => ?_⟩
  · rw [MachineState.getMem_setMem_ne (n0 16 (by omega) (by omega)),
      MachineState.getMem_setMem_ne (n0 8 (by omega) (by omega)), MachineState.getMem_setMem_eq]
  · rw [MachineState.getMem_setMem_ne (off_ne hx (by omega) (by omega) (by omega)), MachineState.getMem_setMem_eq]
  · have h0 : y ≠ x := fun e => by rw [e] at hy; omega
    rw [MachineState.getMem_setMem_ne (ny y hy 16 (by omega)), MachineState.getMem_setMem_ne (ny y hy 8 (by omega)),
      MachineState.getMem_setMem_ne h0]

/-- **An allocator call keeps the words of the blocks in use** (its write set misses them). -/
theorem m1_live (hO : Ok V L need) {M m1 : MachineState} {g : LHeap} {lv : List Hole}
    (hA : AllocAt V.env.alloc M g lv)
    (hf1 : FrameW (fun a => StepW V.env lv V.sp a ∨ a = V.sp + 352#64 ∨ a = V.sp + 352#64 + 8 ∨
      a = V.sp + 352#64 + 16) M m1) {b : Hole} (hb : b ∈ lv) {a : Word} (ha : b.Mem a.toNat) :
    m1.getMem a = M.getMem a := by
  have hC := hO.fx.ctx
  have hfr := hO.fr
  have hbh := Frame.blk_heap hC hA hb
  have hss := V.env.stat_le_stack
  have ha' := ha
  simp only [Hole.Mem, Hole.stop] at ha'
  refine hf1 a fun h => ?_
  rcases h with h | h | h | h
  · rcases Frame.stepW_img hC h with h1 | h1 | ⟨-, -, h1⟩
    · omega
    · omega
    · exact h1 b hb ha
  all_goals subst h; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, show (8 : Word).toNat = 8 from rfl,
    show (16 : Word).toNat = 16 from rfl] at ha'; omega

/-- `col`'s monomial and term, the blocks freed after the clone: the term at `s10`, its monomial's pointer its second
word. -/
abbrev b12 (r : Reg → Word) (M : MachineState) : List Hole :=
  [⟨(M.getMem (r .x26 + 8#64)).toNat, alignSize 8⟩, ⟨(r .x26).toNat, alignSize 40⟩]

/-- **`col`'s term at `s10`**: its monomial `[l]` (capacity `1`, the pointer, length `1`), the coefficient `(1, 0)`. -/
def TB (t c : Nat) (r : Reg → Word) (M : MachineState) : Prop :=
  M.getMem (M.getMem (r .x26 + 8#64)) = BitVec.ofNat 64 (cl t c) ∧ M.getMem (r .x26) = 1#64 ∧
    M.getMem (r .x26 + 16#64) = 1#64 ∧ M.getMem (r .x26 + 24#64) = 1#64 ∧ M.getMem (r .x26 + 32#64) = 0#64

/-- `TB` and its blocks kept by the words of those blocks. -/
theorem tb_keep {t c : Nat} {r r' : Reg → Word} {M M' : MachineState} (h : TB t c r M)
    (hx : (r .x26).toNat + 40 < 2 ^ 64)
    (hk : ∀ b ∈ b12 r M, ∀ a : Word, b.Mem a.toNat → M'.getMem a = M.getMem a) (e26 : r' .x26 = r .x26) :
    TB t c r' M' ∧ b12 r' M' = b12 r M := by
  have h40 := le_alignSize 40
  have h8 := le_alignSize 8
  have k2 : ∀ o, o < 40 → M'.getMem (r .x26 + BitVec.ofNat 64 o) = M.getMem (r .x26 + BitVec.ofNat 64 o) :=
    fun o ho => hk ⟨(r .x26).toNat, alignSize 40⟩ (by simp) _ (by
      simp only [Hole.Mem, Hole.stop]; rw [toNat_add_ofNat (by omega)]; omega)
  have k0 : M'.getMem (r .x26) = M.getMem (r .x26) := by simpa using k2 0 (by omega)
  have e8 := k2 8 (by omega)
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  simp only [TB, b12, e26]
  refine ⟨⟨?_, k0.trans h2, (k2 16 (by omega)).trans h3, (k2 24 (by omega)).trans h4, (k2 32 (by omega)).trans h5⟩,
    by simp only [e8]⟩
  rw [e8, hk ⟨(M.getMem (r .x26 + 8#64)).toNat, alignSize 8⟩ (by simp) _ (by simp only [Hole.Mem, Hole.stop]; omega),
    h1]

/-- **Label 621**: `CK` with `col`'s monomial `[l]` (one word at `s2`) as the extra block. -/
def S1242 (V : Ent) (D t c : Nat) (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  CK V D t c [⟨(r .x18).toNat, alignSize 8⟩] r M g lv ∧ M.getMem (r .x18) = BitVec.ofNat 64 (cl t c) ∧
    r .x20 = 0xa0002008#64 ∧ r .x21 = 0xa0002010#64

set_option rv_sym.heap true in
/-- **Labels 606 to 620**: column `l` read from the static data, `col`'s monomial (`8` bytes, `allocate_first_fit`
into `sp + 0x160`, `halt` on `Err`, the part's stop), `used` raised, `l` stored. -/
theorem segA1 (hO : Ok V L need) {D t c : Nat} (hS : Stops V (D + alignSize 8))
    (k : ∀ r M g lv, S1242 V (D + alignSize 8) t c r M g lv → At V 1242 r M) : From V (V.on CC D t c) 1212 := by
  intro r M g lv hCC
  obtain ⟨⟨hcc, hT, hF⟩, h20, h21⟩ := cc_ck hCC
  obtain ⟨ht, bh, bT, bu, bl, bc, ⟨hB, -, -⟩, hTl, -⟩ := id hT
  have hCx := hO.fx.ctx
  have hp := hCx.hp
  have hL := hO.fx.hL
  have hAl := hO.fx.hA
  have hfr := hCx.fr
  have h2 := hB.hsp
  have hae := hCx.hae
  have eA : (2684362760#64 : Word).toNat = V.env.alloc.heap := by rw [hae]; rfl
  have ha := hO.callees.aff.site hae (g := g) (lv := lv) hB.heap.2.2.2 eA
  have hH := hO.callees.halt
  have hA' := AllocAtS.intro hB.heap.1
  have hWt : WindowsH V.env V.top M := hO.pre.2.after hB.code
  have hWs : WindowsH V.env V.sp M := hWt.callee (by omega)
  obtain ⟨a1, a2, a3, a4⟩ := Rv64mc.ProofF.Auto.allocFacts V.env hWs
  have e0 : (V.sp + 352#64).toNat = V.sp.toNat + 0x160 := toNat_add_ofNat (by omega)
  have e8 : (V.sp + 360#64).toNat = (V.sp + 352#64).toNat + 8 := by rw [toNat_add_ofNat (by omega), e0]
  have e16 : (V.sp + 368#64).toNat = (V.sp + 352#64).toNat + 16 := by rw [toNat_add_ofNat (by omega), e0]
  have hd9 : (r .x9, BitVec.ofNat 64 (cl t c)) ∈ V.env.data := by
    obtain ⟨-, -, -, -, -, -, -, ⟨p, -, -, hd⟩, -⟩ := hF
    simpa using hd 0 (by omega)
  have hl9 : M.getMem (r .x9) = BitVec.ofNat 64 (cl t c) := V.env.static_data _ hB.static _ hd9
  unfold At Frame.At
  have hR := And.intro h2 (And.intro h20 h21)
  rv_introT hR
  rv_symTH hp stop [1242] with [hL, hAl] using [ha, hH]
  · exact (hWt.data_ok _ hd9).1
  · exact (hWt.data_ok _ hd9).2
  · exact hB.static
  · intro fr st r' m' h10 hacc
    have hn := AffErr.of_eq hret1_16 e8 hc
    refine hS fr st r' m' ⟨h10, fun hr => galloc_none_not_room hB.heap.1.1 hB.heap.2.2.2 (by decide) hn ?_⟩ hacc
    unfold Room at hr ⊢
    simp only [show (8#64 : Word).toNat = 8 from rfl]
    omega
  all_goals
    obtain ⟨q, g', hN⟩ := AffNew.of_ne hret1_16 e8 (by assumption)
    have hq := hN.ptr (V.sp + 352#64) rfl
    have hD := hN.done (V.sp + 368#64) e16
    simp only [show (8#64 : Word).toNat = 8 from rfl] at hD
    have hlo := hD.lo
    have hhi := hD.hi
    have hal := le_alignSize 8
  · exact hWs.heap (by omega) (by omega)
  · rw [hq]; exact hD.al8
  · exact hWs.noCodeAt_of_code (by simp only [MachineState.code_setMem, hret1_17]) (hWs.heap (by omega) (by omega))
      (by decide)
  have hblk : q ≤ (MachineState.getMem m1 (V.sp + 352#64)).toNat ∧
      (MachineState.getMem m1 (V.sp + 352#64)).toNat < q + alignSize 8 := by omega
  obtain ⟨hT1, hS1, -⟩ := tlp_alloc hO hT hret1_14 hret1_15 hD ((FrameW.refl _ _).setMem (.inl hblk))
    (by simp only [MachineState.code_setMem, hret1_17]) (Tactic.rf_get_x2 ..)
  apply k _ _ g' _
  refine ⟨⟨hcc, ?_, cf_keep hF (fun o ho => hS1 o ?_ ?_) (Tactic.rf_get_x23 ..) (Tactic.rf_get_x25 ..)
    (Tactic.rf_get_x8 ..) (Tactic.rf_get_x24 ..) (Tactic.rf_get_x9 ..)⟩, ?_, Tactic.rf_get_x20 ..,
    Tactic.rf_get_x21 ..⟩
  · rw [Tactic.rf_get_x18, hq]; simpa only [List.nil_append] using hT1
  all_goals try (simp only [List.mem_cons, List.not_mem_nil, or_false] at ho; omega)
  rw [Tactic.rf_get_x18, MachineState.getMem_setMem_eq, hl9]

/-- **Label 640**: `CK` with `col`'s monomial and its term (`40` bytes at `s10`: the monomial's capacity `1`, pointer
and length `1`, the coefficient `(1, 0)`) as the extra blocks. -/
def S1280 (V : Ent) (D t c : Nat) (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  CK V D t c (b12 r M) r M g lv ∧ TB t c r M ∧ r .x20 = 0xa0002008#64 ∧ r .x21 = 0xa0002010#64

set_option rv_sym.heap true in
/-- **Labels 621 to 639**: `col`'s term (`40` bytes, `allocate_first_fit`, `halt` on `Err`, the part's stop), `used`
raised, the term's words stored. -/
theorem segA2 (hO : Ok V L need) {D t c : Nat} (hS : Stops V (D + alignSize 40))
    (k : ∀ r M g lv, S1280 V (D + alignSize 40) t c r M g lv → At V 1280 r M) :
    ∀ r M g lv, S1242 V D t c r M g lv → At V 1242 r M := by
  intro r M g lv ⟨⟨hcc, hT, hF⟩, hl, h20, h21⟩
  obtain ⟨ht, bh, bT, bu, bl, bc, ⟨hB, -, -⟩, hTl, -⟩ := id hT
  have hCx := hO.fx.ctx
  have hp := hCx.hp
  have hL := hO.fx.hL
  have hAl := hO.fx.hA
  have hfr := hCx.fr
  have h2 := hB.hsp
  have hae := hCx.hae
  have eA : (2684362760#64 : Word).toNat = V.env.alloc.heap := by rw [hae]; rfl
  have ha := hO.callees.aff.site hae (g := g) (lv := lv) hB.heap.2.2.2 eA
  have hH := hO.callees.halt
  have hA' := AllocAtS.intro hB.heap.1
  have hWt : WindowsH V.env V.top M := hO.pre.2.after hB.code
  have hWs : WindowsH V.env V.sp M := hWt.callee (by omega)
  obtain ⟨a1, a2, a3, a4⟩ := Rv64mc.ProofF.Auto.allocFacts V.env hWs
  have e0 : (V.sp + 352#64).toNat = V.sp.toNat + 0x160 := toNat_add_ofNat (by omega)
  have e8 : (V.sp + 360#64).toNat = (V.sp + 352#64).toNat + 8 := by rw [toNat_add_ofNat (by omega), e0]
  have e16 : (V.sp + 368#64).toNat = (V.sp + 352#64).toNat + 16 := by rw [toNat_add_ofNat (by omega), e0]
  unfold At Frame.At
  have hR := And.intro h2 (And.intro h20 h21)
  rv_introT hR
  rv_symTH hp stop [1280] with [hL, hAl] using [ha, hH]
  · exact hB.static
  · intro fr st r' m' h10 hacc
    have hn := AffErr.of_eq hret1_16 e8 hc
    refine hS fr st r' m' ⟨h10, fun hr => galloc_none_not_room hB.heap.1.1 hB.heap.2.2.2 (by decide) hn ?_⟩ hacc
    unfold Room at hr ⊢
    simp only [show (40#64 : Word).toNat = 40 from rfl]
    omega
  all_goals
    obtain ⟨q, g', hN⟩ := AffNew.of_ne hret1_16 e8 (by assumption)
    have hq := hN.ptr (V.sp + 352#64) rfl
    have hD := hN.done (V.sp + 368#64) e16
    simp only [show (40#64 : Word).toNat = 40 from rfl, show (8#64 : Word).toNat = 8 from rfl] at hD
    have hlo := hD.lo
    have hhi := hD.hi
    have hal8 := hD.al8
    have hal := le_alignSize 40
    have t8 : (MachineState.getMem m1 (V.sp + 352#64) + 8#64).toNat = q + 8 := by rw [toNat_add_ofNat (by omega), hq]
    have t16 : (MachineState.getMem m1 (V.sp + 352#64) + 16#64).toNat = q + 16 := by
      rw [toNat_add_ofNat (by omega), hq]
    have t24 : (MachineState.getMem m1 (V.sp + 352#64) + 24#64).toNat = q + 24 := by
      rw [toNat_add_ofNat (by omega), hq]
    have t32 : (MachineState.getMem m1 (V.sp + 352#64) + 32#64).toNat = q + 32 := by
      rw [toNat_add_ofNat (by omega), hq]
    have hc1 : ∀ M' : MachineState, M'.code = m1.code → M'.code = M.code := fun M' h => h.trans hret1_17
  all_goals try first
    | exact hWs.heap (by omega) (by omega)
    | omega
  all_goals try (side_head noCodeAt =>
    exact hWs.noCodeAt_of_code (hc1 _ (by simp only [MachineState.code_setMem])) (hWs.heap (by omega) (by omega))
      (by decide))
  have mb : ∀ y : Word, y.toNat = q ∨ y.toNat = q + 8 ∨ y.toNat = q + 16 ∨ y.toNat = q + 24 ∨ y.toNat = q + 32 →
      (q ≤ y.toNat ∧ y.toNat < q + alignSize 40) ∨ (V.env.stackLimit.toNat ≤ y.toNat ∧ y.toNat < V.sp.toNat) :=
    fun y hy => .inl (by omega)
  have hb1 : (⟨(r .x18).toNat, alignSize 8⟩ : Hole) ∈ lv := hB.heap.2.1.symm.subset (List.mem_append_left _ (by simp))
  have hQ40 : (MachineState.getMem m1 (V.sp + 352#64)).toNat + 40 < 2 ^ 64 := by omega
  obtain ⟨r0, r8, r16, r24, r32, -⟩ := rd5 hQ40 (m := MachineState.setMem m1 2684362760#64
    (MachineState.getMem m1 2684362760#64 + MachineState.getMem m1 (V.sp + 368#64))) 1#64 (r .x18) 1#64 1#64 0#64 _ rfl
  obtain ⟨hT1, hS1, hk1⟩ := tlp_alloc hO hT hret1_14 hret1_15 hD (((((((FrameW.refl _ _).setMem (mb _ (.inl hq))).setMem
    (mb _ (.inr (.inl t8)))).setMem (mb _ (.inr (.inr (.inl t16))))).setMem
    (mb _ (.inr (.inr (.inr (.inl t24)))))).setMem
    (mb _ (.inr (.inr (.inr (.inr t32))))))) (hc1 _ (by simp only [MachineState.code_setMem])) (Tactic.rf_get_x2 ..)
  apply k _ _ g' _
  refine ⟨⟨hcc, ?_, cf_keep hF (fun o ho => hS1 o ?_ ?_) (Tactic.rf_get_x23 ..) (Tactic.rf_get_x25 ..)
    (Tactic.rf_get_x8 ..) (Tactic.rf_get_x24 ..) (Tactic.rf_get_x9 ..)⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, Tactic.rf_get_x20 ..,
    Tactic.rf_get_x21 ..⟩
  · rw [b12, Tactic.rf_get_x26, r8, hq]; simpa only [List.singleton_append] using hT1
  all_goals try (simp only [List.mem_cons, List.not_mem_nil, or_false] at ho; omega)
  all_goals rw [Tactic.rf_get_x26]
  · rw [r8, hk1 _ hb1 _ (by simp only [Hole.Mem, Hole.stop]; have := le_alignSize 8; omega), hl]
  · exact r0
  · exact r16
  · exact r24
  · exact r32

/-- **Label 654**: `S1280`'s blocks and the clone's forms' buffer (`24` bytes at `s6`) as the extra blocks, the
allocator's static in `s2`. -/
def S1308 (V : Ent) (D t c : Nat) (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  CK V D t c (b12 r M ++ [⟨(r .x22).toNat, alignSize 24⟩]) r M g lv ∧ TB t c r M ∧ r .x18 = 0xa0002008#64 ∧
    r .x20 = 0xa0002008#64 ∧ r .x21 = 0xa0002010#64

set_option rv_sym.heap true in
/-- **Labels 640 to 653**: the clone's forms' buffer (`24` bytes, `allocate_first_fit`, `halt` on `Err`, the part's
stop), `used` raised. -/
theorem segA3 (hO : Ok V L need) {D t c : Nat} (hS : Stops V (D + alignSize 24))
    (k : ∀ r M g lv, S1308 V (D + alignSize 24) t c r M g lv → At V 1308 r M) :
    ∀ r M g lv, S1280 V D t c r M g lv → At V 1280 r M := by
  intro r M g lv ⟨⟨hcc, hT, hF⟩, hTB, h20, h21⟩
  obtain ⟨ht, bh, bT, bu, bl, bc, ⟨hB, -, -⟩, hTl, -⟩ := id hT
  have hCx := hO.fx.ctx
  have hp := hCx.hp
  have hL := hO.fx.hL
  have hAl := hO.fx.hA
  have hfr := hCx.fr
  have h2 := hB.hsp
  have hae := hCx.hae
  have eA : (2684362760#64 : Word).toNat = V.env.alloc.heap := by rw [hae]; rfl
  have ha := hO.callees.aff.site hae (g := g) (lv := lv) hB.heap.2.2.2 eA
  have hH := hO.callees.halt
  have hA' := AllocAtS.intro hB.heap.1
  have hWt : WindowsH V.env V.top M := hO.pre.2.after hB.code
  have hWs : WindowsH V.env V.sp M := hWt.callee (by omega)
  obtain ⟨a1, a2, a3, a4⟩ := Rv64mc.ProofF.Auto.allocFacts V.env hWs
  have e0 : (V.sp + 352#64).toNat = V.sp.toNat + 0x160 := toNat_add_ofNat (by omega)
  have e8 : (V.sp + 360#64).toNat = (V.sp + 352#64).toNat + 8 := by rw [toNat_add_ofNat (by omega), e0]
  have e16 : (V.sp + 368#64).toNat = (V.sp + 352#64).toNat + 16 := by rw [toNat_add_ofNat (by omega), e0]
  have hb2 : (⟨(r .x26).toNat, alignSize 40⟩ : Hole) ∈ lv :=
    hB.heap.2.1.symm.subset (List.mem_append_left _ (by simp))
  have hbd := Frame.blk_bd hCx hB.heap.1 hb2
  dsimp only at hbd
  have hx26 : (r .x26).toNat + 40 < 2 ^ 64 := by have := le_alignSize 40; omega
  unfold At Frame.At
  have hR := And.intro h2 (And.intro h20 h21)
  rv_introT hR
  rv_symTH hp stop [1308] with [hL, hAl] using [ha, hH]
  · exact hB.static
  · intro fr st r' m' h10 hacc
    have hn := AffErr.of_eq hret1_16 e8 hc
    refine hS fr st r' m' ⟨h10, fun hr => galloc_none_not_room hB.heap.1.1 hB.heap.2.2.2 (by decide) hn ?_⟩ hacc
    unfold Room at hr ⊢
    simp only [show (24#64 : Word).toNat = 24 from rfl]
    omega
  obtain ⟨q, g', hN⟩ := AffNew.of_ne hret1_16 e8 (by assumption)
  have hq := hN.ptr (V.sp + 352#64) rfl
  have hD := hN.done (V.sp + 368#64) e16
  simp only [show (24#64 : Word).toNat = 24 from rfl, show (8#64 : Word).toNat = 8 from rfl] at hD
  have hlo := hD.lo
  have hhi := hD.hi
  have hal8 := hD.al8
  have hal := le_alignSize 24
  have hc1 : ∀ M' : MachineState, M'.code = m1.code → M'.code = M.code := fun M' h => h.trans hret1_17
  obtain ⟨hT1, hS1, hk1⟩ := tlp_alloc hO hT hret1_14 hret1_15 hD (FrameW.refl _ _) (hc1 _ rfl) (Tactic.rf_get_x2 ..)
  obtain ⟨hTB', eb⟩ := tb_keep hTB hx26 (fun b hb => hk1 b (hB.heap.2.1.symm.subset (List.mem_append_left _ (by
    simp only [b12, List.mem_cons, List.not_mem_nil, or_false] at hb ⊢; rcases hb with rfl | rfl <;> simp))))
    (Tactic.rf_get_x26 ..)
  apply k _ _ g' _
  refine ⟨⟨hcc, ?_, cf_keep hF (fun o ho => hS1 o ?_ ?_) (Tactic.rf_get_x23 ..) (Tactic.rf_get_x25 ..)
    (Tactic.rf_get_x8 ..) (Tactic.rf_get_x24 ..) (Tactic.rf_get_x9 ..)⟩, hTB', Tactic.rf_get_x18 ..,
    Tactic.rf_get_x20 .., Tactic.rf_get_x21 ..⟩
  · rw [eb, Tactic.rf_get_x22, hq]; exact hT1
  all_goals simp only [List.mem_cons, List.not_mem_nil, or_false] at ho; omega

/-- **Label 669**: `S1308`'s blocks and the clone's terms' buffer (`40` bytes at `s4`), the monomial's length `1` in
`s5`. -/
def S1338 (V : Ent) (D t c : Nat) (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  CK V D t c (b12 r M ++ [⟨(r .x22).toNat, alignSize 24⟩, ⟨(r .x20).toNat, alignSize 40⟩]) r M g lv ∧
    TB t c r M ∧ r .x21 = 1#64

set_option rv_sym.heap true in
/-- **Labels 654 to 668**: the clone's terms' buffer (`40` bytes, `allocate_first_fit`, `halt` on `Err`, the part's
stop), `used` raised, the monomial's length `1` read (so 691 is not taken). -/
theorem segA4 (hO : Ok V L need) {D t c : Nat} (hS : Stops V (D + alignSize 40))
    (k : ∀ r M g lv, S1338 V (D + alignSize 40) t c r M g lv → At V 1338 r M) :
    ∀ r M g lv, S1308 V D t c r M g lv → At V 1308 r M := by
  intro r M g lv ⟨⟨hcc, hT, hF⟩, hTB, h18, h20, h21⟩
  obtain ⟨ht, bh, bT, bu, bl, bc, ⟨hB, -, -⟩, hTl, -⟩ := id hT
  have hCx := hO.fx.ctx
  have hp := hCx.hp
  have hL := hO.fx.hL
  have hAl := hO.fx.hA
  have hfr := hCx.fr
  have h2 := hB.hsp
  have hae := hCx.hae
  have eA : (2684362760#64 : Word).toNat = V.env.alloc.heap := by rw [hae]; rfl
  have ha := hO.callees.aff.site hae (g := g) (lv := lv) hB.heap.2.2.2 eA
  have hH := hO.callees.halt
  have hA' := AllocAtS.intro hB.heap.1
  have hWt : WindowsH V.env V.top M := hO.pre.2.after hB.code
  have hWs : WindowsH V.env V.sp M := hWt.callee (by omega)
  obtain ⟨a1, a2, a3, a4⟩ := Rv64mc.ProofF.Auto.allocFacts V.env hWs
  have e0 : (V.sp + 352#64).toNat = V.sp.toNat + 0x160 := toNat_add_ofNat (by omega)
  have e8 : (V.sp + 360#64).toNat = (V.sp + 352#64).toNat + 8 := by rw [toNat_add_ofNat (by omega), e0]
  have e16 : (V.sp + 368#64).toNat = (V.sp + 352#64).toNat + 16 := by rw [toNat_add_ofNat (by omega), e0]
  have hb2 : (⟨(r .x26).toNat, alignSize 40⟩ : Hole) ∈ lv :=
    hB.heap.2.1.symm.subset (List.mem_append_left _ (by simp))
  have hbd := Frame.blk_bd hCx hB.heap.1 hb2
  dsimp only at hbd
  have hx26 : (r .x26).toNat + 40 < 2 ^ 64 := by have := le_alignSize 40; omega
  unfold At Frame.At
  have hR := And.intro h2 (And.intro h18 (And.intro h20 h21))
  have t16 : (r .x26 + 16#64).toNat = (r .x26).toNat + 16 := toNat_add_ofNat (by omega)
  rv_introT hR
  rv_symTH hp stop [1338, 1382] with [hL, hAl] using [ha, hH]
  · exact hB.static
  · intro fr st r' m' h10 hacc
    have hn := AffErr.of_eq hret1_16 e8 hc
    refine hS fr st r' m' ⟨h10, fun hr => galloc_none_not_room hB.heap.1.1 hB.heap.2.2.2 (by decide) hn ?_⟩ hacc
    unfold Room at hr ⊢
    simp only [show (40#64 : Word).toNat = 40 from rfl]
    omega
  all_goals have e16' : MachineState.getMem m1 (r .x26 + 16#64) = 1#64 :=
    (m1_live hO hB.heap.1 hret1_14 hb2 (by
      have := le_alignSize 40
      simp only [Hole.Mem, Hole.stop]; rw [toNat_add_ofNat (by omega)]; omega)).trans hTB.2.2.1
  all_goals try (rw [e16'] at hc; exact absurd hc (by decide))
  obtain ⟨q, g', hN⟩ := AffNew.of_ne hret1_16 e8 (by assumption)
  have hq := hN.ptr (V.sp + 352#64) rfl
  have hD := hN.done (V.sp + 368#64) e16
  simp only [show (40#64 : Word).toNat = 40 from rfl, show (8#64 : Word).toNat = 8 from rfl] at hD
  have hlo := hD.lo
  have hhi := hD.hi
  have hal8 := hD.al8
  have hal := le_alignSize 40
  have hc1 : ∀ M' : MachineState, M'.code = m1.code → M'.code = M.code := fun M' h => h.trans hret1_17
  obtain ⟨hT1, hS1, hk1⟩ := tlp_alloc hO hT hret1_14 hret1_15 hD (FrameW.refl _ _) (hc1 _ rfl) (Tactic.rf_get_x2 ..)
  obtain ⟨hTB', eb⟩ := tb_keep hTB hx26 (fun b hb => hk1 b (hB.heap.2.1.symm.subset (List.mem_append_left _ (by
    simp only [b12, List.mem_cons, List.not_mem_nil, or_false] at hb ⊢; rcases hb with rfl | rfl <;> simp))))
    (Tactic.rf_get_x26 ..)
  apply k _ _ g' _
  refine ⟨⟨hcc, ?_, cf_keep hF (fun o ho => hS1 o ?_ ?_) (Tactic.rf_get_x23 ..) (Tactic.rf_get_x25 ..)
    (Tactic.rf_get_x8 ..) (Tactic.rf_get_x24 ..) (Tactic.rf_get_x9 ..)⟩, hTB', ?_⟩
  · rw [eb, Tactic.rf_get_x22, Tactic.rf_get_x20, hq]; simpa only [List.append_assoc, List.singleton_append] using hT1
  all_goals try (simp only [List.mem_cons, List.not_mem_nil, or_false] at ho; omega)
  rw [Tactic.rf_get_x21, e16']

/-- **`TLp`'s extra blocks** are distinct and in use. -/
theorem tlp_nd {D t cu cl cc : Nat} {u l c : List BusBlock} {Bt : List Hole} {r : Reg → Word} {M : MachineState}
    {g : LHeap} {lv : List Hole} (h : TLp V.env V.sp V.R0 V.m0 V.live V.τ V.rows D t cu cl cc u l c Bt r M g lv) :
    Bt.Nodup ∧ ∀ b ∈ Bt, b ∈ lv := by
  obtain ⟨-, bh, bT, bu, bl, bc, ⟨hB0, -⟩, -⟩ := h
  have hnd0 := hB0.heap.2.1.nodup_iff.1 (canon_nodup hB0.heap.1.1.2.2.1)
  have hnd : (bh ++ (bT ++ bu ++ bl ++ bc ++ Bt)).Nodup := (List.nodup_append.1 hnd0).1
  exact ⟨(List.nodup_append.1 (List.nodup_append.1 hnd).2.1).2.1, fun b hb =>
    hB0.heap.2.1.symm.subset (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ hb)))⟩

/-- **Two distinct blocks in use** do not overlap. -/
theorem lv_dj {env : EnvH} {M : MachineState} {g : LHeap} {lv : List Hole} (hA : AllocAt env.alloc M g lv)
    {b c : Hole} (hb : b ∈ lv) (hc : c ∈ lv) (hne : b ≠ c) : b.addr + b.size ≤ c.addr ∨ c.addr + c.size ≤ b.addr := by
  have h1 : lv.Pairwise Disj := (List.pairwise_append.1 hA.1.2.2.1.disj).2.1
  have : Std.Symm Disj := ⟨fun _ _ h => Disj.symm h⟩
  have := h1.forall hb hc hne
  simpa only [Disj, Hole.stop] using this

/-- The clone's words: its forms' buffer at `a22` (`1`, `a20`, `1`), the terms' buffer at `a20` (`1`, `a19`, `1`,
`1`, `0`), the monomial's word `l` at `a19`. -/
def CW (M : MachineState) (a22 a20 a19 : Word) (l : Nat) : Prop :=
  M.getMem a22 = 1#64 ∧ M.getMem (a22 + 8#64) = a20 ∧ M.getMem (a22 + 16#64) = 1#64 ∧
    M.getMem a20 = 1#64 ∧ M.getMem (a20 + 8#64) = a19 ∧ M.getMem (a20 + 16#64) = 1#64 ∧
    M.getMem (a20 + 24#64) = 1#64 ∧ M.getMem (a20 + 32#64) = 0#64 ∧ M.getMem a19 = BitVec.ofNat 64 l

/-- **Label 704**: the clone's three blocks (forms' buffer at `s6`, terms' buffer at `s4`, monomial at `s3`) after
`col`'s two, their words (`CW`), the term's monomial capacity `1` in `a3`. -/
def S1408 (V : Ent) (D t c : Nat) (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  CK V D t c (b12 r M ++ [⟨(r .x22).toNat, alignSize 24⟩, ⟨(r .x20).toNat, alignSize 40⟩,
    ⟨(r .x19).toNat, alignSize 8⟩]) r M g lv ∧ CW M (r .x22) (r .x20) (r .x19) (cl t c) ∧ r .x13 = 1#64

set_option maxHeartbeats 330000 in
set_option rv_sym.heap true in
/-- **Labels 669 to 703**: the clone's monomial (`8` bytes, `allocate_first_fit`, `halt` on `Err`, the part's stop),
`used` raised, `l` copied in by `memcpy`, the term stored in the terms' buffer and the form in the forms'. -/
theorem segA5 (hO : Ok V L need) {D t c : Nat} (hS : Stops V (D + alignSize 8))
    (k : ∀ r M g lv, S1408 V (D + alignSize 8) t c r M g lv → At V 1408 r M) :
    ∀ r M g lv, S1338 V D t c r M g lv → At V 1338 r M := by
  intro r M g lv ⟨⟨hcc, hT, hF⟩, hTB, h21⟩
  obtain ⟨ht, bh, bT, bu, bl, bc, ⟨hB, -, -⟩, hTl, -, hf0, -⟩ := id hT
  have hCx := hO.fx.ctx
  have hp := hCx.hp
  have hL := hO.fx.hL
  have hAl := hO.fx.hA
  have hfr := hCx.fr
  have h2 := hB.hsp
  have hae := hCx.hae
  have eA : (2684362760#64 : Word).toNat = V.env.alloc.heap := by rw [hae]; rfl
  have ha := hO.callees.aff.site hae (g := g) (lv := lv) hB.heap.2.2.2 eA
  have hH := hO.callees.halt
  obtain ⟨nM, hmc, hnM⟩ := hO.callees.memcpy
  have hA' := AllocAtS.intro hB.heap.1
  have hWt : WindowsH V.env V.top M := hO.pre.2.after hB.code
  have hWs : WindowsH V.env V.sp M := hWt.callee (by omega)
  obtain ⟨a1, a2, a3, a4⟩ := Rv64mc.ProofF.Auto.allocFacts V.env hWs
  have e0 : (V.sp + 352#64).toNat = V.sp.toNat + 0x160 := toNat_add_ofNat (by omega)
  have e8 : (V.sp + 360#64).toNat = (V.sp + 352#64).toNat + 8 := by rw [toNat_add_ofNat (by omega), e0]
  have e16 : (V.sp + 368#64).toNat = (V.sp + 352#64).toNat + 16 := by rw [toNat_add_ofNat (by omega), e0]
  have hf8 : M.getMem (sl V.sp 0xf8) = 2684362760#64 := hTl.2.2.2.2.2
  simp only [sl] at hf0
  have hin : ∀ b ∈ b12 r M ++ [⟨(r .x22).toNat, alignSize 24⟩, ⟨(r .x20).toNat, alignSize 40⟩], b ∈ lv :=
    fun b hb => hB.heap.2.1.symm.subset (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ hb)))
  have hb1 := hin ⟨(M.getMem (r .x26 + 8#64)).toNat, alignSize 8⟩ (by simp [b12])
  have hb2 := hin ⟨(r .x26).toNat, alignSize 40⟩ (by simp [b12])
  have hb3 := hin ⟨(r .x22).toNat, alignSize 24⟩ (by simp)
  have hb4 := hin ⟨(r .x20).toNat, alignSize 40⟩ (by simp)
  have d1 := Frame.blk_bd hCx hB.heap.1 hb1
  have d2 := Frame.blk_bd hCx hB.heap.1 hb2
  have d3 := Frame.blk_bd hCx hB.heap.1 hb3
  have d4 := Frame.blk_bd hCx hB.heap.1 hb4
  dsimp only at d1 d2 d3 d4
  have k1 := hB.heap.1.1.2.2.1.block _ hb1
  simp only [Hole.stop] at k1
  have hnd := (tlp_nd hT).1
  simp only [b12, List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
    not_or] at hnd
  obtain ⟨⟨n12, n13, n14⟩, ⟨n23, n24⟩, n34, -⟩ := hnd
  have j24 := lv_dj hB.heap.1 hb2 hb4 n24
  have j23 := lv_dj hB.heap.1 hb2 hb3 n23
  have j34 := lv_dj hB.heap.1 hb3 hb4 n34
  dsimp only at j24 j23 j34
  have l8 := le_alignSize 8
  have l24 := le_alignSize 24
  have l40 := le_alignSize 40
  have t26 : ∀ o, o ≤ 32 → (r .x26 + BitVec.ofNat 64 o).toNat = (r .x26).toNat + o := fun o ho =>
    toNat_add_ofNat (by omega)
  have t20 : ∀ o, o ≤ 32 → (r .x20 + BitVec.ofNat 64 o).toNat = (r .x20).toNat + o := fun o ho =>
    toNat_add_ofNat (by omega)
  have t22 : ∀ o, o ≤ 16 → (r .x22 + BitVec.ofNat 64 o).toNat = (r .x22).toNat + o := fun o ho =>
    toNat_add_ofNat (by omega)
  have u8 := t26 8 (by omega)
  have u16 := t26 16 (by omega)
  have u24 := t26 24 (by omega)
  have u32 := t26 32 (by omega)
  have v8 := t20 8 (by omega)
  have v16 := t20 16 (by omega)
  have v24 := t20 24 (by omega)
  have v32 := t20 32 (by omega)
  have w8 := t22 8 (by omega)
  have w16 := t22 16 (by omega)
  unfold At Frame.At
  have hR := And.intro h2 h21
  rv_introT hR
  rv_symTH hp stop [1408] with [hL, hAl] using [ha, hH, hmc]
  · exact hB.static
  · intro fr st r' m' h10 hacc
    have hn := AffErr.of_eq hret1_16 e8 hc
    refine hS fr st r' m' ⟨h10, fun hr => galloc_none_not_room hB.heap.1.1 hB.heap.2.2.2 (by decide) hn ?_⟩ hacc
    unfold Room at hr ⊢
    simp only [show (8#64 : Word).toNat = 8 from rfl]
    omega
  all_goals have e1 : MachineState.getMem m1 (V.sp + 248#64) = 2684362760#64 :=
    (Frame.site_keep hCx hret1_14 (o := 0x160) (o' := 0xf8) (by decide) (by decide) (by decide)).trans hf8
  all_goals try rw [e1]
  all_goals try decide
  all_goals try exact hWs.noCodeAt_of_code hret1_17 (by decide) (by decide)
  all_goals try (have hwf := hWs.winFacts; unfold WinFacts at hwf; rw [eA]; omega)
  all_goals
    obtain ⟨q, g', hN⟩ := AffNew.of_ne hret1_16 e8 hc
    have hq := hN.ptr (V.sp + 352#64) rfl
    have hD := hN.done (V.sp + 368#64) e16
    simp only [show (8#64 : Word).toNat = 8 from rfl] at hD
    have hlo := hD.lo
    have hhi := hD.hi
    have hal8 := hD.al8
    have hbot := hB.heap.1.1.1
    have htop := hB.heap.1.1.2.1
    try simp only [show (8#64 : Word).toNat = 8 from rfl]
  · refine .inr ⟨hWs.heap (by rw [BitVec.toNat_ofNat]; omega) (by rw [BitVec.toNat_ofNat]; omega), .inl (by omega)⟩
  · refine .inr (.inr ⟨?_, ?_⟩) <;> omega
  · have hdj := (List.pairwise_cons.1 (List.pairwise_append.1 hD.mem.1.2.2.1.disj).2.1).1 _ hb1
    simp only [Disj, Hole.stop] at hdj; omega
  simp only [e1] at hret3_14 hret3_16 hret3_17 hret3_18
  simp only [show (8#64 : Word).toNat = 8 from rfl] at hret3_14 hret3_16
  have hwf := hWs.winFacts
  unfold WinFacts at hwf
  have hq8 : (MachineState.getMem m1 (V.sp + 352#64)).toNat % 8 = 0 := by rw [hq]; exact hal8
  have hf2 := (GCommon.memcpy_w (env := V.env) (s := 8) (P := fun _ => False) hq8 l8 hret3_14).mono
    (W' := fun a => (q ≤ a.toNat ∧ a.toNat < q + alignSize 8) ∨
      (V.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < V.sp.toNat)) fun a h => by
    rcases h with h | h | h
    · rw [hq] at h; exact .inl h
    · exact h.elim
    · exact .inr h
  have hc3 : m3.code = M.code := by rw [hret3_18, MachineState.code_setMem, hret1_17]
  obtain ⟨hT1, hS1, hk1⟩ := tlp_alloc hO hT hret1_14 hret1_15 hD hf2 hc3 h2
  -- the reads from `col`'s blocks
  have mb2 : ∀ o, o ≤ 32 → (⟨(r .x26).toNat, alignSize 40⟩ : Hole).Mem (r .x26 + BitVec.ofNat 64 o).toNat :=
    fun o ho => by simp only [Hole.Mem, Hole.stop]; rw [t26 o ho]; omega
  have g0 : MachineState.getMem m3 (r .x26) = 1#64 := by
    have := hk1 _ hb2 _ (mb2 0 (by omega)); rw [BitVec.add_zero] at this; exact this.trans hTB.2.1
  have g24 : MachineState.getMem m3 (r .x26 + 24#64) = 1#64 := (hk1 _ hb2 _ (mb2 24 (by omega))).trans hTB.2.2.2.1
  have g32 : MachineState.getMem m3 (r .x26 + 32#64) = 0#64 := (hk1 _ hb2 _ (mb2 32 (by omega))).trans hTB.2.2.2.2
  have g8 : MachineState.getMem m3 (r .x26 + 8#64) = M.getMem (r .x26 + 8#64) := hk1 _ hb2 _ (mb2 8 (by omega))
  have gq : MachineState.getMem m3 (MachineState.getMem m1 (V.sp + 352#64)) = BitVec.ofNat 64 (cl t c) := by
    have hcp := getMem_copy (k := 0) hq8 (Nat.mod_eq_zero_of_dvd k1.2.1) (by omega) (by omega) (by omega) hret3_16
    simp only [Nat.mul_zero, BitVec.add_zero] at hcp
    have hne : M.getMem (r .x26 + 8#64) ≠ 2684362760#64 := fun e => by
      rw [e] at d1; simp only [show (2684362760#64 : Word).toNat = 2684362760 from rfl] at d1; omega
    rw [hcp, MachineState.getMem_setMem_ne hne, m1_live hO hB.heap.1 hret1_14 hb1 (by
      simp only [Hole.Mem, Hole.stop]; omega)]
    exact hTB.1
  -- the stores into the clone's terms' and forms' buffers
  have hx20 : (r .x20).toNat + 40 < 2 ^ 64 := by omega
  have hx22 : (r .x22).toNat + 40 < 2 ^ 64 := by omega
  obtain ⟨s0, s8, s16, s24, s32, sk⟩ := rd5 hx20 (m := m3) 1#64 (MachineState.getMem m1 (V.sp + 352#64)) 1#64
    (MachineState.getMem m3 (r .x26 + 24#64)) (MachineState.getMem m3 (r .x26 + 32#64)) _ rfl
  obtain ⟨f0, f8, f16, fk⟩ := rd3 hx22 (m := ((((MachineState.setMem m3 (r .x20) 1#64).setMem (r .x20 + 8#64)
    (MachineState.getMem m1 (V.sp + 352#64))).setMem (r .x20 + 16#64) 1#64).setMem (r .x20 + 24#64)
    (MachineState.getMem m3 (r .x26 + 24#64))).setMem (r .x20 + 32#64) (MachineState.getMem m3 (r .x26 + 32#64)))
    1#64 (r .x20) 1#64 _ rfl
  have m4 : ∀ o, o ≤ 32 → (⟨(r .x20).toNat, alignSize 40⟩ : Hole).Mem (r .x20 + BitVec.ofNat 64 o).toNat :=
    fun o ho => by simp only [Hole.Mem, Hole.stop]; rw [t20 o ho]; omega
  have m3' : ∀ o, o ≤ 16 → (⟨(r .x22).toNat, alignSize 24⟩ : Hole).Mem (r .x22 + BitVec.ofNat 64 o).toNat :=
    fun o ho => by simp only [Hole.Mem, Hole.stop]; rw [t22 o ho]; omega
  have m40 := m4 0 (by omega)
  have m30 := m3' 0 (by omega)
  rw [BitVec.add_zero] at m40 m30
  have hf4 := (((((FrameW.refl (fun a => (⟨(r .x20).toNat, alignSize 40⟩ : Hole).Mem a.toNat) m3).setMem m40
    (v := 1#64)).setMem (m4 8 (by omega))
    (v := MachineState.getMem m1 (V.sp + 352#64))).setMem (m4 16 (by omega)) (v := 1#64)).setMem (m4 24 (by omega))
    (v := MachineState.getMem m3 (r .x26 + 24#64))).setMem (m4 32 (by omega))
    (v := MachineState.getMem m3 (r .x26 + 32#64))
  have hf5 := (((FrameW.refl (fun a => (⟨(r .x22).toNat, alignSize 24⟩ : Hole).Mem a.toNat)
    (((((MachineState.setMem m3 (r .x20) 1#64).setMem (r .x20 + 8#64)
    (MachineState.getMem m1 (V.sp + 352#64))).setMem (r .x20 + 16#64) 1#64).setMem (r .x20 + 24#64)
    (MachineState.getMem m3 (r .x26 + 24#64))).setMem (r .x20 + 32#64)
    (MachineState.getMem m3 (r .x26 + 32#64)))).setMem m30 (v := 1#64)).setMem (m3' 8 (by omega))
    (v := r .x20)).setMem
    (m3' 16 (by omega)) (v := 1#64)
  have hT2 := GCommon.tlp_frameB hO hT1 (cb := ⟨(r .x20).toNat, alignSize 40⟩) (by simp) hf4
    (by simp only [MachineState.code_setMem, hc3]) h2
  have hA0 := hB.heap.1
  have hS5 : ∀ o, o < 0x240 → (o < 0x160 ∨ 0x178 ≤ o) → _ := fun o h1 h3 =>
    ((slot_keepB hCx hA0 hb3 hf5 h1).trans (slot_keepB hCx hA0 hb4 hf4 h1)).trans (hS1 o h1 h3)
  have kq : ∀ y : Word, (y.toNat < (r .x20).toNat ∨ (r .x20).toNat + 40 ≤ y.toNat) →
      (y.toNat < (r .x22).toNat ∨ (r .x22).toNat + 24 ≤ y.toNat) → _ := fun y h4 h3 => (fk y h3).trans (sk y h4)
  have hd4 := (List.pairwise_cons.1 (List.pairwise_append.1 hD.mem.1.2.2.1.disj).2.1).1 _ hb4
  have hd3 := (List.pairwise_cons.1 (List.pairwise_append.1 hD.mem.1.2.2.1.disj).2.1).1 _ hb3
  simp only [Disj, Hole.stop] at hd4 hd3
  have e8' := (kq (r .x26 + 8#64) (by rw [u8]; omega) (by rw [u8]; omega)).trans g8
  apply k _ _ g' _
  refine ⟨⟨hcc, ?_, cf_keep hF (fun o ho => hS5 o ?_ ?_) (Tactic.rf_get_x23 ..) (Tactic.rf_get_x25 ..)
    (Tactic.rf_get_x8 ..) (Tactic.rf_get_x24 ..) (Tactic.rf_get_x9 ..)⟩, ?_, ?_⟩
  · simp only [b12, Tactic.rf_get_x26, Tactic.rf_get_x22, Tactic.rf_get_x20, Tactic.rf_get_x19, e8', hq]
    simpa only [b12, List.append_assoc, List.cons_append, List.singleton_append, List.nil_append] using
      GCommon.tlp_frameB hO hT2 (cb := ⟨(r .x22).toNat, alignSize 24⟩) (by simp) hf5
        (by simp only [MachineState.code_setMem, hc3]) (Tactic.rf_get_x2 ..)
  all_goals try (simp only [List.mem_cons, List.not_mem_nil, or_false] at ho; omega)
  · simp only [CW, Tactic.rf_get_x22, Tactic.rf_get_x20, Tactic.rf_get_x19]
    refine ⟨f0, f8, f16, (fk _ (by omega)).trans s0, (fk _ (by rw [v8]; omega)).trans s8,
      (fk _ (by rw [v16]; omega)).trans s16, ((fk _ (by rw [v24]; omega)).trans s24).trans g24,
      ((fk _ (by rw [v32]; omega)).trans s32).trans g32, (kq _ (by omega) (by omega)).trans gq⟩
  · rw [Tactic.rf_get_x13]; exact g0

/-- A word at offset `o < n` of `x` lies in the block `⟨x, alignSize n⟩`. -/
theorem mem_off {x : Word} {n o : Nat} (hx : x.toNat + n < 2 ^ 64) (ho : o < n) :
    (⟨x.toNat, alignSize n⟩ : Hole).Mem (x + BitVec.ofNat 64 o).toNat := by
  have := le_alignSize n; simp only [Hole.Mem, Hole.stop]; rw [toNat_add_ofNat (by omega)]; omega

/-- **A block of `CK`'s extra blocks** is in use, in the heap, 8-aligned. -/
theorem ck_bd (hO : Ok V L need) {D t c : Nat} {Bt : List Hole} {r : Reg → Word} {M : MachineState} {g : LHeap}
    {lv : List Hole} (h : CK V D t c Bt r M g lv) {b : Hole} (hb : b ∈ Bt) :
    b ∈ lv ∧ 0x20000000 ≤ b.addr ∧ b.addr + b.size ≤ 0x78000000 ∧ 16 ≤ b.size ∧ b.addr % 8 = 0 := by
  obtain ⟨-, hT, -⟩ := h
  have hl := (tlp_nd hT).2 b hb
  obtain ⟨-, _, _, _, _, _, ⟨hB, -⟩, -⟩ := hT
  exact ⟨hl, Frame.blk_bd hO.fx.ctx hB.heap.1 hl⟩

/-- `CW` kept by the words of its three blocks. -/
theorem cw_keep {M M' : MachineState} {a22 a20 a19 : Word} {l : Nat} (h : CW M a22 a20 a19 l)
    (k3 : ∀ o, o ≤ 16 → M'.getMem (a22 + BitVec.ofNat 64 o) = M.getMem (a22 + BitVec.ofNat 64 o))
    (k4 : ∀ o, o ≤ 32 → M'.getMem (a20 + BitVec.ofNat 64 o) = M.getMem (a20 + BitVec.ofNat 64 o))
    (k5 : M'.getMem a19 = M.getMem a19) : CW M' a22 a20 a19 l := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  have e3 : M'.getMem a22 = M.getMem a22 := by simpa using k3 0 (by omega)
  have e4 : M'.getMem a20 = M.getMem a20 := by simpa using k4 0 (by omega)
  exact ⟨e3.trans h1, (k3 8 (by omega)).trans h2, (k3 16 (by omega)).trans h3, e4.trans h4, (k4 8 (by omega)).trans h5,
    (k4 16 (by omega)).trans h6, (k4 24 (by omega)).trans h7, (k4 32 (by omega)).trans h8, k5.trans h9⟩

/-- **Label 583**: `col`'s term at `s10` and the clone's three blocks, their words, the owner (table `t`'s opcode) in
`s2`, the allocator's static and `HoleList` in `s4`, `s5`. -/
def S1166 (V : Ent) (D t c : Nat) (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  ∃ a20 a19 : Word, CK V D t c [⟨(r .x26).toNat, alignSize 40⟩, ⟨(r .x22).toNat, alignSize 24⟩,
    ⟨a20.toNat, alignSize 40⟩, ⟨a19.toNat, alignSize 8⟩] r M g lv ∧ CW M (r .x22) a20 a19 (cl t c) ∧
    r .x18 = BitVec.ofNat 64 (tab t).opcode ∧ r .x20 = 0xa0002008#64 ∧ r .x21 = 0xa0002010#64

set_option rv_sym.heap true in
/-- **Labels 704 to 718**: the owner read, `col`'s monomial freed (`deallocate`, capacity `1`, so 583 is not taken
at 708), `used` lowered. -/
theorem segF1 (hO : Ok V L need) {D t c : Nat}
    (k : ∀ r M g lv, S1166 V D t c r M g lv → At V 1166 r M) :
    ∀ r M g lv, S1408 V D t c r M g lv → At V 1408 r M := by
  intro r M g lv ⟨hK, hW, h13⟩
  have hK' := hK
  obtain ⟨hcc, hT, hF⟩ := hK'
  obtain ⟨ht, bh, bT, bu, bl, bc, ⟨hB, -, -⟩, hTl, -, hf0, -, -, hd0⟩ := id hT
  have hCx := hO.fx.ctx
  have hp := hCx.hp
  have hL := hO.fx.hL
  have hfr := hO.fr
  have h2 := hB.hsp
  have hae := hCx.hae
  obtain ⟨nD, hD, hnD⟩ := hO.callees.dealloc
  have hFree := Shared.free_contract hae hD g lv ⟨(M.getMem (r .x26 + 8#64)).toNat, alignSize 8⟩
  have hWt : WindowsH V.env V.top M := hO.pre.2.after hB.code
  have hWs : WindowsH V.env V.sp M := hWt.callee (by omega)
  have hf8 : M.getMem (sl V.sp 0xf8) = 2684362760#64 := hTl.2.2.2.2.2
  have hbT : ∀ b ∈ bT, b ∈ lv := fun b hb => hB.heap.2.1.symm.subset (List.mem_append_left _ (by simp [hb]))
  obtain ⟨wop, aop, -, vop⟩ := HUT.op_at hWt hB.heap.1 hbT hTl ht
  simp only [sl] at hf0 hf8 hd0
  rw [← hd0] at wop aop vop
  have hnd := (tlp_nd hT).1
  simp only [b12, List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
    not_or] at hnd
  obtain ⟨⟨n12, n13, n14, n15⟩, -⟩ := hnd
  obtain ⟨hb1, d1⟩ := ck_bd hO hK (b := ⟨(M.getMem (r .x26 + 8#64)).toNat, alignSize 8⟩) (by simp [b12])
  obtain ⟨hb2, d2⟩ := ck_bd hO hK (b := ⟨(r .x26).toNat, alignSize 40⟩) (by simp [b12])
  obtain ⟨hb3, d3⟩ := ck_bd hO hK (b := ⟨(r .x22).toNat, alignSize 24⟩) (by simp)
  obtain ⟨hb4, d4⟩ := ck_bd hO hK (b := ⟨(r .x20).toNat, alignSize 40⟩) (by simp)
  obtain ⟨hb5, d5⟩ := ck_bd hO hK (b := ⟨(r .x19).toNat, alignSize 8⟩) (by simp)
  dsimp only at d1 d2 d3 d4 d5
  have l8 := le_alignSize 8
  have l24 := le_alignSize 24
  have l40 := le_alignSize 40
  unfold At Frame.At
  have hR := And.intro h2 h13
  rv_introT hR
  rv_symTH hp stop [1166] with [hL, hnD] using [hFree]
  all_goals try exact wop
  all_goals try exact hB.static
  · refine Shared.freePre_intro hB.heap.1 hb1 ?_ ?_ ?_ ?_ <;>
      simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
    · exact hf0
    · rfl
  rw [hf8]
  generalize hR : Tactic.rf _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ = R
  have f2 : R .x2 = V.sp := by rw [← hR]; exact Tactic.rf_get_x2 ..
  have f8 : R .x8 = r .x8 := by rw [← hR]; exact Tactic.rf_get_x8 ..
  have f9 : R .x9 = r .x9 := by rw [← hR]; exact Tactic.rf_get_x9 ..
  have f18 : R .x18 = M.getMem (M.getMem (V.sp + 208#64) + 72#64) := by rw [← hR]; exact Tactic.rf_get_x18 ..
  have f20 : R .x20 = 2684362760#64 := by rw [← hR]; exact Tactic.rf_get_x20 ..
  have f21 : R .x21 = M.getMem (V.sp + 240#64) := by rw [← hR]; exact Tactic.rf_get_x21 ..
  have f22 : R .x22 = r .x22 := by rw [← hR]; exact Tactic.rf_get_x22 ..
  have f23 : R .x23 = r .x23 := by rw [← hR]; exact Tactic.rf_get_x23 ..
  have f24 : R .x24 = r .x24 := by rw [← hR]; exact Tactic.rf_get_x24 ..
  have f25 : R .x25 = r .x25 := by rw [← hR]; exact Tactic.rf_get_x25 ..
  have f26 : R .x26 = r .x26 := by rw [← hR]; exact Tactic.rf_get_x26 ..
  clear hR
  obtain ⟨g', hT', hKe⟩ := tlp_free hO hT (b := ⟨(M.getMem (r .x26 + 8#64)).toNat, alignSize 8⟩) (by simp [b12])
    (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf])
    (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [hf0, hae]; rfl)
    (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf])
    (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rfl)
    hret1_14 hret1_16 hret1_15 hret1_17 R f2
  simp only [b12, List.cons_append, List.nil_append, List.erase_cons_head] at hT'
  have hm : ∀ b ∈ [(⟨(r .x22).toNat, alignSize 24⟩ : Hole), ⟨(r .x20).toNat, alignSize 40⟩,
      ⟨(r .x19).toNat, alignSize 8⟩], b ≠ ⟨(M.getMem (r .x26 + 8#64)).toNat, alignSize 8⟩ →
      b ∈ lv → b ∈ lv.erase ⟨(M.getMem (r .x26 + 8#64)).toNat, alignSize 8⟩ := fun b _ hne hb =>
    (List.mem_erase_of_ne hne).2 hb
  refine k _ _ g' (lv.erase ⟨(M.getMem (r .x26 + 8#64)).toNat, alignSize 8⟩) ⟨r .x20, r .x19, ⟨hcc, ?_, cf_keep hF
    (fun o ho => hKe.1 o (by simp only [List.mem_cons, List.not_mem_nil, or_false] at ho; show o < 0x240; omega))
    f23 f25 f8 f24 f9⟩, ?_, f18.trans vop, f20, f21.trans hf0⟩
  · rw [f26, f22]; exact hT'
  · have k5 := hKe.2 _ (hm _ (by simp) (Ne.symm n15) hb5) _ (mem_off (x := r .x19) (n := 8) (o := 0) (by omega)
      (by omega))
    rw [BitVec.add_zero] at k5
    rw [f22]
    exact cw_keep hW (fun o ho => hKe.2 _ (hm _ (by simp) (Ne.symm n13) hb3) _
      (mem_off (x := r .x22) (n := 24) (by omega) (by omega))) (fun o ho => hKe.2 _ (hm _ (by simp) (Ne.symm n14) hb4)
      _ (mem_off (x := r .x20) (n := 40) (by omega) (by omega))) k5

/-- A count column is a word. -/
theorem cl_lt {t : Nat} (ht : t < 6) (c : Nat) : cl t c < 2 ^ 64 := by
  have h : ∀ t, t < 6 → ∀ x ∈ (tab t).countColumns, x < 2 ^ 64 := by decide +kernel
  unfold cl
  rw [List.getD_eq_getElem?_getD]
  cases hx : (tab t).countColumns[c]? with
  | none => simp
  | some x => exact h t ht x (List.mem_of_getElem? hx)

/-- **The clone as a `Vec<Form>`** at `A` (header `1`, `a22`, `1`): `col l 0` owning the three blocks. -/
theorem cw_forms {M : MachineState} {A a22 a20 a19 : Word} {l : Nat} (h : CW M a22 a20 a19 l) (hl : l < 2 ^ 64)
    (b22 : a22.toNat + 24 < 2 ^ 64) (b20 : a20.toNat + 40 < 2 ^ 64) (b19 : a19.toNat + 8 < 2 ^ 64)
    (hA0 : M.getMem A = 1#64) (hA8 : M.getMem (A + 8#64) = a22) (hA16 : M.getMem (A + 16#64) = 1#64) :
    FormsAtH M A [colRust l 0] [⟨a22.toNat, alignSize 24⟩, ⟨a20.toNat, alignSize 40⟩, ⟨a19.toNat, alignSize 8⟩] := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  refine ⟨1, a22, [⟨a22.toNat, alignSize 24⟩], [[⟨a20.toNat, alignSize 40⟩, ⟨a19.toNat, alignSize 8⟩]], ?_, ?_, ?_,
    le_rfl, by decide, by simpa using b22, .inr ⟨by decide, _, rfl, rfl, rfl⟩, rfl, fun k hk _ => ?_, rfl⟩
  · simpa using hA0
  · simpa using hA8
  · simpa using hA16
  obtain rfl : k = 0 := by simpa using hk
  refine ⟨1, a20, [⟨a20.toNat, alignSize 40⟩], [[⟨a19.toNat, alignSize 8⟩]], ?_, ?_, ?_, le_rfl, by decide,
    by simpa using b20, .inr ⟨by decide, _, rfl, rfl, rfl⟩, rfl, fun k hk _ => ?_, rfl⟩
  · simpa using h1
  · simpa using h2
  · simpa [colRust, -colRust_zero] using h3
  obtain rfl : k = 0 := by simpa [colRust, -colRust_zero] using hk
  refine ⟨⟨1, a19, [⟨a19.toNat, alignSize 8⟩], [[]], ?_, ?_, ?_, le_rfl, by decide, by simpa using b19,
    .inr ⟨by decide, _, rfl, rfl, rfl⟩, rfl, fun k hk _ => ?_, rfl⟩, ?_, ?_⟩
  · simpa using h4
  · simpa using h5
  · simpa [colRust, -colRust_zero] using h6
  · obtain rfl : k = 0 := by simpa [colRust, -colRust_zero] using hk
    exact ⟨⟨hl, by simpa [colRust, -colRust_zero] using h9⟩, rfl⟩
  · simp only [colRust, List.getElem_cons_zero, one_limbs, Nat.mul_zero, BitVec.add_zero]
    exact h7
  · simp only [colRust, List.getElem_cons_zero, one_limbs, Nat.mul_zero, BitVec.add_zero]
    rw [addc _ _ _ 32 rfl]; exact h8

/-- **Six words stored at `x + 0` to `x + 40`**: each read back, every word outside `[x, x + 48)` kept. -/
theorem rd6 {m : MachineState} {x : Word} (hx : x.toNat + 48 < 2 ^ 64) (v0 v1 v2 v3 v4 v5 : Word) :
    ∀ m', m' = (((((m.setMem x v0).setMem (x + 8#64) v1).setMem (x + 16#64) v2).setMem (x + 24#64) v3).setMem
      (x + 32#64) v4).setMem (x + 40#64) v5 →
    m'.getMem x = v0 ∧ m'.getMem (x + 8#64) = v1 ∧ m'.getMem (x + 16#64) = v2 ∧ m'.getMem (x + 24#64) = v3 ∧
      m'.getMem (x + 32#64) = v4 ∧ m'.getMem (x + 40#64) = v5 := by
  rintro m' rfl
  have ne : ∀ a b, a < 48 → b < 48 → a ≠ b → x + BitVec.ofNat 64 a ≠ x + BitVec.ofNat 64 b := fun a b ha hb hab e => by
    have := congrArg BitVec.toNat e
    rw [toNat_add_ofNat (by omega), toNat_add_ofNat (by omega)] at this
    omega
  have n0 : ∀ b, 0 < b → b < 48 → x ≠ x + BitVec.ofNat 64 b := fun b h1 h3 => by
    have := ne 0 b (by omega) h3 (by omega); rwa [BitVec.add_zero] at this
  refine ⟨?_, ?_, ?_, ?_, ?_, MachineState.getMem_setMem_eq⟩
  · rw [MachineState.getMem_setMem_ne (n0 40 (by omega) (by omega)), MachineState.getMem_setMem_ne (n0 32 (by omega)
      (by omega)), MachineState.getMem_setMem_ne (n0 24 (by omega) (by omega)),
      MachineState.getMem_setMem_ne (n0 16 (by omega) (by omega)),
      MachineState.getMem_setMem_ne (n0 8 (by omega) (by omega)), MachineState.getMem_setMem_eq]
  · rw [MachineState.getMem_setMem_ne (ne 8 40 (by omega) (by omega) (by omega)),
      MachineState.getMem_setMem_ne (ne 8 32 (by omega) (by omega) (by omega)),
      MachineState.getMem_setMem_ne (ne 8 24 (by omega) (by omega) (by omega)),
      MachineState.getMem_setMem_ne (ne 8 16 (by omega) (by omega) (by omega)), MachineState.getMem_setMem_eq]
  · rw [MachineState.getMem_setMem_ne (ne 16 40 (by omega) (by omega) (by omega)),
      MachineState.getMem_setMem_ne (ne 16 32 (by omega) (by omega) (by omega)),
      MachineState.getMem_setMem_ne (ne 16 24 (by omega) (by omega) (by omega)), MachineState.getMem_setMem_eq]
  · rw [MachineState.getMem_setMem_ne (ne 24 40 (by omega) (by omega) (by omega)),
      MachineState.getMem_setMem_ne (ne 24 32 (by omega) (by omega) (by omega)), MachineState.getMem_setMem_eq]
  · rw [MachineState.getMem_setMem_ne (ne 32 40 (by omega) (by omega) (by omega)), MachineState.getMem_setMem_eq]

/-- **Labels 583 to 602**: from label 583's facts, after `col`'s term is freed (`deallocate`, `used` lowered) and
the block's six words are stored at count's length, count holds column `c`'s block (the clone's blocks moved into
count's), the slots kept. -/
theorem f2_post (hO : Ok V L need) {D t c : Nat} {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    {a20 a19 : Word}
    (hK : CK V D t c [⟨(r .x26).toNat, alignSize 40⟩, ⟨(r .x22).toNat, alignSize 24⟩, ⟨a20.toNat, alignSize 40⟩,
      ⟨a19.toNat, alignSize 8⟩] r M g lv) (hW : CW M (r .x22) a20 a19 (cl t c))
    (h18 : r .x18 = BitVec.ofNat 64 (tab t).opcode)
    {regs r1 r' : Reg → Word} {m1 : MachineState} (h2 : regs .x2 = V.sp)
    (h10 : (regs .x10).toNat = V.env.alloc.heap + 8) (h11 : (regs .x11).toNat = (r .x26).toNat)
    (h13 : alignSize (regs .x13).toNat = alignSize 40)
    (hf : FrameW (Alloc.Hyps.DeallocW V.env g.list regs M) M m1) (hpost : Alloc.Hyps.DeallocPost g.list regs M r1 m1)
    (hS : V.env.Static m1) (hc : m1.code = M.code) (e2 : r' .x2 = V.sp) :
    ∃ g', ∀ X, X = M.getMem (sl V.sp 336) + BitVec.ofNat 64 (48 * ((blk V.rows t).2.2.length + c) + 24) →
      ∀ M3, M3 = (((m1.setMem 2684362760#64 (m1.getMem 2684362760#64 - r1 .x11)).setMem
        (X + 18446744073709551592#64) 1#64).setMem (X + 18446744073709551600#64) (r .x22)).setMem
        (X + 18446744073709551608#64) 1#64 →
      ∀ M4, M4 = M3.setMem X (M3.getMem (V.sp + 200#64)) →
      ∀ M6, M6 = (M4.setMem (X + 8#64) (M4.getMem (V.sp + 192#64))).setMem (X + 16#64) (r .x18) →
      TLp V.env V.sp V.R0 V.m0 V.live V.τ V.rows D t (vcap (·.flushes.push.length) (t + 1))
        (vcap (·.flushes.pull.length) (t + 1)) (vcap (·.countColumns.length) (t + 1)) (blk V.rows (t + 1)).1
        (blk V.rows (t + 1)).2.1 ((blk V.rows t).2.2 ++ ((tab t).countColumns.take (c + 1)).map (cbb V.rows t)) []
        r' M6 g' (lv.erase ⟨(r .x26).toNat, alignSize 40⟩) ∧
      ∀ o, o < 0x240 → M6.getMem (sl V.sp o) = M.getMem (sl V.sp o) := by
  obtain ⟨hcc, hT, -⟩ := hK
  have hT' := hT
  obtain ⟨ht, bh, bT, bu, bl, bc, ⟨hB, hFx, hH⟩, hTl, hVs, hf0, hc0, hc8, hd0⟩ := hT'
  obtain ⟨-, -, -, -, -, -, -, hU8⟩ := hVs
  have hA := hB.heap.1
  have hCx := hO.fx.ctx
  have hfr := hO.fr
  have hWt : WindowsH V.env V.top M := hO.pre.2.after hB.code
  have hin : ∀ b ∈ bh ++ (bT ++ bu ++ bl ++ bc ++ [⟨(r .x26).toNat, alignSize 40⟩, ⟨(r .x22).toNat, alignSize 24⟩,
      ⟨a20.toNat, alignSize 40⟩, ⟨a19.toNat, alignSize 8⟩]), b ∈ lv := fun b hb =>
    hB.heap.2.1.symm.subset (List.mem_append_left _ hb)
  have hbc : ∀ b ∈ bc, b ∈ lv := fun b hb => hin b (by simp [hb])
  have hbT : ∀ b ∈ bT, b ∈ lv := fun b hb => hin b (by simp [hb])
  have hl6 : V.rows.length = 6 := hFx.2.1
  have hcap := capC hl6 ht hcc
  have hnd := (tlp_nd hT).1
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  obtain ⟨⟨n23, n24, n25⟩, -⟩ := hnd
  have hb3 := hin ⟨(r .x22).toNat, alignSize 24⟩ (by simp)
  have hb4 := hin ⟨a20.toNat, alignSize 40⟩ (by simp)
  have hb5 := hin ⟨a19.toNat, alignSize 8⟩ (by simp)
  have d3 := Frame.blk_bd hCx hA hb3
  have d4 := Frame.blk_bd hCx hA hb4
  have d5 := Frame.blk_bd hCx hA hb5
  dsimp only at d3 d4 d5
  have l8 := le_alignSize 8
  have l24 := le_alignSize 24
  have l40 := le_alignSize 40
  obtain ⟨g', hT1, hKe⟩ := tlp_free hO hT (b := ⟨(r .x26).toNat, alignSize 40⟩) (by simp) h2 h10 h11 h13 hf hpost
    hS hc r' e2
  simp only [List.erase_cons_head] at hT1
  refine ⟨g', ?_⟩
  intro X eX M3 e3 M4 e4 M6 e6
  set P := M.getMem (sl V.sp 0x150) with eP
  set n := (blk V.rows t).2.2.length + c with en
  obtain ⟨-, -, -, -, hw, -⟩ := id hU8
  simp only [GenF.Layouts.BusBlock.byteSize] at hw
  have h48 := Nat.mul_le_mul_left 48 (show n + 1 ≤ vcap (·.countColumns.length) (t + 1) by omega)
  have hacc : ∀ o, o ≤ 40 → (P + BitVec.ofNat 64 (48 * n + o)).toNat = P.toNat + 48 * n + o ∧
      inWindow (P + BitVec.ofNat 64 (48 * n + o)) 8 = true ∧ (P + BitVec.ofNat 64 (48 * n + o)).toNat < 0x78000000 :=
    fun o ho => by
      obtain ⟨e, w, -, -, b, -, hbl, hm⟩ := buf_acc hWt hU8 hA hbc (t := 48 * n + o) (by
        simp only [GenF.Layouts.BusBlock.byteSize]; omega)
      have := Frame.blk_heap hCx hA hbl
      simp only [Hole.Mem, Hole.stop] at hm
      exact ⟨by omega, w, by omega⟩
  have eA : ∀ k o, (48 * n + 24 + k) % 2 ^ 64 = (48 * n + o) % 2 ^ 64 → X + BitVec.ofNat 64 k =
      P + BitVec.ofNat 64 (48 * n) + BitVec.ofNat 64 o := fun k o h => by
    rw [eX, addc _ _ _ (48 * n + o) h, addc _ _ _ (48 * n + o) rfl]
  have eX0 : X = P + BitVec.ofNat 64 (48 * n) + 24#64 := by
    rw [eX, addc _ _ _ (48 * n + 24) rfl]
  rw [eA _ 0 (by omega), eA _ 8 (by omega), eA _ 16 (by omega), BitVec.add_zero] at e3
  rw [eX0] at e4
  rw [eA _ 32 (by omega), eA _ 40 (by omega)] at e6
  set A := P + BitVec.ofNat 64 (48 * n) with eAd
  have tA : ∀ o, o ≤ 40 → (A + BitVec.ofNat 64 o).toNat = P.toNat + 48 * n + o ∧
      inWindow (A + BitVec.ofNat 64 o) 8 = true ∧ (A + BitVec.ofNat 64 o).toNat < 0x78000000 := fun o ho => by
    rw [eAd, addc _ _ _ (48 * n + o) rfl]; exact hacc o ho
  have tA0 : A.toNat = P.toNat + 48 * n := by have := (tA 0 (by omega)).1; rwa [BitVec.add_zero] at this
  have hAl : A.toNat + 40 < 0x78000000 := by have := (tA 40 (by omega)); omega
  have hx48 : A.toNat + 48 < 2 ^ 64 := by omega
  have mW : ∀ o, o ≤ 40 → P.toNat + 48 * n ≤ (A + BitVec.ofNat 64 o).toNat ∧
      (A + BitVec.ofNat 64 o).toNat < P.toNat + 48 * n + 48 := fun o ho => by rw [(tA o ho).1]; omega
  have mW0 : P.toNat + 48 * n ≤ A.toNat ∧ A.toNat < P.toNat + 48 * n + 48 := by rw [tA0]; omega
  set Mf := m1.setMem 2684362760#64 (m1.getMem 2684362760#64 - r1 .x11) with eMf
  have hf3 : FrameW (fun a => P.toNat + 48 * n ≤ a.toNat ∧ a.toNat < P.toNat + 48 * n + 48) Mf M3 := by
    rw [e3]; exact (((FrameW.refl _ _).setMem mW0).setMem (mW 8 (by omega))).setMem (mW 16 (by omega))
  have hf4 : FrameW (fun a => P.toNat + 48 * n ≤ a.toNat ∧ a.toNat < P.toNat + 48 * n + 48) Mf M4 := by
    rw [e4]; exact hf3.setMem (mW 24 (by omega))
  have hf6 : FrameW (fun a => P.toNat + 48 * n ≤ a.toNat ∧ a.toNat < P.toNat + 48 * n + 48) Mf M6 := by
    rw [e6]; exact (hf4.setMem (mW 32 (by omega))).setMem (mW 40 (by omega))
  have hc6 : M6.code = Mf.code := by rw [e6, e4, e3]; simp only [MachineState.code_setMem]
  have tsp : ∀ o, o < 0x240 → (V.sp + BitVec.ofNat 64 o).toNat = V.sp.toNat + o := fun o ho =>
    toNat_add_ofNat (by omega)
  have v3 : M3.getMem (V.sp + 200#64) = BitVec.ofNat 64 ((hts V.rows).getD t 0) := by
    rw [hf3.getMem (by rw [tsp 200 (by omega)]; omega)]
    exact (hKe.1 200 (by show 200 < 0x240; omega)).trans hc8
  have v4 : M4.getMem (V.sp + 192#64) = V.rows.getD t 0 := by
    rw [hf4.getMem (by rw [tsp 192 (by omega)]; omega)]
    exact (hKe.1 192 (by show 192 < 0x240; omega)).trans hc0
  obtain ⟨r0, r8, r16, r24, r32, r40⟩ := rd6 hx48 1#64 (r .x22) 1#64 (M3.getMem (V.sp + 200#64))
    (M4.getMem (V.sp + 192#64)) (r .x18) M6 (by rw [e6, e4, e3])
  have hm' : ∀ b : Hole, b ≠ ⟨(r .x26).toNat, alignSize 40⟩ → b ∈ lv →
      b ∈ lv.erase ⟨(r .x26).toNat, alignSize 40⟩ := fun b hne hb => (List.mem_erase_of_ne hne).2 hb
  have cwf : CW Mf (r .x22) a20 a19 (cl t c) := cw_keep hW
    (fun o ho => hKe.2 _ (hm' _ (Ne.symm n23) hb3) _ (mem_off (x := r .x22) (n := 24) (by omega) (by omega)))
    (fun o ho => hKe.2 _ (hm' _ (Ne.symm n24) hb4) _ (mem_off (x := a20) (n := 40) (by omega) (by omega)))
    (by have := hKe.2 _ (hm' _ (Ne.symm n25) hb5) _ (mem_off (x := a19) (n := 8) (o := 0) (by omega) (by omega))
        rwa [BitVec.add_zero] at this)
  have hlen : ((blk V.rows t).2.2 ++ ((tab t).countColumns.take c).map (cbb V.rows t)).length = n := by
    simp only [List.length_append, List.length_map, List.length_take, en]; rw [Nat.min_eq_left hcc.le]
  have hP' : Mf.getMem (sl V.sp 0x150) = P := hKe.1 0x150 (by show 0x150 < 0x240; omega)
  have hts6 : (hts V.rows).length = 6 := by simp [hts, hl6, tableLogFloorsRust]
  obtain ⟨ebh, hUh, -⟩ := bufW_get hH (k := t) (by rw [List.length_take, hts6]; omega)
  have hlog : (hts V.rows).getD t 0 < 2 ^ 64 := by
    have := hUh.1; rwa [List.getElem_take, ← List.getD_eq_getElem _ 0] at this
  obtain ⟨-, -, hop, -⟩ := HUT.op_at hWt hA hbT hTl ht
  obtain ⟨hT2, hk2⟩ := tlp_pushC hO hT1 (by rw [hlen]; omega) (by rw [hP', hlen]; exact hf6) hc6 e2
    (x := cbb V.rows t (cl t c)) (fun hbk => by
      rw [hP', hlen]
      have cw6 : CW M6 (r .x22) a20 a19 (cl t c) := cw_keep cwf
        (fun o ho => hbk _ ⟨_, by simp, mem_off (x := r .x22) (n := 24) (by omega) (by omega)⟩)
        (fun o ho => hbk _ ⟨_, by simp, mem_off (x := a20) (n := 40) (by omega) (by omega)⟩)
        (by have := hbk _ ⟨_, by simp, mem_off (x := a19) (n := 8) (o := 0) (by omega) (by omega)⟩
            rwa [BitVec.add_zero] at this)
      refine ⟨hlog, BitVec.isLt _, hop, ?_, ?_, ?_, ?_⟩
      · show M6.getMem (A + 24#64) = _
        rw [r24, v3]; rfl
      · show M6.getMem (A + 32#64) = _
        rw [r32, v4]; exact BitVec.eq_of_toNat_eq (by simp [bb])
      · show M6.getMem (A + 40#64) = _
        rw [r40, h18]; rfl
      · rw [show A + BitVec.ofNat 64 GenF.Layouts.BusBlock.coordinates = A from BitVec.add_zero A]
        exact cw_forms cw6 (cl_lt ht c) (by omega) (by omega) (by omega) r0 r8 r16)
  refine ⟨?_, fun o ho => (hk2 o ho).trans (hKe.1 o (by show o < 0x240; omega))⟩
  rw [List.take_succ_eq_append_getElem hcc, List.map_append, List.map_singleton, ← List.append_assoc,
    ← List.getD_eq_getElem _ 0 hcc]
  exact hT2

/-- **Label 230** past table `t`'s last count column: count holds the first `t + 1` tables' blocks (as `take`), push
and pull complete as at `CC`, count's length in `s9`. -/
def S460 (V : Ent) (D t c : Nat) (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  c + 1 = ncc t ∧
    TLp V.env V.sp V.R0 V.m0 V.live V.τ V.rows D t (vcap (·.flushes.push.length) (t + 1))
      (vcap (·.flushes.pull.length) (t + 1)) (vcap (·.countColumns.length) (t + 1)) (blk V.rows (t + 1)).1
      (blk V.rows (t + 1)).2.1 ((blk V.rows t).2.2 ++ ((tab t).countColumns.take (c + 1)).map (cbb V.rows t)) [] r M
      g lv ∧
    M.getMem (sl V.sp 0x128) = BitVec.ofNat 64 (blk V.rows (t + 1)).1.length ∧
    M.getMem (sl V.sp 0xb8) = BitVec.ofNat 64 (blk V.rows (t + 1)).1.length ∧
    M.getMem (sl V.sp 0x140) = BitVec.ofNat 64 (blk V.rows (t + 1)).2.1.length ∧
    M.getMem (sl V.sp 0x78) = BitVec.ofNat 64 (t + 1) ∧
    r .x23 = BitVec.ofNat 64 (blk V.rows (t + 1)).2.1.length ∧
    r .x25 = BitVec.ofNat 64 ((blk V.rows t).2.2.length + (c + 1)) ∧
    r .x20 = 0xa0002008#64 ∧ r .x21 = 0xa0002010#64

set_option rv_sym.heap true in
/-- **Labels 230 to 234**: count's length stored at `sp + 0x158`, to the next table (235) or past the last (750). -/
theorem segE (hO : Ok V L need) {D t c : Nat}
    (kO : c + 1 = ncc t → t + 1 < 6 → From V (V.on OT D (t + 1)) 470)
    (kX : c + 1 = ncc t → t + 1 = 6 → From V (V.on CX D) 1500) :
    ∀ r M g lv, S460 V D t c r M g lv → At V 460 r M := by
  intro r M g lv ⟨hc1, hT, h128, hb8, h140, h78, h23, h25, h20, h21⟩
  obtain ⟨ht, bh, bT, bu, bl, bc, ⟨hB, hFx, -⟩, hTl, -⟩ := id hT
  have hp := hO.fx.ctx.hp
  have hL := hO.fx.hL
  have hfr := hO.fr
  have h2 := hB.hsp
  have h50 : M.getMem (sl V.sp 0x50) = 6#64 := hTl.2.2.2.1
  have hWt : WindowsH V.env V.top M := hO.pre.2.after hB.code
  have hWs : WindowsH V.env V.sp M := hWt.callee (by omega)
  simp only [sl] at h50 h78
  unfold At Frame.At
  have hR := And.intro h2 (And.intro h20 (And.intro h21 (And.intro h23 h25)))
  rv_introT hR
  rv_symTH hp stop [470, 1500] with [hL]
  all_goals
    have hl6 : V.rows.length = 6 := hFx.2.1
    have hT7 := FOT.tlp_store hO hT (o := 0x158) (by decide) (by decide) (by decide)
      (BitVec.ofNat 64 ((blk V.rows t).2.2.length + (c + 1))) h2
    have hfull : (tab t).countColumns.take (c + 1) = (tab t).countColumns :=
      List.take_of_length_le (by rw [hc1])
    rw [hfull, ← (GCommon.blk_succ V.rows hl6 ht).2.2] at hT7
    have hlen : (blk V.rows (t + 1)).2.2.length = (blk V.rows t).2.2.length + (c + 1) := by
      rw [(GCommon.blk_succ V.rows hl6 ht).2.2, List.length_append, List.length_map, hc1]
    have k7 : ∀ o, o < 0x240 → o ≠ 0x158 → (M.setMem (sl V.sp 0x158)
        (BitVec.ofNat 64 ((blk V.rows t).2.2.length + (c + 1)))).getMem (sl V.sp o) = M.getMem (sl V.sp o) :=
      fun o ho hne => by rw [sl, sl, getMem_sl_ne (FOT.ofNat_ne (by omega) (by decide) hne)]
    have e158 : (M.setMem (sl V.sp 0x158) (BitVec.ofNat 64 ((blk V.rows t).2.2.length + (c + 1)))).getMem
        (sl V.sp 0x158) = BitVec.ofNat 64 (blk V.rows (t + 1)).2.2.length := by
      rw [MachineState.getMem_setMem_eq, hlen]
    generalize hR : Tactic.rf _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ = R
    have f2 : R .x2 = V.sp := by rw [← hR]; exact Tactic.rf_get_x2 ..
    have f14 : R .x14 = BitVec.ofNat 64 (blk V.rows (t + 1)).2.1.length := by rw [← hR]; exact Tactic.rf_get_x14 ..
    have f10 : R .x10 = M.getMem (V.sp + 120#64) := by rw [← hR]; exact Tactic.rf_get_x10 ..
    have f20 : R .x20 = 2684362760#64 := by rw [← hR]; exact Tactic.rf_get_x20 ..
    have f21 : R .x21 = 2684362768#64 := by rw [← hR]; exact Tactic.rf_get_x21 ..
    obtain ⟨-, bh', bT', bu', bl', bc', hHd, hTl', hVs', hf0', -⟩ := tlp_regs hT7 f2
    rw [h78, h50] at hc
  · have h6 : t + 1 = 6 := by
      have := congrArg BitVec.toNat hc
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
      exact this
    refine kX hc1 h6 _ _ g lv ⟨bh', bT', bu', bl', bc', by simpa only [List.append_nil] using hHd, hTl', ?_, ?_, ?_, ?_,
      f20⟩
    all_goals obtain rfl : t = 5 := by omega
    · exact hVs'
    · exact (k7 _ (by decide) (by decide)).trans h128
    · exact (k7 _ (by decide) (by decide)).trans h140
    · exact e158
  · have h6 : t + 1 < 6 := by
      refine Nat.lt_of_le_of_ne (by omega) fun e => hc ?_
      rw [e]
    refine kO hc1 h6 _ _ g lv ⟨h6, bh', bT', bu', bl', bc', by simpa only [List.append_nil] using hHd, hTl', hVs',
      hf0', f10.trans h78, f14, (k7 _ (by decide) (by decide)).trans h140,
      (k7 _ (by decide) (by decide)).trans h128, (k7 _ (by decide) (by decide)).trans hb8, e158, f20, f21⟩

set_option rv_sym.heap true in
/-- **Labels 583 to 605, 230 to 234**: `col`'s term freed, column `c`'s block stored at count's length, to the next
column (606), or past the table's last to the next table (235) or past the last table (750). -/
theorem segF2 (hO : Ok V L need) {D t c : Nat}
    (kC : c + 1 < ncc t → From V (V.on CC D t (c + 1)) 1212)
    (kO : c + 1 = ncc t → t + 1 < 6 → From V (V.on OT D (t + 1)) 470)
    (kX : c + 1 = ncc t → t + 1 = 6 → From V (V.on CX D) 1500) :
    ∀ r M g lv, S1166 V D t c r M g lv → At V 1166 r M := by
  intro r M g lv ⟨a20, a19, hK, hW, h18, h20, h21⟩
  have hK' := hK
  obtain ⟨hcc, hT, hF⟩ := hK'
  obtain ⟨h128, hb8, h140, h23, h25, h8, h24, ⟨p, hpE, h9, hcol⟩, h78⟩ := hF
  obtain ⟨ht, bh, bT, bu, bl, bc, ⟨hB, hFx, -⟩, hTl, hVs, hf0, hc0, hc8, hd0⟩ := id hT
  obtain ⟨-, -, -, -, -, -, -, hU8⟩ := hVs
  have hCx := hO.fx.ctx
  have hp := hCx.hp
  have hL := hO.fx.hL
  have hfr := hO.fr
  have h2 := hB.hsp
  have hae := hCx.hae
  have hA := hB.heap.1
  obtain ⟨nD, hD, hnD⟩ := hO.callees.dealloc
  have hFree := Shared.free_contract hae hD g lv ⟨(r .x26).toNat, alignSize 40⟩
  have hWt : WindowsH V.env V.top M := hO.pre.2.after hB.code
  have hbc : ∀ b ∈ bc, b ∈ lv := fun b hb => hB.heap.2.1.symm.subset (List.mem_append_left _ (by simp [hb]))
  obtain ⟨hb2, -⟩ := ck_bd hO hK (b := ⟨(r .x26).toNat, alignSize 40⟩) (by simp)
  have hl6 : V.rows.length = 6 := hFx.2.1
  have hcap := capC hl6 ht hcc
  set n := (blk V.rows t).2.2.length + c with en
  have h48 := Nat.mul_le_mul_left 48 (show n + 1 ≤ vcap (·.countColumns.length) (t + 1) by omega)
  have hacc : ∀ k o, o ≤ 40 → o % 8 = 0 → (48 * n + 24 + k) % 2 ^ 64 = (48 * n + o) % 2 ^ 64 →
      inWindow (M.getMem (sl V.sp 336) + BitVec.ofNat 64 (48 * n + 24) + BitVec.ofNat 64 k) 8 = true ∧
      (M.getMem (sl V.sp 336) + BitVec.ofNat 64 (48 * n + 24) + BitVec.ofNat 64 k).toNat % 8 = 0 :=
    fun k o ho ho8 h => by
      obtain ⟨-, w, l, -, -⟩ := buf_acc hWt hU8 hA hbc (t := 48 * n + o) (by
        simp only [GenF.Layouts.BusBlock.byteSize]; omega)
      rw [addc _ _ _ _ h]
      exact ⟨w, l (by omega)⟩
  have hacc0 := hacc 0 24 (by omega) rfl rfl
  rw [BitVec.add_zero] at hacc0
  have w0 := hacc 18446744073709551592 0 (by omega) rfl (by omega)
  have w8 := hacc 18446744073709551600 8 (by omega) rfl (by omega)
  have w16 := hacc 18446744073709551608 16 (by omega) rfl (by omega)
  have w32 := hacc 8 32 (by omega) rfl (by omega)
  have w40 := hacc 16 40 (by omega) rfl (by omega)
  unfold At Frame.At
  have hR := And.intro h2 (And.intro h20 (And.intro h21 (And.intro h24 (And.intro h25 h8))))
  rv_introT hR
  rv_symTH hp stop [1212, 470, 1500] with [hL, hnD] using [hFree]
  · exact hB.static
  · refine Shared.freePre_intro hA hb2 ?_ ?_ ?_ ?_ <;>
      simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
    rfl
  all_goals try first
    | with_reducible exact w0.1
    | with_reducible exact w8.1
    | with_reducible exact w16.1
    | with_reducible exact w32.1
    | with_reducible exact w40.1
    | with_reducible exact hacc0.1
  all_goals try first
    | with_reducible exact hWt.noCodeAt_of_code (by simp only [MachineState.code_setMem, hret1_17]) w0.1 (by decide)
    | with_reducible exact hWt.noCodeAt_of_code (by simp only [MachineState.code_setMem, hret1_17]) w8.1 (by decide)
    | with_reducible exact hWt.noCodeAt_of_code (by simp only [MachineState.code_setMem, hret1_17]) w16.1 (by decide)
    | with_reducible exact hWt.noCodeAt_of_code (by simp only [MachineState.code_setMem, hret1_17]) w32.1 (by decide)
    | with_reducible exact hWt.noCodeAt_of_code (by simp only [MachineState.code_setMem, hret1_17]) w40.1 (by decide)
    | with_reducible exact hWt.noCodeAt_of_code (by simp only [MachineState.code_setMem, hret1_17]) hacc0.1 (by decide)
  all_goals
    obtain ⟨g', hP⟩ := f2_post hO hK hW h18 (r' := r) (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf])
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [hae]; rfl)
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf])
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rfl) hret1_14 hret1_16 hret1_15 hret1_17 h2
    obtain ⟨hT6, hk6⟩ := hP _ rfl _ rfl _ rfl _ rfl
  · have e1 := dec1 hcc
    rw [e1] at hc
    have hc1 : c + 1 = ncc t := by
      have := congrArg BitVec.toNat hc
      have hlt := (HLT.cc_facts t ht).2.2
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this
      show c + 1 = (tab t).countColumns.length
      omega
    exact segE hO kO kX _ _ g' _ ⟨hc1, tlp_regs hT6 (Tactic.rf_get_x2 ..), (hk6 _ (by decide)).trans h128,
      (hk6 _ (by decide)).trans hb8, (hk6 _ (by decide)).trans h140, (hk6 _ (by decide)).trans h78,
      (Tactic.rf_get_x23 ..).trans h23, by rw [Tactic.rf_get_x25, BitVec.ofNat_add_ofNat, en, Nat.add_assoc],
      Tactic.rf_get_x20 .., Tactic.rf_get_x21 ..⟩
  · have e1 := dec1 hcc
    rw [e1] at hc
    have hc1 : c + 1 < ncc t := by
      refine Nat.lt_of_le_of_ne hcc fun e => hc ?_
      show BitVec.ofNat 64 ((tab t).countColumns.length - (c + 1)) = 0#64
      rw [show (tab t).countColumns.length = c + 1 from e.symm, Nat.sub_self]
    refine kC hc1 _ _ g' _ ⟨hc1, tlp_regs hT6 (Tactic.rf_get_x2 ..), (hk6 _ (by decide)).trans h128,
      (hk6 _ (by decide)).trans hb8, (hk6 _ (by decide)).trans h140, (Tactic.rf_get_x23 ..).trans h23, ?_, ?_,
      (Tactic.rf_get_x24 ..).trans e1, ⟨p, hpE, ?_, fun i hi => ?_⟩, (hk6 _ (by decide)).trans h78,
      Tactic.rf_get_x20 .., Tactic.rf_get_x21 ..⟩
    · rw [Tactic.rf_get_x25, BitVec.ofNat_add_ofNat, en, Nat.add_assoc]
    · rw [Tactic.rf_get_x8, hk6 _ (by decide), addc _ _ _ (48 * ((blk V.rows t).2.2.length + (c + 1)) + 24) (by omega)]
    · rw [Tactic.rf_get_x9, h9, addc _ (8 * c) 8 (8 * (c + 1)) (by omega)]
    · rw [Tactic.rf_get_x9, addc _ 8 (8 * i) (8 * (i + 1)) (by omega), show c + 1 + i = c + (i + 1) by omega]
      exact hcol (i + 1) (by omega)

end MCC

end Rv64mc.ProofF.Layout.BuildLayout
