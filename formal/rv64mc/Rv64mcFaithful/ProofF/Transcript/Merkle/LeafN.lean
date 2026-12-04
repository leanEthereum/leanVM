/-
  Rv64mcFaithful.ProofF.Transcript.Merkle.LeafN

  **A path's leaf hashed** (part 2, labels 98 to 136 and 374, 375): from `PathAt k`, an empty leaf to `leaf_nil`;
  else `GlobalAlloc::alloc` of the leaf's `8 w` bytes inlined (`allocate_first_fit` into `sp + 0x50`, `halt` where it
  fails, `used` raised), `memcpy` of the leaf's words, `keccak_hash` of the buffer to `0x30` (to the private cut
  `Lh`, label 128), `deallocate` and `used` lowered; to `Lf k` (label 137).

  ## Main definitions

  * `Lh`

  ## Main results

  * `leaf_buf`, `leaf_hash`, `leaf_free`, `leaf_cons`
-/

import Rv64mcFaithful.ProofF.Transcript.Merkle.LeafW
import Rv64mcFaithful.ProofF.Transcript.Merkle.Collect

namespace Rv64mc.ProofF.Transcript.Merkle

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Shared Rv64mc.ProofF.Heap
open LeanVM.Parameters LeanVM.Protocol.Compile
open Rv64mc.ProofF.Transcript.NextScalars (Cx)
open Rv64mc.ProofF.Alloc.AllocateFirstFit (AffSpecT)
open Rv64mc.ProofF.Alloc.Deallocate (DeallocSpecTC)
open Rv64mc.ProofF.Auto (AllocAtS AllocNew AffNew AffErr)
open Rv64mc.GenF.Verifier.Transcript.Transcript.Merkle (Link tmpl)

variable {X : Ctx} {need : Nat}

theorem shl3 (n : Nat) : BitVec.ofNat 64 n <<< 3 = BitVec.ofNat 64 (8 * n) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

/-- **Path `k`'s leaf at a cut**: its pointer the entry's, its words there, and unless empty its block in use, in
the heap, starting at the pointer. -/
theorem leaf_buf (O : X.Ok need) (C : Cx X.env X.live X.bs X.top X.regs X.m) {r : Reg → Word} {M : MachineState}
    (F : Fr X r M) (hPh : Ph X) {k : Nat} (hk : k < X.n) :
    M.getMem (X.path k + 8#64) = X.m.getMem (X.path k + 8#64) ∧ WordsAt M (X.m.getMem (X.path k + 8#64)) (X.P k).leaf ∧
      ((X.P k).leaf = [] ∨ ∃ b ∈ X.live, b.addr = (X.m.getMem (X.path k + 8#64)).toNat ∧
        b.addr + 8 * (X.P k).leaf.length ≤ b.addr + b.size ∧ X.env.alloc.bottom ≤ b.addr ∧
        b.addr + b.size ≤ X.env.alloc.top ∧ b.addr % 8 = 0) := by
  have hT := F.1.2.1.2.1.1
  have hw := O.win.winFacts
  unfold WinFacts at hw
  obtain ⟨-, -, hpf⟩ := path_facts hT hPh.2.1
  obtain ⟨⟨b0, hb0, h01, h02⟩, -, -⟩ := hpf k hk
  obtain ⟨-, -, -, -, hp8, -, -, -⟩ := path_at O C F hPh.2.1 hk
  obtain ⟨-, hws, hb⟩ := leaf_vec hT hPh hk
  have e8 : (X.path k + 8#64).toNat = (X.path k).toNat + 8 :=
    toNat_add_lt (by have := hT.proof.heap b0 hb0; unfold InHeapB at this; omega)
  have h8 := blk_keep O C F hb0 (y := X.path k + 8#64) (by omega) (by omega)
  refine ⟨h8, ?_, ?_⟩
  · rcases hb with he | ⟨b, hb, hba, hbe⟩
    · rw [he]; exact ⟨by have := (X.m.getMem (X.path k + 8#64)).isLt; simp; omega, fun j hj => by simp at hj⟩
    · exact hws.keep fun y hy => blk_keep O C F hb (by unfold InRange at hy; omega) (by unfold InRange at hy; omega)
  · rcases hb with he | ⟨b, hb, hba, hbe⟩
    · exact .inl he
    · have := hT.proof.heap b hb
      unfold InHeapB at this
      exact .inr ⟨b, C.bl b hb, hba, by omega, this.1, this.2.1, this.2.2⟩

/-- **The leaf's bytes fit the heap's window.** -/
theorem w8_le (O : X.Ok need) (C : Cx X.env X.live X.bs X.top X.regs X.m) {r : Reg → Word} {M : MachineState}
    (F : Fr X r M) (hPh : Ph X) {k : Nat} (hk : k < X.n) : 8 * X.w + 8 ≤ 2013265920 := by
  have hw := O.win.winFacts
  unfold WinFacts at hw
  rw [← (shape_at hPh hk).1]
  rcases (leaf_buf O C F hPh hk).2.2 with h | ⟨b, -, -, h1, h0, h2, -⟩
  · rw [h]; simp
  · omega

/-- **A new block misses a block in use** (`Canon`'s blocks apart, the new one fresh). -/
theorem new_apart {env : EnvH} {g g' : LHeap} {lv : List Hole} {τ s al q : Nat} {m : MachineState}
    (hD : AllocNew env g lv τ s al q g' m) {b : Hole} (hb : b ∈ lv) {a n : Nat} (h1 : b.addr ≤ a)
    (h2 : a + n ≤ b.addr + b.size) (hn : n ≤ alignSize s) : q + n ≤ a ∨ a + n ≤ q := by
  by_contra hc
  have key : ∀ x, b.Mem x → (⟨q, alignSize s⟩ : Hole).Mem x → False := fun x hx hy => hD.fresh
    ((hD.mem.1.2.2.1.eq_of_mem (List.mem_append_right _ (List.mem_cons_of_mem _ hb))
      (List.mem_append_right _ (List.mem_cons_self ..)) hx hy) ▸ hb)
  rcases le_total q a with h | h
  · exact key a ⟨h1, by simp only [Hole.stop]; omega⟩ ⟨h, by simp only [Hole.stop]; omega⟩
  · exact key q ⟨by omega, by simp only [Hole.stop]; omega⟩ ⟨le_rfl, by simp only [Hole.stop]; omega⟩

/-- **The buffer's bytes are the leaf's** (`HashLeafP.bytes_of_words`). -/
theorem leaf_bytes {M0 m3 : MachineState} {Qw lp : Word} {ws : List Word} (hws : WordsAt M0 lp ws)
    (h8 : lp.toNat % 8 = 0)
    (h3 : ∀ j < 8 * ws.length, m3.getByte (Qw + BitVec.ofNat 64 j) = M0.getByte (lp + BitVec.ofNat 64 j)) :
    (List.range (8 * ws.length)).map (fun j => m3.getByte (Qw + BitVec.ofNat 64 j)) = ws.flatMap Model.toLeBytes := by
  refine List.ext_getElem (by rw [List.length_map, List.length_range, Proof.Merkle.HashLeafP.length_flat])
    fun j h1 h2 => ?_
  simp only [List.length_map, List.length_range] at h1
  rw [List.getElem_map, List.getElem_range, h3 j h1, Proof.Merkle.HashLeafP.bytes_of_words hws h8 h1]

/-- **Path `k`'s leaf hashed into its buffer** (label 128): `M0` the memory at `PathAt k`, the run since kept in `LW`;
the buffer `Qw` of the leaf's `8 w` bytes in use; the free's registers (`s0` the allocator, `s6` its list, `s8` the
buffer, `s5` its size); the leaf's digest at `0x30`. -/
def Lh (X : Ctx) (k : Nat) (M0 : MachineState) (Qw : Word) (r : Reg → Word) (M : MachineState) : Prop :=
  Loop X k r M0 ∧ FrameW (LW X) M0 M ∧ M.code = M0.code ∧
    (∃ g', AllocAt X.env.alloc M g' (⟨Qw.toNat, alignSize (8 * X.w)⟩ :: X.live)) ∧
    r .x8 = 0xa0002008#64 ∧ r .x22 = 0xa0002008#64 + 8#64 ∧ r .x24 = Qw ∧ r .x21 = BitVec.ofNat 64 (8 * X.w) ∧
    r .x18 = X.path k ∧ DigestAtH M (X.at_ 0x30) (Model.hashLeafRust (X.P k).leaf)

set_option rv_sym.heap true in
-- The allocator's site, `halt`, `memcpy` and `keccak_hash`, and the loads and stores around them, each step through
-- the executor.
set_option maxHeartbeats 500000 in
/-- **A leaf to its digest** (labels 98 to 127): an empty leaf to label 279, else to `Lh`, or the stop where its
buffer finds no room. -/
theorem leaf_hash {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    (O : X.Ok need) (hA8 : L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo = 0xa0002008#64)
    (eA : (0xa0002008#64 : Word).toNat = X.env.alloc.heap) (hF : AffSpecT X.env p L.allocateFirstFit.idx)
    (hcp : MemcpyGH X.env p L.memcpy.idx 16) (hkh : KeccakH X.env p L.keccakHash.idx 1152)
    (hH : HaltH X.env p L.halt.idx)
    {Q : State rvIsa → Prop} {rest : List Frame} {k : Nat} (hstop : Stop X p Q)
    (hE : ∀ R M, PathAt X k R M → (X.P k).leaf = [] →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 558, X.regs .x1, X.top⟩ :: rest, R, M⟩)
    {M0 : MachineState}
    (hT : ∀ Qw R M, Lh X k M0 Qw R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 256, X.regs .x1, X.top⟩ :: rest, R, M⟩)
    {R : Reg → Word} (hA : PathAt X k R M0) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 196, X.regs .x1, X.top⟩ :: rest, R, M0⟩ := by
  obtain ⟨hLp, hx18⟩ := id hA
  obtain ⟨F, ⟨g, hAM, hτ⟩, T, hPh, hFx, hCk, hR⟩ := id hLp
  have C := Ctx.cx O F ⟨g, hAM, hτ⟩
  obtain ⟨h16, -, -, -, hp8, hpl, hph, hll, -⟩ := path_at O C F hPh.2.1 hCk.2.1
  obtain ⟨hP8, hws, hlb⟩ := leaf_buf O C F hPh hCk.2.1
  have hsh := (shape_at hPh hCk.2.1).1
  obtain ⟨lp, hlp⟩ : ∃ lp, X.m.getMem (X.path k + 8#64) = lp := ⟨_, rfl⟩
  rw [hlp] at hP8 hws hlb
  rw [← hx18] at h16 hP8
  rw [hsh] at h16
  have hw := O.win.winFacts
  unfold WinFacts at hw
  have h8w := w8_le O C F hPh hCk.2.1
  have e8w : (BitVec.ofNat 64 (8 * X.w)).toNat = 8 * X.w := by rw [BitVec.toNat_ofNat]; omega
  have hW := O.win.after F.code
  have hroom := O.room'
  have hO := O.room
  have hng := O.need_ge
  have hal := O.align
  have hae := O.alloc
  have hx2 : R .x2 = X.top + 18446744073709551232#64 := F.2.2.1
  have hsp : (X.top + 18446744073709551232#64).toNat = X.top.toNat - 0x180 :=
    Rv64mc.ProofF.Heap.toNat_neg rfl (by omega)
  have hs := hF.site hae (g := g) (lv := X.live) (τ := g.list.hi) le_rfl eA
  have hAS : AllocAtS X.env M0 g X.live := ⟨hAM⟩
  have hstM : X.env.Static M0 := F.static
  obtain ⟨f1, f2, f3, f4⟩ := Rv64mc.ProofF.Auto.allocFacts X.env hW
  have e30 := top_add O (c := 18446744073709551280#64) (by decide)
  have e50 := top_add O (c := 18446744073709551312#64) (by decide)
  have e58 := top_add O (c := 18446744073709551320#64) (by decide)
  have e60 := top_add O (c := 18446744073709551328#64) (by decide)
  simp only [BitVec.toNat_ofNat] at e30 e50 e58 e60
  rv_introT hx2
  rv_symTH hp stop [558, 256] with [hL] using [hs, hH, hcp, hkh]
  all_goals simp only [h16, hP8, shl3, e8w] at *
  -- an empty leaf
  · have h0 : X.w = 0 := by
      have := congrArg BitVec.toNat hc
      rw [BitVec.toNat_ofNat] at this
      simp only [BitVec.toNat_ofNat, Nat.zero_mod] at this
      omega
    exact hE _ _ ⟨hLp.regs rfl, hx18⟩ (List.eq_nil_of_length_eq_zero (hsh.trans h0))
  all_goals
    have hw0 : X.w ≠ 0 := fun h => by first | exact hc_1 (by simp [h]) | exact hc (by simp [h])
    obtain ⟨b, hbl, hba, hbs, hb1, hb2, hb8⟩ := hlb.resolve_left fun h => hw0 (by rw [← hsh, h]; rfl)
  · show 8 * X.w + 1 ≤ 2 ^ 63
    omega
  -- no room: the stop
  · rintro fr st r' m' h2 hacc
    refine hstop fr st r' m' ⟨h2, fun hr => ?_⟩ hacc
    have hn := AffErr.of_eq hret1_16 (w := X.top + 18446744073709551320#64) (by omega) hc
    refine galloc_none_not_room hAM.1 hτ (by decide) hn ?_
    have key : alignSize (8 * X.w) ≤ merkleP X.w (X.regs .x15).toNat := by
      unfold merkleP
      refine le_trans (le_of_eq ?_) (le_max_left _ _)
      unfold allocP
      split_ifs with hz
      · simp only [GenF.Layouts.K.byteSize] at hz; omega
      · rfl
    unfold Room at hr ⊢
    omega
  all_goals
    obtain ⟨q, g', hN⟩ := AffNew.of_ne hret1_16 (w := X.top + 18446744073709551320#64) (by omega) hc
    have hq := hN.ptr (X.top + 18446744073709551312#64) (by omega)
    have hD := hN.done (X.top + 18446744073709551328#64) (by omega)
    have hlo := hD.lo
    have hhi := hD.hi
    have hal8 := hD.al8
    have hle := le_alignSize (8 * X.w)
  -- `memcpy`'s source, destination, apart
  · refine .inr ⟨inWindow_iff.2 (.inl ⟨?_, ?_⟩), .inl ?_⟩ <;> (try simp only [BitVec.toNat_ofNat]) <;> omega
  · exact .inr (.inr ⟨by omega, by omega⟩)
  · rw [hq]
    exact new_apart hD hbl (a := lp.toNat) (n := 8 * X.w) (by omega) (by omega) hle
  -- `keccak_hash`'s input and output
  · refine .inr ⟨inWindow_iff.2 (.inl ⟨?_, ?_⟩), .inl ?_⟩ <;> (try simp only [BitVec.toNat_ofNat]) <;> omega
  · show _ ∨ (MachineState.getMem m1 (X.top + 18446744073709551312#64)).toNat + (BitVec.ofNat 64 (8 * X.w)).toNat ≤
      (X.top + 18446744073709551280#64).toNat
    right
    simp only [BitVec.toNat_ofNat]
    omega
  -- the cut at label 128
  simp only [hA8] at hret3_14 hret3_16 hret3_17 hret3_18 ⊢
  set Qw := MachineState.getMem m1 (X.top + 18446744073709551312#64) with hQw
  have hb8' : lp.toNat % 8 = 0 := hba ▸ hb8
  have e58' : (X.top + 18446744073709551312#64 + 8).toNat = X.top.toNat - 0x130 + 8 := by
    rw [BitVec.toNat_add, e50]; simp; omega
  have e60' : (X.top + 18446744073709551312#64 + 16).toNat = X.top.toNat - 0x130 + 16 := by
    rw [BitVec.toNat_add, e50]; simp; omega
  have hsc : ∀ a : Word, X.env.stackLimit.toNat ≤ a.toNat → a.toNat < X.top.toNat - 0x180 → LW X a :=
    fun a h1 h2 => .inr ⟨h1, .inl (by rw [O.sp_toNat]; exact h2)⟩
  have hsc2 : ∀ a : Word, X.top.toNat - 0x150 ≤ a.toNat → a.toNat < X.top.toNat - 0x68 → LW X a :=
    fun a h1 h2 => .inr ⟨by omega, .inr (.inr ⟨by rw [O.sp_toNat]; omega, by rw [O.sp_toNat]; omega⟩)⟩
  have k1 : FrameW (LW X) M0 m1 := FrameW.mono hret1_14 fun a ha => by
    rcases ha with h | h | h | h
    · exact .inl h
    · exact hsc2 _ (by rw [h]; omega) (by rw [h]; omega)
    · exact hsc2 _ (by rw [h]; omega) (by rw [h]; omega)
    · exact hsc2 _ (by rw [h]; omega) (by rw [h]; omega)
  have k3 : FrameW (LW X) M0 m3 :=
    (k1.setMem (.inl (StepW.static (by omega) (by omega)))).trans hret3_14 fun a ha => by
      rcases ha with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hsc a h1 (by rw [hsp] at h2; exact h2)
      · exact .inl (hD.stepW (by simp only [Hole.Mem, Hole.stop]; omega))
  have k4 : FrameW (LW X) M0 m4 := k3.trans hret4_14 fun a ha => by
    rcases ha with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hsc a h1 (by rw [hsp] at h2; exact h2)
    · exact hsc2 a (by rw [e30] at h1; omega) (by rw [e30] at h2; omega)
  have hcode : m4.code = M0.code := by rw [hret4_17, hret3_18, MachineState.code_setMem, hret1_17]
  have hA4 : AllocAt X.env.alloc m4 g' (⟨q, alignSize (8 * X.w)⟩ :: X.live) := by
    refine Auto.allocAt_frame (Auto.allocAt_frame hD.mem hret3_14 fun a ha => ?_) hret4_14 fun a ha => ?_
    · rcases ha with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Auto.keepA_out hD.mem.1 ⟨by omega, by omega⟩
      · exact hD.keepA (by simp only [Hole.Mem, Hole.stop]; omega)
    · rcases ha with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Auto.keepA_out hD.mem.1 ⟨by omega, by omega⟩
      · rw [e30] at h1 h2
        exact Auto.keepA_out hD.mem.1 ⟨by omega, by omega⟩
  have hbytes : ∀ j < 8 * (X.P k).leaf.length,
      m3.getByte (Qw + BitVec.ofNat 64 j) = M0.getByte (lp + BitVec.ofNat 64 j) := fun j hj => by
    rw [hsh] at hj
    rw [hret3_16 j hj]
    refine getByte_congr ?_
    have ej : (alignToDword (lp + BitVec.ofNat 64 j)).toNat = (lp.toNat + j) / 8 * 8 := by
      rw [toNat_alignToDword, toNat_add_ofNat (by omega)]; omega
    rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]
    refine hret1_14 _ fun h => ?_
    rcases h with (⟨h1, h2⟩ | h | ⟨h1, h2⟩ | ⟨h1, h2, hp⟩) | h | h | h
    · omega
    · exact h.elim
    · omega
    · exact hp ⟨b, hbl, by simp, by simp only [Hole.Mem, Hole.stop]; omega⟩
    · rw [h] at ej; omega
    · rw [h] at ej; omega
    · rw [h] at ej; omega
  have hd : DigestAtH m4 (X.at_ 0x30) (Model.hashLeafRust (X.P k).leaf) := by
    simp only [Ctx.at_eq, BitVec.reduceAdd]
    unfold Model.hashLeafRust
    rw [← leaf_bytes hws hb8' hbytes, hsh]
    exact hret4_16
  exact hT Qw _ _ ⟨hLp.regs rfl, k4, hcode, ⟨g', hq ▸ hA4⟩, rfl, rfl, rfl, rfl, hx18, hd⟩

/-- **A digest kept** where every doubleword over it is. -/
theorem dig_keep {m P : MachineState} {x : Word} {d : List (BitVec 8)} (hd : DigestAtH m x d)
    (h : ∀ y : Word, (alignToDword x).toNat ≤ y.toNat → y.toNat < x.toNat + 32 → P.getMem y = m.getMem y) :
    DigestAtH P x d := by
  obtain ⟨hl, hb⟩ := hd
  refine ⟨hl, hb.keep fun k hk => getByte_congr (h _ ?_ ?_)⟩
  · rw [toNat_alignToDword, toNat_alignToDword, toNat_add_ofNat (by have := hb.1; omega)]; omega
  · rw [toNat_alignToDword, toNat_add_ofNat (by have := hb.1; omega)]
    have : d.length = 32 := hl
    omega

set_option rv_sym.heap true in
/-- **The leaf's buffer freed** (labels 128 to 136): `deallocate` and `used` lowered, from `Lh` to `Lf k`. -/
theorem leaf_free {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    (O : X.Ok need) (eA : (0xa0002008#64 : Word).toNat = X.env.alloc.heap)
    (hdl : DeallocSpecTC X.env p L.deallocate.idx 80) {Q : State rvIsa → Prop} {rest : List Frame} {k : Nat}
    (hT : ∀ R M, Lf X k R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 274, X.regs .x1, X.top⟩ :: rest, R, M⟩)
    {M0 : MachineState} {Qw : Word} {R : Reg → Word} {M : MachineState} (hA : Lh X k M0 Qw R M) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 256, X.regs .x1, X.top⟩ :: rest, R, M⟩ := by
  obtain ⟨hLp, hk, hcode, ⟨g', hA'⟩, r8, r22, r24, r21, r18, hd⟩ := hA
  obtain ⟨F, ⟨g, hAM, hτ⟩, T, hPh, hFx, hCk, hR⟩ := id hLp
  obtain ⟨l', hdl', -, -, -⟩ := deallocate_canon g'.list _ _ hA'.1.2.2.1 (List.mem_cons_self ..)
  have hs := hdl.site O.alloc (lv := _ :: X.live) (rest := X.live) (List.mem_cons_self ..)
    (List.erase_cons_head ..) hdl' eA
  have hAS : AllocAtS X.env M g' _ := ⟨hA'⟩
  have hW := O.win.after (hcode.trans F.code)
  have hroom := O.room'
  have hO := O.room
  have hng := O.need_ge
  have hal := O.align
  have hw := O.win.winFacts
  unfold WinFacts at hw
  obtain ⟨f1, f2, f3, f4⟩ := Rv64mc.ProofF.Auto.allocFacts X.env hW
  have hsp : (X.top + 18446744073709551232#64).toNat = X.top.toNat - 0x180 :=
    Rv64mc.ProofF.Heap.toNat_neg rfl (by omega)
  have eA8 : (0xa0002008#64 + 8#64 : Word).toNat = X.env.alloc.heap + 8 := by rw [← eA]; rfl
  have hx2 : R .x2 = X.top + 18446744073709551232#64 := F.2.2.1
  rv_introT hx2
  have C := Ctx.cx O F ⟨g, hAM, hτ⟩
  have h8w := w8_le O C F hPh hCk.2.1
  rv_symTH hp stop [274] with [hL] using [hs]
  · exact (Fr.lw O C F hk hcode F.2.2.1).static
  · show alignSize (R .x21).toNat = alignSize (8 * X.w)
    rw [r21, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [r8] at ⊢
  have e30 := O.at_toNat (o := 0x30) (by omega)
  have hkF : FrameW (LW X) M0 (m1.setMem 0xa0002008#64 (m1.getMem 0xa0002008#64 - r1 .x11)) :=
    (hk.trans hret1_14 fun a ha => .inl ha).setMem (.inl (StepW.static (by omega) (by omega)))
  refine hT _ _ ⟨Loop.lw O hLp hkF (by rw [MachineState.code_setMem, hret1_19, hcode]) rfl
    ⟨_, hret1_18.get, (GhostOk.hi_le_of_same hAM.1 hret1_18.get.1 X.env.alloc_ok.2.1).trans hτ⟩, r18, ?_⟩
  refine dig_keep hd fun y h1 h2 => ?_
  rw [toNat_alignToDword, e30] at h1
  rw [e30] at h2
  rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]
  refine hret1_14 _ fun h => ?_
  rcases h with ⟨h1, h2⟩ | h | ⟨h1, h2⟩ | ⟨h1, h2, -⟩
  · rw [hsp] at h2; omega
  · exact h.elim
  · omega
  · omega

/-- **A nonempty leaf** (labels 98 to 136): an empty one to label 279, else to `Lf k`, or the stop where its buffer
finds no room. -/
theorem leaf_cons {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    (O : X.Ok need) (hA8 : L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo = 0xa0002008#64)
    (eA : (0xa0002008#64 : Word).toNat = X.env.alloc.heap) (hF : AffSpecT X.env p L.allocateFirstFit.idx)
    (hcp : MemcpyGH X.env p L.memcpy.idx 16) (hkh : KeccakH X.env p L.keccakHash.idx 1152)
    (hdl : DeallocSpecTC X.env p L.deallocate.idx 80) (hH : HaltH X.env p L.halt.idx)
    {Q : State rvIsa → Prop} {rest : List Frame} {k : Nat} (hstop : Stop X p Q)
    (hE : ∀ R M, PathAt X k R M → (X.P k).leaf = [] →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 558, X.regs .x1, X.top⟩ :: rest, R, M⟩)
    (hT : ∀ R M, Lf X k R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 274, X.regs .x1, X.top⟩ :: rest, R, M⟩)
    {R : Reg → Word} {M : MachineState} (hA : PathAt X k R M) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 196, X.regs .x1, X.top⟩ :: rest, R, M⟩ :=
  leaf_hash hp hL O hA8 eA hF hcp hkh hH hstop hE (fun _ _ _ h => leaf_free hp hL O eA hdl hT h) hA

end Rv64mc.ProofF.Transcript.Merkle
