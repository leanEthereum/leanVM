/-
  Rv64mcFaithful.ProofF.Walk.PCommon

  **What `walk`'s parts P1 and P2 share** (labels 0 to 214): the frame's numbers from `Fx` (`sp = top - 0x620`, the
  cuts' slots `Cut.sl` as offsets from `V.sp`), the stack below the entry's top as a run's write set (`SW`), the
  public input's and the IV's words read from their bytes (`pack8`, `pi_word`, `digest_word`), and the Model's facts
  at the transcript `verify_execution` starts (`walkT0`).

  ## Main definitions

  * `zb`, `SW`, `iw`, `WS`

  ## Main results

  * `pack8`, `digest_word`, `byte_word`, `pi_word`
  * `Ok.frn`, `Ok.sp_eq`, `Ok.sl_eq`, `Ok.sl_toNat`, `Ok.sw_sl`, `Ok.sl_ne`, `Ok.align_sl`, `Ok.readOk`
  * `SW.trans`, `SW.setMem`, `SW.call`, `Ok.saved_keep`, `Ok.hw_of_sw`, `Ok.hw_call`, `Ok.saved_call`
  * `bytecode_keep`, `Ok.bytecode_of`, `words_of`, `words_keep`, `ofNat_ne`, `length_keccakF`, `newLanes_getD`
  * `not_nextScalarsFail_walkT0`, `bottom_le_hi`, `post_hi`
  * `Ok.fr_ws`, `Ok.tr_ws`: `Fr` and `Tr` kept by a segment's write set `WS`
-/

import Rv64mcFaithful.ProofF.Walk.Parts
import Rv64mcFaithful.ProofF.Walk.Obligations.Ground
import Rv64mcFaithful.ProofF.Shared.Lemmas.TranscriptFail
import Rv64mcFaithful.ProofF.Shared.Lemmas.Transcript
import Rv64mc.TacticH.SymTH
import Rv64mc.Proof.Hash.DigestWords
import Rv64mc.Proof.Transcript.Bytes
import Rv64mc.Proof.Transcript.SpongeMem
import Rv64mc.Proof.Hash.KeccakF.Defs

namespace Rv64mc.ProofF.Walk

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Compile
open Rv64mc.GenF.Verifier.Walk (Link tmpl)

/-! ## Words from bytes -/

/-- The byte `i` of `w`, zero-extended, as a load of one byte gives it. -/
abbrev zb (w : Word) (i : Nat) : Word := BitVec.zeroExtend 64 (extractByte w i)

/-- **A doubleword reassembled from its bytes** in the order of the inlined `Digest::words` (labels 18 to 109). -/
theorem pack8 (w : Word) :
    (zb w 7 <<< 24 ||| zb w 6 <<< 16 ||| (zb w 5 <<< 8 ||| zb w 4)) <<< 32 |||
      (zb w 3 <<< 24 ||| zb w 2 <<< 16 ||| (zb w 1 <<< 8 ||| zb w 0)) = w := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [zb, extractByte, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.zeroExtend_eq_setWidth,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]
  interval_cases i <;> simp

/-- Word `j` of a digest at an 8-aligned address: `Digest::words`' word `j`. -/
theorem digest_word {m : MachineState} {a : Word} {d : List (BitVec 8)} (h : DigestAt m a d) (ha : a.toNat % 8 = 0)
    {j : Nat} (hj : j < 4) :
    m.getMem (a + BitVec.ofNat 64 (8 * j)) = (Model.digestWordsRust d).getD j 0 := by
  have hl : d.length = 32 := h.1
  rw [getMem_of_bytes h.2 ha (by omega)]
  simp only [Model.digestWordsRust]
  rw [List.getD_eq_getElem _ _ (by simp; omega)]
  simp only [List.getElem_map, List.getElem_range]
  exact (Rv64mc.Proof.Hash.DigestWords.fromLeBytes_eq_packBytes (by simp [hl]; omega)).symm

/-- Byte `8 j + i` of an 8-aligned region is byte `i` of its word `j`. -/
theorem byte_word {m : MachineState} {a : Word} (ha : a.toNat % 8 = 0) (hn : a.toNat + 32 < 2 ^ 64) {j i : Nat}
    (hj : j < 4) (hi : i < 8) :
    m.getByte (a + BitVec.ofNat 64 (8 * j + i)) = extractByte (m.getMem (a + BitVec.ofNat 64 (8 * j))) i := by
  have e : a + BitVec.ofNat 64 (8 * j + i) = a + BitVec.ofNat 64 (8 * j) + BitVec.ofNat 64 i := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [e, getByte_aligned (by rw [toNat_add_ofNat (by omega)]; omega) hi]

/-- **Word `j` of the public input, from its bytes** as the inlined `Digest::words` loads them. -/
theorem pi_word {m : MachineState} {a : Word} {d : List (BitVec 8)} (h : DigestAt m a d) (ha : a.toNat % 8 = 0)
    (hn : a.toNat + 32 < 2 ^ 64) {j : Nat} (hj : j < 4) :
    (BitVec.zeroExtend 64 (m.getByte (a + BitVec.ofNat 64 (8 * j + 7))) <<< 24 |||
          BitVec.zeroExtend 64 (m.getByte (a + BitVec.ofNat 64 (8 * j + 6))) <<< 16 |||
        (BitVec.zeroExtend 64 (m.getByte (a + BitVec.ofNat 64 (8 * j + 5))) <<< 8 |||
          BitVec.zeroExtend 64 (m.getByte (a + BitVec.ofNat 64 (8 * j + 4))))) <<< 32 |||
      (BitVec.zeroExtend 64 (m.getByte (a + BitVec.ofNat 64 (8 * j + 3))) <<< 24 |||
          BitVec.zeroExtend 64 (m.getByte (a + BitVec.ofNat 64 (8 * j + 2))) <<< 16 |||
        (BitVec.zeroExtend 64 (m.getByte (a + BitVec.ofNat 64 (8 * j + 1))) <<< 8 |||
          BitVec.zeroExtend 64 (m.getByte (a + BitVec.ofNat 64 (8 * j + 0))))) =
      Cut.pw d j := by
  simp only [byte_word ha hn hj (by decide : 7 < 8), byte_word ha hn hj (by decide : 6 < 8),
    byte_word ha hn hj (by decide : 5 < 8), byte_word ha hn hj (by decide : 4 < 8),
    byte_word ha hn hj (by decide : 3 < 8), byte_word ha hn hj (by decide : 2 < 8),
    byte_word ha hn hj (by decide : 1 < 8), byte_word ha hn hj (by decide : 0 < 8)]
  exact (pack8 _).trans (digest_word h ha hj)

/-- Word `k` of the bytecode's Fiat-Shamir IV. -/
abbrev iw (bc : Model.BytecodeRust) (k : Nat) : Word := (Model.digestWordsRust bc.fiatShamirIv).getD k 0

/-! ## The frame's numbers -/

/-- **The stack below the entry's top**, every store and callee of P1 writes inside it. -/
def SW (V : Ent) (M M' : MachineState) : Prop :=
  FrameW (fun a => V.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < V.top.toNat) M M'

variable {V : Ent} {L : Link} {need : Nat}

theorem Ok.frn (hO : Ok V L need) : V.sp.toNat + 0x620 = V.top.toNat ∧
    V.env.stackLimit.toNat + need ≤ V.top.toNat ∧ 0x620 ≤ need ∧ V.top.toNat ≤ 0xc0000000 ∧
    0xa0000000 ≤ V.env.stackLimit.toNat :=
  hO.fx.ctx.fr

theorem Ok.sp_eq (hO : Ok V L need) : Cut.spOf V.R0 = V.sp := by
  rw [Cut.spOf, hO.fx.r0sp, hO.fx.hsp]; bv_omega

theorem Ok.sl_eq (hO : Ok V L need) (o : Nat) : Cut.sl V.R0 o = V.sp + BitVec.ofNat 64 o := by
  rw [Cut.sl, hO.sp_eq]

theorem Ok.sl_toNat (hO : Ok V L need) {o : Nat} (ho : o < 0x620) :
    (V.sp + BitVec.ofNat 64 o).toNat = V.sp.toNat + o := by
  have := hO.frn; exact toNat_add_ofNat (by omega)

theorem Ok.sw_sl (hO : Ok V L need) {o : Nat} (ho : o < 0x620) :
    V.env.stackLimit.toNat ≤ (V.sp + BitVec.ofNat 64 o).toNat ∧ (V.sp + BitVec.ofNat 64 o).toNat < V.top.toNat := by
  have := hO.frn; rw [hO.sl_toNat ho]; omega

theorem Ok.sl_ne (hO : Ok V L need) {o o' : Nat} (ho : o < 0x620) (ho' : o' < 0x620) (h : o ≠ o') :
    V.sp + BitVec.ofNat 64 o ≠ V.sp + BitVec.ofNat 64 o' := fun he => h (by
  have := congrArg BitVec.toNat he
  rwa [hO.sl_toNat ho, hO.sl_toNat ho', Nat.add_left_cancel_iff] at this)

/-- An 8-aligned frame slot is its own doubleword. -/
theorem Ok.align_sl (hO : Ok V L need) {o : Nat} (ho : o < 0x620) (ha : o % 8 = 0) :
    alignToDword (V.sp + BitVec.ofNat 64 o) = V.sp + BitVec.ofNat 64 o := by
  have hfr := hO.frn
  have hal : V.top.toNat % 16 = 0 := hO.fx.ctx.al
  apply BitVec.eq_of_toNat_eq
  rw [toNat_alignToDword, hO.sl_toNat ho]; omega

theorem SW.trans {M M1 M2 : MachineState} (h1 : SW V M M1) (h2 : SW V M1 M2) : SW V M M2 :=
  fun a ha => (h2 a ha).trans (h1 a ha)

theorem SW.setMem (hO : Ok V L need) {M M1 : MachineState} (h : SW V M M1) {o : Nat} (ho : o < 0x620) (v : Word) :
    SW V M (M1.setMem (V.sp + BitVec.ofNat 64 o) v) :=
  FrameW.setMem h (hO.sw_sl ho)

/-- **A call writing the stack below the entry's top keeps `SW`.** -/
theorem SW.call {M M1 M2 : MachineState} {W : Word → Prop} (h : SW V M M1) (hf : FrameW W M1 M2)
    (hW : ∀ a, W a → V.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < V.top.toNat) : SW V M M2 :=
  h.trans fun a ha => hf a fun hw => ha (hW a hw)

/-- **The saves kept** by writes below `sp + 0x5b8`. -/
theorem Ok.saved_keep (hO : Ok V L need) {M M' : MachineState} {W : Word → Prop} (hf : FrameW W M M')
    (hW : ∀ a, W a → a.toNat < V.sp.toNat + 0x5b8) (hs : Cut.Saved V.R0 M) : Cut.Saved V.R0 M' :=
  hO.fx.ctx.km M M' (fun o ho h => by
    have ho' : o < 0x620 := ho
    rcases h with h | h
    · exact absurd h (Nat.not_lt_zero _)
    · have h' : 0x5b8 ≤ o := h
      exact hf _ fun hw => by
        have := hW _ hw
        have e : (Layout.Tables.sl V.sp o).toNat = V.sp.toNat + o := hO.sl_toNat ho'
        omega) hs

/-- `WordsAt` from each word, by `getD`. -/
theorem words_of {M : MachineState} {a : Word} {ws : List Word} (hn : a.toNat + 8 * ws.length < 2 ^ 64)
    (h : ∀ k, k < ws.length → M.getMem (a + BitVec.ofNat 64 (8 * k)) = ws.getD k 0) : WordsAt M a ws :=
  ⟨hn, fun k hk => by rw [h k hk, List.getD_eq_getElem]⟩

/-- `WordsAt` kept where each word is. -/
theorem words_keep {m m' : MachineState} {a : Word} {ws : List Word} (h : WordsAt m a ws)
    (hk : ∀ j < ws.length, m'.getMem (a + BitVec.ofNat 64 (8 * j)) = m.getMem (a + BitVec.ofNat 64 (8 * j))) :
    WordsAt m' a ws :=
  ⟨h.1, fun j hj => by rw [hk j hj]; exact h.2 j hj⟩

/-- Distinct offsets below `2^64` are distinct words. -/
theorem ofNat_ne {o o' : Nat} (ho : o < 2 ^ 64) (ho' : o' < 2 ^ 64) (h : o ≠ o') :
    BitVec.ofNat 64 o ≠ BitVec.ofNat 64 o' := fun he => h (by
  have := congrArg BitVec.toNat he
  simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ho, Nat.mod_eq_of_lt ho'] using this)

/-- `keccak_f`'s lanes are `25`. -/
theorem length_keccakF {ws : List Word} (h : ws.length = 25) : (Model.keccakFRust ws).length = 25 :=
  Rv64mc.Proof.Hash.KeccakF.length_stAt h 0

/-- **`Sponge::new`'s lanes**, by `getD`: the IV's words, the public input's, zeros. -/
theorem newLanes_getD (bc : Model.BytecodeRust) (pi : List (BitVec 8)) {j : Nat} (hj : j < 25) :
    (Model.newLanes bc.fiatShamirIv pi).getD j 0 =
      if j < 4 then iw bc j else if j < 8 then Cut.pw pi (j - 4) else 0 :=
  Rv64mc.Proof.Transcript.newLanes_getD _ _ hj

/-! ## The Model at `walkT0` -/

/-- **`next_scalars` cannot panic at `walkT0`**: no ground challenge waits. -/
theorem not_nextScalarsFail_walkT0 (bc : Model.BytecodeRust) (pi : List (BitVec 8)) (pf : Proof) (n : Nat) :
    ¬ nextScalarsFail n (walkT0 bc pi pf) :=
  not_nextScalarsFail (Obligations.walkT0_ground0 bc pi pf)

/-- **A frame range is readable** by a callee entered with `sp`: in the stack window, at or above `sp`. -/
theorem Ok.readOk (hO : Ok V L need) {o n : Nat} (ho : o + n ≤ 0x620) (ha : o % 8 = 0) :
    ReadOk V.env V.sp (V.sp + BitVec.ofNat 64 o) n := by
  have hfr := hO.frn
  have hal : V.top.toNat % 16 = 0 := hO.fx.ctx.al
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact .inl rfl
  refine .inr ⟨inWindow_iff.2 (.inr ⟨?_, ?_⟩), .inr ?_⟩ <;>
    simp only [hO.sl_toNat (show o < 0x620 by omega), BitVec.toNat_ofNat] <;> omega

/-! ## `walk`'s write set through its stores and calls -/

/-- **The stack below the entry's top is in `walk`'s write set.** -/
theorem Ok.hw_of_sw (hO : Ok V L need) {M : MachineState} (h : SW V V.m0 M) :
    FrameW (HeapW V.env V.live [] WalkOut V.R0 V.m0) V.m0 M :=
  FrameW.mono h fun a ha => .inl ⟨ha.1, by rw [hO.fx.r0sp]; exact ha.2⟩

/-- **A call inside `walk`'s write set**: its stack below the frame, its `out` in the stack below the entry's top,
the allocator's static, the heap outside the blocks in use (the entry's among them, none owned). -/
theorem Ok.hw_call (hO : Ok V L need) {M M' : MachineState} {lv own : List Hole} {sp' : Word}
    {out : Word → Prop} (h : FrameW (HeapW V.env V.live [] WalkOut V.R0 V.m0) V.m0 M)
    (hc : FrameW (MayWriteH V.env.stackLimit V.env.alloc lv own sp' out) M M') (hsp : sp'.toNat ≤ V.top.toNat)
    (hout : ∀ a, out a → V.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < V.top.toNat)
    (hsub : ∀ b ∈ V.live, b ∈ lv ∧ b ∉ own) :
    FrameW (HeapW V.env V.live [] WalkOut V.R0 V.m0) V.m0 M' :=
  h.trans hc fun a ha => by
    have hr := hO.fx.r0sp
    rcases ha with ha | ha | ha | ⟨h1, h2, h3⟩
    · exact .inl ⟨ha.1, by rw [hr]; omega⟩
    · exact .inl ⟨(hout a ha).1, by rw [hr]; exact (hout a ha).2⟩
    · exact .inr (.inr (.inl ha))
    · exact .inr (.inr (.inr ⟨h1, h2, fun ⟨b, hb, _, hm⟩ => h3 ⟨b, (hsub b hb).1, (hsub b hb).2, hm⟩⟩))

/-- **A call keeps the saves** where its stack, its `out`, the allocator's static and the heap lie below
`sp + 0x5b8`. -/
theorem Ok.saved_call (hO : Ok V L need) {M M' : MachineState} {lv own : List Hole} {sp' : Word}
    {out : Word → Prop} (hc : FrameW (MayWriteH V.env.stackLimit V.env.alloc lv own sp' out) M M')
    (hsp : sp'.toNat ≤ V.sp.toNat) (hout : ∀ a, out a → a.toNat < V.sp.toNat + 0x5b8) (hs : Cut.Saved V.R0 M) :
    Cut.Saved V.R0 M' :=
  hO.saved_keep hc (fun a ha => by
    have hly := V.env.layout
    have hst := V.env.stat_le_stack
    have hfr := hO.frn
    rcases ha with ha | ha | ha | ha
    · omega
    · exact hout a ha
    · omega
    · omega) hs

/-! ## The bytecode kept -/

/-- **The bytecode kept** where its header's 64 bytes and every block it owns are (each 8-aligned, below `2^64`). -/
theorem bytecode_keep {M M' : MachineState} {res : Word} {bc : Model.BytecodeRust} {bufs : List Hole}
    (h : BytecodeNew.BytecodeAtH M res bc bufs) (hres : res.toNat + 64 < 2 ^ 64)
    (hb : ∀ b ∈ bufs, b.addr % 8 = 0 ∧ b.addr + b.size < 2 ^ 64)
    (hk : ∀ y : Word, (res.toNat ≤ y.toNat ∧ y.toNat < res.toNat + 64) ∨ (∃ b ∈ bufs, b.Mem y.toNat) →
      M'.getMem y = M.getMem y) :
    BytecodeNew.BytecodeAtH M' res bc bufs := by
  obtain ⟨hlen, hiv, hcap, hnl, ⟨o, bbs, ho, hos, ⟨hlb, hbi⟩, rfl⟩, hnd⟩ := h
  have hw : ∀ c : Nat, c < 64 → M'.getMem (res + BitVec.ofNat 64 c) = M.getMem (res + BitVec.ofNat 64 c) :=
    fun c hc => hk _ (.inl (by rw [toNat_add_ofNat (by omega)]; omega))
  have h8 : M'.getMem (res + 8#64) = M.getMem (res + 8#64) := hw 8 (by norm_num)
  obtain ⟨ho8, hon⟩ := hb o (by simp)
  have hsz : 24 * bc.blocks.length ≤ o.size := hos ▸ le_alignSize _
  refine ⟨(hw 24 (by norm_num)).trans hlen, Rv64mc.Proof.Transcript.digest_keep hiv fun y h1 h2 => hk y (.inl ?_),
    (hk res (.inl ⟨le_refl _, by omega⟩)).trans hcap, (hw 16 (by norm_num)).trans hnl,
    ⟨o, bbs, by rw [h8]; exact ho, hos, ⟨hlb, fun i hi hi' => ?_⟩, rfl⟩, hnd⟩
  · rw [toNat_alignToDword, toNat_add_ofNat (by omega)] at h1
    rw [toNat_add_ofNat (by omega)] at h2
    omega
  rw [h8]
  obtain ⟨h0, h16, hrs⟩ := hbi i hi hi'
  have ea : (M.getMem (res + 8#64) + BitVec.ofNat 64 (24 * i)).toNat = o.addr + 24 * i := by
    rw [toNat_add_ofNat (by omega), ho]
  have hwo : ∀ c : Nat, c < 24 →
      M'.getMem (M.getMem (res + 8#64) + BitVec.ofNat 64 (24 * i) + BitVec.ofNat 64 c) =
        M.getMem (M.getMem (res + 8#64) + BitVec.ofNat 64 (24 * i) + BitVec.ofNat 64 c) := fun c hc =>
    hk _ (.inr ⟨o, by simp, by rw [toNat_add_ofNat (by omega), ea]; simp only [Hole.Mem, Hole.stop]; omega⟩)
  have hmem : ∀ b ∈ bbs[i], b ∈ o :: bbs.flatten := fun b hb' =>
    List.mem_cons_of_mem _ (List.mem_flatten.2 ⟨_, List.getElem_mem hi', hb'⟩)
  refine ⟨?_, (hwo 16 (by norm_num)).trans h16, ?_⟩
  · have := hwo 0 (by norm_num)
    rw [BitVec.add_zero] at this
    exact this.trans h0
  rw [hwo 8 (by norm_num)]
  rcases hrs with hrs | ⟨r, pbs, hrb, hq, hrsz, hra⟩
  · exact .inl hrs
  refine .inr ⟨r, pbs, hrb, hq, hrsz, hra.keep (fun b hb' => ?_) fun y hy => hk y (.inr ?_)⟩
  · have := hb b (hmem b (by rw [hrb]; exact List.mem_cons_of_mem _ hb')); omega
  · have hr := hb r (hmem r (by rw [hrb]; exact List.mem_cons_self))
    have := le_alignSize (32 * (bc.blocks[i]).length)
    rcases hy with hy | ⟨b, hb', hm⟩
    · exact ⟨r, hmem r (by rw [hrb]; exact List.mem_cons_self), by simp only [Hole.Mem, Hole.stop]; omega⟩
    · exact ⟨b, hmem b (by rw [hrb]; exact List.mem_cons_of_mem _ hb'), hm⟩

/-- **The bytecode kept by `walk`'s write set**: its header in the caller's stack, apart from the slot; its blocks
in use at entry. -/
theorem Ok.bytecode_of (hO : Ok V L need) {M : MachineState}
    (hf : FrameW (HeapW V.env V.live [] WalkOut V.R0 V.m0) V.m0 M) :
    BytecodeNew.BytecodeAtH M (V.R0 .x11) V.bc V.bbs := by
  have hpre := hO.fx.pre
  have hfr := hO.frn
  have h10 := hpre.2.2.1
  have h11 := hpre.2.2.2.1
  have hap := hpre.2.2.2.2.2.2.1
  have hblk : ∀ b ∈ V.bbs, b ∈ V.live ∧ InHeapB V.env b := fun b hb =>
    hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2 b (List.mem_append_left _ hb)
  have hly := V.env.layout
  have hao := V.env.alloc_ok
  have hst := V.env.stat_le_stack
  have hr := hO.fx.r0sp
  unfold OnCallerStack at h10 h11
  unfold Apart at hap
  simp only [GenF.Layouts.Bytecode.byteSize, GenF.Layouts.ResultSummary.byteSize, hr] at h10 h11 hap
  refine bytecode_keep hpre.2.2.2.2.2.2.2.2.2.1 (by omega)
    (fun b hb => by have := (hblk b hb).2; unfold InHeapB at this; omega) fun y hy => hf y fun hw => ?_
  unfold HeapW MayWriteH WalkOut at hw
  simp only [GenF.Layouts.ResultSummary.byteSize, hr] at hw
  rcases hy with hy | ⟨b, hb, hm⟩
  · rcases hw with hw | hw | hw | hw <;> omega
  · have hh := (hblk b hb).2
    unfold InHeapB at hh
    simp only [Hole.Mem, Hole.stop] at hm
    rcases hw with hw | hw | hw | ⟨-, -, hw⟩
    · omega
    · omega
    · unfold AllocEnv.Ok at hao; omega
    · exact hw ⟨b, (hblk b hb).1, List.not_mem_nil, hm⟩

/-! ## The heap's top after a call -/

/-- The end of the highest block in use is at least the heap's bottom. -/
theorem bottom_le_hi {l : HoleList} {live : List Hole} (hc : Canon l live) (hbt : l.bottom ≤ l.top) :
    l.bottom ≤ l.hi := by
  unfold HoleList.hi topOf
  rcases holes_cases l.holes with he | ⟨init, last, he⟩
  · simp [he, hbt]
  · simp only [he, List.getLast?_append, List.getLast?_singleton, Option.some_or]
    have := hc.hole last (by rw [he]; simp)
    split <;> omega

/-- **A call's top within `τ + D`**, with or without room: `PostRel.hi_le` where `τ + D` is below the heap's top,
the heap's top itself otherwise. -/
theorem post_hi {ae : AllocEnv} {h h' : LHeap} {live own live' : List Hole} {τ D : Nat}
    (hg : GhostOk ae h live) (hτ : h.list.hi ≤ τ) (hg' : GhostOk ae h' live') (hr : PostRel live own τ D live')
    (hbt : ae.bottom ≤ ae.top) : h'.list.hi ≤ τ + D := by
  rcases Nat.lt_or_ge ae.top (τ + D) with ht | ht
  · have := hg'.2.2.1.hi_le_top; rw [hg'.2.1] at this; omega
  · have hb := bottom_le_hi hg.2.2.1 (by rw [hg.1, hg.2.1]; exact hbt)
    rw [hg.1] at hb
    exact PostRel.hi_le hg hτ hg' hr ht (by omega)

/-! ## A segment's write set -/

/-- **A segment's write set** from a cut with `lv` in use: the stack below `sp`, the frame's slots `out`, the
allocator's static, the heap outside the blocks in use. -/
abbrev WS (V : Ent) (lv : List Hole) (out : Word → Prop) : Word → Prop :=
  MayWriteH V.env.stackLimit V.env.alloc lv [] V.sp out

/-- **`Fr` kept by a run within `WS`** whose slots lie below the saved registers and whose blocks in use include
the entry's. -/
theorem Ok.fr_ws (hO : Ok V L need) {lv : List Hole} {out : Word → Prop} {r r' : Reg → Word} {M M' : MachineState}
    (hout : ∀ a, out a → V.sp.toNat ≤ a.toNat ∧ a.toNat < V.sp.toNat + 0x5b8)
    (h : Cut.Fr V.env V.bc V.pi V.pf V.bbs V.pbs V.live V.R0 V.m0 V.τ r M) (hf : FrameW (WS V lv out) M M')
    (hlv : ∀ b ∈ V.live, b ∈ lv) (h2 : r' .x2 = V.sp) (hst : V.env.Static M') (hcd : M'.code = M.code) :
    Cut.Fr V.env V.bc V.pi V.pf V.bbs V.pbs V.live V.R0 V.m0 V.τ r' M' := by
  have hfrn := hO.frn
  have hw := hO.hw_call h.frame hf (by omega) (fun a ha => by have := hout a ha; omega)
    fun b hb => ⟨hlv b hb, List.not_mem_nil⟩
  exact ⟨h.pre, h2.trans hO.sp_eq.symm, hw, hst, hcd.trans h.code,
    hO.saved_call hf (le_refl _) (fun a ha => (hout a ha).2) h.saved, hO.bytecode_of hw⟩

/-- **The transcript kept by a run within `WS`** whose slots miss the transcript at `sp + 0xf8` and lie below the
saved registers, and whose blocks in use include the entry's: the `Proof` on the caller's stack lies outside `WS`,
the proof's blocks are in use. -/
theorem Ok.tr_ws (hO : Ok V L need) {lv : List Hole} {out : Word → Prop} {M M' : MachineState} {t : Model.TState}
    (hout : ∀ a, out a → V.sp.toNat ≤ a.toNat ∧ a.toNat < V.sp.toNat + 0x5b8)
    (htr : ∀ a, out a →
      a.toNat < V.sp.toNat + 0xf8 ∨ V.sp.toNat + 0xf8 + GenF.Layouts.Transcript.byteSize ≤ a.toNat)
    (h : Cut.Tr V.env V.pbs V.R0 M t) (hf : FrameW (WS V lv out) M M') (hlv : ∀ b ∈ V.live, b ∈ lv) :
    Cut.Tr V.env V.pbs V.R0 M' t := by
  have hfrn := hO.frn
  have hly := V.env.layout
  have hao := V.env.alloc_ok
  have hst := V.env.stat_le_stack
  have hpre := hO.fx.pre
  have h13 := hpre.2.2.2.2.2.1
  have hr := hO.fx.r0sp
  unfold OnCallerStack at h13
  rw [hr] at h13
  unfold AllocEnv.Ok at hao
  have etA : (Cut.tA V.R0).toNat = V.sp.toNat + 0xf8 := by rw [Cut.tA, hO.sl_eq]; exact hO.sl_toNat (by decide)
  have hpa : proofAddr M' (Cut.tA V.R0) = proofAddr M (Cut.tA V.R0) := hf _ fun hw => by
    have e : (Cut.tA V.R0 + BitVec.ofNat 64 GenF.Layouts.Transcript.proof).toNat = V.sp.toNat + 0xf8 +
        GenF.Layouts.Transcript.proof := by
      rw [toNat_add_ofNat (by simp only [GenF.Layouts.Transcript.proof]; omega), etA]
    simp only [GenF.Layouts.Transcript.proof, GenF.Layouts.Transcript.byteSize] at e hw htr
    rcases hw with hw | hw | hw | hw
    · omega
    · have := hout _ hw; have := htr _ hw; omega
    · omega
    · omega
  refine ⟨h.at_.keep hf (fun x h1 h2 hw => ?_) (fun x h1 h2 hw => ?_) (fun b hb x h1 h2 hw => ?_),
    hpa.trans h.proof⟩
  · simp only [GenF.Layouts.Transcript.byteSize] at h2 htr
    rcases hw with hw | hw | hw | hw
    · omega
    · have := hout _ hw; have := htr _ hw; omega
    · omega
    · omega
  · rw [h.proof] at h1 h2
    simp only [GenF.Layouts.Proof.byteSize] at h2 h13
    rcases hw with hw | hw | hw | hw
    · omega
    · have := hout _ hw; omega
    · omega
    · omega
  · have hbl := hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2 b (List.mem_append_right _ hb)
    have hbi := hbl.2
    unfold InHeapB at hbi
    rcases hw with hw | hw | hw | ⟨-, -, hw⟩
    · omega
    · have := hout _ hw; omega
    · omega
    · exact hw ⟨b, hlv b hbl.1, List.not_mem_nil, by simp only [Hole.Mem, Hole.stop]; omega⟩

/-! ## Axioms -/

/-- info: 'Rv64mc.ProofF.Walk.pack8' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pack8

/-- info: 'Rv64mc.ProofF.Walk.digest_word' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms digest_word

/-- info: 'Rv64mc.ProofF.Walk.byte_word' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms byte_word

/-- info: 'Rv64mc.ProofF.Walk.pi_word' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pi_word

/-- info: 'Rv64mc.ProofF.Walk.Ok.frn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Ok.frn

/-- info: 'Rv64mc.ProofF.Walk.Ok.sp_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Ok.sp_eq

/-- info: 'Rv64mc.ProofF.Walk.Ok.sl_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Ok.sl_eq

/-- info: 'Rv64mc.ProofF.Walk.Ok.sl_toNat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Ok.sl_toNat

/-- info: 'Rv64mc.ProofF.Walk.Ok.sw_sl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Ok.sw_sl

/-- info: 'Rv64mc.ProofF.Walk.Ok.sl_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Ok.sl_ne

/-- info: 'Rv64mc.ProofF.Walk.Ok.align_sl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Ok.align_sl

/-- info: 'Rv64mc.ProofF.Walk.SW.trans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SW.trans

/-- info: 'Rv64mc.ProofF.Walk.SW.setMem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SW.setMem

/-- info: 'Rv64mc.ProofF.Walk.SW.call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SW.call

/-- info: 'Rv64mc.ProofF.Walk.Ok.saved_keep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Ok.saved_keep

/-- info: 'Rv64mc.ProofF.Walk.words_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms words_of

/-- info: 'Rv64mc.ProofF.Walk.words_keep' does not depend on any axioms -/
#guard_msgs in #print axioms words_keep

/-- info: 'Rv64mc.ProofF.Walk.ofNat_ne' depends on axioms: [propext] -/
#guard_msgs in #print axioms ofNat_ne

/-- info: 'Rv64mc.ProofF.Walk.length_keccakF' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms length_keccakF

/-- info: 'Rv64mc.ProofF.Walk.newLanes_getD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms newLanes_getD

/-- info: 'Rv64mc.ProofF.Walk.not_nextScalarsFail_walkT0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms not_nextScalarsFail_walkT0

/-- info: 'Rv64mc.ProofF.Walk.Ok.readOk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Ok.readOk

/-- info: 'Rv64mc.ProofF.Walk.Ok.hw_of_sw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Ok.hw_of_sw

/-- info: 'Rv64mc.ProofF.Walk.Ok.hw_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Ok.hw_call

/-- info: 'Rv64mc.ProofF.Walk.Ok.saved_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Ok.saved_call

/-- info: 'Rv64mc.ProofF.Walk.bytecode_keep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms bytecode_keep

/-- info: 'Rv64mc.ProofF.Walk.Ok.bytecode_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Ok.bytecode_of

/-- info: 'Rv64mc.ProofF.Walk.bottom_le_hi' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms bottom_le_hi

/-- info: 'Rv64mc.ProofF.Walk.post_hi' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms post_hi

/-- info: 'Rv64mc.ProofF.Walk.Ok.fr_ws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Ok.fr_ws

/-- info: 'Rv64mc.ProofF.Walk.Ok.tr_ws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Ok.tr_ws

end Rv64mc.ProofF.Walk
