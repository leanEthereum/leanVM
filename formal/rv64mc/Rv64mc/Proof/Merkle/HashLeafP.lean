/-
  Rv64mc.Proof.Merkle.HashLeafP

  `hash_leaf` against its corrected contract (`HashLeaf.specAl`: the leaf aligned when nonempty), over `alloc`'s,
  `memcpy`'s and `handle_error`'s partial contracts, `reserve`'s memory-keeping one (`ReserveSpecK`) and
  `keccak_hash`'s with empty data anywhere (`KeccakHash.specE`). The leaf's bytes are collected into a `Vec<u8>`:
  on an empty leaf its header is `(0, 1, 0)` and `keccak_hash` gets no data at the dangling pointer `1`; otherwise
  `alloc` gives a block of `8 len` bytes at a multiple of 8, `reserve` finds the capacity and returns at once, and
  `memcpy` copies the words' bytes (`bytes_of_words`, the leaf aligned). `keccak_hash` is a tail call: its frame,
  from the same stack top, and its byte keep give `hash_leaf`'s (`post_of`), every byte apart from the stack,
  `NEXT` and the block read through the stores, `alloc`'s frame (the block ends at a multiple of 8) and `memcpy`'s
  keep.

  ## Main results

  * `flat_getElem`, `length_flat`, `bytes_of_words`, `post_of`, `ok`
-/

import Rv64mc.Spec.Merkle.MerkleAligned
import Rv64mc.Spec.Hash.DigestEmpty
import Rv64mc.Spec.Runtime.VecReserveKeep
import Rv64mc.Spec.Runtime.Alloc
import Rv64mc.Spec.Runtime.Panic
import Rv64mc.Gen.Tmpl.Verifier.Merkle.HashLeaf
import Rv64mc.Tactic.Sym
import Rv64mc.Proof.Transcript.Common
import Rv64mc.Proof.Merkle.HashLeafT
import Rv64mc.Proof.Merkle.HashPairP
import Rv64mc.Core.HoldsOfHoldsTStop

namespace Rv64mc.Proof.Merkle.HashLeafP

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Spec.Hash Rv64mc.Spec.Merkle
open Rv64mc.Gen.Verifier.Merkle.HashLeaf (Link tmpl)

variable {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link}

/-- Byte `k` of the words' little-endian bytes. -/
theorem flat_getElem : ∀ (ws : List Word) (k : Nat) (hk : k < 8 * ws.length),
    (ws.flatMap Model.toLeBytes)[k]'(by simp [Model.length_toLeBytes]; omega) =
      extractByte (ws[k / 8]'(by omega)) (k % 8)
  | [], k, hk => by simp at hk
  | w :: ws, k, hk => by
    simp only [List.flatMap_cons]
    by_cases h8 : k < 8
    · rw [List.getElem_append_left (by simp [Model.length_toLeBytes]; omega)]
      simp only [Model.toLeBytes, List.getElem_map, List.getElem_range, extractByte, BitVec.truncate_eq_setWidth,
        Nat.div_eq_of_lt h8, List.getElem_cons_zero, Nat.mod_eq_of_lt h8, Nat.mul_comm]
    · rw [List.getElem_append_right (by simp [Model.length_toLeBytes]; omega)]
      simp only [Model.length_toLeBytes]
      rw [flat_getElem ws (k - 8) (by simp at hk; omega)]
      have e : k / 8 = (k - 8) / 8 + 1 := by omega
      simp only [e, List.getElem_cons_succ]
      congr 1; omega

theorem length_flat (ws : List Word) : (ws.flatMap Model.toLeBytes).length = 8 * ws.length := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    simp only [List.flatMap_cons, List.length_append, Model.length_toLeBytes, ih, List.length_cons]; omega

/-- **The bytes of aligned words** are their little-endian bytes. -/
theorem bytes_of_words {m : MachineState} {a : Word} {ws : List Word} (h : WordsAt m a ws) (ha : a.toNat % 8 = 0)
    {k : Nat} (hk : k < 8 * ws.length) :
    m.getByte (a + BitVec.ofNat 64 k) = (ws.flatMap Model.toLeBytes)[k]'(by rw [length_flat]; exact hk) := by
  have h1 := h.1
  rw [flat_getElem ws k hk, ← h.2 (k / 8) (by omega)]
  have e : a + BitVec.ofNat 64 k = a + BitVec.ofNat 64 (8 * (k / 8)) + BitVec.ofNat 64 (k % 8) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
  rw [e, getByte_aligned (by rw [toNat_add_lt (by omega)]; omega) (Nat.mod_lt _ (by decide))]

/-- **The return through `keccak_hash`'s tail call**: the memory `M` at the call, reached from the entry `m` in
    `hash_leaf`'s frame, keeping every byte apart from the stack, `NEXT` and what was allocated; the callee's frame
    and its keep give `hash_leaf`'s. -/
theorem post_of {top ret : Word} {regs R : Reg → Word} {m M m' : MachineState} {d : List (BitVec 8)}
    (hsp : regs .x2 = top) (hF : env.Frame top Tactic.F m M)
    (hFk : env.Frame top (DigestOut (regs .x10)) M m') (hS : env.Static m') (hd : BytesAt m' (regs .x10) d)
    (hkk : ∀ b, ¬ InRange (regs .x10) Layouts.Digest.byteSize b → OffStack env top b 1 → m'.getByte b = M.getByte b)
    (hK : ∀ b, OffStack env top b 1 → ¬ InRange env.nextAddr 8 b →
      ¬ ((env.next m).toNat ≤ b.toNat ∧ b.toNat < (env.next M).toNat) → M.getByte b = m.getByte b)
    (hR : AbiRegs top regs R) :
    Holds.post env (fun regs m _ m' => DigestPostA env (regs .x2) m (regs .x10) m' d)
      (fun regs _ => DigestOut (regs .x10)) ret top regs m R m' := by
  refine ⟨hR, (Env.Frame.mono_out hF (out' := DigestOut (regs .x10)) fun _ h => h.elim).trans hFk (Nat.le_refl _)
    fun a h => Or.inr (Or.inr (Or.inr h)), hS, hd, fun b hb ho hn ha => ?_⟩
  rw [hsp] at ho
  have := hFk.1
  rw [hkk b hb ho, hK b ho hn fun h => ha ⟨h.1, by omega⟩]

set_option hygiene false in
/-- A saved register's slot at the tail call of a nonempty leaf: kept by `memcpy` (its `out` the leaf's block), read
    through `reserve`'s unchanged memory and the header's stores, kept by `alloc`, read through the prologue. -/
local macro "slot_n" : tactic => `(tactic| (
  rw [keep8_1 _ (BitVec.le_def.2 (by rw [hsp, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)) (by
    simp only [CopyOut, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, hp6, hl6, BitVec.add_zero]
    exact HashLeafT.not_dwordsOf hret5_17 (by rw [hshl, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)), hm6]
  simp (disch := decide) only [Transcript.getMem_setMem_off, MachineState.getMem_setMem_eq]
  rw [keep5_1 _ (BitVec.le_def.2 (by rw [hsp, BitVec.toNat_add, BitVec.toNat_ofNat]; omega))]
  simp (disch := decide) only [Transcript.getMem_setMem_off, MachineState.getMem_setMem_eq]))

/- Both paths (no words, and the words copied) through five calls in one run, with the byte frame of each: the
   default heartbeats do not cover it. -/
set_option maxHeartbeats 500000 in
set_option rv_sym.heap true in
/-- **`hash_leaf` keeps its corrected contract**, with its 80-byte frame and its callees' stack, the heap below
    `2^63`. -/
theorem ok (hp : p[i]? = some (tmpl L)) (hL : L.WF p) (hend : env.heapEnd.toNat < 2 ^ 63)
    {need needA needH needR needC needK : Nat} (hnA : 80 + needA ≤ need) (hnH : 80 + needH ≤ need)
    (hnR : 80 + needR ≤ need) (hnC : 80 + needC ≤ need) (hnK : needK ≤ need)
    (hal : AllocSpec env p L.alloc.idx needA) (hhe : NoReturn env p L.handleError.idx needH)
    (hres : ReserveSpecK env 1 1 p L.reserve.idx needR) (hcpy : MemcpySpec env p L.memcpy.idx needC)
    (hkh : KeccakHash.specE env p L.keccakHash.idx needK) : HashLeaf.specAl env p i need := by
  intro ws
  rv_auto hp with [hL] using [hal, hhe, hres, hcpy, hkh (ws.flatMap Model.toLeBytes)]
  all_goals try
    have hm1 := hret1_19 (by
      first | (rw [hc]; exact Nat.zero_le _) | (rw [hc_1]; exact Nat.zero_le _))
  all_goals try
    have hm6 := hret6_19 (by
      simp only [(HashLeafT.hdr_eq _ top).1, (HashLeafT.hdr_eq _ top).2.2]
      simp (disch := decide) only [Transcript.getMem_setMem_off, MachineState.getMem_setMem_eq]
      simp)
  all_goals try simp only [rvCapAt, rvPtrAt, Layouts.RawVecInner.cap, Layouts.RawVecInner.ptr, BitVec.add_zero,
    Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
  all_goals try simp (disch := decide) only [Transcript.getMem_setMem_off, MachineState.getMem_setMem_eq]
  all_goals try rv_close
  all_goals try first | exact absurd hc_1 hc | exact absurd hc hc_1
  all_goals
    have hly := env.layout
    have hsp : (top + 18446744073709551536#64).toNat = top.toNat - 80 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hw1 := hpre_9.1
    have hshl : (BitVec.ofNat 64 ws.length <<< 3).toNat = 8 * ws.length := by
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (a := ws.length) (by omega)]; omega
    have hoffS : ∀ b : Word, OffStack env top b 1 → b.toNat + 80 < top.toNat ∨ top.toNat ≤ b.toNat := fun b h => by
      unfold OffStack at h; omega
    have h80 : 80 ≤ top.toNat := by omega
    have ht8 : top.toNat % 8 = 0 := by omega
  -- no words
  all_goals try
    have hws : ws = [] := by
      have h0 : (BitVec.ofNat 64 ws.length).toNat = 0 := by rw [hc]; rfl
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h0
      exact List.length_eq_zero_iff.1 h0
  · rw [hm1]; simp (disch := decide) only [Transcript.getMem_setMem_off, MachineState.getMem_setMem_eq]
  · subst hws; rw [hm1]; simp (disch := decide) only [MachineState.getMem_setMem_eq]
    rfl
  · subst hws; rw [hm1]; simp (disch := decide) only [Transcript.getMem_setMem_off, MachineState.getMem_setMem_eq]
    exact ⟨by simp, fun k hk => by simp at hk⟩
  · subst hws; exact Or.inl rfl
  · have hF : env.Frame top Tactic.F m m1 := by
      rw [hm1]
      repeat refine Tactic.frame_slot ?_ ?_ ?_
      · exact Env.Frame.refl hpre_5
      all_goals (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
    refine post_of hpre_2 hF hret2_14 hret2_15 hret2_16 hret2_17 (fun b ho _ _ => ?_) ?_
    · rw [hm1]
      repeat rw [getByte_setMem_ne (HashPairP.ne_align ht8 h80 (by decide) (hoffS b ho))]
    · simp only [AbiRegs, Tactic.rf, and_true, true_and, hm1]
      simp (disch := decide) only [Transcript.getMem_setMem_off, MachineState.getMem_setMem_eq]
      exact ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩
  -- the words
  all_goals
    have hne : ws ≠ [] := fun h => by subst h; exact hc rfl
    have hlive := hpre_10
    unfold Env.Live at hlive
    simp only [Layouts.K.byteSize] at hlive
  · rw [hshl]; omega
  all_goals
    have hq0 := hret5_16
    have hqa := hret5_17
    have hqn := hret5_18
    have hn5 := hret5_14.2.1
    rw [hshl] at hqn
    have hp6 : m6.getMem (top + 18446744073709551544#64) = r5 .x10 := by
      rw [hm6]; simp (disch := decide) only [Transcript.getMem_setMem_off, MachineState.getMem_setMem_eq]
    have hl6 : m6.getMem (top + 18446744073709551552#64) = 0#64 := by
      rw [hm6]; simp (disch := decide) only [MachineState.getMem_setMem_eq]
    have hn6 : env.next m6 = env.next m5 := by
      rw [hm6]
      repeat rw [Tactic.next_setMem (HashLeafT.slot_ne_next (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))]
    have hK6 : ∀ b : Word, OffStack env top b 1 → ¬ InRange env.nextAddr 8 b →
        ¬ ((env.next m).toNat ≤ b.toNat ∧ b.toNat < (env.next m5).toNat) → m6.getByte b = m.getByte b := by
      intro b ho hb hn
      have hob := hoffS b ho
      unfold OffStack at ho
      rw [hm6]
      repeat rw [getByte_setMem_ne (HashPairP.ne_align ht8 h80 (by decide) hob)]
      refine (getByte_congr (hret5_14.2.2 _ fun hw => ?_)).trans ?_
      · have hal := toNat_alignToDword b
        rcases hw with hw | hw | hw | hw
        · rw [hsp] at hw; omega
        · repeat rw [Tactic.next_setMem (HashLeafT.slot_ne_next (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))]
            at hw
          have : b.toNat % 8 < 8 := Nat.mod_lt _ (by decide)
          exact hn ⟨by omega, by omega⟩
        · apply hb; rw [← hw]; unfold InRange; omega
        · exact hw
      · repeat rw [getByte_setMem_ne (HashPairP.ne_align ht8 h80 (by decide) hob)]
  · rw [hp6, hl6, BitVec.add_zero, hshl]; omega
  · intro _ b h1 h2
    rw [hp6, hl6, BitVec.add_zero, hshl] at h1
    rw [hshl] at h2
    unfold InRange at h1 h2
    omega
  · rw [hp6, hl6, BitVec.add_zero, hshl]
    refine Or.inr ⟨⟨Or.inl (by rw [hn6]; omega), by omega⟩, Or.inl (by omega)⟩
  · slot_n
  all_goals simp only [hp6, hl6, BitVec.add_zero] at hret8_17 hret8_18 keep8_1 ⊢
  · rw [BitVec.zero_add]
    apply BitVec.eq_of_toNat_eq
    rw [hshl, length_flat, BitVec.toNat_ofNat]
    omega
  · refine ⟨by rw [length_flat]; omega, fun k hk => ?_⟩
    rw [length_flat] at hk
    have hx : (regs .x11 + BitVec.ofNat 64 k).toNat = (regs .x11).toNat + k := toNat_add_lt (by omega)
    rw [hret8_17 k (by rw [hshl]; exact hk), hK6 _ (Or.inl (by rw [hx]; omega))
      (fun h => by unfold InRange at h; rw [hx] at h; omega) (fun h => by rw [hx] at h; omega),
      bytes_of_words hpre_9 (hpre_11.resolve_left hne) hk]
  · have := hret8_14.1
    rw [hn6] at this
    exact Or.inr ⟨Or.inl (by rw [length_flat]; omega), by rw [length_flat]; omega⟩
  · have hn8 := hret8_14.1
    rw [hn6] at hn8
    have hF5 : env.Frame top Tactic.F m m5 := by
      refine (?_ : env.Frame top Tactic.F m _).trans hret5_14 (by omega) fun a h => h.elim
      repeat refine Tactic.frame_slot ?_ ?_ ?_
      · exact Env.Frame.refl hpre_5
      all_goals (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
    have hF6 : env.Frame top Tactic.F m m6 := by
      rw [hm6]
      repeat refine Tactic.frame_slot ?_ ?_ ?_
      · exact hF5
      all_goals (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
    have hF8 : env.Frame top Tactic.F m m8 := hF6.trans hret8_14 (by omega) fun a h => by
      simp only [CopyOut, DwordsOf, InRange, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte,
        toNat_alignToDword, hp6, hl6, BitVec.add_zero, hshl] at h
      exact Or.inr (Or.inl ⟨by omega, by omega⟩)
    refine post_of hpre_2 hF8 hret9_14 hret9_15 hret9_16 hret9_17 (fun b ho hb hn => ?_) ?_
    · rw [hret8_18 b (fun h => by unfold InRange at h; rw [hshl] at h; omega)
        (by unfold OffStack at ho ⊢; rw [hsp]; omega)]
      exact hK6 b ho hb fun h => hn ⟨h.1, by omega⟩
    · simp only [AbiRegs, Tactic.rf, and_true, true_and]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> slot_n

end Rv64mc.Proof.Merkle.HashLeafP

/-- info: 'Rv64mc.Proof.Merkle.HashLeafP.ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Merkle.HashLeafP.ok
