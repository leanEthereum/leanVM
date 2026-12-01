/-
  Rv64mc.Proof.Keccak.VerifyLayerW.Segs

  What the rest of `verify_layer`'s checked branch (`Proof/Keccak/VerifyLayerW`) carries and computes: the values
  from the segments' `eq_kernel` to the product check (`VI`: the run's rest, the product, the projected value in the
  frame, the segments' weights `SegW`), kept by any memory agreeing below `NEXT`, from `top` on and on the frame's
  value words (`KeepV`, `VI.keep`); the segment count the code derives from the depth (`segments_val`, `seg_zero`);
  the round constant's index as the code computes it (`idx_init`, `idx_step`, `idx_toNat`) and its word in the
  static data (`rc_val`); `iota` folded one segment at a time (`iotaAt`).

  The index `depth * (segment + 1) - step - 1` wraps in the binary and truncates in `Model.iotaRust`: they agree on
  every index the bounds check passes once `step < 2 ^ 63` (`idx_toNat`). For a step near `2 ^ 64` they differ
  (`step_wrap`: at depth `1`, step `2 ^ 64 - 1`, the code reads `KECCAK_RC[1]`, the model `KECCAK_RC[0]`), so the
  checked branch's parts assume `step < 2 ^ 63`, which every caller's step (below the depth, `KECCAK_DEPTH = 12` at
  the image) satisfies.

  ## Main definitions

  * `segTab`, `iotaF`, `segList`, `iotaAt`, `KeepV`, `VI`

  ## Main results

  * `idx_init`, `idx_step`, `idx_toNat`, `step_wrap`, `segments_le`, `segments_val`, `seg_zero`, `rc_val`
  * `iotaAt_zero`, `iotaAt_succ`, `iotaAt_full`, `keepV_trans`, `keepV_store`, `keepV_rd`, `segW_keep`, `VI.keep`
-/

import Rv64mc.Proof.Keccak.VerifyLayerW.Iota

namespace Rv64mc.Proof.Keccak.VerifyLayerW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.VecReprT (VecT)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Keccak.VerifyLayerT
open Rv64mc.Model (KeccakShape)
open Rv64mc.Gen.Verifier.Keccak.VerifyLayer (Link d_c192_f8e6964a_words)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-! ### The round constant's index -/

/-- The index at the first segment, as the code computes it (`!step + depth`). -/
theorem idx_init (D S : Word) :
    (S ^^^ 18446744073709551615#64) + D = BitVec.ofNat 64 (D.toNat * (0 + 1)) - S - 1#64 := by
  rw [show (18446744073709551615#64 : Word) = BitVec.allOnes 64 by decide, BitVec.xor_allOnes, Nat.zero_add,
    Nat.mul_one, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  bv_omega

/-- The index at the next segment: `depth` on. -/
theorem idx_step (D S : Word) (w : Nat) :
    BitVec.ofNat 64 (D.toNat * (w + 1)) - S - 1#64 + D = BitVec.ofNat 64 (D.toNat * (w + 1 + 1)) - S - 1#64 := by
  rw [Nat.mul_succ D.toNat (w + 1)]
  generalize D.toNat * (w + 1) = a
  bv_omega

/-- **The index the bounds check passes is the model's**: for `step < 2 ^ 63` the wrapped index is at most `23` only
    where it does not wrap. -/
theorem idx_toNat {d w : Nat} {S x : Word} (hd : d ≤ 24) (hw : w < 24) (hs : S.toNat < 2 ^ 63)
    (hx : x = BitVec.ofNat 64 (d * (w + 1)) - S - 1#64) (h23 : x.toNat ≤ 23) :
    x.toNat = d * (w + 1) - S.toNat - 1 := by
  have : d * (w + 1) ≤ 24 * 24 := Nat.mul_le_mul hd (by omega)
  subst hx
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat] at h23 ⊢
  omega

/-- **Without a bound on the step the model and the binary disagree**: at depth `1`, step `2 ^ 64 - 1`, the first
    segment's index wraps to `1`, which the bounds check passes, while the model's truncates to `0`, and the two round
    constants differ. -/
theorem step_wrap :
    (BitVec.ofNat 64 (1 * (0 + 1)) - 18446744073709551615#64 - 1#64).toNat = 1 ∧
      1 * (0 + 1) - (18446744073709551615#64 : Word).toNat - 1 = 0 ∧
      Model.keccakRCRust.getD 1 0 ≠ Model.keccakRCRust.getD 0 0 := by
  decide

/-! ### The segment count -/

theorem segments_le (s : KeccakShape) : s.segments ≤ 24 :=
  (List.takeWhile_sublist _).length_le.trans (by simp)

/-- The segment count of a depth up to `24`, as the code's comparisons give it. -/
def segTab (d : Nat) : Nat :=
  if d ≤ 1 then 24 else if d = 2 then 12 else if d = 3 then 8 else if d = 4 then 6 else if d ≤ 6 then 4 else
    if d ≤ 8 then 3 else if d ≤ 12 then 2 else 1

/-- **The segment count of a depth up to `24`.** -/
theorem segments_val (s : KeccakShape) (hd : s.depth ≤ 24) : s.segments = segTab s.depth := by
  obtain ⟨l, d⟩ := s
  show (⟨0, d⟩ : KeccakShape).segments = segTab d
  dsimp only at hd
  clear l
  interval_cases d <;> decide

/-- No segment past depth `24`. -/
theorem seg_zero (s : KeccakShape) (h : 24 < s.depth) (h2 : s.depth < 2 ^ 64) : s.segments = 0 := by
  obtain ⟨l, d⟩ := s
  dsimp only at h h2
  have h1 : ¬ Model.usizeMul 1 d ≤ 24 := by
    simp only [Model.usizeMul, BitVec.toNat_mul, BitVec.toNat_ofNat]; rw [Nat.mod_eq_of_lt h2]; omega
  simp only [KeccakShape.segments, List.range'_succ, List.takeWhile_cons, h1, decide_false]
  rfl

/-! ### The round constants -/

theorem rc_words : ∀ j < 24, d_c192_f8e6964a_words.getD j 0 = Model.keccakRCRust.getD j 0 := by decide

/-- **Round constant `x`** (`x ≤ 23`) at the address the code computes, from the static data. -/
theorem rc_val {env : Env} {L : Link} {M : MachineState} (hd : RcTab env L) (hs : env.Static M) {x : Word}
    (hx : x.toNat ≤ 23) :
    M.getMem (L.d_c192_f8e6964a.hi + L.d_c192_f8e6964a.lo + x <<< 3) = Model.keccakRCRust.getD x.toNat 0 := by
  have hl : d_c192_f8e6964a_words.length = 24 := rfl
  have e : x <<< 3 = BitVec.ofNat 64 (8 * x.toNat) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat]; omega
  rw [e, (hd.words (List.mem_singleton_self _)).get hs x.toNat (by omega), ← rc_words x.toNat (by omega),
    List.getD_eq_getElem]

/-! ### `iota`, one segment at a time -/

/-- One segment's term of `Model.iotaRust`'s fold. -/
def iotaF (shape : KeccakShape) (step : ℕ) (claim : KeccakClaim) (iota : E) (ws : E × ℕ) : E :=
  iota + ws.1 * Model.sumRust (((List.range 64).filter fun z ↦
    Model.bit64 (Model.keccakRCRust.getD (shape.depth * (ws.2 + 1) - step - 1) 0#64) z).map fun z ↦
      claim.weights.getD z 0)

/-- The segments `iota` takes. -/
abbrev segList (shape : KeccakShape) (claim : KeccakClaim) : List (E × ℕ) :=
  (Model.eqKernelRust (claim.point.drop shape.packBits)).zipIdx.take shape.segments

/-- `iota` after the first `w` segments. -/
def iotaAt (shape : KeccakShape) (step : ℕ) (claim : KeccakClaim) (w : ℕ) : E :=
  ((segList shape claim).take w).foldl (iotaF shape step claim) 0

theorem iotaAt_zero (shape : KeccakShape) (step : ℕ) (claim : KeccakClaim) : iotaAt shape step claim 0 = 0 := by
  simp [iotaAt]

theorem iotaAt_succ (shape : KeccakShape) (step : ℕ) (claim : KeccakClaim) {w : ℕ}
    (hw : w < (Model.eqKernelRust (claim.point.drop shape.packBits)).length) (hs : w < shape.segments) :
    iotaAt shape step claim (w + 1) = iotaF shape step claim (iotaAt shape step claim w)
      ((Model.eqKernelRust (claim.point.drop shape.packBits))[w], w) := by
  have hL : w < (segList shape claim).length := by simp only [List.length_take, List.length_zipIdx]; omega
  rw [iotaAt, iotaAt, List.take_add_one, List.foldl_append, List.getElem?_eq_getElem hL]
  simp [segList, List.getElem_take, List.getElem_zipIdx]

/-- **`iota` after every segment taken is `Model.iotaRust`.** -/
theorem iotaAt_full (shape : KeccakShape) (step : ℕ) (claim : KeccakClaim) {w : ℕ}
    (h : shape.segments ≤ w ∨ (Model.eqKernelRust (claim.point.drop shape.packBits)).length ≤ w) :
    iotaAt shape step claim w = Model.iotaRust shape step claim := by
  rw [iotaAt, List.take_of_length_le (by simp only [List.length_take, List.length_zipIdx]; omega)]
  rfl

/-! ### The values carried -/

/-- Memory agreeing below `n` (`NEXT`), from `top` on, and on the frame's value words: the projected value
    (`sp + 0x10`, `sp + 0x18`), the product's pointer and length (`sp + 0x30`, `sp + 0x38`), the segments' header
    (`sp + 0x248` to `sp + 0x260`). -/
def KeepV (top : Word) (n : Nat) (M M' : MachineState) : Prop :=
  ∀ b : Word, b.toNat < n ∨ top.toNat ≤ b.toNat ∨ b.toNat = top.toNat - 704 ∨ b.toNat = top.toNat - 696 ∨
    b.toNat = top.toNat - 672 ∨ b.toNat = top.toNat - 664 ∨
    (top.toNat - 136 ≤ b.toNat ∧ b.toNat < top.toNat - 112) → M'.getMem b = M.getMem b

theorem keepV_trans {top : Word} {n n' : Nat} {M M' M'' : MachineState} (h1 : KeepV top n M M')
    (h2 : KeepV top n' M' M'') (hn : n ≤ n') : KeepV top n M M'' := fun b hb =>
  (h2 b (by omega)).trans (h1 b hb)

/-- A store at a word above `n`, below `top` and apart from the value words. -/
theorem keepV_store {top a v : Word} {n : Nat} {M : MachineState} (hn : n ≤ a.toNat) (ha : a.toNat < top.toNat)
    (h1 : a.toNat ≠ top.toNat - 704 ∧ a.toNat ≠ top.toNat - 696 ∧ a.toNat ≠ top.toNat - 672 ∧
      a.toNat ≠ top.toNat - 664 ∧ (a.toNat < top.toNat - 136 ∨ top.toNat - 112 ≤ a.toNat)) :
    KeepV top n M (M.setMem a v) := fun b hb =>
  MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))

/-- A call keeping memory below `n` and from `top - 720` on. -/
theorem keepV_rd {top : Word} {n : Nat} {M X : MachineState} (hlo : ∀ b : Word, b.toNat < n → X.getMem b = M.getMem b)
    (rd : ∀ b : Word, top.toNat - 720 ≤ b.toNat → X.getMem b = M.getMem b) : KeepV top n M X := fun b hb => by
  rcases hb with hb | hb
  · exact hlo b hb
  · exact rd b (by omega)

/-- **The values from the segments' `eq_kernel` to the product check**: the rest `afterProduct pr` from the
    transcript `t1`, checked; the product; the projected value at `sp + 0x18`, `sp + 0x10`; the segments' weights
    (`SegW`). -/
def VI (env : Env) (top : Word) (regs : Reg → Word) (m M : MachineState) (t : Model.TState) (c : KeccakClaim)
    (pr : List E) (t1 : Model.TState) : Prop :=
  Rest env M (regs .x11) t ⟨(regs .x12).toNat, (regs .x13).toNat⟩ (regs .x14).toNat c
      (afterProduct ⟨(regs .x12).toNat, (regs .x13).toNat⟩ (regs .x14).toNat c pr) t1 ∧ t1.checked = true ∧
    PrV top M pr ∧ M.getMem (top + 18446744073709550920#64) = (Model.limbs (Model.projectedRust c.mu pr)).1 ∧
    M.getMem (top + 18446744073709550912#64) = (Model.limbs (Model.projectedRust c.mu pr)).2 ∧
    SegW env top m M c ((regs .x12).toNat - 4)

/-- **`SegW` kept** by a memory agreeing below `NEXT` and on the header's three words. -/
theorem segW_keep {env : Env} {top : Word} {m M M' : MachineState} {c : KeccakClaim} {k : Nat}
    (h : SegW env top m M c k) (hlim : 720 ≤ top.toNat) (hn : (env.next M).toNat ≤ (env.next M').toNat)
    (hk : KeepV top (env.next M).toNat M M') : SegW env top m M' c k := by
  obtain ⟨ptr, cap, hv, hf⟩ := h
  have rd : ∀ j : Nat, j < 24 → M'.getMem (top + 18446744073709551480#64 + BitVec.ofNat 64 j) =
      M.getMem (top + 18446744073709551480#64 + BitVec.ofNat 64 j) := fun j hj => hk _ (.inr (.inr (.inr (by
    rw [BitVec.add_assoc, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega))))
  have hlen := hv.len_le
  have hb := hv.elems.1
  simp only [Layouts.E.byteSize, List.length_map] at hb
  refine ⟨ptr, cap, ⟨?_, ?_, ?_, hv.len_le, hv.cap_lt, hv.elems.keep fun b hb' => hk b (.inl ?_)⟩, ?_⟩
  · rw [vecPtr, rd _ (by simp only [Layouts.Vec.ptr]; omega)]; exact hv.ptr_eq
  · rw [vecCap, rd _ (by simp only [Layouts.Vec.cap]; omega)]; exact hv.cap_eq
  · rw [vecLen, rd _ (by simp only [Layouts.Vec.len]; omega)]; exact hv.len_eq
  · unfold InRange at hb'
    simp only [Layouts.E.byteSize, List.length_map] at hb' hlen
    rcases hf with h0 | ⟨-, hf⟩
    · omega
    · simp only [Layouts.E.byteSize] at hf; omega
  · exact hf.imp_right fun h => ⟨h.1, le_trans h.2 hn⟩

/-- **The values kept** by a memory agreeing below `NEXT`, from `top` on and on the value words, `NEXT` not down. -/
theorem VI.keep {env : Env} {ret top : Word} {regs : Reg → Word} {m M M' : MachineState} {t : Model.TState}
    {c : KeccakClaim} {pr : List E} {t1 : Model.TState} (h : VI env top regs m M t c pr t1)
    (hB : BaseM env ret top regs m M) (hV : ProdV env top M) (hC : Ctx env top regs m)
    (hlim : env.stackLimit.toNat + 720 ≤ top.toNat) (hT : top.toNat ≤ (regs .x11).toNat)
    (hn : (env.next M).toNat ≤ (env.next M').toNat) (hk : KeepV top (env.next M).toNat M M') :
    VI env top regs m M' t c pr t1 := by
  obtain ⟨hrest, hck, hPr, hP0, hP1, hS⟩ := h
  have e920 : (top + 18446744073709550920#64).toNat = top.toNat - 696 := by tn
  have e912 : (top + 18446744073709550912#64).toNat = top.toNat - 704 := by tn
  have e944 : (top + 18446744073709550944#64).toNat = top.toNat - 672 := by tn
  have e952 : (top + 18446744073709550952#64).toNat = top.toNat - 664 := by tn
  refine ⟨⟨hrest.1, tr_keep hrest.2 hC.tO.1.2 hT (proofSafe_of_owned hB.2.2.1) hn fun b hb => hk b (by omega)⟩,
    hck, prv_keep hPr (prv_live hPr hV) (fun b hb => hk b (.inl hb)) (hk _ (by omega)) (hk _ (by omega)),
    by rw [hk _ (by omega)]; exact hP0, by rw [hk _ (by omega)]; exact hP1, segW_keep hS (by omega) hn hk⟩

end Rv64mc.Proof.Keccak.VerifyLayerW

/-- info: 'Rv64mc.Proof.Keccak.VerifyLayerW.VI.keep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyLayerW.VI.keep

/-- info: 'Rv64mc.Proof.Keccak.VerifyLayerW.idx_toNat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyLayerW.idx_toNat
