/-
  Rv64mc.Proof.WalkC.S7EP

  **The outputs' claim pushed into the column claims' spare capacity** (labels 569 to 585 of `walk`'s combined part
  `S7E`, its memory): from `F541S`'s facts at a state with room (`l < c`), after the six stores of the claim
  `⟨QKECCAK, outputs' point, outputs' value⟩` at `q + 48 l` (the outputs' point's header and value words read from
  the openings at `slot`), the transcript, `FrF`, the claims with the pushed one (`claims ++ outClaims o`) and the
  openings hold at the new memory. Where `I524E`'s and F4's separations are used: `Rob7` (`FrF` and the claims kept
  outside the spare capacity), `OpApart` (the openings' buffers apart from the buffer), and the transcript by worker
  F's `trAt_keepE` (the buffer at or above the walk entry's `NEXT`).

  ## Main results

  * `push6_hi`, `lvE_keep`, `push_sep`
-/

import Rv64mc.Proof.WalkC.S7EA

namespace Rv64mc.Proof.WalkC

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Rv64mc.Spec.Runtime Rv64mc.Spec.Transcript
open Rv64mc.Proof.WalkT (Ctx BaseM tr push6)
open Rv64mc.Proof.WalkW (Gh FrF CCs slot)
open Rv64mc.Spec.Walk.Execution (PreAl)
open Rv64mc.Spec.Keccak.VerifyKeccak (OpeningsAt)
open Rv64mc.Spec.Bus (ColumnClaimAt)

variable {env : Env}

/-- The push's fifth and sixth words. -/
theorem push6_hi {M : MachineState} {a v0 v1 v2 v3 v4 v5 : Word} (ha : a.toNat + 48 < 2 ^ 64) :
    (push6 M a v0 v1 v2 v3 v4 v5).getMem (a + 32#64) = v4 ∧ (push6 M a v0 v1 v2 v3 v4 v5).getMem (a + 40#64) = v5 := by
  have e : ∀ k, k ≤ 40 → (a + BitVec.ofNat 64 k).toNat = a.toNat + k := fun k hk => toNat_add_ofNat (by omega)
  have e32 := e 32 (by omega)
  have e40 := e 40 (by omega)
  have ne : ∀ x y : Word, x.toNat ≠ y.toNat → x ≠ y := fun _ _ => Tactic.ne_of_toNat
  unfold push6
  refine ⟨?_, MachineState.getMem_setMem_eq⟩
  rw [MachineState.getMem_setMem_ne (ne _ _ (by omega)), MachineState.getMem_setMem_eq]

/-- **A vector of `E`s kept** by a memory keeping its header and, unless empty, its buffer, `NEXT` no lower. -/
theorem lvE_keep {M X : MachineState} {v : Word} {xs : List (Word × Word)} (h : LiveVecAt env 16 EListAt M v xs)
    (hv : v.toNat + 24 < 2 ^ 64) (hh : Keeps M X v 24) (hn : (env.next M).toNat ≤ (env.next X).toNat)
    (hb : xs.length = 0 ∨ Keeps M X (vecPtr M v) (16 * xs.length)) : LiveVecAt env 16 EListAt X v xs := by
  obtain ⟨ptr, cap, hV, hl⟩ := h
  refine ⟨ptr, cap, hV.keep (by simp only [Layouts.Vec.byteSize]; omega) hh fun he => he.keep ?_, ?_⟩
  · rcases hb with h0 | hk
    · rw [h0]; intro b hb'; unfold InRange at hb'; omega
    · rw [← hV.ptr_eq]; exact hk
  · unfold Env.Live at hl ⊢; omega

/-- **The push**: from the facts at `M` (`Rob7`, `OpApart` of the claims' buffer `(c, q)` of length `l < c`), after
    the six stores of the outputs' claim at `q + 48 l`, the transcript, `FrF`, the claims with the outputs' claim and
    the openings. -/
theorem push_sep {bc : Model.BytecodeRust} {pi : List (BitVec 8)} {pf : Proof} {ret top : Word}
    {regs : Reg → Word} {m M : MachineState} {g : Gh} {claims : List ColumnClaim} {o : Model.KeccakOpenings}
    {tk : Model.TState} {pt : List E} {w : E} {c q l : Word}
    (hC : Ctx env top regs m) (hAl : PreAl env bc pi pf regs m) (hB : BaseM env ret top regs m M)
    (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat)
    (hT : TranscriptAt env M (tr top) tk) (hO : OpeningsAt env M (slot top) o)
    (hRob : Rob7 env bc top M g claims c q l)
    (hAp : OpApart M (slot top) o q.toNat (q.toNat + 48 * c.toNat)) (hout : o.outputs = some (pt, w))
    (hlt : l.toNat < c.toNat) (hlv : q.toNat + 48 * c.toNat ≤ (env.next M).toNat)
    (hq0 : (env.next m).toNat ≤ q.toNat) :
    TranscriptAt env (push6 M (q + BitVec.ofNat 64 (48 * l.toNat)) (M.getMem (slot top + 48#64))
        (M.getMem (slot top + 56#64)) (M.getMem (slot top + 64#64)) 4#64 (M.getMem (slot top + 72#64))
        (M.getMem (slot top + 80#64))) (tr top) tk ∧
      FrF env bc top (push6 M (q + BitVec.ofNat 64 (48 * l.toNat)) (M.getMem (slot top + 48#64))
        (M.getMem (slot top + 56#64)) (M.getMem (slot top + 64#64)) 4#64 (M.getMem (slot top + 72#64))
        (M.getMem (slot top + 80#64))) g ∧
      CCs env (push6 M (q + BitVec.ofNat 64 (48 * l.toNat)) (M.getMem (slot top + 48#64))
        (M.getMem (slot top + 56#64)) (M.getMem (slot top + 64#64)) 4#64 (M.getMem (slot top + 72#64))
        (M.getMem (slot top + 80#64))) q (l + 1#64) (claims ++ WalkW.outClaims o) ∧
      OpeningsAt env (push6 M (q + BitVec.ofNat 64 (48 * l.toNat)) (M.getMem (slot top + 48#64))
        (M.getMem (slot top + 56#64)) (M.getMem (slot top + 64#64)) 4#64 (M.getMem (slot top + 72#64))
        (M.getMem (slot top + 80#64))) (slot top) o := by
  have hlay := env.layout
  have hnx : (env.next M).toNat ≤ env.heapEnd.toNat := hB.1.1.2.1
  have es : (slot top).toNat = top.toNat - 560 := by
    unfold slot; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have esk : ∀ k, k ≤ 88 → (slot top + BitVec.ofNat 64 k).toNat = top.toNat - 560 + k := fun k hk => by
    rw [toNat_add_ofNat (by omega), es]
  have ea : (q + BitVec.ofNat 64 (48 * l.toNat)).toNat = q.toNat + 48 * l.toNat := toNat_add_ofNat (by omega)
  generalize hA : q + BitVec.ofNat 64 (48 * l.toNat) = a at ea ⊢
  have hal : a.toNat + 48 < 2 ^ 64 := by omega
  -- the six words' addresses in the openings
  have e48 : slot top + BitVec.ofNat 64 48 + BitVec.ofNat 64 0 = slot top + 48#64 := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have e56 : slot top + BitVec.ofNat 64 48 + BitVec.ofNat 64 8 = slot top + 56#64 := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have e64 : slot top + BitVec.ofNat 64 48 + BitVec.ofNat 64 16 = slot top + 64#64 := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have e72 : slot top + BitVec.ofNat 64 72 + BitVec.ofNat 64 0 = slot top + 72#64 := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have e80 : slot top + BitVec.ofNat 64 72 + BitVec.ofNat 64 8 = slot top + 80#64 := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  generalize hX : push6 M a (M.getMem (slot top + 48#64)) (M.getMem (slot top + 56#64)) (M.getMem (slot top + 64#64))
    4#64 (M.getMem (slot top + 72#64)) (M.getMem (slot top + 80#64)) = X
  have kX : ∀ b : Word, b.toNat < a.toNat ∨ a.toNat + 48 ≤ b.toNat → X.getMem b = M.getMem b := fun b hb => by
    rw [← hX]; exact WalkT.push6_get hal hb
  have hnX : env.next X = env.next M := by
    rw [← hX]; unfold push6
    have ek : ∀ k, k ≤ 40 → (a + BitVec.ofNat 64 k).toNat = a.toNat + k := fun k hk => toNat_add_ofNat (by omega)
    have nn : ∀ k, k ≤ 40 → a + BitVec.ofNat 64 k ≠ env.nextAddr := fun k hk h => by
      have := congrArg BitVec.toNat h; rw [ek k hk] at this; omega
    rw [Tactic.next_setMem (nn 40 (by omega)), Tactic.next_setMem (nn 32 (by omega)),
      Tactic.next_setMem (nn 24 (by omega)), Tactic.next_setMem (nn 16 (by omega)),
      Tactic.next_setMem (nn 8 (by omega)), Tactic.next_setMem (by simpa using nn 0 (by omega))]
  have kS : ∀ b : Word, env.stackLimit.toNat ≤ b.toNat → X.getMem b = M.getMem b :=
    fun b hb => kX b (.inr (by omega))
  have K7 : Keep7 env top M X (q.toNat + 48 * l.toNat) (q.toNat + 48 * c.toNat) :=
    ⟨by rw [hnX], by rw [hnX]; exact hnx, fun b _ ho => kX b (by omega), fun b hb => kS b (by omega),
      fun b hb => kS b (by unfold FrW at hb; omega)⟩
  obtain ⟨hF, hCC⟩ := hRob X K7
  have hCC0 := (hRob M (Keep7.refl hnx)).2
  have hlen := ccs_len hCC0
  -- the openings' buffers kept
  have kB : ∀ (v : Word) (n : Nat), BufApart M v n q.toNat (q.toNat + 48 * c.toNat) →
      n = 0 ∨ Keeps M X (vecPtr M v) (16 * n) := fun v n hb => by
    rcases hb with h0 | h1 | h2
    · exact .inl h0
    · exact .inr fun b hb' => kX b (.inl (by unfold InRange at hb'; simp only [Layouts.E.byteSize] at h1; omega))
    · exact .inr fun b hb' => kX b (.inr (by unfold InRange at hb'; omega))
  have kH : ∀ k, k + 24 ≤ 88 → Keeps M X (slot top + BitVec.ofNat 64 k) 24 := fun k hk b hb =>
    kS b (by unfold InRange at hb; rw [esk k (by omega)] at hb; omega)
  have hn' : (env.next M).toNat ≤ (env.next X).toNat := by rw [hnX]
  have hO0 := hO
  unfold OpeningsAt at hO
  obtain ⟨o1, o2, o3⟩ := hO
  simp only [hout] at o3
  obtain ⟨a1, a2, a3⟩ := hAp
  simp only [hout] at a3
  have kl : ∀ {v : Word} {n : Nat} {xs : List (Word × Word)}, xs.length = n →
      (n = 0 ∨ Keeps M X (vecPtr M v) (16 * n)) →
      xs.length = 0 ∨ Keeps M X (vecPtr M v) (16 * xs.length) := fun e h => by rw [e]; exact h
  have p1 := lvE_keep o1 (by simp only [Layouts.KeccakOpenings.inputs]; rw [esk _ (by decide)]; omega)
    (kH _ (by decide)) hn'
    (kl (List.length_map _) (kB _ _ a1))
  have p2 := lvE_keep o2 (by simp only [Layouts.KeccakOpenings.inputs]; rw [esk _ (by decide)]; omega)
    (kH _ (by decide)) hn'
    (kl (List.length_map _) (kB _ _ a2))
  have p3 := lvE_keep o3.1 (by simp only [Layouts.KeccakOpenings.outputs]; rw [esk _ (by decide)]; omega)
    (kH _ (by decide)) hn'
    (kl (List.length_map _) (kB _ _ a3))
  have p4 := o3.2.keep
    (by simp only [Layouts.KeccakOpenings.outputs, Layouts.E.byteSize]; rw [esk _ (by decide)]; omega)
    fun b hb => kS b (by
      unfold InRange at hb; simp only [Layouts.KeccakOpenings.outputs] at hb; rw [esk _ (by decide)] at hb; omega)
  refine ⟨trAt_keepE hC hAl hB hlim hT (by rw [hnX]) (fun b hb => kX b (.inl (by omega)))
    (fun b hb => kS b (by omega)) (fun b _ h2 => kS b (by omega)), hF, ?_, ?_⟩
  · -- the claims with the outputs' claim
    have eo : WalkW.outClaims o = [⟨4, pt, w⟩] := by simp [WalkW.outClaims, hout]
    rw [eo]
    have e1 : (l + 1#64).toNat = l.toNat + 1 := by
      rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
    obtain ⟨⟨_, hArr⟩, _⟩ := hCC
    refine ⟨⟨?_, fun k hk => ?_⟩, ?_⟩
    · apply BitVec.eq_of_toNat_eq
      rw [e1, List.length_append, List.length_singleton, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
    · rw [List.length_append, List.length_singleton] at hk
      rcases Nat.lt_or_ge k claims.length with hk' | hk'
      · rw [List.getElem_append_left hk']; exact hArr k hk'
      · obtain rfl : k = claims.length := by omega
        rw [List.getElem_append_right (Nat.le_refl _)]
        simp only [Nat.sub_self, List.getElem_singleton, Layouts.ColumnClaim.byteSize]
        rw [← hlen, hA]
        -- the pushed claim at `a`
        obtain ⟨ptr, cap, hV, hl⟩ := o3.1
        have x0 : X.getMem a = M.getMem (slot top + 48#64) := by rw [← hX]; exact (WalkT.push6_hdr hal).1
        have x8 : X.getMem (a + 8#64) = M.getMem (slot top + 56#64) := by rw [← hX]; exact (WalkT.push6_hdr hal).2.1
        have x16 : X.getMem (a + 16#64) = M.getMem (slot top + 64#64) := by
          rw [← hX]; exact (WalkT.push6_hdr hal).2.2
        have x24 : X.getMem (a + 24#64) = 4#64 := by rw [← hX]; exact WalkB.push6_24 hal
        have x32 : X.getMem (a + 32#64) = M.getMem (slot top + 72#64) := by rw [← hX]; exact (push6_hi hal).1
        have x40 : X.getMem (a + 40#64) = M.getMem (slot top + 80#64) := by rw [← hX]; exact (push6_hi hal).2
        have hV' := hV
        have hpe := hV.ptr_eq
        have hce := hV.cap_eq
        have hle := hV.len_eq
        unfold vecPtr at hpe
        unfold vecCap at hce
        unfold vecLen at hle
        simp only [Layouts.KeccakOpenings.outputs, Layouts.Vec.ptr, Layouts.Vec.cap, Layouts.Vec.len] at hpe hce hle
        rw [e56] at hpe
        rw [e48] at hce
        rw [e64] at hle
        have ep : vecPtr X a = ptr := by unfold vecPtr; simp only [Layouts.Vec.ptr]; rw [← hpe]; exact x8
        have ap : a + BitVec.ofNat 64 Layouts.ColumnClaim.point = a := BitVec.add_zero a
        refine ⟨x24, by show 4 < 2 ^ 64; norm_num, ⟨cap, ?_⟩, ?_, ?_⟩
        · rw [ap, ep]
          refine ⟨ep, ?_, ?_, hV.len_le, hV.cap_lt, ?_⟩
          · unfold vecCap; simp only [Layouts.Vec.cap, BitVec.add_zero]; rw [x0, ← hce]
          · unfold vecLen; simp only [Layouts.Vec.len]; rw [x16, ← hle]
          · refine hV'.elems.keep ?_
            rcases kl (List.length_map _) (kB _ _ a3) with h0 | hk
            · rw [h0]; intro b hb'; unfold InRange at hb'; omega
            · rw [← hV'.ptr_eq]; exact hk
        · rw [ap, ep]; unfold Env.Live at hl ⊢; rw [hnX]; simpa using hl
        · have h72 := o3.2
          simp only [EAt, Layouts.E.c0, Layouts.E.c1, Layouts.KeccakOpenings.outputs] at h72
          rw [show (48 + 24 : Nat) = 72 from rfl, e72, e80] at h72
          simp only [EAt, Layouts.ColumnClaim.value, Layouts.E.c0, Layouts.E.c1]
          have a32 : a + BitVec.ofNat 64 32 + BitVec.ofNat 64 0 = a + 32#64 := by
            rw [BitVec.add_assoc, ← BitVec.ofNat_add]
          have a40 : a + BitVec.ofNat 64 32 + BitVec.ofNat 64 8 = a + 40#64 := by
            rw [BitVec.add_assoc, ← BitVec.ofNat_add]
          rw [a32, a40, x32, x40]
          exact h72
    · unfold Env.Live
      rw [hnX, List.length_append, List.length_singleton]
      simp only [Layouts.ColumnClaim.byteSize]
      omega
  · exact ⟨p1, p2, by simp only [hout]; exact ⟨p3, p4⟩⟩

end Rv64mc.Proof.WalkC

/-- info: 'Rv64mc.Proof.WalkC.push_sep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.WalkC.push_sep
