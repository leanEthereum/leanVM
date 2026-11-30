/-
  Rv64mc.Proof.Bytecode.BytecodeNewW.Bytes

  `Bytecode::new`'s Fiat-Shamir preimage, functionally, from the reserved `Vec<u8>` (instruction 82, label 41) to the
  hash: `BytecodeNewT.bytesPart` and `copyPart` with the bytes stored, `TAG` (`tag_eq`) then the words' little-endian
  bytes copied by `memcpy` (`preimage_bytes`), so the hash part (`hashPartW`) gets the preimage.

  ## Main results

  * `preimage_bytes`, `tag_bytes`, `copyPartW`, `bytesPartW`
-/

import Rv64mc.Proof.Bytecode.BytecodeNewW.Hash

namespace Rv64mc.Proof.Bytecode.BytecodeNewW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.MemcpyT (MemcpySpecT)
open Rv64mc.Proof.Bytecode.GroupByWordT (ne_of_toNat toNat_neg)
open Rv64mc.Proof.Bytecode.BytecodeNewT (Common Mem slots mem_byteN next_byteN)
open Rv64mc.Gen.Verifier.Bytecode.Bytecode.New (Link tmpl)

/-- **The preimage after the copy**: `TAG` at `P` kept, the words' bytes copied to `D = P + 9`. -/
theorem preimage_bytes {M m1 : MachineState} {P D S : Word} {ws : List Word} (ht : BytesAt M P Model.tagRust)
    (hws : WordsAt M S ws) (hS8 : S.toNat % 8 = 0) (hD : D.toNat = P.toNat + 9)
    (hPn : P.toNat + 9 + 8 * ws.length < 2 ^ 64)
    (hcp : ∀ k, k < 8 * ws.length → m1.getByte (D + BitVec.ofNat 64 k) = M.getByte (S + BitVec.ofNat 64 k))
    (hkp : ∀ k, k < 9 → m1.getByte (P + BitVec.ofNat 64 k) = M.getByte (P + BitVec.ofNat 64 k)) :
    BytesAt m1 P (preimage ws) := by
  have htl : Model.tagRust.length = 9 := by rw [tag_eq]; rfl
  have hl : (preimage ws).length = 9 + 8 * ws.length := by
    rw [List.length_append, htl, Merkle.HashLeafP.length_flat]
  refine ⟨by rw [hl]; omega, fun k hk => ?_⟩
  rw [hl] at hk
  by_cases h9 : k < 9
  · rw [List.getElem_append_left (by rw [htl]; exact h9), hkp k h9]
    exact ht.2 k (by rw [htl]; exact h9)
  · rw [List.getElem_append_right (by rw [htl]; omega)]
    have e : P + BitVec.ofNat 64 k = D + BitVec.ofNat 64 (k - 9) := by
      apply BitVec.eq_of_toNat_eq
      rw [toNat_add_ofNat (by omega), toNat_add_ofNat (by omega), hD]; omega
    rw [e, hcp _ (by omega), Merkle.HashLeafP.bytes_of_words hws hS8 (by omega)]
    simp only [htl]

/-- **`TAG` stored** at `P`, a byte at a time. -/
theorem tag_bytes {X : MachineState} {P : Word} (hP : P.toNat + 9 < 2 ^ 64) :
    BytesAt (((((((((X.setByte P (BitVec.truncate 8 108#64)).setByte (P + 1#64) (BitVec.truncate 8 101#64)).setByte
      (P + 2#64) (BitVec.truncate 8 97#64)).setByte (P + 3#64) (BitVec.truncate 8 110#64)).setByte (P + 4#64)
      (BitVec.truncate 8 118#64)).setByte (P + 5#64) (BitVec.truncate 8 109#64)).setByte (P + 6#64)
      (BitVec.truncate 8 45#64)).setByte (P + 7#64) (BitVec.truncate 8 118#64)).setByte (P + 8#64)
      (BitVec.truncate 8 49#64)) P Model.tagRust := by
  have ea : ∀ c : Nat, c < 9 → (P + BitVec.ofNat 64 c).toNat = P.toNat + c := fun c hc => toNat_add_ofNat (by omega)
  rw [tag_eq]
  refine ⟨by simp only [List.length_cons, List.length_nil]; omega, fun k hk => ?_⟩
  simp only [List.length_cons, List.length_nil] at hk
  interval_cases k <;> (try rw [show P + BitVec.ofNat 64 0 = P from BitVec.add_zero P]) <;>
    (repeat (first | rw [getByte_setByte_eq] | rw [getByte_setByte_ne (ne_of_toNat (by
      first | (rw [ea _ (by decide), ea _ (by decide)]; omega) | (rw [ea _ (by decide)]; omega)))])) <;> rfl

set_option rv_sym.heap true in
/-- **The words after the tag** (instruction 124, label 62), functionally: `copyPart` with the preimage's bytes. -/
theorem copyPartW {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needM : Nat} (hn : 128 ≤ need) (hnM : 128 + needM ≤ need)
    (hcp : MemcpySpecT env p L.memcpy.idx needM)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (hs0 : 0x10000000 ≤ (regs .x11).toNat) (hs8 : (regs .x11).toNat % 8 = 0)
    (hsn : (regs .x11).toNat + 8 * (regs .x12).toNat ≤ (env.next m).toNat) {ws : List Word}
    (hws : WordsAt m (regs .x11) ws) (hl : (regs .x12).toNat = ws.length) (hx : top.toNat ≤ (regs .x10).toNat)
    {P : Word}
    (hnext : ∀ R M, Common env m top ret regs R M → R .x18 = regs .x11 → R .x20 = P →
      (R .x12).toNat = 8 * (regs .x12).toNat + 9 → (env.next m).toNat ≤ P.toNat →
      P.toNat + 8 * (regs .x12).toNat + 9 ≤ (env.next M).toNat → BytesAt M P (preimage ws) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 140, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, Common env m top ret regs R M → R .x18 = regs .x11 → R .x19 = regs .x12 <<< 3 → R .x20 = P →
      R .x21 = 0#64 → (R .x12).toNat = 9 → (env.next m).toNat ≤ P.toNat → P.toNat % 8 = 0 →
      P.toNat + 8 * (regs .x12).toNat + 9 ≤ (env.next M).toNat → BytesAt M P Model.tagRust →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 124, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hcom h18 h19 h20 h21 h12 hP0 hP8 hPn htag
  have hlay := env.layout
  obtain ⟨-, -, -, -, -, -, -, hMem⟩ := id hcom
  have hnxM := hMem.1.2.1
  have hnm := hMem.1.1
  have hge := hW.next_ge
  have hW1 := hW.heapEnd_le
  have t128 : (top + 18446744073709551488#64).toNat = top.toNat - 128 := toNat_neg rfl (by omega)
  have hwM := words_keep hMem hx hws (by rw [← hl]; exact hsn) (by omega) (by omega)
  clear hws
  have hI := And.intro hcom (And.intro h18 (And.intro h19 (And.intro h20 h21)))
  rv_introT hI
  have hlen : (regs .x12).toNat < 2 ^ 28 := by omega
  have hsh : (regs .x12 <<< 3).toNat = 8 * (regs .x12).toNat := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  have e9 : (P + R .x12).toNat = P.toNat + 9 := by rw [BitVec.toNat_add]; omega
  rv_symT hp stop [140] with [hL] using [hcp]
  · -- no words
    have h0 : (regs .x12).toNat = 0 := by rw [hc]; rfl
    have hw0 : ws = [] := List.length_eq_zero_iff.mp (by omega)
    subst hw0
    exact hnext _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hMem⟩ rfl rfl (by show (R .x12).toNat = _; omega) hP0
      hPn (by simpa [preimage] using htag)
  · rw [e9, hsh]
    refine .inr ⟨.inl ⟨by omega, by omega⟩, .inl (by omega), by rw [inWindow_iff]; omega, .inl (by omega)⟩
  · -- the words copied after the tag
    have hco : ∀ a, CopyOut (updReg (Tactic.rf (R .x0) L.s4.hi (top + 18446744073709551488#64) (R .x3) (R .x4)
        (R .x5) (R .x6) (R .x7) (regs .x10) (regs .x12) (P + R .x12) (regs .x11) (regs .x12 <<< 3) (R .x13) (R .x14)
        (R .x15) (R .x16) (R .x17) (regs .x11) (regs .x12 <<< 3) P (0#64) (R .x22) (R .x23) (regs .x24) (regs .x25)
        (regs .x26) (regs .x27) (R .x28) (R .x29) (R .x30) (R .x31)) .x1 (L.base + 272#64)) M a →
        P.toNat + 8 ≤ a.toNat ∧ a.toNat < P.toNat + 9 + 8 * (regs .x12).toNat := fun a ha => by
      simp only [CopyOut, DwordsOf, InRange, Tactic.rf_set_x1, Tactic.rf_get_x10, Tactic.rf_get_x12] at ha
      rw [toNat_alignToDword, e9, hsh] at ha
      omega
    have hn1 := hret1_14.1
    have hM1 := hMem.call (K := 72) slots (by omega) (by omega) hret1_14 hret1_19 hret1_15
      (fun a ha => .inr (.inl (by have := hco a ha; omega)))
      (fun a h1 h2 => keep1_1 a (Tactic.le_of_toNat (by omega)) fun ha => by have := hco a ha; omega)
    have hpb : BytesAt m1 P (preimage ws) := by
      refine preimage_bytes htag hwM hs8 e9 (by have := htag.1; omega) (fun k hk => ?_) (fun k hk => ?_)
      · rw [← hl, ← hsh] at hk
        exact hret1_17 k hk
      · have ek : (P + BitVec.ofNat 64 k).toNat = P.toNat + k := toNat_add_ofNat (by omega)
        refine hret1_18 _ (fun hb => ?_) (.inl (by rw [ek]; omega))
        unfold InRange at hb
        rw [e9, ek] at hb
        omega
    exact hnext _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hM1⟩ rfl rfl
      (by
        show (regs .x12 <<< 3 + 9#64).toNat = _
        rw [BitVec.toNat_add, hsh, show (9#64 : Word).toNat = 9 from rfl]; omega)
      hP0 (by omega) hpb

set_option rv_sym.heap true in
/-- **The preimage's tag** (instruction 82, label 41), functionally: `bytesPart`, `TAG`'s nine bytes stored at
    `P`. -/
theorem bytesPartW {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needM : Nat} (hn : 128 ≤ need) (hnM : 128 + needM ≤ need)
    (hcp : MemcpySpecT env p L.memcpy.idx needM)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (hs0 : 0x10000000 ≤ (regs .x11).toNat) (hs8 : (regs .x11).toNat % 8 = 0)
    (hsn : (regs .x11).toNat + 8 * (regs .x12).toNat ≤ (env.next m).toNat) {ws : List Word}
    (hws : WordsAt m (regs .x11) ws) (hl : (regs .x12).toNat = ws.length) (hx : top.toNat ≤ (regs .x10).toNat)
    {P : Word}
    (hnext : ∀ R M, Common env m top ret regs R M → R .x18 = regs .x11 → R .x20 = P →
      (R .x12).toNat = 8 * (regs .x12).toNat + 9 → (env.next m).toNat ≤ P.toNat →
      P.toNat + 8 * (regs .x12).toNat + 9 ≤ (env.next M).toNat → BytesAt M P (preimage ws) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 140, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, Common env m top ret regs R M → R .x18 = regs .x11 → R .x19 = regs .x12 <<< 3 →
      M.getMem (top + 18446744073709551496#64) = P → M.getMem (top + 18446744073709551504#64) = 0#64 →
      (env.next m).toNat ≤ P.toNat → P.toNat % 8 = 0 →
      P.toNat + 8 * (regs .x12).toNat + 9 ≤ (env.next M).toNat →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 82, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hcom h18 h19 hmP hm0 hP0 hP8 hPn
  have hlay := env.layout
  obtain ⟨-, -, -, -, -, -, -, hMem⟩ := id hcom
  have hnxM := hMem.1.2.1
  have hnm := hMem.1.1
  have hge := hW.next_ge
  have hW1 := hW.heapEnd_le
  have t128 : (top + 18446744073709551488#64).toNat = top.toNat - 128 := toNat_neg rfl (by omega)
  have hI := And.intro hcom (And.intro h18 (And.intro h19 (And.intro hmP hm0)))
  rv_introT hI
  rv_symT hp stop [124] with [hL] using [hcp]
  all_goals simp only [hmP, hm0, BitVec.add_zero] at *
  have ea : ∀ k : Nat, k < 9 → (P + BitVec.ofNat 64 k).toNat = P.toNat + k := fun k hk => toNat_add_ofNat (by omega)
  all_goals try (rw [inWindow_iff]; omega)
  all_goals try (rw [inWindow_iff, toNat_add_ofNat (by omega)]; omega)
  refine copyPartW hp hL hn hnM hcp hstk hW h16 hs0 hs8 hsn hws hl hx hnext _ _ ?_ ?_ ?_ ?_ ?_ ?_ hP0 hP8 ?_ ?_
  · refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
    repeat' (first | exact hMem | rfl | refine mem_byteN (env.next M) ?_ ?_ (by omega) ?_ ?_ |
      refine next_byteN ?_ (Tactic.ne_of_toNat ?_))
    all_goals rw [toNat_alignToDword]; (try rw [toNat_add_ofNat (by omega)]); omega
  · rfl
  · rfl
  · rfl
  · rfl
  · show (0#64 + 9#64 : Word).toNat = 9; rfl
  · repeat rw [next_setByte (Tactic.ne_of_toNat (by
      rw [toNat_alignToDword]; (try rw [toNat_add_ofNat (by omega)]); omega))]
    exact hPn
  · exact tag_bytes (by omega)

end Rv64mc.Proof.Bytecode.BytecodeNewW
