/-
  Rv64mc.Proof.Bytecode.BytecodeNewT

  `Bytecode::new(words)` is total (`total`, contract `BytecodeNewPartsT.SpecT`): for every slice of words it writes
  the error (the result's first word `-1`) when the words are not a valid encoding, or the `Bytecode`, whose blocks
  are a vector of `MembersVecT` blocks (`BlocksReprT.BlocksT`), or the run ends with the guest's abort where `alloc`,
  `reserve`, `block_members` or `handle_error` does. A safety contract: the Fiat-Shamir IV's value and the blocks'
  contents are not stated.

  The entry saves nine registers (`saved9_ok`), checks the encoding (`is_valid_encoding_of_a_leanisa_program`),
  allocates the preimage's `8 len + 9` bytes and reserves them (`hdr_ok`), then goes on with
  `BytecodeNewBytesT.bytesPart`, `BytecodeNewHashT.hashPart`, `BytecodeNewLoopT.loop114` and
  `BytecodeNewPartsT.tail`.

  ## Main definitions

  * `saved9`

  ## Main results

  * `saved9_ok`, `hdr_ok`, `total`
-/

import Rv64mc.Proof.Bytecode.BytecodeNewBytesT

namespace Rv64mc.Proof.Bytecode.BytecodeNewT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (BufT RawVecT VecT)
open Rv64mc.Proof.Runtime.AllocT (AllocSpecT)
open Rv64mc.Proof.Runtime.ReserveT (ReserveSpecT)
open Rv64mc.Proof.Runtime.MemcpyT (MemcpySpecT)
open Rv64mc.Proof.Hash.KeccakHashT (KeccakHashSafeT)
open Rv64mc.Proof.Bytecode.GroupByWordT (ne_of_toNat toNat_neg)
open Rv64mc.Gen.Verifier.Bytecode.Bytecode.New (Link tmpl)

/-- The prologue's nine saved words over `m`. -/
def saved9 (m : MachineState) (top ret : Word) (regs : Reg → Word) : MachineState :=
  ((((((((m.setMem (top + 18446744073709551608#64) ret).setMem (top + 18446744073709551600#64) (regs .x8)).setMem
    (top + 18446744073709551592#64) (regs .x9)).setMem (top + 18446744073709551584#64) (regs .x18)).setMem
    (top + 18446744073709551576#64) (regs .x19)).setMem (top + 18446744073709551568#64) (regs .x20)).setMem
    (top + 18446744073709551560#64) (regs .x21)).setMem (top + 18446744073709551552#64) (regs .x22)).setMem
    (top + 18446744073709551544#64) (regs .x23)

/-- The prologue's stores: `Mem` from the entry, `NEXT` kept. -/
theorem saved9_ok {env : Env} {m : MachineState} {top ret : Word} {regs : Reg → Word}
    (hlim : env.stackLimit.toNat + 128 ≤ top.toNat) (hnx : (env.next m).toNat ≤ env.heapEnd.toNat)
    (hS : env.Static m) :
    Mem env ret top regs m (saved9 m top ret regs) ∧ env.next (saved9 m top ret regs) = env.next m := by
  have es : ∀ c : Word, ∀ k, c.toNat + k = 2 ^ 64 → k ≤ 128 → (top + c).toNat = top.toNat - k :=
    fun c k hc hk => toNat_neg hc (by omega)
  have e1 := es 18446744073709551608#64 8 rfl (by omega)
  have e2 := es 18446744073709551600#64 16 rfl (by omega)
  have e3 := es 18446744073709551592#64 24 rfl (by omega)
  have e4 := es 18446744073709551584#64 32 rfl (by omega)
  have e5 := es 18446744073709551576#64 40 rfl (by omega)
  have e6 := es 18446744073709551568#64 48 rfl (by omega)
  have e7 := es 18446744073709551560#64 56 rfl (by omega)
  have e8 := es 18446744073709551552#64 64 rfl (by omega)
  have e9 := es 18446744073709551544#64 72 rfl (by omega)
  refine ⟨⟨?_, by simp only [saved9, MachineState.code_setMem], ?_, ?_⟩, ?_⟩
  · simp only [saved9]
    repeat (first | exact Env.Frame.refl hnx | refine Tactic.frame_slot ?_ (by omega) (by omega))
  · simp only [saved9]
    repeat (first | exact hS | refine Env.static_setMem_stack ?_ (by omega))
  · simp only [saved9, Runtime.SavedT.Saved]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩ <;>
      repeat (first | rw [MachineState.getMem_setMem_eq] | rw [MachineState.getMem_setMem_ne (fun h => by
        have h' := congrArg BitVec.toNat h
        simp only [e1, e2, e3, e4, e5, e6, e7, e8, e9] at h'; omega)])
  · simp only [saved9]
    repeat rw [Env.next_setMem_stack (by omega)]

/-- **The preimage's header `(C, P, 0)` stored at `top - 128`** (`sp`): `Mem` and `NEXT` kept, the header read
    back, every other word kept. -/
theorem hdr_ok {env : Env} {m X : MachineState} {top ret C P : Word} {regs : Reg → Word}
    (hM : Mem env ret top regs m X) (hlim : env.stackLimit.toNat + 128 ≤ top.toNat) :
    Mem env ret top regs m (((X.setMem (top + 18446744073709551488#64) C).setMem (top + 18446744073709551496#64)
      P).setMem (top + 18446744073709551504#64) 0#64) ∧
    env.next (((X.setMem (top + 18446744073709551488#64) C).setMem (top + 18446744073709551496#64) P).setMem
      (top + 18446744073709551504#64) 0#64) = env.next X ∧
    MachineState.getMem (((X.setMem (top + 18446744073709551488#64) C).setMem (top + 18446744073709551496#64)
      P).setMem (top + 18446744073709551504#64) 0#64) (rvCapAt (top + 18446744073709551488#64)) = C ∧
    MachineState.getMem (((X.setMem (top + 18446744073709551488#64) C).setMem (top + 18446744073709551496#64)
      P).setMem (top + 18446744073709551504#64) 0#64) (rvPtrAt (top + 18446744073709551488#64)) = P ∧
    vecLen (((X.setMem (top + 18446744073709551488#64) C).setMem (top + 18446744073709551496#64) P).setMem
      (top + 18446744073709551504#64) 0#64) (top + 18446744073709551488#64) = 0#64 := by
  have t128 := toNat_neg (t := top) (c := 18446744073709551488#64) (k := 128) rfl (by omega)
  have t120 := toNat_neg (t := top) (c := 18446744073709551496#64) (k := 120) rfl (by omega)
  have t112 := toNat_neg (t := top) (c := 18446744073709551504#64) (k := 112) rfl (by omega)
  obtain ⟨M1, n1⟩ := hM.slot (K := 72) (F := 128) (a := top + 18446744073709551488#64) (v := C) slots hlim
    (by omega) (by omega)
  obtain ⟨M2, n2⟩ := M1.slot (K := 72) (F := 128) (a := top + 18446744073709551496#64) (v := P) slots hlim
    (by omega) (by omega)
  obtain ⟨M3, n3⟩ := M2.slot (K := 72) (F := 128) (a := top + 18446744073709551504#64) (v := 0#64) slots hlim
    (by omega) (by omega)
  obtain ⟨c1, c2, -, -, c5⟩ := Runtime.SavedT.hdr_at top 18446744073709551488#64
    (((X.setMem (top + 18446744073709551488#64) C).setMem (top + 18446744073709551496#64) P).setMem
      (top + 18446744073709551504#64) 0#64)
  have e8 : (18446744073709551488#64 + 8#64 : Word) = 18446744073709551496#64 := rfl
  have e16 : (18446744073709551488#64 + 16#64 : Word) = 18446744073709551504#64 := rfl
  refine ⟨M3, by rw [n3, n2, n1], ?_, ?_, by rw [c5, e16]; exact MachineState.getMem_setMem_eq⟩
  · rw [c1, MachineState.getMem_setMem_ne (ne_of_toNat (by omega)),
      MachineState.getMem_setMem_ne (ne_of_toNat (by omega)), MachineState.getMem_setMem_eq]
  · rw [c2, e8, MachineState.getMem_setMem_ne (ne_of_toNat (by omega)), MachineState.getMem_setMem_eq]

set_option rv_sym.heap true in
/-- **`Bytecode::new` is total**, with 128 bytes of stack beyond its callees'. -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needV needH needA needR needM needK needB : Nat} (hn : 128 ≤ need) (hnV : 128 + needV ≤ need)
    (hnH : 128 + needH ≤ need) (hnA : 128 + needA ≤ need) (hnR : 128 + needR ≤ need) (hnM : 128 + needM ≤ need)
    (hnK : 128 + needK ≤ need) (hnB : 128 + needB ≤ need)
    (hiv : IsValidEncodingT.specT env p L.isValidEncodingOfALeanisaProgram.idx needV)
    (hhe : Aborts env p L.handleError.idx needH) (hal : AllocSpecT env p L.alloc.idx needA)
    (hrs : ReserveSpecT env 1 1 p L.reserve.idx needR) (hcp : MemcpySpecT env p L.memcpy.idx needM)
    (hkh : KeccakHashSafeT env p L.keccakHash.idx needK) (hbm : BlockMembersT.SpecT env p L.blockMembers.idx needB) :
    SpecT env p i need := by
  intro ws
  have hal' : HoldsT env p L.alloc.idx needA AllocPre (AllocPost env) (Stop := AbortStop) :=
    hal.mono_stop fun _ _ _ _ _ h => h.1
  have hiv' := hiv ws
  rv_autoT hp stop [82] with [hL] using [hiv', hal', hhe, hrs]
  all_goals
    have hlay := env.layout
    have hlim : env.stackLimit.toNat + 128 ≤ top.toNat := by omega
    obtain ⟨hM0, hn0⟩ := saved9_ok (ret := ret) (regs := regs) hlim hpre_5 hpre_4
    simp only [saved9] at hM0 hn0
    have t128 : (top + 18446744073709551488#64).toNat = top.toNat - 128 := toNat_neg rfl (by omega)
    obtain ⟨hM1, -⟩ := hM0.call_below (K := 72) (F := 128) slots (by omega) hlim t128 hret1_14 keep1_1 hret1_17
      hret1_15
    have hnm1 : (env.next m).toNat ≤ (env.next m1).toNat := by rw [← hn0]; exact hret1_14.1
    have hge := hpre_16.next_ge
    have hW1 := hpre_16.heapEnd_le
    have hL64 : ws.length < 2 ^ 28 := by unfold Env.Live at hpre_12; omega
    have hl12 : (regs .x12).toNat = ws.length := by rw [hpre_10, BitVec.toNat_ofNat]; omega
    have hsh : (BitVec.ofNat 64 ws.length <<< 3).toNat = 8 * ws.length := by
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat]; omega
    have hsz : (BitVec.ofNat 64 ws.length <<< 3 + 9#64).toNat = 8 * ws.length + 9 := by
      rw [BitVec.toNat_add, hsh, show (9#64 : Word).toNat = 9 from rfl]; omega
    have hsn : (regs .x11).toNat + 8 * (regs .x12).toNat ≤ (env.next m).toNat := by
      unfold Env.Live at hpre_12; omega
  · exact .inl rfl
  · rw [hsz]; omega
  all_goals
    obtain ⟨hM2, -⟩ := hM1.call_below (K := 72) (F := 128) slots (by omega) hlim t128 hret2_14 keep2_1 hret2_19
      hret2_15
    have hn2 := hret2_14.1
    obtain ⟨hMY, hnY, hcY, hpY, hlY⟩ := hdr_ok (X := m2) (C := BitVec.ofNat 64 ws.length <<< 3 + 9#64)
      (P := r2 .x10) hM2 hlim
    rw [hsz] at hret2_18
  · rw [hcY, hpY]; right; unfold Env.Live; rw [hnY, hsz]; omega
  · simp only [Tactic.rf_set_x1, Tactic.rf_get_x10, hcY]; rw [hsz]; omega
  · rw [hcY, hpY]; right; refine ⟨by omega, by unfold Env.Live; rw [hnY, hsz]; omega, hret2_17⟩
  · simp only [Tactic.rf_set_x1, Tactic.rf_get_x10, hcY]; rw [hsz]; omega
  · -- after `reserve`: the preimage's tag, words and hash, then the blocks
    have g := Runtime.SavedT.hdr_at top 18446744073709551488#64
    have hgo : ∀ a : Word, GrowOut (updReg (Tactic.rf (r2 .x0) L.s3.hi (top + 18446744073709551488#64) (r2 .x3)
        (r2 .x4) (r2 .x5) (r2 .x6) (r2 .x7) (regs .x10) (BitVec.ofNat 64 ws.length) (top + 18446744073709551488#64)
        (BitVec.ofNat 64 ws.length <<< 3 + 9#64) (r2 .x12) (r2 .x13) (r2 .x14) (r2 .x15) (r2 .x16) (r2 .x17)
        (regs .x11) (BitVec.ofNat 64 ws.length <<< 3) (BitVec.ofNat 64 ws.length <<< 3 + 9#64) (regs .x21)
        (regs .x22) (regs .x23) (regs .x24) (regs .x25) (regs .x26) (regs .x27) (r2 .x28) (r2 .x29) (r2 .x30)
        (r2 .x31)) .x1 (L.base + 164#64)) (((m2.setMem (top + 18446744073709551488#64)
        (BitVec.ofNat 64 ws.length <<< 3 + 9#64)).setMem (top + 18446744073709551496#64) (r2 .x10)).setMem
        (top + 18446744073709551504#64) 0#64) a → top.toNat - 128 ≤ a.toNat ∧ a.toNat + 72 < top.toNat := by
      intro a ha
      simp only [GrowOut, Tactic.rf_set_x1, Tactic.rf_get_x10] at ha
      have t120 : (top + (18446744073709551488#64 + 8#64)).toNat = top.toNat - 120 :=
        toNat_neg (t := top) (c := 18446744073709551496#64) (k := 120) rfl (by omega)
      rcases ha with rfl | rfl
      · rw [(g m).1, t128]; omega
      · rw [(g m).2.1, t120]; omega
    obtain ⟨hM4, -⟩ := hMY.call_at (K := 72) (F := 128) slots (by omega) hlim t128 hret4_14 hgo keep4_1 hret4_25
      hret4_15
    rw [(g m).1] at hcY
    rw [(g m).2.1] at hpY
    rw [(g _).2.2.1, hcY, hlY] at hret4_17
    obtain ⟨-, hp4⟩ := hret4_17 (by simp)
    rw [(g m4).2.2.2.1, (g _).2.2.2.1, hpY] at hp4
    rw [hlY, (g m4).2.2.2.2] at hret4_16
    have hown : env.Owned m top (regs .x10) 64 := ⟨by rw [← hpre_2]; exact hpre_6, hpre_7⟩
    refine bytesPart hp hL hn hnM hcp hpre_3 hpre_16 hpre_15 hpre_13 hpre_14 hsn (P := r2 .x10)
      (hashPart hp hL hn hnK hnA hnH hnB hnM hkh hal hhe hbm hcp hk hstop hpre_3 hpre_16 hpre_15 hown hpre_8 hpre_9
        hpre_13 hpre_14 hsn) _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact ⟨rfl, rfl, hpre_10.symm, rfl, rfl, rfl, rfl, hM4⟩
    · rfl
    · show BitVec.ofNat 64 ws.length <<< 3 = _; rw [hpre_10]
    · exact hp4
    · exact hret4_16
    · omega
    · exact hret2_17
    · have h4 : (env.next m2).toNat ≤ (env.next m4).toNat := hnY ▸ hret4_14.1
      rw [hl12]; omega

end Rv64mc.Proof.Bytecode.BytecodeNewT

/-- info: 'Rv64mc.Proof.Bytecode.BytecodeNewT.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bytecode.BytecodeNewT.total
