/-
  Rv64mc.Proof.Bytecode.BytecodeNewBytesT

  `Bytecode::new`'s Fiat-Shamir preimage, from the reserved `Vec<u8>` (instruction 82, label 41) to the hash
  (instruction 140): the nine bytes of the version tag stored into the fresh buffer `P` (`bytesPart`), then the
  slice's words copied after them (`copyPart`). A byte store into the buffer keeps `Mem` (`mem_byte`), even into
  its last doubleword, which `NEXT` may cut.

  ## Main results

  * `mem_byte`, `mem_byteN`, `next_byteN`, `copyPart`, `bytesPart`
-/

import Rv64mc.Proof.Bytecode.BytecodeNewHashT

namespace Rv64mc.Proof.Bytecode.BytecodeNewT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.AllocT (AllocSpecT)
open Rv64mc.Proof.Runtime.MemcpyT (MemcpySpecT)
open Rv64mc.Proof.Hash.KeccakHashT (KeccakHashSafeT)
open Rv64mc.Proof.Bytecode.GroupByWordT (ne_of_toNat toNat_neg)
open Rv64mc.Gen.Verifier.Bytecode.Bytecode.New (Link tmpl)

/-- **A byte store into what the function allocated** keeps `Mem` and `NEXT`: its doubleword at or above `NEXT` at
    the entry and below `NEXT` now. -/
theorem mem_byte {env : Env} {ret top : Word} {regs : Reg → Word} {m M : MachineState} {b : Word} {c : BitVec 8}
    (hM : Mem env ret top regs m M) (hlim : env.stackLimit.toNat + 72 ≤ top.toNat)
    (hlo : (env.next m).toNat ≤ (alignToDword b).toNat) (hhi : (alignToDword b).toNat < (env.next M).toNat) :
    Mem env ret top regs m (M.setByte b c) ∧ env.next (M.setByte b c) = env.next M := by
  have hlay := env.layout
  have hnM := hM.1.2.1
  rw [setByte_def]
  have hn : env.next (M.setMem (alignToDword b) (replaceByte (M.getMem (alignToDword b)) (byteOffset b) c)) =
      env.next M := Tactic.next_setMem (Tactic.ne_of_toNat (by omega))
  refine ⟨⟨Tactic.frame_fresh hM.1 hn.symm hlo (by rw [hn]; omega), by rw [MachineState.code_setMem]; exact hM.2.1,
    Tactic.static_store hM.2.2.1 (by omega), hM.2.2.2.keep (K := 72) (by omega) (fun x h1 h2 => ?_) slots⟩, hn⟩
  exact MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))

/-- `mem_byte` with `NEXT` named `N`, for a chain of byte stores. -/
theorem mem_byteN {env : Env} {ret top : Word} {regs : Reg → Word} {m M : MachineState} (N : Word) {b : Word}
    {c : BitVec 8} (hM : Mem env ret top regs m M) (hN : env.next M = N)
    (hlim : env.stackLimit.toNat + 72 ≤ top.toNat)
    (hlo : (env.next m).toNat ≤ (alignToDword b).toNat) (hhi : (alignToDword b).toNat < N.toNat) :
    Mem env ret top regs m (M.setByte b c) :=
  (mem_byte hM hlim hlo (by rw [hN]; exact hhi)).1

/-- A byte store away from `NEXT` keeps it, named `N`. -/
theorem next_byteN {env : Env} {M : MachineState} {N b : Word} {c : BitVec 8} (hN : env.next M = N)
    (hb : alignToDword b ≠ env.nextAddr) : env.next (M.setByte b c) = N :=
  (next_setByte hb).trans hN

set_option rv_sym.heap true in
/-- **The words after the tag** (instruction 124, label 62): unless the slice is empty, `memcpy` of its `8 len`
    bytes to `P + 9`, fresh and apart from the slice; then the hash part, the preimage's `8 len + 9` bytes in `x12`. -/
theorem copyPart {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needM : Nat} (hn : 128 ≤ need) (hnM : 128 + needM ≤ need)
    (hcp : MemcpySpecT env p L.memcpy.idx needM)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (hs0 : 0x10000000 ≤ (regs .x11).toNat) (hs8 : (regs .x11).toNat % 8 = 0)
    (hsn : (regs .x11).toNat + 8 * (regs .x12).toNat ≤ (env.next m).toNat) {P : Word}
    (hnext : ∀ R M, Common env m top ret regs R M → R .x18 = regs .x11 → R .x20 = P →
      (R .x12).toNat = 8 * (regs .x12).toNat + 9 → (env.next m).toNat ≤ P.toNat →
      P.toNat + 8 * (regs .x12).toNat + 9 ≤ (env.next M).toNat →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 140, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, Common env m top ret regs R M → R .x18 = regs .x11 → R .x19 = regs .x12 <<< 3 → R .x20 = P →
      R .x21 = 0#64 → (R .x12).toNat = 9 → (env.next m).toNat ≤ P.toNat → P.toNat % 8 = 0 →
      P.toNat + 8 * (regs .x12).toNat + 9 ≤ (env.next M).toNat →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 124, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hcom h18 h19 h20 h21 h12 hP0 hP8 hPn
  have hlay := env.layout
  obtain ⟨-, -, -, -, -, -, -, hMem⟩ := id hcom
  have hnxM := hMem.1.2.1
  have hnm := hMem.1.1
  have hge := hW.next_ge
  have hW1 := hW.heapEnd_le
  have t128 : (top + 18446744073709551488#64).toNat = top.toNat - 128 := toNat_neg rfl (by omega)
  have hI := And.intro hcom (And.intro h18 (And.intro h19 (And.intro h20 h21)))
  rv_introT hI
  have hlen : (regs .x12).toNat < 2 ^ 28 := by omega
  have hsh : (regs .x12 <<< 3).toNat = 8 * (regs .x12).toNat := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  have e9 : (P + R .x12).toNat = P.toNat + 9 := by rw [BitVec.toNat_add]; omega
  rv_symT hp stop [140] with [hL] using [hcp]
  · -- no words
    have h0 : (regs .x12).toNat = 0 := by rw [hc]; rfl
    exact hnext _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hMem⟩ rfl rfl (by show (R .x12).toNat = _; omega) hP0
      hPn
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
    exact hnext _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hM1⟩ rfl rfl
      (by
        show (regs .x12 <<< 3 + 9#64).toNat = _
        rw [BitVec.toNat_add, hsh, show (9#64 : Word).toNat = 9 from rfl]; omega)
      hP0 (by omega)

set_option rv_sym.heap true in
/-- **The preimage's tag** (instruction 82, label 41, after `Vec::<u8>::reserve`): its pointer `P` and length `0`
    read back from the header at `sp + 8`, the nine bytes of `TAG` stored at `P` (`mem_byteN`, `next_byteN`), then
    `copyPart`. -/
theorem bytesPart {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needM : Nat} (hn : 128 ≤ need) (hnM : 128 + needM ≤ need)
    (hcp : MemcpySpecT env p L.memcpy.idx needM)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (hs0 : 0x10000000 ≤ (regs .x11).toNat) (hs8 : (regs .x11).toNat % 8 = 0)
    (hsn : (regs .x11).toNat + 8 * (regs .x12).toNat ≤ (env.next m).toNat) {P : Word}
    (hnext : ∀ R M, Common env m top ret regs R M → R .x18 = regs .x11 → R .x20 = P →
      (R .x12).toNat = 8 * (regs .x12).toNat + 9 → (env.next m).toNat ≤ P.toNat →
      P.toNat + 8 * (regs .x12).toNat + 9 ≤ (env.next M).toNat →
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
  refine copyPart hp hL hn hnM hcp hstk hW h16 hs0 hs8 hsn hnext _ _ ?_ ?_ ?_ ?_ ?_ ?_ hP0 hP8 ?_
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

end Rv64mc.Proof.Bytecode.BytecodeNewT
