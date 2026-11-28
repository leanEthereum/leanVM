/-
  Rv64mc.Proof.Hash.KeccakHashP.Fin

  `keccak_hash`'s last part (instructions 128 to the return) in the partial proof: the first four lanes of the
  permuted state stored into the digest's slot byte by byte, little-endian (`Model.toLeBytes`), the saved registers
  restored, the return. The bytes outside the slot and apart from the stack are read through the byte stores and
  `MemInvK`'s `keep`.

  ## Main definitions

  * `FinK`

  ## Main results

  * `fin_ok`
-/

import Rv64mc.Proof.Hash.KeccakHashP.Defs
import Rv64mc.Proof.Hash.DigestFromHalves
import Rv64mc.Tactic.Sym

namespace Rv64mc.Proof.Hash.KeccakHashP

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Spec.Hash
open Rv64mc.Proof.Hash.KeccakHashT (saves saves_get Rest)
open Rv64mc.Proof.Hash.DigestFromHalves (inRange_off ne_off ne_self dwordsOf_align frame_setByte bound_of)
open Rv64mc.Gen.Verifier.Hash.KeccakHash (Link tmpl)

variable {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {needC : Nat} {G : State rvIsa → Prop}
  {bud : Nat} {Q : State rvIsa → Prop} {bs : List (BitVec 8)} {ret top : Word} {rest : List Frame}
  {regs : Reg → Word} {m : MachineState}

/-- After the last block's permutation (instruction 128): the digest's slot in `s0`, the final lanes `ws` at the
    stack pointer. -/
def FinK (env : Env) (ws : List Word) (ret top : Word) (regs : Reg → Word) (m : MachineState) (r : Reg → Word)
    (M : MachineState) : Prop :=
  r .x2 = top + 0xfffffffffffffe80#64 ∧ r .x8 = regs .x10 ∧ Rest regs r ∧ MemInvK env ret top regs m M ∧
    ws.length = 25 ∧ WordsAt M (top + 0xfffffffffffffe80#64) ws

/-- At the epilogue (instruction 256): the frame, the static data, the saved registers' slots and the digest
    written with every other byte apart from the stack kept. -/
def Fin2K (env : Env) (bs : List (BitVec 8)) (ret top : Word) (regs : Reg → Word) (m : MachineState)
    (r : Reg → Word) (M : MachineState) : Prop :=
  r .x2 = top + 0xfffffffffffffe80#64 ∧ Rest regs r ∧ env.Frame top (DigestOut (regs .x10)) m M ∧ env.Static M ∧
    (∀ a, top + 0xffffffffffffffd0#64 ≤ a → a ≤ top + 0xfffffffffffffff8#64 →
      M.getMem a = (saves m top ret regs).getMem a) ∧
    KeccakHash.PostS env bs regs m regs M

set_option rv_sym.heap true in
/-- The saved registers restored, the return. -/
theorem fin2_ok (C : CtxK env p i L needC G bud Q bs ret top rest regs m) {r : Reg → Word} {M : MachineState}
    (hT : Fin2K env bs ret top regs m r M) :
    rvIsa.SafeN p sp1Ctx G bud Q ⟨⟨i, 256, ret, top⟩ :: rest, r, M⟩ := by
  obtain ⟨h2, hr, hF, hS, hsv, hq⟩ := hT
  have hp := C.hp; have hk := C.hk; have F := C.F
  have hroom := F.room
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ := saves_get (m := m) (top := top) (ret := ret) (regs := regs)
  have hR := And.intro h2 hr
  rv_intro hR
  rv_sym hp
  open Tactic in
  exact hk _ _ ⟨⟨rf_get_x2 .., (rf_get_x8 ..).trans s2, (rf_get_x9 ..).trans s3, (rf_get_x18 ..).trans s4,
    (rf_get_x19 ..).trans s5, (rf_get_x20 ..).trans s6, rf_get_x21 .., rf_get_x22 .., rf_get_x23 .., rf_get_x24 ..,
    rf_get_x25 .., rf_get_x26 .., rf_get_x27 ..⟩, hF, hS, hq⟩

set_option rv_sym.heap true in
/-- The digest's bytes, the return. -/
theorem fin_ok (C : CtxK env p i L needC G bud Q bs ret top rest regs m) {ws : List Word}
    (hws : Model.keccakHashRust bs = (List.range 4).flatMap fun i => Model.toLeBytes (ws.getD i 0))
    {r : Reg → Word} {M : MachineState} (hT : FinK env ws ret top regs m r M) :
    rvIsa.SafeN p sp1Ctx G bud Q ⟨⟨i, 128, ret, top⟩ :: rest, r, M⟩ := by
  obtain ⟨h2, h8, hr, ⟨hMF, hMS, hMsv, hMK⟩, hl, hw⟩ := hT
  have hp := C.hp; have F := C.F
  have hroom := F.room
  have hR := And.intro h2 (And.intro h8 hr)
  have w0 : M.getMem (top + 18446744073709551232#64) = ws.getD 0 0 := by
    rw [List.getD_eq_getElem _ _ (by omega)]; simpa using hw.2 0 (by omega)
  have w1 : M.getMem (top + 18446744073709551240#64) = ws.getD 1 0 := by
    rw [List.getD_eq_getElem _ _ (by omega), ← hw.2 1 (by omega), BitVec.add_assoc]; rfl
  have w2 : M.getMem (top + 18446744073709551248#64) = ws.getD 2 0 := by
    rw [List.getD_eq_getElem _ _ (by omega), ← hw.2 2 (by omega), BitVec.add_assoc]; rfl
  have w3 : M.getMem (top + 18446744073709551256#64) = ws.getD 3 0 := by
    rw [List.getD_eq_getElem _ _ (by omega), ← hw.2 3 (by omega), BitVec.add_assoc]; rfl
  rv_intro hR
  rv_sym hp stop [256]
  have hlim : env.stackLimit.toNat ≤ top.toNat := by omega
  have hO := F.slot
  have hbw := bound_of hO.2
  have hown : ∀ a, InRange (regs .x10) 32 a → Spec.Hash.DigestOut (regs .x10) (alignToDword a) ∧
      alignToDword a ≠ env.nextAddr ∧ ((alignToDword a).toNat < env.staticLo.toNat ∨
        env.staticHi.toNat ≤ (alignToDword a).toNat) := fun a ha =>
    ⟨dwordsOf_align ha, hO.not_next F.nx hlim (dwordsOf_align ha), hO.not_static F.nx hlim (dwordsOf_align ha)⟩
  have hslot : ∀ a : Word, top.toNat - 0x30 ≤ a.toNat → a.toNat < top.toNat → ∀ k, k < 32 →
      a ≠ alignToDword (regs .x10 + BitVec.ofNat 64 k) := by
    intro a h1 h2 k hk he
    have := env.layout
    have := F.nx
    have hd := dwordsOf_align (inRange_off (q := regs .x10) hk hbw)
    unfold Spec.Hash.DigestOut DwordsOf InRange at hd
    rw [← he] at hd
    have := hO.1
    rw [toNat_alignToDword] at hd this
    omega
  rw [w0, w1, w2, w3]
  refine fin2_ok C ⟨?_, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  all_goals try rfl
  · repeat' (first | refine frame_setByte ?_ (hown _ ?_).1 (hown _ ?_).2.1 | with_reducible exact hMF)
    all_goals first | exact inRange_off (by decide) hbw | exact ⟨le_refl _, by omega⟩
  · repeat' (first | refine Env.static_setMem ?_ (hown _ ?_).2.2 | with_reducible exact hMS)
    all_goals first | exact inRange_off (by decide) hbw | exact ⟨le_refl _, by omega⟩
  · intro a h1 h2
    have e1 := BitVec.le_def.1 h1
    have e2 := BitVec.le_def.1 h2
    rw [KeccakHashT.lo_toNat (by omega)] at e1
    rw [show (top + 0xfffffffffffffff8#64).toNat = top.toNat - 8 by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega] at e2
    repeat rw [getMem_setByte_ne]
    · exact hMsv a h1 h2
    all_goals first
      | exact hslot a (by omega) (by omega) _ (by decide)
      | exact (by simpa using hslot a (by omega) (by omega) 0 (by decide))
  · refine ⟨?_, fun b hb hb' => ?_⟩
    · rw [hws]
      refine ⟨by simp [Model.toLeBytes]; omega, fun k hk => ?_⟩
      simp only [Model.toLeBytes, show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl,
        show List.range 4 = [0, 1, 2, 3] from rfl,
        List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append,
        List.append_nil, List.length_cons, List.length_nil] at hk ⊢
      interval_cases k <;> simp [getByte_setByte_eq, getByte_setByte_ne, BitVec.add_right_inj,
        BitVec.truncate_eq_setWidth]
    · simp only [Layouts.Digest.byteSize] at hb
      repeat rw [getByte_setByte_ne]
      · exact hMK b (F.sp ▸ hb')
      all_goals first | exact ne_off hb (by decide) hbw | exact ne_self hb (by decide)

end Rv64mc.Proof.Hash.KeccakHashP
