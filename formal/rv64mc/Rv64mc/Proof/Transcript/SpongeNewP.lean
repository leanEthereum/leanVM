/-
  Rv64mc.Proof.Transcript.SpongeNewP

  `Sponge::new` keeps its windows-free partial contract (`Spec.Transcript.SpongeNew.spec`), over the partial
  contracts of `Digest::words`, `memset` (`MemsetSpecO`), `keccak_f` and `memcpy`: the two digests' words in lanes
  `0..8` of a stack buffer (`Digest::words` at the digest its bytes hold, `wordsB`, read back as the digests through
  the frames, `bytesOf_keep`), the other lanes zeroed, the buffer permuted (`Model.newLanes`), then the tail from the
  permutation's return (`tail_ok`): the buffer copied into the slot and read back as doublewords (`words_of_copy`),
  the ground tag and the queue zeroed. The slot's alignment comes from the tag's store (`safe_aligned_store`). The
  body is cut as `SpongeNewT`'s total proof is.

  ## Main definitions

  * `WordsPreP`, `WordsPostB`, `TailInvP`

  ## Main results

  * `wordsB`, `bytesOf_keep`, `words_of_copy`, `saves_keep`, `tail_ok`, `ok`
-/

import Rv64mc.Proof.Transcript.SpongeNewT
import Rv64mc.Proof.Hash.KeccakF.Defs
import Rv64mc.Proof.Transcript.SpongeMem
import Rv64mc.Proof.Transcript.Trap
import Rv64mc.Spec.Hash.DigestWords
import Rv64mc.Spec.Hash.KeccakF
import Rv64mc.Spec.Runtime.MemsetOwned
import Rv64mc.Tactic.Sym

namespace Rv64mc.Proof.Transcript.SpongeNewP

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Transcript.SpongeNewT (bytesOf getMem_zero_of_bytes off320)
open Rv64mc.Gen.Verifier.Transcript.Sponge.New (Link tmpl)

/-- `Digest::words`' precondition without the digest's value. -/
def WordsPreP (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  env.Owned m (regs .x2) (regs .x10) Layouts.Digest.byteSize ∧ (regs .x10).toNat % 8 = 0 ∧
    ((regs .x10).toNat + Layouts.Digest.byteSize ≤ (regs .x11).toNat ∨
      (regs .x11).toNat + Layouts.Digest.byteSize ≤ (regs .x10).toNat) ∧
    (regs .x11).toNat + Layouts.Digest.byteSize < 2 ^ 64 ∧
    OffStack env (regs .x2) (regs .x11) Layouts.Digest.byteSize

/-- `Digest::words`' postcondition at the digest its bytes hold. -/
def WordsPostB (regs : Reg → Word) (m : MachineState) (_r' : Reg → Word) (m' : MachineState) : Prop :=
  WordsAt m' (regs .x10) (Model.digestWordsRust (bytesOf m (regs .x11) 32))

/-- **`Digest::words`' contract** at the digest its bytes hold. -/
theorem wordsB {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : Spec.Hash.DigestWords.spec env p i need) :
    Holds env p i need (WordsPreP env) WordsPostB Spec.Hash.DigestWords.Out :=
  fun G n Q ret top rest regs m ⟨he, hs, hst, hn, ⟨ho, ha, hap, hlt, hoff⟩, hal⟩ hk =>
    h (bytesOf m (regs .x11) 32) G n Q ret top rest regs m
      ⟨he, hs, hst, hn, ⟨⟨⟨by simp [bytesOf], ⟨by simp only [bytesOf, List.length_ofFn]; exact hlt,
        fun k _ => by simp only [bytesOf, List.getElem_ofFn]⟩⟩, ho, ha, hap⟩, hoff⟩, hal⟩ hk

/-- A digest's bytes, read back. -/
theorem bytesOf_eq {m : MachineState} {a : Word} {d : List (BitVec 8)} (h : DigestAt m a d) : bytesOf m a 32 = d := by
  obtain ⟨hl, hb⟩ := h
  apply List.ext_getElem (by simp only [bytesOf, List.length_ofFn]; exact hl.symm)
  intro k _ h2
  simp only [bytesOf, List.getElem_ofFn]
  exact hb.2 k h2

/-- A digest's bytes, read back through stores that keep its doublewords. -/
theorem bytesOf_keep {m P : MachineState} {a : Word} {d : List (BitVec 8)} (hd : DigestAt m a d)
    (h : ∀ y : Word, (alignToDword a).toNat ≤ y.toNat → y.toNat < a.toNat + 32 → P.getMem y = m.getMem y) :
    bytesOf P a 32 = d :=
  bytesOf_eq (digest_keep hd h)

/-- The new sponge's lanes: `keccak_f` of the digests' words and zeros. -/
theorem new_state (iv pi : List (BitVec 8)) :
    (Model.SpongeRust.new iv pi).state = Model.keccakFRust (Model.newLanes iv pi) := by
  simp only [Model.SpongeRust.new, Model.newLanes]

/-- Doublewords read from the bytes a copy wrote, both ranges aligned. -/
theorem words_of_copy {M m' : MachineState} {d s : Word} {ws : List Word} (hd : d.toNat % 8 = 0)
    (hs : s.toNat % 8 = 0) (hdn : d.toNat + 8 * ws.length < 2 ^ 64) (hw : WordsAt M s ws)
    (hc : ∀ k < 8 * ws.length, m'.getByte (d + BitVec.ofNat 64 k) = M.getByte (s + BitVec.ofNat 64 k)) :
    WordsAt m' d ws := by
  refine ⟨hdn, fun j hj => ?_⟩
  rw [← hw.2 j hj]
  apply eq_of_forall_extractByte
  intro t ht
  have hsn := hw.1
  have a1 : (d + BitVec.ofNat 64 (8 * j)).toNat % 8 = 0 := by rw [toNat_add_lt (by omega)]; omega
  have a2 : (s + BitVec.ofNat 64 (8 * j)).toNat % 8 = 0 := by rw [toNat_add_lt (by omega)]; omega
  rw [← getByte_aligned a1 ht, ← getByte_aligned a2 ht, BitVec.add_assoc d, ← BitVec.ofNat_add, hc _ (by omega),
    BitVec.ofNat_add, ← BitVec.add_assoc]

/-- The state after the permutation (instruction 42): the slot's pointer, the saved registers, the frame of the
    stack stores and the callees, the static data, the saved registers' slots and the permuted lanes. -/
def TailInvP (env : Env) (iv pi : List (BitVec 8)) (ret top : Word) (regs : Reg → Word) (m : MachineState)
    (R : Reg → Word) (M : MachineState) : Prop :=
  R .x2 = top + 18446744073709551392#64 ∧ R .x8 = regs .x12 ∧ R .x9 = regs .x10 ∧
    R .x18 = regs .x18 ∧ R .x19 = regs .x19 ∧ R .x20 = regs .x20 ∧ R .x21 = regs .x21 ∧ R .x22 = regs .x22 ∧
    R .x23 = regs .x23 ∧ R .x24 = regs .x24 ∧ R .x25 = regs .x25 ∧ R .x26 = regs .x26 ∧ R .x27 = regs .x27 ∧
    env.Frame top Tactic.F m M ∧ env.Static M ∧
    M.getMem (top + 18446744073709551608#64) = ret ∧ M.getMem (top + 18446744073709551600#64) = regs .x8 ∧
    M.getMem (top + 18446744073709551592#64) = regs .x9 ∧
    WordsAt M (top + 18446744073709551392#64) (Model.keccakFRust (Model.newLanes iv pi))

set_option rv_sym.heap true in
/-- From the permutation's return: the state copied into the slot, the tag and the queue zeroed, the return. -/
theorem tail_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needS needC : Nat} (hnS : 224 + needS ≤ need) (hnC : 224 + needC ≤ need)
    (hset : MemsetSpecO env p L.memset.idx needS) (hcp : MemcpySpec env p L.memcpy.idx needC)
    (iv pi : List (BitVec 8)) {G : State rvIsa → Prop} {n : Nat} {Q : State rvIsa → Prop} {ret top : Word}
    {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', Holds.post env (SpongeNew.Post iv pi) (Spec.Whir.SretOut Layouts.Sponge.byteSize) ret top regs m
      r' m' → rvIsa.SafeN p sp1Ctx G n Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hst : env.Static m)
    (hnx : (env.next m).toNat ≤ env.heapEnd.toNat) (hal : top.toNat % 16 = 0)
    (hin : InFrame top (regs .x10) Layouts.Sponge.byteSize) :
    ∀ R M, TailInvP env iv pi ret top regs m R M →
      rvIsa.SafeN p sp1Ctx G n Q ⟨⟨i, 42, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hinv
  rv_intro hinv
  rv_sym hp stop [55] with [hL, (by omega : env.stackLimit.toNat + 224 ≤ top.toNat),
    (by decide : (200#64).toNat = 200), (by decide : (104#64).toNat = 104)] using [hcp, hset]
  have hc17 := hret1_17
  have hc18 := hret1_18
  refine safe_aligned_store (x := regs .x10 + 0#64) hp rfl rfl fun hal8 => ?_
  rv_sym hp with [hL, (by omega : env.stackLimit.toNat + 224 ≤ top.toNat),
    (by decide : (200#64).toNat = 200), (by decide : (104#64).toNat = 104)] using [hcp, hset]
  obtain ⟨hlo, hn⟩ := hin
  simp only [Layouts.Sponge.byteSize] at hn
  rw [BitVec.add_zero] at hal8
  have hlen := newLanes_length iv pi
  have hkl : (Model.keccakFRust (Model.newLanes iv pi)).length = 25 := by
    rw [← Hash.KeccakF.stAt_0]; exact Hash.KeccakF.length_stAt hlen 0
  have hsp : (top + 18446744073709551392#64).toNat = top.toNat - 224 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  refine ⟨hal8, ⟨by rw [new_state]; exact hkl, rfl, Nat.zero_le _⟩, ?_, fun k hk => absurd hk (Nat.not_lt_zero _),
    ?_, ?_⟩
  · rw [new_state]
    show WordsAt _ (regs .x10 + BitVec.ofNat 64 24) _
    refine words_of_copy (by rw [toNat_add_ofNat (by omega)]; omega) (by rw [hsp]; omega)
      (by rw [hkl, toNat_add_ofNat (by omega)]; omega) hinv_19 fun k hk => ?_
    rw [hkl] at hk
    have h24 : (regs .x10 + 24#64).toNat = (regs .x10).toNat + 24 := toNat_add_ofNat (by omega)
    have hx : (regs .x10 + 24#64 + BitVec.ofNat 64 k).toNat = (regs .x10).toNat + 24 + k := by
      rw [toNat_add_ofNat (by rw [h24]; omega), h24]
    rw [hret1_18 _ (by
        unfold InRange; rw [hx, toNat_add_ofNat (by omega)]; simp only [BitVec.toNat_ofNat]; omega),
      getByte_congr (MachineState.getMem_setMem_ne fun he => by
        have := congrArg BitVec.toNat he; rw [toNat_alignToDword, hx] at this; omega)]
    exact hc17 k (by simp only [BitVec.toNat_ofNat]; omega)
  · show _ = BitVec.ofNat 64 0
    have hal : (regs .x10 + 320#64).toNat % 8 = 0 := by rw [toNat_add_ofNat (by omega)]; omega
    rw [show BitVec.ofNat 64 Layouts.Sponge.n_pending = 320#64 from rfl, getMem_zero_of_bytes hal fun k hk => by
      rw [off320 _ k, hret1_17 (96 + k) (by simp only [BitVec.toNat_ofNat]; omega)]; rfl]
  · show _ = BitVec.ofNat 64 0
    have h0 : m1.getMem (regs .x10) = BitVec.ofNat 64 0 := by
      apply eq_of_forall_extractByte
      intro t ht
      have hx : (regs .x10 + BitVec.ofNat 64 t).toNat = (regs .x10).toNat + t := toNat_add_ofNat (by omega)
      rw [← getByte_aligned hal8 ht, hret1_18 _ (by
          unfold InRange; rw [hx, toNat_add_ofNat (by omega)]; simp only [BitVec.toNat_ofNat]; omega),
        getByte_aligned hal8 ht, MachineState.getMem_setMem_eq]
    convert h0 using 2
    apply BitVec.eq_of_toNat_eq
    simp

/-- The prologue's three saves keep every word below them or at or above the stack top. -/
theorem saves_keep {m : MachineState} {top ret x8 x9 y : Word} (ht : 24 ≤ top.toNat)
    (hy : y.toNat + 24 < top.toNat ∨ top.toNat ≤ y.toNat) :
    (((m.setMem (top + 18446744073709551608#64) ret).setMem (top + 18446744073709551600#64) x8).setMem
      (top + 18446744073709551592#64) x9).getMem y = m.getMem y := by
  have h8 : (top + 18446744073709551608#64).toNat = top.toNat - 8 := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have h16 : (top + 18446744073709551600#64).toNat = top.toNat - 16 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have h24 : (top + 18446744073709551592#64).toNat = top.toNat - 24 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rw [MachineState.getMem_setMem_ne fun he => by rw [he, h24] at hy; omega,
    MachineState.getMem_setMem_ne fun he => by rw [he, h16] at hy; omega,
    MachineState.getMem_setMem_ne fun he => by rw [he, h8] at hy; omega]

/-- A word outside a callee's `Out`: the callee's range unfolded to numbers. -/
local macro "not_out" : tactic => `(tactic| (
  simp only [Spec.Hash.KeccakF.Out, Spec.Hash.KeccakF.stateBytes, Spec.Hash.DigestWords.Out, CopyOut, DwordsOf,
    InRange, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, toNat_alignToDword, BitVec.toNat_ofNat,
    Layouts.Digest.byteSize]
  omega))

set_option rv_sym.heap true in
/-- **`Sponge::new` keeps its contract**, with its 224-byte frame and its callees' stack. -/
theorem ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needW needS needK needC : Nat} (hnW : 224 + needW ≤ need) (hnS : 224 + needS ≤ need)
    (hnK : 224 + needK ≤ need) (hnC : 224 + needC ≤ need)
    (hw : Spec.Hash.DigestWords.spec env p L.words.idx needW)
    (hset : MemsetSpecO env p L.memset.idx needS)
    (hkf : Spec.Hash.KeccakF.spec env p L.keccakF.idx needK)
    (hcp : MemcpySpec env p L.memcpy.idx needC) : SpongeNew.spec env p i need := by
  intro iv pi
  rv_auto hp stop [42] with [hL, (by omega : env.stackLimit.toNat + 224 ≤ top.toNat),
    (by decide : (200#64).toNat = 200), (by decide : (136#64).toNat = 136), (by decide : (104#64).toNat = 104),
    (by decide : (32#64).toNat = 32)] using [wordsB hw, hset, hkf (Model.newLanes iv pi), hcp]
  · have h := hpre_6.2.1; rw [hpre_6.1] at h; exact h
  · have h := hpre_7.2.1; rw [hpre_7.1] at h; exact h
  · exact newLanes_length iv pi
  all_goals
    have hly := env.layout
    have hsp : (top + 18446744073709551392#64).toNat = top.toNat - 224 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have h424 : (top + 18446744073709551424#64).toNat = top.toNat - 192 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have h456 : (top + 18446744073709551456#64).toNat = top.toNat - 160 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rw [hpre_2] at hpre_8 hpre_12 hpre_13
    have hd1 := hpre_6.2.1
    have hd2 := hpre_7.2.1
    rw [hpre_6.1] at hd1
    rw [hpre_7.1] at hd2
    simp only [Layouts.Digest.byteSize, Layouts.Sponge.byteSize, Env.Live] at hd1 hd2 hpre_9 hpre_12 hpre_13
    rw [bytesOf_keep hpre_6 fun y h1 h2 => saves_keep (by omega) (by
      have := toNat_alignToDword (regs .x11); rcases hpre_12 with h | h <;> omega)] at hret1_16
    have hn1 : env.next (((m.setMem (top + 18446744073709551608#64) ret).setMem (top + 18446744073709551600#64)
        (regs .x8)).setMem (top + 18446744073709551592#64) (regs .x9)) = env.next m := by
      rw [Env.next_setMem_stack (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega),
        Env.next_setMem_stack (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega),
        Env.next_setMem_stack (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)]
    rw [bytesOf_keep hpre_7 fun y h1 h2 => by
      have := toNat_alignToDword (regs .x12)
      rw [keep1_2 y (by rw [hn1]; rcases hpre_13 with h | h <;> omega) (by not_out)]
      exact saves_keep (by omega) (by rcases hpre_13 with h | h <;> omega)] at hret2_16
  · show WordsAt m3 (top + 18446744073709551392#64) (Model.newLanes iv pi)
    refine ⟨by rw [newLanes_length, hsp]; omega, fun k hk => ?_⟩
    rw [newLanes_length] at hk
    rw [← List.getD_eq_getElem _ 0, newLanes_getD iv pi hk]
    have hA : (top + 18446744073709551392#64 + BitVec.ofNat 64 (8 * k)).toNat = top.toNat - 224 + 8 * k := by
      rw [toNat_add_ofNat (by omega), hsp]
    have hal : (top + 18446744073709551392#64 + BitVec.ofNat 64 (8 * k)).toNat % 8 = 0 := by rw [hA]; omega
    split_ifs with h4 h8
    · rw [keep3_1 _ (BitVec.le_def.2 (by rw [hA, hsp]; omega)) (by not_out),
        keep2_1 _ (BitVec.le_def.2 (by rw [hA, hsp]; omega)) (by not_out),
        List.getD_eq_getElem _ _ (by simp [Model.digestWordsRust]; omega)]
      exact hret1_16.2 k (by simp [Model.digestWordsRust]; omega)
    · have e : top + 18446744073709551392#64 + BitVec.ofNat 64 (8 * k) =
          top + 18446744073709551424#64 + BitVec.ofNat 64 (8 * (k - 4)) := by
        apply BitVec.eq_of_toNat_eq
        rw [hA, toNat_add_ofNat (by omega), h424]
        omega
      rw [keep3_1 _ (BitVec.le_def.2 (by rw [hA, hsp]; omega)) (by not_out), e,
        List.getD_eq_getElem _ _ (by simp [Model.digestWordsRust]; omega)]
      exact hret2_16.2 (k - 4) (by simp [Model.digestWordsRust]; omega)
    · refine getMem_zero_of_bytes hal fun t ht => ?_
      have e : top + 18446744073709551392#64 + BitVec.ofNat 64 (8 * k) + BitVec.ofNat 64 t =
          top + 18446744073709551456#64 + BitVec.ofNat 64 (8 * k - 64 + t) := by
        apply BitVec.eq_of_toNat_eq
        rw [toNat_add_ofNat (by rw [hA]; omega), hA, toNat_add_ofNat (by omega), h456]
        omega
      rw [e, hret3_17 _ (by simp only [BitVec.toNat_ofNat]; omega)]
      rfl
  · refine tail_ok env p i L hp hL hnS hnC hset hcp iv pi hk hpre_3 hpre_4 hpre_5 hpre_14
      ⟨hpre_8, hpre_9⟩ _ _ ?_
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals try rv_close
    all_goals
      have h8 : (top + 18446744073709551608#64).toNat = top.toNat - 8 := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      have h16 : (top + 18446744073709551600#64).toNat = top.toNat - 16 := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      have h24 : (top + 18446744073709551592#64).toNat = top.toNat - 24 := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      rw [keep4_1 _ (BitVec.le_def.2 (by omega)) (by not_out), keep3_1 _ (BitVec.le_def.2 (by omega)) (by not_out),
        keep2_1 _ (BitVec.le_def.2 (by omega)) (by not_out), keep1_1 _ (BitVec.le_def.2 (by omega)) (by not_out)]
      simp (disch := decide) only [getMem_setMem_off, MachineState.getMem_setMem_eq]

end Rv64mc.Proof.Transcript.SpongeNewP

/-- info: 'Rv64mc.Proof.Transcript.SpongeNewP.ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Transcript.SpongeNewP.ok
