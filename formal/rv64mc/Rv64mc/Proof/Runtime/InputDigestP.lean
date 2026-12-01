/-
  Rv64mc.Proof.Runtime.InputDigestP

  `Input::digest` against its corrected contract (`InputDigestSpecS`), over `Input::word`'s `NEXT`-keeping contract
  (`InputWordSpecN`): four words read through the reader, their 32 bytes stored at `sret` little-endian, the saved
  registers restored. The words lie below the stack's limit, so the calls (which keep `NEXT` and write only the
  reader and their stack) keep them; every byte outside the result and the reader and apart from the stack is
  read through the calls' frames and the byte stores.

  ## Main results

  * `ok`
-/

import Rv64mc.Spec.Runtime.InputStack
import Rv64mc.Spec.Runtime.KeepsNext
import Rv64mc.Proof.Hash.DigestFromHalves
import Rv64mc.Gen.Tmpl.VerifierRv64.Input.Digest
import Rv64mc.Tactic.Sym
import Rv64mc.Proof.Runtime.InputWord
import Rv64mc.Proof.Runtime.KeepsNext

namespace Rv64mc.Proof.Runtime.InputDigestP

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Gen.VerifierRv64.Input.Digest (Link tmpl)
open Rv64mc.Proof.Hash.DigestFromHalves (inRange_off ne_off ne_self dwordsOf_align frame_setByte)

variable {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link}

/-- The six saves of the prologue. -/
def saves (m : MachineState) (top ret : Word) (regs : Reg → Word) : MachineState :=
  (((((m.setMem (top + 18446744073709551608#64) ret).setMem (top + 18446744073709551600#64) (regs .x8)).setMem
    (top + 18446744073709551592#64) (regs .x9)).setMem (top + 18446744073709551584#64) (regs .x18)).setMem
    (top + 18446744073709551576#64) (regs .x19)).setMem (top + 18446744073709551568#64) (regs .x20)

/-- The saves keep every word below them or at or above the stack top. -/
theorem saves_keep {m : MachineState} {top ret a : Word} {regs : Reg → Word} (ht : 48 ≤ top.toNat)
    (ha : a.toNat + 48 < top.toNat ∨ top.toNat ≤ a.toNat) : (saves m top ret regs).getMem a = m.getMem a := by
  have hne : ∀ c : Word, 2 ^ 64 - 48 ≤ c.toNat → a ≠ top + c := fun c hc he => by
    rw [he, BitVec.toNat_add] at ha; omega
  unfold saves
  rw [MachineState.getMem_setMem_ne (hne _ (by decide)), MachineState.getMem_setMem_ne (hne _ (by decide)),
    MachineState.getMem_setMem_ne (hne _ (by decide)), MachineState.getMem_setMem_ne (hne _ (by decide)),
    MachineState.getMem_setMem_ne (hne _ (by decide)), MachineState.getMem_setMem_ne (hne _ (by decide))]

/-- The saved slots' words. -/
theorem saves_get {m : MachineState} {top ret : Word} {regs : Reg → Word} :
    (saves m top ret regs).getMem (top + 18446744073709551608#64) = ret ∧
    (saves m top ret regs).getMem (top + 18446744073709551600#64) = regs .x8 ∧
    (saves m top ret regs).getMem (top + 18446744073709551592#64) = regs .x9 ∧
    (saves m top ret regs).getMem (top + 18446744073709551584#64) = regs .x18 ∧
    (saves m top ret regs).getMem (top + 18446744073709551576#64) = regs .x19 ∧
    (saves m top ret regs).getMem (top + 18446744073709551568#64) = regs .x20 := by
  unfold saves
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [MachineState.getMem_setMem_eq, MachineState.getMem_setMem_ne, BitVec.add_right_inj]

/-- A call keeping `NEXT`, writing words at or above `stackLimit`, keeps a word below the stack's limit. -/
theorem keep_low {t a : Word} {out : Word → Prop} {M M' : MachineState} (hf : env.Frame t out M M')
    (hn : env.next M' = env.next M) (ha : a.toNat < env.stackLimit.toNat)
    (hout : ∀ b, out b → env.stackLimit.toNat ≤ b.toNat) : M'.getMem a = M.getMem a := by
  by_cases he : a = env.nextAddr
  · rw [he]; exact hn
  refine hf.2.2 a fun hw => ?_
  rcases hw with hw | hw | hw | hw
  · omega
  · rw [hn] at hw; omega
  · exact he hw
  · have := hout a hw; omega

/-- A call keeping `NEXT`, from a stack top no higher, writing only the reader's two words, keeps every byte outside
    the reader and apart from the stack below `top`. -/
theorem keep_call {top t x : Word} {out : Word → Prop} {m M M' : MachineState}
    (hK : ∀ b, ¬ InRange x 16 b → OffStack env top b 1 → M.getByte b = m.getByte b)
    (hf : env.Frame t out M M') (hn : env.next M' = env.next M) (ht : t.toNat ≤ top.toNat)
    (htop : top.toNat % 8 = 0) (hx : x.toNat + 16 < 2 ^ 64) (hout : ∀ a, out a → a = x ∨ a = x + 8#64) :
    ∀ b, ¬ InRange x 16 b → OffStack env top b 1 → M'.getByte b = m.getByte b := by
  intro b hb hoff
  rw [← hK b hb hoff]
  refine getByte_congr ?_
  have hal := toNat_alignToDword b
  by_cases ha : alignToDword b = env.nextAddr
  · rw [ha]; exact hn
  refine hf.2.2 _ fun hw => ?_
  unfold OffStack at hoff
  unfold InRange at hb
  rcases hw with hw | hw | hw | hw
  · omega
  · rw [hn] at hw; omega
  · exact ha hw
  · rcases hout _ hw with h | h
    · rw [h] at hal; omega
    · have h8 : (x + 8#64).toNat = x.toNat + 8 := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      rw [h, h8] at hal; omega

/-- Stores into the stack below `top` keep every byte apart from that stack. -/
theorem saves_byte {m : MachineState} {top ret b : Word} {regs : Reg → Word} (ht : 48 ≤ top.toNat)
    (hlim : env.stackLimit.toNat + 48 ≤ top.toNat) (htop : top.toNat % 8 = 0) (hoff : OffStack env top b 1) :
    (saves m top ret regs).getByte b = m.getByte b := by
  refine getByte_congr (saves_keep ht ?_)
  have := toNat_alignToDword b
  unfold OffStack at hoff
  omega

/-- The saves' frame. -/
theorem saves_frame {m : MachineState} {top ret : Word} {regs : Reg → Word} {out : Word → Prop}
    (hnx : (env.next m).toNat ≤ env.heapEnd.toNat) (hlim : env.stackLimit.toNat + 48 ≤ top.toNat) :
    env.Frame top out m (saves m top ret regs) ∧ env.next (saves m top ret regs) = env.next m := by
  refine ⟨?_, ?_⟩
  · unfold saves
    repeat refine Tactic.frame_slot ?_ ?_ ?_
    · exact Env.Frame.refl hnx
    all_goals (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
  · unfold saves
    repeat refine Env.next_setMem_stack_trans ?_ ?_
    · rfl
    all_goals (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)

/-- The reader's slice pointer and length at entry. -/
abbrev q0 (regs : Reg → Word) (m : MachineState) : Word := m.getMem (inputPtrAt (regs .x11))
abbrev l0 (regs : Reg → Word) (m : MachineState) : Word := m.getMem (inputLenAt (regs .x11))

/-- At the epilogue (instruction 168): the frame, the static data, the saved registers' slots, the postcondition. -/
def EpiD (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (r : Reg → Word) (M : MachineState) :
    Prop :=
  r .x2 = top + 18446744073709551568#64 ∧ r .x21 = regs .x21 ∧ r .x22 = regs .x22 ∧ r .x23 = regs .x23 ∧
    r .x24 = regs .x24 ∧ r .x25 = regs .x25 ∧ r .x26 = regs .x26 ∧ r .x27 = regs .x27 ∧
    env.Frame top (DigestOut regs m) m M ∧ env.Static M ∧
    M.getMem (top + 18446744073709551608#64) = ret ∧ M.getMem (top + 18446744073709551600#64) = regs .x8 ∧
    M.getMem (top + 18446744073709551592#64) = regs .x9 ∧ M.getMem (top + 18446744073709551584#64) = regs .x18 ∧
    M.getMem (top + 18446744073709551576#64) = regs .x19 ∧ M.getMem (top + 18446744073709551568#64) = regs .x20 ∧
    InputDigestPostS env regs m regs M

set_option rv_sym.heap true in
/-- The saved registers restored, the return. -/
theorem epi_ok (hp : p[i]? = some (tmpl L)) {G : State rvIsa → Prop} {n : Nat} {Q : State rvIsa → Prop}
    {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', Holds.post env (InputDigestPostS env) DigestOut ret top regs m r' m' →
      rvIsa.SafeN p sp1Ctx G n Q ⟨rest, r', m'⟩)
    {r : Reg → Word} {M : MachineState} (hT : EpiD env ret top regs m r M) :
    rvIsa.SafeN p sp1Ctx G n Q ⟨⟨i, 168, ret, top⟩ :: rest, r, M⟩ := by
  obtain ⟨h2, h21, h22, h23, h24, h25, h26, h27, hF, hS, s1, s2, s3, s4, s5, s6, hq⟩ := hT
  have hR := And.intro h2 (And.intro h21 (And.intro h22 (And.intro h23 (And.intro h24 (And.intro h25
    (And.intro h26 h27))))))
  rv_intro hR
  rv_sym hp
  exact hq

/-- After the four reads (instruction 48): the words in `s3`, `s4`, `s1`, `a0`, the result's slot in `s0`, the
    frame, the static data, the saved registers' slots, the reader advanced by four words, and every byte outside
    the reader and apart from the stack as at entry. -/
def StoresD (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (r : Reg → Word)
    (M : MachineState) : Prop :=
  r .x2 = top + 18446744073709551568#64 ∧ r .x8 = regs .x10 ∧ r .x21 = regs .x21 ∧ r .x22 = regs .x22 ∧
    r .x23 = regs .x23 ∧ r .x24 = regs .x24 ∧ r .x25 = regs .x25 ∧ r .x26 = regs .x26 ∧ r .x27 = regs .x27 ∧
    r .x19 = m.getMem (q0 regs m) ∧ r .x20 = m.getMem (q0 regs m + 8#64) ∧ r .x9 = m.getMem (q0 regs m + 16#64) ∧
    r .x10 = m.getMem (q0 regs m + 24#64) ∧
    env.Frame top (DigestOut regs m) m M ∧ env.Static M ∧
    M.getMem (top + 18446744073709551608#64) = ret ∧ M.getMem (top + 18446744073709551600#64) = regs .x8 ∧
    M.getMem (top + 18446744073709551592#64) = regs .x9 ∧ M.getMem (top + 18446744073709551584#64) = regs .x18 ∧
    M.getMem (top + 18446744073709551576#64) = regs .x19 ∧ M.getMem (top + 18446744073709551568#64) = regs .x20 ∧
    4 ≤ (l0 regs m).toNat ∧ M.getMem (inputPtrAt (regs .x11)) = q0 regs m + 32#64 ∧
    M.getMem (inputLenAt (regs .x11)) = l0 regs m - 4#64 ∧
    ∀ b, ¬ InRange (regs .x11) Layouts.Input.byteSize b → OffStack env top b 1 → M.getByte b = m.getByte b

set_option rv_sym.heap true in
/-- The result's 32 bytes. -/
theorem stores_ok (hp : p[i]? = some (tmpl L)) {G : State rvIsa → Prop} {n : Nat} {Q : State rvIsa → Prop}
    {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', Holds.post env (InputDigestPostS env) DigestOut ret top regs m r' m' →
      rvIsa.SafeN p sp1Ctx G n Q ⟨rest, r', m'⟩)
    (hsp : regs .x2 = top) (hlim : env.stackLimit.toNat + 48 ≤ top.toNat) (hal : top.toNat % 16 = 0)
    (hx : top.toNat ≤ (regs .x10).toNat) (hxw : (regs .x10).toNat + 32 < 2 ^ 64)
    (hr7 : (regs .x11).toNat + Layouts.Input.byteSize < 2 ^ 64)
    (hrd : ∀ b, InRange (regs .x11) Layouts.Input.byteSize b →
      ¬ InRange (alignToDword (regs .x10)) (Layouts.Digest.byteSize + (regs .x10).toNat % 8) b)
    {r : Reg → Word} {M : MachineState} (hT : StoresD env ret top regs m r M) :
    rvIsa.SafeN p sp1Ctx G n Q ⟨⟨i, 48, ret, top⟩ :: rest, r, M⟩ := by
  obtain ⟨h2, h8, h21, h22, h23, h24, h25, h26, h27, h19, h20, h9, h10, hF, hS, s1, s2, s3, s4, s5, s6, hl4, hptr,
    hlen, hK⟩ := hT
  have hR := And.intro h2 (And.intro h8 (And.intro h21 (And.intro h22 (And.intro h23 (And.intro h24 (And.intro h25
    (And.intro h26 (And.intro h27 (And.intro h19 (And.intro h20 (And.intro h9 h10)))))))))))
  rv_intro hR
  rv_sym hp stop [168]
  have hly := env.layout
  have hxa : ∀ a, InRange (regs .x10) 32 a → top.toNat ≤ (alignToDword a).toNat := by
    intro a ha; unfold InRange at ha; rw [toNat_alignToDword]; omega
  have hown : ∀ a, InRange (regs .x10) 32 a → DigestOut regs m (alignToDword a) ∧
      alignToDword a ≠ env.nextAddr ∧ ((alignToDword a).toNat < env.staticLo.toNat ∨
        env.staticHi.toNat ≤ (alignToDword a).toNat) := fun a ha =>
    ⟨Or.inl (dwordsOf_align ha), fun he => by have := hxa a ha; rw [he] at this; omega,
      Or.inr (by have := hxa a ha; omega)⟩
  have hin : ∀ c : Word, c.toNat < 32 → InRange (regs .x10) 32 (regs .x10 + c) := fun c hc => by
    unfold InRange; rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]; omega
  have hslot : ∀ a : Word, a.toNat < top.toNat → ∀ c : Word, c.toNat < 32 → a ≠ alignToDword (regs .x10 + c) :=
    fun a ha c hc he => by have := hxa _ (hin c hc); rw [← he] at this; omega
  have hrd' : ∀ a, InRange (regs .x11) Layouts.Input.byteSize a → ∀ c : Word, c.toNat < 32 →
      a ≠ alignToDword (regs .x10 + c) :=
    fun a ha c hc he => hrd a ha (by rw [he]; exact dwordsOf_align (hin c hc))
  have hslot0 : ∀ a : Word, a.toNat < top.toNat → a ≠ alignToDword (regs .x10) := fun a ha => by
    simpa using hslot a ha 0#64 (by decide)
  refine epi_ok hp hk ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?fr, ?st, ?_, ?_, ?_, ?_, ?_, ?_, ?post⟩
  iterate 8 rfl
  case fr =>
    repeat' (first | refine frame_setByte ?_ (hown _ ?_).1 (hown _ ?_).2.1 | with_reducible exact hF)
    all_goals first | exact inRange_off (by decide) hxw | exact ⟨le_refl _, by omega⟩
  case st =>
    repeat' (first | refine Env.static_setMem ?_ (hown _ ?_).2.2 | with_reducible exact hS)
    all_goals first | exact inRange_off (by decide) hxw | exact ⟨le_refl _, by omega⟩
  case post =>
    have hpn : ∀ c : Word, c.toNat < 32 → inputPtrAt (regs .x11) ≠ alignToDword (regs .x10 + c) :=
      hrd' _ (by
        rw [InputWord.inputPtrAt_eq]; exact ⟨le_refl _, by simp only [Layouts.Input.byteSize]; omega⟩)
    have hln : ∀ c : Word, c.toNat < 32 → inputLenAt (regs .x11) ≠ alignToDword (regs .x10 + c) :=
      hrd' _ (by rw [InputWord.inputLenAt_eq]; exact inRange_off (c := 8) (by decide) hr7)
    refine ⟨hl4, fun k hk => ?_, ?_, ?_, fun b hb hb' hoff => ?_⟩
    · simp only [Layouts.Digest.byteSize] at hk
      interval_cases k <;> simp [getByte_setByte_eq, getByte_setByte_ne, BitVec.add_right_inj, extractByte,
        BitVec.truncate_eq_setWidth]
    · repeat rw [getMem_setByte_ne]
      · exact hptr
      all_goals first | (refine hpn _ ?_; decide) | simpa using hpn 0#64 (by decide)
    · repeat rw [getMem_setByte_ne]
      · exact hlen
      all_goals first | (refine hln _ ?_; decide) | simpa using hln 0#64 (by decide)
    · simp only [Layouts.Digest.byteSize] at hb
      repeat rw [getByte_setByte_ne]
      · exact hK b hb' (hsp ▸ hoff)
      all_goals first | exact ne_off hb (by decide) hxw | exact ne_self hb (by decide)
  all_goals
    repeat rw [getMem_setByte_ne]
    rotate_left
    all_goals try first
      | (refine hslot _ ?_ _ ?_ <;> first | decide | (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))
      | (refine hslot0 _ ?_; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
  · exact s1
  · exact s2
  · exact s3
  · exact s4
  · exact s5
  · exact s6

set_option rv_sym.heap true in
/-- **`Input::digest` keeps its corrected contract**, with its 48-byte frame and `Input::word`'s stack. -/
theorem ok (hp : p[i]? = some (tmpl L)) (hL : L.WF p) {needW : Nat} (hw : InputWordSpecN env p L.word.idx needW) :
    InputDigestSpecS env p i (48 + needW) := by
  rv_auto hp stop [48] with [hL] using [hw]
  have hF1 : env.Frame (top + 18446744073709551568#64)
      (fun b => b = inputPtrAt (regs .x11) ∨ b = inputLenAt (regs .x11)) (saves m top ret regs) m1 := hret1_14
  obtain ⟨c1a, c1b, c1c, c1d⟩ : (saves m top ret regs).getMem (inputLenAt (regs .x11)) ≠ 0 ∧
      r1 .x10 = (saves m top ret regs).getMem ((saves m top ret regs).getMem (inputPtrAt (regs .x11))) ∧
      m1.getMem (inputPtrAt (regs .x11)) = (saves m top ret regs).getMem (inputPtrAt (regs .x11)) + 8 ∧
      m1.getMem (inputLenAt (regs .x11)) = (saves m top ret regs).getMem (inputLenAt (regs .x11)) - 1 := hret1_16
  have hN1 : env.next m1 = env.next m := hret1_17
  have hF2 : env.Frame (top + 18446744073709551568#64)
      (fun b => b = inputPtrAt (regs .x11) ∨ b = inputLenAt (regs .x11)) m1 m2 := hret2_14
  have hF3 : env.Frame (top + 18446744073709551568#64)
      (fun b => b = inputPtrAt (regs .x11) ∨ b = inputLenAt (regs .x11)) m2 m3 := hret3_14
  have hF4 : env.Frame (top + 18446744073709551568#64)
      (fun b => b = inputPtrAt (regs .x11) ∨ b = inputLenAt (regs .x11)) m3 m4 := hret4_14
  clear hret1_14 hret1_17 hret2_14 hret3_14 hret4_14
  have hly := env.layout
  have hlim : env.stackLimit.toNat + 48 ≤ top.toNat := by omega
  simp only [Layouts.Input.byteSize, Layouts.Digest.byteSize] at hpre_7 hpre_9
  rw [hpre_2] at hpre_8 hpre_12
  have hq := hpre_11
  generalize hqd : m.getMem (inputPtrAt (regs .x11)) = q at hq
  generalize hld : m.getMem (inputLenAt (regs .x11)) = l
  have hq8 : (q + 8).toNat = q.toNat + 8 := by rw [BitVec.toNat_add]; simp; omega
  have hq16 : (q + 16).toNat = q.toNat + 16 := by rw [BitVec.toNat_add]; simp; omega
  have hq24 : (q + 24).toNat = q.toNat + 24 := by rw [BitVec.toNat_add]; simp; omega
  have hp0 : inputPtrAt (regs .x11) = regs .x11 := InputWord.inputPtrAt_eq _
  have hl0 : inputLenAt (regs .x11) = regs .x11 + 8#64 := InputWord.inputLenAt_eq _
  have hx8 : (regs .x11 + 8#64).toNat = (regs .x11).toNat + 8 := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hout : ∀ b : Word, (b = inputPtrAt (regs .x11) ∨ b = inputLenAt (regs .x11)) →
      env.stackLimit.toNat ≤ b.toNat := fun b hb => by
    rcases hb with h | h <;> rw [h]
    · rw [hp0]; omega
    · rw [hl0, hx8]; omega
  have houtE : ∀ b : Word, (b = inputPtrAt (regs .x11) ∨ b = inputLenAt (regs .x11)) →
      b = regs .x11 ∨ b = regs .x11 + 8#64 := fun b hb => hb.imp (·.trans hp0) (·.trans hl0)
  have hsv0 := saves_frame (out := DigestOut regs m) (ret := ret) (regs := regs) hpre_5 hlim
  have hP0 : (saves m top ret regs).getMem (inputPtrAt (regs .x11)) = q := by
    rw [saves_keep (by omega) (Or.inr (by rw [hp0]; omega)), hqd]
  have hL0 : (saves m top ret regs).getMem (inputLenAt (regs .x11)) = l := by
    rw [saves_keep (by omega) (Or.inr (by rw [hl0, hx8]; omega)), hld]
  have hW : ∀ c : Word, c.toNat ≤ 24 → (q + c).toNat = q.toNat + c.toNat →
      (saves m top ret regs).getMem (q + c) = m.getMem (q + c) := fun c hc he =>
    saves_keep (by omega) (Or.inl (by rw [he]; omega))
  obtain ⟨c2a, c2b, c2c, c2d⟩ := hret2_16
  obtain ⟨c3a, c3b, c3c, c3d⟩ := hret3_16
  obtain ⟨c4a, c4b, c4c, c4d⟩ := hret4_16
  have hN1' : env.next m1 = env.next (saves m top ret regs) := hN1.trans hsv0.2.symm
  have kl : ∀ a : Word, a.toNat < env.stackLimit.toNat →
      m4.getMem a = (saves m top ret regs).getMem a := fun a ha => by
    rw [keep_low hF4 hret4_17 ha hout, keep_low hF3 hret3_17 ha hout, keep_low hF2 hret2_17 ha hout,
      keep_low hF1 hN1' ha hout]
  have e16 : q + 8 + 8 = q + 16 := by rw [BitVec.add_assoc]; rfl
  have e24 : q + 8 + 8 + 8 = q + 24 := by rw [e16, BitVec.add_assoc]; rfl
  have e32 : q + 8 + 8 + 8 + 8 = q + 32#64 := by rw [e24, BitVec.add_assoc]; rfl
  have w0 : r1 .x10 = m.getMem (q0 regs m) := by
    rw [c1b, hP0, saves_keep (by omega) (Or.inl (by omega)), ← hqd]
  have w1 : r2 .x10 = m.getMem (q0 regs m + 8#64) := by
    rw [c2b, c1c, hP0, keep_low hF1 hN1' (by omega) hout, hW _ (by decide) hq8, ← hqd]; rfl
  have w2 : r3 .x10 = m.getMem (q0 regs m + 16#64) := by
    rw [c3b, c2c, c1c, hP0, e16, keep_low hF2 hret2_17 (by omega) hout, keep_low hF1 hN1' (by omega) hout,
      hW _ (by decide) hq16, ← hqd]; rfl
  have w3 : r4 .x10 = m.getMem (q0 regs m + 24#64) := by
    rw [c4b, c3c, c2c, c1c, hP0, e24, keep_low hF3 hret3_17 (by omega) hout, keep_low hF2 hret2_17 (by omega) hout,
      keep_low hF1 hN1' (by omega) hout, hW _ (by decide) hq24, ← hqd]; rfl
  have hsp : (top + 18446744073709551568#64).toNat = top.toNat - 48 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hlim' : env.stackLimit.toNat ≤ (top + 18446744073709551568#64).toNat := by omega
  have ab : ∀ a : Word, top.toNat - 48 ≤ a.toNat → a.toNat < top.toNat →
      m4.getMem a = (saves m top ret regs).getMem a := fun a h1 h2 => by
    have hno : ¬ (a = inputPtrAt (regs .x11) ∨ a = inputLenAt (regs .x11)) := fun h => by
      rcases h with h | h
      · rw [h, hp0] at h2; omega
      · rw [h, hl0, hx8] at h2; omega
    rw [hF4.getMem_above hlim' (by omega) hno, hF3.getMem_above hlim' (by omega) hno,
      hF2.getMem_above hlim' (by omega) hno, hF1.getMem_above hlim' (by omega) hno]
  have ab' : ∀ c : Word, 2 ^ 64 - 48 ≤ c.toNat → m4.getMem (top + c) = (saves m top ret regs).getMem (top + c) :=
    fun c hc => ab _ (by rw [BitVec.toNat_add]; omega) (by rw [BitVec.toNat_add]; omega)
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ := saves_get (m := m) (top := top) (ret := ret) (regs := regs)
  have hfr : env.Frame top (DigestOut regs m) m m4 :=
    (((hsv0.1.trans hF1 (by omega) fun a ha => Or.inr (Or.inr (Or.inr (Or.inr ha)))).trans hF2 (by omega)
      fun a ha => Or.inr (Or.inr (Or.inr (Or.inr ha)))).trans hF3 (by omega)
      fun a ha => Or.inr (Or.inr (Or.inr (Or.inr ha)))).trans hF4 (by omega)
      fun a ha => Or.inr (Or.inr (Or.inr (Or.inr ha)))
  have hK0 : ∀ b, ¬ InRange (regs .x11) 16 b → OffStack env top b 1 →
      (saves m top ret regs).getByte b = m.getByte b := fun b _ hoff =>
    saves_byte (by omega) hlim (by omega) hoff
  have hK := keep_call (keep_call (keep_call (keep_call hK0 hF1 hN1' (by omega) (by omega) hpre_7 houtE) hF2
    hret2_17 (by omega) (by omega) hpre_7 houtE) hF3 hret3_17 (by omega) (by omega) hpre_7 houtE) hF4 hret4_17
    (by omega) (by omega) hpre_7 houtE
  rw [hP0] at c1c
  rw [hL0] at c1a c1d
  rw [c1c] at c2c
  rw [c2c] at c3c
  rw [c3c] at c4c
  rw [c1d] at c2a c2d
  rw [c2d] at c3a c3d
  rw [c3d] at c4a c4d
  refine stores_ok hp hk hpre_2 hlim hpre_13 hpre_8 hpre_9 hpre_7 hpre_10 ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, hfr, hret4_15, (ab' 18446744073709551608#64 (by decide)).trans s1,
    (ab' 18446744073709551600#64 (by decide)).trans s2, (ab' 18446744073709551592#64 (by decide)).trans s3,
    (ab' 18446744073709551584#64 (by decide)).trans s4, (ab' 18446744073709551576#64 (by decide)).trans s5,
    (ab' 18446744073709551568#64 (by decide)).trans s6, ?l4, ?ptr, ?len, hK⟩
  case l4 => show 4 ≤ (m.getMem (inputLenAt (regs .x11))).toNat; rw [hld]; bv_omega
  case ptr => rw [c4c, e32, ← hqd]
  case len => rw [c4d]; show _ = m.getMem (inputLenAt (regs .x11)) - 4#64; rw [hld]; bv_omega
  iterate 9 rfl
  exacts [w0, w1, w2, w3]

end Rv64mc.Proof.Runtime.InputDigestP

/-- info: 'Rv64mc.Proof.Runtime.InputDigestP.ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Runtime.InputDigestP.ok
