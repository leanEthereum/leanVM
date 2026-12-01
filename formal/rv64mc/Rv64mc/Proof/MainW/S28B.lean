/-
  Rv64mc.Proof.MainW.S28B

  `main`'s part `S28W` from label 47 (`I47W`): `MainT.s28b`'s run, with `Input::digest` (5) by its contract that
  stops only short of four words (`Table.BoolB3a.inputDigestBS`'s statement, its `DigestStop` an `AbortStop`), then
  the stream's count and its buffer by `try_allocate_in`, the `halt` and `handle_error` stopping the run as in
  `MainT`. `Input::digest`'s post has four words left and gives the decoder's public input: the four words past the
  reader (`s28_digW`), whose bytes it wrote at `sp + 0x98` (`Bytes.digestAt_of_words`), kept by `try_allocate_in`
  (`digestAt_keep`). The decoder then reads the stream's count (`read_streamCount`), and `try_allocate_in`'s post
  gives the buffer's capacity and liveness (`ta_cap`). Label 64 (`I64W`) takes `M0`, the memory at label 47.

  ## Main definitions

  * `DigQW`

  ## Main results

  * `digW'`, `DigQW.parts`, `s28_digW`, `digestAt_keep`, `ta_cap`, `s28bW`, `s28W`
-/

import Rv64mc.Proof.MainW.S28A
import Rv64mc.Proof.MainT.S28B

namespace Rv64mc.Proof.MainW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.MainDecode
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.TryAllocateInT (TryAllocRv64SpecT)
open Rv64mc.Proof.Runtime.InputDigestT (ReaderB DigestPreT)
open Rv64mc.Proof.WalkT (Inv Goes offs slots)
open Rv64mc.Proof.MainT (Mem sp Grow I47 X254 MBuf dig_ret ta_ret mbuf_of_taQ taW taPtrAt_eq)
open Rv64mc.Proof.MainB (DecodeAt input_kept)
open Rv64mc.Gen.Main (Link tmpl)

variable {env : Env}

/-- `Input::digest`'s postcondition, sealed. -/
@[irreducible] def DigQW (env : Env) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word) (m' : MachineState) :
    Prop :=
  Runtime.InputDigestB.PostW env regs m r' m'

/-- `Input::digest`'s contract with its stop an abort, sealed. -/
theorem digW' {p : Lprog (Op Reg) Reg} {j need : Nat}
    (h : HoldsT env p j need (fun regs m => DigestPreT env regs m ∧ ReaderB env (regs .x11) m)
      (Runtime.InputDigestB.PostW env) DigestOut Runtime.InputDigestB.DigestStop) :
    HoldsT env p j need (MainT.DigP env) (DigQW env) DigestOut AbortStop := by
  unfold MainT.DigP DigQW; exact h.mono_stop fun _ _ _ _ _ hs => hs.1

/-- What `main` reads of `Input::digest`'s post: the reader `ReaderB`, four words left before, the digest's bytes at
    `a` from the four words past the reader, the reader advanced by 32 bytes and four words. -/
theorem DigQW.parts {regs r' : Reg → Word} {m m' : MachineState} {a r : Word} (h : DigQW env regs m r' m')
    (h10 : regs .x10 = a) (h11 : regs .x11 = r) :
    ReaderB env r m' ∧ 4 ≤ (m.getMem (inputLenAt r)).toNat ∧
      (∀ k, k < Layouts.Digest.byteSize → m'.getByte (a + BitVec.ofNat 64 k) =
        extractByte (m.getMem (m.getMem (inputPtrAt r) + BitVec.ofNat 64 (8 * (k / 8)))) (k % 8)) ∧
      m'.getMem (inputPtrAt r) = m.getMem (inputPtrAt r) + 32#64 ∧
      m'.getMem (inputLenAt r) = m.getMem (inputLenAt r) - 4#64 := by
  unfold DigQW Runtime.InputDigestB.PostW InputDigestPostS at h
  rw [h10, h11] at h
  exact ⟨h.1.1, h.1.2.1, h.1.2.2.1, h.1.2.2.2.1, h.1.2.2.2.2.1⟩

/-- **The public input read**: the four words past the reader, 32 bytes on. -/
theorem s28_digW {words : List Word} {bc : List LeanVM.Parameters.K} {pos : Nat} {ptr len : Word}
    (hD : DecodeAt words (.pub bc) pos ptr len) (h4 : 4 ≤ len.toNat) :
    ∃ (h3 : pos + 3 < words.length), DecodeAt words (.streamCount bc
      (digestOf words[pos] words[pos + 1] words[pos + 2] words[pos + 3])) (pos + 4) (ptr + 32#64) (len - 4#64) := by
  have hl := hD.len_toNat
  have h3 : pos + 3 < words.length := by omega
  refine ⟨h3, hD.advance (k := 4) (by omega) ?_⟩
  have e : words.drop pos = words[pos] :: words[pos + 1] :: words[pos + 2] :: words[pos + 3] ::
      words.drop (pos + 4) := by
    rw [List.drop_eq_getElem_cons (by omega)]; congr 1
    rw [List.drop_eq_getElem_cons (by omega)]; congr 1
    rw [List.drop_eq_getElem_cons (by omega)]; congr 1
    rw [List.drop_eq_getElem_cons (by omega)]
  rw [e]
  rfl

/-- **A digest kept** by a memory that keeps its four words, 8-byte aligned. -/
theorem digestAt_keep {M X : MachineState} {a : Word} {d : List (BitVec 8)} (h : DigestAt M a d)
    (ha : a.toNat % 8 = 0)
    (hk : ∀ b : Word, a.toNat ≤ b.toNat → b.toNat < a.toNat + 32 → X.getMem b = M.getMem b) : DigestAt X a d := by
  obtain ⟨hlen, hb⟩ := h
  refine ⟨hlen, hb.keep fun j hj => getByte_congr (hk _ ?_ ?_)⟩ <;>
  · have h1 := hb.1
    rw [hlen] at hj h1
    simp only [Layouts.Digest.byteSize] at hj h1
    have e : (a + BitVec.ofNat 64 j).toNat = a.toNat + j := toNat_add_ofNat (by omega)
    rw [toNat_alignToDword, e]
    omega

/-- **The stream's buffer `try_allocate_in` returned** on `Ok`, with `c` elements of 16 bytes, alignment 8: its
    capacity at `a + 8` at least `c` and below `2^63`, its `16 c` bytes at `a + 16` live. -/
theorem ta_cap {regs r' : Reg → Word} {m m' : MachineState} {a : Word} (h : MainT.TaQ env regs m r' m')
    (h10 : regs .x10 = a) (h12 : regs .x12 = 8#64) (h13 : regs .x13 = 16#64) (htag : m'.getMem a = 0#64)
    (hn : 8 ≤ (env.next m').toNat) :
    (regs .x11).toNat ≤ (m'.getMem (a + 8#64)).toNat ∧ (m'.getMem (a + 8#64)).toNat < 2 ^ 63 ∧
      env.Live m' (m'.getMem (a + 16#64)) (16 * (regs .x11).toNat) := by
  unfold MainT.TaQ TryAllocRv64Post at h
  rw [h10, taPtrAt_eq, h13] at h
  have ec : taCapAt a = a + 8#64 := rfl
  rw [ec] at h
  obtain ⟨hlt, ⟨h0, hc, hp⟩ | ⟨-, hc, hf, -⟩⟩ := h.1 htag
  · have hx : (regs .x11).toNat = 0 := by simp only [BitVec.toNat_ofNat] at h0; omega
    rw [hc, hp, h12, hx]
    unfold Env.Live
    simp only [BitVec.toNat_ofNat]
    omega
  · rw [hc]
    simp only [BitVec.toNat_ofNat] at hlt hf
    refine ⟨Nat.le_refl _, by omega, ?_⟩
    unfold Env.Live
    have := hf.2
    omega

/-- **`S28W` from label 47**: `Input::digest`, the stream's count, its buffer, then `I64W`; or the abort. -/
theorem s28bW (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needD needA needE : Nat} (hnD : 416 + needD ≤ need) (hnA : 416 + needA ≤ need)
    (hnE : 416 + needE ≤ need)
    (hdig : HoldsT env p L.digest.idx needD (fun regs m => DigestPreT env regs m ∧ ReaderB env (regs .x11) m)
      (Runtime.InputDigestB.PostW env) DigestOut Runtime.InputDigestB.DigestStop)
    (hta : TryAllocRv64SpecT env p L.tryAllocateInInVerifierRv64.idx needA)
    (hhalt : Aborts env p L.halt.idx 0) (herr : Aborts env p L.handleError.idx needE) (words : List Word) :
    MPartW env words p i need 94 (I47W words) [(128, I64W words)] := by
  intro Q ret top rest regs m hstop hstk hal hW h2 hC houts R M hI
  have g64 : Goes env p i Q ret top rest regs m 128 (I64W words) := houts (128, I64W words) (by simp)
  have hlim : env.stackLimit.toNat + 416 ≤ top.toNat := by omega
  have hdig' := digW' hdig
  have hta' := taW hta
  obtain ⟨hpre, hend⟩ := hC
  obtain ⟨⟨hR, hM, hRB, hBc, hnx⟩, bc, hBF, pos, hD⟩ := hI
  have hR' : R .x2 = top + 18446744073709551200#64 := hR
  have hkept := input_kept hpre hM
  clear hR houts hdig hta
  have hlay := env.layout
  have htop := hW.top_le
  have hst : env.Static M := hM.2.2.1
  have hnxM : (env.next M).toNat ≤ env.heapEnd.toNat := hM.1.2.1
  have esp : (top + 18446744073709551200#64).toNat = top.toNat - 416 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hW' : Windows env (top + 18446744073709551200#64) M := (hW.after hM.2.1 hM.1.1).callee (by omega)
  rv_introT hR'
  rv_symT hp stop [102] with [hL, hlim] using [hdig']
  · exact MainT.digP_at rfl rfl rfl hlim htop hal hend hRB
  obtain ⟨hM1, hG1, rd1, hnx1⟩ := dig_ret hM hlim htop hal hret1_14 hret1_15 hret1_17 rfl rfl (Grow.refl M)
  have e1 : inputPtrAt (top + 18446744073709551272#64) = top + 18446744073709551272#64 := by simp [inputPtrAt]
  have e2 : inputLenAt (top + 18446744073709551272#64) = top + 18446744073709551280#64 := by
    simp only [inputLenAt, Layouts.Input.f0, Layouts.SliceE.len]; rw [BitVec.add_assoc]; rfl
  obtain ⟨hRB1, h4, hby, hq1, hl1⟩ := DigQW.parts hret1_16 (a := top + 18446744073709551352#64)
    (r := top + 18446744073709551272#64) rfl rfl
  rw [e1] at hq1 hby
  rw [e2] at hl1 h4
  obtain ⟨hp3, hDig⟩ := s28_digW hD h4
  rw [← hq1, ← hl1] at hDig
  have e352 : (top + 18446744073709551352#64).toNat = top.toNat - 264 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hDA := digestAt_of_words (m := M) (M := m1) (a := top + 18446744073709551352#64)
    (q := M.getMem (top + 18446744073709551272#64)) (w0 := words[pos]) (w1 := words[pos + 1])
    (w2 := words[pos + 2]) (w3 := words[pos + 3]) (by omega) (fun j hj => by
      rw [hD.getMem hkept (by omega)]
      interval_cases j <;> rfl) hby
  have hkept1 := input_kept hpre hM1
  have hq := hRB1.2
  rw [e1] at hq
  obtain ⟨hq0, hq8, hql⟩ := hq
  have hst1 : env.Static m1 := hret1_15
  have hW1 : Windows env (top + 18446744073709551200#64) m1 := (hW.after hM1.2.1 hM1.1.1).callee (by omega)
  clear hret1_14 hret1_16 hW' hst hdig' hq1 hl1 hD hby hkept
  rv_symT hp stop [128] with [hL, hlim] using [hta', hhalt, herr]
  · exact MainT.taP_at rfl rfl rfl (by show 0 < (16#64).toNat; decide) (by show (16#64).toNat < 2 ^ 63; decide)
      hlim htop hal
  · exact hret2_14.2.1
  obtain ⟨hM2, hG2, rd2, -⟩ := ta_ret hM1 hlim htop hret2_14 hret2_15 hret2_17 rfl hG1
  have e272 : (top + 18446744073709551272#64).toNat = top.toNat - 344 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have e280 : (top + 18446744073709551280#64).toNat = top.toNat - 336 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have e288 : (top + 18446744073709551288#64).toNat = top.toNat - 328 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have k272 : m2.getMem (top + 18446744073709551272#64) = m1.getMem (top + 18446744073709551272#64) :=
    rd2 _ (by omega) (.inl (by omega))
  have k280 : m2.getMem (top + 18446744073709551280#64) = m1.getMem (top + 18446744073709551280#64) :=
    rd2 _ (by omega) (.inl (by omega))
  have e448 : top + 18446744073709551432#64 + 16#64 = top + 18446744073709551448#64 := by
    rw [BitVec.add_assoc]; rfl
  have e440 : top + 18446744073709551432#64 + 8#64 = top + 18446744073709551440#64 := by
    rw [BitVec.add_assoc]; rfl
  have hB : MBuf env M m2 (m2.getMem (top + 18446744073709551448#64))
      (16 * (m1.getMem (m1.getMem (top + 18446744073709551272#64))).toNat) := by
    have := mbuf_of_taQ (M0 := M) (a := top + 18446744073709551432#64) (s := 16) hret2_16 rfl rfl hc hG1.1
    rw [e448] at this; exact this
  have hcap := ta_cap (a := top + 18446744073709551432#64) hret2_16 rfl rfl rfl hc
    (by have := hG2.1; omega)
  rw [e440, e448] at hcap
  have hl0 : (m1.getMem (top + 18446744073709551280#64)).toNat ≠ 0 := fun h =>
    hc_1 (BitVec.eq_of_toNat_eq (by simpa using h))
  have hp4 : pos + 4 < words.length := by have := hDig.len_toNat; omega
  have hw4 : m1.getMem (m1.getMem (top + 18446744073709551272#64)) = words[pos + 4] := by
    simpa using hDig.getMem (k := 0) hkept1 (by omega)
  have hD2 := hDig.read_streamCount hp4
  rw [← hw4] at hD2
  refine g64 _ _ ⟨M, ⟨⟨rfl, hM2, hRB1.of_eq (by rw [e1]; exact k272) (by rw [e2]; exact k280), hBc, hG2,
    fun b h1 h2 => ?_, hnx⟩, k272.symm, k280.symm, hc_1, hB⟩, bc, _, ⟨hBF, ?_⟩, ⟨_, hD2⟩, hcap⟩
  · rw [rd2 b (by omega) (.inl (by omega)), rd1 b (by omega) (.inr (.inl ⟨by omega, by omega⟩))]
  · exact digestAt_keep hDA (by omega) fun b h1 h2 => rd2 b (by omega) (.inl (by omega))

/-- **`S28W`**: from `I28W`, `Bytecode::new`'s error returns `1`, not accepted; otherwise the bytecode moved,
    `Input::digest`, the stream's buffer, then `I64W`; or the abort. -/
theorem s28W (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needD needA needE : Nat} (hnD : 416 + needD ≤ need) (hnA : 416 + needA ≤ need)
    (hnE : 416 + needE ≤ need)
    (hdig : HoldsT env p L.digest.idx needD (fun regs m => DigestPreT env regs m ∧ ReaderB env (regs .x11) m)
      (Runtime.InputDigestB.PostW env) DigestOut Runtime.InputDigestB.DigestStop)
    (hta : TryAllocRv64SpecT env p L.tryAllocateInInVerifierRv64.idx needA)
    (hhalt : Aborts env p L.halt.idx 0) (herr : Aborts env p L.handleError.idx needE) (words : List Word) :
    S28W env words p i need := by
  intro Q ret top rest regs m hstop hstk hal hW h2 hC houts
  refine s28aW p i L hp (by omega) words hstop hstk hal hW h2 hC fun o ho => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with rfl | rfl
  · exact s28bW p i L hp hL hnD hnA hnE hdig hta hhalt herr words hstop hstk hal hW h2 hC fun o' ho' => by
      simp only [List.mem_singleton] at ho'
      subst ho'
      exact houts _ (by simp)
  · exact houts _ (by simp)

end Rv64mc.Proof.MainW

/-- info: 'Rv64mc.Proof.MainW.s28W' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.MainW.s28W
