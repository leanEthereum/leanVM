/-
  Rv64mc.Proof.MainWR.S28B

  `main`'s combined part `S28WR` (labels 28 to 64): `s28aWR` to label 47, then (`s28bWR`) `MainB.s28bB`'s run, with
  `Input::digest` called by `MainB.DigW` (whose postcondition `PostW` is `MainW.s28bW`'s too, `DigQ.w`) and the
  stream's `try_allocate_in` by `MainB.TaW`, the `halt` and the `Err` branch refuted; the end cut closing the `MainW`
  half as `MainW.s28bW` does (the public input's bytes, the stream's count) and the `MainB` half as `MainB.s28bB` does
  (the budget).

  ## Main results

  * `DigQ.w`, `s28bWR`, `s28WR`
-/

import Rv64mc.Proof.MainWR.S28A
import Rv64mc.Proof.MainW.S28B
import Rv64mc.Proof.MainB.S28B

namespace Rv64mc.Proof.MainWR

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.MainDecode
open Rv64mc.Proof.Runtime.InputDigestT (ReaderB)
open Rv64mc.Proof.WalkT (Inv Goes offs slots)
open Rv64mc.Proof.MainT (Mem sp Grow I47 X254 MBuf dig_ret ta_ret mbuf_of_taQ)
open Rv64mc.Proof.MainB (DecodeAt MPartB I47B I64B DigW TaW input_kept s28_pub4 s28_dig s28_count s28_bud s28_fit
  owe Tb)
open Rv64mc.Proof.MainW (I47W I64W X254W DigQW s28_digW digestAt_of_words digestAt_keep ta_cap)
open Rv64mc.Gen.Main (Link tmpl)

variable {env : Env}

/-- `Input::digest`'s no-abort postcondition is `MainW`'s. -/
theorem DigQ.w {regs r' : Reg → Word} {m m' : MachineState} (h : MainB.S28.DigQ env regs m r' m') :
    DigQW env regs m r' m' := by
  unfold MainB.S28.DigQ at h; unfold DigQW; exact h

/-- **`S28WR` from label 47**: `Input::digest`, the stream's count, its buffer, then `I64WR`; no abort. -/
theorem s28bWR (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needD needA : Nat} (hnD : 416 + needD ≤ need) (hnA : 416 + needA ≤ need)
    (hdig : DigW env p L.digest.idx needD) (hta : TaW env p L.tryAllocateInInVerifierRv64.idx needA)
    (words : List Word) : MPartB env words p i need 94 (I47WR words) [(128, I64WR words)] := by
  intro Q ret top rest regs m hstk hal hW h2 hC houts R M hI
  have g64 : Goes env p i Q ret top rest regs m 128 (I64WR words) := houts (128, I64WR words) (by simp)
  have hlim : env.stackLimit.toNat + 416 ≤ top.toNat := by omega
  have hdig' := MainB.S28.digW hdig
  have hta' := MainB.S28.taW hta
  obtain ⟨hpre, hwl, hd, hend⟩ := hC
  obtain ⟨⟨⟨hR, hM, hRB, hBc, hnx⟩, bc, hBF, pos, hD⟩, ⟨-, hbw, bc', pos', hD', hbud⟩⟩ := hI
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
  have h4' := s28_pub4 hD' hd
  rv_introT hR'
  rv_symT hp stop [102] with [hL, hlim] using [hdig']
  · exact MainB.S28.digP_at rfl rfl rfl hlim htop hal hend hRB h4'
  obtain ⟨hM1, hG1, rd1, hnx1⟩ := dig_ret hM hlim htop hal hret1_14 hret1_15 hret1_17 rfl rfl (Grow.refl M)
  have e1 : inputPtrAt (top + 18446744073709551272#64) = top + 18446744073709551272#64 := by simp [inputPtrAt]
  have e2 : inputLenAt (top + 18446744073709551272#64) = top + 18446744073709551280#64 := by
    simp only [inputLenAt, Layouts.Input.f0, Layouts.SliceE.len]; rw [BitVec.add_assoc]; rfl
  -- the `MainW` half: the public input's bytes and the decoder
  obtain ⟨hRB1, h4, hby, hq1, hl1⟩ := MainW.DigQW.parts (DigQ.w hret1_16) (a := top + 18446744073709551352#64)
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
  -- the `MainB` half: the decoder and its budget
  obtain ⟨-, -, -, hn1⟩ := MainB.S28.DigQ.parts hret1_16
  obtain ⟨pi, hD1⟩ := s28_dig hD' h4'
  rw [← hq1, ← hl1] at hD1
  have hbud1 : (env.next m1).toNat + 64 * (words.length - (pos' + 4)) ≤ Tb + 0 := by
    have := hD'.2.2.1; have := hD1.2.2.1; have : owe (.pub bc') = 0 := rfl; omega
  have hkept1 := input_kept hpre hM1
  have hq := hRB1.2
  rw [e1] at hq
  obtain ⟨hq0, hq8, hql⟩ := hq
  have hst1 : env.Static m1 := hret1_15
  have hW1 : Windows env (top + 18446744073709551200#64) m1 := (hW.after hM1.2.1 hM1.1.1).callee (by omega)
  clear hret1_14 hret1_16 hW' hst hdig' hq1 hl1 hD hD' hbud hby hkept
  rename' m1 => M1
  rv_symT hp stop [128, 554, 558] with [hL, hlim] using [hta']
  · exact absurd (hD1.abort (by rw [hD1.len_eq_zero.1 hc]; rfl)) hd
  · obtain ⟨-, hc16, -⟩ := s28_count hD1 hkept1 hd hwl hc
    have hE : env.heapEnd.toNat = 0x78000000 := by rw [hend]; rfl
    exact MainB.S28.taP_at rfl rfl rfl rfl hc16 (by rw [hE]; exact s28_fit hbud1 hc16) hlim htop hal
  · exact absurd (MainB.S28.TaQ.parts hret1_16).2.1 hc
  obtain ⟨hD2', -, -⟩ := s28_count hD1 hkept1 hd hwl hc_1
  obtain ⟨hTQ, -, hnb⟩ := MainB.S28.TaQ.parts hret1_16
  obtain ⟨hM2, hG2, rd2, -⟩ := ta_ret hM1 hlim htop hret1_14 hret1_15 hret1_17 rfl hG1
  have e272 : (top + 18446744073709551272#64).toNat = top.toNat - 344 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have e280 : (top + 18446744073709551280#64).toNat = top.toNat - 336 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have e288 : (top + 18446744073709551288#64).toNat = top.toNat - 328 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have k272 : m1.getMem (top + 18446744073709551272#64) = M1.getMem (top + 18446744073709551272#64) :=
    rd2 _ (by omega) (.inl (by omega))
  have k280 : m1.getMem (top + 18446744073709551280#64) = M1.getMem (top + 18446744073709551280#64) :=
    rd2 _ (by omega) (.inl (by omega))
  have e448 : top + 18446744073709551432#64 + 16#64 = top + 18446744073709551448#64 := by
    rw [BitVec.add_assoc]; rfl
  have e440 : top + 18446744073709551432#64 + 8#64 = top + 18446744073709551440#64 := by
    rw [BitVec.add_assoc]; rfl
  have hB : MBuf env M m1 (m1.getMem (top + 18446744073709551448#64))
      (16 * (M1.getMem (M1.getMem (top + 18446744073709551272#64))).toNat) := by
    have := mbuf_of_taQ (M0 := M) (a := top + 18446744073709551432#64) (s := 16) hTQ rfl rfl hc hG1.1
    rw [e448] at this; exact this
  have hcap := ta_cap (a := top + 18446744073709551432#64) hTQ rfl rfl rfl hc
    (by have := hG2.1; omega)
  rw [e440, e448] at hcap
  have hl0 : (M1.getMem (top + 18446744073709551280#64)).toNat ≠ 0 := fun h =>
    hc_1 (BitVec.eq_of_toNat_eq (by simpa using h))
  have hp4 : pos + 4 < words.length := by have := hDig.len_toNat; omega
  have hw4 : M1.getMem (M1.getMem (top + 18446744073709551272#64)) = words[pos + 4] := by
    simpa using hDig.getMem (k := 0) hkept1 (by omega)
  have hD2 := hDig.read_streamCount hp4
  rw [← hw4] at hD2
  have hp5 := hD2'.2.2.1
  refine g64 _ _ ⟨⟨M, ⟨⟨rfl, hM2, hRB1.of_eq (by rw [e1]; exact k272) (by rw [e2]; exact k280), hBc, hG2,
    fun b h1 h2 => ?_, hnx⟩, k272.symm, k280.symm, hc_1, hB⟩, bc, _, ⟨hBF, ?_⟩, ⟨_, hD2⟩, hcap⟩,
    ⟨M, ⟨⟨rfl, hM2, hRB1.of_eq (by rw [e1]; exact k272) (by rw [e2]; exact k280), hBc, hG2,
    fun b h1 h2 => ?_, hnx⟩, k272.symm, k280.symm, hc_1, hB⟩, hbw, bc', pi, pos' + 4 + 1, hD2',
    s28_bud hbud1 hnb hp5⟩⟩
  · rw [rd2 b (by omega) (.inl (by omega)), rd1 b (by omega) (.inr (.inl ⟨by omega, by omega⟩))]
  · exact digestAt_keep hDA (by omega) fun b h1 h2 => rd2 b (by omega) (.inl (by omega))
  · rw [rd2 b (by omega) (.inl (by omega)), rd1 b (by omega) (.inr (.inl ⟨by omega, by omega⟩))]

/-- **`S28WR`**: from `I28WR`, `Bytecode::new`'s error returns `1`, not accepted; otherwise the bytecode moved,
    `Input::digest`, the stream's buffer, then `I64WR`; no abort. -/
theorem s28WR (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needD needA : Nat} (hnD : 416 + needD ≤ need) (hnA : 416 + needA ≤ need)
    (hdig : DigW env p L.digest.idx needD) (hta : TaW env p L.tryAllocateInInVerifierRv64.idx needA)
    (words : List Word) : S28WR env words p i need := by
  intro Q ret top rest regs m hstk hal hW h2 hC houts
  refine s28aWR p i L hp (by omega) words hstk hal hW h2 hC fun o ho => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with rfl | rfl
  · exact s28bWR p i L hp hL hnD hnA hdig hta words hstk hal hW h2 hC fun o' ho' => by
      simp only [List.mem_singleton] at ho'
      subst ho'
      exact houts _ (by simp)
  · exact houts _ (by simp)

end Rv64mc.Proof.MainWR

/-- info: 'Rv64mc.Proof.MainWR.s28WR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.MainWR.s28WR
