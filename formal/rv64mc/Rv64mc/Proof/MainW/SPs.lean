/-
  Rv64mc.Proof.MainW.SPs

  `main`'s part `SPsW` (labels 154 to 167), functionally: `MainT.sPs`'s run, path `i`'s header stored at `a = Q + 56 i`
  (seven stores: the leaf's capacity `s7`, pointer `s5` and length `s6`, the siblings' capacity `s9`, pointer `s11`
  and count `s3`, the index `s2`), then `IPaW k (i + 1)` or, the last path stored, `IPeW k`. The new path is
  `PathAt`, `LeafAl` and `PathLo` at `loQ` (`newPath`): its buffers were allocated after `Mp`, whose `NEXT` is at or
  above `Q + 56 n` (`Ph`), so the header stores keep them (`WBufW.keep`, `DBufW.keep`). The paths `< i` are kept from
  `Mp` to the memory before the stores (`PaW.grow`), then across the stores, which lie below `loQ` and past their
  headers (`PaW.keep`). The new snapshot `Mp` is the memory after the stores, as in `MainT.ips_next'`.

  ## Main results

  * `st7_all`, `newPath`, `ipsW_next'`, `sPsW`
-/

import Rv64mc.Proof.MainW.SPaBase
import Rv64mc.Proof.MainW.Content
import Rv64mc.Proof.MainT.SPs

namespace Rv64mc.Proof.MainW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.MainDecode Rv64mc.Spec.Transcript
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile
open Rv64mc.Proof.MainB (DecodeAt)
open Rv64mc.Proof.Transcript.MerkleT (PathT SliceKT)
open Rv64mc.Proof.WalkT (Inv Goes offs slots)
open Rv64mc.Proof.MainT (Mem sp Fr PL Ph PA MBuf Grow DoneP MCtx Fr.keepS PL.keepS Grow.ofKeepS addr56 st7 MemOk.st7
  st7_next st7_keep)
open Rv64mc.Gen.Main (Link tmpl)

variable {env : Env}

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- The seven words a path's header writes. -/
theorem st7_all {M : MachineState} {a v0 v1 v2 v3 v4 v5 v6 : Word} (ha : a.toNat + 56 < 2 ^ 64) :
    (st7 M a v0 v1 v2 v3 v4 v5 v6).getMem a = v0 ∧ (st7 M a v0 v1 v2 v3 v4 v5 v6).getMem (a + 8#64) = v1 ∧
      (st7 M a v0 v1 v2 v3 v4 v5 v6).getMem (a + 16#64) = v2 ∧
      (st7 M a v0 v1 v2 v3 v4 v5 v6).getMem (a + 24#64) = v3 ∧
      (st7 M a v0 v1 v2 v3 v4 v5 v6).getMem (a + 32#64) = v4 ∧
      (st7 M a v0 v1 v2 v3 v4 v5 v6).getMem (a + 40#64) = v5 ∧
      (st7 M a v0 v1 v2 v3 v4 v5 v6).getMem (a + 48#64) = v6 := by
  have t : ∀ c : Nat, c < 56 → (a + BitVec.ofNat 64 c).toNat = a.toNat + c := fun c hc => toNat_add_ofNat (by omega)
  have n : ∀ c d : Nat, c < 56 → d < 56 → c ≠ d → a + BitVec.ofNat 64 c ≠ a + BitVec.ofNat 64 d :=
    fun c d hc hd h => Tactic.ne_of_toNat (by rw [t c hc, t d hd]; omega)
  have n0 : ∀ d : Nat, 0 < d → d < 56 → a ≠ a + BitVec.ofNat 64 d :=
    fun d h1 hd => Tactic.ne_of_toNat (by rw [t d hd]; omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, MachineState.getMem_setMem_eq⟩
  · rw [MachineState.getMem_setMem_ne (n0 48 (by omega) (by omega)),
      MachineState.getMem_setMem_ne (n0 40 (by omega) (by omega)),
      MachineState.getMem_setMem_ne (n0 32 (by omega) (by omega)),
      MachineState.getMem_setMem_ne (n0 24 (by omega) (by omega)),
      MachineState.getMem_setMem_ne (n0 16 (by omega) (by omega)),
      MachineState.getMem_setMem_ne (n0 8 (by omega) (by omega))]
    exact MachineState.getMem_setMem_eq
  · rw [MachineState.getMem_setMem_ne (n 8 48 (by omega) (by omega) (by omega)),
      MachineState.getMem_setMem_ne (n 8 40 (by omega) (by omega) (by omega)),
      MachineState.getMem_setMem_ne (n 8 32 (by omega) (by omega) (by omega)),
      MachineState.getMem_setMem_ne (n 8 24 (by omega) (by omega) (by omega)),
      MachineState.getMem_setMem_ne (n 8 16 (by omega) (by omega) (by omega))]
    exact MachineState.getMem_setMem_eq
  · rw [MachineState.getMem_setMem_ne (n 16 48 (by omega) (by omega) (by omega)),
      MachineState.getMem_setMem_ne (n 16 40 (by omega) (by omega) (by omega)),
      MachineState.getMem_setMem_ne (n 16 32 (by omega) (by omega) (by omega)),
      MachineState.getMem_setMem_ne (n 16 24 (by omega) (by omega) (by omega))]
    exact MachineState.getMem_setMem_eq
  · rw [MachineState.getMem_setMem_ne (n 24 48 (by omega) (by omega) (by omega)),
      MachineState.getMem_setMem_ne (n 24 40 (by omega) (by omega) (by omega)),
      MachineState.getMem_setMem_ne (n 24 32 (by omega) (by omega) (by omega))]
    exact MachineState.getMem_setMem_eq
  · rw [MachineState.getMem_setMem_ne (n 32 48 (by omega) (by omega) (by omega)),
      MachineState.getMem_setMem_ne (n 32 40 (by omega) (by omega) (by omega))]
    exact MachineState.getMem_setMem_eq
  · rw [MachineState.getMem_setMem_ne (n 40 48 (by omega) (by omega) (by omega))]
    exact MachineState.getMem_setMem_eq

/-- **The new path at `a`**: its header's seven words, its leaf's and siblings' buffers kept from `M`, allocated at or
    above `lo`, 8-aligned unless empty. -/
theorem newPath {M X : MachineState} {a : Word} {lo : Nat} {o : Opening} {c5 p5 l5 c9 p9 l9 ix : Word}
    (hW : WBufW env M p5 c5 l5 (o.leaf.map BF64.toBitVec)) (hD : DBufW env M p9 c9 l9 o.path)
    (h1 : 8 * l5.toNat = 0 ∨ (lo ≤ p5.toNat ∧ p5.toNat % 8 = 0))
    (h2 : 32 * l9.toNat = 0 ∨ (lo ≤ p9.toNat ∧ p9.toNat % 8 = 0))
    (hk5 : Keeps M X p5 (8 * l5.toNat)) (hk9 : Keeps M X p9 (32 * l9.toNat))
    (hn : (env.next M).toNat ≤ (env.next X).toNat)
    (r0 : X.getMem a = c5) (r8 : X.getMem (a + 8#64) = p5) (r16 : X.getMem (a + 16#64) = l5)
    (r24 : X.getMem (a + 24#64) = c9) (r32 : X.getMem (a + 32#64) = p9) (r40 : X.getMem (a + 40#64) = l9)
    (r48 : X.getMem (a + 48#64) = ix) (hix : ix = BitVec.ofNat 64 o.leafIndex) :
    PathAt env X a o ∧ LeafAl X a o ∧ PathLo X a lo o := by
  obtain ⟨hw1, hw2, hw3, hw4, hw5, hw6⟩ := hW.keep hk5 hn
  obtain ⟨hd1, hd2, hd3, hd4, hd5⟩ := hD.keep (h2.imp (by omega) fun h => h.2) hk9 hn
  have e : ∀ c d : Nat, a + BitVec.ofNat 64 c + BitVec.ofNat 64 d = a + BitVec.ofNat 64 (c + d) := fun c d => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have A0 : a + BitVec.ofNat 64 0 = a := by simp
  have vp0 : vecPtr X (a + BitVec.ofNat 64 Layouts.MerklePath.leaf) = p5 := by
    unfold vecPtr; rw [e, show Layouts.MerklePath.leaf + Layouts.Vec.ptr = 8 from rfl]; exact r8
  have vp24 : vecPtr X (a + BitVec.ofNat 64 Layouts.MerklePath.siblings) = p9 := by
    unfold vecPtr; rw [e, show Layouts.MerklePath.siblings + Layouts.Vec.ptr = 32 from rfl]; exact r32
  have hl5 : o.leaf.length = l5.toNat := by simpa using hw2
  have hl9 : o.path.length = l9.toNat := by simpa using hd2
  refine ⟨⟨⟨p5, c5.toNat, ⟨vp0, ?_, ?_, ?_, hw4, hw1⟩, ?_⟩, ⟨p9, c9.toNat, ⟨vp24, ?_, ?_, ?_, hd4, hd1⟩, ?_⟩, ?_⟩,
    ?_, ?_⟩
  · unfold vecCap; rw [e, show Layouts.MerklePath.leaf + Layouts.Vec.cap = 0 from rfl, A0, r0]
    exact BitVec.eq_of_toNat_eq (by simp)
  · unfold vecLen; rw [e, show Layouts.MerklePath.leaf + Layouts.Vec.len = 16 from rfl, r16]
    show l5 = BitVec.ofNat 64 (o.leaf.map BF64.toBitVec).length
    rw [hw2]; exact BitVec.eq_of_toNat_eq (by simp)
  · show (o.leaf.map BF64.toBitVec).length ≤ c5.toNat
    rw [hw2]; exact hw3
  · show env.Live X p5 (8 * (o.leaf.map BF64.toBitVec).length)
    rw [hw2]; exact hw5
  · unfold vecCap; rw [e, show Layouts.MerklePath.siblings + Layouts.Vec.cap = 24 from rfl, r24]
    exact BitVec.eq_of_toNat_eq (by simp)
  · unfold vecLen; rw [e, show Layouts.MerklePath.siblings + Layouts.Vec.len = 40 from rfl, r40]
    show l9 = BitVec.ofNat 64 (o.path.map Model.digestBits).length
    rw [List.length_map, hd2]; exact BitVec.eq_of_toNat_eq (by simp)
  · show (o.path.map Model.digestBits).length ≤ c9.toNat
    rw [List.length_map, hd2]; exact hd3
  · show env.Live X p9 (32 * (o.path.map Model.digestBits).length)
    rw [List.length_map, hd2]; exact hd5
  · show X.getMem (a + BitVec.ofNat 64 48) = BitVec.ofNat 64 o.leafIndex
    rw [← hix]; exact r48
  · unfold LeafAl
    rw [vp0]
    rcases hw6 with h | h
    · left
      show o.leaf.map BF64.toBitVec = []
      exact List.eq_nil_of_length_eq_zero (by rw [hw2]; exact h)
    · exact .inr h
  · unfold PathLo; rw [vp0, vp24]
    exact ⟨h1.imp (fun h => List.eq_nil_of_length_eq_zero (by omega)) id,
      h2.imp (fun h => List.eq_nil_of_length_eq_zero (by omega)) id⟩

/-- **After path `i`'s header**, as `MainT.ips_next'` with the snapshots named, for any memory `X` that keeps `NEXT`
    and every word apart from the header's `56` bytes at `a`, holds the saved slots and reads the header's seven
    words: `IPaW k (i + 1)` or, the last path stored, `IPeW k`, the new path's header at `a`. -/
theorem ipsW_next' {words : List Word} {k i : Nat} {ret top a : Word} {regs R R' : Reg → Word}
    {m M X : MachineState} (hI : IPsW words k i env ret top regs m R M)
    (hlim : env.stackLimit.toNat + 416 ≤ top.toNat) (hW : Windows env top m) (hal : top.toNat % 16 = 0)
    (hC : MCtxW env words regs m) (h2 : R' .x2 = sp top) (h8 : R' .x8 = R .x8) (h9 : R' .x9 = R .x9 + 1#64)
    (h20 : R' .x20 = R .x20) (hae : a = R .x8 + (R .x9 <<< 6 - R .x9 <<< 3))
    (hM : (env.next m).toNat ≤ a.toNat → a.toNat + 56 ≤ (env.next M).toNat → Mem env ret top regs m X)
    (hn : a.toNat + 56 ≤ env.heapEnd.toNat → env.next X = env.next M)
    (hk : a.toNat + 56 < 2 ^ 64 → ∀ b : Word, b.toNat < a.toNat ∨ a.toNat + 56 ≤ b.toNat →
      X.getMem b = M.getMem b)
    (hr : a.toNat + 56 < 2 ^ 64 → X.getMem a = R .x23 ∧ X.getMem (a + 8#64) = R .x21 ∧
      X.getMem (a + 16#64) = R .x22 ∧ X.getMem (a + 24#64) = R .x25 ∧ X.getMem (a + 32#64) = R .x27 ∧
      X.getMem (a + 40#64) = R .x19 ∧ X.getMem (a + 48#64) = R .x18) :
    (R .x9 + 1#64 = R .x20 → IPeW words k env ret top regs m R' X) ∧
      (R .x9 + 1#64 ≠ R .x20 → IPaW words k (i + 1) env ret top regs m R' X) := by
  obtain ⟨M0, Mh, Mp, ⟨hF, ⟨hPL, hk', hkph, hi, hin, hD, hGh, hN0h, hPh, hDP, hGp, hQ⟩, hb1, hb2⟩, q, o, hHd, hDW,
    hph, hpa, hacc, hSt, hPhW, hO, hQW, ⟨ps, hps, hpsl, hPa⟩, h18, hWB, hDB⟩ := hI
  have hnm : (env.next m).toNat = 0x20000000 := by rw [hC.1.2.2.2]; rfl
  have hheap : env.heapEnd.toNat = 0x78000000 := by rw [hC.2]; rfl
  have hlay := env.layout
  have htop := hW.top_le
  have hMem := hF.2.1
  have hN0 := hF.2.2.2.2.2.2
  have hnM : (env.next M).toNat ≤ env.heapEnd.toNat := hMem.1.2.1
  obtain ⟨hQ1, hQ2, hQ3⟩ := hQ.resolve_left (by omega)
  have hGpn := hGp.1
  have ea : a.toNat = (R .x8).toNat + 56 * i := by rw [hae]; exact addr56 hi (by omega)
  have hnX := hn (by omega)
  have hkp := hk (by omega)
  obtain ⟨r0, r8, r16, r24, r32, r40, r48⟩ := hr (by omega)
  have hks : ∀ b : Word, env.stackLimit.toNat ≤ b.toNat → X.getMem b = M.getMem b := fun b hb =>
    hkp b (.inr (by omega))
  have hF' : Fr env ret top regs m M0 R' X :=
    hF.keepS h2 (hM (by omega) (by omega)) (by rw [hnX]) (by omega) fun b hb => hkp b (by omega)
  have hPL' : PL env top M0 X := hPL.keepS (by rw [hnX]) (by omega) fun b h1 _ => hks b (by omega)
  have g240 : X.getMem (top + 18446744073709551240#64) = M.getMem (top + 18446744073709551240#64) := hks _ (by tn)
  have g248 : X.getMem (top + 18446744073709551248#64) = M.getMem (top + 18446744073709551248#64) := hks _ (by tn)
  have g264 : X.getMem (top + 18446744073709551264#64) = M.getMem (top + 18446744073709551264#64) := hks _ (by tn)
  have g272 : X.getMem (top + 18446744073709551272#64) = M.getMem (top + 18446744073709551272#64) := hks _ (by tn)
  have g280 : X.getMem (top + 18446744073709551280#64) = M.getMem (top + 18446744073709551280#64) := hks _ (by tn)
  have hGh' : Grow env Mh X := hGh.ofKeepS (by rw [hnX]) fun b hb => hkp b (.inl (by omega))
  have hnew : PathT env X a := by
    have e88 : a + 8#64 + 8#64 = a + 16#64 := by rw [BitVec.add_assoc]; rfl
    unfold PathT SliceKT Env.Live
    rw [e88, r8, r16, r32, r40, hnX]
    refine ⟨?_, ?_⟩
    · rcases hb1 with h0 | ⟨h1, h2, h3⟩
      · exact .inl (by omega)
      · exact .inr ⟨h2, .inl ⟨by omega, by omega⟩, h3⟩
    · rcases hb2 with h0 | ⟨h1, h2, -⟩
      · exact .inl (by omega)
      · exact .inr ⟨h2, .inl ⟨by omega, by omega⟩⟩
  have hDP' : DoneP env X (R .x8) (i + 1) := by
    intro j hj
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
    · have hP := hDP.grow (n := (R .x20).toNat) (by omega) hQ2 hGp j hj
      have e1 : (R .x8 + BitVec.ofNat 64 (56 * j)).toNat = (R .x8).toNat + 56 * j := toNat_add_ofNat (by omega)
      refine hP.keep (fun c hc => hkp _ (.inl ?_)) (by rw [hnX])
      rw [toNat_add_ofNat (by omega), e1]; omega
    · have eQ : R .x8 + BitVec.ofNat 64 (56 * j) = a :=
        BitVec.eq_of_toNat_eq (by rw [toNat_add_ofNat (by omega), ea])
      rw [eQ]; exact hnew
  have hi1 : (R .x9 + 1#64).toNat = i + 1 := by rw [BitVec.toNat_add, hi]; simp only [BitVec.toNat_ofNat]; omega
  have hPh' : Ph env M0 Mh X X (X.getMem (top + 18446744073709551248#64)) (R' .x8)
      (X.getMem (top + 18446744073709551240#64)).toNat k (R' .x20).toNat (i + 1) := by
    rw [g240, g248, h8, h20]
    exact ⟨hD, hGh', hN0h, hPh, hDP', Grow.refl X, .inr ⟨hQ1, by rw [hnX]; omega, hQ3⟩⟩
  -- the content
  have hK : FwK top M X := fun b hb => hks b (by omega)
  obtain ⟨hHd', hph', hacc', hSt', hPhW', hO', hQW'⟩ :=
    (show PC env top R M0 Mh M q k from ⟨hHd, hph, hacc, hSt, hPhW, hO, hQW⟩).fwk (R' := R') hK (by rw [hnX])
      (by omega) (by omega) h8 h20
  have hDW' : DW words (.path q) (X.getMem (top + 18446744073709551272#64))
      (X.getMem (top + 18446744073709551280#64)) := by rw [g272, g280]; exact hDW
  have hKA : KeepAbove env (loQ R) M X := ⟨by rw [hnX], fun b hb1 _ => by
    simp only [loQ] at hb1
    exact hkp b (.inr (by omega))⟩
  have hold : PaW env X (R .x8) (loQ R) ps :=
    (hPa.grow (by rw [hpsl]; omega) hGp).keep hKA
      (fun b hb => hkp b (.inl (by unfold InRange at hb; rw [hpsl] at hb; omega))) (by rw [hpsl]; omega)
  have hnp := newPath (X := X) (a := a) (lo := (R .x8).toNat + 56 * (R .x20).toNat) hWB hDB
    (hb1.imp id fun h => ⟨by omega, h.2.2⟩) (hb2.imp id fun h => ⟨by omega, h.2.2⟩)
    (fun b hb => hkp b (.inr (by unfold InRange at hb; rcases hb1 with h | h <;> omega)))
    (fun b hb => hkp b (.inr (by unfold InRange at hb; rcases hb2 with h | h <;> omega))) (by rw [hnX])
    r0 r8 r16 r24 r32 r40 r48 h18
  have eQ : R .x8 + BitVec.ofNat 64 (56 * ps.length) = a :=
    BitVec.eq_of_toNat_eq (by rw [toNat_add_ofNat (by omega), ea, hpsl])
  have hPaN : PaW env X (R .x8) (loQ R) (ps ++ [o]) := by
    intro j hj
    simp only [List.length_append, List.length_singleton] at hj
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
    · rw [List.getElem_append_left hj]; exact hold j hj
    · have e' : (ps ++ [o])[ps.length]'(by simp) = o := by simp
      rw [e', eQ]; exact hnp
  have eL : loQ R' = loQ R := by simp only [loQ, h8, h20]
  have hPaN' : PaW env X (R' .x8) (loQ R') q.pacc := by rw [hps, h8, eL]; exact hPaN
  have hpl : q.pacc.length = i + 1 := by rw [hps]; simp [hpsl]
  refine ⟨fun hc => ⟨M0, Mh, X, ⟨hF', hPL', by rw [g264]; exact hk', by rw [g240]; exact hkph, ?_⟩, q, hHd', hDW',
    hph', ?_, hacc', ?_, hSt', hPhW', hO', hPaN', hQW'⟩,
    fun hc => ⟨M0, Mh, X, ⟨hF', hPL', by rw [g264]; exact hk', by rw [g240]; exact hkph, by rw [h9, hi1], ?_, hPh'⟩,
      q, hHd', hDW', hph', by rw [h20]; omega, hacc', hpl, hSt', hPhW', hO', hPaN', hQW'⟩⟩
  · have e : i + 1 = (R' .x20).toNat := by rw [h20, ← hc, hi1]
    rw [← e] at hPh' ⊢; exact hPh'
  · have e : i + 1 = (R .x20).toNat := by rw [← hc, hi1]
    omega
  · rw [hpl, h20, ← hc, hi1]
  · have hne : (R .x9 + 1#64).toNat ≠ (R .x20).toNat := fun h => hc (BitVec.eq_of_toNat_eq h)
    rw [h20]; omega

/-- **After path `i`'s header**, the memory the template's seven stores give. -/
theorem ipsW_next {words : List Word} {k i : Nat} {ret top : Word} {regs R R' : Reg → Word} {m M : MachineState}
    (hI : IPsW words k i env ret top regs m R M) (hlim : env.stackLimit.toNat + 416 ≤ top.toNat)
    (hW : Windows env top m) (hal : top.toNat % 16 = 0) (hC : MCtxW env words regs m) (h2 : R' .x2 = sp top)
    (h8 : R' .x8 = R .x8) (h9 : R' .x9 = R .x9 + 1#64) (h20 : R' .x20 = R .x20) :
    (R .x9 + 1#64 = R .x20 → IPeW words k env ret top regs m R'
        (st7 M (R .x8 + (R .x9 <<< 6 - R .x9 <<< 3)) (R .x23) (R .x21) (R .x22) (R .x25) (R .x27) (R .x19)
          (R .x18))) ∧
      (R .x9 + 1#64 ≠ R .x20 → IPaW words k (i + 1) env ret top regs m R'
        (st7 M (R .x8 + (R .x9 <<< 6 - R .x9 <<< 3)) (R .x23) (R .x21) (R .x22) (R .x25) (R .x27) (R .x19) (R .x18))) :=
  have hMem : Mem env ret top regs m M := by obtain ⟨_, _, _, ⟨hF, _⟩, _⟩ := hI; exact hF.2.1
  ipsW_next' hI hlim hW hal hC h2 h8 h9 h20 rfl (fun h1 h2 => MemOk.st7 hMem slots (by omega) h1 h2)
    (fun h => st7_next h) (fun h b hb => st7_keep h hb) (fun h => st7_all h)

/-- **`SPsW`**: path `i`'s header stored, then `IPaW k (i + 1)` or `IPeW k`. -/
theorem sPsW (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) {need : Nat}
    (hn : 416 ≤ need) (words : List Word) : SPsW env words p i need := by
  intro k i' Q ret top rest regs m hstop hstk hal hW h2 hC houts R M hI
  have gA : Goes env p i Q ret top rest regs m 336 (IPaW words k (i' + 1)) :=
    houts (336, IPaW words k (i' + 1)) (by simp)
  have gE : Goes env p i Q ret top rest regs m 234 (IPeW words k) := houts (234, IPeW words k) (by simp)
  clear houts
  have hlim : env.stackLimit.toNat + 416 ≤ top.toNat := by omega
  obtain ⟨M0, Mh, Mp, ⟨hF, ⟨-, -, -, hi, hin, -, -, hN0h, -, -, hGp, hQ⟩, -, -⟩, -⟩ := id hI
  have hR : R .x2 = top + 18446744073709551200#64 := hF.1
  have hcode : M.code = m.code := hF.2.1.2.1
  have hnM : (env.next M).toNat ≤ env.heapEnd.toNat := hF.2.1.1.2.1
  have hN0 := hF.2.2.2.2.2.2
  have hheap : env.heapEnd.toNat = 0x78000000 := by rw [hC.2]; rfl
  obtain ⟨hq1, hq2, hq3⟩ := hQ.resolve_left (by omega)
  have hGpn := hGp.1
  have ea : (R .x8 + (R .x9 <<< 6 - R .x9 <<< 3)).toNat = (R .x8).toNat + 56 * i' := addr56 hi (by omega)
  have hq1' : 0x10000000 ≤ (R .x8).toNat := by omega
  have hq2' : (R .x8).toNat + 56 * i' + 56 ≤ 0x78000000 := by omega
  clear hF hGp hGpn hN0 hN0h hnM hheap hq1 hq2 hi hin
  rv_introT hR
  rv_symT hp stop [336, 234] with [hlim]
  all_goals
    obtain ⟨hE, hA⟩ := ipsW_next (R' := Tactic.rf (R .x0) (R .x1) (top + 18446744073709551200#64) (R .x3) (R .x4)
      (R .x5) (R .x6) (R .x7) (R .x8) (R .x9 + 1#64) (R .x9 + 1#64) (R .x8 + (R .x9 <<< 6 - R .x9 <<< 3)) (R .x12)
      (R .x13) (R .x14) (R .x15) (R .x16) (R .x17) (R .x18) (R .x19) (R .x20) (R .x21) (R .x22) (R .x23) (R .x24)
      (R .x25) (R .x26) (R .x27) (R .x28) (R .x29) (R .x30) (R .x31)) hI hlim hW hal hC
      (Tactic.rf_get_x2 ..) (Tactic.rf_get_x8 ..) (Tactic.rf_get_x9 ..) (Tactic.rf_get_x20 ..)
  · exact gE _ _ (hE hc)
  · exact gA _ _ (hA hc)

end Rv64mc.Proof.MainW

/-- info: 'Rv64mc.Proof.MainW.sPsW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.MainW.sPsW
