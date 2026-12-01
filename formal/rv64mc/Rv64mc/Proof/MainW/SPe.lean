/-
  Rv64mc.Proof.MainW.SPe

  `main`'s part `SPeW` (labels 117 to 131 or 237), functionally: `MainT.sPe`'s run with `MainB.sPeB`'s decoder and
  the content read. Phase `k`'s header (`Q`'s capacity from `sp + 0x38`, `Q`, `n`) is stored at `A = P + 24 k`, below
  every object the phases point to (`loP`) and below `Q`; so the three stores keep the phases `< k` (`PhW.keep`, after
  `PhW.grow` from `Mh`), the paths of phase `k` (`PaW.keep`, after `PaW.grow` from `Mp`), the stream (below `P`) and
  the public input. Phase `k` is then `PhaseAt`, `PhaseAl` and `PhaseLo` at `A` (`newPhase`). The decoder steps
  from `.path q` (no path left) to `.phase` with `q.pacc` appended (`step_path0`), and after the last phase to
  `.done`, reading no word.

  ## Main results

  * `SPeW.step_path0`, `SPeW.hdr3_keeps`, `SPeW.hdr3_keepAbove`, `SPeW.newPhase`, `SPeW.phW_snoc`, `SPeW.hdrW`,
    `SPeW.iphW`, `SPeW.i237W`, `sPeW`
-/

import Rv64mc.Proof.MainW.PhBase
import Rv64mc.Proof.MainT.SPe

namespace Rv64mc.Proof.MainW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.MainDecode Rv64mc.Spec.Transcript
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open Rv64mc.Proof.WalkT (Inv Goes offs slots)
open Rv64mc.Proof.MainT (Mem sp Fr PL MBuf Done DoneP Grow hdr3)
open Rv64mc.Proof.MainT.KPe (fr_heap_store pl_heap_store stack_ne done_succ)
open Rv64mc.Proof.MainB (DecodeAt)
open Rv64mc.Gen.Main (Link tmpl)

variable {env : Env}

namespace SPeW

/-- **The paths' loop ended**: with no paths left the decoder goes back to the phases' loop, reading no word. -/
theorem step_path0 {q : Loop} (h : q.paths = 0) (r : List Word) :
    MainDecode.step (.path q) r = .next (.phase q.head q.phases (q.acc ++ [q.pacc])) r := by
  cases q with
  | mk hd ph acc paths pacc => dsimp only at h; subst h; rfl

/-- **A step of the decoder that reads no word.** -/
theorem stay {words : List Word} {s s' : St} {pos : Nat} {ptr len : Word} (h : DecodeAt words s pos ptr len)
    (e : MainDecode.step s (words.drop pos) = .next s' (words.drop pos)) : DecodeAt words s' pos ptr len :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.next e⟩

/-- A header's three stores keep a footprint apart from them. -/
theorem hdr3_keeps {M : MachineState} {A c q n a : Word} {len : Nat} (hA : A.toNat + 24 < 2 ^ 64)
    (h : a.toNat + len ≤ A.toNat ∨ A.toNat + 24 ≤ a.toNat) : Keeps M (hdr3 M A c q n) a len := by
  have e8 : (A + 8#64).toNat = A.toNat + 8 := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have e16 : (A + 16#64).toNat = A.toNat + 16 := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  intro b hb
  unfold InRange at hb
  show (((M.setMem A c).setMem (A + 8#64) q).setMem (A + 16#64) n).getMem b = M.getMem b
  rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
    MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
    MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]

/-- A header's three stores below `lo` and `NEXT` keep every word in `[lo, NEXT)`. -/
theorem hdr3_keepAbove {M : MachineState} {A c q n : Word} {lo : Nat} (hlo : A.toNat + 24 ≤ lo)
    (hA : A.toNat + 24 ≤ (env.next M).toNat) (hnx : (env.next M).toNat ≤ env.heapEnd.toNat) :
    KeepAbove env lo M (hdr3 M A c q n) := by
  have hlay := env.layout
  have hB := (env.next M).isLt
  have e8 : (A + 8#64).toNat = A.toNat + 8 := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have e16 : (A + 16#64).toNat = A.toNat + 16 := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  show KeepAbove env lo M (((M.setMem A c).setMem (A + 8#64) q).setMem (A + 16#64) n)
  exact ((KeepAbove.refl.setMem (.inl (by omega)) (Tactic.ne_of_toNat (by omega))).setMem (.inl (by omega))
    (Tactic.ne_of_toNat (by omega))).setMem (.inl (by omega)) (Tactic.ne_of_toNat (by omega))

theorem hdr3_next {M : MachineState} {A c q n : Word} (hA : A.toNat + 24 ≤ (env.next M).toNat)
    (hnx : (env.next M).toNat ≤ env.heapEnd.toNat) : env.next (hdr3 M A c q n) = env.next M := by
  have hlay := env.layout
  have hB := (env.next M).isLt
  have e8 : (A + 8#64).toNat = A.toNat + 8 := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have e16 : (A + 16#64).toNat = A.toNat + 16 := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  show env.next (((M.setMem A c).setMem (A + 8#64) q).setMem (A + 16#64) n) = env.next M
  rw [Tactic.next_setMem (Tactic.ne_of_toNat (by omega)), Tactic.next_setMem (Tactic.ne_of_toNat (by omega)),
    Tactic.next_setMem (Tactic.ne_of_toNat (by omega))]

/-- The header's three words. -/
theorem hdr3_get {M : MachineState} {A c q n : Word} (hA : A.toNat + 24 < 2 ^ 64) :
    (hdr3 M A c q n).getMem A = c ∧ (hdr3 M A c q n).getMem (A + 8#64) = q ∧
      (hdr3 M A c q n).getMem (A + 16#64) = n := by
  have e8 : (A + 8#64).toNat = A.toNat + 8 := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have e16 : (A + 16#64).toNat = A.toNat + 16 := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  refine ⟨?_, ?_, ?_⟩ <;> show (((M.setMem A c).setMem (A + 8#64) q).setMem (A + 16#64) n).getMem _ = _
  · rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)), MachineState.getMem_setMem_eq]
  · rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)), MachineState.getMem_setMem_eq]
  · rw [MachineState.getMem_setMem_eq]

/-- **Phase `k` at `A`** once its header `(c, Q, n)` is stored: its `n` paths built at `Q` in `Mp` (`PaW`), `Q`
    at or above `lo`, above `A`'s header. -/
theorem newPhase {M Mp : MachineState} {A c Q n : Word} {lo : Nat} {ps : List Opening}
    (hPa : PaW env Mp Q (Q.toNat + 56 * n.toNat) ps) (hlen : ps.length = n.toNat) (hGp : Grow env Mp M)
    (hQ : n.toNat = 0 ∨ (lo ≤ Q.toNat ∧ Q.toNat + 56 * n.toNat ≤ (env.next Mp).toNat ∧ Q.toNat % 8 = 0))
    (hlo : A.toNat + 24 ≤ lo) (hAn : A.toNat + 24 ≤ (env.next M).toNat)
    (hnx : (env.next M).toNat ≤ env.heapEnd.toNat) (hc : n.toNat ≤ c.toNat) (hc63 : c.toNat < 2 ^ 63)
    (hl : env.Live M Q (56 * n.toNat)) :
    PhaseAt env (hdr3 M A c Q n) A ps ∧ PhaseAl (hdr3 M A c Q n) A ps ∧ PhaseLo (hdr3 M A c Q n) A lo ps := by
  have hB := (env.next M).isLt
  have hn' := hdr3_next (A := A) (c := c) (q := Q) (n := n) hAn hnx
  obtain ⟨g0, g8, g16⟩ := hdr3_get (M := M) (A := A) (c := c) (q := Q) (n := n) (by omega)
  have eP : vecPtr (hdr3 M A c Q n) A = Q := g8
  have eC : vecCap (hdr3 M A c Q n) A = BitVec.ofNat 64 c.toNat := by
    unfold vecCap
    rw [show A + BitVec.ofNat 64 Layouts.Vec.cap = A by simp [Layouts.Vec.cap], g0]
    exact (BitVec.eq_of_toNat_eq (by simp)).symm
  have eL : vecLen (hdr3 M A c Q n) A = BitVec.ofNat 64 ps.length := by
    unfold vecLen
    rw [show A + BitVec.ofNat 64 Layouts.Vec.len = A + 16#64 from rfl, g16, hlen]
    exact (BitVec.eq_of_toNat_eq (by simp)).symm
  have hlv : env.Live (hdr3 M A c Q n) Q (Layouts.MerklePath.byteSize * ps.length) := by
    unfold Env.Live at hl ⊢; rw [hn', hlen]; exact hl
  rcases hQ with h0 | ⟨hlQ, hQp, hal⟩
  · have hps : ps = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hps
    refine ⟨⟨Q, c.toNat, ⟨eP, eC, eL, Nat.zero_le _, hc63, fun j hj => absurd hj (Nat.not_lt_zero _)⟩, hlv⟩,
      fun j hj => absurd hj (Nat.not_lt_zero _), .inl rfl, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  have hPaM := hPa.grow (by rw [hlen]; exact hQp) hGp
  have hPa' : PaW env (hdr3 M A c Q n) Q (Q.toNat + 56 * n.toNat) ps :=
    hPaM.keep (hdr3_keepAbove (by omega) hAn hnx) (hdr3_keeps (by omega) (.inr (by omega)))
      (by rw [hlen]; unfold Env.Live at hl; omega)
  refine ⟨⟨Q, c.toNat, ⟨eP, eC, eL, by omega, hc63, fun j hj => (hPa' j hj).1⟩, hlv⟩, ?_, ?_⟩
  · intro j hj; rw [eP]; exact (hPa' j hj).2.1
  · refine ⟨.inr ⟨by rw [eP]; exact hlQ, by rw [eP]; exact hal⟩, fun j hj => ?_⟩
    rw [eP]; exact (hPa' j hj).2.2.mono (by omega)

/-- The phases built, and one more at `P + 24 |accs|`. -/
theorem phW_snoc {M : MachineState} {P : Word} {lo : Nat} {accs : List (List Opening)} {ps : List Opening}
    (h : PhW env M P lo accs)
    (hn : PhaseAt env M (P + BitVec.ofNat 64 (24 * accs.length)) ps ∧
      PhaseAl M (P + BitVec.ofNat 64 (24 * accs.length)) ps ∧
      PhaseLo M (P + BitVec.ofNat 64 (24 * accs.length)) lo ps) : PhW env M P lo (accs ++ [ps]) := by
  intro j hj
  rw [List.length_append, List.length_singleton] at hj
  rcases Nat.lt_or_ge j accs.length with h1 | h1
  · rw [List.getElem_append_left h1]; exact h j h1
  · have : j = accs.length := by omega
    subst this
    rw [List.getElem_append_right (Nat.le_refl _)]
    simpa using hn

/-- **Phase `k`'s header stored** after `IPeW k`: `MainB.SPe.hdrB`'s facts with `M0` named, and the content at the
    new memory: the public input, the decoder back in the phases' loop with phase `k` appended, the stream, the
    `k + 1` phases built (`PhW`). -/
theorem hdrW {words : List Word} {k : Nat} {ret top : Word} {regs : Reg → Word} {m M : MachineState}
    {R R' : Reg → Word} {A : Word} (hI : IPeW words k env ret top regs m R M) (hR : R' .x2 = sp top)
    (hlim : env.stackLimit.toNat + 416 ≤ top.toNat) (hal : top.toNat % 16 = 0)
    (hnm : (env.next m).toNat ≤ 0x20000000)
    (hA : A.toNat = (M.getMem (top + 18446744073709551248#64)).toNat + 24 * k) :
    ∃ (M0 : MachineState) (q : Loop),
      (Fr env ret top regs m M0 R' (hdr3 M A (M.getMem (top + 18446744073709551256#64)) (R .x8) (R .x20)) ∧
      PL env top M0 (hdr3 M A (M.getMem (top + 18446744073709551256#64)) (R .x8) (R .x20)) ∧
      Done env (hdr3 M A (M.getMem (top + 18446744073709551256#64)) (R .x8) (R .x20))
        (M.getMem (top + 18446744073709551248#64)) (M.getMem (top + 18446744073709551240#64)).toNat (k + 1) ∧
      ∀ b : Word, env.stackLimit.toNat ≤ b.toNat →
        (hdr3 M A (M.getMem (top + 18446744073709551256#64)) (R .x8) (R .x20)).getMem b = M.getMem b) ∧
      HdW env top M0 (hdr3 M A (M.getMem (top + 18446744073709551256#64)) (R .x8) (R .x20)) q.head.bytecode
        q.head.publicInput ∧
      DW words (.phase q.head q.phases (q.acc ++ [q.pacc])) (M.getMem (top + 18446744073709551272#64))
        (M.getMem (top + 18446744073709551280#64)) ∧
      q.phases + 1 + k = (M.getMem (top + 18446744073709551240#64)).toNat ∧ q.acc.length = k ∧
      StW env (hdr3 M A (M.getMem (top + 18446744073709551256#64)) (R .x8) (R .x20))
        (M.getMem (top + 18446744073709551216#64)) (M.getMem (top + 18446744073709551224#64))
        (M.getMem (top + 18446744073709551232#64)) q.head.stream ∧
      (M.getMem (top + 18446744073709551216#64)).toNat + 16 * (M.getMem (top + 18446744073709551232#64)).toNat ≤
        (M.getMem (top + 18446744073709551248#64)).toNat ∧
      PhW env (hdr3 M A (M.getMem (top + 18446744073709551256#64)) (R .x8) (R .x20))
        (M.getMem (top + 18446744073709551248#64)) (loP top M) (q.acc ++ [q.pacc]) ∧
      OutW env top M ∧
      env.next (hdr3 M A (M.getMem (top + 18446744073709551256#64)) (R .x8) (R .x20)) = env.next M := by
  obtain ⟨M0, Mh, Mp, ⟨hFr, hPL, hk, hkph, hD, hGh, h0h, hPh, hDP, hGp, hQ⟩, q, hHd, ⟨pos, hDA⟩, hq1, hq0, hacc,
    hplen, hSF, hPhW, hOut, hPa, hQW⟩ := hI
  have hlay := env.layout
  have hnx : (env.next M).toNat ≤ env.heapEnd.toNat := hFr.2.1.1.2.1
  have h0 := hFr.2.2.2.2.2.2
  have hm : (env.next m).toNat ≤ (env.next M0).toNat := hnm.trans h0
  obtain hP | ⟨hP1, hP2, hP3⟩ := hPL.2
  · omega
  have hB := (env.next M).isLt
  have e8 : (A + 8#64).toNat = A.toNat + 8 := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have e16 : (A + 16#64).toNat = A.toNat + 16 := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hk24 : 24 * k + 24 ≤ 24 * (M.getMem (top + 18446744073709551240#64)).toNat := by omega
  obtain ⟨hF1, hn1⟩ := fr_heap_store hFr hR hlim hm (a := A) (v := M.getMem (top + 18446744073709551256#64))
    (by omega) (by omega)
  obtain ⟨hF2, hn2⟩ := fr_heap_store hF1 hR hlim hm (a := A + 8#64) (v := R .x8) (by omega) (by rw [hn1]; omega)
  obtain ⟨hF3, hn3⟩ := fr_heap_store hF2 hR hlim hm (a := A + 16#64) (v := R .x20) (by omega)
    (by rw [hn2, hn1]; omega)
  have hL1 := pl_heap_store hPL hlim hnx (by omega) hn1
  have hL2 := pl_heap_store hL1 hlim (by rw [hn1]; omega) (by rw [hn1]; omega) hn2
  have hL3 := pl_heap_store hL2 hlim (by rw [hn2, hn1]; omega) (by rw [hn2, hn1]; omega) hn3
  have hrd : ∀ b : Word, env.stackLimit.toNat ≤ b.toNat →
      (hdr3 M A (M.getMem (top + 18446744073709551256#64)) (R .x8) (R .x20)).getMem b = M.getMem b :=
    fun b hb => by
      rw [stack_ne (by rw [hn2, hn1]; omega) (by rw [hn2, hn1]; omega) hb,
        stack_ne (by rw [hn1]; omega) (by rw [hn1]; omega) hb, stack_ne hnx (by omega) hb]
  have hDn : Done env (hdr3 M A (M.getMem (top + 18446744073709551256#64)) (R .x8) (R .x20))
      (M.getMem (top + 18446744073709551248#64)) (M.getMem (top + 18446744073709551240#64)).toNat (k + 1) := by
    have hDP' : DoneP env M (R .x8) (R .x20).toNat := by
      rcases hQ with h0 | ⟨-, hq2, -⟩
      · intro j hj; omega
      · exact hDP.grow (Nat.le_refl _) hq2 hGp
    refine done_succ (hD.grow (by omega) hPh hGh) hDP' hkph (by omega) hnx hA ?_
    rcases hQ with h0 | ⟨hq1, hq2, hq3⟩
    · exact .inl h0
    · exact .inr ⟨by omega, by have := hGp.1; omega, hq3, by omega⟩
  have hAn : A.toNat + 24 ≤ (env.next M).toNat := by omega
  have hn' := hdr3_next (A := A) (c := M.getMem (top + 18446744073709551256#64)) (q := R .x8) (n := R .x20) hAn hnx
  have hHd' : HdW env top M0 (hdr3 M A (M.getMem (top + 18446744073709551256#64)) (R .x8) (R .x20))
      q.head.bytecode q.head.publicInput :=
    hdW_store (hdW_store (hdW_store hHd (by omega) hal (by omega)) (by omega) hal (by omega)) (by omega) hal
      (by omega)
  obtain ⟨hSt, hSE⟩ := hSF
  have hSt' := (hSt.grow hGh).keep (X := hdr3 M A (M.getMem (top + 18446744073709551256#64)) (R .x8) (R .x20))
    (hdr3_keeps (by omega) (.inl (by omega))) (by rw [hn'])
  have hPhM := hPhW.grow (by rw [hacc]; omega) hGh
  have hPhM' := hPhM.keep (X := hdr3 M A (M.getMem (top + 18446744073709551256#64)) (R .x8) (R .x20))
    (hdr3_keepAbove (by simp only [loP]; omega) hAn hnx)
    (hdr3_keeps (by omega) (.inl (by rw [hacc]; omega))) (by rw [hacc]; omega)
  have eA : M.getMem (top + 18446744073709551248#64) + BitVec.ofNat 64 (24 * q.acc.length) = A := by
    apply BitVec.eq_of_toNat_eq
    rw [toNat_add_ofNat (by rw [hacc]; omega), hacc, hA]
  have hNew := newPhase (c := M.getMem (top + 18446744073709551256#64)) (lo := loP top M) hPa hplen hGp
    (by
      rcases hQ with h0 | ⟨hq1, hq2, hq3⟩
      · exact .inl h0
      · exact .inr ⟨by simp only [loP]; omega, hq2, hq3⟩)
    (by simp only [loP]; omega) hAn hnx hQW.1 hQW.2.1 hQW.2.2
  refine ⟨M0, q, ⟨hF3, hL3, hDn, hrd⟩, hHd', ⟨pos, stay hDA (step_path0 hq0 _)⟩, hq1, hacc, hSt', hSE,
    phW_snoc hPhM' (by rw [eA]; exact hNew), hOut, hn'⟩

/-- **`IPhW (k + 1)`** after phase `k`'s header, not the last. -/
theorem iphW {words : List Word} {k : Nat} {ret top : Word} {regs : Reg → Word} {m M : MachineState}
    {R R' : Reg → Word} {A : Word} (hI : IPeW words k env ret top regs m R M) (hR : R' .x2 = sp top)
    (hlim : env.stackLimit.toNat + 416 ≤ top.toNat) (hal : top.toNat % 16 = 0)
    (hnm : (env.next m).toNat ≤ 0x20000000)
    (hA : A.toNat = (M.getMem (top + 18446744073709551248#64)).toNat + 24 * k)
    (h8 : R' .x8 = M.getMem (top + 18446744073709551264#64) + 1#64)
    (hne : ¬M.getMem (top + 18446744073709551264#64) + 1#64 =
      (hdr3 M A (M.getMem (top + 18446744073709551256#64)) (R .x8) (R .x20)).getMem
        (top + 18446744073709551240#64)) :
    IPhW words (k + 1) env ret top regs m R'
      (hdr3 M A (M.getMem (top + 18446744073709551256#64)) (R .x8) (R .x20)) := by
  obtain ⟨M0, q, ⟨hF, hL, hD, hrd⟩, hHd, hDW, hq1, hacc, hSt, hSE, hPhW, hOut, hn'⟩ :=
    hdrW hI hR hlim hal hnm hA
  obtain ⟨-, -, -, ⟨-, -, hk, hkph, -⟩, -⟩ := hI
  have ad : ∀ c : Nat, 18446744073709551200 ≤ c → c ≤ 18446744073709551280 →
      (top + BitVec.ofNat 64 c).toNat = top.toNat - (2 ^ 64 - c) := fun c h1 h2 => by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have r : ∀ c : Nat, 18446744073709551200 ≤ c → c ≤ 18446744073709551280 →
      (hdr3 M A (M.getMem (top + 18446744073709551256#64)) (R .x8) (R .x20)).getMem (top + BitVec.ofNat 64 c) =
        M.getMem (top + BitVec.ofNat 64 c) := fun c h1 h2 => hrd _ (by rw [ad c h1 h2]; omega)
  have r208 := r 18446744073709551208 (by omega) (by omega)
  have r216 := r 18446744073709551216 (by omega) (by omega)
  have r224 := r 18446744073709551224 (by omega) (by omega)
  have r232 := r 18446744073709551232 (by omega) (by omega)
  have r240 := r 18446744073709551240 (by omega) (by omega)
  have r248 := r 18446744073709551248 (by omega) (by omega)
  have r272 := r 18446744073709551272 (by omega) (by omega)
  have r280 := r 18446744073709551280 (by omega) (by omega)
  rw [r240] at hne
  have hph := (M.getMem (top + 18446744073709551240#64)).isLt
  have hk1 : (M.getMem (top + 18446744073709551264#64) + 1#64).toNat = k + 1 := by
    rw [BitVec.toNat_add, hk, BitVec.toNat_ofNat]; omega
  have hlt : k + 1 < (M.getMem (top + 18446744073709551240#64)).toNat := by
    rcases Nat.lt_or_ge (k + 1) (M.getMem (top + 18446744073709551240#64)).toNat with h | h
    · exact h
    · exact absurd (BitVec.eq_of_toNat_eq (by omega)) hne
  obtain ⟨o1, o2, o3⟩ := hOut
  unfold Env.Live at o3
  refine ⟨M0, ⟨hF, hL, by rw [h8, hk1], by rw [r240]; exact hlt, by rw [r248, r240]; exact hD⟩, q.head, q.phases,
    q.acc ++ [q.pacc], hHd, by rw [r272, r280]; exact hDW, by rw [r240]; omega, by simp [hacc],
    ⟨by rw [r216, r224, r232]; exact hSt, by rw [r216, r232, r248]; exact hSE⟩,
    by simp only [loP]; rw [r248, r240]; exact hPhW, ⟨by rw [r240, r208]; exact o1, by rw [r208]; exact o2, ?_⟩⟩
  unfold Env.Live; rw [r248, r240, hn']; exact o3

/-- **`I237W`** after the last phase's header, the stream's frame words reloaded. -/
theorem i237W {words : List Word} {k : Nat} {ret top : Word} {regs : Reg → Word} {m M : MachineState}
    {R R' : Reg → Word} {A : Word} (hI : IPeW words k env ret top regs m R M) (hR : R' .x2 = sp top)
    (hlim : env.stackLimit.toNat + 416 ≤ top.toNat) (hal : top.toNat % 16 = 0)
    (hnm : (env.next m).toNat ≤ 0x20000000)
    (hA : A.toNat = (M.getMem (top + 18446744073709551248#64)).toNat + 24 * k)
    (heq : M.getMem (top + 18446744073709551264#64) + 1#64 =
      (hdr3 M A (M.getMem (top + 18446744073709551256#64)) (R .x8) (R .x20)).getMem
        (top + 18446744073709551240#64))
    (h8 : R' .x8 = (hdr3 M A (M.getMem (top + 18446744073709551256#64)) (R .x8) (R .x20)).getMem
      (top + 18446744073709551280#64))
    (h9 : R' .x9 = (hdr3 M A (M.getMem (top + 18446744073709551256#64)) (R .x8) (R .x20)).getMem
      (top + 18446744073709551240#64))
    (h11 : R' .x11 = (hdr3 M A (M.getMem (top + 18446744073709551256#64)) (R .x8) (R .x20)).getMem
      (top + 18446744073709551208#64))
    (h18 : R' .x18 = (hdr3 M A (M.getMem (top + 18446744073709551256#64)) (R .x8) (R .x20)).getMem
      (top + 18446744073709551232#64))
    (h19 : R' .x19 = (hdr3 M A (M.getMem (top + 18446744073709551256#64)) (R .x8) (R .x20)).getMem
      (top + 18446744073709551224#64))
    (h20 : R' .x20 = (hdr3 M A (M.getMem (top + 18446744073709551256#64)) (R .x8) (R .x20)).getMem
      (top + 18446744073709551216#64)) :
    I237W words env ret top regs m R' (hdr3 M A (M.getMem (top + 18446744073709551256#64)) (R .x8) (R .x20)) := by
  obtain ⟨M0, q, ⟨hF, hL, hD, hrd⟩, hHd, ⟨pos, hDA⟩, hq1, hacc, hSt, hSE, hPhW, hOut, hn'⟩ :=
    hdrW hI hR hlim hal hnm hA
  obtain ⟨-, -, -, ⟨-, -, hk, hkph, -⟩, -⟩ := hI
  have ad : ∀ c : Nat, 18446744073709551200 ≤ c → c ≤ 18446744073709551280 →
      (top + BitVec.ofNat 64 c).toNat = top.toNat - (2 ^ 64 - c) := fun c h1 h2 => by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have r : ∀ c : Nat, 18446744073709551200 ≤ c → c ≤ 18446744073709551280 →
      (hdr3 M A (M.getMem (top + 18446744073709551256#64)) (R .x8) (R .x20)).getMem (top + BitVec.ofNat 64 c) =
        M.getMem (top + BitVec.ofNat 64 c) := fun c h1 h2 => hrd _ (by rw [ad c h1 h2]; omega)
  have r208 := r 18446744073709551208 (by omega) (by omega)
  have r216 := r 18446744073709551216 (by omega) (by omega)
  have r224 := r 18446744073709551224 (by omega) (by omega)
  have r232 := r 18446744073709551232 (by omega) (by omega)
  have r240 := r 18446744073709551240 (by omega) (by omega)
  have r248 := r 18446744073709551248 (by omega) (by omega)
  have r272 := r 18446744073709551272 (by omega) (by omega)
  have r280 := r 18446744073709551280 (by omega) (by omega)
  have hph := (M.getMem (top + 18446744073709551240#64)).isLt
  have hk1 : (M.getMem (top + 18446744073709551264#64) + 1#64).toNat = k + 1 := by
    rw [BitVec.toNat_add, hk, BitVec.toNat_ofNat]; omega
  rw [r240] at heq
  have hph1 : (M.getMem (top + 18446744073709551240#64)).toNat = k + 1 := by rw [← heq, hk1]
  have hq : q.phases = 0 := by omega
  rw [hq] at hDA
  obtain ⟨o1, o2, o3⟩ := hOut
  unfold Env.Live at o3
  refine ⟨M0, ⟨hF, h8, by rw [h20, h18]; exact hL.1, by rw [h9]; exact hL.2, ?_⟩,
    q.head.value (q.acc ++ [q.pacc]), hHd, ⟨pos, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h9, r248, r240]; rw [hph1] at hD ⊢; exact hD
  · rw [h8, r272, r280]; exact stay hDA rfl
  · rw [h20, h19, h18, r216, r224, r232]; exact hSt
  · rw [h9, r240, hph1]; show (q.acc ++ [q.pacc]).length = k + 1; simp [hacc]
  · rw [r248]; exact hPhW.mono (Nat.zero_le _)
  · rw [h9, h11, r240, r208]; exact o1
  · rw [h11, r208]; exact o2
  · unfold Env.Live; rw [h9, r248, r240, hn']; exact o3

end SPeW

/-- **`SPeW`**: from `IPeW k`, phase `k`'s header stored, then `IPhW (k + 1)` or `I237W`. -/
theorem sPeW (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} (hn : 416 ≤ need) (words : List Word) : SPeW env words p i need := by
  intro k Q ret top rest regs m hstop hstk hal hW h2 hC houts R M hI
  have g1 : Goes env p i Q ret top rest regs m 262 (IPhW words (k + 1)) := houts (262, IPhW words (k + 1)) (by simp)
  have g2 : Goes env p i Q ret top rest regs m 474 (I237W words) := houts (474, I237W words) (by simp)
  have hlim : env.stackLimit.toNat + 416 ≤ top.toNat := by omega
  obtain ⟨⟨-, -, -, hnx⟩, -⟩ := hC
  have hnm : (env.next m).toNat ≤ 0x20000000 := by rw [hnx]; decide
  have hI0 := hI
  obtain ⟨M0, Mh, Mp, ⟨hFr, hPL, hk, hkph, hD, hGh, h0h, hPh, -⟩, -⟩ := hI
  have hR : R .x2 = top + 18446744073709551200#64 := hFr.1
  clear houts hD
  have hlay := env.layout
  have htop := hW.top_le
  have hM := hFr.2.1
  have hst : env.Static M := hM.2.2.1
  have hnxM : (env.next M).toNat ≤ env.heapEnd.toNat := hM.1.2.1
  have hW' : Windows env (top + 18446744073709551200#64) M :=
    (hW.after hM.2.1 hM.1.1).callee (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
  obtain hP | ⟨hP1, hP2, hP3⟩ := hPL.2
  · omega
  have hG0 := hFr.2.2.2.2.1
  have h0 := hFr.2.2.2.2.2.2
  have hK : (M.getMem (top + 18446744073709551264#64) <<< 4 + M.getMem (top + 18446744073709551264#64) <<< 3).toNat
      = 24 * k := by
    rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.shiftLeft_eq, hk]
    omega
  have hAn : (M.getMem (top + 18446744073709551248#64) +
      (M.getMem (top + 18446744073709551264#64) <<< 4 + M.getMem (top + 18446744073709551264#64) <<< 3)).toNat =
      (M.getMem (top + 18446744073709551248#64)).toNat + 24 * k := by
    rw [BitVec.toNat_add, hK]; omega
  clear hK hFr hPL hGh
  rv_introT hR
  rv_symT hp stop [262, 474] with [hlim]
  all_goals generalize hAg : M.getMem (top + 18446744073709551248#64) +
      (M.getMem (top + 18446744073709551264#64) <<< 4 + M.getMem (top + 18446744073709551264#64) <<< 3) = A
    at hc hAn ⊢
  · refine g2 _ _ ?_
    refine SPeW.i237W (A := A) hI0 ?_ hlim hal hnm hAn ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [Tactic.rf_get_x2]
    · exact hc
    · rw [Tactic.rf_get_x8]
    · rw [Tactic.rf_get_x9]
    · rw [Tactic.rf_get_x11]
    · rw [Tactic.rf_get_x18]
    · rw [Tactic.rf_get_x19]
    · rw [Tactic.rf_get_x20]
  · refine g1 _ _ (SPeW.iphW (A := A) hI0 ?_ hlim hal hnm hAn ?_ hc)
    · rw [Tactic.rf_get_x2]
    · rw [Tactic.rf_get_x8]

end Rv64mc.Proof.MainW

/-- info: 'Rv64mc.Proof.MainW.sPeW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.MainW.sPeW
