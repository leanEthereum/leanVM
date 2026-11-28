/-
  Rv64mc.Proof.Whir.SampleQueriesP.Defs

  What the parts of `sample_queries`' partial proof (`Proof.Whir.SampleQueriesP`) share: the memory every part keeps
  from the entry (`QBase`: the frame writing at most the transcript's sponge, the static data, the saved registers'
  slots and the frame's words the code reloads), the error's path where the block length is not a power of two
  (`err_ok`), and the exit (`fin_ok`, instruction 234): the vector's header copied into the slot, the transcript
  the entry's through its sponge.

  ## Main definitions

  * `QBase`, `FBase`, `FinInv`

  ## Main results

  * `err_ok`, `fin_ok`
-/

import Rv64mc.Proof.Whir.SampleQueriesP.Model
import Rv64mc.Proof.Whir.SampleQueriesT
import Rv64mc.Spec.Whir.SampleQueriesN
import Rv64mc.Spec.Transcript.Sample

namespace Rv64mc.Proof.Whir.SampleQueriesP

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Transcript Rv64mc.Spec.Whir.Transcript
open Rv64mc.Spec.Runtime Rv64mc.Proof.Transcript
open Rv64mc.Proof.Whir.SampleQueriesT (Saved)
open Rv64mc.Gen.Verifier.Whir.SampleQueries (Link tmpl)

variable {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link}

/-- What every part keeps of the memory: the frame (writing at most the transcript's sponge), the static data, the
    saved registers' slots, the slot's address (`sp + 8`), the transcript (`sp + 0x10`) and the count
    (`sp + 0x18`). -/
def QBase (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (M : MachineState) : Prop :=
  env.Frame top (InRange (regs .x11) Layouts.Sponge.byteSize) m M ∧ env.Static M ∧ Saved ret top regs M ∧
    M.getMem (top + 18446744073709551464#64) = regs .x10 ∧ M.getMem (top + 18446744073709551472#64) = regs .x11 ∧
    M.getMem (top + 18446744073709551480#64) = regs .x13

/-- What the exit needs of the memory: `QBase` but the transcript's and the count's words. -/
def FBase (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (M : MachineState) : Prop :=
  env.Frame top (InRange (regs .x11) Layouts.Sponge.byteSize) m M ∧ env.Static M ∧ Saved ret top regs M ∧
    M.getMem (top + 18446744073709551464#64) = regs .x10

theorem QBase.fbase {ret top : Word} {regs : Reg → Word} {m M : MachineState} (h : QBase env ret top regs m M) :
    FBase env ret top regs m M :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

/-- The exit (instruction 234): `FBase`, the vector's header (`sp + 0x20`: capacity `cap`, buffer `q`, length) with
    the queries `qs` at its buffer, fresh unless empty, the sponge `s`, the Model's run `qs` with the sponge `s`. -/
def FinInv (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (t : Model.TState) (cap : Nat)
    (q : Word) (qs : List Word) (s : Model.SpongeRust) (R : Reg → Word) (M : MachineState) : Prop :=
  R .x2 = top + 18446744073709551456#64 ∧ FBase env ret top regs m M ∧
    M.getMem (top + 18446744073709551488#64) = BitVec.ofNat 64 cap ∧ M.getMem (top + 18446744073709551496#64) = q ∧
    M.getMem (top + 18446744073709551504#64) = BitVec.ofNat 64 qs.length ∧ qs.length ≤ cap ∧ cap < 2 ^ 63 ∧
    (cap = 0 ∨ env.Fresh m M q (8 * cap)) ∧ WordsAt M q qs ∧ SpongeAt M (regs .x11) s ∧
    (Model.sampleQueriesRust (regs .x12) (regs .x13).toNat).run t = some (qs, { t with sponge := s })

/-- A frame writing at most `out` writes at most any `out'` containing it. -/
theorem frame_mono {top : Word} {out out' : Word → Prop} {m m' : MachineState} (h : env.Frame top out m m')
    (ho : ∀ b, out b → out' b) : env.Frame top out' m m' := by
  refine ⟨h.1, h.2.1, fun a ha => h.2.2 a fun hw => ha ?_⟩
  rcases hw with hw | hw | hw | hw
  · exact Or.inl hw
  · exact Or.inr (Or.inl hw)
  · exact Or.inr (Or.inr (Or.inl hw))
  · exact Or.inr (Or.inr (Or.inr (ho a hw)))

/-- **The transcript through a frame writing at most its sponge**, which holds `s`. -/
theorem transcript_frame {top a : Word} {t : Model.TState} {s : Model.SpongeRust} {m M : MachineState}
    (ht : TranscriptAt env m a t) (hF : env.Frame top (InRange a Layouts.Sponge.byteSize) m M)
    (hs : SpongeAt M a s) (ha : a.toNat + Layouts.Transcript.byteSize < 2 ^ 64) (hta : top.toNat ≤ a.toNat)
    (hq : ProofSafe env m top a) (hnx : (env.next m).toNat ≤ env.heapEnd.toNat)
    (hlim : env.stackLimit.toNat ≤ top.toNat) : TranscriptAt env M a { t with sponge := s } :=
  ht.through (by simpa using hs) ha hta hq hF.1 hnx hlim fun b hb hb' => by
    rcases hb' with hb' | hb'
    · exact hF.getMem_below_next hnx hb' hb
    · exact hF.getMem_above hlim hb' hb

set_option rv_sym.heap true in
/-- **The exit**: the vector's header into the slot, the return; the queries the Model's, the transcript the entry's
    through its sponge. -/
theorem fin_ok (hp : p[i]? = some (tmpl L)) {need : Nat} {G : State rvIsa → Prop} {n : Nat}
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {t : Model.TState}
    (hk : ∀ r' m', Holds.post env (QueriesPost env t) (TOut Layouts.ResultVecU64.byteSize) ret top regs m r' m' →
      rvIsa.SafeN p sp1Ctx G n Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 160 ≤ need) (hnx : (env.next m).toNat ≤ env.heapEnd.toNat)
    (hpre : TPre env Layouts.ResultVecU64.byteSize t regs m) (hx2 : regs .x2 = top) :
    ∀ cap q qs s R M, FinInv env ret top regs m t cap q qs s R M →
      rvIsa.SafeN p sp1Ctx G n Q ⟨⟨i, 234, ret, top⟩ :: rest, R, M⟩ := by
  intro cap q qs s R M hinv
  obtain ⟨-, ⟨hF, hS, hSv, h8⟩, hc, hq, hl, hlc, hcap, hfr, hW, hsp, hrun⟩ := id hinv
  rv_intro hinv
  rv_sym hp with [(by omega : env.stackLimit.toNat + 160 ≤ top.toNat)]
  all_goals
    obtain ⟨hT, ⟨hTt, hTl⟩, ⟨hSt, hSl⟩, hPS, hST, hSP⟩ := hpre
    rw [hx2] at hTt hSt hPS
    unfold Apart at hST hSP
    simp only [Layouts.Transcript.byteSize, Layouts.ResultVecU64.byteSize, Layouts.Proof.byteSize] at hTl hSl hST hSP
    have hlay := env.layout
    have hlim : env.stackLimit.toNat ≤ top.toNat := by omega
    rw [h8, hc, hq, hl]
    have e8 : (regs .x10 + 8#64).toNat = (regs .x10).toNat + 8 := toNat_add_ofNat (by omega)
    have e16 : (regs .x10 + 16#64).toNat = (regs .x10).toNat + 16 := toNat_add_ofNat (by omega)
    have hnM : (env.next M).toNat ≤ env.heapEnd.toNat := hF.2.1
  · have hF' := frame_mono hF (out' := TOut Layouts.ResultVecU64.byteSize regs m) fun b hb => Or.inr (Or.inl hb)
    exact Tactic.frame_out (Tactic.frame_out (Tactic.frame_out hF'
      (Or.inl ⟨Nat.le_refl _, by simp only [Layouts.ResultVecU64.byteSize]; omega⟩) (Tactic.ne_of_toNat (by omega)))
      (Or.inl (by simp only [InRange, Layouts.ResultVecU64.byteSize]; rw [e8]; omega)) (Tactic.ne_of_toNat (by omega)))
      (Or.inl (by simp only [InRange, Layouts.ResultVecU64.byteSize]; rw [e16]; omega)) (Tactic.ne_of_toNat (by omega))
  · rw [hrun]
    have hne8 : regs .x10 ≠ regs .x10 + 8#64 := Tactic.ne_of_toNat (by omega)
    have hne16 : regs .x10 ≠ regs .x10 + 16#64 := Tactic.ne_of_toNat (by omega)
    have hne816 : regs .x10 + 8#64 ≠ regs .x10 + 16#64 := Tactic.ne_of_toNat (by omega)
    have hkS : ∀ b : Word, b.toNat < top.toNat → (((M.setMem (regs .x10) (BitVec.ofNat 64 cap)).setMem
        (regs .x10 + 8#64) q).setMem (regs .x10 + 16#64) (BitVec.ofNat 64 qs.length)).getMem b = M.getMem b :=
      fun b hb => by
        rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
          MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
          MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]
    refine ⟨⟨q, cap, ⟨?_, ?_, ?_, hlc, hcap, hW.keep fun b hb => hkS b ?_⟩, ?_⟩, ?_⟩
    · simp only [vecPtr, Layouts.Vec.ptr, Layouts.ResultVecU64.Ok.f0, BitVec.add_zero]
      rw [MachineState.getMem_setMem_ne hne816, MachineState.getMem_setMem_eq]
    · simp only [vecCap, Layouts.Vec.cap, Layouts.ResultVecU64.Ok.f0, BitVec.add_zero]
      rw [MachineState.getMem_setMem_ne hne16, MachineState.getMem_setMem_ne hne8, MachineState.getMem_setMem_eq]
    · simp only [vecLen, Layouts.Vec.len, Layouts.ResultVecU64.Ok.f0, BitVec.add_zero]
      rw [MachineState.getMem_setMem_eq]
    · unfold InRange at hb
      rcases hfr with hfr | hfr
      · omega
      · unfold Env.Fresh at hfr; omega
    · rcases hfr with hfr | hfr
      · exact Or.inl hfr
      · refine Or.inr ⟨hfr.1, ?_⟩
        rw [Tactic.next_setMem (Tactic.ne_of_toNat (by omega)), Tactic.next_setMem (Tactic.ne_of_toNat (by omega)),
          Tactic.next_setMem (Tactic.ne_of_toNat (by omega))]
        exact hfr.2
    · have hTM := transcript_frame hT hF hsp (by simpa using hTl) hTt hPS hnx hlim
      have h328 : (regs .x11 + 328#64).toNat = (regs .x11).toNat + 328 := toNat_add_ofNat (by omega)
      have hq328 : M.getMem (regs .x11 + 328#64) = m.getMem (regs .x11 + 328#64) :=
        hF.getMem_above hlim (by omega) fun h => by unfold InRange at h; simp only [Layouts.Sponge.byteSize] at h; omega
      have hnT : ∀ b : Word, top.toNat ≤ b.toNat → b.toNat < (regs .x10).toNat + 24 → (regs .x10).toNat ≤ b.toNat →
          ¬ InRange (regs .x11) Layouts.Transcript.byteSize b := fun b _ h1 h2 h => by
        unfold InRange at h; simp only [Layouts.Transcript.byteSize] at h; omega
      have hnP : ∀ b : Word, b.toNat < (regs .x10).toNat + 24 → (regs .x10).toNat ≤ b.toNat →
          ¬ InRange (M.getMem (regs .x11 + 328#64)) Layouts.Proof.byteSize b := fun b h1 h2 h => by
        rw [hq328] at h; unfold InRange at h; unfold proofAddr at hSP
        simp only [Layouts.Proof.byteSize] at h; simp only [Layouts.Transcript.proof] at hSP; omega
      refine hTM.keep (by simpa using hTl) ?_ ?_ (heapKept_store (heapKept_store (heapKept_store heapKept_refl
        hlim hSt hnM) hlim (by omega) hnM) hlim (by omega) hnM)
      · exact keeps_store (keeps_store (keeps_store keeps_refl (hnT _ hSt (by omega) (by omega)))
          (hnT _ (by omega) (by omega) (by omega))) (hnT _ (by omega) (by omega) (by omega))
      · exact keeps_store (keeps_store (keeps_store keeps_refl (hnP _ (by omega) (by omega)))
          (hnP _ (by omega) (by omega))) (hnP _ (by omega) (by omega))

end Rv64mc.Proof.Whir.SampleQueriesP
