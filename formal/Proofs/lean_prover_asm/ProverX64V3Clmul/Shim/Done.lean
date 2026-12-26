module

public import ProverX64V3Clmul.Shim.Free
import ProverAsm.Heavy
public meta import ProverX64V3Clmul.Shim.Cuts
import all ProverX64V3Clmul.Shim.Cuts
public meta import ProverX64V3Clmul.Shim.Contracts

/-!
# `leanvm_prover_prove`: the witness's buffer

`done_final1`, `done_final2`: past the elements, `free` of the witness's buffer (when its capacity
is not zero), the program's drop, the return.
-/

namespace ProverX64V3Clmul.Shim

set_option linter.unusedSectionVars false

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Model.End
open ProverAsm.Statement LeanVM LeanVM.Prover ProverAsm.Model.Orch

@[expose] public section

variable {Trace Block : Type}

section
variable [Host] {PR : ProgramRepr} {C : Callees (EntryTypes Trace Block)} {c : Ctx} {x : Input}
  {R : BitVec 64 → Prop} {r : Run}

/-- The witness's buffer: none for a capacity `0`, else one block. -/
theorem wb_cases (hr : RunOk PR c x r) {g : Nat → BitVec 64}
    (hg : g 25 = BitVec.ofNat 64 r.wcap) :
    (g 25 = 0#64 ∧ r.wb = []) ∨ (g 25 ≠ 0#64 ∧ r.wb = [(BitVec.ofNat 64 r.wptr, 48 * r.wcap)]) := by
  have hlt := hr.wcap.2
  by_cases h : r.wcap = 0
  · exact .inl ⟨by rw [hg, h], by simp [Run.wb, vecBlock, h]⟩
  · refine .inr ⟨fun h0 ↦ h ?_, by simp [Run.wb, vecBlock, h, Nat.mul_comm]⟩
    rw [hg] at h0
    have := congrArg BitVec.toNat h0
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
    exact this

/-- **Past the elements, the first loop**: `free` of the witness's buffer, the program's drop,
the return. -/
theorem done_final1 (he : EntryHyp c x R) (hr : RunOk PR c x r)
    (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code c.k) (hfree : FreeSpec c.rt c.S)
    (hdrop : ProgramDropSpec PR c.rt c.S) {g : Nat → BitVec 64} {s : MachineState}
    (hA : At2 c.k c.m0 frameSize c.Out NoH (lDone L1 false) (LF C c x r false (r.wb ++ r.bl)) g s (rtRel c.σ₀.own)) :
    Eventually (step1 Host.exe) (Final C c x) s := by
  have hp' := hA.p
  refine At2.walk hp hA wDone1 ⟨trivial, rfl, trivial⟩
    ⟨fun s1 ⟨hm, hc, hpc⟩ ↦ ?_, fun s1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · have hz : g 25 = 0#64 := by
      have h := hc
      simp only [CondsOk, AllOf, eval_eq0, beq_iff_eq, and_true] at h
      exact h
    have hwb : r.wb = [] := by
      rcases wb_cases hr hp'.wcap with h | h
      · exact h.2
      · exact absurd hz h.1
    have h := next_edge (B := lWfreed L1 false) (P' := LF C c x r false r.bl) he rfl hA hp'.rt hp'.df
      hm hpc (σ := []) (p := 6) (lim := []) (by heavy_decide) (by rfl) (by heavy_decide)
      (fresh2_none (by decide)) (fun _ hq ↦ (List.not_mem_nil hq).elim)
      (fun _ hq ↦ (List.not_mem_nil hq).elim) fun hrt hdf hb ↦ by
        rw [hwb, List.nil_append] at hrt
        exact ⟨hrt, hdf, hp'.wptr, hp'.wlen, hp'.wcap, hp'.prog, hp'.len, hp'.fpc, hp'.lt,
          hp'.status, fun bs h ↦ let ⟨hl, hb'⟩ := hp'.bytes bs h; ⟨hl, hb bs hl hb'⟩⟩
    rw [gOf_nil] at h
    exact wfreed_final1 he hr hp hdrop h
  · have hnz : g 25 ≠ 0#64 := by
      have h := hc
      simp only [CondsOk, AllOf, eval_eq0, beq_eq_false_iff_ne, and_true] at h
      exact h
    have hwb : r.wb = [(BitVec.ofNat 64 r.wptr, 48 * r.wcap)] := by
      rcases wb_cases hr hp'.wcap with h | h
      · exact absurd h.1 hnz
      · exact h.2
    have hno6 : ∀ r' bb n, 6 ≤ r' → ((lDone L1 false).envAt c.k g s.data).regions[r']? = some (bb, n) →
        ∀ j < n, ∃ b' ∈ r.wb ++ r.bl, b' ≠ (BitVec.ofNat 64 r.wptr, 48 * r.wcap) ∧
          InRange b'.1 b'.2 (bb + BitVec.ofNat 64 j) := by
      intro r' bb n h6 hr'
      have := regions_lt hr'
      simp [lDone, lAfter, mk, baseRs] at this
      omega
    have hrdi : reg s1.data .rdi = (BitVec.ofNat 64 r.wptr, 48 * r.wcap).1 := by
      exact (hm.regs .rdi (.var 21) (by heavy_decide)).trans hp'.wptr
    refine (free_call he hfree rfl rfl hA hp'.rt hp'.df hm hpc rfl (lim := [(0, 0, 8)]) (sg := [])
      (by heavy_decide) (by rfl) (by heavy_decide) (by rw [hwb]; simp) hrdi (by heavy_decide)
      (by heavy_decide) hno6 (by decide) (fun _ _ hq ↦ (List.not_mem_nil hq).elim)
      (fun _ _ hq ↦ (List.not_mem_nil hq).elim) fun s2 hrt hdf hb ↦ ?_).bind
      fun _ h ↦ wfreed_final1 he hr hp hdrop h
    rw [hwb, List.singleton_append, List.erase_cons_head] at hrt
    exact ⟨hrt, hdf, hp'.wptr, hp'.wlen, hp'.wcap, hp'.prog, hp'.len, hp'.fpc, hp'.lt,
      hp'.status, fun bs h ↦ let ⟨hl, hb'⟩ := hp'.bytes bs h; ⟨hl, hb bs hl hb'⟩⟩

/-- **Past the elements, the second loop**: `free` of the witness's buffer, the program's drop,
the return. -/
theorem done_final2 (he : EntryHyp c x R) (hr : RunOk PR c x r)
    (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code c.k) (hfree : FreeSpec c.rt c.S)
    (hdrop : ProgramDropSpec PR c.rt c.S) {g : Nat → BitVec 64} {s : MachineState}
    (hA : At2 c.k c.m0 frameSize c.Out NoH (lDone L2 true) (LF C c x r true (r.wb ++ r.bl)) g s (rtRel c.σ₀.own)) :
    Eventually (step1 Host.exe) (Final C c x) s := by
  have hp' := hA.p
  refine At2.walk hp hA wDone2 ⟨trivial, rfl, trivial⟩
    ⟨fun s1 ⟨hm, hc, hpc⟩ ↦ ?_, fun s1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · have hz : g 25 = 0#64 := by
      have h := hc
      simp only [CondsOk, AllOf, eval_eq0, beq_iff_eq, and_true] at h
      exact h
    have hwb : r.wb = [] := by
      rcases wb_cases hr hp'.wcap with h | h
      · exact h.2
      · exact absurd hz h.1
    have h := next_edge (B := lWfreed L2 true) (P' := LF C c x r true r.bl) he rfl hA hp'.rt hp'.df
      hm hpc (σ := []) (p := 6) (lim := []) (by heavy_decide) (by rfl) (by heavy_decide)
      (fresh2_none (by decide)) (fun _ hq ↦ (List.not_mem_nil hq).elim)
      (fun _ hq ↦ (List.not_mem_nil hq).elim) fun hrt hdf hb ↦ by
        rw [hwb, List.nil_append] at hrt
        exact ⟨hrt, hdf, hp'.wptr, hp'.wlen, hp'.wcap, hp'.prog, hp'.len, hp'.fpc, hp'.lt,
          hp'.status, fun bs h ↦ let ⟨hl, hb'⟩ := hp'.bytes bs h; ⟨hl, hb bs hl hb'⟩⟩
    rw [gOf_nil] at h
    exact wfreed_final2 he hr hp hdrop h
  · have hnz : g 25 ≠ 0#64 := by
      have h := hc
      simp only [CondsOk, AllOf, eval_eq0, beq_eq_false_iff_ne, and_true] at h
      exact h
    have hwb : r.wb = [(BitVec.ofNat 64 r.wptr, 48 * r.wcap)] := by
      rcases wb_cases hr hp'.wcap with h | h
      · exact absurd h.1 hnz
      · exact h.2
    have hno6 : ∀ r' bb n, 6 ≤ r' → ((lDone L2 true).envAt c.k g s.data).regions[r']? = some (bb, n) →
        ∀ j < n, ∃ b' ∈ r.wb ++ r.bl, b' ≠ (BitVec.ofNat 64 r.wptr, 48 * r.wcap) ∧
          InRange b'.1 b'.2 (bb + BitVec.ofNat 64 j) := by
      intro r' bb n h6 hr'
      have := regions_lt hr'
      simp [lDone, lAfter, mk, baseRs] at this
      omega
    have hrdi : reg s1.data .rdi = (BitVec.ofNat 64 r.wptr, 48 * r.wcap).1 := by
      exact (hm.regs .rdi (.var 21) (by heavy_decide)).trans hp'.wptr
    refine (free_call he hfree rfl rfl hA hp'.rt hp'.df hm hpc rfl (lim := [(0, 0, 8)]) (sg := [])
      (by heavy_decide) (by rfl) (by heavy_decide) (by rw [hwb]; simp) hrdi (by heavy_decide)
      (by heavy_decide) hno6 (by decide) (fun _ _ hq ↦ (List.not_mem_nil hq).elim)
      (fun _ _ hq ↦ (List.not_mem_nil hq).elim) fun s2 hrt hdf hb ↦ ?_).bind
      fun _ h ↦ wfreed_final2 he hr hp hdrop h
    rw [hwb, List.singleton_append, List.erase_cons_head] at hrt
    exact ⟨hrt, hdf, hp'.wptr, hp'.wlen, hp'.wcap, hp'.prog, hp'.len, hp'.fpc, hp'.lt,
      hp'.status, fun bs h ↦ let ⟨hl, hb'⟩ := hp'.bytes bs h; ⟨hl, hb bs hl hb'⟩⟩

end

end

end ProverX64V3Clmul.Shim
