module

public import ProverAsm.Transcript.X64Tier.DuplexHead
public import ProverAsm.Transcript.X64Tier.DuplexMid

/-!
# `FiatShamirState::duplex` of the x86v3clmul tier meets its contract

**`duplex_raw_correct`**: the ingested `duplex(out, fs)`, placed, meets `DuplexRawSpec`
(`DuplexRawCorrect`): from its entry, with the stack, the round constants, a state with any lanes at
RSI and 24 bytes at RDI as `DuplexRawPre` asks, it returns with the permutation of the lanes, nothing
waiting and the ground kept at RSI and the challenge of the permutation's output at RDI, having
written only them and its scratch stack, the callee-saved registers and the direction flag kept.
`keccak_f` is inlined: `duplex` calls nothing.

**`duplex_correct`**: so it meets `DuplexSpec` (`DuplexCorrect`), its case of a sponge's state
(`duplexSpec_of_raw`).

The run, by its cuts (`Duplex.node`): the prologue's walk to the loop's head (`entry_edge`), then
from each cut the walk to the next, a round further (`round_edge`), until the last turn's second
round and the epilogue return (`exit_post`, from `exitS`); `Cfg.spec` chains them by the rounds
left.
-/

namespace ProverAsm.Transcript.X64Tier.Duplex

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Statement.Transcript ProverAsm.Statement.TranscriptTier
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open ProverX64V3Clmul.Transcript.FiatShamirStateDuplex (code)

public section

theorem node_even (q : Nat) : node (2 * q) = head q := by
  simp [node]

theorem node_odd (q : Nat) : node (2 * q + 1) = mid q := by
  simp only [node, Nat.mul_add_mod_self_left, Nat.reduceMod, one_ne_zero, ↓reduceIte]
  congr 1
  omega

section
variable [Host] {k : Nat} {ground : Option E} {lanes : KeccakState} {n : Nat} {m0 : MachineData}

/-- **From a cut**: the machine returns, or reaches the next cut, a round further. -/
theorem node_step (hp : Placed code k) (hpre : DuplexRawPre ground lanes n m0) {j : Nat}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At k m0 296 (node j) Xd (Fact lanes j) g st) :
    Eventually (step1 Host.exe) (fun st' => Done ground lanes m0 st' ∨ ∃ j' g',
      At k m0 296 (node j') Xd (Fact lanes j') g' st' ∧ 24 - j' < 24 - j) st := by
  have hj := hA.p.1
  obtain ⟨q, rfl | rfl⟩ : ∃ q, j = 2 * q ∨ j = 2 * q + 1 := ⟨j / 2, by omega⟩
  · rw [node_even] at hA
    refine At.walk hp hA (runH q (by omega)) (by simp [AllOf, Stop.RetOk])
      ⟨fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
    have h := round_edge (A := head q) (B := mid q) (S := outH q) (σ := σH q) rfl rfl rfl rfl hpre
      hA hm hpc (chkH q (by omega)) (by omega)
    rw [← node_odd] at h
    exact .done _ (.inr ⟨_, _, h, by omega⟩)
  · rw [node_odd] at hA
    by_cases hq : q < 11
    · refine At.walk hp hA (runM q hq) (by simp [AllOf, Stop.RetOk])
        ⟨fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
      have h := round_edge (A := mid q) (B := head (q + 1)) (S := outM q) (σ := σM q) rfl rfl rfl
        rfl hpre hA hm hpc (chkM q hq) (by omega)
      rw [← node_even, show 2 * q + 1 + 1 = 2 * (q + 1) by omega] at h
      exact .done _ (.inr ⟨_, _, h, by omega⟩)
    · obtain rfl : q = 11 := by omega
      exact walk_then hp runX hA.wf (by simp [AllOf, Stop.RetOk]) hA.pc (match_exitS hA.m)
        ⟨fun st' ⟨hm, _, hpc⟩ => .done _ (.inl (exit_post hpre hA hm hpc chkX)), trivial⟩

/-- **`duplex` meets its contract on raw lanes.** -/
theorem duplex_raw_spec (hp : Placed code k) : DuplexRawSpec := by
  intro ground lanes n m0 hpre
  have hl : Kraken.label! duplexSym = Host.addrOf k := hp.label (j := 0) rfl
  rw [hl]
  have hA : At k m0 296 entry Xd (fun _ _ => True) (fixedG m0 296) ⟨m0, Host.addrOf k⟩ :=
    At.entry (wf_entry hpre).toWFRo trivial
  refine At.walk hp hA runE (by simp [AllOf, Stop.RetOk]) ⟨fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
  have h0 : At k m0 296 (node 0) Xd (Fact lanes 0) _ st' := entry_edge hpre hA hm hpc chkE
  exact Cfg.spec (node := node) (X := fun _ => Xd) (fact := Fact lanes) (μ := fun j _ _ => 24 - j)
    (fun _ _ _ h => node_step hp hpre h) h0

omit [Host] in
/-- **`DuplexSpec` is `DuplexRawSpec`'s case** of a sponge's state: its ground, its input's lanes,
its count. -/
theorem duplexSpec_of_raw [Host] (h : DuplexRawSpec) : DuplexSpec := by
  intro sponge m0 hpre
  have hr := h sponge.ground (duplexInput sponge) sponge.pending.length m0
    ⟨hpre.1, hpre.2.1, hpre.2.2.1, FsAt.raw hpre.2.2.2.1, hpre.2.2.2.2⟩
  simp only [DuplexPost, duplexed_eq]
  exact hr

/-- **`duplex` meets its contract.** -/
theorem duplex_spec (hp : Placed code k) : DuplexSpec := duplexSpec_of_raw (duplex_raw_spec hp)

end

/-- **`duplex`'s ingested code, placed, meets its contract on raw lanes.** -/
theorem duplex_raw_correct (k : Nat) : DuplexRawCorrect (fun [Host] => Placed code k) :=
  fun hp => duplex_raw_spec hp

/-- **`duplex`'s ingested code, placed, meets its contract.** -/
theorem duplex_correct (k : Nat) : DuplexCorrect (fun [Host] => Placed code k) :=
  fun hp => duplex_spec hp

end

end ProverAsm.Transcript.X64Tier.Duplex
