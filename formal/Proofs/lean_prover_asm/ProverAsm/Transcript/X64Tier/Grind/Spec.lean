module

public import ProverAsm.Transcript.X64Tier.Grind.Reserve
import ProverAsm.Heavy

/-!
# `ProverState::grind` of the x86v3clmul tier meets its contract

`grind_spec`: from the entry (`entry_win`) the window loop (`loop_spec`), each window scanned on
the calling thread or dispatched to its join (`join_spec`); after the last window with no hit the
return with AL `1` (`miss_exit`); at the first hitting window `first_nonce` on its first hitting
batch (`join_call`), the hit (`batch_hit`, `hit_join`), the nonce bound into the state
(`join1_ground`), the challenge kept as the ground (`ground_spec`), the proof's block grown if it has
fewer than 24 bytes free (`reserve_leaf`), and the nonce sent (`push_exit`).

The window's dispatch, from `disp` to `joinW`, is the hypothesis `DispStep`.
-/

namespace ProverAsm.Transcript.X64Tier.Grind

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement ProverAsm.Statement.Transcript ProverAsm.Statement.TranscriptTier
open ProverAsm.Statement.Keccak
open ProverX64V3Clmul.Transcript.ProverStateGrind (code)
open ProverX64V3Clmul.Mle.FillTab (inTaskTlsIndex inTaskDtpoff)

@[expose] public section

/-- **The window's dispatch of a call `c`**: from `disp` in window `n`, with two threads or more,
the run reaches `joinW` with window `n`'s facts (`Pj`), or `grind`'s end (`Done`). -/
def DispStep [Host] (k : Nat) (c : Call) : Prop :=
  ∀ n g st, At2 k c.m0 672 (Out c) NoH disp (fun g d => Pl c n g d ∧ 2 ≤ c.T) g st →
    (∀ g st, At2 k c.m0 672 (Out c) NoH joinW (Pj c n) g st → Eventually (step1 Host.exe) (Done c) st) →
    Eventually (step1 Host.exe) (Done c) st

section
variable [Host] {k : Nat} {c : Call} (he : Entry c)
include he

/-- **From the hit to `grind`'s return**: the hit path to `ground`, then `push` with room or after
the proof's growth, and the return with the nonce sent. -/
theorem hit_done (hp : Placed code k) (hD : DuplexSpec) (hR : ReserveSpec c.rt c.S) {x : UInt64}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k c.m0 672 (Out c) (HIt c) hit (Ph c x) g st) :
    Eventually (step1 Host.exe) (Done c) st :=
  have kP : ∀ g st, At2 k c.m0 672 (Out c) (HIt c) push (Pp c x) g st →
      Eventually (step1 Host.exe) (Done c) st := fun _ _ hP => push_exit he hp hP
  hit_join he hp hD hA fun _ _ hJ => join1_ground he hp hD hJ fun _ _ hG =>
    ground_spec he hp hG (reserve_leaf he hp hR hG (fun _ h => .inr h) kP) kP

/-- **From window `n`'s join to `grind`'s return**: the next window (`kW`), the return with no
nonce after the last, or the hit path from the window's first hitting batch. -/
theorem join_done (hp : Placed code k) (hD : DuplexSpec) (hFN : FirstNonceSpec) (hR : ReserveSpec c.rt c.S)
    {n : Nat} {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k c.m0 672 (Out c) NoH joinW (Pj c n) g st)
    (kW : ∀ g st, At2 k c.m0 672 (Out c) NoH win (Pw c (n + 1)) g st → Eventually (step1 Host.exe) (Done c) st) :
    Eventually (step1 Host.exe) (Done c) st :=
  join_spec he hp hA kW (fun hmiss st' hl => .done _ (miss_exit he hA hmiss st' hl))
    fun _ hf _ hl => (join_call he hFN hA hf hl).bind fun _ ⟨_, _, hB⟩ =>
      batch_hit he hp hB fun _ _ hH => hit_done he hp hD hR hH

end

/-- **`grind` meets its contract** on the placed code, given its callees' contracts and the
window's dispatch (`DispStep`), with `IN_TASK`'s `tls_index` and `@DTPOFF` at their labels, for a
runtime whose live blocks have a byte each (`LivePos`), as `DispatchRt.trans` asks.

`LivePos σ` is a pending user decision, not a fact of the code: decision 2 in
`docs/ai/prover-fv/user-decisions-b.md` ("live heap blocks are never empty"), `LiveMapped`'s `0 < b.2`, recommended
together with decision 5 (the strict end bound `a.toNat + n < 2^64`). Once the user rules, `GrindPre` gives it. -/
theorem grind_spec [Host] {k : Nat} (hp : Placed code k) (rt : Runtime) (S : Nat) (tb cell : BitVec 64)
    (off : Nat) (hC : GrindCallees rt S tb cell off)
    (hK : ∀ c : Call, Entry c → LivePos c.σ → DispStep k c) :
    ∀ σ T p wp (sc : Commit.X64.Scratches) sponge proof openings h, sc.tbs 0 = tb → sc.off = off →
      -- Pending user decision 2 (`LiveMapped`'s `0 < b.2`, with decision 5's strict end bound); see the docstring.
      (hpos : LivePos σ) →
      SpecOrStop (Kraken.label! grindSym)
        (GrindPre rt S tb cell (addrOf inTaskTlsIndex) (addrOf inTaskDtpoff) σ T p wp sc sponge proof openings h)
        (GrindPost rt S tb cell (addrOf inTaskDtpoff) σ T p wp sc sponge proof openings h) := by
  obtain ⟨-, hD, hFN, -, hT, hplt, -, -, hR⟩ := hC
  intro σ T p wp sc sponge proof openings h _ _ hpos m0 hpre
  have hl : Kraken.label! grindSym = Host.addrOf k := hp.label (j := 0) rfl
  rw [hl]
  have he := Entry.of_pre hpre
  exact entry_win he hp hD hT hplt rfl rfl
    (loop_spec he hp hFN (fun n g st hA kN => hK _ he hpos n g st hA kN)
      (fun _ _ _ hJ kW => join_done he hp hD hFN hR hJ kW) 0)

#guard_axioms grind_spec

end

end ProverAsm.Transcript.X64Tier.Grind
