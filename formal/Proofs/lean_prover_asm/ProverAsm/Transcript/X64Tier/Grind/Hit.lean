module

public import ProverAsm.Transcript.X64Tier.Grind.Loop
public meta import Elf.X64.Sym.Cfg.Call2
public meta import ProverAsm.Transcript.X64Tier.Grind.Cuts
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.Transcript.ProverStateGrind

/-!
# `grind`'s hit

After the hit batch's `first_nonce` (`afterBatch`, 275) the tag is `1`, so the walk goes to the hit
(`hit`, 391) with the nonce `x` in RDX: `grindFound` is `x` (`found_of_pb`). From the hit on,
`IN_TASK` is no region of the cuts: it is cleared, and its byte is the heap part `HIt`.
-/

namespace ProverAsm.Transcript.X64Tier.Grind

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement ProverAsm.Statement.Transcript ProverAsm.Statement.TranscriptTier
open ProverAsm.Statement.Keccak
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open ProverAsm.Statement.Commit.X64 (DispatchRt)
open NativeRustcX64.Hasher NativeProver.Transcript
open ProverX64V3Clmul.Transcript.ProverStateGrind (code)

set_option Elab.async false

sym_walk wBatch := run code (jumpTable code) cuts afterBatch.i afterBatch.S

@[expose] public section

/-- **The search finds the hit batch's nonce**: no batch before window `n` hit, the window's first
hitting task `i`, that batch's first passing nonce `x`. -/
theorem found_of_pb [Kraken.Labels] {c : Call} {n i : Nat} {x : UInt64}
    (hpend : c.sponge.pending.length ≤ 4) (hn : n < 1024)
    (hno : ∀ b < 512 * n, batchHits (tmplOf c.sponge) (posOf c.sponge)
      (grindMask Whir.queryGrindingBits) b = false)
    (hf : (List.range 512).find? (winPred c n) = some i)
    (hx : firstPassing (tmplOf c.sponge) (posOf c.sponge) ⟨BitVec.ofNat 64 ((512 * n + i) * 64)⟩
      ⟨BitVec.ofNat 64 ((512 * n + i) * 64 + 64)⟩ (grindMask Whir.queryGrindingBits) = some x) :
    grindFound c.sponge = some (LeanVM.Prover.nonceOf x.toNat) := by
  rw [grindFound_eq hpend]
  obtain ⟨hpi, hmem, hbefore⟩ := List.find?_range_eq_some.mp hf
  have hi := List.mem_range.mp hmem
  have hb : (List.range ProverAsm.Model.Transcript.batches).find? (fun b ↦ batchHits (tmplOf c.sponge) (posOf c.sponge)
      (grindMask Whir.queryGrindingBits) b) = some (512 * n + i) := by
    rw [List.find?_range_eq_some]
    refine ⟨hpi, List.mem_range.mpr (by rw [ProverAsm.Runtime.batches_eq]; omega), fun j hj => ?_⟩
    by_cases hj' : j < 512 * n
    · simp [hno j hj']
    · have := hbefore (j - 512 * n) (by omega)
      unfold winPred windowPred at this
      rwa [show 512 * n + (j - 512 * n) = j by omega] at this
  rw [hb, Option.bind_some]
  show Option.map (fun x => LeanVM.Prover.nonceOf x.toNat) (firstPassing _ _ ⟨BitVec.ofNat 64 ((512 * n + i) * 64)⟩
    ⟨BitVec.ofNat 64 ((512 * n + i) * 64 + 64)⟩ _) = _
  rw [hx]
  rfl

/-- `IN_TASK`'s byte, the hit path's heap part. -/
abbrev HIt [Kraken.Labels] (c : Call) : (Nat → BitVec 64) → BitVec 64 → Prop := fun _ a => a = c.it

/-- **At the hit** (`hit`), the nonce `x` (ghost 38): the state as at the entry, the direction flag
clear, the proof's old block as at the entry, `IN_TASK` clear, the search's nonce `x`, and the
runtime and the pool after calls that dispatch. -/
def Ph [Kraken.Labels] (c : Call) (x : UInt64) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  FsAt d.dmem (g 5) c.sponge ∧ d.df = false ∧ OldAt c d ∧ WordAt d.dmem c.it 1 0 ∧
    grindFound c.sponge = some (LeanVM.Prover.nonceOf x.toNat) ∧ g 38 = x.toBitVec ∧
    ∃ σ' lines', DispatchRt c.rt c.σ σ' c.p c.wp c.cell c.T c.sc [] lines' c.m0 d

section
variable [Host] {k : Nat} {c : Call} (he : Entry c)
include he

/-- **The hit**: after the hit batch's `first_nonce` the tag is `1`, to `hit` with its nonce. -/
theorem batch_hit (hp : Placed code k) {n i : Nat} {x : UInt64} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k c.m0 672 (Out c) NoH afterBatch (Pb c n i x) g st)
    {R : MachineState → Prop}
    (kH : ∀ g st, At2 k c.m0 672 (Out c) (HIt c) hit (Ph c x) g st → Eventually (step1 Host.exe) R st) :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨hP, hf, hx, h37, h38⟩ := hA.p
  have hP' := hP
  obtain ⟨hfs, hdf, htm, hpos, h34, hn, h32, h33, hno, hold, hrt⟩ := hP'
  have tag : ∀ {st' : MachineState} {S : SState} {s : Stop} {b : SBool} {v : Bool},
      Leaf.Holds (afterBatch.envAt k g st.data) k ⟨[(b, v),
        (.cmp .eq .W8 (.bin .and .W8 (.var 37) (.lit 1)) (.lit 0), true)], S, s⟩ st' → False :=
    fun hl => by
      have hc := hl.2.1.2.1
      simp only [SBool.eval, Sym.eval, CmpOp.apply, beq_iff_eq] at hc
      change low .W8 (BinOp.apply .and .W8 (g 37) 1#64) = low .W8 0#64 at hc
      rw [h37] at hc
      exact absurd hc (by decide)
  refine At2.walk hp hA wBatch (by simp [AllOf, Stop.RetOk])
    ⟨fun st' hl => (tag hl).elim, fun st' hl => (tag hl).elim, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  have hg17 : g 17 = rspOf c.m0 - BitVec.ofNat 64 672 := by
    rw [← hA.fixed.base, BitVec.add_sub_cancel]
  have hB := base_toNat he
  have h1 := he.stack.1
  have hb3 : (afterBatch.envAt k g st.data).regions[3]? = some (g 34, 1) := rfl
  have hs := hm.sameOutside_within hA.wf (lim := []) (by decide +kernel)
  obtain ⟨σ', lines', hrt⟩ := hrt
  have hg5 : g 5 = c.ps := hA.fixed.regs .rdi
  -- The state, writable from the hit on: a region new there.
  have hfr : Fresh2 c.m0 st'.data (Out c) hit (gOf [] (afterBatch.envAt k g st.data)) 1 := by
    intro r hr b n hb
    have hL : hit.regions (gOf [] (afterBatch.envAt k g st.data)) = [(g 17, 680), (g 5, 288)] := rfl
    rw [hL] at hb
    match r, hb with
    | 1, hb =>
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
        Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      rw [hg5]
      refine ⟨fun i hi => (hA.kept.trans (hm.kept_ro hA.wf)) _ (he.psMap i hi), he.ps_nw,
        fun r2 b2 n2 hne hb2 _ => ?_, fun _ i hi h => ?_, fun h => by cases h⟩
      · rw [hL] at hb2
        match r2, hb2 with
        | 0, hb2 =>
          simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb2
          obtain ⟨rfl, rfl⟩ := hb2
          rw [hg17]
          exact Apart.symm (frame_ps he)
        | 1, _ => exact absurd rfl hne
        | r2 + 2, hb2 => simp at hb2
      · exact he.not_out (.inr (inRange_add _ hi)) (fun h' => not_inRange_of_apart
          (Apart.symm he.stk_ps) he.ps_nw he.stk_nw hi
          (InRange.mono h' (show c.n - 672 ≤ c.n + 8 by omega))) h
    | r + 2, hb => simp at hb
  refine kH _ _ (hA.next (B := hit) (H' := HIt c) hm hpc (σ := []) (p := 1) (lim := [])
    (by decide +kernel) hfr (fun q hq => by cases hq)
    (fun q hq => by cases hq) (fun a h => ?_)
    ⟨FsAt.keep hfs hs fun _ _ h => absurd h not_inLim_nil, hm.df.trans hdf,
      fun q hq => (hs q not_inLim_nil).trans (hold q hq), ?_,
      found_of_pb (FsAt.count_le he.fs) hn hno hf hx, h38, σ', lines',
      hrt.keep (hm.kept_ro hA.wf) hs (fun _ h => absurd h not_inLim_nil)
        fun _ _ _ _ h => absurd h not_inLim_nil⟩)
  · rcases h with h | h
    · rw [List.append_nil] at h
      rcases inLim_cons h with h | h
      · exact .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel) h)
      · have h' := inLim_single (r := 3) (lo := 0) (hi := 1) hb3 (by
          unfold NoWrap; have := (g 34).isLt; omega) h
        obtain ⟨j, hj, rfl⟩ := InRange.exists h'
        obtain rfl : j = 0 := by omega
        exact .inr (by rw [BitVec.add_zero, h34])
    · exact h.elim
  · -- `IN_TASK` as at `afterBatch`, cleared there.
    have hfw : findWrite 3 0 wBatch.S2.mem = none := by decide +kernel
    have hk := hA.m.known ⟨3, 0, 1, .lit 0⟩ (by decide +kernel) 0 (by decide)
    refine ProverAsm.Runtime.wordAt_of_digits (by decide) fun i hi => ?_
    obtain rfl : i = 0 := by omega
    have e : (afterBatch.envAt k g st.data).base 3 = c.it := h34
    have := hm.mem 3 (g 34) 1 rfl 0 (by decide)
    rw [show g 34 = (afterBatch.envAt k g st.data).base 3 from rfl] at this
    rw [← e, this]
    unfold memByte
    rw [hfw]
    exact hk

end

end

end ProverAsm.Transcript.X64Tier.Grind
