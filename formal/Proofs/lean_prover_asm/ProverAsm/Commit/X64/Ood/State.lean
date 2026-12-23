module

public import Bridge.ProverAsm.Statement.Commit.X64
public import Bridge.ProverAsm.Statement.TranscriptTier.Layout
public import ProverAsm.Bus.X64.Kit

/-!
# `ood_sample`'s `ProverState` as the transcript tier's

`OodPre` states the `ProverState` at `ps` by its fields: a state of the sponge (`Transcript.X64.StateAt`), the
proof's bytes in the live block of `cap0` bytes at `buf` (`ProofBytesAt`), the openings' `Vec` empty. The
transcript tier's callees (`sample_vec`) take it as `TranscriptTier.ProverStateAt` over the heap `heap0`: the
proof's `Vec` of capacity `cap0` at `buf`, the openings' of capacity `0`, no opening (`ps_at`).
-/

namespace ProverAsm.Commit.X64.Ood

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit
open ProverAsm.Statement.Commit.X64 ProverAsm.Statement.TranscriptTier
open LeanVM.Parameters LeanVM.Prover LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile

@[expose] public section

/-- The `ProverState`'s heap at the start: the proof's `Vec` of capacity `cap0` at `buf`, the openings' `Vec` of
capacity `0` at `p`, no opening. -/
def heap0 (buf : BitVec 64) (cap0 : Nat) (p : Nat) : PsHeap :=
  ⟨⟨BitVec.ofNat 64 cap0, buf⟩, ⟨0, BitVec.ofNat 64 p⟩, []⟩

/-- Byte `o + k` of `a`, as `off a o` then `k`. -/
theorem off_add (a : BitVec 64) (o k : Nat) : a + BitVec.ofNat 64 o + BitVec.ofNat 64 k = off a (o + k) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

/-- The heap's blocks: the proof's block, none for capacity `0`. -/
theorem heap0_blocks (buf : BitVec 64) {cap0 : Nat} (hc : cap0 < 2 ^ 63) (hc0 : 0 < cap0) (p : Nat) :
    (heap0 buf cap0 p).blocks = [(buf, cap0)] := by
  have hne : BitVec.ofNat 64 cap0 ≠ 0 := fun h => by
    have := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
    simp at this
    omega
  simp only [heap0, PsHeap.blocks, VecHdr.block, hne, ↓reduceIte, List.flatMap_nil, List.append_nil,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show cap0 < 2 ^ 64 by omega), Nat.one_mul]

/-- A block of the heap: the proof's. -/
theorem mem_heap0_blocks (buf : BitVec 64) {cap0 : Nat} (hc : cap0 < 2 ^ 63) (p : Nat) {b : Region}
    (hb : b ∈ (heap0 buf cap0 p).blocks) : b = (buf, cap0) := by
  by_cases h0 : cap0 = 0
  · subst h0
    simp [heap0, PsHeap.blocks, VecHdr.block] at hb
  · rw [heap0_blocks buf hc (Nat.pos_of_ne_zero h0)] at hb
    exact List.mem_singleton.mp hb

section
variable [Kraken.Labels]

/-- **`OodPre`'s stack is not empty at `prove_execution`'s site**: the stack is `commit_keeping`'s message, of
`nLanes · 2^(logN - 6)` words with `1 ≤ nLanes` (`CommitPre`); a power of two is at least `1`, whatever
`logN - 6` is, so the message has a word. -/
theorem msg_pos {rt : Runtime} {S : Nat} {σ : RtState} {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches}
    {loc : CommitLoc} {msg : List K} {m : MachineData} (h : CommitPre rt S σ T pool wp cell sc loc msg m) :
    1 ≤ msg.length := by
  obtain ⟨nLanes, hlen, h1, -⟩ := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  rw [hlen]
  exact Nat.mul_le_mul h1 (Nat.one_le_two_pow)

/-- **The `ProverState` at the start is the transcript tier's**: from `OodPre`, with the openings' pointer `p`. -/
theorem ps_at {rt : Runtime} {S : Nat} {σ : RtState} {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches}
    {sponge : Sponge} {proof : List UInt8} {buf : BitVec 64} {cap0 : Nat} {stack : List K} {m : MachineData}
    (h : OodPre rt S σ T pool wp cell sc proveOodLoc sponge proof buf cap0 stack m) {p : Nat}
    (hp : UsizeAt m.dmem (off (proveOodLoc.ps m) 272) p) :
    ProverStateAt σ m.dmem (proveOodLoc.ps m) sponge proof [] (heap0 buf cap0 p) := by
  obtain ⟨-, -, -, hRt, -, -, -, -, -, hst, -, ⟨cap, hcap, hptr, hlen, hle, hc63, -, -, hbytes⟩, hcap0, h264, -,
    h280, hlive, -, -, -, -, -, -, -, -, ⟨hreg, hpw⟩, -⟩ := h
  have hcc : cap = cap0 :=
    (Bus.X64.wordAt_of_usizeAt hcap).2.symm.trans (Bus.X64.wordAt_of_usizeAt hcap0).2
  subst hcc
  have hcn : (BitVec.ofNat 64 cap).toNat = cap := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hm := hRt.2.2.1.2.2 _ hlive
  set a := proveOodLoc.ps m
  refine ⟨hst, ⟨⟨?_, ?_, ?_, by show proof.length ≤ (BitVec.ofNat 64 cap).toNat; rw [hcn]; exact hle⟩,
    fun b hb => ?_, hbytes⟩, ⟨?_, ?_, ?_, Nat.le_refl _⟩, fun b hb => ?_, rfl,
    fun i hi => absurd hi (Nat.not_lt_zero _), ?_⟩
  · show WordAt m.dmem (off a 240) 8 (BitVec.ofNat 64 cap).toNat
    rw [hcn]; exact Bus.X64.wordAt_of_usizeAt hcap0
  · rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, off_add]
    exact Bus.X64.wordAt_of_usizeAt hptr
  · rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, off_add]
    exact Bus.X64.wordAt_of_usizeAt hlen
  · simp only [heap0, VecHdr.block] at hb
    by_cases hc : BitVec.ofNat 64 cap = 0
    · simp [hc] at hb
    · simp only [hc, ↓reduceIte, List.mem_singleton] at hb
      subst hb
      rw [Nat.one_mul, hcn]
      exact ⟨hlive, hm.1, hm.2.1⟩
  · show WordAt m.dmem (a + BitVec.ofNat 64 264) 8 (0 : BitVec 64).toNat
    exact Bus.X64.wordAt_of_usizeAt h264
  · rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, off_add]
    show WordAt m.dmem (off a 272) 8 (BitVec.ofNat 64 p).toNat
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hp.1]
    exact Bus.X64.wordAt_of_usizeAt hp
  · rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, off_add]
    exact Bus.X64.wordAt_of_usizeAt h280
  · simp [heap0, VecHdr.block] at hb
  · -- the structure and the proof's block: the first two of the arguments' regions
    have hps : (a, 288) ∈ proveOodLoc.regions m buf cap stack.length ++ tableRegions oodTables ++
        vtableRegions (dispatchVtables (mleEvalVtables ++ fillEqVtables)) ++
        [(TranscriptTier.rcAddr, TranscriptTier.rcSize)] ++ [(sc.tbs 0 + addrOf inTaskDtpoffLabel, 1)] ++
          tlsIndexRegions [addrOf inTaskTlsIndexLabel, addrOf workerIdTlsIndexLabel] := by
      simp [OodLoc.regions, a]
    have hbuf : (buf, cap) ∈ proveOodLoc.regions m buf cap stack.length ++ tableRegions oodTables ++
        vtableRegions (dispatchVtables (mleEvalVtables ++ fillEqVtables)) ++
        [(TranscriptTier.rcAddr, TranscriptTier.rcSize)] ++ [(sc.tbs 0 + addrOf inTaskDtpoffLabel, 1)] ++
          tlsIndexRegions [addrOf inTaskTlsIndexLabel, addrOf workerIdTlsIndexLabel] := by
      simp [OodLoc.regions]
    have hap : Apart a 288 buf cap := by
      have := List.pairwise_cons.mp hpw
      exact this.1 _ (List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self))
    by_cases hc0 : cap = 0
    · subst hc0
      have hb : (heap0 buf 0 p).blocks = [] := by simp [heap0, PsHeap.blocks, VecHdr.block]
      rw [hb]
      exact ⟨fun r hr => by rw [List.mem_singleton] at hr; subst hr; exact (hreg _ hps).1.1, List.pairwise_singleton _ _⟩
    · rw [heap0_blocks buf hc63 (Nat.pos_of_ne_zero hc0)]
      refine ⟨fun r hr => ?_, List.pairwise_pair.mpr hap⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact (hreg _ hps).1.1
      · exact (hreg _ hbuf).1.1

end

end

end ProverAsm.Commit.X64.Ood
