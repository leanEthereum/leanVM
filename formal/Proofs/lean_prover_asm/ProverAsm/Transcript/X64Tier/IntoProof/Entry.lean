module

public import ProverAsm.Transcript.X64Tier.IntoProof.Regions

/-!
# `into_proof`: the entry

`Ctx.at_entry`: the caller's state at the function's address is at the entry cut, its regions the
frame, `ps`, `out` and `free`'s slot (`Ctx.wf_entry`), apart from the outer memory, the slot
holding `free`. `Ctx.heap0`: the proof's `Vec` at the entry.
-/

namespace ProverAsm.Transcript.X64Tier.IntoProof

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.TranscriptTier ProverAsm.Statement.Transcript
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash

@[expose] public section

theorem entry_rs : entry.rs = rs0 := rfl

theorem entry_ro : entry.ro = [3] := rfl

/-- A range inside an apart range is apart. -/
theorem apart_sub {a b c : BitVec 64} {n k m : Nat} (h : Apart a n c m) (h1 : a.toNat ≤ b.toNat)
    (h2 : b.toNat + k ≤ a.toNat + n) : Apart b k c m := by
  unfold Apart at h ⊢
  omega

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {sponge : Sponge}
  {proof : List UInt8} {O : List (List UInt8)} {h : PsHeap} {m0 : MachineData}
  (hc : Ctx rt S σ0 sponge proof O h m0)

/-- The entry's ghosts. -/
abbrev g0 (m0 : MachineData) : Nat → BitVec 64 := entryG m0 fsz (gotLabs [freeSym])

theorem g0_17 : g0 m0 17 = rspOf m0 - BitVec.ofNat 64 80 := by
  rw [g0, entryG_low (by decide)]
  rfl

theorem g0_reg (r : Reg64) : g0 m0 r.idx = reg m0 r := by
  rw [g0, entryG_low (by cases r <;> decide)]
  exact fixedG_reg m0 fsz r

theorem g0_18 : g0 m0 18 = gotAddr freeSym := by
  unfold g0 entryG
  rw [dite_eq_left ⟨by decide, by simp [gotLabs]⟩]
  rfl

include hc

/-- The frame's bytes from RSP less 80, as `toNat`. -/
theorem Ctx.frame_toNat : (rspOf m0 - BitVec.ofNat 64 80).toNat = (rspOf m0).toNat - 80 ∧
    80 ≤ (rspOf m0).toNat ∧ (rspOf m0).toNat + 8 ≤ 2 ^ 64 := by
  have hn : intoProofStack S = 80 + S := by unfold intoProofStack; omega
  obtain ⟨h1, h2, -⟩ := hc.stack
  refine ⟨?_, by omega, h2⟩
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

/-- The stack region from RSP less `n`, as `toNat`. -/
theorem Ctx.stack_toNat : (rspOf m0 - BitVec.ofNat 64 (intoProofStack S)).toNat =
    (rspOf m0).toNat - intoProofStack S ∧ intoProofStack S = 80 + S := by
  have hn : intoProofStack S = 80 + S := by unfold intoProofStack; omega
  obtain ⟨h1, h2, -⟩ := hc.stack
  refine ⟨?_, hn⟩
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : intoProofStack S < 2 ^ 64)]
  omega

/-- The frame is apart from `ps`, `out` and the blocks, and the slot from all of them. -/
theorem Ctx.frame_aparts :
    Apart (rspOf m0 - BitVec.ofNat 64 80) 88 (reg m0 .rsi) psSize ∧
      Apart (rspOf m0 - BitVec.ofNat 64 80) 88 (reg m0 .rdi) vecSize ∧
      Apart (rspOf m0 - BitVec.ofNat 64 80) 88 (gotAddr freeSym) 8 ∧
      Apart (reg m0 .rsi) psSize (gotAddr freeSym) 8 ∧
      Apart (reg m0 .rdi) vecSize (gotAddr freeSym) 8 := by
  obtain ⟨a1, a2, -, -, -, -, -⟩ := hc.aparts
  obtain ⟨f1, f2, f3⟩ := hc.frame_toNat
  obtain ⟨s1, s2⟩ := hc.stack_toNat
  obtain ⟨-, -, hst, har⟩ := hc.got.1 freeSym (List.mem_singleton_self _)
  have hs : ∀ {c : BitVec 64} {m : Nat}, Apart (stackRegion m0 (intoProofStack S)).1
      (stackRegion m0 (intoProofStack S)).2 c m → Apart (rspOf m0 - BitVec.ofNat 64 80) 88 c m :=
    fun h' => apart_sub h' (by simp only [stackRegion]; omega) (by simp only [stackRegion]; omega)
  refine ⟨hs a2, hs a1, ?_, ?_, ?_⟩
  · unfold Apart at hst ⊢
    rw [s1] at hst
    rw [f1]
    omega
  · have := har (reg m0 .rsi, psSize) (by simp)
    dsimp only at this; unfold Apart at this ⊢; omega
  · have := har (reg m0 .rdi, vecSize) (by simp)
    dsimp only at this; unfold Apart at this ⊢; omega

/-- The callees' scratch stack below the frame is not the frame, `ps` or `out`. -/
theorem Ctx.not_scratch {p : BitVec 64} (hp : InRange (rspOf m0 - BitVec.ofNat 64 80) 88 p ∨
    InRange (reg m0 .rsi) psSize p ∨ InRange (reg m0 .rdi) vecSize p) :
    ¬InRange (rspOf m0 - BitVec.ofNat 64 (intoProofStack S)) S p := by
  obtain ⟨f1, f2, f3⟩ := hc.frame_toNat
  obtain ⟨s1, s2⟩ := hc.stack_toNat
  obtain ⟨a1, a2, -, -, -, -, -⟩ := hc.aparts
  have hst := hc.stack.1
  have hpn := hc.psNw
  have hon := hc.outNw
  unfold NoWrap at hpn hon
  unfold Apart stackRegion at a1 a2
  dsimp only at a1 a2
  rw [s1] at a1 a2
  intro hs
  rw [inRange_iff (by rw [s1]; omega), s1] at hs
  rcases hp with hp | hp | hp
  · rw [inRange_iff (by rw [f1]; omega), f1] at hp
    omega
  · rw [inRange_iff hpn] at hp
    omega
  · rw [inRange_iff hon] at hp
    omega

/-- **The entry's regions are well formed.** -/
theorem Ctx.wf_entry {k : Nat} : (entry.envAt k (g0 m0) m0).WFRo := by
  obtain ⟨f1, f2, f3⟩ := hc.frame_toNat
  obtain ⟨p1, p2, p3, p4, p5⟩ := hc.frame_aparts
  have a4 := hc.aparts.2.2.2.1
  have hpn := hc.psNw
  have hon := hc.outNw
  obtain ⟨-, hgn, -, -⟩ := hc.got.1 freeSym (List.mem_singleton_self _)
  have e17 := g0_17 (m0 := m0)
  have e4 := g0_reg (m0 := m0) .rsi
  have e5 := g0_reg (m0 := m0) .rdi
  have e18 := g0_18 (m0 := m0)
  simp only [Reg64.idx] at e4 e5
  unfold NoWrap at hpn hon hgn
  unfold Apart at p1 p2 p3 p4 p5 a4
  refine ⟨fun r b n hb => ?_, fun r b n hb i hi => ?_, fun r r' b b' n n' hr hne hb hb' => ?_⟩
  · rcases regs4 (c := entry.toCut) entry_rs hb with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ |
      ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
    · rw [e17, f1]; omega
    · rw [e4]; exact hpn
    · rw [e5]; exact hon
    · rw [e18]; exact hgn
  · show (m0.dmem.get? _).isSome
    rcases regs4 (c := entry.toCut) entry_rs hb with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ |
      ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
    · rw [e17]
      have := hc.ours_mapped (hc.ours_frame hi)
      unfold Unm at this
      simpa using this
    · rw [e4]
      have := hc.ours_mapped (ours_ps hi)
      unfold Unm at this
      simpa using this
    · rw [e5]
      have := hc.ours_mapped (ours_out hi)
      unfold Unm at this
      simpa using this
    · rw [e18]
      exact hc.got.mapped (List.mem_singleton_self _) i hi
  · have hr3 : r ≠ 3 := fun h3 => hr (by rw [h3]; exact List.mem_singleton_self _)
    rcases regs4 (c := entry.toCut) entry_rs hb with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    rcases regs4 (c := entry.toCut) entry_rs hb' with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    simp only [e17, e4, e5, e18, psSize, vecSize] at * <;> omega

/-- **At the entry cut.** -/
theorem Ctx.at_entry {k : Nat} :
    At2 k m0 fsz (Out S σ0 h m0) (Hp S σ0 h m0) entry (fun _ _ => True) (g0 m0)
      ⟨m0, Host.addrOf k⟩ := by
  have e17 := g0_17 (m0 := m0)
  have e4 := g0_reg (m0 := m0) .rsi
  have e5 := g0_reg (m0 := m0) .rdi
  have e18 := g0_18 (m0 := m0)
  simp only [Reg64.idx, g0] at e4 e5 e17 e18
  refine At2.entry2 (rest := [(4, 288), (5, 24)]) (labs := gotLabs [freeSym])
    (lw := gotWords 2 [freeSym]) (ret := 0) (ro := gotRo 2 1) hc.wf_entry
    (entryGot_words (rest := [(4, 288), (5, 24)]) (syms := [freeSym]) (ret := 0)
      (fun _ hl _ hi => hc.got.byte hl hi)) (fun r b n hb i hi => ?_) trivial
  rcases regs4 (c := entry.toCut) entry_rs hb with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ |
    ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
  · rw [e17]
    exact hc.not_out_ours (hc.ours_frame hi)
      (hc.not_scratch (.inl (inRange_self_add _ hi (by omega))))
  · rw [e4]
    exact hc.not_out_ours (ours_ps hi)
      (hc.not_scratch (.inr (.inl (inRange_self_add _ hi (by omega)))))
  · rw [e5]
    exact hc.not_out_ours (ours_out hi)
      (hc.not_scratch (.inr (.inr (inRange_self_add _ hi (by omega)))))
  · rw [e18]
    exact hc.got_not_out hi

/-- **The proof's `Vec` at the entry.** -/
theorem Ctx.heap0 : HeapAt rt σ0 h m0 [] m0.dmem (reg m0 .rsi + BitVec.ofNat 64 proofOff) proof
    σ0 h.proof := by
  have hv := hc.psAt.2.1
  refine ⟨hc.rtPre.2.1, hc.rtPre.2.2.1, hc.gotSlots, ⟨rfl, rfl⟩, fun p hp => .inl hp, fun _ _ hm => hm, hv, fun b => ?_, ?_⟩
  · simp only [List.append_nil]
    constructor
    · intro hb
      by_cases ho : b ∈ h.proof.block 1
      · exact .inr ho
      · exact .inl ⟨hb, ho⟩
    · rintro (⟨hb, -⟩ | hb)
      · exact hb
      · exact (hv.2.1 b hb).1
  · intro b hb i hi
    have hnw := (hv.2.1 b hb).2.2
    unfold NoWrap at hnw
    exact .inr (.inr (.inl ⟨b, hb, inRange_self_add _ hi (by omega)⟩))

end

end

end ProverAsm.Transcript.X64Tier.IntoProof
