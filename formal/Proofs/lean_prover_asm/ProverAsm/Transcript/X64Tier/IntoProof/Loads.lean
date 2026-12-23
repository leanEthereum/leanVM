module

public import ProverAsm.Transcript.X64Tier.IntoProof.Walks

/-!
# `into_proof`: the words the walks load

`ps`'s last 24 bytes, the openings' `Vec`, are as at the entry at every cut (`Ctx.psTail`): they are
neither the frame's dirty range, nor the outer memory, nor unmapped. Their words are the openings'
capacity, pointer and count (`Ctx.load_264`, `load_272`, `load_280`), as are an opening's header's
words (`Ctx.load_hdr`).
-/

namespace ProverAsm.Transcript.X64Tier.IntoProof

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.TranscriptTier ProverAsm.Statement.Transcript
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash

@[expose] public section

/-- A word's value is below `2 ^ 64`. -/
theorem wordOf_lt (d : DataMem) (a : BitVec 64) : wordOf d a 8 < 2 ^ 64 := by
  unfold wordOf
  simp only [List.range_succ, List.range_zero, List.map_append, List.map_nil, List.map_cons,
    List.sum_append, List.sum_cons, List.sum_nil, List.nil_append]
  have : ∀ i, ((d.get? (a + BitVec.ofNat 64 i)).getD 0).toNat < 256 := fun i => UInt8.toNat_lt _
  have h0 := this 0; have h1 := this 1; have h2 := this 2; have h3 := this 3
  have h4 := this 4; have h5 := this 5; have h6 := this 6; have h7 := this 7
  omega

/-- An 8-byte load of a word `v` is `v`. -/
theorem load_eq {env : Env} [Kraken.Labels] {r off : Nat} {v : Nat}
    (h : wordOf env.mem0 (env.base r + BitVec.ofNat 64 off) 8 = v) :
    env.load r off 8 = BitVec.ofNat 64 v := by
  apply BitVec.eq_of_toNat_eq
  rw [load_toNat, h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (h ▸ wordOf_lt _ _)]

theorem add_off (a : BitVec 64) (o p : Nat) :
    a + BitVec.ofNat 64 o + BitVec.ofNat 64 p = a + BitVec.ofNat 64 (o + p) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

/-- Region 1's base is ghost 4, for a cut whose regions begin with `rs0`. -/
theorem base1 [Kraken.Labels] {c : Cut} (hc : c.rs.take 2 = [(17, 88), (4, 288)]) {k : Nat} [Host]
    {g : Nat → BitVec 64} {d : MachineData} : (c.envAt k g d).base 1 = g 4 := by
  have : c.rs[1]? = some (4, 288) := by
    have := congrArg (·[1]?) hc
    simpa using this
  show ((c.regions g)[1]?.map (·.1)).getD 0 = _
  rw [Cut.regions_get, this]
  rfl

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {sponge : Sponge}
  {proof : List UInt8} {O : List (List UInt8)} {h : PsHeap} {m0 : MachineData}
  (hc : Ctx rt S σ0 sponge proof O h m0)

include hc

/-- The openings' `Vec`'s words in memory that agrees with the entry's on them. -/
theorem Ctx.psTail {d : DataMem}
    (hag : ∀ i < 24, d.get? (reg m0 .rsi + BitVec.ofNat 64 (264 + i)) =
      m0.dmem.get? (reg m0 .rsi + BitVec.ofNat 64 (264 + i))) :
    wordOf d (reg m0 .rsi + BitVec.ofNat 64 264) 8 = h.openings.cap.toNat ∧
      wordOf d (reg m0 .rsi + BitVec.ofNat 64 272) 8 = h.openings.ptr.toNat ∧
      wordOf d (reg m0 .rsi + BitVec.ofNat 64 280) 8 = O.length := by
  obtain ⟨⟨-, w1⟩, ⟨-, w2⟩, ⟨-, w3⟩, -⟩ := hc.psAt.2.2.1
  have e : ∀ o, o + 8 ≤ 24 → wordOf d (reg m0 .rsi + BitVec.ofNat 64 (264 + o)) 8 =
      wordOf m0.dmem (reg m0 .rsi + BitVec.ofNat 64 (264 + o)) 8 := fun o ho =>
    wordOf_congr fun i hi => by rw [add_off, Nat.add_assoc]; exact hag (o + i) (by omega)
  refine ⟨?_, ?_, ?_⟩
  · rw [show (264 : Nat) = 264 + 0 from rfl, e 0 (by omega)]
    simpa [openingsOff] using w1
  · rw [show (272 : Nat) = 264 + 8 from rfl, e 8 (by omega), ← add_off]
    simpa [openingsOff] using w2
  · rw [show (280 : Nat) = 264 + 16 from rfl, e 16 (by omega), ← add_off]
    simpa [openingsOff] using w3

end

end

end ProverAsm.Transcript.X64Tier.IntoProof
