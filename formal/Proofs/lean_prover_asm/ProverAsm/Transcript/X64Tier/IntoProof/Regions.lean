module

public import ProverAsm.Transcript.X64Tier.IntoProof.Env

/-!
# `into_proof`: the cuts' regions

`regs4`, `regs5`: the regions of a cut with `rs0` (the frame, `ps`, `out`, `free`'s slot) and of
one with an element after them. `fresh4`: a cut's element is new at an edge (`Fresh2`) when it is
data memory, does not wrap, has no byte of the function's own memory (nor of the slot, when it is
written) and is outer memory or was not data memory at the entry (it is born).
-/

namespace ProverAsm.Transcript.X64Tier.IntoProof

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.TranscriptTier ProverAsm.Statement.Transcript
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash

@[expose] public section

theorem regs4 {c : Cut} (hc : c.rs = rs0) {g : Nat → BitVec 64} {r : Nat} {b : BitVec 64}
    {n : Nat} (h : (c.regions g)[r]? = some (b, n)) :
    (r = 0 ∧ b = g 17 ∧ n = 88) ∨ (r = 1 ∧ b = g 4 ∧ n = 288) ∨ (r = 2 ∧ b = g 5 ∧ n = 24) ∨
      (r = 3 ∧ b = g 18 ∧ n = 8) := by
  rw [Cut.regions_get, hc] at h
  match r, h with
  | 0, h => simp [rs0] at h; exact .inl ⟨rfl, h.1.symm, h.2.symm⟩
  | 1, h => simp [rs0] at h; exact .inr (.inl ⟨rfl, h.1.symm, h.2.symm⟩)
  | 2, h => simp [rs0] at h; exact .inr (.inr (.inl ⟨rfl, h.1.symm, h.2.symm⟩))
  | 3, h => simp [rs0] at h; exact .inr (.inr (.inr ⟨rfl, h.1.symm, h.2.symm⟩))
  | r + 4, h => simp [rs0] at h

theorem regs5 {c : Cut} {v sz : Nat} (hc : c.rs = rs0 ++ [(v, sz)]) {g : Nat → BitVec 64}
    {r : Nat} {b : BitVec 64} {n : Nat} (h : (c.regions g)[r]? = some (b, n)) :
    (r = 0 ∧ b = g 17 ∧ n = 88) ∨ (r = 1 ∧ b = g 4 ∧ n = 288) ∨ (r = 2 ∧ b = g 5 ∧ n = 24) ∨
      (r = 3 ∧ b = g 18 ∧ n = 8) ∨ (r = 4 ∧ b = g v ∧ n = sz) := by
  rw [Cut.regions_get, hc] at h
  match r, h with
  | 0, h => simp [rs0] at h; exact .inl ⟨rfl, h.1.symm, h.2.symm⟩
  | 1, h => simp [rs0] at h; exact .inr (.inl ⟨rfl, h.1.symm, h.2.symm⟩)
  | 2, h => simp [rs0] at h; exact .inr (.inr (.inl ⟨rfl, h.1.symm, h.2.symm⟩))
  | 3, h => simp [rs0] at h; exact .inr (.inr (.inr (.inl ⟨rfl, h.1.symm, h.2.symm⟩)))
  | 4, h => simp [rs0] at h; exact .inr (.inr (.inr (.inr ⟨rfl, h.1.symm, h.2.symm⟩)))
  | r + 5, h => simp [rs0] at h

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ0 : RtState} {sponge : Sponge}
  {proof : List UInt8} {O : List (List UInt8)} {h : PsHeap} {m0 : MachineData}

/-- **A cut's element new at an edge.** -/
theorem Ctx.fresh4 (hc : Ctx rt S σ0 sponge proof O h m0) {B : Cut2} {v sz : Nat}
    (hrs : B.rs = rs0 ++ [(v, sz)]) (hborn : 4 ∈ B.born) (hro3 : 3 ∈ B.ro)
    {g' : Nat → BitVec 64} {d : MachineData} (h17 : g' 17 = rspOf m0 - BitVec.ofNat 64 80)
    (h4 : g' 4 = reg m0 .rsi) (h5 : g' 5 = reg m0 .rdi) (hpos : 0 < sz)
    (hmap : Mapped d.dmem (g' v) sz) (hnw : NoWrap (g' v) sz)
    (hours : ∀ i < sz, ¬Ours S m0 (g' v + BitVec.ofNat 64 i))
    (hgot : 4 ∉ B.ro → Apart (g' v) sz (g' 18) 8)
    (hout : ∀ i < sz, Out S σ0 h m0 (g' v + BitVec.ofNat 64 i) ∨
      m0.dmem.get? (g' v + BitVec.ofNat 64 i) = none) :
    Fresh2 m0 d (Out S σ0 h m0) B g' 4 := by
  intro r hr b n hb
  rcases regs5 (c := B.toCut) hrs hb with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ |
    ⟨rfl, rfl, rfl⟩ <;> try omega
  refine ⟨hmap, hnw, fun r2 b2 n2 hne hb2 hro => ?_, fun h => absurd hborn h, fun _ => hout⟩
  rcases regs5 (c := B.toCut) hrs hb2 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, -⟩
  · exact apart_by (fun p => ¬Ours S m0 p) hpos (by omega) hours fun j hj hn => hn (by
      rw [h17]; exact hc.ours_frame hj)
  · exact apart_by (fun p => ¬Ours S m0 p) hpos (by omega) hours fun j hj hn => hn (by
      rw [h4]; exact ours_ps hj)
  · exact apart_by (fun p => ¬Ours S m0 p) hpos (by omega) hours fun j hj hn => hn (by
      rw [h5]; exact ours_out hj)
  · exact hgot (hro.resolve_right fun h3 => h3 hro3)
  · exact absurd rfl hne

end

end

end ProverAsm.Transcript.X64Tier.IntoProof
