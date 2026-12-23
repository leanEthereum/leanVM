module

public import ProverX64V3Clmul.KeccakGkr.Prove.TailLoopExit

/-!
# Facts for `prove_layer`'s call (x86-64)

- `witnessMAt_move`: the witness in a later memory, its read bytes kept;
- `frame_regions`: pieces of the frame's region and blocks of the run, a transcript call's regions;
- `claimBlocks_vecBl`: a claim's blocks as its two `Vec`s' (`vecBl`);
- `prov_outT`: a byte the run may hand out is outer memory or was unmapped at the entry.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier LeanVM.Protocol.Compile
open ProverAsm.Statement (VecAt NatAt SliceAt ElemsAt at')

public section

section
variable {R R' : BitVec 64 → Prop} {d d' : DataMem}

/-- A `Vec` in a later memory: its header's numbers and its elements moved. -/
theorem vecAt_move {α : Type} {size align : Nat} {elem elem' : DataMem → BitVec 64 → α → Prop}
    {a : BitVec 64} {xs : List α} (h : VecAt R size align elem d a xs)
    (hm : ∀ p, R p → (d.get? p).isSome → R' p ∧ d'.get? p = d.get? p)
    (he : ∀ p x, elem d p x → elem' d' p x) : VecAt R' size align elem' d' a xs := by
  obtain ⟨cap, ptr, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  exact ⟨cap, ptr, natAt_move' h1 hm, natAt_move' h2 hm, natAt_move' h3 hm, h4, h5, h6, h7, h8,
    fun i hi ↦ he _ _ (h9 i hi)⟩

/-- An extent in a later memory. -/
theorem extentAt_move {a : BitVec 64} {e : ProverAsm.Model.KeccakGkr.Witness.Extent}
    (h : ExtentAt R d a e) (hm : ∀ p, R p → (d.get? p).isSome → R' p ∧ d'.get? p = d.get? p) :
    ExtentAt R' d' a e :=
  ⟨vecAt_move h.1 hm fun _ _ hx ↦ natAt_move' hx hm, natAt_move' h.2.1 hm, natAt_move' h.2.2 hm⟩

/-- **The witness in a later memory**, its read bytes kept. -/
theorem witnessMAt_move {a : BitVec 64} {w : ProverAsm.Model.KeccakGkr.Witness.WitnessM}
    (h : WitnessMAt R d a w) (hm : ∀ p, R p → (d.get? p).isSome → R' p ∧ d'.get? p = d.get? p) :
    WitnessMAt R' d' a w := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨vecAt_move h1 hm fun _ _ hx ↦ extentAt_move hx hm, ?_, natAt_move' h3 hm,
    natAt_move' h4 hm, natAt_move' h5 hm⟩
  revert h2
  cases w.padding with
  | none => exact fun h2 ↦ natAt_move' h2 hm
  | some e => exact fun h2 ↦ extentAt_move h2 hm

end

/-- A claim's blocks are its two `Vec`s' blocks. -/
theorem claimBlocks_vecBl (g : Nat → BitVec 64) :
    claimBlocks (lastPb g) (lastWb g) = vecBl (g 70) (g 71) ++ vecBl (g 72) (g 73) := by
  have e0 : ∀ x : BitVec 64, x.toNat = 0 ↔ x = 0 :=
    fun x ↦ ⟨fun h ↦ BitVec.eq_of_toNat_eq h, fun h ↦ by rw [h]; rfl⟩
  simp only [claimBlocks, lastPb, lastWb, vecBl, vecBlock, e0]

variable [Kraken.Labels] {c : Call}

/-- A byte the run may hand out is outer memory, or was not data memory at the entry. -/
theorem prov_outT {p : BitVec 64} (hp : Prov c p) : OutT c p ∨ Unm c.m0 p := by
  rcases hp with h | h | h | h
  · exact .inl (.inl (.inl h))
  · exact .inr h
  · exact .inl (.inl (.inr (.inr (.inr (.inr h)))))
  · exact .inl (.inr h)

/-- **A transcript call's regions**: pieces of the frame's region, pairwise apart, and blocks of
the run. -/
theorem frame_regions (he : Entry c) {lines : Nat → BitVec 64 × Nat} {bl : List Region}
    {sp : Sponge} {pf : List UInt8} {pv : VecHdr} {σc : RtState} {d : MachineData}
    (hrun : RunT c lines bl sp pf pv σc d) (hpos : ∀ b ∈ bl, 0 < b.2) {Fr L : List Region}
    (hFr : ∀ r ∈ Fr, FramePiece c r ∧ 0 < r.2) (hFp : Fr.Pairwise fun a b ↦ Apart a.1 a.2 b.1 b.2)
    (hL : ∀ b ∈ L, b ∈ bl) (hLp : L.Pairwise fun a b ↦ Apart a.1 a.2 b.1 b.2) :
    (Fr ++ L).Pairwise (fun a b ↦ Apart a.1 a.2 b.1 b.2) ∧
      ∀ r ∈ Fr ++ L, CallRegion c bl r := by
  refine ⟨List.pairwise_append.mpr ⟨hFp, hLp, fun r hr b hb ↦ ?_⟩, fun r hr ↦ ?_⟩
  · exact apart_of_class (P := fun p ↦ ¬Prov c p) (hFr r hr).2 (hpos b (hL b hb))
      (fun p hp hpr ↦ he.prov_off hpr (he.framePiece_bytes (hFr r hr).1 hp).1)
      fun p hp hn ↦ hn ((hrun.blocks b (hL b hb)).2 p hp)
  · rcases List.mem_append.mp hr with hr | hr
    · exact .inr (.inl (hFr r hr).1)
    · exact .inr (.inr (hL r hr))

end

end ProverX64V3Clmul.KeccakGkr.Prove
