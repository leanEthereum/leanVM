module

public import ProverX64V3Clmul.Shim.Copy
import ProverAsm.Heavy
public meta import Elf.X64.Sym.Cfg.EdgeFast
public meta import ProverX64V3Clmul.Shim.Cuts
public meta import ProverX64V3Clmul.Shim.Contracts
public meta import ProverX64V3Clmul.Shim.Heap

/-!
# `leanvm_prover_prove`: the call of `cpu::prove`

`QCall`: the facts before the call (`callProve`): the run's blocks to give back as `start` left
them, the program's copy (ghosts `100` on), the witness's `Vec`, the public input's words (`60` on)
and the rate (`23`), the rate and the buffer checked. `cpu_pre`: `cpu::prove`'s precondition there;
`prove_final`: the call (`CpuProveSpec`), past it `PF` (the result's words the call's memory
results), then `post_final`.
-/

namespace ProverX64V3Clmul.Shim

set_option linter.unusedSectionVars false

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Model.End
open ProverAsm.Statement LeanVM LeanVM.Prover ProverAsm.Model.Orch

@[expose] public section

variable {Trace Block : Type}

/-- **Before `cpu::prove`**: the run's blocks as `start` left them, the ghosts, the public input's
words, the rate below `2 ^ 32` and the buffer checked. -/
structure QCall [Kraken.Labels] (c : Ctx) (x : Input) (r : Run) (g : Nat → BitVec 64)
    (d : MachineData) : Prop where
  rt : Rt c (r.elems 0 ++ r.wb ++ r.bl) r.dh d.dmem
  df : d.df = false
  gw : GW r 0 0 g
  rate : x.rho < 2 ^ 32
  g23 : g 23 = BitVec.ofNat 64 x.rho
  buf : ¬ (c.cap ≠ 0 ∧ c.buf.toNat = 0)
  outp : g 22 = c.outp
  pub : ∀ j < 6, g (60 + j) = BitVec.ofNat 64 ((publicInputWords x.input).getD j 0)

/-- A mapped word is the word `wordOf` reads. -/
theorem word_eq {d : DataMem} {a : BitVec 64} (hmap : Mapped d a 8) :
    word d a = BitVec.ofNat 64 (wordOf d a 8) := by
  have hget : ∀ i < 8, d.get? (a + BitVec.ofNat 64 i) =
      some ((d.get? (a + BitVec.ofNat 64 i)).getD 0) := fun i hi ↦ by
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (hmap i hi)
    rw [hy]
    rfl
  unfold word
  rw [loadInt_of_get? d a 8 _ hget, Option.getD_some, ofBytes_natCast, BitVec.ofInt_natCast,
    LibcWitness.wordOf_eq_ofBytes]

/-- A word's bytes: `byteOf` of the word `wordOf` reads. -/
theorem byteOf_wordOf {d : DataMem} {a : BitVec 64} (hmap : Mapped d a 8) {i : Nat} (hi : i < 8) :
    d.get? (a + BitVec.ofNat 64 i) = some (byteOf (BitVec.ofNat 64 (wordOf d a 8)) i) := by
  rw [← word_eq hmap]
  exact get?_of_word hmap hi

section
variable [Host] {PR : ProgramRepr} {C : Callees (EntryTypes Trace Block)} {c : Ctx} {x : Input}
  {R : BitVec 64 → Prop} {r : Run}

/-- **The program's bytes** at `416(%rsp)` of a cut whose words include the program's, its ghosts
`GW`'s. -/
theorem prog_at' {A : Cut2} (hA0 : A.rs[0]? = some (17, frameSize + 8))
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {s : MachineState} (hA : At2 c.k c.m0 frameSize c.Out H A P g s)
    (hr : RunOk PR c x r) {L F : Nat} (hgw : GW r L F g) (hw : ∀ w ∈ progW, w ∈ A.words) :
    BytesAt s.data.dmem (c.base + BitVec.ofNat 64 424) r.pbytes := by
  intro i hi
  rw [hr.pbytes] at hi
  rw [addr_add, frame_words hA0 hA hw (by omega), ← hgw.prog i hi]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hr.pbytes ▸ hi)]

/-- **The frame's word** from the frame's offset `off + 8 j` of a cut whose words are ghosts
`g0, g0 + 1, …` from `off`: `fieldOf` reads the ghost. -/
theorem frame_field {A : Cut2} (hA0 : A.rs[0]? = some (17, frameSize + 8))
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {s : MachineState} (hA : At2 c.k c.m0 frameSize c.Out H A P g s)
    {off g0 n : Nat} (hw : ∀ w ∈ wordsOf off g0 n, w ∈ A.words) {j : Nat} (hj : j < n) :
    fieldOf s.data.dmem (c.base + BitVec.ofNat 64 off) j = (g (g0 + j)).toNat := by
  have hb : ∀ i < 8, s.data.dmem.get? (c.base + BitVec.ofNat 64 off + BitVec.ofNat 64 (8 * j) +
      BitVec.ofNat 64 i) = some (byteOf (g (g0 + j)) i) := fun i hi ↦ by
    rw [addr_add, addr_add, frame_words hA0 hA hw (by omega)]
    congr 3 <;> omega
  unfold fieldOf
  have hw' := LibcWitness.wordAt_of_byteOf (d := s.data.dmem)
    (a := c.base + BitVec.ofNat 64 off + BitVec.ofNat 64 (8 * j)) (x := g (g0 + j))
    fun i hi ↦ by
      simp only [List.length_map, List.length_range] at hi
      rw [hb i hi]
      simp
  exact hw'.2

/-- The witness's elements, as `start` left them, in memory that agrees on their bytes and blocks. -/
theorem witness_frame (hr : RunOk PR c x r) {d : DataMem}
    (hd : ∀ b ∈ r.elems 0 ++ r.wb, ∀ i < b.2,
      d.get? (b.1 + BitVec.ofNat 64 i) = r.dh.get? (b.1 + BitVec.ofNat 64 i)) :
    SliceAt 48 8 PR.witnessElem d r.wptr r.program.decoded.witness := by
  obtain ⟨h0, h8, hlen, hel⟩ := hr.witness
  refine ⟨h0, h8, hlen, fun i hi ↦ PR.witnessElem_frame (hel i hi) (fun t ht ↦ ?_) fun b hb t ht ↦ ?_⟩
  · have hi' : i < r.wlen := by rw [hr.wlen]; exact hi
    have hwb : r.wblk ∈ r.elems 0 ++ r.wb := by simp [Run.wb_eq (hr.wcap_ne hi')]
    obtain ⟨he, hlt⟩ := elem_in hr hi' ht
    have := hd _ hwb _ hlt
    rwa [show BitVec.ofNat 64 (r.wptr + 48 * i) = r.elem i by simp [Run.elem, BitVec.ofNat_add],
      he]
  · have hi' : i < r.wlen := by rw [hr.wlen]; exact hi
    refine hd b ?_ t ht
    refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨i, by simp [List.mem_range'_1]; omega, ?_⟩)
    rwa [show BitVec.ofNat 64 r.wptr + BitVec.ofNat 64 (48 * i) = BitVec.ofNat 64 (r.wptr + 48 * i)
      by simp [BitVec.ofNat_add]]

/-- **A list of the frame's ranges as a callee's objects.** -/
theorem callerObjs_frame (he : EntryHyp c x R) {σ : RtState} {d : MachineData}
    (hn : RtNow c σ d.dmem) (hk : Kept c.m0.dmem d.dmem) (hrsp : rspOf d = c.base)
    {L : List (BitVec 64 × Nat)}
    (hL : ∀ q ∈ L, ∃ o n, q = (c.base + BitVec.ofNat 64 o, n) ∧ 8 ≤ o ∧ 0 < n ∧ o + n ≤ frameSize + 8) :
    CallerObjs σ d c.S L := fun q hq ↦ by
  obtain ⟨o, n, rfl, h1, h2, h3⟩ := hL q hq
  exact callerObj_frame he hn hk hrsp h1 h2 h3 _ (List.mem_singleton_self _)

end

end

end ProverX64V3Clmul.Shim
