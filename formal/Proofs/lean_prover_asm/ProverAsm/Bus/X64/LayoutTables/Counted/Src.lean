module

public import ProverAsm.Bus.X64.LayoutTables.Counted.Call

/-!
# `counted`'s closure: the slices

The slices the passes read. The prefix and the suffix lie where the precondition puts them: their bytes and their
trees' are the function's to read (`Mine`: data memory at the entry, none of the runtime's, off the stack, apart
from the counter's tree), so at any cut, after any leaf that writes the frame only, they are as at the entry
(`slice_at`, `heights_at`). The precondition's facts on them, for `pass_call` (`src_facts`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.Counted

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier ProverAsm.Bus.X64.LayoutTables.Term
open ProverAsm.Statement.TranscriptTier (BlocksLive LiveSwap NotOwned stackRegion)

set_option Elab.async false

@[expose] public section

/-- The heights a slice's `n` forms at `q` hold in `d`. -/
def heights (d : DataMem) (q : BitVec 64) (n : Nat) : List Nat :=
  (List.range n).map fun i => (word d (off q (24 * i + 8))).toNat

theorem heights_length (d : DataMem) (q : BitVec 64) (n : Nat) : (heights d q n).length = n := by
  simp [heights]

/-- A form's first and last words are `usize`s. -/
theorem formAt_ends {d : DataMem} {a : BitVec 64} {f : FormRs} {t : Option Node} (hf : FormAt d a f t) :
    ∃ x y, UsizeAt d a x ∧ UsizeAt d (off a 16) y := by
  cases t with
  | none => exact ⟨0, 0, hf.1, hf.2.1⟩
  | some n =>
    obtain ⟨_, h0, _, h16, _⟩ := hf
    exact ⟨_, _, h0, h16⟩

section
variable [Host] {k : Nat} {rt : Runtime} {S H : Nat} {σ0 : RtState} {p s : BitVec 64} {pre suf : List FormRs}
  {tp ts : List (Option Node)} {fc : FormRs} {tc : Option Node} {m0 : MachineData} {c : Cut2}
  {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}

/-- **A slice of the precondition** (prefix or suffix): its bytes and its trees' are the function's to read. -/
theorem src_mine (h : CountedClosurePre rt S H σ0 p s pre suf tp ts fc tc m0)
    {q : BitVec 64} {fs : List FormRs} {tq : List (Option Node)} (hr : (q, 24 * fs.length) ∈ rsP m0 p s suf.length)
    (hsub : ∀ x ∈ tq.flatMap formBlocks, x ∈ tp.flatMap formBlocks ++ ts.flatMap formBlocks)
    (hsl : FormSliceAt m0.dmem q fs tq) (hH : HeightsAt m0.dmem q fs.length H) :
    (∀ i < 24 * fs.length, Mine (formBlocks tc) σ0 S m0 (q + BitVec.ofNat 64 i)) ∧
      ∀ x ∈ tq.flatMap formBlocks, ∀ i < x.2, Mine (formBlocks tc) σ0 S m0 (x.1 + BitVec.ofNat 64 i) := by
  have hS0 := (pre_rt h).1.1
  have hS1 := (pre_rt h).1.2.1
  obtain ⟨hnw, hst, hbl⟩ := (pre_rs h).1 _ hr
  have hpw := pre_blks_pw h
  refine ⟨fun i hi => ⟨?_, fun ho => pre_notOwned h _ ⟨_, hr, ?_⟩ ho,
    not_scratchRet_of_apart hnw hst hS0 hS1 hi, fun hx => ?_⟩, fun x hx i hi => ?_⟩
  · -- the form's word: at `24 j + 8 t` for `t < 3`, a `usize`
    have hj : i / 24 < fs.length := by omega
    have hf := hsl.2 (i / 24) hj (by rw [hsl.1]; exact hj)
    obtain ⟨hh, hH8, -⟩ := hH (i / 24) hj
    have e : q + BitVec.ofNat 64 i = off (off q (24 * (i / 24))) (i % 24) := by
      rw [off, off, BitVec.add_assoc, ← BitVec.ofNat_add, show 24 * (i / 24) + i % 24 = i by omega]
    obtain ⟨x0, y0, h0, h16⟩ := formAt_ends hf
    have h8 : UsizeAt m0.dmem (off (off q (24 * (i / 24))) 8) hh := by
      rw [off, off, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hH8
    rw [e]
    exact mapped24 h0 h8 h16 (i % 24) (by omega)
  · unfold InRange
    rw [add_ofNat_sub, Nat.mod_eq_of_lt (by unfold NoWrap at hnw; omega)]
    exact hi
  · obtain ⟨y, hy, j, hj, he⟩ := InRegions.cases hx
    have hy' : y ∈ blks tp ts tc := List.mem_append_right _ hy
    exact ne_of_apart (hbl y hy') hnw (pre_blk h hy').2.2.1 hi hj he
  · have hx' : x ∈ blks tp ts tc := List.mem_append_left _ (hsub x hx)
    obtain ⟨hl, hm, hnwx, hap⟩ := pre_blk h hx'
    refine ⟨hm i hi, (pre_rt h).2.2.1.1 x hl i hi, not_scratchRet_of_apart hnwx hap hS0 hS1 hi, fun hy => ?_⟩
    obtain ⟨y, hy, j, hj, he⟩ := InRegions.cases hy
    have hy' : y ∈ blks tp ts tc := List.mem_append_right _ hy
    refine ne_of_apart ((List.pairwise_append.mp hpw).2.2 x (hsub x hx) y hy) hnwx (pre_blk h hy').2.2.1 hi hj he

/-- **A slice the function only reads, at a cut after a leaf** that writes the frame or born regions: as at the
entry. -/
theorem slice_at (hC : Ctx 144 S (formBlocks tc) σ0 m0)
    (hA : At2 k m0 144 (Out 144 (formBlocks tc) σ0 S m0) (Hp σ0 m0) c P g st (rtRel (TRel σ0 tc)))
        (hc : DirtyOk 144 c = true)
    {Sy : SState} {st1 : MachineState} (hm : Match (c.envAt k g st.data) Sy st1.data) {lim : List (Nat × Nat × Nat)}
    (hw : writesWithin Sy lim = true) (hl : LimOk c lim = true) {q : BitVec 64} {fs : List FormRs}
    {tq : List (Option Node)} (hsl : FormSliceAt m0.dmem q fs tq)
    (hq : ∀ i < 24 * fs.length, Mine (formBlocks tc) σ0 S m0 (q + BitVec.ofNat 64 i))
    (ht : ∀ x ∈ tq.flatMap formBlocks, ∀ i < x.2, Mine (formBlocks tc) σ0 S m0 (x.1 + BitVec.ofNat 64 i)) :
    FormSliceAt st1.data.dmem q fs tq := by
  refine ⟨hsl.1, fun i hi hi' => (hsl.2 i hi hi').move (fun j hj => ?_) fun a ha => ?_⟩
  · rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact mine_leaf hC hA hc hm hw hl (hq _ (by omega))
  · obtain ⟨x, hx, j, hj, rfl⟩ := InRegions.cases ha
    exact mine_leaf hC hA hc hm hw hl
      (ht x (List.mem_flatMap.mpr ⟨_, List.getElem_mem _, hx⟩) j hj)

/-- **A slice's heights at a cut after a leaf**, as at the entry. -/
theorem heights_at (hC : Ctx 144 S (formBlocks tc) σ0 m0)
    (hA : At2 k m0 144 (Out 144 (formBlocks tc) σ0 S m0) (Hp σ0 m0) c P g st (rtRel (TRel σ0 tc)))
        (hc : DirtyOk 144 c = true)
    {Sy : SState} {st1 : MachineState} (hm : Match (c.envAt k g st.data) Sy st1.data) {lim : List (Nat × Nat × Nat)}
    (hw : writesWithin Sy lim = true) (hl : LimOk c lim = true) {q : BitVec 64} {n : Nat}
    (hH : HeightsAt m0.dmem q n H)
    (hq : ∀ i < 24 * n, Mine (formBlocks tc) σ0 S m0 (q + BitVec.ofNat 64 i)) :
    ∀ i (h : i < (heights m0.dmem q n).length),
      UsizeAt st1.data.dmem (off q (24 * i + 8)) (heights m0.dmem q n)[i] ∧ (heights m0.dmem q n)[i] ≤ H := by
  intro i hi
  rw [heights_length] at hi
  obtain ⟨hh, hu, hle⟩ := hH i hi
  have hw8 : (word m0.dmem (off q (24 * i + 8))).toNat = hh := by
    rw [word_of_usizeAt hu, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hu.1]
  simp only [heights, List.getElem_map, List.getElem_range, hw8]
  refine ⟨UsizeAt.move hu fun j hj => ?_, hle⟩
  rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact mine_leaf hC hA hc hm hw hl (hq _ (by omega))

end

end

end ProverAsm.Bus.X64.LayoutTables.Counted
