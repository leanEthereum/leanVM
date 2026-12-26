module

public import ProverX64V3Clmul.KeccakGkr.Prove.Steps

/-!
# `Witness::prove`'s cuts: a runtime function's GOT slot as a new region (x86-64)

`prove`'s cuts (`base`) hold the GOT slots of `malloc`, `memcpy` and `free` only. A walk that calls
another runtime function through its slot (`callq *l@GOTPCREL(%rip)`) needs the slot as a region
of the cut it starts from. `At2.next` adds regions but inherits only labels, so the slot joins in
two moves: an edge adds the region (read-only, not born; `fresh_got` is its `Fresh2`), then
`At2.relabel` adds its label `gotLabel l` and its word `.label l` (`gotWord`, `got_bytes`).

- `At2.relabel`: a cut's labels and words, other ones that hold;
- `entry_apart_got`: the entry's writable regions are apart from a runtime function's slot;
- `fresh_got`: the slot, the one region a cut adds after the entry's;
- `got_bytes`: the slot's bytes, from the run.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier LeanVM.Protocol.Compile

@[expose] public section

/-- The GOT slot's word of `l`, in region `r`. -/
def gotWord (l : Label) (r : Nat) : Write := ⟨r, 0, 8, .label l⟩

end

/-! ## Other labels at a cut -/

public section

variable [Host] {k : Nat} {m0 : MachineData} {fsz : Nat} {Out : BitVec 64 → Prop}
  {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2}
  {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}

/-- **Other labels and words at a cut**, when they hold. -/
theorem At2.relabel {rel : Option (BitVec 64 → Prop)} (hA : At2 k m0 fsz Out H A P g st rel) {labs : List (Label × Nat)}
    {ws : List Write}
    (hl : ∀ l r, labs.lookup l = some r →
      (A.envAt k g st.data).base r = (Kraken.Labels.label! l).toBitVec)
    (hk : ∀ w ∈ ws, ∀ i < w.n,
      st.data.dmem.get? ((A.envAt k g st.data).base w.r + BitVec.ofNat 64 (w.off + i)) =
        some (Sym.byteOf (w.v.eval (A.envAt k g st.data)) i)) :
    At2 k m0 fsz Out H { A with labels := labs, words := ws } P g st rel :=
  ⟨hA.pc, hA.fixed, hA.wf, { hA.m with labels := hl, known := fun w hw i hi ↦ hk w hw i hi },
    hA.kept, hA.frame, hA.outer, hA.born, hA.p⟩

end

/-! ## The slot -/

public section

variable [Kraken.Labels] {c : Call}

/-- **The entry's writable regions are apart from a runtime function's GOT slot.** -/
theorem entry_apart_got (he : Entry c) {l : Label} (hl : l ∈ runtimeSyms) {r : Nat}
    {b : BitVec 64} {n : Nat} (hro : r ∉ entryC.ro) (hr : (entryC.regions (gE c))[r]? = some (b, n)) :
    Apart (gotAddr l) 8 b n := by
  rw [entry_regions] at hr
  have hro' : r ∉ ([2, 4, 5, 6, 7] : List Nat) := hro
  match r, hr with
  | 0, hr =>
    cases hr
    exact Apart.symm' (apart_of_bytes (by decide) (by decide) fun i hi h ↦
      he.rt.2.2.2.2.2 _ hl i hi (he.stack_of_frame h))
  | 1, hr =>
    cases hr
    exact Apart.symm' (apart_of_bytes (by decide) (by decide) fun i hi h ↦
      he.gotApart.1 _ hl i hi h)
  | 3, hr =>
    cases hr
    exact Apart.symm' (apart_of_bytes (by decide) (by decide) fun i hi h ↦
      he.gotApart.2 _ hl i hi h)
  | 2, _ => exact absurd (by simp) hro'
  | 4, _ => exact absurd (by simp) hro'
  | 5, _ => exact absurd (by simp) hro'
  | 6, _ => exact absurd (by simp) hro'
  | 7, _ => exact absurd (by simp) hro'
  | r + 8, hr => simp at hr

/-- **The slot's bytes**: `l`'s address, while the run holds. -/
theorem got_bytes {l : Label} (hl : l ∈ runtimeSyms) {lines : Nat → BitVec 64 × Nat}
    {bl : List Region} {sp : Sponge} {σc : RtState} {d : MachineData}
    (h : RunAt c lines bl sp σc d) {i : Nat} (hi : i < 8) :
    d.dmem.get? (gotAddr l + BitVec.ofNat 64 i) =
      some (Sym.byteOf (Kraken.Labels.label! l).toBitVec i) :=
  ProverX64V3Clmul.BitFold.bytes_of_wordAt (h.frame.2.2.2.2.2.1.1 _ hl).1 i hi

/-- **A runtime function's GOT slot, the one region a cut `B` adds after the entry's** (index `8`,
read-only, not born): `Fresh2` from `8`, data memory kept since the entry. -/
theorem fresh_got (he : Entry c) {l : Label} (hl : l ∈ runtimeSyms) {B : Cut2}
    {g' : Nat → BitVec 64} (hB : B.regions g' = entryC.regions (gE c) ++ [(gotAddr l, 8)])
    (hro : B.ro = entryC.ro ++ [8]) (hborn : 8 ∉ B.born) {d : MachineData}
    (hk : KeptRel (rtRel (RelC c)) c.m0.dmem d.dmem) : Fresh2 c.m0 d (Out c) B g' 8 := by
  have hcl := he.got_clean hl
  have hlen : (entryC.regions (gE c)).length = 8 := rfl
  intro r hr b n hb
  rw [hB, List.getElem?_append_right (by omega), hlen] at hb
  obtain rfl : r = 8 := by
    rcases Nat.lt_or_ge (r - 8) 1 with h | h
    · omega
    · rw [List.getElem?_eq_none (by simp; omega)] at hb; cases hb
  simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  refine ⟨fun i hi ↦ hk.getRt (he.got_not_rel hl hi) (hcl.2.1 i hi), hcl.1, fun r2 b2 n2 hne hb2 hro2 ↦ ?_,
    fun _ i hi ↦ hcl.2.2 i hi, fun h ↦ absurd h hborn⟩
  have h8 : r2 < 8 := by
    by_contra h
    rw [hB, List.getElem?_append_right (by omega), hlen,
      List.getElem?_eq_none (by simp; omega)] at hb2
    cases hb2
  rw [hB, List.getElem?_append_left (by omega)] at hb2
  have hr2 : r2 ∉ entryC.ro := fun h ↦ by
    rcases hro2 with h' | h'
    · exact h' (by rw [hro]; simp)
    · exact h' (by rw [hro]; exact List.mem_append_left _ h)
  exact entry_apart_got he hl hr2 hb2

end

#guard_axioms ProverX64V3Clmul.KeccakGkr.Prove.fresh_got
#guard_axioms ProverX64V3Clmul.KeccakGkr.Prove.At2.relabel

end ProverX64V3Clmul.KeccakGkr.Prove
