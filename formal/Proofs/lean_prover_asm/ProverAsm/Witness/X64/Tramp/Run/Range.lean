module

public import Elf.X64.Sym.Cfg.At2

/-!
# A piece of a function between two cuts, by its contract

A cut proof (`At2`, `Elf.X64.Sym.Cfg.At2`) walks from cut to cut. A piece of the code that has its
own contract, from a directive to another (a loop the walks do not unroll, proved apart), takes the
machine from one cut to the next: `At2.ofRange` builds the second cut's `At2` from the first's and
what the piece's contract gives, when the two cuts have the same regions with the same base
ghosts, the piece changes memory only where the second cut allows, and the second cut's template
holds after it.
-/

namespace NativeRustcX64.Sym.Cfg

@[expose] public section

variable {k : Nat} {m0 : MachineData} {fsz : Nat} {Out : BitVec 64 → Prop}
  {H H' : (Nat → BitVec 64) → BitVec 64 → Prop} {A B : Cut2}
  {P P' : (Nat → BitVec 64) → MachineData → Prop} {g g' : Nat → BitVec 64} {st st' : MachineState}
  {rel : Option (BitVec 64 → Prop)}

/-- Two cuts with the same regions and base ghosts have the same regions. -/
theorem regions_same (hrs : B.rs = A.rs) (hg : ∀ q ∈ A.rs, g' q.1 = g q.1) :
    B.regions g' = A.regions g := by
  unfold Cut.regions
  rw [hrs]
  exact List.map_congr_left fun q hq ↦ by rw [hg q hq]

/-- The dirty ranges of the same regions, `A`'s among `B`'s, cover `A`'s. -/
theorem inLim_mono {E E' : Env} (he : E'.regions = E.regions) {l l' : List (Nat × Nat × Nat)}
    (hl : ∀ q ∈ l, q ∈ l') {a : BitVec 64} (h : InLim E l a) : InLim E' l' a := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  exact ⟨q, hl q hq, b, sz, by rw [he]; exact hb, h1, h2⟩

/-- **A piece between two cuts**: from `A` at `st` to `B` at `st'`, with the same regions, base
ghosts, read-only and born regions, the fixed ghosts kept, `A`'s dirty ranges among `B`'s,
the heap part growing, the piece's writes `W` within `B`'s frame, mapped memory kept, and `B`'s
template and facts at `st'`. -/
theorem At2.ofRange [Host] (hA : At2 k m0 fsz Out H A P g st rel) (hpc : st'.pc = Host.addrOf (k + B.i))
    (hrs : B.rs = A.rs) (hro : B.ro = A.ro) (hborn : B.born = A.born)
    (hg : ∀ q ∈ A.rs, g' q.1 = g q.1) (hfix : ∀ j < 18, g' j = g j)
    (hdirty : ∀ q ∈ A.dirty, q ∈ B.dirty) (hH : ∀ a, H g a → H' g' a)
    (hkept : Kept st.data.dmem st'.data.dmem) {W : BitVec 64 → Prop}
    (hframe : SameOutside st.data.dmem st'.data.dmem W)
    (hW : ∀ a, W a → InLim (B.envAt k g' st'.data) B.dirty a ∨ H' g' a ∨ Out a ∨ Unm m0 a)
    (hm : Match (B.envAt k g' st'.data) B.S st'.data) (hP : P' g' st'.data) :
    At2 k m0 fsz Out H' B P' g' st' rel := by
  have hreg : B.regions g' = A.regions g := regions_same hrs hg
  have hregE : (B.envAt k g' st'.data).regions = (A.envAt k g st.data).regions := hreg
  have hroE : (B.envAt k g' st'.data).roRegions = (A.envAt k g st.data).roRegions := hro
  have hwf := hA.wf
  refine ⟨hpc, ⟨fun r ↦ (hfix r.idx (by cases r <;> decide)).trans (hA.fixed.regs r),
      (hfix 16 (by decide)).trans hA.fixed.ret, by rw [hfix 17 (by decide)]; exact hA.fixed.base⟩,
    ⟨fun r b n hb ↦ hwf.noWrap r b n (hregE ▸ hb),
      fun r b n hb i hi ↦ hkept _ (hwf.mapped r b n (hregE ▸ hb) i hi),
      fun r r' b b' n n' hr hne hb hb' ↦
        hwf.disjointOf r r' b b' n n' (hroE ▸ hr) hne (hregE ▸ hb) (hregE ▸ hb')⟩,
    hm, hA.kept.trans hkept, fun a ha ↦ ?_, fun r b n hb hr ↦ ?_, fun r hr b n hb ↦ ?_, hP⟩
  · by_cases hw : W a
    · exact absurd (hW a hw) ha
    · rw [hframe a hw]
      refine hA.frame a fun h ↦ ha ?_
      rcases h with h | h | h | h
      · exact .inl (inLim_mono hregE hdirty h)
      · exact .inr (.inl (hH a h))
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr h))
  · rw [hreg] at hb
    rw [hborn] at hr
    exact hA.outer r b n hb hr
  · rw [hreg] at hb
    rw [hborn] at hr
    exact hA.born r hr b n hb

end

end NativeRustcX64.Sym.Cfg
