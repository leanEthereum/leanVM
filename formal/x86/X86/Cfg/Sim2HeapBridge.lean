module

public import X86.Cfg.Sim2Heap

/-!
# Heap ranges as outer ranges

At a cut without element regions, `At2H`'s heap ranges are outer ranges of an `At2` (`At2H.toAt2`, the empty ones
dropped by `nz`), so the `Sim2`/`Sim3` rules and callee bridges apply there (`At2.callZ` adding a callee's blocks to
the outer ranges among them); `At2H.ofAt2` comes back, the heap ranges' facts given. A function runs its loops that
write elements of symbolic-size blocks under `At2H` and its library calls under `At3`/`At2`, switching at cuts.
-/

namespace X86.Cfg

open X86.Sym

@[expose] public section

/-- The nonempty ranges. -/
def nz (H : List (BitVec 64 × Nat)) : List (BitVec 64 × Nat) := H.filter fun x => decide (0 < x.2)

theorem inOuter_nz {H : List (BitVec 64 × Nat)} {a : BitVec 64} (h : InOuter H a) : InOuter (nz H) a := by
  obtain ⟨o, ho, hr⟩ := h
  have : 0 < o.2 := Nat.lt_of_le_of_lt (Nat.zero_le _) hr
  exact ⟨o, List.mem_filter.mpr ⟨ho, by simpa using this⟩, hr⟩

section
variable [XHostV] {k : Nat} {m0 : MachineData} {fsz : Nat} {O : List (BitVec 64 × Nat)} {A : Cut2H}
  {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}

/-- **To `At2`**: no element region, every region positive; the nonempty heap ranges join the outer ranges. -/
theorem At2H.toAt2 (hA : At2H k m0 fsz O A P g st) (hr : A.hregs = []) (hpos : ∀ q ∈ A.rs, 0 < q.2) :
    At2 k m0 fsz (O ++ nz (A.H k g st.data)) A.toCut2 P g st :=
  { pc := hA.pc, fixed := hA.fixed, wf := hA.wf, m := hA.m, kept := hA.kept, df := hA.df
    frame := hA.frame.mono fun a h => h.elim .inl fun h => .inr (h.elim
      (fun ⟨o, ho, h⟩ => ⟨o, List.mem_append_left _ ho, h⟩)
      fun h => let ⟨o, ho, h'⟩ := inOuter_nz h; ⟨o, List.mem_append_right _ ho, h'⟩)
    outer := fun r b n hb o ho => by
      rcases List.mem_append.mp ho with ho | ho
      · exact hA.outer r b n hb o ho
      · have hx := List.mem_filter.mp ho
        have h := hA.hout r b n hb (by simp [isH, hr]) o hx.1
        have hn := pos_of_region hpos hb
        have ho2 : 0 < o.2 := by simpa using hx.2
        unfold SepH at h
        rcases h with h | h | h
        · omega
        · omega
        · exact h
    onw := fun o ho => (List.mem_append.mp ho).elim (hA.onw o) fun ho => hA.hnw o (List.mem_filter.mp ho).1
    born := hA.born
    p := hA.p }

/-- **From `At2`** whose outer ranges are `O` then the heap ranges: `At2H`, no element region, the heap ranges data
memory, apart from `O` and from each other. -/
theorem At2H.ofAt2 (hA : At2 k m0 fsz (O ++ A.H k g st.data) A.toCut2 P g st) (hr : A.hregs = [])
    (hmap : ∀ x ∈ A.H k g st.data, Mapped st.data.dmem x.1 x.2)
    (hO : ∀ x ∈ A.H k g st.data, 0 < x.2 → ∀ o ∈ O, Apart x.1 x.2 o.1 o.2)
    (hpair : (A.H k g st.data).Pairwise fun x y => SepH x.1 x.2 y.1 y.2) : At2H k m0 fsz O A P g st :=
  { pc := hA.pc, fixed := hA.fixed, wf := hA.wf, m := hA.m, kept := hA.kept, df := hA.df
    frame := hA.frame.mono fun a h => h.elim .inl fun ⟨o, ho, h⟩ =>
      .inr ((List.mem_append.mp ho).elim (fun ho => .inl ⟨o, ho, h⟩) fun ho => .inr ⟨o, ho, h⟩)
    outer := fun r b n hb o ho => hA.outer r b n hb o (List.mem_append_left _ ho)
    onw := fun o ho => hA.onw o (List.mem_append_left _ ho)
    born := hA.born
    hnw := fun x hx => hA.onw x (List.mem_append_right _ hx)
    hmap := hmap
    hO := hO
    hpair := hpair
    hin := fun q hq => by rw [hr] at hq; cases hq
    hout := fun r b n hb _ x hx => .inr (.inr (hA.outer r b n hb x (List.mem_append_right _ hx)))
    p := hA.p }

end

end

end X86.Cfg
