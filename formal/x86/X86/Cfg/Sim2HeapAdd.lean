module

public import X86.Cfg.Sim2HeapCall

/-!
# Heap cuts: one more heap range

`At2H.addHeap`: at a cut without element regions, a range that is data memory, apart from the outer ranges, the
regions and the heap ranges (or empty) joins the heap ranges (a caller's buffer whose elements a later loop reads).
`At2H.permHeap`: there, the heap ranges reordered (`At2H.free` frees the first).
-/

namespace X86.Cfg

open X86.Sym

@[expose] public section

section
variable [XHostV] {k : Nat} {m0 : MachineData} {fsz : Nat} {O : List (BitVec 64 × Nat)} {A : Cut2H}
  {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}

/-- **One more heap range** `e`, evaluating to `(x, l)`. -/
theorem At2H.addHeap (hA : At2H k m0 fsz O A P g st) (hr : A.hregs = []) {e : Sym × Sym} {x : BitVec 64} {l : Nat}
    (he : (e.1.eval (A.envAt k g st.data), (e.2.eval (A.envAt k g st.data)).toNat) = (x, l)) (hnw : NoWrap x l)
    (hmap : Mapped st.data.dmem x l) (hO : 0 < l → ∀ o ∈ O, Apart x l o.1 o.2)
    (hsep : ∀ y ∈ A.H k g st.data, SepH y.1 y.2 x l)
    (hreg : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (A.regions g)[r]? = some (b, n) → SepH b n x l)
    (hP : P' g st.data) :
    At2H k m0 fsz O { A with heap := A.heap ++ [e], hregs := [] } P' g st := by
  have hH : Cut2H.H { A with heap := A.heap ++ [e], hregs := [] } k g st.data = A.H k g st.data ++ [(x, l)] := by
    show heapOf (A.heap ++ [e]) _ = _
    rw [heapOf_append]
    show A.H k g st.data ++ [(e.1.eval (A.envAt k g st.data), (e.2.eval (A.envAt k g st.data)).toNat)] = _
    rw [he]
  refine ⟨hA.pc, hA.fixed, hA.wf, hA.m, hA.kept, hA.df, hA.frame.mono fun a h => ?_, hA.outer, hA.onw, hA.born, ?_,
    ?_, ?_, ?_, fun q hq => (by cases hq), fun r b n hb _ y hy => ?_, hP⟩
  · rw [hH]
    rcases h with h | h | ⟨o, ho, h⟩
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr ⟨o, List.mem_append_left _ ho, h⟩)
  · rw [hH]
    intro y hy
    rcases List.mem_append.mp hy with hy | hy
    · exact hA.hnw y hy
    · rw [List.mem_singleton] at hy
      subst hy
      exact hnw
  · rw [hH]
    intro y hy
    rcases List.mem_append.mp hy with hy | hy
    · exact hA.hmap y hy
    · rw [List.mem_singleton] at hy
      subst hy
      exact hmap
  · rw [hH]
    intro y hy
    rcases List.mem_append.mp hy with hy | hy
    · exact hA.hO y hy
    · rw [List.mem_singleton] at hy
      subst hy
      exact hO
  · rw [hH]
    exact List.pairwise_append.mpr ⟨hA.hpair, List.pairwise_singleton _ _, fun y hy z hz => by
      rw [List.mem_singleton] at hz
      subst hz
      exact hsep y hy⟩
  · rw [hH] at hy
    rcases List.mem_append.mp hy with hy | hy
    · exact hA.hout r b n hb (by simp [isH, hr]) y hy
    · rw [List.mem_singleton] at hy
      subst hy
      exact hreg r b n hb

/-- **The heap reordered** at a cut without element regions. -/
theorem At2H.permHeap (hA : At2H k m0 fsz O A P g st) (hr : A.hregs = []) {hp : List (Sym × Sym)}
    (hperm : hp.Perm A.heap) : At2H k m0 fsz O { A with heap := hp } P g st := by
  have hH : (Cut2H.H { A with heap := hp } k g st.data).Perm (A.H k g st.data) := hperm.map _
  have hS : ∀ {x y : BitVec 64 × Nat}, SepH x.1 x.2 y.1 y.2 → SepH y.1 y.2 x.1 x.2 := fun h => by
    unfold SepH Apart at h ⊢
    omega
  refine ⟨hA.pc, hA.fixed, hA.wf, hA.m, hA.kept, hA.df, hA.frame.mono fun a h => ?_, hA.outer, hA.onw, hA.born,
    fun x hx => hA.hnw x (hH.subset hx), fun x hx => hA.hmap x (hH.subset hx), fun x hx => hA.hO x (hH.subset hx),
    (hH.pairwise_iff hS).mpr hA.hpair,
    fun q hq => absurd (show q ∈ A.hregs from hq) (by rw [hr]; exact List.not_mem_nil),
    fun r b n hb hnr x hx => hA.hout r b n hb hnr x (hH.subset hx), hA.p⟩
  rcases h with h | h | ⟨o, ho, h⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr ⟨o, hH.symm.subset ho, h⟩)

end

end

end X86.Cfg
