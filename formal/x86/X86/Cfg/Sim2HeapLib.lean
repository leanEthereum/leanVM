module

public import X86.Cfg.Sim2HeapArg
public import X86.Cfg.Sim2HeapFree

/-!
# Heap cuts: library calls as one application

- `At2H.rustAlloc`: `__rust_alloc` of a symbolic size, nonnull: the block `B`'s one new heap range (`At2H.call`,
  `CallEffH.one`).
- `At2H.free`: `free` of the block of `A`'s first heap range, born in the function (`At2H.callFree`).
-/

namespace X86.Cfg

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.MallocKit

@[expose] public section

section
variable [XHostV] [AllocModel] {k : Nat} {m0 : MachineData} {fsz c : Nat} {A B : Cut2H}
  {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st1 : MachineState} {S : SState}

/-- **A call to `__rust_alloc(n, a)`** with a nonnull result, `n` any size: `B`'s new heap range the block. -/
theorem At2H.rustAlloc (hA : At2H k m0 fsz (allocO m0 fsz c) A P g st) (hw : AllocWin m0 fsz c) (hc : 32 ≤ c)
    (hm : Match (A.envAt k g st.data) S st1.data) {l : Label} {i : Nat}
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call l i))
    (hra : Spec (Labels.label l) RustAlloc.Pre (NonNull RustAlloc.Post)) (hi : B.i = i) {σ0 : List (Nat × Sym)}
    {res : List (Reg64 × Nat)} {resM : List (Nat × Nat × Nat)} {lim : List (Nat × Nat × Nat)}
    (hok : callOk2H σ0 res resM A B S lim [] = true) (hfc : frameCall A.toCut S fsz = true)
    (hal2 : RustAlloc.alignOf st1.data = 2 ^ (RustAlloc.alignOf st1.data).log2)
    (hB : ∀ st2 : MachineState, NonNull RustAlloc.Post st1.data st2.data →
      heapOf (B.heap.drop A.heap.length) (B.envAt k (gCH σ0 res resM A B S (A.envAt k g st.data) st2.data) st2.data) =
        [(reg st2.data .rax, RustAlloc.sizeOf st1.data)] ∧
      (∀ q ∈ B.aliases, q.1.eval (B.envAt k (gCH σ0 res resM A B S (A.envAt k g st.data) st2.data) st2.data) =
        (B.envAt k (gCH σ0 res resM A B S (A.envAt k g st.data) st2.data) st2.data).base q.2.1 +
          BitVec.ofInt 64 q.2.2) ∧
      P' (gCH σ0 res resM A B S (A.envAt k g st.data) st2.data) st2.data) :
    Eventually (stepX)
      (fun st2 => At2H k m0 fsz (allocO m0 fsz c) B P' (gCH σ0 res resM A B S (A.envAt k g st.data) st2.data) st2)
      st1 := by
  obtain ⟨hK0, hWm, hWn, hWg, hWo⟩ := hA.win hw hm hfc (K := stack + 32) (by omega)
  have hdf : st1.data.df = false := (hm.df.trans hA.df).trans hw.df
  have e40 : stack + 40 = stack + 32 + 8 := by omega
  refine At2H.call hA hm hpc hra ⟨hal2, hK0, e40 ▸ hWm, e40 ▸ hWn, e40 ▸ hWg, hdf⟩ hi hok fun st2 hq => ?_
  obtain ⟨hX, hal, hP⟩ := hB st2 hq
  obtain ⟨⟨-, hok2, hsv⟩, h0⟩ := hq
  obtain ⟨hF, -, -, hfr⟩ := hok2 h0
  obtain ⟨hnw, hnone, hmap, hreg⟩ := hF
  refine ⟨?_, hal, hP⟩
  rw [hX]
  refine CallEffH.one (hfr.mono fun a ha => ?_) hsv hnone hmap hnw fun hn o ho => ?_
  · rcases ha with ha | ha | ha
    · exact .inr (.inr ha)
    · exact .inr (.inl ⟨_, reg_memO m0 fsz c, ha⟩)
    · exact .inr (.inl (hWo a ha))
  · simp only [allocO, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl
    · have hs := sep_fresh (hw.map.of_kept (hA.kept.trans (hm.kept hA.wf))) hnone
      show Apart _ _ (winBase m0 fsz c) (stack + c)
      unfold SepH at hs
      rcases hs with hs | hs | hs
      · have := hw.sp
        omega
      · omega
      · unfold Apart at hs ⊢
        omega
    · exact hreg

/-- **A call to `free(p)`**, `p` the block of `A`'s first heap range, live, born in the function: `B`'s heap `A`'s
tail. -/
theorem At2H.free (hA : At2H k m0 fsz (allocO m0 fsz c) A P g st) (hw : AllocWin m0 fsz c)
    (hm : Match (A.envAt k g st.data) S st1.data) {i : Nat}
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call "free" i))
    (hfree : Spec (Labels.label "free") FreePre FreePost) (hi : B.i = i) {σ0 : List (Nat × Sym)}
    {res : List (Reg64 × Nat)} {resM : List (Nat × Nat × Nat)} {lim : List (Nat × Nat × Nat)}
    (hok : freeOk2H σ0 res resM A B S lim [] = true) (hfc : frameCall A.toCut S fsz = true) (h0 : isH A 0 = false)
    {x : BitVec 64} {n : Nat} (hx : (A.H k g st.data)[0]? = some (x, n)) (hn : 0 < n) (hdi : reg st1.data .rdi = x)
    (hlv : live st1.data.dmem x = some n) (hx0 : x ≠ 0)
    (hborn : ∀ i < n, m0.dmem.get? (x + BitVec.ofNat 64 i) = none)
    (hB : ∀ st2 : MachineState, FreePost st1.data st2.data →
      (∀ q ∈ B.aliases, q.1.eval (B.envAt k (gCH σ0 res resM A B S (A.envAt k g st.data) st2.data) st2.data) =
        (B.envAt k (gCH σ0 res resM A B S (A.envAt k g st.data) st2.data) st2.data).base q.2.1 +
          BitVec.ofInt 64 q.2.2) ∧
      P' (gCH σ0 res resM A B S (A.envAt k g st.data) st2.data) st2.data) :
    Eventually (stepX)
      (fun st2 => At2H k m0 fsz (allocO m0 fsz c) B P' (gCH σ0 res resM A B S (A.envAt k g st.data) st2.data) st2)
      st1 := by
  obtain ⟨hK0, hWm, hWn, hWg, hWo⟩ := hA.win hw hm hfc (K := stack) (by omega)
  have hdf : st1.data.df = false := (hm.df.trans hA.df).trans hw.df
  have hxm : ((x, n) : BitVec 64 × Nat) ∈ A.H k g st.data := List.mem_of_getElem? hx
  have hown : Owned st1.data x n := ⟨hlv, (hA.hmap _ hxm).of_kept (hm.kept hA.wf), hA.hnw _ hxm,
    hA.hO _ hxm hn _ (reg_memO m0 fsz c), hA.heapWin hw hm hfc (K := stack) (by omega) h0 hxm hn⟩
  refine At2H.callFree hA hm hpc hfree ⟨⟨hK0, hWm, hWn, hWg, hdf⟩, .inr ⟨n, by rw [hdi]; exact hown⟩⟩ hi hok
    hx fun st2 hq => ?_
  obtain ⟨hal, hP⟩ := hB st2 hq
  obtain ⟨-, hq2⟩ := hq
  rw [hdi] at hq2
  obtain ⟨hnone, -, -, hfr, hsv⟩ := hq2 n hlv hx0
  refine ⟨⟨hfr.mono fun a ha => ?_, hsv.1, hsv.2.1, hsv.2.2, hnone, hborn⟩, hal, hP⟩
  rcases ha with ha | ha | ha
  · exact .inr (.inr ha)
  · exact .inr (.inl ⟨_, reg_memO m0 fsz c, ha⟩)
  · exact .inr (.inl (hWo a ha))

end

end

end X86.Cfg
