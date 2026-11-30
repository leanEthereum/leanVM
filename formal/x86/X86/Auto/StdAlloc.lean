module

public import X86.Auto.Outer

/-!
# `malloc` at a call leaf, after allocating callees (X86/Std adapter)

`At2H.rustAlloc` asks the outer ranges to be exactly the allocator's (`allocO`). After a callee that allocates
(`callFresh`, `callO`) they are `allocO ++ J`, `J` one-byte ranges of bytes not data memory at the entry; a byte of `J`
a callee freed may be handed out again. `At2H.pruneJ` keeps of `J` only the bytes data memory now (the others are not
data memory at the entry either, so the frame holds without them); a fresh block is then apart from every outer range.

- `At2H.mallocH`: `malloc(n)` (libc's, `Alloc.Libc.mallocOk`: never null), its block `B`'s new heap range. The null
  check after it is refuted from the cut's facts (`rax ≠ 0` in `P'`); `Vec::with_capacity`'s header is then written by
  a leaf (`withCap` reads it as the empty vector).
-/

namespace X86.Auto

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel

@[expose] public section

section
variable [XHost] [AllocModel] {k : Nat} {m0 : MachineData} {fsz c : Nat} {J : List (BitVec 64 × Nat)}
  {A B : Cut2H} {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st1 : MachineState}
  {S : SState}

omit [AllocModel] in
open Classical in
/-- **The outer bytes that are no longer data memory dropped** (at a cut): what is left of `J` is data memory now. -/
theorem At2H.pruneJ {O : List (BitVec 64 × Nat)} (hA : At2H k m0 fsz (O ++ J) A P g st) (hJ : J1 m0 J) :
    At2H k m0 fsz (O ++ J.filter fun o => decide ((st.data.dmem.get? o.1).isSome)) A P g st := by
  have hsub : ∀ o ∈ O ++ J.filter (fun o => decide ((st.data.dmem.get? o.1).isSome)), o ∈ O ++ J := fun o ho =>
    (List.mem_append.mp ho).elim (List.mem_append_left _) fun h => List.mem_append_right _ (List.mem_filter.mp h).1
  refine ⟨hA.pc, hA.fixed, hA.wf, hA.m, hA.kept, hA.df, fun a ha => ?_,
    fun r b n hb o ho => hA.outer r b n hb o (hsub o ho), fun o ho => hA.onw o (hsub o ho), hA.born, hA.hnw,
    hA.hmap, fun x hx hx0 o ho => hA.hO x hx hx0 o (hsub o ho), hA.hpair, hA.hin, hA.hout, hA.p⟩
  by_cases hJa : InOuter J a
  · obtain ⟨o, ho, hin⟩ := hJa
    have h1 := hJ.2 o ho
    rw [h1] at hin
    have hao : a = o.1 := by unfold InRange at hin; bv_omega
    subst hao
    have h0 := hJ.1 o ho 0 (by omega)
    rw [BitVec.add_zero] at h0
    cases hs : st.data.dmem.get? o.1 with
    | none => rw [h0]
    | some v =>
      exact absurd (.inr (.inl (inOuter_append.mpr (.inr ⟨o, List.mem_filter.mpr ⟨ho, by rw [hs]; rfl⟩,
        by rw [h1]; unfold InRange; simp⟩)))) ha
  · refine hA.frame a fun h => ha ?_
    rcases h with h | ⟨o, ho, h⟩ | h
    · exact .inl h
    · rcases List.mem_append.mp ho with ho | ho
      · exact .inr (.inl ⟨o, List.mem_append_left _ ho, h⟩)
      · exact absurd ⟨o, ho, h⟩ hJa
    · exact .inr (.inr h)

/-- **A call to `malloc(n)`** (libc's, never null) with outer ranges `allocO ++ J`, `J`'s bytes data memory at the
cut (`At2H.pruneJ`): `B`'s new heap range the block. -/
theorem At2H.mallocH (hA : At2H k m0 fsz (allocO m0 fsz c ++ J) A P g st) (hw : AllocWin m0 fsz c) (hc : 0 < c)
    (hJ : ∀ o ∈ J, o.2 = 1 ∧ (st.data.dmem.get? o.1).isSome)
    (hm : Match (A.envAt k g st.data) S st1.data) {i : Nat}
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call "malloc" i))
    (hmal : Spec (Labels.label "malloc") MallocPre (Success MallocPost)) (hi : B.i = i) {σ0 : List (Nat × Sym)}
    {res : List (Reg64 × Nat)} {resM : List (Nat × Nat × Nat)} {lim : List (Nat × Nat × Nat)}
    (hok : callOk2H σ0 res resM A B S lim [] = true) (hfc : frameCall A.toCut S fsz = true)
    (hB : ∀ st2 : MachineState, Success MallocPost st1.data st2.data →
      heapOf (B.heap.drop A.heap.length) (B.envAt k (gCH σ0 res resM A B S (A.envAt k g st.data) st2.data) st2.data) =
        [(reg st2.data .rax, (reg st1.data .rdi).toNat)] ∧
      (∀ q ∈ B.aliases, q.1.eval (B.envAt k (gCH σ0 res resM A B S (A.envAt k g st.data) st2.data) st2.data) =
        (B.envAt k (gCH σ0 res resM A B S (A.envAt k g st.data) st2.data) st2.data).base q.2.1 +
          BitVec.ofInt 64 q.2.2) ∧
      P' (gCH σ0 res resM A B S (A.envAt k g st.data) st2.data) st2.data) :
    Eventually (stepX)
      (fun st2 => At2H k m0 fsz (allocO m0 fsz c ++ J) B P'
        (gCH σ0 res resM A B S (A.envAt k g st.data) st2.data) st2) st1 := by
  obtain ⟨hK0, hWm, hWn, hWg, hWo⟩ := At2H.winJ hA hw hm hfc (K := stack) (by omega)
  have hdf : st1.data.df = false := (hm.df.trans hA.df).trans hw.df
  have hk1 := hm.kept hA.wf
  refine At2H.call hA hm hpc hmal ⟨hK0, hWm, hWn, hWg, hdf⟩ hi hok fun st2 hq => ?_
  obtain ⟨hX, hal, hP⟩ := hB st2 hq
  obtain ⟨⟨-, hok2, hsv⟩, h0⟩ := hq
  obtain ⟨hF, -, -, hfr⟩ := hok2 h0
  obtain ⟨hnw, hnone, hmap, hreg⟩ := hF
  refine ⟨?_, hal, hP⟩
  rw [hX]
  refine CallEffH.one (hfr.mono fun a ha => ?_) hsv hnone hmap hnw fun hn o ho => ?_
  · rcases ha with ha | ha | ha
    · exact .inr (.inr ha)
    · exact .inr (.inl ⟨_, List.mem_append_left _ (reg_memO m0 fsz c), ha⟩)
    · exact .inr (.inl (by
        obtain ⟨o, ho, h⟩ := hWo a ha
        exact ⟨o, List.mem_append_left _ ho, h⟩))
  · rcases List.mem_append.mp ho with ho | ho
    · simp only [allocO, List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl
      · have hs := sep_fresh (hw.map.of_kept (hA.kept.trans hk1)) hnone
        show Apart _ _ (winBase m0 fsz c) (stack + c)
        unfold SepH at hs
        rcases hs with hs | hs | hs
        · omega
        · omega
        · unfold Apart at hs ⊢
          omega
      · exact hreg
    · obtain ⟨h1, h2⟩ := hJ o ho
      have hs := sep_fresh (y := o.1) (m := 1) (fun i hi => by
        rw [show i = 0 by omega, BitVec.add_zero]
        exact hk1 _ h2) hnone
      rw [h1]
      unfold SepH at hs
      rcases hs with hs | hs | hs
      · omega
      · omega
      · unfold Apart at hs ⊢
        omega

end

end

end X86.Auto
