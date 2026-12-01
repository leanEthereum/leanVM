module

public import X86.Auto.Frame

/-!
# Callees that write or move a caller's blocks; the function's own stores into them

A function that takes a structure by `&mut` (`Mem`, a `Vec` header, a map) calls callees that write its blocks, free
them, move them (`grow_one`, `realloc`) and allocate new ones, and stores into them itself through pointers it loads
after such a call. The frame model:

- **The erased entry** (`At2H.erase`): the cuts run over `eraseM m0 X`, `X` the structure's blocks at the entry, so
  their bytes, like every byte a callee allocates later, are not data memory at the (erased) entry. They start in
  the outer ranges as one-byte ranges (`xJ`). The contract's frame comes back by `erase_frame`/`erase_saved`.
- **One-byte outer ranges** `J` (`J1 m0 J`: not data memory at `m0`, one byte each), so a range can always be taken
  out of them whole: `∃ J, J1 m0 J ∧ At2H k m0 fsz (allocO m0 fsz c ++ J) …` at every cut.
- **A callee writing them** (`At2H.callO`): `callFresh` whose effect may also write `InOuter J` (the structure's
  blocks, whatever they are now); the bytes not data memory at the call join `J`.
- **The function's own stores** (`At2H.outToHeap`): a range of bytes in the outer ranges (a cell, `chains[len]`)
  becomes a heap range at a cut, its `J` bytes taken out; elements are then carved from it (`At2H.carveH`). Before the
  next mutating call, `At2H.heapToOut` gives the heap range back to `J`, one byte each.
-/

namespace X86.Auto

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel

@[expose] public section

/-- Outer ranges of bytes that were not data memory at `m0`, one byte each. -/
def J1 (m0 : MachineData) (J : List (BitVec 64 × Nat)) : Prop := Unm m0 J ∧ ∀ o ∈ J, o.2 = 1

/-- The bytes `x .. x + l` as one-byte ranges. -/
def bytesJ (x : BitVec 64) (l : Nat) : List (BitVec 64 × Nat) := (List.range l).map fun i => (x + BitVec.ofNat 64 i, 1)

theorem mem_bytesJ {x : BitVec 64} {l : Nat} {o : BitVec 64 × Nat} (h : o ∈ bytesJ x l) :
    ∃ i < l, o = (x + BitVec.ofNat 64 i, 1) := by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
  exact ⟨i, List.mem_range.mp hi, rfl⟩

theorem J1.append {m0 : MachineData} {J J' : List (BitVec 64 × Nat)} (h : J1 m0 J) (h' : J1 m0 J') :
    J1 m0 (J ++ J') :=
  ⟨Unm.append h.1 h'.1, fun o ho => (List.mem_append.mp ho).elim (h.2 o) (h'.2 o)⟩

theorem J1.bytes {m0 : MachineData} {x : BitVec 64} {l : Nat}
    (h : ∀ i < l, m0.dmem.get? (x + BitVec.ofNat 64 i) = none) : J1 m0 (bytesJ x l) :=
  ⟨fun o ho j hj => by
    obtain ⟨i, hi, rfl⟩ := mem_bytesJ ho
    rw [show j = 0 by simp at hj; omega, BitVec.add_zero]
    exact h i hi, fun o ho => by obtain ⟨i, -, rfl⟩ := mem_bytesJ ho; rfl⟩

theorem J1.free {m0 : MachineData} {d : DataMem} (hk : Kept m0.dmem d) : J1 m0 (freeJ d) :=
  ⟨unm_freeJ hk, fun _ ho => (mem_freeJ ho).1⟩

theorem J1.filter {m0 : MachineData} {J : List (BitVec 64 × Nat)} (h : J1 m0 J) (p : BitVec 64 × Nat → Bool) :
    J1 m0 (J.filter p) :=
  ⟨fun o ho => h.1 o (List.mem_filter.mp ho).1, fun o ho => h.2 o (List.mem_filter.mp ho).1⟩

/-- The erased bytes that were data memory at the entry, one byte each: where they start. -/
noncomputable def xJ (m0 : MachineData) (X : BitVec 64 → Prop) : List (BitVec 64 × Nat) :=
  junk (eraseM m0 X).dmem m0.dmem fun _ => False

theorem junk_some {m0 d : DataMem} {R : BitVec 64 → Prop} {o : BitVec 64 × Nat} (h : o ∈ junk m0 d R) :
    (d.get? o.1).isSome := by
  unfold junk at h
  obtain ⟨i, -, hi⟩ := List.mem_filterMap.mp h
  split at hi
  · rename_i hc
    cases hi
    exact hc.2.1
  · cases hi

theorem J1.xJ {m0 : MachineData} {X : BitVec 64 → Prop} : J1 (eraseM m0 X) (xJ m0 X) :=
  ⟨unm_junk, fun _ ho => (mem_junk ho).1⟩

/-- A one-byte range meeting `[x, x + l)` lies in it. -/
theorem one_in {x a : BitVec 64} {l : Nat} (hnw : NoWrap x l) (h : ¬Apart x l a 1) : InRange x l a := by
  unfold Apart at h
  unfold NoWrap at hnw
  rw [inRange_iff hnw]
  omega

theorem apart_one {b x : BitVec 64} {n l i : Nat} (hx : NoWrap x l) (hi : i < l)
    (h : SepH b n x l) (hn : 0 < n) : Apart b n (x + BitVec.ofNat 64 i) 1 := by
  unfold NoWrap at hx
  unfold SepH Apart at h
  unfold Apart
  rw [toNat_add_ofNat _ _ (by omega)]
  omega

section
variable [XHostV] {k : Nat} {m0 : MachineData} {fsz : Nat} {O J : List (BitVec 64 × Nat)} {A B : Cut2H}
  {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st1 : MachineState} {S : SState}

/-! ## The erased entry -/

/-- **The entry, `X` erased**: the cut over `eraseM m0 X`, `X`'s bytes the outer ranges `xJ`. `X` misses the
regions and the return address; the heap ranges (none at an entry) are apart from it. -/
theorem At2H.erase {X : BitVec 64 → Prop} (hA : At2H k m0 fsz O A P g st)
    (hX : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (A.regions g)[r]? = some (b, n) → ∀ a, InRange b n a → ¬X a)
    (hXr : ∀ i < 8, ¬X (rspOf m0 + BitVec.ofNat 64 i))
    (hXH : ∀ x ∈ A.H k g st.data, ∀ a, InRange x.1 x.2 a → ¬X a) :
    At2H k (eraseM m0 X) fsz (O ++ xJ m0 X) A P g st := by
  have hap : ∀ {b : BitVec 64} {n : Nat}, NoWrap b n → (∀ a, InRange b n a → ¬X a) →
      ∀ o ∈ xJ m0 X, Apart b n o.1 o.2 := by
    intro b n hnw hb o ho
    obtain ⟨h1, h2, -⟩ := mem_junk ho
    have hx : X o.1 := by
      by_cases hx : X o.1
      · exact hx
      · have := junk_some ho
        rw [← eraseM_out hx, h2] at this
        exact absurd this (by decide)
    rw [h1]
    by_cases hc : Apart b n o.1 1
    · exact hc
    · exact absurd hx (hb o.1 (one_in hnw hc))
  refine ⟨hA.pc, ⟨hA.fixed.regs, ?_, hA.fixed.base⟩, hA.wf, hA.m, fun a ha => hA.kept a ?_, hA.df,
    fun a ha => ?_, fun r b n hb o ho => ?_, fun o ho => ?_, fun r hr b n hb i hi => ?_, hA.hnw, hA.hmap,
    fun x hx hx0 o ho => ?_, hA.hpair, hA.hin, hA.hout, hA.p⟩
  · rw [hA.fixed.ret]
    exact (word_congr fun i hi => eraseM_out (hXr i hi)).symm
  · rw [eraseM_get] at ha
    split at ha
    · cases ha
    · exact ha
  · by_cases hx : X a
    · cases h0 : m0.dmem.get? a with
      | none =>
        rw [eraseM_none hx, ← h0]
        exact hA.frame a fun h => ha (h.elim .inl fun h => .inr (h.elim
          (fun ⟨o, ho, h⟩ => .inl ⟨o, List.mem_append_left _ ho, h⟩) .inr))
      | some v =>
        exact absurd (.inr (.inl (inOuter_append.mpr (.inr (in_junk (eraseM_none hx) (by rw [h0]; rfl)
          (fun h => h)))))) ha
    · rw [eraseM_out hx]
      exact hA.frame a fun h => ha (h.elim .inl fun h => .inr (h.elim
        (fun ⟨o, ho, h⟩ => .inl ⟨o, List.mem_append_left _ ho, h⟩) .inr))
  · rcases List.mem_append.mp ho with ho | ho
    · exact hA.outer r b n hb o ho
    · exact hap (hA.wf.noWrap r b n hb) (hX r b n hb) o ho
  · rcases List.mem_append.mp ho with ho | ho
    · exact hA.onw o ho
    · rw [(mem_junk ho).1]
      unfold NoWrap
      exact o.1.isLt
  · rw [eraseM_get]
    split
    · rfl
    · exact hA.born r hr b n hb i hi
  · rcases List.mem_append.mp ho with ho | ho
    · exact hA.hO x hx hx0 o ho
    · exact hap (hA.hnw x hx) (hXH x hx) o ho

/-! ## Outer bytes as a heap range, and back -/

open Classical in
/-- **Outer bytes become a heap range** `e` (at a cut, no instruction): the one-byte ranges of `J` it meets are taken
out; the range is data memory, apart from the other outer ranges `O`, the regions and the heap ranges. -/
theorem At2H.outToHeap (hA : At2H k m0 fsz (O ++ J) A P g st) (hr : A.hregs = []) (hJ : ∀ o ∈ J, o.2 = 1)
    {e : Sym × Sym} {x : BitVec 64} {l : Nat}
    (he : (e.1.eval (A.envAt k g st.data), (e.2.eval (A.envAt k g st.data)).toNat) = (x, l)) (hnw : NoWrap x l)
    (hmap : Mapped st.data.dmem x l) (hO : 0 < l → ∀ o ∈ O, Apart x l o.1 o.2)
    (hsep : ∀ y ∈ A.H k g st.data, SepH y.1 y.2 x l)
    (hreg : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (A.regions g)[r]? = some (b, n) → SepH b n x l)
    (hP : P' g st.data) :
    At2H k m0 fsz (O ++ J.filter fun o => decide (Apart x l o.1 o.2)) { A with heap := A.heap ++ [e], hregs := [] }
      P' g st := by
  have hH : Cut2H.H { A with heap := A.heap ++ [e], hregs := [] } k g st.data = A.H k g st.data ++ [(x, l)] := by
    show heapOf (A.heap ++ [e]) _ = _
    rw [heapOf_append]
    show A.H k g st.data ++ [(e.1.eval (A.envAt k g st.data), (e.2.eval (A.envAt k g st.data)).toNat)] = _
    rw [he]
  have hsub : ∀ o ∈ O ++ J.filter (fun o => decide (Apart x l o.1 o.2)), o ∈ O ++ J := fun o ho =>
    (List.mem_append.mp ho).elim (List.mem_append_left _) fun h => List.mem_append_right _ (List.mem_filter.mp h).1
  refine ⟨hA.pc, hA.fixed, hA.wf, hA.m, hA.kept, hA.df, hA.frame.mono fun a h => ?_,
    fun r b n hb o ho => hA.outer r b n hb o (hsub o ho), fun o ho => hA.onw o (hsub o ho), hA.born, ?_, ?_,
    ?_, ?_, fun q hq => (by cases hq), fun r b n hb _ y hy => ?_, hP⟩
  · rw [hH]
    rcases h with h | ⟨o, ho, h⟩ | ⟨o, ho, h⟩
    · exact .inl h
    · rcases List.mem_append.mp ho with ho | ho
      · exact .inr (.inl ⟨o, List.mem_append_left _ ho, h⟩)
      · by_cases hc : Apart x l o.1 o.2
        · exact .inr (.inl ⟨o, List.mem_append_right _ (List.mem_filter.mpr ⟨ho, decide_eq_true hc⟩), h⟩)
        · have h1 := hJ o ho
          rw [h1] at hc h
          have : a = o.1 := by
            unfold InRange at h
            bv_omega
          subst this
          exact .inr (.inr ⟨(x, l), List.mem_append_right _ (List.mem_singleton_self _), one_in hnw hc⟩)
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
    intro y hy hy0 o ho
    rcases List.mem_append.mp hy with hy | hy
    · exact hA.hO y hy hy0 o (hsub o ho)
    · rw [List.mem_singleton] at hy
      subst hy
      rcases List.mem_append.mp ho with ho | ho
      · exact hO hy0 o ho
      · exact of_decide_eq_true (List.mem_filter.mp ho).2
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

/-- **A heap range given back to the outer ranges**, one byte each (at a cut, no instruction): the last one, its bytes
not data memory at the entry; the regions nonempty. -/
theorem At2H.heapToOut (hA : At2H k m0 fsz O A P g st) (hr : A.hregs = []) {T : List (Sym × Sym)} {e : Sym × Sym}
    (hh : A.heap = T ++ [e]) {x : BitVec 64} {l : Nat}
    (he : (e.1.eval (A.envAt k g st.data), (e.2.eval (A.envAt k g st.data)).toNat) = (x, l))
    (hpos : A.rs.all (fun q => decide (0 < q.2)) = true) :
    At2H k m0 fsz (O ++ bytesJ x l) { A with heap := T, hregs := [] } P g st := by
  have hH : A.H k g st.data = Cut2H.H { A with heap := T, hregs := [] } k g st.data ++ [(x, l)] := by
    show heapOf A.heap _ = heapOf T _ ++ _
    rw [hh, heapOf_append]
    show _ ++ [(e.1.eval (A.envAt k g st.data), (e.2.eval (A.envAt k g st.data)).toNat)] = _
    rw [he]
  have hxl : (x, l) ∈ A.H k g st.data := by rw [hH]; exact List.mem_append_right _ (List.mem_singleton_self _)
  have hxnw := hA.hnw _ hxl
  have memT : ∀ y ∈ Cut2H.H { A with heap := T, hregs := [] } k g st.data, y ∈ A.H k g st.data := fun y hy => by
    rw [hH]; exact List.mem_append_left _ hy
  have hpw := hA.hpair
  rw [hH] at hpw
  have hTx : ∀ y ∈ Cut2H.H { A with heap := T, hregs := [] } k g st.data, SepH y.1 y.2 x l := fun y hy =>
    (List.pairwise_append.mp hpw).2.2 y hy _ (List.mem_singleton_self _)
  have hrpos : ∀ r b n, (A.regions g)[r]? = some (b, n) → 0 < n := fun r b n hb => by
    rw [Cut.regions_get] at hb
    cases hq : A.rs[r]? with
    | none => rw [hq] at hb; cases hb
    | some q =>
      rw [hq] at hb
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb
      have := List.all_eq_true.mp hpos q (List.mem_of_getElem? hq)
      rw [← hb.2]
      exact of_decide_eq_true this
  refine ⟨hA.pc, hA.fixed, hA.wf, hA.m, hA.kept, hA.df, hA.frame.mono fun a h => ?_, fun r b n hb o ho => ?_,
    fun o ho => ?_, hA.born, fun y hy => hA.hnw y (memT y hy), fun y hy => hA.hmap y (memT y hy),
    fun y hy hy0 o ho => ?_, (List.pairwise_append.mp hpw).1, fun q hq => (by cases hq),
    fun r b n hb _ y hy => hA.hout r b n hb (by simp [isH, hr]) y (memT y hy), hA.p⟩
  · rcases h with h | h | ⟨o, ho, h⟩
    · exact .inl h
    · exact .inr (.inl ((inOuter_append).mpr (.inl h)))
    · rw [hH] at ho
      rcases List.mem_append.mp ho with ho | ho
      · exact .inr (.inr ⟨o, ho, h⟩)
      · rw [List.mem_singleton] at ho
        subst ho
        unfold NoWrap at hxnw
        have h' := (inRange_iff hxnw).mp h
        refine .inr (.inl (inOuter_append.mpr (.inr ⟨_, List.mem_map.mpr ⟨a.toNat - x.toNat,
          List.mem_range.mpr (by simp only at h'; omega), rfl⟩, ?_⟩)))
        show InRange (x + BitVec.ofNat 64 (a.toNat - x.toNat)) 1 a
        rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by simp only at h'; omega)]; simp only at h'; omega),
          toNat_add_ofNat _ _ (by simp only at h'; omega)]
        simp only at h'
        omega
  · rcases List.mem_append.mp ho with ho | ho
    · exact hA.outer r b n hb o ho
    · obtain ⟨i, hi, rfl⟩ := mem_bytesJ ho
      exact apart_one hxnw hi (hA.hout r b n hb (by simp [isH, hr]) _ hxl)
        (hrpos r b n hb)
  · rcases List.mem_append.mp ho with ho | ho
    · exact hA.onw o ho
    · obtain ⟨i, -, rfl⟩ := mem_bytesJ ho
      unfold NoWrap
      exact (x + BitVec.ofNat 64 i).isLt
  · rcases List.mem_append.mp ho with ho | ho
    · exact hA.hO y (memT y hy) hy0 o ho
    · obtain ⟨i, hi, rfl⟩ := mem_bytesJ ho
      exact apart_one hxnw hi (hTx y hy) hy0

/-! ## Read-only caller data as a heap range (pointer chasing) -/

omit [XHostV] in
/-- Data memory at the entry is apart from one-byte outer ranges of bytes that were not. -/
theorem apart_J1 {x : BitVec 64} {n : Nat} (hb : Mapped m0.dmem x n) (hnw : NoWrap x n) (hJ : J1 m0 J) :
    ∀ o ∈ J, Apart x n o.1 o.2 := by
  intro o ho
  have h1 := hJ.2 o ho
  have h2 := hJ.1 o ho 0 (by omega)
  rw [BitVec.add_zero] at h2
  unfold Apart
  rw [h1]
  unfold NoWrap at hnw
  by_cases hc : x.toNat + n ≤ o.1.toNat
  · exact .inl hc
  by_cases hc2 : o.1.toNat + 1 ≤ x.toNat
  · exact .inr hc2
  exfalso
  have := hb (o.1.toNat - x.toNat) (by omega)
  rw [show x + BitVec.ofNat 64 (o.1.toNat - x.toNat) = o.1 from by
    apply BitVec.eq_of_toNat_eq
    rw [toNat_add_ofNat _ _ (by omega)]
    omega, h2] at this
  cases this

/-- **Bytes outside the cut's frame are as at the entry**: a range apart from the dirty ranges' regions, the outer
ranges and the heap ranges (a caller's read-only data, before `At2H.addHeap` makes it a heap range). -/
theorem At2H.unchanged (hA : At2H k m0 fsz O A P g st) {x : BitVec 64} {n : Nat} (hnw : NoWrap x n)
    (hd : A.dirty.all (fun q => decide (q.2.2 ≤ sizeAt A.toCut q.1)) = true)
    (hreg : ∀ (r : Nat) (b : BitVec 64) (nb : Nat), (A.regions g)[r]? = some (b, nb) → Apart x n b nb)
    (hO : ∀ o ∈ O, Apart x n o.1 o.2) (hH : ∀ y ∈ A.H k g st.data, SepH y.1 y.2 x n) :
    ∀ i < n, st.data.dmem.get? (x + BitVec.ofNat 64 i) = m0.dmem.get? (x + BitVec.ofNat 64 i) := by
  intro i hi
  unfold NoWrap at hnw
  have hx : (x + BitVec.ofNat 64 i).toNat = x.toNat + i := toNat_add_ofNat _ _ (by omega)
  refine hA.frame _ fun h => ?_
  rcases h with ⟨q, hq, b, sz, hb, h1, h2⟩ | ⟨o, ho, h⟩ | ⟨y, hy, h⟩
  · have hb' : (A.regions g)[q.1]? = some (b, sz) := hb
    have hap := hreg q.1 b sz hb'
    have hle := of_decide_eq_true (List.all_eq_true.mp hd q hq)
    rw [sizeAt_of hb'] at hle
    unfold Apart at hap
    rw [hx] at h1 h2
    omega
  · have hap := hO o ho
    have honw := hA.onw o ho
    unfold NoWrap at honw
    rw [inRange_iff honw, hx] at h
    unfold Apart at hap
    omega
  · have hs := hH y hy
    have hynw := hA.hnw y hy
    unfold NoWrap at hynw
    rw [inRange_iff hynw, hx] at h
    unfold SepH Apart at hs
    omega

/-- **A read-only heap range dropped** (the last, its bytes as at the entry). -/
theorem At2H.dropRO (hA : At2H k m0 fsz O A P g st) (hr : A.hregs = []) {T : List (Sym × Sym)} {e : Sym × Sym}
    (hh : A.heap = T ++ [e]) {x : BitVec 64} {l : Nat}
    (he : (e.1.eval (A.envAt k g st.data), (e.2.eval (A.envAt k g st.data)).toNat) = (x, l))
    (hro : ∀ i < l, st.data.dmem.get? (x + BitVec.ofNat 64 i) = m0.dmem.get? (x + BitVec.ofNat 64 i)) :
    At2H k m0 fsz O { A with heap := T, hregs := [] } P g st := by
  have hH : A.H k g st.data = Cut2H.H { A with heap := T, hregs := [] } k g st.data ++ [(x, l)] := by
    show heapOf A.heap _ = heapOf T _ ++ _
    rw [hh, heapOf_append]
    show _ ++ [(e.1.eval (A.envAt k g st.data), (e.2.eval (A.envAt k g st.data)).toNat)] = _
    rw [he]
  have hxl : (x, l) ∈ A.H k g st.data := by rw [hH]; exact List.mem_append_right _ (List.mem_singleton_self _)
  have hxnw : NoWrap x l := hA.hnw _ hxl
  have memT : ∀ y ∈ Cut2H.H { A with heap := T, hregs := [] } k g st.data, y ∈ A.H k g st.data := fun y hy => by
    rw [hH]; exact List.mem_append_left _ hy
  have hpw := hA.hpair
  rw [hH] at hpw
  refine ⟨hA.pc, hA.fixed, hA.wf, hA.m, hA.kept, hA.df, fun a ha => ?_, hA.outer, hA.onw, hA.born,
    fun y hy => hA.hnw y (memT y hy), fun y hy => hA.hmap y (memT y hy), fun y hy => hA.hO y (memT y hy),
    (List.pairwise_append.mp hpw).1, fun q hq => (by cases hq),
    fun r b n hb _ y hy => hA.hout r b n hb (by simp [isH, hr]) y (memT y hy), hA.p⟩
  by_cases hin : InRange x l a
  · unfold NoWrap at hxnw
    obtain ⟨h1, h2⟩ := (inRange_iff hxnw).mp hin
    have := hro (a.toNat - x.toNat) (by omega)
    rwa [show x + BitVec.ofNat 64 (a.toNat - x.toNat) = a from by
      apply BitVec.eq_of_toNat_eq
      rw [toNat_add_ofNat _ _ (by omega)]
      omega] at this
  · refine hA.frame a fun h => ha ?_
    rcases h with h | h | ⟨y, hy, h⟩
    · exact .inl h
    · exact .inr (.inl h)
    · rw [hH] at hy
      rcases List.mem_append.mp hy with hy | hy
      · exact .inr (.inr ⟨y, hy, h⟩)
      · rw [List.mem_singleton] at hy
        subst hy
        exact absurd h hin

/-! ## Calls that write the outer bytes -/

/-- What a leaf from cut `A` may have changed since the entry: `A`'s dirty ranges and the leaf's writes, the outer
ranges, the heap ranges. -/
def LeafFoot (A : Cut2H) (k : Nat) (g : Nat → BitVec 64) (d : MachineData) (O : List (BitVec 64 × Nat))
    (S : SState) (a : BitVec 64) : Prop :=
  InLim (A.envAt k g d) (A.dirty ++ limOf S) a ∨ InOuter O a ∨ InOuter (A.H k g d) a

theorem At2H.leafFoot (hA : At2H k m0 fsz O A P g st) (hm : Match (A.envAt k g st.data) S st1.data) :
    SameOutside m0.dmem st1.data.dmem (LeafFoot A k g st.data O S) := by
  refine (hA.frame.trans (hm.sameOutside_within hA.wf (writesWithin_limOf S))).mono fun a h => ?_
  rcases h with (⟨q, hq, h⟩ | h | h) | ⟨q, hq, h⟩
  · exact .inl ⟨q, List.mem_append_left _ hq, h⟩
  · exact .inr (.inl h)
  · exact .inr (.inr h)
  · exact .inl ⟨q, List.mem_append_right _ hq, h⟩

variable [AllocModel] {c : Nat}

/-- `callOkF` with the named values `σ0` born at the call and the word results `resM` (`.call … (born := σ0)
(resM := resM)`). -/
def callOkO (σ0 : List (Nat × Sym)) (fsz : Nat) (res : List (Reg64 × Nat)) (resM : List (Nat × Nat × Nat))
    (A B : Cut2H) (S : SState) (clim : List (Nat × Nat × Nat)) : Bool :=
  callOk2H σ0 res resM A B (relinE σ0 A.toCut B.toCut S) (limOf S) clim && frameCall A.toCut S fsz &&
    decide (B.heap.length ≤ A.heap.length) && aliasVarOk B

/-- **A call of a callee that writes or moves the caller's blocks** (`callFresh` whose effect may also write the
one-byte outer ranges `J`: the blocks of a structure the cuts erased, and every byte allocated since). Its
precondition and effect see the caller's frame as `LeafFoot` (dirty caller regions, a `&mut` header, included). -/
theorem At2H.callO (hA : At2H k m0 fsz (allocO m0 fsz c ++ J) A P g st) (hJ : J1 m0 J) (hw : AllocWin m0 fsz c)
    {l : Label} {Pc : MachineData → Prop} {Qc : MachineData → MachineData → Prop} {σ0 : List (Nat × Sym)}
    (hspec : Spec (Labels.label l) Pc Qc) {res : List (Reg64 × Nat)} {resM : List (Nat × Nat × Nat)}
    {clim : List (Nat × Nat × Nat)} {i : Nat} {cs : List (SBool × Bool)}
    (hok : callOkO σ0 fsz res resM A B S clim = true) (hi : B.i = i) {K : Nat} (hK : K ≤ stack + c)
    (hPc : ∀ st1 : MachineState, Match (A.envAt k g st.data) S st1.data → Kept m0.dmem st1.data.dmem →
      SameOutside m0.dmem st1.data.dmem (LeafFoot A k g st.data (allocO m0 fsz c ++ J) S) →
      st1.data.df = m0.df → rspOf st1.data = rspOf m0 - BitVec.ofNat 64 fsz → K ≤ (rspOf st1.data).toNat →
      Mapped st1.data.dmem (rspOf st1.data - BitVec.ofNat 64 K) (K + 8) →
      NoWrap (rspOf st1.data - BitVec.ofNat 64 K) (K + 8) →
      Apart (rspOf st1.data - BitVec.ofNat 64 K) (K + 8) base size → Pc st1.data)
    (hB : ∀ st1 st2 : MachineState, Match (A.envAt k g st.data) S st1.data →
      SameOutside m0.dmem st1.data.dmem (LeafFoot A k g st.data (allocO m0 fsz c ++ J) S) →
      Qc st1.data st2.data →
      SameOutside st1.data.dmem st2.data.dmem (fun a => InLim (A.envAt k g st.data) clim a ∨
        InRange (rspOf st1.data - BitVec.ofNat 64 K) K a ∨ InRange base size a ∨ st1.data.dmem.get? a = none ∨
        InOuter J a) ∧
      Saved st1.data st2.data ∧
      P' (gCH σ0 res resM A B (relinE σ0 A.toCut B.toCut S) (A.envAt k g st.data) st2.data) st2.data) :
    ∀ st1, Leaf.Holds (A.envAt k g st.data) k ⟨cs, S, .call l i⟩ st1 →
      Eventually (stepX) (fun st2 => ∃ J', J1 m0 J' ∧ At2H k m0 fsz (allocO m0 fsz c ++ J') B P'
        (gCH σ0 res resM A B (relinE σ0 A.toCut B.toCut S) (A.envAt k g st.data) st2.data) st2) st1 := by
  simp only [callOkO, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨hcall, hfc⟩, hhl⟩, hal⟩ := hok
  intro st1 ⟨hm, _, hpc⟩
  obtain ⟨hK0, hWm, hWn, hWg, hWo⟩ := At2H.winJ hA hw hm hfc hK
  have hk1 := hm.kept hA.wf
  have hfoot := At2H.leafFoot hA hm
  have hPc' := hPc st1 hm (hA.kept.trans hk1) hfoot (hm.df.trans hA.df) (hA.rsp_call hm hfc) hK0 hWm hWn hWg
  have hA' := At2H.addFree hA hk1
  rw [List.append_assoc] at hA'
  refine Eventually.mono (At2H.call hA' (relinE_match σ0 A.toCut B.toCut hm) hpc hspec hPc' hi hcall
    fun st2 hq => ?_) fun st2 h => ⟨_, hJ.append (J1.free (hA.kept.trans hk1)), h⟩
  obtain ⟨hf, hs, hP⟩ := hB st1 st2 hm hfoot hq
  refine ⟨?_, aliases_var hal _ _ _, hP⟩
  rw [List.drop_eq_nil_of_le hhl]
  refine CallEffH.nil (hf.mono fun a h => ?_) hs
  rcases h with h | h | h | h | ⟨o, ho, h⟩
  · exact .inl h
  · obtain ⟨o, ho, h⟩ := hWo a h
    exact .inr ⟨o, List.mem_append_left _ ho, h⟩
  · exact .inr ⟨_, List.mem_append_left _ (reg_memO m0 fsz c), h⟩
  · obtain ⟨o, ho, h'⟩ := in_freeJ h
    exact .inr ⟨o, List.mem_append_right _ (List.mem_append_right _ ho), h'⟩
  · exact .inr ⟨o, List.mem_append_right _ (List.mem_append_left _ ho), h⟩

end

end

end X86.Auto
