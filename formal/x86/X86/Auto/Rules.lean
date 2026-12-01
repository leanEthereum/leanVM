module

public import X86.Auto.Kit

/-!
# Autoproof rules: a leaf by its kind of stop, a callee by its contract, a view kept or extended

Each rule takes a leaf of a walk from a cut and one decision (`nextOk`, `addOk`, `exitOk'`, `callOkS`) whose
arguments are read off the leaf (`limOf`: its writes; `rspOff`: RSP at a call), never written in a proof.

- `leafTo`: a leaf at a cut; `leafAdd`: the same with one more heap range (named values give its ends);
  `leafRet`: a return, its frame as the footprint (`Foot`).
- `StackSpec`, `At2H.callStack`: a callee that writes only its stack, `K` bytes below its entry RSP, called from the
  frame: its precondition from the caller's footprint and the window's place (`Within`, alignment), the heap ranges
  kept (`KeepH`).
- `Elems`, `Local`: a view of a heap range as elements (`R t` of element `t`), kept by `Elems.keep` and extended by
  `Elems.push`.
- `gOf_eq`, `gC_eq_reg`, `gC_eq_sv`: a named value after an edge or a call as its transfer term (`auto_ghosts`).
-/

namespace X86.Auto

open X86.Sym X86.Cfg

@[expose] public section

/-- The ranges a leaf writes, one per write. -/
def limOf (S : SState) : List (Nat × Nat × Nat) := S.mem.map fun w => (w.r, w.off, w.off + w.n)

/-- RSP's offset in region 0 at a leaf. -/
def rspOff (S : SState) : Nat := match S.reg .rsp with
  | some (.ptr 0 o) => o.toNat
  | _ => 0

/-! ## Named values after an edge -/

section
variable [Labels]

theorem gOf_eq (σ : List (Nat × Sym)) (env : Env) (j : Nat) (t : Sym) (h : sv σ j = t) :
    gOf σ env j = t.eval env := by
  rw [← h]
  rfl

/-- A result's register after a call. -/
def gCres (res : List (Reg64 × Nat)) (j : Nat) : Option Reg64 := (res.find? fun q => q.2 == j).map (·.1)

/-- A result in memory after a call. -/
def gCresM (resM : List (Nat × Nat × Nat)) (j : Nat) : Bool := (resM.find? fun q => q.2.2 == j).isSome

theorem gC_eq_reg (σ0 : List (Nat × Sym)) (res : List (Reg64 × Nat)) (resM : List (Nat × Nat × Nat)) (A B : Cut2)
    (S : SState) (env : Env) (d2 : MachineData) (j : Nat) (r : Reg64) (h : gCres res j = some r) :
    gC σ0 res resM A B S env d2 j = d2.regs.get64 r := by
  unfold gC
  unfold gCres at h
  cases hf : res.find? (fun q => q.2 == j) with
  | none => rw [hf] at h; cases h
  | some q =>
    rw [hf] at h
    simp only [Option.map_some, Option.some.injEq] at h
    rw [← h]

theorem gC_eq_sv (σ0 : List (Nat × Sym)) (res : List (Reg64 × Nat)) (resM : List (Nat × Nat × Nat)) (A B : Cut2)
    (S : SState) (env : Env) (d2 : MachineData) (j : Nat) (t : Sym) (h : gCres res j = none)
    (hm : gCresM resM j = false) (ht : sv (infer σ0 (exOf res resM) A.toCut B.toCut S) j = t) :
    gC σ0 res resM A B S env d2 j = t.eval env := by
  unfold gC
  unfold gCres at h
  unfold gCresM at hm
  cases hf : res.find? (fun q => q.2 == j) with
  | some q => rw [hf] at h; cases h
  | none =>
    cases hf' : resM.find? (fun q => q.2.2 == j) with
    | some q => rw [hf'] at hm; cases hm
    | none => simp only [ht]

end

/-! ## Views -/

/-- `R` reads only the `e` bytes at its address. -/
def Local (R : Nat → DataMem → BitVec 64 → Prop) (e : Nat) : Prop :=
  ∀ t d d' a, (∀ i < e, d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) → R t d a → R t d' a

/-- **A view**: element `t`, `e` bytes at `b + e t`, satisfies `R t` for `lo ≤ t < hi`. -/
def Elems (R : Nat → DataMem → BitVec 64 → Prop) (d : DataMem) (b : BitVec 64) (e lo hi : Nat) : Prop :=
  ∀ t, lo ≤ t → t < hi → R t d (b + BitVec.ofNat 64 (e * t))

/-- A word view is local. -/
theorem local_word (f : Nat → BitVec 64) : Local (fun t d a => word d a = f t) 8 :=
  fun _ _ _ _ h hw => (word_congr fun i hi => h i hi).trans hw

/-- **A view kept**: every element's bytes kept. -/
theorem Elems.keep {R : Nat → DataMem → BitVec 64 → Prop} {d d' : DataMem} {b : BitVec 64} {e lo hi : Nat}
    (hl : Local R e) (h : Elems R d b e lo hi)
    (hk : ∀ t, lo ≤ t → t < hi → ∀ i < e, d'.get? (b + BitVec.ofNat 64 (e * t) + BitVec.ofNat 64 i) =
      d.get? (b + BitVec.ofNat 64 (e * t) + BitVec.ofNat 64 i)) : Elems R d' b e lo hi :=
  fun t h1 h2 => hl t d d' _ (hk t h1 h2) (h t h1 h2)

/-- **A view extended** by element `hi`, the others kept. -/
theorem Elems.push {R : Nat → DataMem → BitVec 64 → Prop} {d d' : DataMem} {b : BitVec 64} {e lo hi : Nat}
    (hl : Local R e) (h : Elems R d b e lo hi)
    (hk : ∀ t, lo ≤ t → t < hi → ∀ i < e, d'.get? (b + BitVec.ofNat 64 (e * t) + BitVec.ofNat 64 i) =
      d.get? (b + BitVec.ofNat 64 (e * t) + BitVec.ofNat 64 i))
    (hn : R hi d' (b + BitVec.ofNat 64 (e * hi))) : Elems R d' b e lo (hi + 1) := fun t h1 h2 => by
  rcases Nat.lt_or_ge t hi with ht | ht
  · exact hl t d d' _ (hk t h1 ht) (h t h1 ht)
  · obtain rfl : t = hi := by omega
    exact hn

/-- An empty view. -/
theorem Elems.nil {R : Nat → DataMem → BitVec 64 → Prop} {d : DataMem} {b : BitVec 64} {e lo : Nat} :
    Elems R d b e lo lo := fun _ h1 h2 => absurd h2 (by omega)

/-! ## The caller's registers as fixed ghosts -/

section
variable {m0 : MachineData} {fsz : Nat} {g : Nat → BitVec 64}

theorem Fixed.rax (h : Fixed m0 fsz g) : g 0 = m0.regs.get64 .rax := h.regs .rax
theorem Fixed.rbx (h : Fixed m0 fsz g) : g 1 = m0.regs.get64 .rbx := h.regs .rbx
theorem Fixed.rcx (h : Fixed m0 fsz g) : g 2 = m0.regs.get64 .rcx := h.regs .rcx
theorem Fixed.rdx (h : Fixed m0 fsz g) : g 3 = m0.regs.get64 .rdx := h.regs .rdx
theorem Fixed.rsi (h : Fixed m0 fsz g) : g 4 = m0.regs.get64 .rsi := h.regs .rsi
theorem Fixed.rdi (h : Fixed m0 fsz g) : g 5 = m0.regs.get64 .rdi := h.regs .rdi
theorem Fixed.rsp (h : Fixed m0 fsz g) : g 6 = m0.regs.get64 .rsp := h.regs .rsp
theorem Fixed.rbp (h : Fixed m0 fsz g) : g 7 = m0.regs.get64 .rbp := h.regs .rbp
theorem Fixed.r8 (h : Fixed m0 fsz g) : g 8 = m0.regs.get64 .r8 := h.regs .r8
theorem Fixed.r9 (h : Fixed m0 fsz g) : g 9 = m0.regs.get64 .r9 := h.regs .r9
theorem Fixed.r10 (h : Fixed m0 fsz g) : g 10 = m0.regs.get64 .r10 := h.regs .r10
theorem Fixed.r11 (h : Fixed m0 fsz g) : g 11 = m0.regs.get64 .r11 := h.regs .r11
theorem Fixed.r12 (h : Fixed m0 fsz g) : g 12 = m0.regs.get64 .r12 := h.regs .r12
theorem Fixed.r13 (h : Fixed m0 fsz g) : g 13 = m0.regs.get64 .r13 := h.regs .r13
theorem Fixed.r14 (h : Fixed m0 fsz g) : g 14 = m0.regs.get64 .r14 := h.regs .r14
theorem Fixed.r15 (h : Fixed m0 fsz g) : g 15 = m0.regs.get64 .r15 := h.regs .r15

end

/-! ## Heap ranges kept -/

/-- The bytes of the heap ranges `H` kept from `d` to `d'`. -/
def KeepH (H : List (BitVec 64 × Nat)) (d d' : DataMem) : Prop :=
  ∀ x ∈ H, ∀ a, InRange x.1 x.2 a → d'.get? a = d.get? a

theorem KeepH.trans {H : List (BitVec 64 × Nat)} {d1 d2 d3 : DataMem} (h1 : KeepH H d1 d2) (h2 : KeepH H d2 d3) :
    KeepH H d1 d3 := fun x hx a ha => (h2 x hx a ha).trans (h1 x hx a ha)

/-- Bytes `[y, y + n)` inside a kept heap range. -/
theorem KeepH.at {H : List (BitVec 64 × Nat)} {d d' : DataMem} (h : KeepH H d d') {x : BitVec 64 × Nat} (hx : x ∈ H)
    (hnw : NoWrap x.1 x.2) {y : BitVec 64} {n : Nat} (hy : Within y n x.1 x.2) :
    ∀ i < n, d'.get? (y + BitVec.ofNat 64 i) = d.get? (y + BitVec.ofNat 64 i) := fun i hi => by
  refine h x hx _ ?_
  unfold Within at hy
  unfold NoWrap at hnw
  rw [inRange_iff hnw, toNat_add_ofNat _ _ (by omega)]
  omega

/-- The view's elements `lo..hi` in heap range `x`, element `t` at `x + e (t - lo)`. -/
def ElemsIn (b : BitVec 64) (e lo : Nat) (x : BitVec 64 × Nat) (hi : Nat) : Prop :=
  0 < e ∧ NoWrap x.1 x.2 ∧ e * (hi - lo) ≤ x.2 ∧
    ∀ t, lo ≤ t → t < hi → b + BitVec.ofNat 64 (e * t) = x.1 + BitVec.ofNat 64 (e * (t - lo))

theorem ElemsIn.at {b : BitVec 64} {e lo hi : Nat} {x : BitVec 64 × Nat} (h : ElemsIn b e lo x hi) {t : Nat}
    (h1 : lo ≤ t) (h2 : t < hi) :
    (b + BitVec.ofNat 64 (e * t)).toNat = x.1.toNat + e * (t - lo) ∧ e * (t - lo) + e ≤ e * (hi - lo) ∧
      x.1.toNat + x.2 ≤ 2 ^ 64 ∧ e * (hi - lo) ≤ x.2 := by
  obtain ⟨he, hnw, hle, hidx⟩ := h
  unfold NoWrap at hnw
  have h3 : e * (t - lo) + e ≤ e * (hi - lo) := by
    rw [← Nat.mul_succ]
    exact Nat.mul_le_mul_left _ (by omega)
  rw [hidx t h1 h2, toNat_add_ofNat _ _ (by omega)]
  exact ⟨rfl, h3, hnw, hle⟩

theorem ElemsIn.atj {b : BitVec 64} {e lo hi : Nat} {x : BitVec 64 × Nat} (h : ElemsIn b e lo x hi) {t j : Nat}
    (h1 : lo ≤ t) (h2 : t < hi) (hj : j < e) :
    (b + BitVec.ofNat 64 (e * t) + BitVec.ofNat 64 j).toNat = x.1.toNat + e * (t - lo) + j := by
  obtain ⟨h, h3, hnw, hle⟩ := h.at h1 h2
  rw [toNat_add_ofNat (b + BitVec.ofNat 64 (e * t)) j (by rw [h]; omega), h]

/-- **A view kept** through a step keeping its heap range. -/
theorem Elems.keepH {R : Nat → DataMem → BitVec 64 → Prop} {d d' : DataMem} {b : BitVec 64} {e lo hi : Nat}
    (hl : Local R e) (hd : Elems R d b e lo hi) {H : List (BitVec 64 × Nat)} (hk : KeepH H d d')
    {x : BitVec 64 × Nat} (hx : x ∈ H) (hin : ElemsIn b e lo x hi) : Elems R d' b e lo hi :=
  hd.keep hl fun t h1 h2 j hj => hk x hx _ (by
    obtain ⟨h, h3, hnw, hle⟩ := hin.at h1 h2
    rw [inRange_iff hnw, hin.atj h1 h2 hj]
    omega)

section
variable [XHostV] {k : Nat} {m0 : MachineData} {fsz : Nat} {O : List (BitVec 64 × Nat)} {A B : Cut2H}
  {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState} {S : SState}

/-- A range of a region that is not an element region misses every heap range. -/
theorem At2H.offHeap_byte (hA : At2H k m0 fsz O A P g st) {l : List (Nat × Nat × Nat)} (hl : offHeap A l = true)
    {x : BitVec 64 × Nat} (hx : x ∈ A.H k g st.data) {a : BitVec 64} (ha : InRange x.1 x.2 a)
    (hin : InLim (A.envAt k g st.data) l a) : False := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := hin
  have hq' := List.all_eq_true.mp hl q hq
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hq'
  have hbA : (A.regions g)[q.1]? = some (b, sz) := hb
  rw [sizeAt_of hbA] at hq'
  have hs := hA.hout q.1 b sz hbA hq'.1 x hx
  have hnw := hA.hnw x hx
  unfold NoWrap at hnw
  rw [inRange_iff hnw] at ha
  unfold SepH Apart at hs
  omega

/-- **The heap kept by a leaf** writing only regions that are not element regions. -/
theorem At2H.keepLeaf (hA : At2H k m0 fsz O A P g st) (hm : Match (A.envAt k g st.data) S st'.data)
    (hl : offHeap A (limOf S) = true) (hw : writesWithin S (limOf S) = true) :
    KeepH (A.H k g st.data) st.data.dmem st'.data.dmem := fun _ hx a ha =>
  (hm.sameOutside_within hA.wf hw) a fun h => At2H.offHeap_byte hA hl hx ha h

/-! ## Leaf rules -/

/-- The ghosts an edge gives, its substitution `σ0` and the ghosts `solveσ` solves. -/
abbrev edgeG (σ0 : List (Nat × Sym)) (A B : Cut2H) (S : SState) (env : Env) : Nat → BitVec 64 :=
  At2H.g' (solveσ σ0 A.toCut B.toCut S) A B (relinE (solveσ σ0 A.toCut B.toCut S) A.toCut B.toCut S) env

/-- A leaf `S` of a walk from `A` at cut `B`: the edge, its writes `limOf S`, no new region. -/
def nextOk (σ0 : List (Nat × Sym)) (A B : Cut2H) (S : SState) : Bool :=
  edgeOk2H (solveσ σ0 A.toCut B.toCut S) A B B.rs.length
    (relinE (solveσ σ0 A.toCut B.toCut S) A.toCut B.toCut S) (limOf S) && B.hregs.isEmpty && B.aliases.isEmpty

/-- **A leaf at cut `B`**: the decided edge, then `B`'s facts over the ghosts the edge gives. -/
theorem leafTo (hA : At2H k m0 fsz O A P g st) {σ0 : List (Nat × Sym)} {cs : List (SBool × Bool)}
    (hok : nextOk σ0 A B S = true) {Q : MachineState → Prop}
    (hQ : ∀ st', Match (A.envAt k g st.data) S st'.data → CondsOk (A.envAt k g st.data) cs →
      P' (edgeG σ0 A B S (A.envAt k g st.data)) st'.data ∧
      (At2H k m0 fsz O B P' (edgeG σ0 A B S (A.envAt k g st.data)) st' → Q st')) :
    ∀ st', Leaf.Holds (A.envAt k g st.data) k ⟨cs, S, .at B.i⟩ st' → Eventually (stepX) Q st' := by
  simp only [nextOk, Bool.and_eq_true, List.isEmpty_iff] at hok
  exact leafNext hA hok.1.1 (Nat.le_refl _) hok.1.2 hok.2 hQ

omit [XHostV] in
theorem Cut2H.with_heap {B : Cut2H} {h : List (Sym × Sym)} (hB : B.heap = h) (hr : B.hregs = []) :
    ({ B with heap := h, hregs := [] } : Cut2H) = B := by
  cases B
  simp only at hB hr
  subst hB hr
  rfl

/-- `B`'s last heap range. -/
def newH (B : Cut2H) : Sym × Sym := B.heap.getLastD (.lit 0, .lit 0)

/-- A leaf at `B` whose heap is `A`'s and one more: the edge to `B` with `A`'s heap. -/
def addOk (σ0 : List (Nat × Sym)) (A B : Cut2H) (S : SState) : Bool :=
  B.heap == A.heap ++ [newH B] && nextOk σ0 A { B with heap := A.heap } S

/-- A cut with another heap list. -/
theorem at2H_cut {B B' : Cut2H} (h : B' = B) (hA : At2H k m0 fsz O B' P g st) : At2H k m0 fsz O B P g st := h ▸ hA

/-- **A leaf at cut `B` with one more heap range** `e`: the decided edge, the new range's facts (`x`, `l` its ends
over the ghosts the edge gives), `B`'s facts. -/
theorem leafAdd (hA : At2H k m0 fsz O A P g st) {σ0 : List (Nat × Sym)} {cs : List (SBool × Bool)}
    (hok : addOk σ0 A B S = true) {Q : MachineState → Prop}
    (hQ : ∀ st', Match (A.envAt k g st.data) S st'.data → CondsOk (A.envAt k g st.data) cs →
      ∀ (x : BitVec 64) (l : Nat),
        (B.H k (edgeG σ0 A B S (A.envAt k g st.data)) st'.data).getLast? = some (x, l) →
      NoWrap x l ∧ Mapped st'.data.dmem x l ∧ (0 < l → ∀ o ∈ O, Apart x l o.1 o.2) ∧
      (∀ y ∈ heapOf A.heap (B.envAt k (edgeG σ0 A B S (A.envAt k g st.data))
        st'.data), SepH y.1 y.2 x l) ∧
      (∀ (r : Nat) (b : BitVec 64) (n : Nat),
        (B.regions (edgeG σ0 A B S (A.envAt k g st.data)))[r]? = some (b, n) →
        SepH b n x l) ∧
      P' (edgeG σ0 A B S (A.envAt k g st.data)) st'.data ∧
      (At2H k m0 fsz O B P' (edgeG σ0 A B S (A.envAt k g st.data)) st' → Q st')) :
    ∀ st', Leaf.Holds (A.envAt k g st.data) k ⟨cs, S, .at B.i⟩ st' → Eventually (stepX) Q st' := by
  simp only [addOk, Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨hB, hok⟩ := hok
  have hr : B.hregs = [] := by
    simp only [nextOk, Bool.and_eq_true, List.isEmpty_iff] at hok
    exact hok.1.2
  refine leafTo hA hok (P' := P') (Q := Q) fun st' hm hc => ?_
  obtain ⟨hnw, hmap, hO, hsep, hreg, hP, hq⟩ := hQ st' hm hc
    ((newH B).1.eval (B.envAt k (edgeG σ0 A B S (A.envAt k g st.data)) st'.data))
    ((newH B).2.eval (B.envAt k (edgeG σ0 A B S (A.envAt k g st.data)) st'.data)).toNat (by
    unfold Cut2H.H
    rw [hB, heapOf_append]
    simp [heapOf])
  exact ⟨hP, fun hB' => hq (at2H_cut (Cut2H.with_heap hB hr)
    (At2H.addHeap hB' hr (e := newH B) rfl hnw hmap hO hsep hreg hP))⟩

/-- A `ret` leaf: `exitOk` on its writes, every range written in the footprint. -/
def retOk (fsz : Nat) (A : Cut2H) (S : SState) (a : Sym) : Bool :=
  exitOk fsz A.toCut S a (limOf S) && footIn A fsz (A.dirty ++ limOf S) && A.rs[0]? == some (17, fsz + 8)

/-- A `ret` leaf writing, beside the frame, only regions `ws` (a caller's buffers). -/
def retOkW (fsz : Nat) (A : Cut2H) (S : SState) (a : Sym) (ws : List Nat) : Bool :=
  exitOk fsz A.toCut S a (limOf S) && A.rs[0]? == some (17, fsz + 8) &&
    footIn A fsz ((A.dirty ++ limOf S).filter fun q => !ws.contains q.1) &&
    ((A.dirty ++ limOf S).all fun q => !ws.contains q.1 || decide (q.2.2 ≤ sizeAt A.toCut q.1))

/-- **A `ret` leaf**: the return, RSP, `Saved`, the frame as the footprint. -/
theorem leafRet (hA : At2H k m0 fsz O A P g st) {a : Sym} {cs : List (SBool × Bool)} (hok : retOk fsz A S a = true)
    {Q : MachineState → Prop}
    (hQ : ∀ st', Match (A.envAt k g st.data) S st'.data → CondsOk (A.envAt k g st.data) cs →
      st'.pc = retOf m0 → rspOf st'.data = rspOf m0 + 8#64 → Saved m0 st'.data →
      SameOutside m0.dmem st'.data.dmem (Foot m0 fsz O (A.H k g st.data)) → Q st') :
    ∀ st', Leaf.Holds (A.envAt k g st.data) k ⟨cs, S, .ret a⟩ st' → Eventually (stepX) Q st' := by
  simp only [retOk, Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨hex, hft⟩, hr⟩ := hok
  exact leafExit hA hex fun st' hm hc h1 h2 h3 h4 => hQ st' hm hc h1 h2 h3 (h4.mono fun a h => by
    rcases h with h | h | h
    · exact inLim_foot hA hr hft h
    · exact .inr (.inl h)
    · exact .inr (.inr h))

/-! ## A callee on the stack -/

omit [XHostV] in
theorem writesWithin_limOf (S : SState) : writesWithin S (limOf S) = true := by
  unfold writesWithin limOf
  exact List.all_eq_true.mpr fun w hw => List.any_eq_true.mpr ⟨_, List.mem_map.mpr ⟨w, hw, rfl⟩, by simp⟩

/-- **A callee on the stack**: it writes only the `K` bytes below its entry RSP and keeps the callee-saved
registers. -/
structure StackSpec (l : Label) (Pc : MachineData → Prop) (Qc : MachineData → MachineData → Prop) (K : Nat) :
    Prop where
  spec : Spec (Labels.label l) Pc Qc
  frame : ∀ d1 d2, Qc d1 d2 → SameOutside d1.dmem d2.dmem (InRange (rspOf d1 - BitVec.ofNat 64 K) K) ∧ Saved d1 d2

/-- An alias of a region's base ghost (`var j` at offset 0 of region `r` whose base ghost is `j`): it holds at every
environment of the cut (`baseAl_of`), so a rule need not prove it. -/
def baseAl (B : Cut2H) (q : Sym × Nat × Int) : Bool :=
  q.2.2 == 0 && match q.1 with
    | .var j => (B.rs[q.2.1]?.map (·.1)) == some j
    | _ => false

theorem baseAl_of {B : Cut2H} {g' : Nat → BitVec 64} {d : MachineData} {ret : BitVec 64} {q : Sym × Nat × Int}
    (h : baseAl B q = true) : q.1.eval (B.env g' d ret) = (B.env g' d ret).base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  obtain ⟨x, r, o⟩ := q
  simp only [baseAl, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨rfl, h⟩ := h
  cases x with
  | var j =>
    cases hr : B.rs[r]? with
    | none => rw [hr] at h; cases h
    | some p =>
      rw [hr] at h
      simp only [Option.map_some, beq_iff_eq, Option.some.injEq] at h
      have hb : (B.regions g')[r]? = some (g' j, p.2) := by rw [Cut.regions_get, hr, ← h]; rfl
      show g' j = Env.base _ r + BitVec.ofInt 64 0
      rw [Env.base_eq (env := B.env g' d ret) hb, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  | _ => cases h

/-- A call leaf of a `StackSpec` callee from the frame: the edge (the callee's window `K` bytes below the leaf's RSP,
inside the frame), the ABI's alignment kept, no fresh block, the leaf's writes in the footprint and off the heap. -/
def callOkS (fsz K : Nat) (res : List (Reg64 × Nat)) (A B : Cut2H) (S : SState) : Bool :=
  callOk2H [] res [] A B (relinE [] A.toCut B.toCut S) (limOf S) [(0, rspOff S - K, rspOff S)] &&
    S.reg .rsp == some (.ptr 0 (rspOff S : Int)) && decide (K ≤ rspOff S) && decide (rspOff S ≤ fsz) &&
    (fsz - rspOff S) % 16 == 0 && A.rs[0]? == some (17, fsz + 8) && decide (B.heap.length ≤ A.heap.length) &&
    B.aliases.all (baseAl B) && footIn A fsz A.dirty && footIn A fsz (limOf S) && offHeap A (limOf S) && !isH A 0

/-- **A call of a `StackSpec` callee**: its precondition from the caller's footprint, the window's place and the
alignment; back at `B` with `P'`, given the heap ranges kept. -/
theorem At2H.callStack (hA : At2H k m0 fsz O A P g st) {l : Label} {Pc : MachineData → Prop}
    {Qc : MachineData → MachineData → Prop} {K : Nat} (hc : StackSpec l Pc Qc K)
    {res : List (Reg64 × Nat)} {i : Nat} {cs : List (SBool × Bool)} (hok : callOkS fsz K res A B S = true)
    (hi : B.i = i)
    (hPc : ∀ st1 : MachineState, Match (A.envAt k g st.data) S st1.data → Kept m0.dmem st1.data.dmem →
      SameOutside m0.dmem st1.data.dmem (Foot m0 fsz O (A.H k g st.data)) → st1.data.df = m0.df →
      K ≤ (rspOf st1.data).toNat →
      Within (rspOf st1.data - BitVec.ofNat 64 K) (K + 8) (rspOf m0 - BitVec.ofNat 64 fsz) (fsz + 8) →
      (rspOf st1.data).toNat % 16 = (rspOf m0).toNat % 16 → Pc st1.data)
    (hB : ∀ st1 st2 : MachineState, Match (A.envAt k g st.data) S st1.data →
      SameOutside m0.dmem st1.data.dmem (Foot m0 fsz O (A.H k g st.data)) → Qc st1.data st2.data →
      KeepH (A.H k g st.data) st.data.dmem st2.data.dmem →
      P' (gCH [] res [] A B (relinE [] A.toCut B.toCut S) (A.envAt k g st.data) st2.data) st2.data) :
    ∀ st1, Leaf.Holds (A.envAt k g st.data) k ⟨cs, S, .call l i⟩ st1 →
      Eventually (stepX) (fun st2 => At2H k m0 fsz O B P'
        (gCH [] res [] A B (relinE [] A.toCut B.toCut S) (A.envAt k g st.data) st2.data) st2) st1 := by
  simp only [callOkS, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true'] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hcall, hsp⟩, hK⟩, hof⟩, hal⟩, hr0⟩, hhl⟩, hali⟩, hfd⟩, hfl⟩, hoh⟩, h0⟩ := hok
  intro st1 ⟨hm, _, hpc⟩
  have hb0 : (A.envAt k g st.data).regions[0]? = some (g 17, fsz + 8) := by
    show (A.regions g)[0]? = _
    rw [Cut.regions_get, hr0]
    rfl
  have hnw0 := hA.wf.noWrap 0 _ _ hb0
  have hbase : g 17 + BitVec.ofNat 64 fsz = rspOf m0 := hA.fixed.base
  have hrsp : rspOf st1.data = g 17 + BitVec.ofNat 64 (rspOff S) := (hm.regs .rsp _ hsp).trans (eval_ptr hb0 _)
  have hm0 : (rspOf m0).toNat = (g 17).toNat + fsz := by rw [← hbase, toNat_add_ofNat _ _ (by omega)]
  have h1 : (rspOf st1.data).toNat = (g 17).toNat + rspOff S := by rw [hrsp, toNat_add_ofNat _ _ (by omega)]
  have hlo : rspOf m0 - BitVec.ofNat 64 fsz = g 17 := by rw [← hbase, BitVec.add_sub_cancel]
  have hw : (rspOf st1.data - BitVec.ofNat 64 K).toNat = (g 17).toNat + (rspOff S - K) := by
    rw [toNat_below (by omega)]
    omega
  have hk1 : Kept m0.dmem st1.data.dmem := hA.kept.trans (hm.kept hA.wf)
  have hfoot := At2H.footLeaf hA hr0 hfd hm (writesWithin_limOf S) hfl
  have hPc' := hPc st1 hm hk1 hfoot (hm.df.trans hA.df) (by omega) (by
    rw [hlo]
    unfold Within
    omega) (by omega)
  -- a byte of the callee's window is a byte of region 0
  have hwin : ∀ a, InRange (rspOf st1.data - BitVec.ofNat 64 K) K a →
      InLim (A.envAt k g st.data) [(0, rspOff S - K, rspOff S)] a := fun a h => by
    rw [inRange_iff (by omega), hw] at h
    exact ⟨_, List.mem_singleton_self _, g 17, fsz + 8, hb0, (by simp only; omega), (by simp only; omega)⟩
  have hoff : offHeap A [(0, rspOff S - K, rspOff S)] = true := by
    simp only [offHeap, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_true_eq, h0, true_and]
    unfold sizeAt
    rw [hr0]
    simp only [Option.map_some, Option.getD_some]
    omega
  refine At2H.call hA (relinE_match [] A.toCut B.toCut hm) hpc hc.spec hPc' hi hcall fun st2 hq => ⟨?_, ?_, hB st1 st2
    hm hfoot hq fun x hx a ha => ?_⟩
  · rw [List.drop_eq_nil_of_le hhl]
    exact CallEffH.nil ((hc.frame _ _ hq).1.mono fun a h => .inl (hwin a h)) (hc.frame _ _ hq).2
  · exact fun q hq' => baseAl_of (List.all_eq_true.mp hali q hq')
  · refine ((hc.frame _ _ hq).1 a fun h => At2H.offHeap_byte hA hoff hx ha (hwin a h)).trans ?_
    exact At2H.keepLeaf hA hm hoh (writesWithin_limOf S) x hx a ha

/-! ## The entry and the contract's terms -/

/-- **The entry** of a function whose regions are the frame and `rest`, no heap range yet. -/
theorem entryH {rest : List (Nat × Nat)}
    (hwf : ((Cut2.entry fsz rest [] []).envAt k (entryG m0 fsz []) m0).WF) :
    At2H k m0 fsz [] { toCut2 := Cut2.entry fsz rest [] [] } (fun _ _ => True) (entryG m0 fsz [])
      ⟨m0, Host.addrOf k⟩ :=
  At2H.ofAt2 (At2.entry2 hwf (fun _ hw => nomatch hw) (fun _ _ _ _ _ ho => nomatch ho) (fun _ ho => nomatch ho)
    trivial) rfl (fun _ hx => nomatch hx) (fun _ hx => nomatch hx) List.Pairwise.nil

/-- A word a template loads, read from memory. -/
theorem ev_load {c : Cut} {d : MachineData} {r o : Nat} {b : BitVec 64} {n : Nat}
    (hb : (c.regions g)[r]? = some (b, n)) (hmap : Mapped d.dmem b n) (ho : o + 8 ≤ n) :
    (Sym.load r o 8).eval (c.envAt k g d) = word d.dmem (b + BitVec.ofNat 64 o) :=
  load_eq hb hmap ho

omit [XHostV] in
/-- `B`'s regions apart from `(x, l)`, its only region the frame. -/
theorem sep_frame {B : Cut2H} {g' : Nat → BitVec 64} (hB : B.rs = [(17, fsz + 8)]) {x : BitVec 64} {l : Nat}
    (h : Apart x l (g' 17) (fsz + 8)) :
    ∀ (r : Nat) (b : BitVec 64) (n : Nat), (B.regions g')[r]? = some (b, n) → SepH b n x l := fun r b n hb => by
  rw [Cut.regions_get, hB] at hb
  obtain _ | r := r
  · simp only [List.getElem?_cons_zero, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    exact .inr (.inr h.symm)
  · simp at hb

omit [XHostV] in
/-- The footprint with one heap range and no outer range: that range or the frame. -/
theorem foot_one {x : BitVec 64} {l : Nat} {a : BitVec 64} (h : Foot m0 fsz [] [(x, l)] a) :
    InRange x l a ∨ InRange (rspOf m0 - BitVec.ofNat 64 fsz) fsz a := by
  rcases h with h | ⟨o, ho, _⟩ | ⟨o, ho, h⟩
  · exact .inr h
  · cases ho
  · rw [List.mem_singleton] at ho
    subst ho
    exact .inl h

omit [XHostV] in
/-- The footprint with no heap range and no outer range: the frame. -/
theorem foot_nil {a : BitVec 64} (h : Foot m0 fsz [] [] a) : InRange (rspOf m0 - BitVec.ofNat 64 fsz) fsz a := by
  rcases h with h | ⟨o, ho, _⟩ | ⟨o, ho, _⟩
  · exact h
  · cases ho
  · cases ho

/-- Heap ranges that are two ghosts each. -/
theorem H_vars {c : Cut2H} {a b : Nat} (hc : c.heap = [(.var a, .var b)]) (d : MachineData) :
    c.H k g d = [(g a, (g b).toNat)] := by
  simp only [Cut2H.H, heapOf, hc, List.map_cons, List.map_nil, ev_var, vars_envAt]

omit [XHostV] in
/-- The frame's base ghost. -/
theorem Fixed.frame (h : Fixed m0 fsz g) : g 17 = rspOf m0 - BitVec.ofNat 64 fsz := by
  rw [← h.base, BitVec.add_sub_cancel]

/-! ## Carving an element -/

/-- `B`'s alias `q` modulo affine forms: at offset `q.2.2` of a region whose base ghost `σ` gives (an address the code
forms with a displacement, `-16(%r12,%r15)` through `base + 16 j`). -/
def aliasOkL (σ : List (Nat × Sym)) (A B : Cut) (q : Sym × Nat × Int) : Bool :=
  match B.rs[q.2.1]?, tsub σ [] A B q.1 with
  | some (j, _), some t => linEq t (.bin .add .W64 (sv σ j) (.lit (BitVec.ofInt 64 q.2.2).toNat))
  | _, _ => false

omit [XHostV] in
theorem aliasL_of [Labels] {σ : List (Nat × Sym)} {A B : Cut} {g g' : Nat → BitVec 64} {d d' : MachineData}
    {ret ret' : BitVec 64} (hv : GOk σ [] (A.env g d ret) g') {q : Sym × Nat × Int} (h : aliasOkL σ A B q = true) :
    q.1.eval (B.env g' d' ret') = (B.env g' d' ret').base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  unfold aliasOkL at h
  split at h
  · rename_i j n t hj ht
    have hb : (B.regions g')[q.2.1]? = some (g' j, n) := by rw [Cut.regions_get, hj]; rfl
    rw [tsub_eval hv ht, linEq_eval _ h, eval_add_lit, Env.base_eq (env := B.env g' d' ret') hb,
      BitVec.ofNat_toNat, BitVec.setWidth_eq]
    exact congrArg (· + _) (hv j (by simp)).symm
  · cases h

/-- The ghosts a carve gives: region `j`'s base the address `x` over the named values. -/
abbrev carveG (A B : Cut2H) (j : Nat) (x : Sym) (env : Env) : Nat → BitVec 64 :=
  At2H.g' [(j, x)] A B A.toCut2.S env

/-- `B` is `A` with region `(j, n)` at `x` carved from heap range `h`, its aliases decided modulo affine forms. -/
def carveOk (A B : Cut2H) (j n h : Nat) (x : Sym) : Bool :=
  B.i == A.i && B.rs == A.rs ++ [(j, n)] && B.hregs == [(A.rs.length, h)] &&
    edgeOk2H [(j, x)] A B A.rs.length A.toCut2.S [] &&
    B.aliases.all (aliasOkL (infer [(j, x)] [] A.toCut B.toCut A.toCut2.S) A.toCut B.toCut)

/-- **An element carved** at a cut: region `(j, n)` at `x` inside heap range `h`, no instruction run. -/
theorem At2H.carveH (hA : At2H k m0 fsz O A P g st) (j n h : Nat) (x : Sym) (hok : carveOk A B j n h x = true)
    {y : BitVec 64 × Nat} (hy : (A.H k g st.data)[h]? = some y)
    (hel : Within (carveG A B j x (A.envAt k g st.data) j) n y.1 y.2)
    (hP : P' (carveG A B j x (A.envAt k g st.data)) st.data) :
    At2H k m0 fsz O B P' (carveG A B j x (A.envAt k g st.data)) st := by
  simp only [carveOk, Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨hi, hrs⟩, hh⟩, he⟩, hal⟩ := hok
  refine hA.next hA.m (hA.pc.trans (by rw [hi])) he (fun q hq b n' hb => ?_)
    (pw_one (by rw [hrs, List.length_append]; exact Nat.le_refl _))
    (fun q hq => aliasL_of (fun _ _ => rfl) (List.all_eq_true.mp hal q hq)) hP
  rw [hh, List.mem_singleton] at hq
  subst hq
  rw [Cut.regions_get, hrs, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at hb
  simp only [List.getElem?_cons_zero, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  exact ⟨y, hy, hel⟩

/-- A leaf's writes: in region `r`, else off the heap. -/
def onlyIn (A : Cut2H) (r : Nat) (S : SState) : Bool :=
  (limOf S).all fun q => if q.1 == r then decide (q.2.2 ≤ sizeAt A.toCut r) else offHeap A [q]

/-- **The heap kept by a leaf** outside region `r`, its other writes off the heap. -/
theorem At2H.keepOut (hA : At2H k m0 fsz O A P g st) (hm : Match (A.envAt k g st.data) S st'.data) {r : Nat}
    (hok : onlyIn A r S = true) {b : BitVec 64} {n : Nat} (hb : (A.regions g)[r]? = some (b, n)) :
    ∀ x ∈ A.H k g st.data, ∀ a, InRange x.1 x.2 a → ¬InRange b n a → st'.data.dmem.get? a = st.data.dmem.get? a := by
  intro x hx a ha hn
  refine (hm.sameOutside_within hA.wf (writesWithin_limOf S)) a fun ⟨q, hq, b', sz, hb', h1, h2⟩ => ?_
  have hq' := List.all_eq_true.mp hok q hq
  by_cases hr : q.1 = r
  · simp only [hr, beq_self_eq_true, ite_true, decide_eq_true_eq] at hq'
    rw [sizeAt_of hb] at hq'
    rw [hr] at hb'
    have hb2 : (A.envAt k g st.data).regions[r]? = some (b, n) := hb
    rw [hb2, Option.some.injEq, Prod.mk.injEq] at hb'
    obtain ⟨rfl, rfl⟩ := hb'
    have hnw := hA.wf.noWrap r b n hb2
    refine hn ?_
    rw [inRange_iff hnw]
    omega
  · simp only [show (q.1 == r) = false from beq_eq_false_iff_ne.mpr hr, Bool.false_eq_true, ite_false] at hq'
    exact At2H.offHeap_byte hA hq' hx ha ⟨q, List.mem_singleton_self _, b', sz, hb', h1, h2⟩

/-- **A view extended** by the element region `r` a leaf wrote, its other writes off the heap. -/
theorem At2H.pushElem (hA : At2H k m0 fsz O A P g st) (hm : Match (A.envAt k g st.data) S st'.data)
    {R : Nat → DataMem → BitVec 64 → Prop} {b : BitVec 64} {e lo i r : Nat} (hl : Local R e)
    (hok : onlyIn A r S = true) (hb : (A.regions g)[r]? = some (b + BitVec.ofNat 64 (e * i), e))
    {x : BitVec 64 × Nat} (hx : x ∈ A.H k g st.data) (hin : ElemsIn b e lo x (i + 1)) (hli : lo ≤ i)
    (hd : Elems R st.data.dmem b e lo i) (hn : R i st'.data.dmem (b + BitVec.ofNat 64 (e * i))) :
    Elems R st'.data.dmem b e lo (i + 1) := by
  refine hd.push hl (fun t h1 h2 j hj => At2H.keepOut hA hm hok hb x hx _ ?_ ?_) hn
  all_goals obtain ⟨h, h3, hnw, hle⟩ := hin.at h1 (Nat.lt_succ_of_lt h2)
  all_goals have h5 := hin.atj h1 (Nat.lt_succ_of_lt h2) hj
  · rw [inRange_iff hnw, h5]
    omega
  · obtain ⟨hi, hi3, -, -⟩ := hin.at hli (Nat.lt_succ_self i)
    have h4 : e * (t - lo) + e ≤ e * (i - lo) := by
      rw [← Nat.mul_succ]
      exact Nat.mul_le_mul_left _ (by omega)
    rw [inRange_iff (by rw [hi]; omega), h5, hi]
    omega

/-- A leaf `S` of a walk from `A` at cut `B` with element regions (after the inherited ones), its aliases modulo affine
forms. -/
def nextOkH (σ0 : List (Nat × Sym)) (A B : Cut2H) (S : SState) : Bool :=
  edgeOk2H (solveσ σ0 A.toCut B.toCut S) A B (B.rs.length - B.hregs.length)
    (relinE (solveσ σ0 A.toCut B.toCut S) A.toCut B.toCut S) (limOf S) && decide (B.hregs.length ≤ 1) &&
    B.aliases.all (aliasOkL (infer (solveσ σ0 A.toCut B.toCut S) [] A.toCut B.toCut
      (relinE (solveσ σ0 A.toCut B.toCut S) A.toCut B.toCut S)) A.toCut B.toCut)

/-- **A leaf at cut `B` with an element region**: the decided edge, the region inside its heap range, `B`'s facts. -/
theorem leafToH (hA : At2H k m0 fsz O A P g st) {σ0 : List (Nat × Sym)} {cs : List (SBool × Bool)}
    (hok : nextOkH σ0 A B S = true) {Q : MachineState → Prop}
    (hQ : ∀ st', Match (A.envAt k g st.data) S st'.data → CondsOk (A.envAt k g st.data) cs →
      (∀ q ∈ B.hregs, ∀ b n, (B.regions (edgeG σ0 A B S (A.envAt k g st.data)))[q.1]? = some (b, n) →
        ∃ x, (A.H k g st.data)[q.2]? = some x ∧ Within b n x.1 x.2) ∧
      P' (edgeG σ0 A B S (A.envAt k g st.data)) st'.data ∧
      (At2H k m0 fsz O B P' (edgeG σ0 A B S (A.envAt k g st.data)) st' → Q st')) :
    ∀ st', Leaf.Holds (A.envAt k g st.data) k ⟨cs, S, .at B.i⟩ st' → Eventually (stepX) Q st' := by
  simp only [nextOkH, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨he, h1⟩, hal⟩ := hok
  intro st' ⟨hm, hc, hpc⟩
  obtain ⟨hel, hP, hq⟩ := hQ st' hm hc
  refine .done _ (hq (hA.next (relinE_match _ _ _ hm) hpc he hel (fun r1 r2 b1 b2 n1 n2 h1' h2' hne hb1 hb2 => ?_)
    (fun q hq => aliasL_of (fun _ _ => rfl) (List.all_eq_true.mp hal q hq)) hP))
  have := lt_of_region hb1
  have := lt_of_region hb2
  omega

end

end

end X86.Auto
