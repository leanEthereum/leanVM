module

public import X86.Cfg.Sim3Z

/-!
# Symbolic cuts, phase 3: bytes free to change, caller blocks that move or are freed

`At2`'s frame names every byte that may differ from the entry's: a dirty range or an outer range. Two kinds of bytes
escape it: blocks a callee allocates and keeps (a page, a grown buffer, a leak the contract allows) and caller blocks
the function moves or frees (a push into the caller's `Vec`, a stream reallocated). `AtO` relaxes the frame: a byte
may also change where it was not data memory at the entry, and region bytes outside the dirty ranges are the entry's
(`still`). Caller blocks the function may move or free enter as such bytes by erasing them from the entry machine
(`eraseM m0 X`): the cuts work over `m0' = eraseM m0 X`, and the contract reads `SavedOut m0 m' X` and a frame with `X`
(`erase_kept`, `erase_frame`).

- `AtO.at2`, `At2.atO`: `AtO` is `At2` with the changed bytes not data memory at the entry as extra outer ranges
  (`junk`), so `At2.walk`, `At2.exit` and the helpers on `At2` apply (`AtO.walk`, `AtO.exit`).
- `AtO.erase`: an `At2` (the entry) over the erased machine, the erased bytes apart from the regions.
- `AtO.next`: an edge that may change the outer ranges and forget ranges (`edgeOkO`): a forgotten range's bytes are not
  data memory at the entry (a slot of a caller or fresh block, written) or in the new outer ranges; a region carved out
  of an outer range is a new region, dirty whole or as at the entry.
-/

namespace X86.Cfg

open X86.Sym

@[expose] public section

/-! ## Erasing bytes from the entry -/

open Classical in
/-- `m` with the bytes of `X` not data memory. -/
noncomputable def eraseM (m : MachineData) (X : BitVec 64 → Prop) : MachineData :=
  { m with dmem := m.dmem.filter fun a _ => !decide (X a) }

open Classical in
theorem eraseM_get (m : MachineData) (X : BitVec 64 → Prop) (a : BitVec 64) :
    (eraseM m X).dmem.get? a = if X a then none else m.dmem.get? a := by
  unfold eraseM
  simp only [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_filter']
  by_cases h : X a
  · simp [h]
  · cases hx : m.dmem[a]? <;> simp [h, Option.filter]

theorem eraseM_none {m : MachineData} {X : BitVec 64 → Prop} {a : BitVec 64} (h : X a) :
    (eraseM m X).dmem.get? a = none := by
  rw [eraseM_get, ite_eq_left_of_eq_true _ _ (eq_true h)]

theorem eraseM_out {m : MachineData} {X : BitVec 64 → Prop} {a : BitVec 64} (h : ¬X a) :
    (eraseM m X).dmem.get? a = m.dmem.get? a := by
  rw [eraseM_get, ite_eq_right_of_eq_false _ _ (eq_false h)]

/-- What the erased entry keeps, the entry keeps outside `X`. -/
theorem erase_kept {m0 : MachineData} {X : BitVec 64 → Prop} {d : DataMem} (h : Kept (eraseM m0 X).dmem d) :
    ∀ q, ¬X q → (m0.dmem.get? q).isSome → (d.get? q).isSome := fun q hq h0 => h q (by rw [eraseM_out hq]; exact h0)

/-- A frame over the erased entry, over the entry with `X`. -/
theorem erase_frame {m0 : MachineData} {X : BitVec 64 → Prop} {d : DataMem} {R : BitVec 64 → Prop}
    (h : SameOutside (eraseM m0 X).dmem d R) : SameOutside m0.dmem d (fun a => R a ∨ X a) :=
  fun a ha => (h a fun hr => ha (.inl hr)).trans (eraseM_out fun hx => ha (.inr hx))

/-- **`Saved` over the erased entry** is `SavedOut` over the entry. -/
theorem erase_saved {m0 m' : MachineData} {X : BitVec 64 → Prop} (h : Saved (eraseM m0 X) m') :
    Alloc.SavedOut m0 m' X :=
  ⟨h.1, erase_kept h.2.1, h.2.2⟩

/-! ## Bytes outside the regions -/

/-- An address in one of the ranges `l`. -/
def InRegs (l : List (BitVec 64 × Nat)) (a : BitVec 64) : Prop :=
  ∃ (r : Nat) (b : BitVec 64) (n : Nat), l[r]? = some (b, n) ∧ InRange b n a

/-- Ranges of bytes that were not data memory at `m0`. -/
def Unm (m0 : MachineData) (J : List (BitVec 64 × Nat)) : Prop :=
  ∀ o ∈ J, ∀ i < o.2, m0.dmem.get? (o.1 + BitVec.ofNat 64 i) = none

open Classical in
/-- The bytes not data memory in `m0`, data memory in `d`, outside `R`, one range each. -/
noncomputable def junk (m0 d : DataMem) (R : BitVec 64 → Prop) : List (BitVec 64 × Nat) :=
  (List.range (2 ^ 64)).filterMap fun i =>
    if m0.get? (BitVec.ofNat 64 i) = none ∧ (d.get? (BitVec.ofNat 64 i)).isSome ∧ ¬R (BitVec.ofNat 64 i) then
      some (BitVec.ofNat 64 i, 1) else none

theorem mem_junk {m0 d : DataMem} {R : BitVec 64 → Prop} {o : BitVec 64 × Nat} (h : o ∈ junk m0 d R) :
    o.2 = 1 ∧ m0.get? o.1 = none ∧ ¬R o.1 := by
  unfold junk at h
  obtain ⟨i, -, hi⟩ := List.mem_filterMap.mp h
  split at hi
  · rename_i hc
    cases hi
    exact ⟨rfl, hc.1, hc.2.2⟩
  · cases hi

theorem in_junk {m0 d : DataMem} {R : BitVec 64 → Prop} {a : BitVec 64} (h0 : m0.get? a = none)
    (hd : (d.get? a).isSome) (hR : ¬R a) : InOuter (junk m0 d R) a := by
  have e : BitVec.ofNat 64 a.toNat = a := by simp
  refine ⟨(a, 1), List.mem_filterMap.mpr ⟨a.toNat, List.mem_range.mpr a.isLt, ?_⟩, ?_⟩
  · rw [e, ite_eq_left_of_eq_true _ _ (eq_true ⟨h0, hd, hR⟩)]
  · show (a - a).toNat < 1
    simp

theorem unm_junk {m0 : MachineData} {d : DataMem} {R : BitVec 64 → Prop} : Unm m0 (junk m0.dmem d R) := by
  intro o ho i hi
  obtain ⟨h1, h2, -⟩ := mem_junk ho
  rw [h1] at hi
  rw [show i = 0 by omega, BitVec.add_zero]
  exact h2

theorem inOuter_append {O J : List (BitVec 64 × Nat)} {a : BitVec 64} :
    InOuter (O ++ J) a ↔ InOuter O a ∨ InOuter J a := by
  constructor
  · rintro ⟨o, ho, h⟩
    rcases List.mem_append.mp ho with ho | ho
    · exact .inl ⟨o, ho, h⟩
    · exact .inr ⟨o, ho, h⟩
  · rintro (⟨o, ho, h⟩ | ⟨o, ho, h⟩)
    · exact ⟨o, List.mem_append_left _ ho, h⟩
    · exact ⟨o, List.mem_append_right _ ho, h⟩

/-- A byte of a range apart from another, not wrapping, is outside it. -/
theorem not_in_apart {b x a : BitVec 64} {n m : Nat} (hb : NoWrap b n) (hx : NoWrap x m) (hap : Apart b n x m)
    (h1 : InRange b n a) (h2 : InRange x m a) : False := by
  unfold NoWrap at hb hx
  rw [inRange_iff hb] at h1
  rw [inRange_iff hx] at h2
  unfold Apart at hap
  omega

/-- A byte of a range is in no outer range the range is apart from. -/
theorem not_inOuter {b a : BitVec 64} {n : Nat} {O : List (BitVec 64 × Nat)} (hb : NoWrap b n)
    (honw : ∀ o ∈ O, NoWrap o.1 o.2) (hap : ∀ o ∈ O, Apart b n o.1 o.2) (h : InRange b n a) : ¬InOuter O a :=
  fun ⟨o, ho, hin⟩ => not_in_apart hb (honw o ho) (hap o ho) h hin

/-! ## `AtO` -/

section
variable [XHostV]

/-- **At cut `c`** with a relaxed frame: memory differs from the entry's only in the dirty ranges, the outer ranges `O`
or bytes not data memory at the entry; region bytes outside the dirty ranges as at the entry. -/
structure AtO (k : Nat) (m0 : MachineData) (fsz : Nat) (O : List (BitVec 64 × Nat)) (c : Cut2)
    (P : (Nat → BitVec 64) → MachineData → Prop) (g : Nat → BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + c.i)
  fixed : Fixed m0 fsz g
  wf : (c.envAt k g st.data).WF
  m : Match (c.envAt k g st.data) c.S st.data
  kept : Kept m0.dmem st.data.dmem
  df : st.data.df = m0.df
  frame : SameOutside m0.dmem st.data.dmem
    (fun a => InLim (c.envAt k g st.data) c.dirty a ∨ InOuter O a ∨ m0.dmem.get? a = none)
  still : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (c.regions g)[r]? = some (b, n) → ∀ a, InRange b n a →
    ¬InLim (c.envAt k g st.data) c.dirty a → st.data.dmem.get? a = m0.dmem.get? a
  outer : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (c.regions g)[r]? = some (b, n) → ∀ o ∈ O, Apart b n o.1 o.2
  onw : ∀ o ∈ O, NoWrap o.1 o.2
  born : ∀ r ∈ c.born, ∀ b n, (c.regions g)[r]? = some (b, n) → ∀ i < n,
    m0.dmem.get? (b + BitVec.ofNat 64 i) = none
  p : P g st.data

variable {k : Nat} {m0 : MachineData} {fsz : Nat} {O : List (BitVec 64 × Nat)} {A B c : Cut2}
  {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState} {S : SState}

/-- **`AtO` is `At2`** with outer ranges `O` and ranges of bytes not data memory at the entry. -/
theorem AtO.at2 (hA : AtO k m0 fsz O c P g st) : ∃ J, Unm m0 J ∧ At2 k m0 fsz (O ++ J) c P g st := by
  let E := c.envAt k g st.data
  let R : BitVec 64 → Prop := fun a => InLim E c.dirty a ∨ InOuter O a ∨ InRegs (c.regions g) a
  refine ⟨junk m0.dmem st.data.dmem R, unm_junk, hA.pc, hA.fixed, hA.wf, hA.m, hA.kept, hA.df, ?_, ?_, ?_,
    hA.born, hA.p⟩
  · intro a ha
    have hd : ¬InLim E c.dirty a := fun h => ha (.inl h)
    have hO : ¬InOuter O a := fun h => ha (.inr (inOuter_append.mpr (.inl h)))
    by_cases h0 : m0.dmem.get? a = none
    · by_cases hr : InRegs (c.regions g) a
      · obtain ⟨r, b, n, hb, hin⟩ := hr
        exact hA.still r b n hb a hin hd
      · cases hs : st.data.dmem.get? a with
        | none => rw [h0]
        | some v =>
          exact absurd (.inr (inOuter_append.mpr (.inr (in_junk h0 (by rw [hs]; rfl)
            (fun h => h.elim hd fun h => h.elim hO hr))))) ha
    · exact hA.frame a fun h => h.elim hd fun h => h.elim hO h0
  · intro r b n hb o ho
    rcases List.mem_append.mp ho with ho | ho
    · exact hA.outer r b n hb o ho
    · obtain ⟨h1, -, hR⟩ := mem_junk ho
      have hnw := hA.wf.noWrap r b n hb
      have hn : ¬InRange b n o.1 := fun h => hR (.inr (.inr ⟨r, b, n, hb, h⟩))
      rw [inRange_iff hnw] at hn
      unfold Apart
      rw [h1]
      omega
  · intro o ho
    rcases List.mem_append.mp ho with ho | ho
    · exact hA.onw o ho
    · obtain ⟨h1, -⟩ := mem_junk ho
      unfold NoWrap
      rw [h1]
      have := o.1.isLt
      omega

/-- **An `At2` with extra outer ranges** of bytes not data memory at the entry is an `AtO`. -/
theorem At2.atO {J : List (BitVec 64 × Nat)} (hA : At2 k m0 fsz (O ++ J) c P g st) (hJ : Unm m0 J) :
    AtO k m0 fsz O c P g st := by
  have honw : ∀ o ∈ O ++ J, NoWrap o.1 o.2 := hA.onw
  refine ⟨hA.pc, hA.fixed, hA.wf, hA.m, hA.kept, hA.df, fun a ha => hA.frame a fun h => ?_,
    fun r b n hb a hin hd => hA.frame a fun h => ?_,
    fun r b n hb o ho => hA.outer r b n hb o (List.mem_append_left _ ho),
    fun o ho => hA.onw o (List.mem_append_left _ ho), hA.born, hA.p⟩
  · rcases h with h | h
    · exact ha (.inl h)
    · rcases inOuter_append.mp h with h | ⟨o, ho, hin⟩
      · exact ha (.inr (.inl h))
      · refine ha (.inr (.inr ?_))
        have hnw := honw o (List.mem_append_right _ ho)
        unfold NoWrap at hnw
        rw [inRange_iff hnw] at hin
        obtain ⟨i, hi, rfl⟩ := addr_of_range hin.1 hin.2
        exact hJ o ho i hi
  · rcases h with h | h
    · exact hd h
    · exact not_inOuter (hA.wf.noWrap r b n hb) honw (hA.outer r b n hb) hin h

theorem At2.atO0 (hA : At2 k m0 fsz O c P g st) : AtO k m0 fsz O c P g st :=
  At2.atO (J := []) (by rw [List.append_nil]; exact hA) fun _ h => (by cases h)

theorem AtO.congrP (hA : AtO k m0 fsz O c P g st) (h : P g st.data → P' g st.data) : AtO k m0 fsz O c P' g st :=
  { hA with p := h hA.p }

/-- **A walk from a cut**. -/
theorem AtO.walk {code : List Directive} {jt : List (Nat × Nat)} {cuts : List Nat} (hp : Placed code k)
    (hA : AtO k m0 fsz O A P g st) {lv : List Leaf} (hw : run code jt cuts A.i A.S = some lv)
    (hret : AllOf (fun lf => lf.stop.RetOk (A.envAt k g st.data) k) lv) {R : MachineState → Prop}
    (cont : AllOf (fun lf => ∀ st', lf.Holds (A.envAt k g st.data) k st' → Eventually (stepX) R st') lv) :
    Eventually (stepX) R st :=
  let ⟨_, _, h⟩ := hA.at2
  At2.walk hp h hw hret cont

/-- **A `ret` leaf**: the contract's return, RSP and `Saved`, and the frame. -/
theorem AtO.exit (hA : AtO k m0 fsz O A P g st) (hm : Match (A.envAt k g st.data) S st'.data) {a : Sym}
    (hpc : st'.pc = Int64.ofBitVec (a.eval (A.envAt k g st.data))) {lim : List (Nat × Nat × Nat)}
    (hok : exitOk fsz A.toCut S a lim = true) :
    st'.pc = retOf m0 ∧ rspOf st'.data = rspOf m0 + 8#64 ∧ Saved m0 st'.data ∧
      SameOutside m0.dmem st'.data.dmem (fun q => InLim (A.envAt k g st.data) (A.dirty ++ lim) q ∨ InOuter O q ∨
        m0.dmem.get? q = none) := by
  obtain ⟨J, hJ, h⟩ := hA.at2
  have hJn : ∀ o ∈ O ++ J, NoWrap o.1 o.2 := h.onw
  obtain ⟨h1, h2, h3, h4⟩ := At2.exit h hm hpc hok
  refine ⟨h1, h2, h3, h4.mono fun q hq => ?_⟩
  rcases hq with hq | hq
  · exact .inl hq
  · rcases inOuter_append.mp hq with hq | ⟨o, ho, hin⟩
    · exact .inr (.inl hq)
    · refine .inr (.inr ?_)
      have hnw := hJn o (List.mem_append_right _ ho)
      unfold NoWrap at hnw
      rw [inRange_iff hnw] at hin
      obtain ⟨i, hi, rfl⟩ := addr_of_range hin.1 hin.2
      exact hJ o ho i hi

/-- **The entry over the erased machine**: an `At2` from the entry, the erased bytes outside its regions and the
return address. -/
theorem AtO.erase {X : BitVec 64 → Prop} (hA : At2 k m0 fsz O c P g st)
    (hX : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (c.regions g)[r]? = some (b, n) → ∀ a, InRange b n a → ¬X a)
    (hXr : ∀ i < 8, ¬X (rspOf m0 + BitVec.ofNat 64 i)) : AtO k (eraseM m0 X) fsz O c P g st := by
  refine ⟨hA.pc, ⟨hA.fixed.regs, ?_, hA.fixed.base⟩, hA.wf, hA.m, fun a ha => hA.kept a ?_, hA.df, fun a ha => ?_,
    fun r b n hb a hin hd => ?_, hA.outer, hA.onw, fun r hr b n hb i hi => ?_, hA.p⟩
  · rw [hA.fixed.ret]
    exact (word_congr fun i hi => eraseM_out (hXr i hi)).symm
  · rw [eraseM_get] at ha
    split at ha
    · cases ha
    · exact ha
  · have h0 : ¬X a := fun hx => ha (.inr (.inr (eraseM_none hx)))
    rw [eraseM_out h0]
    exact hA.frame a fun h => h.elim (fun h => ha (.inl h)) fun h => ha (.inr (.inl h))
  · rw [eraseM_out (hX r b n hb a hin)]
    exact hA.frame a fun h => h.elim hd
      (not_inOuter (hA.wf.noWrap r b n hb) hA.onw (hA.outer r b n hb) hin)
  · rw [eraseM_get]
    split
    · rfl
    · exact hA.born r hr b n hb i hi

/-! ## Edges -/

/-- An edge's check, `edgeOk2` with forgotten ranges `fg` of `A`: a range of `A` or of the leaf is covered by `B`'s
dirty ranges or one of `fg`, inside its region, whose region `B` does not inherit. -/
def edgeOkO (σ0 : List (Nat × Sym)) (A B : Cut2) (p : Nat) (S : SState) (lim fg : List (Nat × Nat × Nat)) : Bool :=
  let σ := infer σ0 [] A.toCut B.toCut S
  σ.all (fun q => decide (18 ≤ q.1)) && B.regs.all (regOk σ [] A.toCut B.toCut S) &&
    B.words.all (wordOk σ [] A.toCut B.toCut S) && inherits σ [] A.toCut B.toCut p && writesWithin S lim &&
    (A.dirty ++ lim).all (fun q => covered σ [] A B q || fg.contains q) &&
    fg.all (fun q => decide (q.2.2 ≤ sizeAt A.toCut q.1) &&
      (List.range p).all fun r => rmap σ [] A.toCut B.toCut r != some q.1) &&
    bornOk σ [] A B p && labelsOk σ [] A B

omit [XHostV] in
theorem edgeOkO_of {σ0 : List (Nat × Sym)} {p : Nat} {lim : List (Nat × Nat × Nat)}
    (h : edgeOk2 σ0 A B p S lim = true) : edgeOkO σ0 A B p S lim [] = true := by
  simp only [edgeOk2, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
  simp only [edgeOkO, Bool.and_eq_true, h1, h2, h3, h4, h5, h7, h8, List.all_nil, and_true, true_and]
  exact List.all_eq_true.mpr fun q hq => by rw [List.all_eq_true.mp h6 q hq, Bool.true_or]

omit [XHostV] in
/-- A byte of a range of a region, inside the region, lies in the region. -/
theorem inLim_region {env : Env} {q : Nat × Nat × Nat} {a : BitVec 64} (h : InLim env [q] a)
    (hs : ∀ b n, env.regions[q.1]? = some (b, n) → q.2.2 ≤ n) :
    ∃ b n, env.regions[q.1]? = some (b, n) ∧ b.toNat ≤ a.toNat ∧ a.toNat < b.toNat + n := by
  obtain ⟨q', hq', b, n, hb, h1, h2⟩ := h
  rw [List.mem_singleton] at hq'
  subst hq'
  have := hs b n hb
  exact ⟨b, n, hb, by omega, by omega⟩

/-- **An edge** to `B` with outer ranges `O'`: `A`'s outer bytes in `O'`, not data memory at the entry or dirty in `B`;
the forgotten ranges' bytes not data memory at the entry or in `O'`; `B`'s inherited regions apart from `O'`; a new
region dirty whole or its bytes as at the entry. -/
theorem AtO.next {O' : List (BitVec 64 × Nat)} (hA : AtO k m0 fsz O A P g st)
    (hm : Match (A.envAt k g st.data) S st'.data) (hpc : st'.pc = Host.addrOf (k + B.i)) {σ0 : List (Nat × Sym)}
    {p : Nat} {lim fg : List (Nat × Nat × Nat)} (hok : edgeOkO σ0 A B p S lim fg = true)
    (hfg : ∀ a, InLim (A.envAt k g st.data) fg a → m0.dmem.get? a = none ∨ InOuter O' a)
    (hOO : ∀ a, InOuter O a → InOuter O' a ∨ m0.dmem.get? a = none ∨
      InLim (B.envAt k (At2.g' σ0 A B S (A.envAt k g st.data)) st'.data) B.dirty a)
    (hout : ∀ r < p, ∀ b n, (B.regions (At2.g' σ0 A B S (A.envAt k g st.data)))[r]? = some (b, n) →
      ∀ o ∈ O', Apart b n o.1 o.2)
    (honw : ∀ o ∈ O', NoWrap o.1 o.2)
    (hfr : Fresh2 m0 st'.data O' B (At2.g' σ0 A B S (A.envAt k g st.data)) p)
    (hnew : ∀ r, p ≤ r → ∀ b n, (B.regions (At2.g' σ0 A B S (A.envAt k g st.data)))[r]? = some (b, n) →
      ∀ a, InRange b n a → InLim (B.envAt k (At2.g' σ0 A B S (A.envAt k g st.data)) st'.data) B.dirty a ∨
        st'.data.dmem.get? a = m0.dmem.get? a)
    (hal : ∀ q ∈ B.aliases, q.1.eval (B.envAt k (At2.g' σ0 A B S (A.envAt k g st.data)) st'.data) =
      (B.envAt k (At2.g' σ0 A B S (A.envAt k g st.data)) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hP : P' (At2.g' σ0 A B S (A.envAt k g st.data)) st'.data) :
    AtO k m0 fsz O' B P' (At2.g' σ0 A B S (A.envAt k g st.data)) st' := by
  simp only [edgeOkO, Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hfx, hr⟩, hw⟩, hinh⟩, hlim⟩, hcov⟩, hfgr⟩, hbo⟩, hlo⟩ := hok
  let E := A.envAt k g st.data
  let g' := At2.g' σ0 A B S E
  have hv : GOk (infer σ0 [] A.toCut B.toCut S) [] E g' := fun _ _ => rfl
  have hk := hm.kept hA.wf
  have hwf := hA.wf
  have hwalk := hm.sameOutside_within hA.wf hlim
  -- a byte of `A`'s ranges or the leaf's: dirty in `B`, or in a forgotten range
  have hcl : ∀ a, InLim E (A.dirty ++ lim) a → InLim (B.envAt k g' st'.data) B.dirty a ∨ InLim E fg a := by
    rintro a ⟨q, hq, rest⟩
    have h := List.all_eq_true.mp hcov q hq
    simp only [Bool.or_eq_true, List.contains_iff_mem] at h
    rcases h with h | h
    · exact .inl (covered_spec hv h ⟨q, List.mem_singleton_self _, rest⟩)
    · exact .inr ⟨q, by simpa using h, rest⟩
  have hfg' : ∀ q ∈ fg, q.2.2 ≤ sizeAt A.toCut q.1 ∧ ∀ r < p, rmap (infer σ0 [] A.toCut B.toCut S) [] A.toCut
      B.toCut r ≠ some q.1 := fun q hq => by
    have h := List.all_eq_true.mp hfgr q hq
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, bne_iff_ne, ne_eq] at h
    exact h
  refine ⟨hpc, hA.fixed.of_low fun j hj => by simp only [At2.g', gOf, fixed_sv hfx hj]; rfl,
    wf_inherit2 hv hA.wf hinh (fun r' b nA hA' => .inr fun i hi => hk _ (hwf.mapped r' b nA hA' i hi)) hfr,
    Cut2.match_of (fun q hq => regOk_eval hv hm (List.all_eq_true.mp hr q hq))
      (fun w hw' i hi => by
        obtain ⟨r', b, nA, -, -, -, hb, hby⟩ := wordOk_bytes hv hm (List.all_eq_true.mp hw w hw')
        rw [hb]
        exact hby i hi)
      (labels_inherit hv (fun l r h => hA.m.labels l r h) hlo) hal,
    hA.kept.trans hk, hm.df.trans hA.df, fun a ha => ?_, fun r b n hb a hin hd => ?_, fun r b n hb o ho => ?_,
    honw, born_inherit hv hA.born hinh hbo hfr, hP⟩
  · -- the frame
    have hd : ¬InLim (B.envAt k g' st'.data) B.dirty a := fun h => ha (.inl h)
    have h0 : (m0.dmem.get? a).isSome := by
      cases h : m0.dmem.get? a with
      | none => exact absurd (.inr (.inr h)) ha
      | some _ => rfl
    have hn0 : m0.dmem.get? a ≠ none := fun h => by rw [h] at h0; cases h0
    by_cases hX : InLim E (A.dirty ++ lim) a
    · rcases hcl a hX with h | h
      · exact absurd h hd
      · rcases hfg a h with h | h
        · exact absurd h hn0
        · exact absurd (.inr (.inl h)) ha
    · have hX1 : ¬InLim E A.dirty a := fun h => hX (inLim_append.mpr (.inl h))
      have hX2 : ¬InLim E lim a := fun h => hX (inLim_append.mpr (.inr h))
      have hO : ¬InOuter O a := fun h => by
        rcases hOO a h with h | h | h
        · exact ha (.inr (.inl h))
        · exact hn0 h
        · exact hd h
      exact (hwalk a hX2).trans (hA.frame a fun h => h.elim hX1 fun h => h.elim hO hn0)
  · -- region bytes outside the dirty ranges
    by_cases hp : r < p
    · obtain ⟨r', nA, hm', hA', hs⟩ := inherited hv hinh hp hb
      have hnw := hwf.noWrap r' b nA hA'
      have hinA : InRange b nA a := by
        rw [inRange_iff hnw]
        rw [inRange_iff (by omega)] at hin
        omega
      have hnX : ¬InLim E (A.dirty ++ lim) a := fun hX => by
        rcases hcl a hX with h | ⟨q, hq, rest⟩
        · exact hd h
        · obtain ⟨hqs, hqr⟩ := hfg' q hq
          obtain ⟨bq, nq, hbq, h1, h2⟩ := inLim_region (env := E) ⟨q, List.mem_singleton_self _, rest⟩
            fun b n hb => by rw [← sizeAt_of (c := A.toCut) hb]; exact hqs
          rw [inRange_iff hnw] at hinA
          have := same_region hwf hbq hA' ⟨h1, h2⟩ hinA
          exact hqr r hp (by rw [hm', this])
      exact (hwalk a fun h => hnX (inLim_append.mpr (.inr h))).trans
        (hA.still r' b nA hA' a hinA fun h => hnX (inLim_append.mpr (.inl h)))
    · rcases hnew r (by omega) b n hb a hin with h | h
      · exact absurd h hd
      · exact h
  · by_cases hp : r < p
    · exact hout r hp b n hb o ho
    · exact (hfr r (by omega) b n hb).2.2.2.1 o ho

/-- **A plain edge**: `edgeOk2`, the outer ranges kept, new regions dirty whole or as at the entry. -/
theorem AtO.nextS (hA : AtO k m0 fsz O A P g st) (hm : Match (A.envAt k g st.data) S st'.data)
    (hpc : st'.pc = Host.addrOf (k + B.i)) {σ0 : List (Nat × Sym)} {p : Nat} {lim : List (Nat × Nat × Nat)}
    (hok : edgeOk2 σ0 A B p S lim = true)
    (hfr : Fresh2 m0 st'.data O B (At2.g' σ0 A B S (A.envAt k g st.data)) p)
    (hnew : ∀ r, p ≤ r → ∀ b n, (B.regions (At2.g' σ0 A B S (A.envAt k g st.data)))[r]? = some (b, n) →
      ∀ a, InRange b n a → InLim (B.envAt k (At2.g' σ0 A B S (A.envAt k g st.data)) st'.data) B.dirty a ∨
        st'.data.dmem.get? a = m0.dmem.get? a)
    (hal : ∀ q ∈ B.aliases, q.1.eval (B.envAt k (At2.g' σ0 A B S (A.envAt k g st.data)) st'.data) =
      (B.envAt k (At2.g' σ0 A B S (A.envAt k g st.data)) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hP : P' (At2.g' σ0 A B S (A.envAt k g st.data)) st'.data) :
    AtO k m0 fsz O B P' (At2.g' σ0 A B S (A.envAt k g st.data)) st' := by
  have hok' := hok
  simp only [edgeOk2, Bool.and_eq_true] at hok'
  have hinh := hok'.1.1.1.1.2
  have hv : GOk (infer σ0 [] A.toCut B.toCut S) [] (A.envAt k g st.data) (At2.g' σ0 A B S (A.envAt k g st.data)) :=
    fun _ _ => rfl
  refine AtO.next hA hm hpc (edgeOkO_of hok) (fun a ⟨_, h, _⟩ => by cases h) (fun a h => .inl h)
    (fun r hr b n hb o ho => ?_) hA.onw hfr hnew hal hP
  obtain ⟨r', nA, -, hA', hs⟩ := inherited hv hinh hr hb
  exact (hA.outer r' b nA hA' o ho).mono hs (Nat.le_refl _)

end

end

end X86.Cfg
