module

public import X86.Auto.Rules
public import X86.Cfg.Sim2HeapLib
public import X86.Cfg.Sim3Own

/-!
# Frames for allocating callees and callees below the frame

A callee that allocates and keeps blocks (`coord`, any `Vec` builder) may write bytes that were not data memory when
it was called; `At2H`'s frame names only listed ranges. Such bytes enter the outer ranges: before the call, every
address not data memory at the call (`freeJ`) is added as a one-byte outer range (`At2H.addFree`: regions and heap
ranges are data memory, so apart from them; none was data memory at the entry). A function's cuts then carry
`At2H k m0 fsz (allocO m0 fsz c ++ J)` with `Unm m0 J`: the allocator's window and registry, and bytes that were not
data memory at the entry, which a contract's frame allows.

- `entryO`: the entry with outer ranges (the allocator's window and registry).
- `At2H.winJ`: a callee's stack below the frame (`K ≤ stack + c` bytes below the call's RSP) inside the window.
- `At2H.callFresh`: a call of a callee whose stack lies below the frame, writing its output ranges `clim` (in the
  caller's regions, decided), its stack, the registry and fresh bytes; its precondition from the caller's footprint.
- `LocalOn`, `Elems.keepOn`, `Elems.pushOn`: views whose elements also read blocks a callee allocated (`Z`), kept
  where those blocks' bytes are.
-/

namespace X86.Auto

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel

@[expose] public section

open Classical in
/-- Every address not data memory in `d`, one range each. -/
noncomputable def freeJ (d : DataMem) : List (BitVec 64 × Nat) :=
  (List.range (2 ^ 64)).filterMap fun i => if d.get? (BitVec.ofNat 64 i) = none then some (BitVec.ofNat 64 i, 1)
    else none

theorem mem_freeJ {d : DataMem} {o : BitVec 64 × Nat} (h : o ∈ freeJ d) : o.2 = 1 ∧ d.get? o.1 = none := by
  unfold freeJ at h
  obtain ⟨i, -, hi⟩ := List.mem_filterMap.mp h
  split at hi
  · rename_i hc
    cases hi
    exact ⟨rfl, hc⟩
  · cases hi

theorem in_freeJ {d : DataMem} {a : BitVec 64} (h : d.get? a = none) : InOuter (freeJ d) a := by
  have e : BitVec.ofNat 64 a.toNat = a := by simp
  refine ⟨(a, 1), List.mem_filterMap.mpr ⟨a.toNat, List.mem_range.mpr a.isLt, ?_⟩, ?_⟩
  · rw [e, ite_eq_left_of_eq_true _ _ (eq_true h)]
  · show (a - a).toNat < 1
    simp

/-- A mapped range is apart from a byte not data memory. -/
theorem apart_free {d : DataMem} {b : BitVec 64} {n : Nat} (hb : Mapped d b n) (hnw : NoWrap b n)
    {o : BitVec 64 × Nat} (ho : o ∈ freeJ d) : Apart b n o.1 o.2 := by
  obtain ⟨h1, h2⟩ := mem_freeJ ho
  unfold Apart
  rw [h1]
  unfold NoWrap at hnw
  by_cases hc : b.toNat + n ≤ o.1.toNat
  · exact .inl hc
  by_cases hc2 : o.1.toNat + 1 ≤ b.toNat
  · exact .inr hc2
  exfalso
  have := hb (o.1.toNat - b.toNat) (by omega)
  rw [show b + BitVec.ofNat 64 (o.1.toNat - b.toNat) = o.1 from by
    apply BitVec.eq_of_toNat_eq
    rw [toNat_add_ofNat _ _ (by omega)]
    omega, h2] at this
  cases this

/-- Ranges not data memory at the call, not data memory at the entry. -/
theorem unm_freeJ {m0 : MachineData} {d : DataMem} (hk : Kept m0.dmem d) : Unm m0 (freeJ d) := by
  intro o ho i hi
  obtain ⟨h1, h2⟩ := mem_freeJ ho
  rw [h1] at hi
  rw [show i = 0 by omega, BitVec.add_zero]
  cases h0 : m0.dmem.get? o.1 with
  | none => rfl
  | some v =>
    have := hk o.1 (by rw [h0]; rfl)
    rw [h2] at this
    cases this

theorem Unm.append {m0 : MachineData} {J J' : List (BitVec 64 × Nat)} (h : Unm m0 J) (h' : Unm m0 J') :
    Unm m0 (J ++ J') := fun o ho => (List.mem_append.mp ho).elim (h o) (h' o)

/-! ## Views over relations that read beyond the element -/

/-- `R` reads only the `e` bytes at its address and data-memory bytes of `Z` (blocks a callee allocated). -/
def LocalOn (R : Nat → DataMem → BitVec 64 → Prop) (e : Nat) (Z : BitVec 64 → Prop) : Prop :=
  ∀ t d d' a, (∀ i < e, d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) →
    (∀ b, Z b → (d.get? b).isSome → d'.get? b = d.get? b) → R t d a → R t d' a

/-- A relation reading only its element is local on any `Z`. -/
theorem Local.on {R : Nat → DataMem → BitVec 64 → Prop} {e : Nat} (h : Local R e) (Z : BitVec 64 → Prop) :
    LocalOn R e Z := fun t d d' a he _ hr => h t d d' a he hr

/-- **A view kept**: every element's bytes and `Z`'s data-memory bytes kept. -/
theorem Elems.keepOn {R : Nat → DataMem → BitVec 64 → Prop} {d d' : DataMem} {b : BitVec 64} {e lo hi : Nat}
    {Z : BitVec 64 → Prop} (hl : LocalOn R e Z) (h : Elems R d b e lo hi)
    (hk : ∀ t, lo ≤ t → t < hi → ∀ i < e, d'.get? (b + BitVec.ofNat 64 (e * t) + BitVec.ofNat 64 i) =
      d.get? (b + BitVec.ofNat 64 (e * t) + BitVec.ofNat 64 i))
    (hz : ∀ a, Z a → (d.get? a).isSome → d'.get? a = d.get? a) : Elems R d' b e lo hi :=
  fun t h1 h2 => hl t d d' _ (hk t h1 h2) hz (h t h1 h2)

/-- **A view extended** by element `hi`, the others and `Z`'s bytes kept. -/
theorem Elems.pushOn {R : Nat → DataMem → BitVec 64 → Prop} {d d' : DataMem} {b : BitVec 64} {e lo hi : Nat}
    {Z : BitVec 64 → Prop} (hl : LocalOn R e Z) (h : Elems R d b e lo hi)
    (hk : ∀ t, lo ≤ t → t < hi → ∀ i < e, d'.get? (b + BitVec.ofNat 64 (e * t) + BitVec.ofNat 64 i) =
      d.get? (b + BitVec.ofNat 64 (e * t) + BitVec.ofNat 64 i))
    (hz : ∀ a, Z a → (d.get? a).isSome → d'.get? a = d.get? a) (hn : R hi d' (b + BitVec.ofNat 64 (e * hi))) :
    Elems R d' b e lo (hi + 1) := fun t h1 h2 => by
  rcases Nat.lt_or_ge t hi with ht | ht
  · exact hl t d d' _ (hk t h1 ht) hz (h t h1 ht)
  · obtain rfl : t = hi := by omega
    exact hn

section
variable [XHost] {k : Nat} {m0 : MachineData} {fsz : Nat} {O : List (BitVec 64 × Nat)} {A B : Cut2H}
  {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st1 : MachineState} {S : SState}

/-- **The entry** with outer ranges `O`: the regions apart from them. -/
theorem entryO {rest : List (Nat × Nat)} {ret : Nat}
    (hwf : ((Cut2.entry fsz rest [] [] ret).envAt k (entryG m0 fsz []) m0).WF)
    (hout : ∀ (r : Nat) (b : BitVec 64) (n : Nat), ((Cut2.entry fsz rest [] [] ret).regions (entryG m0 fsz []))[r]? =
      some (b, n) → ∀ o ∈ O, Apart b n o.1 o.2) (honw : ∀ o ∈ O, NoWrap o.1 o.2) :
    At2H k m0 fsz O { toCut2 := Cut2.entry fsz rest [] [] ret } (fun _ _ => True) (entryG m0 fsz [])
      ⟨m0, Host.addrOf k⟩ := by
  refine At2H.ofAt2 (At2.entry2 hwf (fun _ hw => nomatch hw) ?_ ?_ trivial) rfl (fun _ hx => nomatch hx)
    (fun _ hx => nomatch hx) List.Pairwise.nil
  · exact fun r b n hb o ho => hout r b n hb o ((List.mem_append.mp ho).resolve_right fun h =>
      absurd h List.not_mem_nil)
  · exact fun o ho => honw o ((List.mem_append.mp ho).resolve_right fun h => absurd h List.not_mem_nil)

/-- **Bytes not data memory at a later state** added to the outer ranges. -/
theorem At2H.addFree (hA : At2H k m0 fsz O A P g st) {d : DataMem} (hk : Kept st.data.dmem d) :
    At2H k m0 fsz (O ++ freeJ d) A P g st := by
  refine ⟨hA.pc, hA.fixed, hA.wf, hA.m, hA.kept, hA.df, hA.frame.mono fun a h => ?_, fun r b n hb o ho => ?_,
    fun o ho => ?_, hA.born, hA.hnw, hA.hmap, fun x hx hx0 o ho => ?_, hA.hpair, hA.hin, hA.hout, hA.p⟩
  · rcases h with h | ⟨o, ho, h⟩ | h
    · exact .inl h
    · exact .inr (.inl ⟨o, List.mem_append_left _ ho, h⟩)
    · exact .inr (.inr h)
  · rcases List.mem_append.mp ho with ho | ho
    · exact hA.outer r b n hb o ho
    · exact apart_free ((show Mapped st.data.dmem b n from hA.wf.mapped r b n hb).of_kept hk)
        (hA.wf.noWrap r b n hb) ho
  · rcases List.mem_append.mp ho with ho | ho
    · exact hA.onw o ho
    · obtain ⟨h1, -⟩ := mem_freeJ ho
      unfold NoWrap
      rw [h1]
      exact o.1.isLt
  · rcases List.mem_append.mp ho with ho | ho
    · exact hA.hO x hx hx0 o ho
    · exact apart_free ((hA.hmap x hx).of_kept hk) (hA.hnw x hx) ho

/-- **A `ret` leaf that also writes a caller's buffers** (regions `ws`): the return, RSP, `Saved`, the frame as the
footprint and the regions `ws`. -/
theorem leafRetW (hA : At2H k m0 fsz O A P g st) {a : Sym} {cs : List (SBool × Bool)} {ws : List Nat}
    (hok : retOkW fsz A S a ws = true) {Q : MachineState → Prop}
    (hQ : ∀ st', Match (A.envAt k g st.data) S st'.data → CondsOk (A.envAt k g st.data) cs →
      st'.pc = retOf m0 → rspOf st'.data = rspOf m0 + 8#64 → Saved m0 st'.data →
      SameOutside m0.dmem st'.data.dmem (fun a => Foot m0 fsz O (A.H k g st.data) a ∨
        ∃ r ∈ ws, ∃ b n, (A.regions g)[r]? = some (b, n) ∧ InRange b n a) → Q st') :
    ∀ st', Leaf.Holds (A.envAt k g st.data) k ⟨cs, S, .ret a⟩ st' → Eventually (stepX) Q st' := by
  simp only [retOkW, Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨hex, hr⟩, hft⟩, hws⟩ := hok
  refine leafExit hA hex fun st' hm hc h1 h2 h3 h4 => hQ st' hm hc h1 h2 h3 (h4.mono fun x h => ?_)
  rcases h with h | h | h
  · obtain ⟨q, hq, hb⟩ := h
    rcases List.mem_append.mp hq with hq | hq
    · exact .inl (inLim_foot hA hr hft ⟨q, List.mem_append_left _ hq, hb⟩)
    · by_cases hw : ws.contains q.1 = true
      · obtain ⟨b, sz, hb, h1, h2⟩ := hb
        have hq' := List.all_eq_true.mp hws q hq
        simp only [hw, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hq'
        have hbA : (A.regions g)[q.1]? = some (b, sz) := hb
        rw [sizeAt_of hbA] at hq'
        have hnw := hA.wf.noWrap q.1 b sz hb
        refine .inr ⟨q.1, by simpa using hw, b, sz, hbA, ?_⟩
        rw [inRange_iff hnw]
        omega
      · exact .inl (inLim_foot hA hr hft ⟨q, List.mem_append_right _ (List.mem_filter.mpr ⟨hq, by simpa using hw⟩),
          hb⟩)
  · exact .inl (.inr (.inl h))
  · exact .inl (.inr (.inr h))

/-- Every alias of `B` is a region's base ghost at offset 0 (a caller's buffer kept by its ghost). -/
def aliasVarOk (B : Cut2H) : Bool := B.aliases.all fun q => q.2.2 == 0 && match q.1, B.rs[q.2.1]? with
  | .var j, some (j', _) => j == j'
  | _, _ => false

omit [XHost] in
theorem aliases_var [Labels] (h : aliasVarOk B = true) (g : Nat → BitVec 64) (d : MachineData) (ret : BitVec 64) :
    ∀ q ∈ B.aliases, q.1.eval (B.env g d ret) = (B.env g d ret).base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  intro q hq
  have h1 := List.all_eq_true.mp h q hq
  simp only [Bool.and_eq_true, beq_iff_eq] at h1
  obtain ⟨h0, h1⟩ := h1
  obtain ⟨t, r, o⟩ := q
  simp only at h0 h1 ⊢
  subst h0
  cases t with
  | var j =>
    cases hx : B.rs[r]? with
    | none => simp [hx] at h1
    | some p =>
      simp only [hx, beq_iff_eq] at h1
      have hb : (B.regions g)[r]? = some (g p.1, p.2) := by rw [Cut.regions_get, hx]; rfl
      rw [Env.base_eq (env := B.env g d ret) hb, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, ← h1]
      rfl
  | _ => simp at h1

variable [AllocModel] {c : Nat} {J : List (BitVec 64 × Nat)}

omit [XHost] in
/-- The footprint over the allocator's outer ranges: the window and the frame, the registry, `J`, the heap. -/
theorem foot_allocO {H : List (BitVec 64 × Nat)} {a : BitVec 64} (hw : AllocWin m0 fsz c)
    (h : Foot m0 fsz (allocO m0 fsz c ++ J) H a) :
    InRange (winBase m0 fsz c) (stack + c + fsz) a ∨ InRange base size a ∨ InOuter J a ∨ InOuter H a := by
  obtain ⟨hW, hF⟩ := hw.nat
  have hsp := hw.sp
  have hnw := hw.nw
  unfold NoWrap at hnw
  have hwin : ∀ {b : BitVec 64} {n : Nat}, b.toNat + n ≤ 2 ^ 64 → (winBase m0 fsz c).toNat ≤ b.toNat →
      b.toNat + n ≤ (winBase m0 fsz c).toNat + (stack + c + fsz) → InRange b n a →
      InRange (winBase m0 fsz c) (stack + c + fsz) a := fun h1 h2 h3 h => by
    rw [inRange_iff h1] at h
    rw [inRange_iff (by omega)]
    omega
  rcases h with h | ⟨o, ho, h⟩ | h
  · exact .inl (hwin (by omega) (by omega) (by omega) h)
  · rcases List.mem_append.mp ho with ho | ho
    · simp only [allocO, List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl
      · exact .inl (hwin (b := winBase m0 fsz c) (n := stack + c) (by omega) (by omega) (by omega) h)
      · exact .inr (.inl h)
    · exact .inr (.inr (.inl ⟨o, ho, h⟩))
  · exact .inr (.inr (.inr h))

omit [XHost] in
theorem foot_allocO0 {H : List (BitVec 64 × Nat)} {a : BitVec 64} (hw : AllocWin m0 fsz c)
    (h : Foot m0 fsz (allocO m0 fsz c) H a) :
    InRange (winBase m0 fsz c) (stack + c + fsz) a ∨ InRange base size a ∨ InOuter H a := by
  rcases foot_allocO (J := []) hw (by rwa [List.append_nil]) with h | h | ⟨o, ho, _⟩ | h
  · exact .inl h
  · exact .inr (.inl h)
  · cases ho
  · exact .inr (.inr h)

/-- **A callee's stack below the frame**, `K` bytes below the call's RSP, in the allocator's window. -/
theorem At2H.winJ (hA : At2H k m0 fsz (allocO m0 fsz c ++ J) A P g st) (hw : AllocWin m0 fsz c)
    (hm : Match (A.envAt k g st.data) S st1.data) (h : frameCall A.toCut S fsz = true) {K : Nat}
    (hK : K ≤ stack + c) :
    K ≤ (rspOf st1.data).toNat ∧ Mapped st1.data.dmem (rspOf st1.data - BitVec.ofNat 64 K) (K + 8) ∧
      NoWrap (rspOf st1.data - BitVec.ofNat 64 K) (K + 8) ∧
      Apart (rspOf st1.data - BitVec.ofNat 64 K) (K + 8) base size ∧
      (∀ a, InRange (rspOf st1.data - BitVec.ofNat 64 K) K a → InOuter (allocO m0 fsz c) a) := by
  have hr := hA.rsp_call hm h
  obtain ⟨hW, hF⟩ := hw.nat
  have hsp := hw.sp
  have hnw := hw.nw
  have hg := hw.g
  unfold NoWrap at hnw
  unfold Apart at hg
  have hx : (rspOf st1.data - BitVec.ofNat 64 K).toNat = (rspOf m0).toNat - fsz - K := by
    rw [hr, toNat_below (by omega), hF]
  have hk1 := hm.kept hA.wf
  simp only [frameCall, Bool.and_eq_true, beq_iff_eq] at h
  have hb : (A.regions g)[0]? = some (g 17, fsz + 8) := by rw [Cut.regions_get, h.1]; rfl
  have h17 : (g 17).toNat = (rspOf m0).toNat - fsz := by rw [hA.fixed.base_eq, hF]
  refine ⟨by rw [hr, hF]; omega, fun i hi => ?_, by unfold NoWrap; omega, by unfold Apart; omega, fun a ha => ?_⟩
  · by_cases hiK : i < K
    · rw [addr_eq (b := winBase m0 fsz c) (j := stack + c - K + i) (by omega) (by omega)]
      exact (hw.map.of_kept (hA.kept.trans hk1)) _ (by omega)
    · rw [addr_eq (b := g 17) (j := i - K) (by omega) (by omega)]
      exact hk1 _ (hA.wf.mapped 0 _ _ hb (i - K) (by omega))
  · refine ⟨(winBase m0 fsz c, stack + c), List.mem_cons_self, ?_⟩
    have hnw' : (rspOf st1.data - BitVec.ofNat 64 K).toNat + K ≤ 2 ^ 64 := by omega
    rw [inRange_iff hnw'] at ha
    show InRange (winBase m0 fsz c) (stack + c) a
    rw [inRange_iff (by omega)]
    omega

/-- A call leaf of a callee below the frame: the edge (its output ranges `clim`), at the frame's base, no new heap
range or alias, the writes in the footprint. -/
def callOkF (fsz : Nat) (res : List (Reg64 × Nat)) (A B : Cut2H) (S : SState) (clim : List (Nat × Nat × Nat)) :
    Bool :=
  callOk2H [] res [] A B (relinE [] A.toCut B.toCut S) (limOf S) clim && frameCall A.toCut S fsz &&
    decide (B.heap.length ≤ A.heap.length) && B.aliases.isEmpty && footIn A fsz A.dirty && footIn A fsz (limOf S)

/-- **A call of a callee below the frame** that may allocate: its precondition from the caller's footprint and its
window (`K` bytes, in the allocator's window); back at `B` with `P'` given the callee's effect: its output ranges
`clim`, its stack, the registry, bytes not data memory at the call. The bytes it allocated join the outer ranges. -/
theorem At2H.callFresh (hA : At2H k m0 fsz (allocO m0 fsz c ++ J) A P g st) (hJ : Unm m0 J) (hw : AllocWin m0 fsz c)
    {l : Label} {Pc : MachineData → Prop} {Qc : MachineData → MachineData → Prop}
    (hspec : Spec (Labels.label l) Pc Qc) {res : List (Reg64 × Nat)} {clim : List (Nat × Nat × Nat)} {i : Nat}
    {cs : List (SBool × Bool)} (hok : callOkF fsz res A B S clim = true) (hi : B.i = i) {K : Nat} (hK : K ≤ stack + c)
    (hPc : ∀ st1 : MachineState, Match (A.envAt k g st.data) S st1.data → Kept m0.dmem st1.data.dmem →
      SameOutside m0.dmem st1.data.dmem (Foot m0 fsz (allocO m0 fsz c ++ J) (A.H k g st.data)) →
      st1.data.df = m0.df → rspOf st1.data = rspOf m0 - BitVec.ofNat 64 fsz → K ≤ (rspOf st1.data).toNat →
      Mapped st1.data.dmem (rspOf st1.data - BitVec.ofNat 64 K) (K + 8) →
      NoWrap (rspOf st1.data - BitVec.ofNat 64 K) (K + 8) →
      Apart (rspOf st1.data - BitVec.ofNat 64 K) (K + 8) base size → Pc st1.data)
    (hB : ∀ st1 st2 : MachineState, Match (A.envAt k g st.data) S st1.data →
      SameOutside m0.dmem st1.data.dmem (Foot m0 fsz (allocO m0 fsz c ++ J) (A.H k g st.data)) →
      Qc st1.data st2.data →
      SameOutside st1.data.dmem st2.data.dmem (fun a => InLim (A.envAt k g st.data) clim a ∨
        InRange (rspOf st1.data - BitVec.ofNat 64 K) K a ∨ InRange base size a ∨ st1.data.dmem.get? a = none) ∧
      Saved st1.data st2.data ∧
      P' (gCH [] res [] A B (relinE [] A.toCut B.toCut S) (A.envAt k g st.data) st2.data) st2.data) :
    ∀ st1, Leaf.Holds (A.envAt k g st.data) k ⟨cs, S, .call l i⟩ st1 →
      Eventually (stepX) (fun st2 => ∃ J', Unm m0 J' ∧ At2H k m0 fsz (allocO m0 fsz c ++ J') B P'
        (gCH [] res [] A B (relinE [] A.toCut B.toCut S) (A.envAt k g st.data) st2.data) st2) st1 := by
  simp only [callOkF, Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at hok
  obtain ⟨⟨⟨⟨⟨hcall, hfc⟩, hhl⟩, hal⟩, hfd⟩, hfl⟩ := hok
  intro st1 ⟨hm, _, hpc⟩
  have hr0 : A.rs[0]? = some (17, fsz + 8) := by
    simp only [frameCall, Bool.and_eq_true, beq_iff_eq] at hfc
    exact hfc.1
  obtain ⟨hK0, hWm, hWn, hWg, hWo⟩ := At2H.winJ hA hw hm hfc hK
  have hk1 := hm.kept hA.wf
  have hfoot := At2H.footLeaf hA hr0 hfd hm (writesWithin_limOf S) hfl
  have hPc' := hPc st1 hm (hA.kept.trans hk1) hfoot (hm.df.trans hA.df) (hA.rsp_call hm hfc) hK0 hWm hWn hWg
  have hA' := At2H.addFree hA hk1
  rw [List.append_assoc] at hA'
  refine Eventually.mono (At2H.call hA' (relinE_match [] A.toCut B.toCut hm) hpc hspec hPc' hi hcall
    fun st2 hq => ?_) fun st2 h => ⟨_, Unm.append hJ (unm_freeJ (hA.kept.trans hk1)), h⟩
  obtain ⟨hf, hs, hP⟩ := hB st1 st2 hm hfoot hq
  refine ⟨?_, fun q hq' => (by rw [hal] at hq'; cases hq'), hP⟩
  rw [List.drop_eq_nil_of_le hhl]
  refine CallEffH.nil (hf.mono fun a h => ?_) hs
  rcases h with h | h | h | h
  · exact .inl h
  · obtain ⟨o, ho, h⟩ := hWo a h
    exact .inr ⟨o, List.mem_append_left _ ho, h⟩
  · exact .inr ⟨_, List.mem_append_left _ (reg_memO m0 fsz c), h⟩
  · obtain ⟨o, ho, h'⟩ := in_freeJ h
    exact .inr ⟨o, List.mem_append_right _ (List.mem_append_right _ ho), h'⟩

end

end

end X86.Auto
