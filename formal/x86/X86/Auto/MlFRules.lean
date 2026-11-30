module

public import X86.Auto.Leaf
public import X86.Auto.Frame
public import X86.Sym.Div
public import X86.Auto.Outer

/-!
# Rules `multilinear::fold` needs beyond X86/Auto (generic, candidates for X86/Auto)

- `addOkH`/`leafAddH`: a leaf at a cut with one more heap range, the cut keeping aliases (a caller region's base
  ghost): `leafAdd` through `leafToH` (`addOk` asks `nextOk`, which refuses aliases).
- `carveOk2`/`At2H.carve2`: two elements carved at once from one heap range (`carveOk` makes only the new region an
  element region; an earlier element region is never inherited by `At2H.next`).
- `callOkP`/`At2H.callPure`: a callee that writes no memory (`lanes::x86::mul`), with born values `σ0` and the return
  cut's aliases by their base ghosts (`callOkS` takes `σ0 = []` and no alias).
- `At2H.div`: a cut at a `DIV`, past it by `div_ok`, to a leaf at the next directive in `divState`'s state.
-/

namespace X86.Auto

open X86.Sym X86.Cfg

@[expose] public section

/-- `addOk` for a cut with aliases (no element region). -/
def addOkH (σ0 : List (Nat × Sym)) (A B : Cut2H) (S : SState) : Bool :=
  B.heap == A.heap ++ [newH B] && B.hregs.isEmpty && nextOkH σ0 A { B with heap := A.heap } S

/-- Two elements of `n` bytes carved from heap range `h`, at `x1` and `x2`. -/
def carveOk2 (A B : Cut2H) (j1 j2 n h : Nat) (x1 x2 : Sym) : Bool :=
  B.i == A.i && B.rs == A.rs ++ [(j1, n), (j2, n)] && B.hregs == [(A.rs.length, h), (A.rs.length + 1, h)] &&
    edgeOk2H [(j1, x1), (j2, x2)] A B A.rs.length A.toCut2.S [] &&
    B.aliases.all (aliasOkL (infer [(j1, x1), (j2, x2)] [] A.toCut B.toCut A.toCut2.S) A.toCut B.toCut)

/-- A call leaf of a callee writing no memory: the edge with born values `σ0`, results `res`, no new heap range, the
return cut's aliases by base ghosts, the leaf's writes off the heap. -/
def callOkP (σ0 : List (Nat × Sym)) (res : List (Reg64 × Nat)) (A B : Cut2H) (S : SState) : Bool :=
  callOk2H σ0 res [] A B (relinE σ0 A.toCut B.toCut S) (limOf S) [] && decide (B.heap.length ≤ A.heap.length) &&
    aliasVarOk B && offHeap A (limOf S)

/-- Every leaf of the walk from `A` passes `f`, and its calls return where `A`'s do (`PoolWrap.walkAll`'s check,
without the FS base). -/
def walkOk (code : List Directive) (jumps : List (Nat × Nat)) (stops : List Nat) (A : Cut2H) (f : Leaf → Bool) :
    Bool :=
  match run code jumps stops A.i A.toCut2.S with
  | some lv => lv.all fun lf => (match lf.stop with
    | .call _ i => i == A.ret
    | _ => true) && f lf
  | none => false

section
variable [XHost] {k : Nat} {m0 : MachineData} {fsz : Nat} {O : List (BitVec 64 × Nat)} {A B : Cut2H}
  {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState} {S : SState}

/-- **A walk whose leaves pass a decided check**, each passing leaf continued. -/
theorem At2H.walkOk {code : List Directive} {jt : List (Nat × Nat)} {cuts : List Nat} (hp : Placed code k)
    (hA : At2H k m0 fsz O A P g st) {f : Leaf → Bool} (hw : walkOk code jt cuts A f = true)
    {R : MachineState → Prop}
    (cont : ∀ lf, f lf = true → ∀ st', lf.Holds (A.envAt k g st.data) k st' → Eventually (stepX) R st') :
    Eventually (stepX) R st := by
  unfold X86.Auto.walkOk at hw
  split at hw
  · rename_i lv hr
    have hall := List.all_eq_true.mp hw
    refine At2H.walk hp hA hr (allOf_of_forall fun lf hl => ?_) (allOf_of_forall fun lf hl => ?_)
    · have h1 := (Bool.and_eq_true _ _ ▸ hall lf hl).1
      obtain ⟨cs, S, s⟩ := lf
      cases s with
      | call l i =>
        simp only [beq_iff_eq] at h1
        subst h1
        rfl
      | _ => trivial
    · exact cont lf (Bool.and_eq_true _ _ ▸ hall lf hl).2
  · cases hw

/-- **A leaf at a cut with aliases and one more heap range** `e`: `leafAdd`'s facts. -/
theorem leafAddH (hA : At2H k m0 fsz O A P g st) {σ0 : List (Nat × Sym)} {cs : List (SBool × Bool)}
    (hok : addOkH σ0 A B S = true) {Q : MachineState → Prop}
    (hQ : ∀ st', Match (A.envAt k g st.data) S st'.data → CondsOk (A.envAt k g st.data) cs →
      ∀ (x : BitVec 64) (l : Nat),
        (B.H k (edgeG σ0 A B S (A.envAt k g st.data)) st'.data).getLast? = some (x, l) →
      NoWrap x l ∧ Mapped st'.data.dmem x l ∧ (0 < l → ∀ o ∈ O, Apart x l o.1 o.2) ∧
      (∀ y ∈ heapOf A.heap (B.envAt k (edgeG σ0 A B S (A.envAt k g st.data)) st'.data), SepH y.1 y.2 x l) ∧
      (∀ (r : Nat) (b : BitVec 64) (n : Nat),
        (B.regions (edgeG σ0 A B S (A.envAt k g st.data)))[r]? = some (b, n) → SepH b n x l) ∧
      P' (edgeG σ0 A B S (A.envAt k g st.data)) st'.data ∧
      (At2H k m0 fsz O B P' (edgeG σ0 A B S (A.envAt k g st.data)) st' → Q st')) :
    ∀ st', Leaf.Holds (A.envAt k g st.data) k ⟨cs, S, .at B.i⟩ st' → Eventually (stepX) Q st' := by
  simp only [addOkH, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hok
  obtain ⟨⟨hB, hr⟩, hok⟩ := hok
  refine leafToH hA hok (P' := P') (Q := Q) fun st' hm hc => ?_
  obtain ⟨hnw, hmap, hO, hsep, hreg, hP, hq⟩ := hQ st' hm hc
    ((newH B).1.eval (B.envAt k (edgeG σ0 A B S (A.envAt k g st.data)) st'.data))
    ((newH B).2.eval (B.envAt k (edgeG σ0 A B S (A.envAt k g st.data)) st'.data)).toNat (by
    unfold Cut2H.H
    rw [hB, heapOf_append]
    simp [heapOf])
  refine ⟨fun q hq => ?_, hP, fun hB' => hq (at2H_cut (Cut2H.with_heap hB hr)
    (At2H.addHeap hB' hr (e := newH B) rfl hnw hmap hO hsep hreg hP))⟩
  have hq' : q ∈ B.hregs := hq
  rw [hr] at hq'
  cases hq'

/-- **Two elements carved** at a cut from heap range `h`, apart from each other. -/
theorem At2H.carve2 (hA : At2H k m0 fsz O A P g st) (j1 j2 n h : Nat) (x1 x2 : Sym)
    (hok : carveOk2 A B j1 j2 n h x1 x2 = true) {y : BitVec 64 × Nat} (hy : (A.H k g st.data)[h]? = some y)
    (hel1 : Within (At2H.g' [(j1, x1), (j2, x2)] A B A.toCut2.S (A.envAt k g st.data) j1) n y.1 y.2)
    (hel2 : Within (At2H.g' [(j1, x1), (j2, x2)] A B A.toCut2.S (A.envAt k g st.data) j2) n y.1 y.2)
    (hap : Apart (At2H.g' [(j1, x1), (j2, x2)] A B A.toCut2.S (A.envAt k g st.data) j1) n
      (At2H.g' [(j1, x1), (j2, x2)] A B A.toCut2.S (A.envAt k g st.data) j2) n)
    (hP : P' (At2H.g' [(j1, x1), (j2, x2)] A B A.toCut2.S (A.envAt k g st.data)) st.data) :
    At2H k m0 fsz O B P' (At2H.g' [(j1, x1), (j2, x2)] A B A.toCut2.S (A.envAt k g st.data)) st := by
  simp only [carveOk2, Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨hi, hrs⟩, hh⟩, he⟩, hal⟩ := hok
  have hrg : ∀ r b n', (B.regions (At2H.g' [(j1, x1), (j2, x2)] A B A.toCut2.S (A.envAt k g st.data)))[r]? =
      some (b, n') → A.rs.length ≤ r →
      (r = A.rs.length ∧ b = At2H.g' [(j1, x1), (j2, x2)] A B A.toCut2.S (A.envAt k g st.data) j1 ∧ n' = n) ∨
      (r = A.rs.length + 1 ∧ b = At2H.g' [(j1, x1), (j2, x2)] A B A.toCut2.S (A.envAt k g st.data) j2 ∧
        n' = n) := by
    intro r b n' hb hr
    rw [Cut.regions_get, hrs, List.getElem?_append_right hr] at hb
    obtain ⟨t, rfl⟩ : ∃ t, r = A.rs.length + t := ⟨r - A.rs.length, by omega⟩
    rw [Nat.add_sub_cancel_left] at hb
    rcases t with _ | _ | t
    · simp only [List.getElem?_cons_zero, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb
      exact .inl ⟨rfl, hb.1.symm, hb.2.symm⟩
    · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some, Option.some.injEq,
        Prod.mk.injEq] at hb
      exact .inr ⟨rfl, hb.1.symm, hb.2.symm⟩
    · simp at hb
  refine hA.next hA.m (hA.pc.trans (by rw [hi])) he (fun q hq b n' hb => ?_)
    (fun r1 r2 b1 b2 n1 n2 h1 h2 hne hb1 hb2 => ?_)
    (fun q hq => aliasL_of (fun _ _ => rfl) (List.all_eq_true.mp hal q hq)) hP
  · rw [hh] at hq
    have hq1 : q.1 ≥ A.rs.length ∧ q.2 = h := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl <;> exact ⟨by simp, rfl⟩
    rcases hrg q.1 b n' hb hq1.1 with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
    · exact ⟨y, hq1.2 ▸ hy, hel1⟩
    · exact ⟨y, hq1.2 ▸ hy, hel2⟩
  · rcases hrg r1 b1 n1 hb1 h1 with ⟨e1, rfl, rfl⟩ | ⟨e1, rfl, rfl⟩ <;>
      rcases hrg r2 b2 n2 hb2 h2 with ⟨e2, rfl, rfl⟩ | ⟨e2, rfl, rfl⟩
    · exact absurd (e1.trans e2.symm) hne
    · exact hap
    · exact hap.symm
    · exact absurd (e1.trans e2.symm) hne

/-- **A call of a callee writing no memory**: its precondition from the caller's footprint at the call; back at `B`
with `P'`, given the heap ranges kept. -/
theorem At2H.callPure (hA : At2H k m0 fsz O A P g st) {l : Label} {Pc : MachineData → Prop}
    {Qc : MachineData → MachineData → Prop} (hspec : Spec (Labels.label l) Pc Qc)
    (hQc : ∀ d1 d2, Qc d1 d2 → d2.dmem = d1.dmem ∧ Saved d1 d2) {σ0 : List (Nat × Sym)}
    {res : List (Reg64 × Nat)} {i : Nat} {cs : List (SBool × Bool)} (hok : callOkP σ0 res A B S = true)
    (hi : B.i = i)
    (hPc : ∀ st1 : MachineState, Match (A.envAt k g st.data) S st1.data →
      SameOutside m0.dmem st1.data.dmem (LeafFoot A k g st.data O S) → st1.data.df = m0.df → Pc st1.data)
    (hB : ∀ st1 st2 : MachineState, Match (A.envAt k g st.data) S st1.data → Qc st1.data st2.data →
      KeepH (A.H k g st.data) st.data.dmem st2.data.dmem →
      P' (gCH σ0 res [] A B (relinE σ0 A.toCut B.toCut S) (A.envAt k g st.data) st2.data) st2.data) :
    ∀ st1, Leaf.Holds (A.envAt k g st.data) k ⟨cs, S, .call l i⟩ st1 →
      Eventually (stepX) (fun st2 => At2H k m0 fsz O B P'
        (gCH σ0 res [] A B (relinE σ0 A.toCut B.toCut S) (A.envAt k g st.data) st2.data) st2) st1 := by
  simp only [callOkP, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨hcall, hhl⟩, hali⟩, hoh⟩ := hok
  intro st1 ⟨hm, _, hpc⟩
  refine At2H.call hA (relinE_match σ0 A.toCut B.toCut hm) hpc hspec
    (hPc st1 hm (At2H.leafFoot hA hm) (hm.df.trans hA.df)) hi hcall fun st2 hq => ⟨?_, aliases_var hali _ _ _,
    hB st1 st2 hm hq fun x hx a ha => ?_⟩
  · rw [List.drop_eq_nil_of_le hhl]
    exact CallEffH.nil (fun a _ => by rw [(hQc _ _ hq).1]) (hQc _ _ hq).2
  · rw [(hQc _ _ hq).1]
    exact At2H.keepLeaf hA hm hoh (writesWithin_limOf S) x hx a ha

/-- **A cut at a `DIV`** by `r` (RDX's low part zero, the divisor nonzero): the machine reaches the next directive in
the state `divState` gives, a leaf of the cut's environment. -/
theorem At2H.div {code : List Directive} (hp : Placed code k) (hA : At2H k m0 fsz O A P g st) {w : Width}
    (hw : (w == .W8) = false) {r : Reg64} (hd : code.drop A.i = divD w r :: code.drop (A.i + 1)) {S' : SState}
    (hS : divState w r A.toCut2.S = some S') (hdx : (st.data.regs.get (.low .rdx w)).toNat = 0)
    (hb : (st.data.regs.get (.low r w)).toNat ≠ 0) {R : MachineState → Prop}
    (cont : ∀ st', Leaf.Holds (A.envAt k g st.data) k ⟨[], S', .at (A.i + 1)⟩ st' → Eventually (stepX) R st') :
    Eventually (stepX) R st := by
  have hdp : (divD w r :: code.drop (A.i + 1)).IsInfixAt Host.prog (k + A.i) :=
    List.IsInfixAt.trans (show (divD w r :: code.drop (A.i + 1)).IsInfixAt code A.i from ⟨[], by
      rw [List.append_nil]; exact hd.symm⟩) hp.1 (List.cons_ne_nil _ _)
  obtain ⟨d, pc⟩ := st
  have hpc : pc = Host.addrOf (k + A.i) := hA.pc
  subst hpc
  exact X86.Eventually.bind (div_ok hw hdp hA.wf hA.m hS hdx hb) fun st' ⟨hm', hpc'⟩ =>
    cont st' ⟨hm', trivial, show st'.pc = Host.addrOf (k + (A.i + 1)) by rw [hpc']; rfl⟩

end

end

end X86.Auto
